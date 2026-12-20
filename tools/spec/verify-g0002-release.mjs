// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Standalone Generation 2 (`g0002`) release verifier. Does not modify G1
 * verifiers (`release-elf.mjs`, `check-spec.mjs`). Zero external dependencies.
 */
import { createHash, createPrivateKey, createPublicKey } from 'node:crypto';
import { decodeBase58, encodeBase58 } from '../../client/lib/solana.mjs';
import { checkReleaseInput, isKey32 } from './check-spec.mjs';
import { placeholder } from './release-elf.mjs';

export const G2_ROLES = ['core', 'adapter', 'matcher', 'feed', 'launch'];
export const BPF_LOADER_UPGRADEABLE = 'BPFLoaderUpgradeab1e11111111111111111111111';
export const CORE_MAGIC_DEX = 0x58454450;

export const G2_UPSTREAM_PINS = {
  percolatorLean: '32532530dbee5b96c6a50c11729ad4c57f9c7412',
  leanSvm: 'be6aa017592af6034a825c413d400ad4cb792c9a',
  elfSha256: {
    core: '1b99d31301c271454a60f0da5349f8bd7eb402424d2311d9a653433ec76169c7',
    adapter: '63d0b133bfbc4d688cad680e520b0a2bdc82116b404998290cb38c8d2390faa4',
    matcher: '2a227b137fe15f0bbadd12fe8c1175fd8eca1bf997227d48914905dc0479286c',
  },
};

const G2_DRAFT_FIXTURE_LABELS = [
  'perpup g0002 test fixture: publisher',
  'perpup g0002 test fixture: launch',
  'perpup g0002 test fixture: feed',
  'perpup g0002 test fixture: core',
  'perpup g0002 test fixture: matcher',
  'perpup g0002 test fixture: adapter',
  'perpup g0002 test fixture: dex',
  'perpup g0002 test fixture: quote',
  'perpup g0002 test fixture: treasury',
];

function deriveFixtureKey(label) {
  const seed = createHash('sha256').update(label).digest();
  const pkcs8 = Buffer.concat([Buffer.from('302e020100300506032b657004220420', 'hex'), seed]);
  return encodeBase58(
    createPublicKey(createPrivateKey({ key: pkcs8, format: 'der', type: 'pkcs8' }))
      .export({ format: 'der', type: 'spki' })
      .subarray(-32),
  );
}

export const G2_DRAFT_FIXTURE_KEYS = new Set(G2_DRAFT_FIXTURE_LABELS.map(deriveFixtureKey));

function sha256Hex(buf) {
  return createHash('sha256').update(buf).digest('hex');
}

function textSegmentG2(elf) {
  if (
    elf.length < 120 ||
    elf.subarray(0, 7).toString('hex') !== '7f454c46020101' ||
    elf.readUInt16LE(18) !== 247 ||
    elf.readBigUInt64LE(32) !== 64n ||
    elf.readUInt16LE(54) !== 56 ||
    elf.readUInt16LE(56) !== 1 ||
    elf.readUInt32LE(64) !== 1 ||
    elf.readUInt32LE(68) !== 1
  ) {
    throw new Error('unexpected G2 sBPF ELF layout');
  }
  const start = Number(elf.readBigUInt64LE(72));
  const length = Number(elf.readBigUInt64LE(96));
  if (start < 120 || start % 8 !== 0 || length === 0 || length % 8 !== 0 || start + length > elf.length) {
    throw new Error('invalid G2 text segment');
  }
  return elf.subarray(start, start + length);
}

/**
 * Decodes one sBPF immediate load into a register at byte offset `at`:
 * - `0xb7` `mov64 reg, imm32` (sign-extended to 64-bit)
 * - `0xb4` `mov32 reg, imm32` (zero-extended to 64-bit — used for e.g. `INCINERATOR` word 3)
 * - `0x18` `lddw reg, imm64` (`src_reg == 0`, `offset == 0`, 16 bytes)
 */
function readImmLoad(code, at) {
  if (at + 8 > code.length) return null;
  const op = code[at];
  const regByte = code[at + 1];
  const dst = regByte & 0x0f;
  const src = (regByte >> 4) & 0x0f;
  const off = code.readInt16LE(at + 2);
  if (src !== 0 || off !== 0) return null;
  if (op === 0xb7) {
    return { dst, val: BigInt.asUintN(64, BigInt(code.readInt32LE(at + 4))), next: at + 8, isLddw: false };
  }
  if (op === 0xb4) {
    return { dst, val: BigInt(code.readUInt32LE(at + 4)), next: at + 8, isLddw: false };
  }
  if (op === 0x18 && at + 16 <= code.length && code.readUInt32LE(at + 8) === 0) {
    const buf = Buffer.alloc(8);
    buf.writeUInt32LE(code.readUInt32LE(at + 4), 0);
    buf.writeUInt32LE(code.readUInt32LE(at + 12), 4);
    return { dst, val: buf.readBigUInt64LE(0), next: at + 16, isLddw: true };
  }
  return null;
}

/**
 * Extracts all 32-byte key constants embedded in a G2 sBPF ELF without modifying
 * frozen `release-elf.mjs`. Handles `mov64` (`0xb7`), `mov32` (`0xb4`), and
 * `lddw` (`0x18`) in both:
 * 1. `keyIs` / `requireProgram` calls (`r2, r3, r4, r5` + optional `r0` stack spill)
 * 2. Contiguous 4-word stack materializations (`imm -> stxdw [dst + off + 8*i]`)
 */
export function readG2KeyCalls(elf) {
  const code = textSegmentG2(elf);
  const keys = new Set();

  const wordsToKey = (w0, w1, w2, w3) => {
    const key = Buffer.alloc(32);
    key.writeBigUInt64LE(w0, 0);
    key.writeBigUInt64LE(w1, 8);
    key.writeBigUInt64LE(w2, 16);
    key.writeBigUInt64LE(w3, 24);
    return encodeBase58(key);
  };

  for (let at = 0; at + 8 <= code.length; ) {
    const ins0 = readImmLoad(code, at);
    if (!ins0) {
      at += 8;
      continue;
    }

    // Pattern 1: direct/spilled 4-word key call (`keyIs` / `requireProgram`).
    let cursor = at;
    let w3Spill = null;
    if (ins0.dst === 0 && ins0.next + 8 <= code.length && code.readUInt16LE(ins0.next) === 0x0a7b) {
      w3Spill = ins0.val;
      cursor = ins0.next + 8;
    }
    const r2 = cursor === at ? ins0 : readImmLoad(code, cursor);
    if (r2 && r2.dst === 2) {
      const r3 = readImmLoad(code, r2.next);
      const r4 = r3 && r3.dst === 3 ? readImmLoad(code, r3.next) : null;
      if (r4 && r4.dst === 4) {
        if (w3Spill !== null && r4.next + 8 <= code.length && code[r4.next] === 0x85) {
          keys.add(wordsToKey(r2.val, r3.val, r4.val, w3Spill));
        } else {
          const r5 = readImmLoad(code, r4.next);
          if (r5 && r5.dst === 5 && r5.next + 8 <= code.length && code[r5.next] === 0x85) {
            keys.add(wordsToKey(r2.val, r3.val, r4.val, r5.val));
          }
        }
      }
    }

    // Pattern 2: contiguous 4-word stack materialization (`imm -> stxdw [dst + off + 8*i]`).
    const readImmStore = (pos) => {
      const ld = readImmLoad(code, pos);
      if (!ld || ld.next + 8 > code.length || code[ld.next] !== 0x7b) return null;
      const dst = code[ld.next + 1] & 0x0f;
      const src = (code[ld.next + 1] >> 4) & 0x0f;
      if (src !== ld.dst) return null;
      const off = code.readInt16LE(ld.next + 2);
      return { dst, off, val: ld.val, next: ld.next + 8 };
    };
    const s0 = readImmStore(at);
    if (s0) {
      const s1 = readImmStore(s0.next);
      const s2 = s1 && s1.dst === s0.dst && s1.off === s0.off + 8 ? readImmStore(s1.next) : null;
      const s3 = s2 && s2.dst === s0.dst && s2.off === s0.off + 16 ? readImmStore(s2.next) : null;
      if (s3 && s3.dst === s0.dst && s3.off === s0.off + 24) {
        keys.add(wordsToKey(s0.val, s1.val, s2.val, s3.val));
      }
    }

    at += ins0.isLddw ? 16 : 8;
  }

  return [...keys];
}

/**
 * Checks whether all 4 u64 words of a 32-byte key appear raw in the ELF or as
 * `lddw`/`mov64`/`mov32` immediates in `.text` (skipping the second slot of each `lddw`).
 */
export function containsRawKeyWords(elf, keyB58) {
  const raw = decodeBase58(keyB58, 32);
  if (elf.includes(raw)) return true;
  const code = textSegmentG2(elf);
  const words = [0, 8, 16, 24].map((o) => raw.readBigUInt64LE(o));
  const seen = new Set();
  for (let at = 0; at + 8 <= code.length; ) {
    const ins = readImmLoad(code, at);
    if (ins) {
      for (let i = 0; i < 4; i += 1) {
        if (ins.val === words[i]) seen.add(i);
      }
      at += ins.isLddw ? 16 : 8;
    } else {
      at += 8;
    }
  }
  return seen.size === 4;
}

/** On-chain bytes match `elf` exactly, allowing only trailing `0x00` padding. */
export function bytesMatchElf(onChain, elf) {
  const actual = Buffer.from(onChain);
  const expected = Buffer.from(elf);
  if (actual.length < expected.length) return false;
  if (!actual.subarray(0, expected.length).equals(expected)) return false;
  for (let i = expected.length; i < actual.length; i += 1) {
    if (actual[i] !== 0) return false;
  }
  return true;
}

/** Validates a G2 `release-input.json` against `g0002/spec/terms.json`. */
export function verifyG2ReleaseInput(terms, input) {
  const errors = [];
  if (!terms || terms.generation !== 'g0002') {
    errors.push('terms.json must be generation g0002');
    return errors;
  }
  if (!input || typeof input !== 'object') {
    errors.push('release build input object required');
    return errors;
  }
  errors.push(...checkReleaseInput(terms, input));

  for (const pin of ['percolatorLean', 'leanSvm']) {
    if (terms.upstream?.[pin] !== G2_UPSTREAM_PINS[pin]) {
      errors.push(`terms.upstream.${pin} differs from G2 pinned revision`);
    }
    if (input.upstream?.[pin] !== G2_UPSTREAM_PINS[pin]) {
      errors.push(`input.upstream.${pin} differs from G2 pinned revision`);
    }
  }

  const fixedReserved = new Set(
    (terms.identities ?? [])
      .filter((entry) =>
        ['TOKEN_PROGRAM', 'INCINERATOR', 'WSOL_MINT', 'ED25519_PROGRAM', 'INSTRUCTIONS_SYSVAR', 'GENESIS_HASH', 'SYSTEM_PROGRAM'].includes(entry.id),
      )
      .map((entry) => entry.value),
  );

  const requiredEntries = [
    ['CORE_PROGRAM', input.identities?.CORE_PROGRAM],
    ['ADAPTER_PROGRAM', input.identities?.ADAPTER_PROGRAM],
    ['MATCHER_PROGRAM', input.identities?.MATCHER_PROGRAM],
    ['FEED_PROGRAM', input.identities?.FEED_PROGRAM],
    ['LAUNCH_PROGRAM', input.identities?.LAUNCH_PROGRAM],
    ['DEX', input.identities?.DEX],
    ['TREASURY_OWNER', input.identities?.TREASURY_OWNER],
    ['QUOTE_MINT', input.quoteMint],
    ['PUBLISHER_0', input.publisher],
  ];
  const seen = new Set();
  for (const [label, key] of requiredEntries) {
    if (!isKey32(key) || placeholder(key)) {
      errors.push(`${label} must be a non-placeholder 32-byte public key`);
      continue;
    }
    if (G2_DRAFT_FIXTURE_KEYS.has(key)) {
      errors.push(`${label} cannot use a G2 draft fixture key`);
    }
    if (fixedReserved.has(key)) {
      errors.push(`${label} cannot collide with a fixed protocol identity`);
    }
    if (seen.has(key)) {
      errors.push(`${label} duplicates another release identity`);
    }
    seen.add(key);
  }
  return [...new Set(errors)];
}

/** Verifies embedded compiled identities in a G2 `feed` or `launch` sBPF ELF. */
export function verifyG2ElfIdentities(terms, input, role, elfBuffer) {
  const errors = [];
  const elf = Buffer.from(elfBuffer);
  if (role !== 'feed' && role !== 'launch') {
    return [`unsupported identity role: ${role}`];
  }
  let keys;
  try {
    keys = new Set(readG2KeyCalls(elf));
  } catch (err) {
    return [`${role}: ${err.message}`];
  }

  const termId = (name) => terms.identities.find((entry) => entry.id === name)?.value;
  const required =
    role === 'feed'
      ? [
          ['PUBLISHER_0', input.publisher],
          ['LAUNCH_PROGRAM', input.identities?.LAUNCH_PROGRAM],
          ['GENESIS_HASH', input.genesisHash],
          ['FEED_QUOTE_MINT', termId('FEED_QUOTE_MINT')],
          ['WSOL_MINT', termId('WSOL_MINT')],
          ['INSTRUCTIONS_SYSVAR', termId('INSTRUCTIONS_SYSVAR')],
          ['ED25519_PROGRAM', termId('ED25519_PROGRAM')],
          ['SYSTEM_PROGRAM', termId('SYSTEM_PROGRAM')],
        ]
      : [
          ['CORE_PROGRAM', input.identities?.CORE_PROGRAM],
          ['ADAPTER_PROGRAM', input.identities?.ADAPTER_PROGRAM],
          ['MATCHER_PROGRAM', input.identities?.MATCHER_PROGRAM],
          ['FEED_PROGRAM', input.identities?.FEED_PROGRAM],
          ['DEX', input.identities?.DEX],
          ['QUOTE_MINT', input.quoteMint],
          ['TREASURY_OWNER', input.identities?.TREASURY_OWNER],
          ['FEED_QUOTE_MINT', termId('FEED_QUOTE_MINT')],
          ['TOKEN_PROGRAM', termId('TOKEN_PROGRAM')],
          ['INCINERATOR', termId('INCINERATOR')],
          ['SYSTEM_PROGRAM', termId('SYSTEM_PROGRAM')],
        ];

  for (const [label, expected] of required) {
    if (!expected || !keys.has(expected)) {
      errors.push(`${role}: compiled ELF missing expected ${label} (${expected ?? 'undefined'})`);
    }
  }
  for (const fixture of G2_DRAFT_FIXTURE_KEYS) {
    if (keys.has(fixture) || containsRawKeyWords(elf, fixture)) {
      errors.push(`${role}: compiled ELF contains G2 draft fixture key ${fixture}`);
    }
  }
  return errors;
}

/**
 * Verifies a complete G2 release manifest against its build input and
 * finalized cluster observations (including trailing zero-padding check on dumped bytes).
 */
export function verifyG2ReleaseManifest(terms, build, manifest, observed) {
  const errors = [];
  errors.push(...verifyG2ReleaseInput(terms, build).map((e) => `build input: ${e}`));
  if (!manifest || typeof manifest !== 'object') {
    errors.push('manifest object required');
    return errors;
  }
  if (manifest.generation !== 'g0002') errors.push('manifest generation must be g0002');
  if (manifest.profile !== 'release' || manifest.feedProfile !== 'release') {
    errors.push('manifest must declare profile=release and feedProfile=release');
  }
  if (manifest.upgradeAuthority !== null) {
    errors.push('manifest upgradeAuthority must be null (immutable)');
  }
  if (manifest.cluster !== 'devnet' || manifest.cluster !== build.cluster) {
    errors.push('manifest cluster must be devnet and match build input');
  }
  if (manifest.genesisHash !== terms.releaseProfile?.genesis || manifest.genesisHash !== build.genesisHash) {
    errors.push('manifest genesisHash mismatch');
  }
  if (manifest.quoteMint !== build.quoteMint) errors.push('manifest quoteMint mismatch');
  if (manifest.dex !== build.identities?.DEX) errors.push('manifest dex mismatch');
  if (manifest.treasuryOwner !== build.identities?.TREASURY_OWNER) errors.push('manifest treasuryOwner mismatch');
  if (manifest.feedPublisher !== build.publisher) errors.push('manifest feedPublisher mismatch');

  for (const pin of ['percolatorLean', 'leanSvm']) {
    if (manifest.upstream?.[pin] !== G2_UPSTREAM_PINS[pin]) {
      errors.push(`manifest upstream.${pin} mismatch`);
    }
  }
  if (manifest.verification) {
    if (manifest.verification.commitment !== 'finalized') {
      errors.push('manifest verification.commitment must be finalized');
    }
    if (!manifest.verification.rpc || manifest.verification.rpc === manifest.verification.deployRpc) {
      errors.push('manifest verification requires two distinct RPC endpoints');
    }
  }

  if (!observed || typeof observed !== 'object') {
    errors.push('finalized cluster observation required');
    return errors;
  }
  if (observed.genesisHash !== build.genesisHash) errors.push('observed genesisHash differs from build input');
  if (observed.dexQuoteMint !== build.quoteMint) errors.push('observed DEX quoteMint differs from build input');
  if (observed.dexMagic !== undefined && observed.dexMagic !== CORE_MAGIC_DEX) {
    errors.push(`observed DEX magic ${observed.dexMagic} is not PDEX (${CORE_MAGIC_DEX})`);
  }
  if (observed.dexVaultPda !== undefined && observed.expectedDexVaultPda !== undefined && observed.dexVaultPda !== observed.expectedDexVaultPda) {
    errors.push('observed DEX vaultPda mismatch');
  }

  for (const role of G2_ROLES) {
    const idKey = `${role.toUpperCase()}_PROGRAM`;
    const expectedId = build.identities?.[idKey];
    const obs = observed.executables?.[role];
    if (!expectedId || manifest.programs?.[role] !== expectedId || obs?.programId !== expectedId) {
      errors.push(`${role}: program ID mismatch`);
    }
    if (obs?.upgradeAuthority !== null) {
      errors.push(`${role}: observed upgradeAuthority must be null`);
    }
    if (obs?.owner !== undefined && obs.owner !== BPF_LOADER_UPGRADEABLE) {
      errors.push(`${role}: observed owner is not BPFLoaderUpgradeable`);
    }
    if (obs?.executable !== undefined && obs.executable !== true) {
      errors.push(`${role}: observed account is not executable`);
    }
    if (typeof obs?.localElfBase64 !== 'string' || typeof obs?.elfBase64 !== 'string') {
      errors.push(`${role}: missing elfBase64 or localElfBase64`);
      continue;
    }
    const localElf = Buffer.from(obs.localElfBase64, 'base64');
    const onChainElf = Buffer.from(obs.elfBase64, 'base64');
    if (localElf.toString('base64') !== obs.localElfBase64 || onChainElf.toString('base64') !== obs.elfBase64) {
      errors.push(`${role}: invalid base64 executable`);
      continue;
    }
    if (!bytesMatchElf(onChainElf, localElf)) {
      errors.push(`${role}: on-chain bytes differ from local ELF (beyond trailing zero padding)`);
      continue;
    }
    const hash = sha256Hex(localElf);
    if (Object.hasOwn(G2_UPSTREAM_PINS.elfSha256, role) && hash !== G2_UPSTREAM_PINS.elfSha256[role]) {
      errors.push(`${role}: upstream executable hash differs from qualified G2 pin`);
    }
    if (manifest.sha256?.[role] !== hash) {
      errors.push(`${role}: manifest sha256 mismatch (${manifest.sha256?.[role]} != ${hash})`);
    }
    if (build.sha256?.[role] !== hash) {
      errors.push(`${role}: build sha256 mismatch`);
    }
    if (manifest.programData && !manifest.programData[role]) {
      errors.push(`${role}: manifest missing programData address`);
    }
    if (manifest.signatures && (!manifest.signatures[role]?.deploy || !manifest.signatures[role]?.removeAuthority)) {
      errors.push(`${role}: manifest missing deploy or removeAuthority signature`);
    }
    if (manifest.verification?.contextSlot?.[role] !== undefined && manifest.verification?.minimumSlot !== undefined) {
      if (!(manifest.verification.contextSlot[role] > manifest.verification.minimumSlot)) {
        errors.push(`${role}: verification contextSlot must exceed minimumSlot`);
      }
    }
    if (role === 'feed' || role === 'launch') {
      errors.push(...verifyG2ElfIdentities(terms, build, role, localElf));
    }
  }
  return errors;
}
