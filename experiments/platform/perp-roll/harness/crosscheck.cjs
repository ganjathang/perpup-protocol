// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// Optional independent size check: decode the harness's signed roll transaction with
// @solana/web3.js, re-serialize it and compare byte for byte.
// Usage: node harness/crosscheck.cjs <directory containing node_modules/@solana/web3.js> <hex file>
const path = require("path");
const fs = require("fs");
const [, , web3Dir, hexFile] = process.argv;
const pkgDir = path.join(web3Dir, "node_modules", "@solana", "web3.js");
const web3 = require(pkgDir);
const wire = Buffer.from(fs.readFileSync(hexFile, "utf8").trim(), "hex");
const tx = web3.VersionedTransaction.deserialize(wire);
const again = Buffer.from(tx.serialize());
const m = tx.message;
const lookups = m.addressTableLookups.reduce((n, l) => n + l.writableIndexes.length + l.readonlyIndexes.length, 0);
const report = {
  web3Version: require(path.join(pkgDir, "package.json")).version,
  harnessBytes: wire.length,
  web3Bytes: again.length,
  identical: Buffer.compare(wire, again) === 0,
  version: m.version,
  signatures: tx.signatures.length,
  requiredSignatures: m.header.numRequiredSignatures,
  instructions: m.compiledInstructions.length,
  staticKeys: m.staticAccountKeys.length,
  lookupTables: m.addressTableLookups.length,
  lookupKeys: lookups,
  underLimit: again.length <= 1232,
};
console.log(JSON.stringify(report, null, 2));
if (!report.identical || !report.underLimit || report.requiredSignatures !== 1) process.exit(1);
