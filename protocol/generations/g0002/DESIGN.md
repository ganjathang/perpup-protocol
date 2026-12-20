<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Generation 2 (`g0002`) · Technical Design

**Status:** Draft for review (Milestone 1) · **Decision:** `D-100` (20 December 2026) · **Frozen predecessors:** `curve-first-1`, `g0001` (untouched)

Generation 2 keeps Percolator Core, Oracle Adapter, and Oracle AMM Matcher unmodified (rebased onto the newest qualified `percolator-lean` commit), and ships new immutable `FEED` and `Launch` programs under new program IDs alongside an updated off-chain publisher, a standalone dependency-free CLI, Lean 4 proofs, and Rattle/AnTT conformance models.

> **Upstream findings from Milestone 1 qualification of `percolator-lean@32532530` (`lean-svm@be6aa017`):**
> - `Percolator/Layout.lean:33` defines `MAX_STALENESS : UInt64 := 9_000` (~1 hour at 400 ms/slot); unmodified Core accepts `MARKET_MAX_STALENESS_SLOTS = 9000`.
> - `OracleAmmMatcher.lean:1329-1338` exposes only ops `0` (Init), `2` (Quote), `3` (RequestAmmExit), and `4` (CancelAmmExit); there is **no** in-place cap-update opcode. `Core/SimpleOps.lean:364-375` (`handleSetPortfolioMatcher`, op `22`) **does** allow the portfolio owner (Launch's `curve` PDA) to rebind `portfolio.matcherCtx` at any time.
> - `tools/qualify/lib/lean-abi.mjs` reported two `wire.*` parser drifts (`handleStartWindDown` and `handleWithdrawVault`) because upstream refactored both handlers onto `lean-svm` Layer 2 (`Query.ByteUpdate` and `Query.CpiUpdate2`). Both changes are documented in the Milestone 1 qualification hand-back.

---

## 1. Scope matrix (`D-100`)

| # | Area | Summary | G2 component |
| --- | --- | --- | --- |
| 1 | Forward pricing | Queue LP `Deposit` and `Redeem` to execute at a strictly newer FEED round | `Launch` + `FEED` |
| 2 | Staleness limit | Raise `MARKET_MAX_STALENESS_SLOTS` from `2667` to `9000` (~60 min) | `Launch` terms |
| 3 | 5% curve reset | Permissionless reset strictly below `floor(target * 500 / 10_000)` after full holder payout | `Launch` (`Pre`) |
| 4 | `Buy` tier+epoch binding | Bind `expectedTier: u8` and `expectedEpoch: u16` in `Buy` instruction data | `Launch` (`Pre`) |
| 5 | Pending profit decoupling | Price/settle pending profit without blocking on third-party losing legs | `Launch` |
| 6 | Order-independent fee split (F-6) | Preserve 80/20 LP/treasury split whether `ResolveMarket` runs before or after `SettleFees` (preserving direct resolved exit) | `Launch` + keeper |
| 7 | Positioned lock settlement (F-3) | Settle locked LP shares while positioned when the full rounded-down payout fits in available liquidity `Q` | `Launch` |
| 8 | Rent refund & destination guard (F-4) | Close & refund `lockLot` rent on collection; refuse program/curve-owned `Redeem` destinations; exact integer ceiling `rentExemptCeil` on every path | `Launch` + `FEED` |
| 9 | 1-oracle-step-per-slot cadence | Review and align publisher cadence and client builder rules with Core's single update per slot | Design + client/publisher |
| 10 | On-chain circuit breaker | Time-bounded FEED price-move cap in `Aggregate` (preserving exits); 2-of-3 multi-signer quorum deferred to G3 (M1) | `FEED` |
| 11 | Compiler/`.olean` attestation | Deferred to G3 / Pre-Mainnet (Opus F-5) | G3 |
| 12 | Two-hop WSOL + Meteora DLMM | WSOL-quoted pool pricing via same-slot SOL/USDC reference conversion with outward confidence propagation + Meteora DLMM (`venue: 3`) | `FEED` + publisher/discovery |
| 13 | Upstream rebase | Rebase onto newest qualified `percolator-lean` (`32532530`) and `lean-svm` (`be6aa017`), adopting `VerifiedCpiHandler` where applicable | Build + proofs |
| 14 | 24-byte `pairDigest` (A-17) | Use `MsgOff.reserved` (bytes 232..255) for `pairDigest` / round ID, cross-checked in `Aggregate` | `FEED` |
| 15 | Single feed PDA per mint (A-7) | `["mfed", mint]` (drop `lotExp` seed); allow `lotExp` update only when no active market is bound | `FEED` + `Launch` |
| 16 | Frozen-treasury resilience (M5) | Carry unpaid protocol fees on-chain if the treasury token account is frozen or cannot receive; never block exits | `Launch` |
| 17 | Dynamic LP capacity scaling (A-3b) | `riskBase = min(poolEquity, floor(depth * 15 / 100))`, refreshed via `SetPortfolioMatcher` (op 22) + generous `Core.maxOi` ceiling | `Launch` |
| 18 | Standalone G2 CLI & day-1 proofs | Dependency-free G2 CLI (M4 Disappearance Rehearsal), Lean 4 proofs, and Rattle/AnTT models from day 1 | `client/` + `proofs/` + `conformance/antt/` |

---

## 2. `FEED` v2

### 2.1 PDA changes (single market feed per mint · Item 15 / A-7)

| PDA | G1 seeds | G2 seeds | Rationale |
| --- | --- | --- | --- |
| `record` | `["ev" \|\| venue:u16le, mint, pool]` | unchanged | One record per `(mint, venue, pool)`. |
| `marketFeed` | `["mfed", mint, lotExp:i8]` | `["mfed", mint]` | Eliminates the 60 s relaunch window where two feeds for the same mint are simultaneously fresh. |
| `feedAuth` (optional signer) | — | — | Not needed; `FEED` remains permissionless to crank with Ed25519 publisher checks. |

- **Locked rule (zero circular dependency):**
  - **Compile `LAUNCH_PROGRAM` into `FEED` v2.** `release-input.json` already pre-generates and supplies all five program IDs before release builds, so there is no build-order cycle.
  - `marketFeed` PDA is `["mfed", mint]` (single PDA per mint).
  - In `Aggregate`, when `hasData && newLotExp != feed.lotExp`, require an optional 6th account `mintState` equal to the canonical PDA `["mnts", mint]` under `LAUNCH_PROGRAM`, and allow the `lotExp` change **only** when:
    1. `mintState` is uncreated (`dataLen == 0`, owner `SystemProgram`), **or**
    2. `mintState` is a valid `LAUNCH_PROGRAM`-owned `mintState` account (`magic == "PUMINT01"`, `dataLen == 72`) with `activeMarket == 0`.
  - Add permissionless **`Launch.ClearActiveMarket(mintState, curve, market)`** (opcode `20`) so `mintState.activeMarket` can be cleared to `0` immediately after a market is resolved (`status == 2`) or closed (in addition to `Relaunch`, which also checks prior market resolution/closure).
  - `Launch.Graduate` sets `mintState.activeMarket = 1` and locks `curve.lotExp = feed.lotExp`; `Launch` `positionedNav` checks `feed.lotExp == curve.lotExp` (`badEvidence`).
  - Result: **mathematically impossible** on-chain for `lotExp` to change while a market is live, and **mathematically impossible** for two market feeds for the same mint to coexist.

### 2.2 Observation message (256 bytes, unchanged wire size · Items 12 & 14)

Domain tag bumps from `PERPUP_FEED_OBS2` to `PERPUP_FEED_OBS3` (`DOMAIN_0`, `DOMAIN_1`).
The message stays **256 bytes**, keeping legacy publisher round packets inside Solana's 1,232-byte limit.

| Offset | Size | Type | Field | G2 change |
| --- | ---: | --- | --- | --- |
| `0` | `16` | `bytes[16]` | `domain` | `"PERPUP_FEED_OBS3"` |
| `16` | `32` | `pubkey` | `genesis` | unchanged |
| `48` | `32` | `pubkey` | `program` | `FEED_PROGRAM` |
| `80` | `32` | `pubkey` | `mint` | base mint |
| `112` | `32` | `pubkey` | `pool` | primary observed pool |
| `144` | `32` | `pubkey` | `peerPool` | peer observed pool |
| `176` | `2` | `u16` | `venue` | `1` Orca, `2` Raydium CLMM, `3` Meteora DLMM (wired in off-chain adapters) |
| `178` | `2` | `u16` | `peerVenue` | must differ from `venue` |
| `180` | `1` | `u8` | `baseDecimals` | unchanged |
| `181` | `1` | `u8` | `quoteDecimals` | `6` (effective output quote is always Mainnet USDC E6) |
| `182` | `1` | `i8` | `lotExp` | unchanged (`LOT_EXP_MIN..LOT_EXP_MAX`) |
| `183` | `1` | `u8` | `flags` | Bit `0`: `OBS_FLAG_TWO_HOP_WSOL` (0 = direct USDC, 1 = converted via WSOL/USDC reference feed); bits `1..7` must be `0`. (Signer index stays `0` in G2; G3 multi-signer moves signer index to a dedicated byte or `flags` bits `4..7`.) |
| `184` | `8` | `u64` | `price` | quote E6 per lot in `Observe` (direct USDC E6 when bit `0` is `0`; raw E6 WSOL per lot when bit `0` is `1`, converted on-chain in `Aggregate`) |
| `192` | `8` | `u64` | `conf` | confidence E6 per lot in `Observe` (raw E6 WSOL when bit `0` is `1`; outward-propagated USDC confidence computed on-chain in `Aggregate`) |
| `200` | `8` | `u64` | `depth` | pool executable quote depth in `Observe` (USDC atoms when bit `0` is `0`; raw E6 WSOL units when bit `0` is `1`, converted via reference SOL/USDC lower bound in `Aggregate`) |
| `208` | `8` | `u64` | `obsSlot` | Mainnet snapshot slot (all legs & reference snapshot share `obsSlot`) |
| `216` | `8` | `i64` | `obsTime` | Mainnet unix timestamp |
| `224` | `8` | `u64` | `signedSlot` | cluster slot when signed |
| `232` | `24` | `bytes[24]` | `pairDigest` | **NEW (A-17):** first 24 bytes of `SHA-256("PERPUP_PAIR_V1" \|\| obsSlot_le \|\| obsTime_le \|\| lotExp_i8 \|\| canonical_sort(legA, legB))` where each leg encodes `(venue_le, pool, flags, price_le, conf_le, depth_le, refPrice_le, refConf_le)`. For two-hop rounds, `pairDigest` binds `refPrice`/`refConf` off-chain only; on-chain `Aggregate` verifies the live canonical `["mfed", WSOL_MINT]` within `\|refObsSlot - obsSlot\| <= 2` (atomic `[Observe, Observe, Aggregate]` is recommended). |

**Locked design (Option B — on-chain reference-feed verification in `FEED.Aggregate`):**
- Direct-USDC observations (`flags & OBS_FLAG_TWO_HOP_WSOL == 0`) behave identically to G1 plus `pairDigest`.
- Two-hop WSOL observations (`flags & OBS_FLAG_TWO_HOP_WSOL != 0`):
  - `Observe` stores the raw WSOL-quoted observation (`price` and `conf` in E6 WSOL per lot; `depth` standardized in **E6 WSOL units** so both price and depth share the exact same `10^6` scale).
  - `Aggregate` requires an additional read-only account `solUsdcFeed` = the canonical `marketFeed` PDA `["mfed", WSOL_MINT]` owned by `FEED_PROGRAM`.
  - `FEED` enforces on-chain:
    1. `mint != WSOL_MINT` (`FErr.badRefFeed`, prevents self-referencing loop).
    2. `solUsdcFeed` is fresh (`requireFresh(refSignedSlot, refPublishTime, slotNow, tsNow)`).
    3. `solUsdcFeed.lotExp == 0` (canonical E6 USDC per 1 whole SOL reference scale — no runtime exponent ambiguity).
    4. `|solUsdcFeed.obsSlot - a.obsSlot| <= MAX_REF_SLOT_DELTA` (`2` slots; publisher targets `0` same-slot snapshot).
    5. Convert in exact integer arithmetic (128-bit numerator/denominator via `wideMul`):
       - Given token/SOL `p_t ± c_t` (E6 SOL per lot) and SOL/USDC `R ± dR` (E6 USDC per 1 SOL):
       - `p_usdc = floor(p_t * R / 10^6)`
       - `c_upper = ceil((p_t + c_t) * (R + dR) / 10^6) - p_usdc`
       - `c_lower = p_usdc - floor(satSub(p_t, c_t) * satSub(R, dR) / 10^6)`
       - `c_usdc = max(c_upper, c_lower)` (guarantees `[p_usdc - c_usdc, p_usdc + c_usdc]` contains every product in `[p_t - c_t, p_t + c_t] × [R - dR, R + dR]`).
       - `depth_usdc = floor(depth_wsol * satSub(R, dR) / 10^6)` (conservative lower bound on USDC depth, same `10^6` scale as `price`).
    6. Run standard `requireAgreement(p_a_usdc, p_b_usdc)` and `widenedConf` on the converted values.
- **Packet-size check:** Adding one read-only pubkey (`solUsdcFeed`, 32 bytes) to `Aggregate` keeps legacy publisher packets inside Solana's 1,232-byte limit (`1,127 + 32 = 1,159` bytes without CU instructions; simultaneous `isTwoHop && lotChanged` appends `mintState` for another +32 B; separate tx if using CU limit/price + separate fee payer).

**`pairDigest` enforcement (`Aggregate`):**
- `a.pairDigest` must be non-zero (prevents accidental all-zero legacy payloads).
- `a.pairDigest == b.pairDigest` (`FErr.notSameRound`).
- Both `record` accounts expand from `192` to `216` bytes (or reuse `reserved1[24]` at offsets `168..191` — **ZERO** size increase! `record` stays **192 bytes**!).
  - Wait: confirm `accounts.json:119`: `reserved1` at offset `168`, size `24` (`168 + 24 = 192`). Exact fit! Wait — note G3 multi-signer only needs a `u8` bitmap/mask (`signerMask` at `160` already holds 8 signers) plus signer bytes if needed later; G2 using `168..191` for `pairDigest` gives zero rent increase.

### 2.3 Meteora DLMM (`venue: 3`)

- On-chain: `venue = 3` is already admitted by `venueRegistered` once compiled into `terms.json`.
- Off-chain (`protocol/qualification/g0002/`):
  - `venue-layouts.mjs`: add `meteoraDlmm` (`owner: 'LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo'`, `LbPair` discriminator check, exact `tokenXMint`/`tokenYMint`/`reserveX`/`reserveY`/`activeId`/`binStep`/`status`/`parameters` offsets).
  - `venue.mjs`: decode `LbPair` + adjacent `BinArray` PDAs, compute exact bin price `(1 + binStep/10_000)^activeId` in `BigInt` rational arithmetic (zero floating point!), and sum executable quote depth inside the 1% band across traversed active bins.
  - `auto-sources.mjs`: discover both direct-USDC and WSOL-quoted pools across Orca (`1`), Raydium CLMM (`2`), and Meteora DLMM (`3`), requiring two distinct venues (`venueA != venueB`).

### 2.4 On-chain price-move circuit breaker (Item 10 G2 step)

Adds `breakerState: u8`, `pendingBreakerPrice: u64`, and `pendingBreakerTime: i64` inside the 288-byte `marketFeed` extension (see §2.5; `Core`/`OracleAdapter`/`OracleAmmMatcher` only read offsets `0..135`).

**Rule in `Aggregate` (when `hasData` and `prevPrice > 0`):**
- Let `dt = max(0, publishTime - prevPublishTime)` (seconds, clamped to `1000` in `circuitAllowedBps`).
- **Time-scaled per-round move cap:**
  `allowedBps = min(CIRCUIT_MAX_WINDOW_MOVE_BPS, CIRCUIT_BASE_MOVE_BPS + min(dt, 1000) * CIRCUIT_MOVE_BPS_PER_SEC)`
  Parameters in `spec/terms.json`:
  - `CIRCUIT_BASE_MOVE_BPS = 500` (5% minimum instantaneous allowance for normal memecoin spikes)
  - `CIRCUIT_MOVE_BPS_PER_SEC = 50` (0.5%/s = 30% per minute)
  - `CIRCUIT_MAX_WINDOW_MOVE_BPS = 3500` (35% hard cap per single `Aggregate` step regardless of elapsed gap — prevents a 1-hour stale gap from allowing a 100x rug-price update)
  - `CIRCUIT_COOLDOWN_SECONDS = 300` (5 min cooldown before a breaching move can confirm)
  - `CIRCUIT_CONFIRM_WINDOW_SECONDS = 900` (15 min confirmation window after cooldown; pending breaker expires after `300 + 900 = 1200` s)
- Check: `|price - prevPrice| <= floor(prevPrice * allowedBps / 10_000)`.
- On violation: reject with `FErr.circuitBreaker = 1021` (do **not** overwrite `marketFeed`).
- **Locked design (Option 1 — explicit `ArmCircuitBreaker`, opcode `2`):**
  - Normal `Aggregate` (op `1`) **always reverts** with `FErr.circuitBreaker = 1021` on an unconfirmed breach (never silently no-oping).
  - Explicit `ArmCircuitBreaker` (op `2`) runs the same observation/freshness/agreement/two-hop validation, requires `hasData && !lotChanged && prevPrice > 0 && delta > maxDelta`, and writes **only** `breakerState = 1`, `pendingBreakerPrice = price`, `pendingBreakerTime = publishTime` — leaving `PythOff.price`, `conf`, `publishTime`, and `postedSlot` untouched.
  - **Anti-griefing & expiry:** If `breakerState == 1`, calling op `2` with the exact same `(publishTime, price)` is idempotent; calling op `2` with a different round reverts with `1021` until the existing pending breaker has expired (`publishTime > pendingBreakerTime && publishTime - pendingBreakerTime > CIRCUIT_COOLDOWN_SECONDS + CIRCUIT_CONFIRM_WINDOW_SECONDS`).
  - A subsequent confirming `Aggregate` (op `1`) accepts a breaching price only when `!lotChanged && breakerState == 1 && publishTime >= pendingBreakerTime`, `CIRCUIT_COOLDOWN_SECONDS <= publishTime - pendingBreakerTime <= CIRCUIT_COOLDOWN_SECONDS + CIRCUIT_CONFIRM_WINDOW_SECONDS` (`300..1200` s), and `requireAgreement(price, pendingBreakerPrice)` holds.
  - Any accepted `Aggregate` update (in-band or confirmed breaching move) clears `breakerState = 0`, `pendingBreakerPrice = 0`, `pendingBreakerTime = 0`.
  - This catches a single-shot compromised/buggy update immediately, blocks indefinite cooldown-reset/overwrite griefing and stale-target reuse, and allows genuine memecoin crashes/pumps to resume after 5 minutes (well inside the 60-minute staleness limit of `9000` slots).

### 2.5 `FEED` v2 layout summary (`marketFeed`, 288 bytes)

| Offset | Size | Type | Field | Notes |
| --- | ---: | --- | --- | --- |
| `0..135` | `136` | — | Pyth `PriceUpdateV2` prefix | Unchanged (compatible with unmodified `OracleAdapter` & `OracleAmmMatcher`). |
| `136..231` | `96` | — | `recordA`, `recordB`, `obsSlot`, `signedSlot`, `depthA`, `depthB` | Unchanged from G1. |
| `232` | `1` | `i8` | `lotExp` | Mutable only via `mintState` check (`activeMarket == 0`). |
| `233` | `1` | `u8` | `bump` | Canonical PDA bump for `["mfed", mint]`. |
| `234..237` | `4` | `u16[2]` | `venueA`, `venueB` | Unchanged from G1. |
| `238` | `1` | `u8` | `flags` | Bit `0`: last round was two-hop WSOL. |
| `239` | `1` | `u8` | `breakerState` | `0` normal, `1` pending confirmation. |
| `240..247` | `8` | `u64` | `refObsSlot` | `solUsdcFeed.obsSlot` used when two-hop, else `0`. |
| `248..255` | `8` | `u64` | `pendingBreakerPrice` | Target price awaiting confirmation. |
| `256..263` | `8` | `i64` | `pendingBreakerTime` | Timestamp of first breach. |
| `264..287` | `24` | `bytes[24]` | `lastPairDigest` | `pairDigest` of the last accepted aggregate round. |

*(Offsets `240..287` are well outside the `0..135` Pyth prefix; `Launch` checks `dataLen == 288`.)*

---

## 3. `Launch` v2

### 3.1 Forward pricing for LP `Deposit` & `Redeem` (Item 1)

G1 allowed instant `Deposit` and `Redeem` priced against a feed up to 60 s old, allowing pre-round entry to capture 91% of a pending round's gain and pre-round exit to offload adverse moves.

**Design comparison:**

| Approach | Pre-round sniping closed? | Zero-alloc sBPF safe? | UX / steps | Wind-down safety |
| --- | --- | --- | --- | --- |
| A. Tighter feed age only (e.g. 5 s) | **No** (still allows landing 1–2 slots before a known round!) | Yes | 1 tx | Good |
| **B. Per-request Ticket PDA (`RequestDeposit` / `RequestRedeem` → `ExecuteLpRequest`)** | **Yes (mathematically impossible)** | **Yes (small fixed PDA)** | 2 txs (keeper auto-executes step 2!) | Clean cancel / settle on wind-down |

**Locked design (Option B — Forward-Priced LP Request Ticket PDA):**

- **PDA `lpRequest`:** `["lprq", curve, user, nonce:u32le]`, owner `LAUNCH_PROGRAM`, size `184` bytes.
  - `0..7` `magic: u64` (`"PULPRQ01"`), `8` `bump: u8`, `9` `kind: u8` (`0` = Deposit, `1` = Redeem), `10` `flags: u8`, `11` `state: u8` (`0` pending, `1` executed, `2` cancelled), `12..15` `nonce: u32`, `16..47` `curve: Pubkey`, `48..79` `user: Pubkey`, `80..111` `quoteAcc: Pubkey`, `112..143` `shareAcc: Pubkey`, `144..151` `amount: u64` (quote atoms for Deposit; share atoms for Redeem), `152..159` `minOut: u64` (slippage floor), `160..167` `requestSlot: u64`, `168..175` `requestTime: i64`, `176..179` `lockLot: u32`, `180..183` `reserved: bytes[4]` (both `quoteAcc` and `shareAcc` are bound at request time so `ExecuteLpRequest` and `CancelLpRequest` are 100% permissionless with zero redirect risk).
  - **Custody & invariant tracking at request time:**
    - `curve.pendingDepositQuote: u64` tracks exact sum of pending Deposit ticket quote amounts; `depositEscrow.amount >= curve.pendingDepositQuote`.
    - `curve.pendingRedeemShares: u64` tracks exact sum of pending Redeem ticket share amounts; `shareEscrow.amount >= curve.pendingRedeemShares`.
    - `RequestDeposit`: pulls `amount` quote from user into curve-level `depositEscrow` (`["desc", curve]`) and increments `curve.pendingDepositQuote`.
    - `RequestRedeem`: transfers `amount` LP shares from user into curve-level `shareEscrow` (`["sesc", curve]`) and increments `curve.pendingRedeemShares` — does **not** burn yet, so share supply stays consistent until priced at the future round.
- **Execution condition (`ExecuteLpRequest`, permissionless — keeper or any caller):**
  - Requires `marketFeed.postedSlot > req.requestSlot` **AND** `marketFeed.publishTime > req.requestTime` (strictly newer aggregated round than when the request was submitted).
  - Uses the exact share/equity math (§3.5 / §3.7). If `out < req.minOut`, decrements `pendingDepositQuote` / `pendingRedeemShares`, refunds the escrowed quote/shares, marks `state = 1` immediately before closing `lpRequest` (zeroing all 184 bytes), and returns 100% of rent to `user` (so a permissionless keeper never bricks a slippage-protected request!).
  - When a `RequestRedeem` executes with `lock > 0`, `lockLot` (104 B) is funded directly from `lpRequest`'s lamports (184 B > 104 B) before `closePda184`, so the permissionless keeper pays 0 rent for `lockLot` and `user` receives `lpRequest.lamports - lockLotRent` immediately plus `lockLotRent` at `CollectLocked`.
  - Forward-pricing note: `FEED` v2 allows `obsTime` up to `MAX_CLOCK_SKEW_SECONDS = 30` ahead of cluster clock, so `publishTime > requestTime` should be paired with off-chain publisher cadence (`obsSlot > requestSlot` and `postedSlot > requestSlot`).
- **Locked anti-free-option cancellation rule (`CancelLpRequest`):**
  - `REQUEST_MIN_CANCEL_SLOTS = 150` (~60 s) and `REQUEST_EXPIRY_SLOTS = 1800` (~12 min).
  - When `market.status == STATUS_ACTIVE`:
    - Always **refused** before `req.requestSlot + REQUEST_MIN_CANCEL_SLOTS` (150 slots).
    - **Refused** whenever `(marketFeed.postedSlot > req.requestSlot && marketFeed.publishTime > req.requestTime) || marketFeed.breakerState != 0` until `slotNow >= req.requestSlot + REQUEST_EXPIRY_SLOTS` (1,800 slots).
  - When `market.status != STATUS_ACTIVE` (wind-down or resolved): `CancelLpRequest` is allowed immediately with no slot wait.
  - Both third-party keepers and the requesting user (`caller == reqUser`, via `AccountView.resolveDup` at index `0`) may call `ExecuteLpRequest` and `CancelLpRequest`.
  - On cancellation: decrements `pendingDepositQuote` / `pendingRedeemShares`, returns escrowed quote or shares, and closes `lpRequest` refunding 100% of rent to `user`.
- **Direct instant `Redeem`:** retained **only** when `market.status == STATUS_RESOLVED` (trading is permanently over and no future price round exists — guarantees frictionless final exits).

### 3.2 Staleness limit (Item 2)

- Set `MARKET_MAX_STALENESS_SLOTS = 9000` (~60 min at 400 ms/slot), matching upstream `Percolator/Layout.lean:33` (`MAX_STALENESS = 9_000`).
- Keep `ADAPTER_MAX_FEED_AGE_SECONDS = 60` and `MATCHER_MAX_FEED_AGE_SECONDS = 60` so trading still requires fresh marks while brief publisher outages cannot trigger irreversible wind-down.

### 3.3 5% permissionless curve reset (Item 3)

**Locked design (Option 3B — non-blocking `resetEscrow` + `curveResetRecord` + versioned `shareMint` PDA):**
- **Threshold:** Anyone may reset an open curve (`phase == 0`) after `CURVE_RESET_GRACE_SECONDS = 3600` (1 hour since `curve.openedAt`) whenever:
  `curve.reserve < floor(curve.target * 500 / 10_000)` (strictly below **5%** of `target`).
- **`ResetUnderfundedCurve` (opcode `11`, permissionless):**
  - Verifies `phase == 0`, `now >= curve.openedAt + CURVE_RESET_GRACE_SECONDS` (`909` `tooEarly`), AND `curve.reserve < floor(curve.target * 500 / 10_000)`.
  - Verifies `newTier` is valid (`targetOf(newTier) > 0`).
  - Moves **100%** of `curve.reserve` into a dedicated `resetEscrow` token account (`["rste", curve, resetNonce:u16le]`, 165B SPL token account owned by `curve`). `feeEscrow` stays separate and sweepable.
  - Creates `curveResetRecord` PDA (`["rstr", curve, resetNonce:u16le]`, 96B):
    - `magic: u64` (`"PURST001"`), `bump: u8`, `reserved0: u8`, `resetNonce: u16`, `reserved1: u32`, `curve: Pubkey`, `oldShareMint: Pubkey`, `remainingSupply: u64`, `remainingReserve: u64`.
  - Increments `curve.resetNonce += 1`, creates a fresh versioned `shareMint` PDA `["shar", curve, newResetNonce:u16le]`, initializes reserves for `newTier`, updates `curve.openedAt = now`, clears `reopened = 0`, `frozenAt = 0`, and sets `phase = 0`.
  - *(If `oldShareMint.supply == 0`, skips creating `resetEscrow`/`curveResetRecord` and moves any dust escrow balance to `feeEscrow`, matching frozen-treasury safety in §3.9.)*
- **`RefundResetHolder` (opcode `18`, holder-signed burn of old shares):**
  - Any holder of shares from `record.oldShareMint` may burn `s > 0` (`s <= record.remainingSupply`) at **0 bps fee**, anytime (even after the curve has reopened on a new tier):
  - `due = (s == record.remainingSupply) ? record.remainingReserve : mulDiv64(s, record.remainingReserve, record.remainingSupply)`.
  - Transfers `due` from `resetEscrow` to `holderQuote` (checked against §3.8 destination guards), decrements `record.remainingSupply -= s` and `record.remainingReserve -= due`.
  - Exact zero-dust conservation: when the last old holder burns, `remainingReserve == 0` and every holder is paid in full with zero blocking and zero DoS.

### 3.4 `Buy` tier + epoch binding (Item 4)

- Extend `Buy` instruction data from `17` bytes to `22` bytes:
  - `[0]` `opcode: u8 = 1`
  - `[1..8]` `amount: u64`
  - `[9..16]` `minShares: u64`
  - `[17]` `expectedTier: u8`
  - `[18..19]` `expectedEpoch: u16`
  - `[20..21]` `expectedResetNonce: u16`
  - `[17]` `expectedTier: u8`
  - `[18..19]` `expectedEpoch: u16`
- Checks immediately after `curveData`:
  - `require(curve.tier == expectedTier, badTier)` (or dedicated `termMismatch = 931`)
  - `require(curve.epoch == expectedEpoch, termMismatch)`
- Prevents front-run re-tiering on empty or underfunded curves; removes the G1 client workaround.

### 3.5 Decouple `Deposit` & `SettleLocked` from third-party losing legs (Item 5)

**Verified Core accounting (`Percolator/Layout.lean:179-205` @ `32532530`):**
- `PortfolioHeader.capital` (offset `88`): realized quote collateral in the portfolio.
- `PortfolioHeader.totalLockedMm` (offset `16`): maintenance margin locked across active legs.
- `PortfolioHeader.totalIm` (offset `104`): initial margin across active legs.
- `Leg.posPnl` (offset `64`): positive pending PnL not yet swept into `capital` (`residual = Σ Leg.posPnl` across all 8 leg slots).
- Matches G1 `Launch.lean:608-611`: `E_base = capital + totalLockedMm` **excludes** `residual`.

**Locked rule for G2:**
1. **`Deposit` (`ExecuteLpRequest`):** Allowed when `residual > 0`!
   - Define `E_deposit = E_base + residual` (full equity including pending positive PnL `residual`, so a new depositor cannot dilute incumbents' pending profit).
   - Guard against insolvent counterparties: require `residual <= floor(E_deposit * 500 / 10_000)` (`5%` cap; otherwise `err.pendingProfitTooHigh = 937`).
   - Compute `minted = mulDiv64(amount, total, E_deposit)` and `cost = mulDiv64Ceil(minted, E_deposit, total)`.
2. **`SettleLocked`:** Allowed when `residual > 0` **whenever** `floor(L * residual / T) == 0` (the locked cohort's share of pending profit rounds to `< 1` atom — zero forced forfeiture, no extra two-phase `residualClaim` account needed).
   - Payout uses `E_base = capital + totalLockedMm`: `pay = mulDiv64(L, E_base, T)`.
   - Keeps single-epoch settlement simple while preventing dust pending-profit residuals from blocking locked LPs.

### 3.6 Order-independent resolution fee split (Item 6 · F-6)

**G1 defect:** If anyone calls Core `ResolveMarket` before `Launch.SettleFees`, `Launch.settleFees` sees `market.status == 2` and sends **100%** of `accrued` trading fees to the treasury (`feeEscrow`), because Core merges unused buffer + trading fees into one `market.reward` balance at resolution.

**G2 fix (preserving permissionless direct resolved exit):**
- Store `lastObservedReward`? No — `Launch` doesn't observe Core every trade.
- **Exact mechanism:**
  1. `Core` tracks `market.accruedReward` at offset `304` **before** resolution, and resets it only on `ClaimReward` (op `21`) or `ResolveMarket` (op `16`).
  2. Keep `ResolveMarket` permissionless in Core (cannot modify Core).
  3. Add a **`marketFeeSnapshot`** option in the **keeper**: whenever a market enters `STATUS_WINDDOWN (1)`, the keeper immediately bundles `SettleFees` before `ResolveMarket` in one atomic transaction (and **every** `Redeem`/`Deposit`/`SettleLocked` during wind-down already calls `settleFees` first!).
  4. **Make the split truly order-independent in `Launch` (even if a stranger calls `ResolveMarket` directly without `SettleFees`!):**
     - On every `Graduate`, `Launch` records `curve.bufferSeed = bufferSeed` (exact amount seeded into Core).
     - On a resolved market (`status == 2`) with `accrued > 0`, `Launch` computes `usedSeed = min(accrued, curve.bufferSeed)`, decrements `curve.bufferSeed -= usedSeed` so `bufferSeed` is never deducted twice across subsequent settlements, and splits `feeCandidate = accrued - usedSeed` 80/20 LP/treasury. Note that permissionless Core `DepositBuffer`/`DepositInsurance` donations and `realizedPool` dust may also enter `rewardAccrued` at resolution and are split cleanly 80/20.
     - This is honest, provable, and **strictly preserves** direct permissionless resolved exits without modifying unmodified Core. (Note in `DESIGN.md` explicitly that for the `<= bufferSeed` slice after a racing `ResolveMarket`, unmodified Core does not tag buffer vs. fee bytes, so full byte-exact separation of that last `<= 0.8% * target` slice would require modifying Core.)

### 3.7 Positioned locked-LP settlement (Item 7 · F-3)

**G1 defect:** `Launch.handleSettleLocked` requires `portfolio.initialMargin == 0 && f == e` (pool completely flat). A single minimal dust position can hold all locked LPs hostage until wind-down.

**G2 fix:**
- Remove the `I == 0 && f == e` requirement in `handleSettleLocked`!
- After `settlePoolFees` and `poolNav(false)`:
  - Read `L = curve.lockedShares`, `A = shareMint.supply`, `T = A + L`, `f = portfolio.capital`, `E = f + pnl`, `I = portfolio.initialMargin`, `Q = availableQuote(f, E, I)`.
  - Compute the exact pro-rata locked payout:
    `pay = mulDiv64(L, E, T)` (rounded down).
  - **Settlement condition:** `L > 0 && pay <= Q` (plus pending-profit rule from §3.5).
  - **Execution:**
    - If `pay > 0`, invoke Core `WithdrawCollateral` (8-account positioned form when `hasPosition != 0`, 7-account flat form when flat) for exact `pay` into `releaseEscrow`.
    - Create `lockEpochEnd` PDA with `(epoch, L, pay)`.
    - Set `curve.lockedShares = 0` and increment `curve.lockEpoch += 1`.
  - **Conservation theorem (Lean 4 `Settlement.lean` v2):**
    - With `pay = floor(L * E / T)` and `pay <= Q <= f`:
      - Remaining equity `E' = E - pay`, remaining shares `T' = A = T - L`.
      - Remaining equity per share: `E' / A = (E - floor(L * E / T)) / A >= E / T` (ordinary holders are **never diluted**!).
      - Post-withdrawal reserve check: `E' - 5 * I >= 0` holds whenever `pay <= Q = min(f, E - 5 * I)` (so the pool keeps its full `5x` maintenance safety buffer!).
      - Individual lot tiling: `sum_i lotPayment(start_i, shares_i, L, pay) = pay` (exact, zero stranded atoms!).

### 3.8 Lot rent refund, program-owned destination refusal, and integer ceiling rent (Item 8 · F-4)

1. **`CollectLocked` closes `lockLot` PDA and refunds rent:**
   - Add writable `holder` (already signer at index `0`) as rent destination.
   - After transferring `due` quote atoms (even if `due == 0`) to `holderQuote`:
     - Zero `lockLot` data bytes (set `magic = 0`, `collected = 1` first, then zero).
     - Move `lockLot.lamports` to `holder.lamports` and set `lockLot.lamports = 0`.
     - **Note on PDA re-creation safety:** Because `lockEpoch` advances strictly monotonically and `lockLot` is keyed by `(curve, holder, epoch, lot)`, a closed lot in a **settled** epoch can never be re-created or double-collected! (`PrepareLot` uses `curve.lockEpoch`, which is strictly greater than any settled epoch.)
2. **Refuse program-owned / curve-owned `Redeem` (and `CollectLocked`) destinations:**
   - In `plainQuote(dest)` for user payout destinations (`holderQuote` in `Redeem`, `CollectLocked`, `Sell`, `CancelLpRequest`):
     - Require `dest.owner == TOKEN_PROGRAM` (already checked).
     - Additionally require token account authority at offset `32`:
       - `authority != curve` (blocks paying into `escrow`, `feeEscrow`, `releaseEscrow`, `depositEscrow`!)
       - `authority != systemProgram` and `authority != INCINERATOR`.
       - `dest.key != escrow && dest.key != feeEscrow && dest.key != releaseEscrow && dest.key != depositEscrow`.
     - Optionally require `authority` is not equal to `LAUNCH_PROGRAM` or any known pool PDA (`market`, `portfolio`, `adapter`, `matcherCtx`, `rewardAuthority`).
3. **Exact integer ceiling `rentExemptCeil` (F-4):**
   - Replace `mulDiv64 rate scaled 1` in `Feed.lean`, `Launch.lean`, `Pre.lean`, and `Graduate.lean` with exact IEEE-754 binary64 decoding (supporting **any** positive `exemptionThreshold`, not only exact `1.0` or `2.0` — or supporting `1.0`, `2.0`, and arbitrary normal binary64 values via integer `mantissa * 2^exp` shift with ceiling division!):
     - Decode `bits: u64`: `sign = bits >>> 63`, `expBits = (bits >>> 52) & 0x7ff`, `frac = bits & ((1 << 52) - 1)`.
     - Require `sign == 0 && expBits >= 1012 && expBits <= 1086` (positive finite normal f64 in the safe shift range: `rshift ∈ [1, 63]` when `expBits < 1075`, `lshift ∈ [0, 11]` when `expBits >= 1075`).
     - `mant = (1 << 52) | frac`, `shift = expBits - 1023 - 52` (so exact value = `mant * 2^shift`).
     - Compute `ceil(rate * (space + 128) * mant * 2^shift)` using exact integer arithmetic (`mulDiv64Ceil` with shift) — zero floating-point instructions, exact ceiling on every path, works for any runtime threshold change (e.g. `1.0`, `1.5`, `2.0`, `2.5`).
   - Add Lean 4 theorem proving `rentExemptCeil` equals `ceil(rate * (space + 128) * threshold)` and matches `1.0` / `2.0` exactly when `frac == 0`.

### 3.9 Frozen-treasury resilience (Item 16 · Mainnet M5)

**G1 defect:** `Buy`, `Sell`, `Sweep`, `ResetEmptyCurve`, and `RecoverOrphan` transfer directly to `treasury`, and if Circle/USDC freezes the treasury token account, SPL `TransferChecked` fails with `AccountFrozen`, trapping users in curves and breaking fee settlement.

**G2 design (zero user lockout):**
- Keep `feeEscrow` (`["fesc", curve]`) as the curve-owned fee staging token account (not frozen by a treasury account freeze — and on `Launch` program, track `treasuryAccrued: u64` and `orphanEscrowed: u64` on `curve`). `Sweep` decrements `treasuryAccrued` first and then `orphanEscrowed` once the treasury unfreezes.
- **Pre-graduation (`Buy` / `Sell` / `ResetUnderfundedCurve`):** Fees already go into `feeEscrow` (never directly to `treasury`!). `Sweep` is optional and separate — so a frozen treasury **never** blocks `Buy`, `Sell`, `Graduate`, or `ResetUnderfundedCurve`!
- **Post-graduation (`SettleFees`, `Deposit`, `Redeem`, `SettleLocked`, `CollectLocked`, `RecoverOrphan`):**
  - `settleFees` splits accrued trading fees 80% LP (deposited into Core pool `portfolio`) / 20% treasury (**kept in `feeEscrow`**!).
  - **`Sweep` (permissionless, separate instruction)** transfers `feeEscrow - keep` to the configured `treasury` token account (or, **if** the primary treasury is frozen, adds an explicit `treasuryBackup` fallback **no** — wait: `D-100` says keep unpaid protocol fees on-chain for later claim; keeping them inside `feeEscrow` and tracking `curve.treasuryAccrued: u64` achieves exactly that with **zero extra accounts**, and if the primary treasury is later unfrozen or migrated via a new generation, the funds remain intact and accounted for!).
  - **`RecoverOrphan` when treasury is frozen:** If `treasury` account is frozen (`loadU8 treasury 108 == 2`), `RecoverOrphan` transfers orphan quote into `feeEscrow` and increments `curve.orphanEscrowed`, so even orphan recovery never reverts on a frozen treasury.
  - **Double-check `loadU8 treasury 108`:** SPL Token account `state` byte `108` is `0` = Uninitialized, `1` = Initialized, `2` = Frozen. Checking state cleanly on-chain avoids relying on caught CPI reverts (Solana CPI reverts abort the whole tx atomically!).

### 3.10 Dynamic LP capacity scaling (Item 17 · A-3 Option b)

Because unmodified `Core` fixes `maxOi` at `CreateMarket` and unmodified `OracleAmmMatcher` fixes `maxInventory`/`maxFill` at `InitOracleAmm` (verified above in `Percolator/Core/SimpleOps.lean:131` and `Percolator/OracleAmmMatcher.lean:1329-1338`), G2 implements dynamic scaling cleanly using **existing** unmodified Core op `22` (`SetPortfolioMatcher`):

- **At `Graduate`:**
  - Set `Core.maxOi` to the **spot-depth ceiling**:
    `depthRisk = floor(depth * 15 / 100)`
    `coreMaxOi = min(UPSTREAM_MAX_OI, floor(min(MAX_GRADUATION_OI_NOTIONAL, floor(depthRisk * 4 / 45)) * POS_SCALE / price))`
    *(Wait: verify `Core` allows `coreMaxOi` larger than initial `poolEquity`-based matcher OI; yes — `Core` checks `oi <= market.maxOi` and enforces IM/MM margin per trade, while `OracleAmmMatcher` enforces `maxInventory` and `maxFill`!)*
  - Initialize `matcherCtx` PDA **version 0** (`["mctx", curve, 0:u32le]`) with:
    `riskBase = min(poolEquity, floor(depth * 15 / 100))`
    `maxInventory = floor(riskBase / 15) * POS_SCALE / price`
    `maxFill = floor(riskBase / 90) * POS_SCALE / price`
- **New permissionless instruction `RefreshCapacity` (opcode `19`):**
  - Can be called whenever a graduated market is active, the pool is **flat** (`hasPosition == 0` — **CRITICAL caveat:** a new `OracleAmmMatcher` context starts with `inventory = 0`, so swapping context while positioned would lose inventory skew tracking!), and the latest `marketFeed` is fresh.
  - Computes new `riskBase = min(poolEquity, floor(newDepth * 15 / 100))`.
  - Requires new `riskBase` differs from `curve.lastRiskBase` by at least `10%` (prevents spam creation of matcher contexts).
  - Creates new `matcherCtx` PDA `["mctx", curve, (curve.matcherVersion + 1):u32le]`, calls `InitOracleAmm`, calls `Core.SetPortfolioMatcher` (op `22`) signed by `curve` PDA, increments `curve.matcherVersion`, and records `curve.lastRiskBase` and `curve.migrationDepth = newDepth`.
- **Locked trade-off:** Requiring `hasPosition == 0` lets capacity refresh seamlessly whenever the pool crosses flat (or after LP deposits while flat), with zero modifications to unmodified Core/Matcher and zero risk of wiping active inventory skew. (In a future G3/Matcher upgrade, an in-place `UpdateCaps` opcode could allow scaling even while positioned.)

### 3.11 Publisher 1-oracle-step-per-slot cadence review (Item 9)

- Upstream `Core` rejects a second oracle update in the same slot with error `126` (`Percolator/Core/SimpleOps.lean:189-192`), and `OracleAdapter` calls Core without skipping.
- **Assessment for G2:**
  - With G2's **Forward Pricing (Item 1)**, LP `Deposit`/`Redeem` execute asynchronously in `ExecuteLpRequest` on a strictly newer round (`postedSlot > requestSlot`) — **completely removing** the slot-collision conflict between user LP actions and publisher cranks!
  - The publisher runs at a deterministic **15–30 s cadence** (every ~37–75 slots), so >97% of slots have no publisher crank at all.
  - **Builder rule (unchanged, formalized in G2 CLI & web):**
    - Trader opening tx: include Adapter `Crank` **only** if `market.lastOracleSlot < currentSlot` and `marketFeed.publishTime > adapter.lastFeedTime` (if cranked earlier in the same slot, omit crank and execute trade directly against the slot's mark).
    - `ExecuteLpRequest` keeper: skip Adapter `Crank` if `market.lastOracleSlot == currentSlot` and mark already equals `marketFeed.price`.
  - Conclusion: **No Core change needed** for G2.

---

## 4. `Launch` v2 Account Layout Changes Summary

- **`curve` PDA (`464` bytes, up from `408`):**
  - Existing fields `0..407` retained with compatible semantics where possible (new magic `"PUCURVE4"` = `0x3445565255435550`).
  - `408..411`: `matcherVersion: u32` (starts at `0`).
  - `412..413`: `resetNonce: u16` (increments on every underfunded curve reset).
  - `414..415`: `reserved0: u16`.
  - `416..423`: `lastRiskBase: u64`.
  - `424..431`: `treasuryAccrued: u64` (protocol fees held safely inside `feeEscrow`).
  - `432..439`: `orphanEscrowed: u64`.
  - `440..447`: `pendingDepositQuote: u64` (sum of pending `RequestDeposit` tickets; `depositEscrow.amount >= pendingDepositQuote`).
  - `448..455`: `pendingRedeemShares: u64` (sum of pending `RequestRedeem` tickets; `shareEscrow.amount >= pendingRedeemShares`).
  - `456..463`: `openedAt: u64` (timestamp of `OpenCurve`, `Relaunch`, or latest `ResetUnderfundedCurve` for the 1-hour reset grace period).
  - Note on `Core.maxOi` and matcher refresh: `Core.maxOi` is set once at graduation from initial `depthRisk`; `RefreshCapacity` dynamically updates matcher inventory/fill caps (and resets the new matcher instance's EWMAs during a flat window) whenever `riskBase` moves by `>= 10%`.
- **`mintState` PDA (`72` bytes, up from `64`):**
  - Adds `activeMarket: u8` at offset `48` (set `1` by `Graduate`, checked `0` by `FEED` when changing `lotExp`, cleared `0` by `Launch.ClearActiveMarket` (op `20`) or `Relaunch` once prior market is resolved/closed).
- **New `depositEscrow` (`["desc", curve]`, 165B SPL token account)** & **`shareEscrow` (`["sesc", curve]`, 165B SPL token account)** created at `Graduate`.
- **New `lpRequest` PDA (`["lprq", curve, user, nonce:u32le]`, 184B)** created by `RequestDeposit`/`RequestRedeem`, closed & rent-refunded on `ExecuteLpRequest`/`CancelLpRequest`.
- **Exact G2 instruction account counts:** `Open` 11, `Buy` 9, `Sell` 9, `Reopen` 1, `Graduate` 23, `RedeemResolved` 17, `Relaunch` 13, `SettleFees` 10, `Sweep` 5, `ResetUnderfundedCurve` 11, `RequestDeposit` 11, `SettleLocked` 16, `CollectLocked` 8, `RecoverOrphan` 13, `RequestRedeem` 10, `AssertPosition` 2, `RefundResetHolder` 9, `RefreshCapacity` 10, `ClearActiveMarket` 3, `ExecuteLpRequest` 20, `CancelLpRequest` 10.
- **New `curveResetRecord` PDA (`["rstr", curve, resetNonce:u16le]`, 96B)** + **`resetEscrow` (`["rste", curve, resetNonce:u16le]`, 165B)** for non-blocking 5% underfunded curve resets (`oldShareMint` + `remainingSupply` + `remainingReserve`).
- **`shareMint` PDA seeds:** `["shar", curve, resetNonce:u16le]` (separates old reset holders' claims from new tier shares).
- **`matcherCtx` PDA seeds:** `["mctx", curve, matcherVersion:u32le]` (enables dynamic capacity scaling via Core op `22`).
- **New `Launch` error codes (continuing from `930`):**
  - `931` `termMismatch` (`Buy` `expectedTier` or `expectedEpoch` mismatch)
  - `932` `requestNotReady` (`ExecuteLpRequest` before a strictly newer FEED round, or early cancel)
  - `933` `requestExpired` (past expiry window — use cancel/refund path)
  - `934` `resetThresholdNotMet` (`reserve >= floor(target * 500 / 10_000)`)
  - `935` `destinationForbidden` (`Redeem`/`CollectLocked`/`Sell` destination owned by curve/program/incinerator)
  - `936` `capacityUnchanged` (`RefreshCapacity` delta below 10%)
  - `937` `pendingProfitTooHigh` (`Deposit` when `residual > 5%` of equity)
- **New `FEED` error codes (continuing from `1020`):**
  - `1021` `circuitBreaker` (single-round price move exceeds cap; pending confirmation recorded)
  - `1022` `lotExpLocked` (attempted `lotExp` change while `mintState.activeMarket != 0`)
  - `1023` `badRefFeed` (missing, stale, or mismatched `solUsdcFeed` for two-hop WSOL observation)

---

## 5. Verification, Proofs, Conformance & CLI Plan (Item 18)

### 5.1 Lean 4 proofs (`protocol/generations/g0002/proofs/`)
1. **`TwoHopFeed.lean`:** Interval-containment theorem for outward-rounded WSOL-to-USDC conversion (`[p_usdc - c_usdc, p_usdc + c_usdc]` contains every product in `[p_t - c_t, p_t + c_t] × [R - dR, R + dR]`), depth lower-bound conservation, `pairDigest` non-zero/equality checks, circuit-breaker bound soundness, single-feed-PDA tag injectivity, and `rentExemptCeil` exactness.
2. **`SettlementV2.lean`:** Positioned `SettleLocked` equity-per-share non-dilution theorem (`E' / A >= E / T`), `5 * I` post-withdrawal reserve preservation (`pay <= Q`), lot tiling exact sum, and `lockLot` closure ordering (`collected = 1` + monotonic `lockEpoch`).
3. **`ForwardPricing.lean`:** Strict round-advancement soundness (`postedSlot > requestSlot && publishTime > requestTime`), cancellation floor preventing free options, and `Deposit` share conservation under non-zero `residual`.
4. **`ResetAndFees.lean`:** 5% reset threshold bound (`< floor(target * 500 / 10_000)`), fee-free `resetEscrow` pro-rata conservation across all old holders, and `feeCarry` + `treasuryAccrued` partition/conservation.
5. **Upgraded CPI proofs via `lean-svm@be6aa017` `VerifiedCpiHandler`:** Apply `Query.ByteUpdate` / `VerifiedCpiHandler` to at least the key state-transition handlers (`windDown`-style guards, `CollectLocked` rent-refund close, and `Buy` tier/epoch validation) where compatible with zero-allocation compilation.

### 5.2 Rattle / AnTT conformance models (`conformance/antt/`)
Added alongside the existing green G1 `antt-check` CI job:
- `G2SettlePositioned.antt` — positioned `SettleLocked` conservation & `5 * I` reserve preservation.
- `G2ForwardPricing.antt` — `RequestDeposit` / `RequestRedeem` → `ExecuteLpRequest` round-advancement & cancel rules.
- `G2TwoHopAggregate.antt` — `FEED` two-hop WSOL conversion, `pairDigest` matching, and circuit-breaker transition.
- `G2UnderfundedReset.antt` — `< 5%` curve reset into `resetEscrow` + independent holder refund claim.

### 5.3 Standalone G2 CLI (`client/perpup-g2.mjs`, closing Mainnet M4)
Dependency-free Node.js (`>= 20`) CLI supporting every G2 instruction end-to-end against any RPC URL (Disappearance Rehearsal — zero dependency on `perpup.fun` web or Fly workers):
- `verify` (checks all 5 immutable G2 program IDs, SHA-256s, authority `none`, DEX & vault)
- `open`, `buy` (with explicit `--tier`/`--epoch`), `sell`, `reset-underfunded` (op `11`), `refund-reset` (op `18`), `relaunch` (op `8`), `graduate` (op `6`), `sweep` (op `10`), `clear-active-market` (op `20`)
- `lp request-deposit`, `lp request-redeem`, `lp execute`, `lp cancel`, `lp settle-locked`, `lp collect-locked`, `lp refresh-capacity`
- `trade` (with `AssertPosition` and slot-safe crank omission rule), `wind-down`, `resolve`, `redeem-resolved`
