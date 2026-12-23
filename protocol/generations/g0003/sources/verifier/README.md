<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Verifier

Judges a graduation after the Wrapper has done its work, and answers three questions of the Register. It reads accounts, writes none
and calls no program. The rules are in `../../spec/INTERFACE.md`, sections 9 and 15.4.

| Opcode | Operation | Called by |
| ---: | --- | --- |
| 0 | `AssertGraduationV1` | Curve, last step of `FinalizeHandoverV1` |
| 1 | `AssertReleaseV1` | Register, `ProposeRelease` |
| 2 | `AssertOperatingV1` | Register, `RecommendMarket` |
| 3 | `AssertResolvedV1` | Register, `MarkResolved` |

| Path | Content |
| --- | --- |
| `PerpUpG0003/Verifier/Layout.lean` | Error codes, layouts of all accounts it reads, address tags |
| `Support.lean` | Account list, comparisons, address search |
| `Release.lean`, `Evidence.lean`, `Market.lean`, `Components.lean`, `Pool.lean` | Checks of one kind of account each |
| `Graduation.lean`, `Operating.lean`, `Program.lean` | The operations and the entry point |
| `../policy` | Constants and formulas, shared with the Wrapper |

## Build and check

Needs the Lean toolchain and a built lean-svm checkout at the pins named in `build.sh`, and Node 20 or later.

```bash
./build.sh <lean-svm checkout> <output dir> draft
./build.sh <lean-svm checkout> <output dir> release inputs.json <Curve build dir>
node --test
../../harness/run.sh --config ../../harness/candidates/graduation.json
```

The inputs of a release are `registerProgram`, `treasuryOwner` (both base58) and `allowFreeze`. The Curve's build directory shows which
treasury owner it was compiled with; another one stops the build (`../policy/generate.mjs`).

`allowFreeze` is the value of the DEX's `allowFreeze` byte that the release expects (`DEX_ALLOW_FREEZE`, section 2.4): 1 exactly when
the quote mint has a freeze authority, as USDC has, and 0 exactly when it has none. It is compiled into the program and is not part of the
policy commitment, so the digest of the executable is what distinguishes two builds. A draft expects 1 and also builds
`test_verifier_no_freeze.so`, which expects 0.

## What it takes from whom

- It searches all twelve Wrapper addresses itself (1,500 units per tried bump) and compares every stored signing bump with what it
  found. The bumps in the Curve's tail are only compared, never used.
- The addresses of price account and mint reference are confirmed with the bump the FEED stored: the FEED searched it and owns both.
- Capacity, risk parameters and initial states come from the compiled policy and are compared with what Core, Adapter and Matcher hold.
- Every byte of pool, market, portfolio, matcher context, Adapter state, DEX and the four escrows is checked. The bytes of release,
  price account, mint reference and vault that it does not check are listed in `../../harness/tests/graduation/sweep.rs`; the run
  fails when the list is wrong in either direction.
- The reset nonce in the data is not used. The Curve has validated the share mint.

## Error codes

One code per condition. The tables are the order of `AssertGraduationV1`, groups and rows from top to bottom: when several conditions
fail together, the first row decides. The harness breaks each row together with the next one (`VER-ORDER`).

1300 and 1329 have several places, all before the release is read:

1. account count and data length (1300);
2. account by account, whether it repeats an earlier one (1300), then whether it is writable or signs (1329). So 1329 of an early account
   comes before a duplicate further back;
3. the length of the Curve's tail (1300).

`AssertReleaseV1` in its own order: data length (1300), component count in the data (1370), account count (1300), the accounts one by one
as in step 2 (1300, 1329), interface (1327), schema (1328), then the DEX (1339, 1340) and the vault (1346, 1526, 1570, 1527, 1528).

### Instruction and release

| Code | Condition |
| ---: | --- |
| 1300 | Malformed: data length, account count, a repeated account, tail length |
| 1329 | An account is writable or signs |
| 1301 | Release: owner, size or magic |
| 1372 | The release names another Verifier |
| 1327 | Verifier interface |
| 1328 | Schema |
| 1370 | Component count is not three |
| 1326 | The release has another policy |

### Addresses

| Code | Condition |
| ---: | --- |
| 1349 | Pool |
| 1302 | Market |
| 1324 | Adapter state |
| 1303 | Market: owner, size or magic, before its stored authorities are read |
| 1306 | Oracle authority stored in the market |
| 1313 | Reward recipient stored in the market |
| 1314 | Portfolio |
| 1321 | Matcher context |
| 1351 | Deposit escrow |
| 1352 | Share escrow |
| 1353 | Release escrow |
| 1367 | Fee escrow |
| 1371 | Recorded reserve receiver |
| 1398 | Recorded buffer receiver is not the fee escrow |
| 1354 | A bump of the Curve's tail is not canonical. Checked ten times, each directly after the address it belongs to |

### Price evidence

| Code | Condition |
| ---: | --- |
| 1355 | Price account: owner |
| 1376 | Price account: size, discriminator, layout version, verification level, exponent |
| 1377 | Price account: address |
| 1529 | Price account: names another mint or mint reference |
| 1378 | Mint reference: owner, size or magic |
| 1379 | Mint reference: address |
| 1525 | Mint reference: no accepted round yet |
| 1366 | No unit selected |
| 1380 | Another unit is selected |
| 1368 | Digest is not that of the current round |
| 1381 | Time is not that of the current round |
| 1356 | Price outside 10 to below 1,000 quote per lot |
| 1358 | Confidence above 5 % |
| 1361 | Movement limit armed |
| 1359 | A depth is zero |
| 1382 | Sum of depths exceeds 64 bits |
| 1383 | Signed slot ahead of the clock |
| 1365 | Signed slot more than 286 slots old |
| 1384 | Observation more than 60 s old |
| 1363 | Observation more than 30 s ahead |
| 1357 | `unitId` is not the unit |

### Market

| Code | Condition |
| ---: | --- |
| 1308 | The policy yields no capacity. Checked after the evidence and before any market field |
| 1304 | Not active |
| 1305 | Another DEX |
| 1330 | Not created in this slot |
| 1307 | Price is not that of the evidence |
| 1386 | A risk parameter differs from the policy |
| 1360 | Open-interest ceiling differs from the policy |
| 1309 | Exposure, insurance or reward not zero |
| 1331 | Accumulators not neutral |
| 1332 | Bad debt or fronting in the past |
| 1385 | Wind-down or resolution fields set |
| 1333 | Reserved bytes |
| 1310 | Buffer differs |
| 1311 | A buffer authority |
| 1312 | An insurance authority |

### Portfolio, Matcher, Adapter

| Code | Condition |
| ---: | --- |
| 1315 | Portfolio: owner, size or magic |
| 1387 | Portfolio: another DEX |
| 1316 | Portfolio: owner is not the pool |
| 1317 | Portfolio: capital is not the reserve |
| 1318 | Portfolio: margin in use |
| 1319 | Portfolio: legs |
| 1320 | Portfolio: another matcher context |
| 1334 | Portfolio: padding or number |
| 1388 | Matcher context: owner, size or magic |
| 1322 | Matcher context: portfolio, DEX, market, Core, price account or feed owner |
| 1336 | Matcher context: feed id |
| 1389 | Matcher context: a parameter differs from the policy |
| 1323 | Matcher context: inventory or order size differs from the policy |
| 1335 | Matcher context: not in its initial state |
| 1391 | Adapter state: owner, size or magic |
| 1375 | Oracle bump stored in the Adapter state |
| 1325 | Adapter state: Core, market, price account, feed owner or feed id |
| 1392 | Adapter state: a parameter differs from the policy |
| 1337 | Adapter state: quote feed or smoothed price |

### DEX and vault

| Code | Condition |
| ---: | --- |
| 1393 | Account 3 is not the release's DEX |
| 1394 | Account 4 is not the release's vault |
| 1339 | DEX: owner, size or magic |
| 1340 | DEX: quote mint, vault, decimals, or another freeze setting than the one compiled for the release |
| 1341 | The market is not the DEX's newest |
| 1342 | Balances are smaller than reserve and buffer |
| 1347 | The DEX before the graduation had another content |
| 1346 | Vault: owner, size or state (uninitialised or frozen) |
| 1526 | Vault: mint |
| 1570 | Vault: its token authority is not the vault itself |
| 1527 | Vault: a delegate |
| 1528 | Vault: a close authority |
| 1571 | Vault: balance below the balance the DEX records (graduation only) |

### Pool

| Code | Condition |
| ---: | --- |
| 1348 | Owner |
| 1397 | Size or magic |
| 1373 | Bump stored in the pool |
| 1374 | Reward bump stored in the pool |
| 1500 | Mint |
| 1501 | Curve |
| 1502 | Share mint |
| 1503 | Market |
| 1504 | Portfolio |
| 1505 | Matcher context |
| 1506 | Adapter state |
| 1507 | Price account |
| 1508 | Mint reference |
| 1509 | Fee escrow |
| 1510 | Release escrow |
| 1511 | Deposit escrow |
| 1512 | Share escrow |
| 1513 | Release |
| 1514 | Epoch |
| 1515 | Market number |
| 1516 | Unit |
| 1517 | Migration price |
| 1518 | Migration depth |
| 1519 | Graduation slot |
| 1520 | Risk base |
| 1350 | A counter or claim is not zero, `treasuryHeld` included |
| 1521 | Buffer seed |
| 1522 | Matcher version |
| 1523 | Reserved bytes |

### Escrows

| Condition | Deposit | Share | Release | Fee |
| --- | ---: | ---: | ---: | ---: |
| Owner, size or state | 1530 | 1540 | 1550 | 1560 |
| Mint | 1531 | 1541 | 1551 | 1561 |
| Authority is not the pool | 1532 | 1542 | 1552 | 1562 |
| Balance | 1533 | 1543 | 1553 | 1563 |
| Delegate or delegated amount | 1534 | 1544 | 1554 | 1564 |
| Native reserve | 1535 | 1545 | 1555 | 1565 |
| Close authority | 1536 | 1546 | 1556 | 1566 |

### Supply, operating, resolved

| Code | Condition |
| ---: | --- |
| 1524 | Reserve zero. Reserved, unreachable: a reserve of zero yields no capacity and ends with 1308 |
| 1362 | Fewer share atoms than reserve atoms |
| 1343 | Market not active |
| 1395 | Last price more than 286 slots old |
| 1344 | Matcher paused |
| 1396 | The exit request has reached its unlock slot |
| 1345 | Pool without capital |
| 1364 | Not one of the three terminal forms |

1338, 1369 and 1390 are not assigned.

## Trap

Core marks a closed market with the number `0x44454144`. In memory these are the bytes `DAED`.

## Compute limit of a graduation

The Verifier searches twelve addresses, and each tried bump costs 1,500 units. Everything else is the base, and it depends on the path.
`GRAD-BASE` measures it over the bounds of target, fee, depth and price, four states of funding, and states of mint and platform:

| Quantity | Units |
| --- | ---: |
| Lowest base (every new account funded in full before) | 87,323 |
| Base of the standard path | 100,907 |
| Highest measured base | 101,513 |
| Limit a client asks for | 111,574 + 1,500 per tried bump |

- **A formula with one base is exact for one path only.** The limit is built on 101,574, which no measured base exceeds, and a
  margin of 10,000. The highest base is a measurement over 956 graduations, not a proved bound.
- **The client knows the tries beforehand.** The twelve bumps follow from the mint, its epoch, the Wrapper's id and the Adapter's id. A
  search that ends at bump `b` took `256 - b` tries.
- **An overtaken curve has a thirteenth search.** When a newer epoch holds the mint's slot, the Register searches the market record
  during the commit, and the client counts those tries too. `GRAD-OVERTAKEN` measures 16 complete overtaken graduations (base 87,648
  to 100,925) and graduates a ground mint with 60 tries at 190,925 units.
- **Up to 858 tries the limit fits one transaction (1,400,000 units) with its full margin.** That is a client policy: a client does not
  offer to open a curve above it. It is not the point where graduation becomes impossible. At a base of 101,574, 865 tries would
  still fit, without a reserve. The most among 5,000 sample mints is 46 for twelve
  searches and 51 for thirteen.
- **A mint that needs clearly more cannot graduate under this release.** Every attempt runs out of units and changes nothing. No program
  checks this when a curve opens, so the client has to (section 10.5). Its curve reopens after 600 s, holders can sell, and a later release
  has other program ids and with them other addresses. No such mint is known; twelve searches of 255 tries each would exceed the limit.
