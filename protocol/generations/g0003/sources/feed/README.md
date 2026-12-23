<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# FEED

The FEED turns signed observations of two venues into one accepted price per mint and shows it at any unit a market needs. The
rules are in `../../spec/INTERFACE.md`, sections 5.3, 8, 14 and 15.1. This page says where things are and how to check them.

| Path | Content |
| --- | --- |
| `PerpUpG0003/Feed/Layout.lean` | Sizes, offsets, magics, limits, error codes |
| `PerpUpG0003/Feed/Math.lean` | All price arithmetic and every decision of the transition table and the unit selection |
| `PerpUpG0003/Feed/Support.lean` | Account list, clock, addresses, account creation, checks of the FEED's own accounts |
| `PerpUpG0003/Feed/Observe.lean` | `Observe`: signature, message, record |
| `PerpUpG0003/Feed/Round.lean` | `Aggregate`, steps 1 to 10: two records become one round |
| `PerpUpG0003/Feed/Transition.lean` | `Aggregate`, step 11: reference in force, table, stored state |
| `PerpUpG0003/Feed/Publish.lean` | `InitMintRef`, `InitPrice`, `Publish` |
| `PerpUpG0003/Feed/Program.lean` | Entry point |
| `generate.mjs` | Writes the identities compiled into the program |
| `proofs/` | Theorems about `Math.lean`, a transition model, theorems about the handlers, and their check |

## Can an old price be used against me?

Deposits and redemptions, when priced, require a current round with no active movement limit, a reported price time at most 60
seconds old or 30 seconds ahead, and a reported signing slot at most 286 slots old. Starting a market also requires a confidence
within 5%. Trades can use a lagging mark. Plain closes can proceed with a stale mark, but still require an acceptable published
price.

Trades have weaker protection than pool deposits, redemptions and graduation. A trade checks only how old the publication
time is and how wide the confidence is. It does not check the reported signing slot or whether a large move is waiting for
confirmation. The market's mark can lag behind the published price, and a market that has not been refreshed still allows
plain closing fills. An empty market takes the published price in one step, without the 0.75% limit on each move.

Price time and signing slot are what the reports say. The programs check their age, not that they are true.

| Operation | What the price has to pass, at the slot and time of that transaction | Proved by |
| --- | --- | --- |
| Putting in (deposit) and taking out (redemption), when the request gets a price | The price account shows the stored round; reported price time at most 60 s old or 30 s ahead; reported signing slot at most 286 slots old; no large move waiting | `executeLpRequest_current` in `../wrapper/proofs/LpFreshness.lean` |
| Starting a market (graduation) | The same, a confidence of at most 5%, the price inside its band; a waiting move blocks until it is 1,200 s old | `assertGraduation_fresh` in `../verifier/proofs/VerifierFreshness.lean` |
| Trading | Price time at most 60 s old or 30 s ahead and confidence within its limit. The mark moves at most 0.75% per refresh unless the market is empty. Opening needs a mark refreshed at most 9,000 slots ago; a plain closing fill does not | Not proved here. Read in the pinned upstream code (INTERFACE.md, section on the price path); the upstream theorems `adapterCrankRejectsStaleOrBadFeed_proved` and `oracleAmmQuoteAuthRiskReturnAndFrame_proved` cover part of it and were not replayed |
| Closing a market (wind-down, resolution) | The wrapper reads no price once a market is in wind-down or resolved. Anyone may start the wind-down from slot 9,001 after the last refresh | Not proved here; how Core settles the positions is upstream code |

The first two rows rest on these, which are proved for the stored round:

| Step | What is checked | Proved by |
| --- | --- | --- |
| A publisher's report is stored (`Observe`) | The publisher key the Ed25519 instruction names is compiled in; reported signing slot at most 286 slots old, price time at most 60 s old or 30 s ahead, confidence at most 5% of the price | `observe_writes` |
| Reports become a price (`Aggregate`) | The same age limits for every record; the signer bits the build demands, two different ones when the threshold is two, on two reports that are identical except for signed slot and signer | `aggregate_accepts`, `accepted_two_signers` |

What this does not say:

- **Signers can agree on a wrong price.** `Observe` checks the named publisher key and the reported timestamps. `Aggregate` checks
  distinct signer bits and, with a threshold of two, identical reports. Their connection across transactions remains unproved, and no proof says that the number is right.
- **The market can move within the allowed age.** A price that is 60 s old passes.
- `Publish` checks no signature and no age. It copies what `Aggregate` stored, so each user of the price account checks the age.
- The wrapper does not check the confidence when it executes a request; `Aggregate` did when it accepted the round. The
  program also refuses a deposit into a market that is due for wind-down, which is not part of the theorem.
- A request can be executed without a price, and then returns what was put in escrow. `executeLpRequest_current` says which
  of the two happens and binds the limits to the priced one.
- The graduation is judged when `Curve.FinalizeHandoverV1` asks the Verifier, after `Wrapper.GraduateV1` in the same
  transaction. That this call passes the accounts on and that a refusal undoes the handover are not proved.
- The signature check itself, and what other programs do in a cross-program call, are assumed.

## Build and check

Needs the Lean toolchain and a built lean-svm checkout at the pins named in `build.sh`, and Node 20 or later. Build output stays
outside the repository.

```bash
./build.sh <lean-svm checkout> <output dir> draft                     # four programs with test identities
./build.sh <lean-svm checkout> <output dir> release identities.json   # refuses test identities
proofs/check.sh <lean-svm checkout>                                   # both test builds; needs about 11 GB
../wrapper/proofs/check-freshness.sh <lean-svm checkout>              # deposits and redemptions
../verifier/proofs/check.sh <lean-svm checkout>                       # graduation
node --test
```

A build fails unless the compiler certifies every program. The executed cases are in `../../harness`:

```bash
../../harness/run.sh --config ../../harness/candidates/feed.json
```

`identities.json` for a release names `publishers`, `genesisHash`, `quoteMint`, `predecessorFeed` (or `null`) and `sourceIsLocal`.
Mainnet needs three different publishers and compiles a threshold of two; every other cluster needs one. The code is the same, only
the constants differ. `identities.mainnet.json` holds placeholders: **a Mainnet release build fails until the real keys are in it.**
The draft `perpup_feed_threshold` is the Mainnet setting with test keys.

The venues are the registered ids 1 to 3.

## Theorems

`proofs/FeedModel.lean` has two kinds. TH-24, 25 and 28 are about the definitions in `Math.lean`, on the 64-bit words the program
computes with. TH-26 and 29 are about a transition model that uses the same definitions but reads and stores accounts in its own
way. No theorem connects either with the compiled program.

`proofs/FeedHandlers.lean` (on `FeedRound.lean`) is about the program's own handlers, for both test builds. It says what a
successful run implies; it does not say that a run succeeds.

| Theorem | In plain words |
| --- | --- |
| `aggregate_accepts` | After a successful `Aggregate`: two records of this program of one round, with a reported signing slot at most 286 slots old and a reported price time at most 60 s old or 30 s ahead; the signer bits the build demands, and with a threshold of two a second report identical to the first in every field except signed slot and signer; a two-hop round also needs a WSOL reference within the same limits. The reference keeps the words of its last round, or holds exactly this one with the oldest signed slot, a confidence of at most a twentieth of the price and as price the middle of the two records, converted with the WSOL reference in a two-hop round. No other byte above the stack changes |
| `accepted_two_signers` | With a threshold of two, the four records carry two different signer bits, one on both records of each report, and all four reported signing slots are within the age limit |
| `publish_shows` | After a successful `Publish`, the price account shows the time and digest of the reference it was given; either nothing changed, or the signed slot is the reference's and price and confidence are the reference's times ten to the difference of the units. `Publish` checks no signature and no age |

The assumptions are about what the runtime passes in: the accounts lie above the free stack, at least 2048 bytes of stack are
free, and the price account and the reference do not overlap.

`proofs/FeedObserve.lean` (also on `FeedRound.lean`) covers where the records come from.

| Theorem | In plain words |
| --- | --- |
| `observe_writes` | After a successful `Observe`, the instruction before it names the Ed25519 program in the one accepted form, the record holds the fields of the message that instruction carries and the bit of the compiled key it names, and the message was signed at most 286 slots ago, carries a price time at most 60 s old or 30 s ahead and a confidence of at most a twentieth of the price |
| `init_mint_ref_writes`, `init_price_writes` | The two instructions that create accounts change nothing above the stack outside the payer and the new account, and the new account does not have the magic of a record |
| `create_keeps_idle`, `creation_succeeds` | The runtime rule assumed for account creation holds for some called programs, and one creation it speaks about succeeds, so the theorems that use it are not empty |

With `aggregate_accepts` and `publish_shows`, which write the mint reference and the price account only, this means that no
instruction other than `Observe` creates a record or changes one.

Assumed, not proved: the Ed25519 program checks the signature it is given; the instructions sysvar holds the real instructions of
the transaction; for the inputs the program passes, creating an account through the system program changes only the payer and the new account (`CreateKeeps`); a
failed instruction leaves no trace. `observe_writes` also asks for 1024 free bytes of stack and accounts that do not overlap the
sysvar.

### Obligations

| Obligation | Theorems | In plain words |
| --- | --- | --- |
| TH-24 | `th24_selected_unit`, `th24_no_selection`, `th24_retained`, `th24_otherwise_fresh` | A selected unit is supported, eligible and never finer than the reference unit; there is none exactly when no supported unit is eligible; an eligible selection stays |
| TH-25 | `th25_operand`, `th25_inside_exact`, `th25_agrees_exact`, `th25_allowance_bounds`, `th25_far_apart` | Prices up to 4 units apart are compared exactly in 64 bits; prices 5 or more units apart always differ by more than any allowance |
| TH-25 | `th25_publish_exact`, `th25_publish_domain`, `th25_price_guard`, `th25_conversion_exact`, `th25_depth_exact`, `th25_depth_guard` | Publication and conversion are exact and never wrap; the two guards refuse only values that are out of range anyway |
| TH-26 | `th26_first_match`, `th26_total`, `th26_refusals` | Exactly one row applies, and only rows 3 and 5 refuse |
| TH-26 | `th26_arming_is_bound`, `th26_clock_behind`, `th26_arming`, `th26_replacement`, `th26_confirmation`, `th26_duplicates` | An arming counts for less than 1,200 local seconds and only against the reference it was judged against; a confirmation needs 300 seconds, a fresh candidate and a newer, distinct, agreeing round; an arming later than the local clock counts for nothing |
| TH-26 | `th26_candidate_slot` | One `Aggregate` keeps the whole arming, clears it, or stores a candidate with its own local slot as `candPostedSlot`. This is one step: that the slot never falls while armed, and that `LP_OUTAGE_SLOTS` without an event are exact, follows from the table and from local slots that do not decrease, and is not a theorem here |
| TH-26 | `th26_adoption`, `th26_successor_adopts`, `th26_successor_newer`, `th26_superseded_round` | Adoption keeps a live arming and confirms nothing. A successor without history acquires history from the inherited round itself. A round newer than the inherited reference and than any live candidate gives it history (inside or confirmed), or becomes its candidate and gives it none, or is the candidate already and changes nothing. A superseded round is refused |
| TH-26 | `th26_reference_moves_forward` | The own reference only moves to a strictly newer observation |
| TH-28 | `th28_mean`, `th28_confidence`, `th28_interval`, `th28_round_covers`, `th28_venue_confidence`, `th28_depth` | Mean and confidence cover both venues. A round within the confidence limit has both venue confidences within it, even against the lower venue price, so no separate check of a converted confidence is needed. On the program's words, the price of a two-hop round plus or minus its confidence contains every product of a token price in either venue's signed interval and a WSOL price in the reference's interval. Depth is never overstated (`th28_depth` is about natural numbers; `th25_depth_exact` ties the words to them) |
| TH-33 | `th33_unknown_key_has_no_signer`, `th33_signer_is_one_key`, `th33_one_of_one`, `th33_two_reports`, `th33_below_the_threshold`, `th33_one_key_is_not_enough` | A key that is not compiled in is no signer. With a threshold of two, the signer test on the reported keys accepts only two different compiled keys. These are the functions the program calls. On the handlers, `observe_writes` ties a record's signer bit to the key the signature instruction names, and `accepted_two_signers` says an accepted round carries two different bits; the connection of the two across transactions remains unproved. That the two reports are identical is part of `aggregate_accepts` |
| TH-29 | `th29_idempotent`, `th29_function_of_reference`, `th29_exact_multiple` | Publishing twice changes nothing; every field a publication writes, the two EMA copies included and `previousPublishTime` excepted, follows from the reference and the unit; the price is an exact multiple |

TH-33 is a statement about the signer values in the records. On the handlers more is proved, in three parts that no single theorem
joins:

1. **`Observe` writes only what was signed** (`observe_writes`): the record holds the fields of the message that the signature
   instruction carries and the bit of the compiled key it names.
2. **No other writer.** `aggregate_accepts`, `publish_shows`, `init_mint_ref_writes` and `init_price_writes` say what the other
   instructions change; none of it is a record. Together with the runtime rule that only the owner writes data, a record can only
   come from `Observe`. That step is an argument, not a theorem.
3. **`Aggregate` compares the reports** (`aggregate_accepts`, `Accepted.signers`): with a threshold of two, each of the two records
   of the second report equals the record of its venue in mint, pool, peer pool, venue, price, confidence, depth, observed slot,
   observed time, flags and pair digest, and the two reports carry different signer bits.

So no theorem states across transactions that a round was accepted only with two publishers' signatures over its report.

What the model leaves out:

- `Observe`, `InitMintRef` and `InitPrice` completely: signature, message, clock, addresses, funding. What they write is in
  `proofs/FeedObserve.lean`.
- `Aggregate`: account checks, and steps 1 to 10, with peers, venues, pools, freshness, digest and the pairing with WSOL. A round of
  the model is one that has passed them.
- `Publish`: account checks and the fields of a price account that never change (authority, verification level, feed id, exponent,
  mint reference, unit, bump, layout version, reserved bytes).
- That a successor ever receives a round that gives it history: `th26_successor_newer` says what a delivered round does.
- That the predecessor account is the right one, and that different rounds have different digests.
- Everything about time that depends on people: no theorem says that a publisher publishes or bounds repeated armings.

## Traps

- **The threshold protects only if different people hold the keys.** The program sees keys, not hands.
- **Two publishers must report the same numbers.** The canonical report is in section 8.2. A publisher that rounds or selects pools in
  another way signs valid records that never form a round (1042).
- **An account left with 0 lamports disappears and is not refused for rent.** `fundAddress` therefore refuses a creation that would
  leave none (1040).
- **Units are stored as signed bytes and computed as `byte XOR 128`.** -9 is 119 and 18 is 146, so units compare as unsigned words
  and 0 can stand for "no selection".
- **A two-hop price is in WSOL atoms.** `Observe` checks that it is not zero and checks its signed confidence and depth. The price
  band applies to the converted price only, and the depth and round confidence limits apply once more after the conversion.
- **A candidate has two slots.** `candSignedSlot` is a signature's slot, decides the confirmation and can fall at a replacement.
  `candPostedSlot` is the local slot of storage; only it measures the time since a candidate arrived.
- **A record takes only newer observations.** A round older than the one in its records cannot be delivered from the same pools.
- **The rent-exempt minimum differs between clusters.** The program reads no rent sysvar; clients ask the cluster for `fund`.
