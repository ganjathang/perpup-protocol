<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Generation 1 pool runtime tests

Run `./test.sh PINNED_PERCOLATOR_CHECKOUT LAUNCH.so LAUNCH_SHA256` after
building the full Launch program against the synthetic identities in
`GraduateTest.rs` and building the pinned upstream Core, Oracle Adapter and
Matcher executables. The runner checks the Launch digest and prints all four
program digests. It needs the pinned Rust toolchain and cached Cargo
dependencies. It creates a temporary copy of the upstream LiteSVM runner.

The tests run real Graduation, Core, Matcher and SPL Token instructions in
LiteSVM. They cover flat deposits and redemptions, share and quote rounding,
orphan recovery after a real SPL burn, actual fee accrual and settlement, and
the reserve and consent rules against the resulting pool position. The holder
collects adjacent lots in reverse order after the actual epoch settlement,
reconciles escrow to zero, and confirms that repeats fail. Each refused
instruction checks that accounts other than the fee payer retain their complete
state. The pending-profit case seeds the residual field on the actual Core leg
to hold position, margin and cash constant between consent attempts.

The harness supplies the initial curve, DEX, quote and share balances, and
FEED account as isolated synthetic state. It uses the Graduate fixture's
disabled outer transaction signature verification and ordinary signer metas,
and the program-to-program and SPL Token CPIs execute normally. It does not
test publisher delivery, signed wallet transactions, Devnet or production.
