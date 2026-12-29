-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors

/-!
# The constants of "settled"

Proposals. The final values follow the measuring week. They are compiled in, so that a consumer of the flag need not
check them; the sampling parameters are the account's own, fixed at `Init`.
-/
set_option autoImplicit false

namespace PerpUpG0004.Price

/-- A sample further than this from `M` makes the record not settled: two full steps of the working cap of 50 basis
    points, far above what a pool moves within one interval of 16 slots on a quiet day. -/
abbrev SETTLE_GAP_BPS : UInt64 := 100
/-- So many spaced samples in a row within the gap settle the record again: twice the working `nMin`: about half a minute
    at a look every 4 s. -/
abbrev SETTLE_SAMPLES : UInt64 := 8
/-- A longer time without a sample makes the record not settled: below the 286 slots after which the consumers of a
    price refuse it. About half a minute at 0.216 s a slot; the time follows the speed of the cluster. -/
abbrev SETTLE_SILENCE_SLOTS : UInt64 := 150

end PerpUpG0004.Price
