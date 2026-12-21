<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Platform experiments

**Experimental · Devnet only · Unreleased.**

Experiments for the next platform architecture: a permanent Register, Curve and FEED beside independently frozen market releases, tracked in issue #1. Each package directory holds its hypothesis, runnable source, synthetic fixtures, the command to reproduce it, measured results and limitations, and names its issue. A failed experiment is a valid result and is published too.

Nothing in this directory is deployed, and nothing here changes a released generation. Accepted work moves to `protocol/` under its own generation.

| Package | Issue | State |
| --- | --- | --- |
| [perp-roll](perp-roll/) | #2 | One-transaction roll executed in local simulation (843 of 1,232 bytes); wallet transport and a second Core open |
| [fee-policy](fee-policy/) | #5 | Offline fixtures ready; on-chain run open |
