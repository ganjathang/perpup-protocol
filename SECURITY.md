<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Security policy

## Reporting a vulnerability

Send reports to **security@perpup.fun**, or use GitHub's private vulnerability reporting on this repository. Do not open a public issue. If you need an encrypted channel, ask by e-mail.

Please include:

- the program and instruction concerned, and the generation;
- the impact;
- a reproduction, ideally on a local validator ([rehearsal/](rehearsal/README.md)).

Do not exploit a vulnerability on Devnet beyond what is needed to demonstrate it.

| | |
| --- | --- |
| Acknowledgement | Within 3 working days |
| Assessment | Within 10 working days |
| Disclosure | Coordinated with the reporter; by default a GitHub Security Advisory within 90 days |
| Credit | Under the name the reporter chooses |
| Bounty | None at this time |

## Scope

In scope:

- Launch, FEED and the fee splitter as deployed ([docs/DEPLOYMENTS.md](docs/DEPLOYMENTS.md)), and their interaction with the Percolator programs;
- the build and verification tooling;
- the publisher logic in `protocol/generations/*/publisher/`;
- the client and the rehearsal.

Out of scope:

- Defects of [Percolator Lean](https://github.com/aeyakovenko/percolator-lean) or [lean-svm](https://github.com/aeyakovenko/lean-svm) that do not depend on how PerpUp uses them. Report these upstream; if in doubt, write to us and we forward with your consent.
- The PerpUp web app and hosted services, and the $PERPUP token.
- Documented trust assumptions, such as the quote token's freeze authority ([docs/TRUST.md](docs/TRUST.md)).

## Incident response for immutable programs

A released generation cannot be patched or paused by anyone. If a vulnerability is confirmed:

1. **Advisory.** A GitHub Security Advisory names the generation, the affected instructions and the recommended action. PerpUp's hosted services stop routing new activity to the generation.
2. **Replacement.** The fix ships as a new generation under new program ids. Positions are never migrated between generations.
3. **Exits.** The exit paths of the affected generation ([docs/EXITS.md](docs/EXITS.md)) stay callable by anyone, and the client keeps supporting them. The advisory names the safest path for the defect.

Funds in an immutable program cannot be frozen, reversed or recovered by PerpUp.

The deployed executables embed no `security.txt`. This file is the contact.
