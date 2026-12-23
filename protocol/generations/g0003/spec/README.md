<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Interface numbers

Comments in the sources and tests name sections of `INTERFACE.md`, the design document the programs were written from. The document is not part of this repository. What it fixes is here in code: account layouts in the `Layout.lean` file of each program, instruction data and account order in [`client/instructions/`](../client/instructions), error codes in [`client/errors.mjs`](../client/errors.mjs) and the limits in [`Policy.lean`](../sources/policy/PerpUpG0003/Policy.lean).

Numbers such as `TH-27` name a proof obligation. The README of each program lists its obligations with the theorems that meet them.

[`feed_examples.py`](feed_examples.py) computes FEED rounds a second time, independent of the program. The FEED suite compares both.
