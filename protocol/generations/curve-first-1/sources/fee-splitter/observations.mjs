// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Turns the PERPUP_FEE_SPLITTER observation lines of a fee-splitter test log (stdin) into JSONL (stdout):
// `PERPUP_FEE_SPLITTER_RESOLVED {"fee":1}` becomes `{"observation":"RESOLVED","fee":1}` and the unsuffixed
// `PERPUP_FEE_SPLITTER {...}` becomes `"observation":"SPLIT"`. Every record is parsed before it is written; a line
// that is not a JSON object, or a log without any observation, exits non-zero.
import { readFileSync } from "node:fs";

const pattern = /PERPUP_FEE_SPLITTER(?:_([A-Z_]+))? (\{.*\})/;
const records = [];
for (const line of readFileSync(0, "utf8").split("\n")) {
  const match = pattern.exec(line);
  if (!match) continue;
  const body = JSON.parse(match[2]);
  if (body === null || typeof body !== "object" || Array.isArray(body)) {
    throw new Error(`observation is not a JSON object: ${line}`);
  }
  records.push(JSON.stringify({ observation: match[1] ?? "SPLIT", ...body }));
}
if (records.length === 0) {
  process.stderr.write("no PERPUP_FEE_SPLITTER observation in the log\n");
  process.exit(1);
}
process.stdout.write(`${records.join("\n")}\n`);
