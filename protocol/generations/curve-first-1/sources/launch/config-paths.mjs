// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Where the curve-first constant generators (gen-terms.mjs, ../feed/feed-constants.mjs) read their configuration.
// CURVE_FIRST_FROZEN_GENERATION_JSON and CURVE_FIRST_FROZEN_IDENTITIES_JSON name the copies build.sh freezes once per
// build, so the Launch, the fee splitter and FEED compile one configuration even if the checkout changes meanwhile.
// CURVE_FIRST_GENERATION_JSON is the release-refusal and draft fixture override (build.sh refuses it in the release
// profile and freezes a copy of it otherwise). Standalone runs read the checkout's files.
import {dirname, join} from 'node:path';
import {fileURLToPath} from 'node:url';

const here = dirname(fileURLToPath(import.meta.url));

export const configPaths = (env = process.env) => ({
  generation: env.CURVE_FIRST_FROZEN_GENERATION_JSON || env.CURVE_FIRST_GENERATION_JSON || join(here, '../../generation.json'),
  identities: env.CURVE_FIRST_FROZEN_IDENTITIES_JSON || join(here, 'identities.json'),
});
