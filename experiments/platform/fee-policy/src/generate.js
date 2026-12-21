// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import { mkdirSync, writeFileSync } from 'node:fs';
import { buildFixtures, fixtureJson } from './fixtures.js';

const destination = new URL('../fixtures/', import.meta.url);
mkdirSync(destination, { recursive: true });
for (const [file, fixture] of Object.entries(buildFixtures())) {
  writeFileSync(new URL(file, destination), fixtureJson(fixture));
}
