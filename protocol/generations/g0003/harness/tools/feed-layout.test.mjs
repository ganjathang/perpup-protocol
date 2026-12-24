// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';

const feedNames = new Map([
  ['priceMagic', 'priceDiscriminator'],
  ['priceLayout', 'priceLayoutVersion'],
  ['referenceMagic', 'mintRefMagic'],
  ['referenceSize', 'mintRefSize'],
  ['Price.layout', 'Price.layoutVersion'],
  ['Ref.unit', 'Ref.refUnit'],
  ['Ref.price', 'Ref.refPrice'],
  ['Ref.time', 'Ref.refTime'],
  ['Ref.postedSlot', 'Ref.refPostedSlot'],
  ['Ref.digest', 'Ref.refDigest'],
]);

function constants(program, file, expectedCounts) {
  const path = `../../sources/${program.toLowerCase()}/PerpUpG0003/${program}/${file}.lean`;
  const source = readFileSync(new URL(path, import.meta.url), 'utf8');
  const root = `PerpUpG0003.${program}`;
  const namespaces = [];
  const found = new Map();
  const counts = { header: 0, Price: 0, Ref: 0 };

  for (const line of source.split('\n')) {
    const open = line.match(/^\s*namespace\s+(\S+)/);
    const close = line.match(/^\s*end\s+(\S+)/);
    if (open) namespaces.push(open[1]);
    if (close) assert.equal(namespaces.pop(), close[1], path);

    const value = line.match(/^\s*abbrev\s+(\w+)\s*:\s*UInt(?:16|32|64)\s*:=\s*(0x[\da-fA-F]+|\d+)\s*(?:--.*)?$/);
    if (!value || namespaces[0] !== root) continue;
    const [, name, literal] = value;
    const space = namespaces[1];
    let section;
    if (namespaces.length === 2 && (space === 'Price' || space === 'Ref')) section = space;
    if (namespaces.length === 1 && /^(?:price|mintRef|reference)(?:Size|Magic|Discriminator|Layout|LayoutVersion)$/.test(name)) {
      section = 'header';
    }
    if (!section) continue;

    const key = section === 'header' ? name : `${section}.${name}`;
    assert.ok(!found.has(key), `${path}: duplicate ${key}`);
    found.set(key, BigInt(literal));
    counts[section]++;
  }

  for (const section of Object.keys(counts)) {
    assert.ok(counts[section] >= expectedCounts[section],
      `${path}: expected at least ${expectedCounts[section]} ${section} constants, found ${counts[section]}`);
  }
  return found;
}

test('Wrapper and Verifier price and mint reference layouts agree with FEED', () => {
  const feed = constants('Feed', 'Layout', { header: 5, Price: 26, Ref: 28 });
  for (const [program, file, counts] of [
    ['Wrapper', 'Layout', { header: 1, Price: 4, Ref: 0 }],
    ['Wrapper', 'LpLayout', { header: 3, Price: 4, Ref: 10 }],
    ['Verifier', 'Layout', { header: 5, Price: 14, Ref: 8 }],
  ]) {
    for (const [name, value] of constants(program, file, counts)) {
      const feedName = feedNames.get(name) ?? name;
      const label = `${program}/${file}.lean ${name} vs FEED ${feedName}`;
      assert.ok(feed.has(feedName), `${label}: no FEED counterpart`);
      assert.equal(value, feed.get(feedName), label);
    }
  }
});
