# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
import json
from pathlib import Path
import subprocess
import sys
import unittest

FEED = Path(__file__).resolve().parents[1] / "fixtures/feed"


class FeedVectors(unittest.TestCase):
    def test_vectors_come_from_the_generator(self):
        subprocess.run([sys.executable, "-B", str(FEED / "generate_vectors.py"), "--check"], check=True)

    def test_every_row_of_the_table_occurs(self):
        steps = [step for sequence in json.loads((FEED / "vectors.json").read_text())["sequences"] for step in sequence["steps"]]
        self.assertEqual({step["row"] for step in steps} - {None}, set(range(1, 10)))


if __name__ == "__main__":
    unittest.main()
