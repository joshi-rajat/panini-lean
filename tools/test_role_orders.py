"""Reconstruct the priority experiment from permutations and the four spellings."""

import sys
from collections import Counter
from itertools import permutations
from pathlib import Path


# The cell bits in DeclPriority are I, L, D, U and A, lowest first.
CELLS = set(range(12)) | {16}
ORDERS = {"".join(xs) for xs in permutations("ILDU")}
WORDS = {
    "A": "rāmotrapaśyati",
    "I": "rāmeṇātrapaśyati",
    "L": "rāmetrapaśyati",
    "O": "rāmamatrapaśyati",
}
PAIRS = ("IL", "ID", "IU", "LD", "LU")


def expect(order, cell):
    if cell == 16:
        return "A"
    proposals = {c for i, c in enumerate("ILDU") if cell & (1 << i)}
    first = next((c for c in order if c in proposals), "-")
    return "O" if first in ("D", "U") else first


def check(path):
    seen = set()
    answers = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        order, number, bits, word, counts = line.split("\t")
        cell = int(number)
        key = (order, cell)
        assert order in ORDERS and cell in CELLS and key not in seen, key
        seen.add(key)
        winner = expect(order, cell)
        assert word == WORDS.get(winner, "-"), (key, word, winner)
        assert counts == "".join("1" if c == winner else "0" for c in "AILO"), (key, counts)
        assert bits == "".join(str(int(order.index(a) < order.index(b))) for a, b in PAIRS), key
        answers[order] = bits
    assert len(seen) == 24 * 13
    assert Counter(Counter(answers.values()).values()) == {1: 12, 2: 6}
    for x, y in permutations(ORDERS, 2):
        agree = answers[x] == answers[y]
        swap = x.replace("UD", "DU") if "UD" in x else x.replace("DU", "UD")
        assert agree == (swap == y), (x, y)
        assert agree == all(expect(x, c) == expect(y, c) for c in CELLS), (x, y)
    print("Checked 24 orders on 13 events and 1,248 reader decisions. "
          "Five answers distinguish 12 single orders and 6 pairs.")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
