"""Check simultaneous role assignments by enumerating all three Boolean choices."""

import sys
from collections import Counter
from itertools import permutations
from pathlib import Path


ORDERS = {"".join(xs) for xs in permutations("ILDU")}
PAIRS = ("IL", "ID", "IU", "LD", "LU")


def expected(order, graph):
    result = set()
    # Each person has an object proposal. Only the third can be an instrument.
    for guess in range(8):
        chosen = 0
        for i, initial in enumerate(("D", "U", "DI")):
            supported = any(
                guess & (1 << j) and graph & (1 << (3 * j + i)) for j in range(3)
            )
            alternatives = initial + ("L" if supported else "")
            if min(alternatives, key=order.index) in "DU":
                chosen |= 1 << i
        if guess == chosen:
            result.add("".join(str(i + 1) for i in range(3) if guess & (1 << i)) or "-")
    return result


def check(path):
    seen = set()
    counts = Counter()
    for line in path.read_text(encoding="utf-8").splitlines():
        order, bits, edges, encoded = line.split("\t")
        graph = int(edges)
        key = order, graph
        assert order in ORDERS and 0 <= graph < 512 and key not in seen, key
        seen.add(key)
        answers = "".join(str(int(order.index(a) < order.index(b))) for a, b in PAIRS)
        assert bits == answers, (order, bits, answers)
        solutions = encoded.split(",") if encoded else []
        direct = expected(order, graph)
        assert len(set(solutions)) == len(solutions), (key, solutions)
        assert set(solutions) == direct, (key, solutions, direct)
        if len(solutions) == 3:
            assert graph == 238 and order in {"LUDI", "LDUI", "LDIU"}, key
            assert direct == {"1", "2", "3"}, key
        counts[len(solutions)] += 1
    assert len(seen) == 24 * 512
    assert counts == {0: 3022, 1: 8996, 2: 267, 3: 3}, counts
    print(f"Checked {len(seen):,} order and graph combinations. "
          f"Counts by number of solutions {dict(sorted(counts.items()))}.")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
