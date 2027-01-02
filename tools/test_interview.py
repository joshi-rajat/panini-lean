"""Compare the nine linked tests and three interview formats with elementary comparisons."""

import heapq
import sys
from collections import Counter
from itertools import permutations, product
from pathlib import Path


def predictions(order, scope):
    def beats(a, b):
        return int(order.index(a) < order.index(b))

    late = int(scope[1])
    early = late * int(scope[0])
    choices = [beats(a, b) for a, b in ("LI", "DI", "UI", "DL", "UL")]
    tests = choices + [late * choices[0], late * (1 - choices[0]), late, early]
    return "".join(str(v) for v in tests)


def check(path):
    seen = set()
    classes = {}
    uniform = {}
    frequencies = Counter()
    adaptive_total = uniform_total = 0
    for row in path.read_text(encoding="utf-8").splitlines():
        order, scope, adaptive, fixed, bank, rep, mode, path_bits, alt, policy = row.split("\t")
        assert predictions(alt, policy) == bank
        assert len(path_bits) <= 7 and set(path_bits) <= {"0", "1"}
        assert uniform.setdefault(fixed, (path_bits, alt, policy)) == (path_bits, alt, policy)
        frequencies[fixed] += 1
        adaptive_total += len(adaptive)
        uniform_total += len(path_bits)
        assert (order, scope) not in seen
        seen.add((order, scope))
        assert bank == predictions(order, scope), (order, scope, bank)
        assert fixed == bank[:5] + bank[-2:]
        assert len(adaptive) <= 6 and set(adaptive) <= {"0", "1"}
        assert predictions(rep, mode) == bank
        assert classes.setdefault(fixed, (adaptive, rep, mode)) == (adaptive, rep, mode)
    orders = {"".join(t) for t in permutations("ILDU")}
    assert seen == set(product(orders, ("00", "01", "10", "11")))
    assert all((rep, mode) in seen for _, rep, mode in classes.values())
    codes = {a for a, _, _ in classes.values()}
    assert len(codes) == len(classes) == 54
    assert all(not a.startswith(b) for a in codes for b in codes if a != b)
    counts = Counter(map(len, codes))
    assert counts == {5: 10, 6: 44} and sum(map(len, codes)) == 314
    assert all((rep, mode) in seen for _, rep, mode in uniform.values())
    paths = {a for a, _, _ in uniform.values()}
    assert len(paths) == len(uniform) == 54
    assert all(not a.startswith(b) for a in paths for b in paths if a != b)
    assert Counter(frequencies.values()) == {1: 24, 2: 24, 4: 6}
    # Compare with the optimal prefix code for these 54 frequencies.
    weights = list(frequencies.values())
    heapq.heapify(weights)
    minimum = 0
    while len(weights) > 1:
        merged = heapq.heappop(weights) + heapq.heappop(weights)
        minimum += merged
        heapq.heappush(weights, merged)
    assert uniform_total == minimum == 544 and adaptive_total == 560
    print(f"Equal weight on settings. Totals of {adaptive_total} for the six-step tree "
          f"and {uniform_total} for the seven-step tree. Prefix code minimum {minimum}.")
    print(f"Checked all 96 settings and 54 distinct transcripts. "
          f"Number of behaviors by question count {dict(sorted(counts.items()))}.")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
