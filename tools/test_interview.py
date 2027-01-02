"""Compare the nine linked tests and two interview formats with elementary comparisons."""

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
    for row in path.read_text(encoding="utf-8").splitlines():
        order, scope, adaptive, fixed, bank, rep, mode = row.split("\t")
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
    print(f"Checked all 96 settings and 54 distinct transcripts. "
          f"Number of behaviors by question count {dict(sorted(counts.items()))}.")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
