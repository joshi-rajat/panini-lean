"""Check the context controls by exhaustive enumeration and inclusion-exclusion."""
from collections import Counter
from itertools import permutations
from math import comb, perm
from unittest import TestCase, main

from context_controls import load_rows, placements, statistics


def inclusion_exclusion(sizes, blanks):
    """An independent count for this edition's three twice-used source texts.

    For k nominated pairs force both copies of each to be in a common group.
    Count their placements and the separated blanks. Unrestricted pairs may
    then fill any remaining positions. Alternate signs over the nominated sets.
    """
    count = 0
    for k in range(4):
        ways = Counter({(0, 0): 1})
        for size in sizes:
            more = Counter()
            for (used, paired), w in ways.items():
                for b in range(min(1, blanks - used) + 1):
                    for r in range(min(k - paired, (size - b) // 2) + 1):
                        choose = comb(k - paired, r) * comb(size, b)
                        slots = perm(size - b, 2 * r) // 2**r
                        more[used+b, paired+r] += w * choose * slots
            ways = more
        free = perm(sum(sizes) - blanks - 2*k, 2*(3-k)) // 2**(3-k)
        count += (-1)**k * comb(3, k) * ways[blanks, k] * free
    return count


class ContextTests(TestCase):
    def test_small_shuffles(self):
        for group, labels in [("AAABB", "xxxyz"), ("AABBCC", "xxyyzz"),
                              ("AAABBC", "xxxxyz"), ("AAAB", "wxyz"),
                              ("AAABBBB", "xxxyyzw"), ("AABBC", "xxxxy")]:
            good, total = placements(Counter(group).values(), Counter(labels).values())
            trials = set(permutations(labels))
            direct = sum(len(set(zip(group, order))) == len(order) for order in trials)
            self.assertEqual(good * len(trials), total * direct)

    def test_edition(self):
        stats = statistics()
        self.assertEqual(stats["histogram"], {1: 3867, 2: 38, 3: 6, 4: 1, 7: 1, 11: 1})
        self.assertEqual([k for _, k in stats["scores"]], [3914, 3953, 3967, 3983, 3983, 3983])
        self.assertEqual(stats["source_histogram"], {1: 105, 2: 3, 5: 1})
        self.assertEqual((stats["repeated"], stats["missing"]), (116, 5))
        self.assertEqual(stats["all"], (24976766712730878288, 32684472059286025440))
        self.assertEqual(stats["fixed"], (190930577016, 203781884130))

    def test_full_inclusion_exclusion(self):
        _, words, source = load_rows()
        freq = Counter(words)
        repeated = [w for w in words if freq[w] > 1]
        known = [w for w, s in zip(words, source) if freq[w] > 1 and s is not None]
        missing = [w for w, s in zip(words, source) if freq[w] > 1 and s is None]
        self.assertEqual(len(missing), len(set(missing)))
        stats = statistics()
        for key, rows, blanks in [("all", repeated, 5), ("fixed", known, 0)]:
            self.assertEqual(inclusion_exclusion(list(Counter(rows).values()), blanks),
                             stats[key][0])


if __name__ == "__main__":
    main()
