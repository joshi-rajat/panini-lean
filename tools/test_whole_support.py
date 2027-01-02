"""Small dependency graphs that make false positives and losses observable."""
import unittest

from whole_support import quarter_counts, unselected_paths, require_full_support
from whole_support import cover_bounds, check_bounds
from whole_support import audit, witnesses, chapter_counts, milestones, spanning_groups, outside_paths


class Support(unittest.TestCase):
    def setUp(self):
        self.root = "Panini.Whole.Sample.proof"
        self.module = "Panini.Whole.Sample"
        self.owners = {self.root: self.module, "middle": self.module, "loop": None,
                       "index": "Panini.CertificateIndex", "a": "A", "b": "B", "c": "C"}
        self.edges = {self.root: ["middle", "index", "loop"], "loop": ["middle", self.root],
                      "middle": ["a"], "a": ["b"], "b": [], "index": ["c"], "c": []}
        self.exact = {"a": "1", "b": "2", "c": "3"}
        self.names = {mod: {name} for name, mod in self.owners.items()}
        self.names[self.module] = {self.root}

    def run_audit(self, expected="1"):
        exported = {(self.owners[t], t): ref for t, ref in self.exact.items()}
        return audit(self.owners, self.edges, self.names, ["1", "2", "3"], exported,
                     [("Sample.proof", "Example", expected)])

    def test_stops_at_rule_and_ignores_index(self):
        self.assertEqual(self.run_audit()[self.root][1], {"1": [self.root, "middle", "a"]})

    def test_shortest_and_deterministic(self):
        self.edges["loop"].append("a")
        self.assertEqual(witnesses(self.root, self.owners, self.edges, self.exact)["1"],
                         [self.root, "loop", "a"])
        self.edges[self.root].append("a")
        self.assertEqual(self.run_audit()[self.root][1]["1"], [self.root, "a"])

    def test_missing_dependency(self):
        with self.assertRaisesRegex(ValueError, "lost local proof"):
            self.run_audit("1 2")

    def test_chapters_deduplicate_and_include_untouched_chapters(self):
        refs = ["1.1.1", "1.1.2", "2.1.1", "8.1.1"]
        self.assertEqual(chapter_counts(refs, ["1.1.1", "1.1.1", "8.1.1"]),
                         [(1, 1, 2), (2, 0, 1), (8, 1, 1)])
        with self.assertRaisesRegex(ValueError, "Unknown catalog reference"):
            chapter_counts(refs, ["2.1.2"])

    def test_spanning_requires_one_theorem_and_collapses_equal_sets(self):
        refs = ["1.1.1", "1.1.2", "8.4.1"]
        inputs = {"a": ("left", refs[:2]), "b": ("right", refs[2:])}
        self.assertEqual(spanning_groups(refs, inputs), {})
        inputs.update({"c": ("one", refs), "d": ("two", refs[::-1]),
                       "e": ("narrow", refs[1:])})
        self.assertEqual(spanning_groups(refs, inputs), {
            frozenset(refs): ["c", "d"], frozenset(refs[1:]): ["e"]})
        self.assertEqual(spanning_groups([], {"none": ("empty", [])}), {})

    def test_matching_cover_and_witnesses(self):
        graph = {"b": {"2", "3"}, "a": {"1", "2"}, "c": {"2", "3"}}
        upper, lower = cover_bounds(graph)
        self.assertEqual((upper, lower), (["a", "b"], ["1", "3"]))
        check_bounds(graph, {"1", "2", "3"}, upper, lower)

    def test_a_triangle_has_an_unresolved_gap(self):
        graph = {"a": {"1", "2"}, "b": {"2", "3"}, "c": {"1", "3"}}
        upper, lower = cover_bounds(graph)
        self.assertEqual((len(upper), len(lower)), (2, 1))
        check_bounds(graph, {"1", "2", "3"}, upper, lower)
        # Even the unchosen theorem must pass the lower bound check.
        with self.assertRaisesRegex(ValueError, "c reaches two"):
            check_bounds(graph, {"1", "2", "3"}, ["a", "b"], ["1", "3"])

    def test_faulty_cover_and_witness_lists(self):
        graph = {"a": {"1"}, "b": {"2"}}
        for picks, refs in [(["a"], ["1"]), (["a", "a", "b"], ["1"]),
                            (["a", "c"], ["1"]), (["a", "b"], ["1", "1"]),
                            (["a", "b"], ["3"])]:
            with self.subTest(picks=picks, refs=refs), self.assertRaises(ValueError):
                check_bounds(graph, {"1", "2"}, picks, refs)

    def test_milestones_require_reaching_the_actual_threshold(self):
        rows = list(milestones(3983, 437))
        self.assertIn((10, 399, 0), rows)
        self.assertIn((30, 1195, 758), rows)
        self.assertIn((50, 1992, 1555), rows)
        self.assertIn((100, 3983, 3546), rows)

    def test_unreached_entries_retain_their_proofs_and_catalog_order(self):
        exported = {("C", "c"): "3", ("A", "a"): "1", ("B", "b"): "2"}
        refs = ["1", "2", "3"]
        self.assertEqual(outside_paths(refs, {"2"}, exported),
                         [("1", "A", "a"), ("3", "C", "c")])
        self.assertEqual(outside_paths(refs, set(refs), exported), [])
        with self.assertRaisesRegex(ValueError, "Unknown catalog"):
            outside_paths(refs, {"5"}, exported)
        exported["A", "d"] = "1"
        with self.assertRaisesRegex(ValueError, "unique local proof"):
            outside_paths(refs, set(), exported)

    def test_loss_outside_declared_minimum_fails_full_support(self):
        exported = {(self.owners[t], t): ref for t, ref in self.exact.items()}
        self.edges["middle"].extend(["b", "c"])

        def check():
            results = self.run_audit(expected="1")
            reached = {r for _, paths in results.values() for r in paths}
            require_full_support(outside_paths(["1", "2", "3"], reached, exported))

        check()
        self.edges["middle"].remove("c")
        with self.assertRaisesRegex(ValueError, r"Lost all selected paths.*\(3\)"):
            check()

    def test_quarter_union_is_not_a_single_theorem(self):
        refs = ["1.1.1", "1.2.1", "1.2.2", "1.2.3", "8.1.1"]
        results = {"z": ("a", refs[:3]), "a": ("b", refs[2:4] + [refs[2]])}
        self.assertEqual(list(quarter_counts(refs, results)),
                         [("1.1", 1, 1, 1, "z"), ("1.2", 3, 3, 2, "a"),
                          ("8.1", 0, 1, 0, None)])
        self.assertEqual(list(quarter_counts(refs[:1], {})), [("1.1", 0, 1, 0, None)])
        with self.assertRaisesRegex(ValueError, "Unknown catalog"):
            list(quarter_counts(refs[:1], results))

    def test_extra_roots_find_preexisting_support_without_filling_gaps(self):
        exported = {(self.owners[t], t): ref for t, ref in self.exact.items()}
        reached = {"1"}
        self.assertEqual(unselected_paths(self.owners, self.edges, self.names, exported, reached), {})
        self.names[self.module].add("middle")
        self.edges["middle"].append("b")
        self.assertEqual(unselected_paths(self.owners, self.edges, self.names, exported, reached),
                         {"2": ["middle", "b"]})
        self.assertEqual(reached, {"1"})
        self.owners["middle"] = None
        self.assertEqual(unselected_paths(self.owners, self.edges, self.names, exported, reached),
                         {"2": [self.root, "middle", "b"]})

    def test_secondary_search_is_limited_to_owned_whole_theorems(self):
        exported = {(self.owners[t], t): ref for t, ref in self.exact.items()}
        self.names[self.module] = {"loop"}
        self.owners["middle"] = "Panini.Elsewhere"
        self.names["Panini.Elsewhere"] = {"middle"}
        self.assertEqual(unselected_paths(self.owners, self.edges, self.names, exported, set()), {})

    def test_graph_definition_is_not_a_proof(self):
        self.names[self.module] = set()
        with self.assertRaisesRegex(ValueError, "Missing derivation theorem"):
            self.run_audit()

    def test_misassigned_certificate(self):
        self.exact["c"] = "2"
        with self.assertRaisesRegex(ValueError, "one RuleExact"):
            self.run_audit()


if __name__ == "__main__":
    unittest.main()
