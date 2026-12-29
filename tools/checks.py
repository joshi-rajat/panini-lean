"""Check the audited module inventory, dependency reporting, and word console."""

from pathlib import Path
from tempfile import TemporaryDirectory
from certification import certificates, fingerprint, review_roles
from subprocess import run
from unittest import TestCase, main
from unittest.mock import Mock

from connections import check_links, read_edges
from coverage_report import full_sections
from certificate_index import generate
from io import StringIO
from reduction import compute
from explorer import comparison


class ComparisonTests(TestCase):
    def test_river_example(self):
        with Path(".lake/contrast.tsv").open() as f:
            self.assertEqual(comparison(f), {
                "00": [False, False], "01": [True, True],
                "10": [False, True], "11": [True, True],
            })

    def test_invalid_export(self):
        line = "true\tfalse\tfalse\ttrue\n"
        for data in (line, line * 4, line.replace("false", "?")):
            with self.assertRaises(ValueError):
                comparison(StringIO(data))


class SectionTests(TestCase):
    def test_missing_reading(self):
        refs = [f"1.{p}.{n}" for p in range(1, 5) for n in range(1, 9)]
        passing = set(refs)
        rows = [(r, i, f"Panini.Certified.Sample.test{i}") for i, r in enumerate(refs)]
        full = generate(rows, len(refs), full_sections(refs, passing))
        self.assertIn("theorem chapter_1 ", full)
        self.assertNotIn("theorem chapter_2 ", full)
        passing.remove("1.3.4")
        rows = [row for row in rows if row[0] in passing]
        fewer = generate(rows, len(refs), full_sections(refs, passing))
        self.assertIn("theorem pada_1_4 ", fewer)
        self.assertNotIn("theorem pada_1_3 ", fewer)
        self.assertNotIn("theorem chapter_1 ", fewer)

    def test_threshold(self):
        rows = [(f"1.1.{i+1}", i, f"Panini.Certified.Sample.test{i}") for i in range(4)]
        self.assertNotIn("theorem atLeastOneFifth", generate(rows[:-1], 16))
        self.assertIn("theorem atLeastOneFifth", generate(rows, 16))

    def test_half_of_edition(self):
        from coverage_report import catalog
        refs = catalog(Path(".lake/catalog.tsv"))
        rows = [(r, i, f"Panini.Certified.Sample.test{i}") for i, r in enumerate(refs)]
        self.assertNotIn("theorem atLeastHalf", generate(rows[:1991], len(refs)))
        self.assertIn("theorem atLeastHalf", generate(rows[:1992], len(refs)))
        self.assertIn("theorem atLeastHalf", generate(rows[:10], 20))

    def test_three_quarters_of_edition(self):
        from coverage_report import catalog
        refs = catalog(Path(".lake/catalog.tsv"))
        rows = [(r, i, f"Panini.Certified.Sample.test{i}") for i, r in enumerate(refs)]
        name = "theorem atLeastThreeQuarters"
        self.assertNotIn(name, generate(rows[:2987], len(refs)))
        self.assertIn(name, generate(rows[:2988], len(refs)))
        self.assertNotIn(name, generate(rows[:14], 20))
        self.assertIn(name, generate(rows[:15], 20))

    def test_nine_tenths(self):
        from coverage_report import catalog
        refs = catalog(Path(".lake/catalog.tsv"))
        rows = [(r, i, f"Panini.Certified.Sample.test{i}") for i, r in enumerate(refs)]
        name = "theorem atLeastNineTenths"
        self.assertNotIn(name, generate(rows[:3584], len(refs)))
        self.assertIn(name, generate(rows[:3585], len(refs)))
        self.assertNotIn(name, generate(rows[:17], 20))
        self.assertIn(name, generate(rows[:18], 20))

    def test_99_percent_does_not_round_up(self):
        from coverage_report import catalog
        refs = catalog(Path(".lake/catalog.tsv"))
        rows = [(r, i, f"Panini.Certified.Sample.test{i}") for i, r in enumerate(refs)]
        name = "theorem atLeast99Percent"
        self.assertNotIn(name, generate(rows[:3943], len(refs)))
        above = generate(rows[:3944], len(refs))
        self.assertIn(name, above)
        self.assertIn("theorem remainingTotal : checked.remaining.length = 39 ", above)
        self.assertNotIn("theorem everyLocalReading ", above)
        self.assertNotIn(name, generate(rows[:98], 100))
        self.assertIn(name, generate(rows[:99], 100))

    def test_missing_and_full_edition(self):
        from coverage_report import catalog
        refs = catalog(Path(".lake/catalog.tsv"))
        rows = [(r, i, f"Panini.Certified.Sample.test{i}") for i, r in enumerate(refs)]
        missing = generate(rows[:100] + rows[101:], len(refs))
        self.assertIn("theorem remainingTotal : checked.remaining.length = 1 ", missing)
        self.assertIn("theorem partition ", missing)
        self.assertNotIn("theorem everyLocalReading ", missing)
        self.assertNotIn("theorem lookupExact ", missing)
        self.assertNotIn("theorem lookupByWording ", missing)
        self.assertNotIn("theorem bestTextOnly ", missing)
        complete = generate(rows, len(refs))
        self.assertIn("theorem remainingTotal : checked.remaining.length = 0 ", complete)
        self.assertIn("theorem everyLocalReading ", complete)
        self.assertIn("theorem lookupExact ", complete)
        self.assertIn("theorem invalidNotFound ", complete)
        self.assertIn("theorem lookupByWording ", complete)
        self.assertIn("theorem bestTextOnly ", complete)

    def test_duplicate_citations_and_bad_ranks(self):
        a = ("1.1.1", 0, "Panini.Certified.Sample.first")
        b = ("1.1.2", 1, "Panini.Certified.Sample.second")
        with self.assertRaisesRegex(ValueError, "Duplicate citation"):
            generate([a, (a[0], b[1], b[2])], 2)
        for bad in ([b, a], [a, (b[0], a[1], b[2])]):
            with self.assertRaisesRegex(ValueError, "increasing"):
                generate(bad, 2)


class CertificationTests(TestCase):
    """Coverage text is never enough to certify a rule."""

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.path = self.root / "Sample.lean"
        self.path.write_text("-- reading: 1.1.1 | test | Scope | Inputs | https://example.org/\n")
        self.review = self.root / "Sample.tsv"
        self.index = self.root / "exact.txt"
        self.mod = "Panini.Certified.Sample"
        self.name = self.mod + ".test"
        self.claims = {"1.1.1": [(self.mod, self.name, "Claim")]}
        self.row = f"{self.mod}\t{self.name}\t1.1.1\n"
        self.index.write_text(self.row)
        self.header = "# sources " + fingerprint(self.path) + "\n"

    def audit(self):
        fingerprint.cache_clear()
        return certificates(self.claims, self.claims, self.index, self.root, self.root)["1.1.1"]

    def test_verdict(self):
        self.assertEqual(self.audit()["review"], "pending")
        for verdict in ("pass", "hold"):
            self.review.write_text(self.header + f"1.1.1\t{verdict}\tReason\n")
            self.assertEqual(self.audit()["review"], verdict)
        for bad in ("", "1.1.1\tpass\t", "1.1.1\tother\tWhy", "1.1.2\tpass\tWhy",
                    "1.1.1\tpass\tWhy\n1.1.1\tpass\tAgain"):
            self.review.write_text(self.header + bad + "\n")
            with self.assertRaises(ValueError):
                self.audit()

    def test_no_promotion_by_review_alone(self):
        self.review.write_text(self.header + "1.1.1\tpass\tReason\n")
        for invalid in ("", self.row.replace("1.1.1", "1.1.2"),
                        self.row.replace("test", "other"), self.row * 2,
                        self.row + self.row.replace("test", "more")):
            self.index.write_text(invalid)
            with self.assertRaises(ValueError):
                self.audit()

    def test_review_roles(self):
        one = dict(module="A", initial_author="writer", first_reviewer="reviewer",
                   revision_author="editor", revision_reviewer="reviewer")
        review_roles([one], {"A"})
        for bad in ([], [one, one], [dict(one, first_reviewer="writer")],
                    [dict(one, revision_reviewer="")], [dict(one, revision_reviewer="editor")],
                    [dict(one, revision_reviewer="writer")]):
            with self.assertRaises(ValueError):
                review_roles(bad, {"A"})

    def test_changed_source(self):
        self.review.write_text(self.header + "1.1.1\tpass\tReason\n")
        self.path.write_text(self.path.read_text().replace("Scope", "Changed"))
        with self.assertRaisesRegex(ValueError, "stale"):
            self.audit()


class AuditTests(TestCase):
    def test_module_inventory(self):
        expected = {"Panini"} | {
            ".".join(p.with_suffix("").parts) for p in Path("Panini").rglob("*.lean")
        }
        actual = Path(".lake/modules.txt").read_text().splitlines()
        self.assertCountEqual(expected, actual)

    def test_shared_equations(self):
        def read(lines):
            path = Mock()
            path.open.return_value = StringIO(lines)
            return read_edges(path)

        row = "{0}\tP.f.eq_3\tP.f\t_private.{0}.0.P.f.match_1.eq_3\n"
        graph = "".join(row.format(m) for m in ["P.Left", "P.Right", "P.Third"])
        owners, edges = read(graph)
        self.assertIsNone(owners["P.f.eq_3"])
        self.assertEqual(edges["P.f.eq_3"], ("P.f",))
        for invalid in [graph.replace("P.f.eq_3", "P.f.user"),
                        graph.replace("P.f\t", "P.g\t", 1),
                        graph.replace("match_1", "match_2", 1)]:
            with self.assertRaisesRegex(ValueError, "Ambiguous declaration"):
                read(invalid)

    def test_index_is_minimal(self):
        rows = [([], [0]), ([0, 0], []), ([], [0, 1]), ([0], [1, 2])]
        _, paths = compute(rows, [[], [0], [1], [2]])
        self.assertEqual(paths[3][0], (3, 2, 1, 0))
        for bad in ([], [0], [2, 0], [2, 2], [3]):
            with self.assertRaisesRegex(ValueError, "Wrong minimum edge set"):
                compute(rows, [[], [0], [1], bad])

    def test_proof_not_import(self):
        # Use a tiny synthetic graph to exercise the reporting code independently.
        file = Mock()
        file.with_suffix.return_value.parts = ("Panini", "Test")
        owner = {"Panini.Test.ok": "Panini.Test", "bridge": "Panini.Test",
                 "first": "Panini.A", "second": "Panini.B", "unused": "Panini.C"}
        edges = {"Panini.Test.ok": ["first", "bridge"], "bridge": ["second"],
                 "first": [], "second": [], "unused": []}

        def check(other, name="ok"):
            file.read_text.return_value = f"-- connects: Panini.A | Panini.{other} | {name} | test"
            return check_links([file], {"Panini.Test": {"Panini.Test.ok"}}, owner, edges)

        self.assertEqual(check("B")[0][3]["Panini.B"], ["Panini.Test.ok", "bridge", "second"])
        with self.assertRaisesRegex(ValueError, "no dependency"):
            check("C")
        with self.assertRaisesRegex(ValueError, "matches 0"):
            check("B", "missing")
        with self.assertRaisesRegex(ValueError, "two different"):
            check("A")


class WordTests(TestCase):
    def call(self, *args, code=0, program="Words"):
        p = run(["lean", "--run", f"tools/{program}.lean", "--", *args], capture_output=True, text=True,
                encoding="utf-8", timeout=60)
        self.assertEqual(p.returncode, code, p.stderr + p.stdout)
        if code:
            self.assertEqual(p.stdout, "")
            self.assertTrue(p.stderr)
        else:
            self.assertEqual(p.stderr, "")
        return p.stdout.splitlines()

    def test_script(self):
        rows = self.call("ख", "क्ह", "क्", "क", "कि", "ऋ", "उर्ऋत्", "उरृत्", program="Nagari")
        self.assertEqual([line.split("\t")[1] for line in rows],
                         ["kha", "kha", "k", "ka", "ki", "ṛ", "urṛt", "urṛt"])
        self.assertEqual(rows[0].split("\t")[2], "kh a")
        self.assertEqual(rows[1].split("\t")[2], "k h a")
        self.assertEqual(rows[-2].split("\t")[2], "u r | ṛ t")
        self.assertEqual(rows[-1].split("\t")[2], "u r ṛ t")
        self.call("ि", code=1, program="Nagari")
        self.call("क््", code=1, program="Nagari")

    def test_transcription(self):
        import csv
        from collections import Counter
        from text_data import generate

        self.assertEqual(generate(), Path("Panini/TextData.lean").read_text(encoding="utf8"))
        with Path("reports/transcription.tsv").open(encoding="utf8", newline="") as f:
            rows = {r["sutra"]:r for r in csv.DictReader(f, delimiter="\t")}
        self.assertEqual(len(rows), 3983)
        freq = Counter(r["devanagari"] for r in rows.values())
        self.assertEqual(Counter(freq.values()), {1:3867, 2:38, 3:6, 4:1, 7:1, 11:1})
        self.assertEqual(freq["बहुलं छन्दसि"], 11)
        self.assertEqual([k for k,r in rows.items() if "|" in r["tokens"]], ["2.1.43", "7.4.7"])
        self.assertEqual(rows["1.4.2"]["roman"], "vipratiṣedhe paraṃ kāryam")
        self.assertEqual(rows["8.3.37"]["roman"], "kupvoḥ ≍ka≍pau ca")
        self.assertEqual(rows["6.1.130"]["roman"], "ī3 cākravarmaṇasya")
        pairs = {(r["devanagari"], rows[k]["devanagari"] if (k := r["nearest_carried"]) else "")
                 for r in rows.values()}
        self.assertEqual(len(pairs), 3983)

    def test_layouts(self):
        # Check the displayed one-based coordinates independently of Lean.
        lines = self.call("all", program="Layout")
        starts = [i for i, line in enumerate(lines) if line.startswith("## ")]
        self.assertEqual(len(starts), 4)
        expected = None
        for i, nc, ns in zip(starts, [14, 13, 12, 11], [43, 45, 49, 58]):
            self.assertEqual(lines[i], f"## {nc} cuts and {ns} sound positions")
            word = lines[i+2].split()
            self.assertEqual(len(word), ns)
            self.assertEqual(len(set(word)), 42)
            ends = set(map(int, lines[i+4].removeprefix("Cut after positions ").rstrip(".").split(", ")))
            self.assertEqual(len(ends), nc)
            classes = {}
            for row in lines[i+8:i+49]:
                name, start, stop, sounds = (v.strip() for v in row.strip("|").split("|"))
                lo, hi = int(start), int(stop)
                self.assertTrue(1 <= lo <= hi <= ns)
                self.assertIn(hi, ends)
                self.assertEqual(word[lo-1:hi], sounds.split())
                classes[name] = frozenset(sounds.split())
            self.assertEqual(len(classes), 41)
            self.assertEqual(len(set(classes.values())), 41)
            if expected is None:
                expected = classes
            self.assertEqual(classes, expected)
        self.assertEqual(expected["aC"], frozenset("a i u ṛ ḷ e o ai au".split()))
        self.assertEqual(self.call("price", "1", "5", program="Layout")[:3],
                         ["Minimum cost 109", "", "## 12 cuts and 49 sound positions"])
        self.assertEqual(self.call("20", program="Layout")[0], "## 14 cuts and 43 sound positions")
        self.call("10", code=1, program="Layout")
        self.call("price", "-1", "1", code=2, program="Layout")

    def test_abbreviations(self):
        traditional = self.call("all", program="Layout")
        rows = [row for row in traditional if row.startswith("| ")][1:42]
        def cells(row):
            return [item.strip() for item in row.strip("|").split("|")]
        wanted = {cells(row)[0]: set(cells(row)[-1].split()) for row in rows}
        lines = self.call("names", program="Layout")
        i = lines.index("## 45 sound positions and 13 closing letters")
        word = lines[i+2].split()
        self.assertEqual(len(word), 45)
        cuts = {key: int(pos) for key, pos in
                (chunk.split(" = ") for chunk in lines[i+4].split(", "))}
        self.assertEqual(set(cuts), set("ṆKṄCṬMÑṢŚVYRL"))
        self.assertEqual(len(set(cuts.values())), 13)
        names, edits, actual = set(), {}, {}
        for row in lines[i+8:i+49]:
            old, new, start, stop, phones = cells(row)
            initial = old.rstrip("₁₆")[:-1]
            self.assertEqual(new[:-1], initial)
            sound = initial if initial in word[:9] else initial.removesuffix("a")
            self.assertEqual(int(start), word.index(sound) + 1)
            self.assertEqual(int(stop), cuts[new[-1]])
            self.assertEqual(phones.split(), word[int(start)-1:int(stop)])
            actual[old] = set(phones.split())
            names.add(new)
            if old.rstrip("₁₆") != new:
                edits[old] = new
        self.assertEqual(len(names), 41)
        self.assertEqual(actual, wanted)
        self.assertEqual(edits, {"aṆ₁": "aV", "chaV": "chaY"})
        before = {cells(row)[0]: cells(row)[-1].split() for row in rows}
        # The interval search can stop at s once it has seen h.
        # Traditional aL and haL continue to the second occurrence of h.
        for cls in ("aL", "haL"):
            before[cls].append("h")
        after = {cells(row)[0]: cells(row)[-1].split() for row in lines[i+8:i+49]}
        changed = {k for k in before if before[k] != after[k]}
        self.assertEqual(changed, {k for k in before if {"kh", "ch"} <= set(before[k])})
        self.assertEqual(len(changed), 12)
        summary = [cells(row) for row in lines[i+49:] if row.startswith("| ")][1:]
        self.assertEqual([item[0] for item in summary], [k for k in before if k in changed])
        for key, old, new, x, y in summary:
            self.assertEqual((int(old), int(new), x, y),
                             (len(before[key]), len(after[key]), before[key][-1], after[key][-1]))
            if key.endswith("Y"):
                self.assertEqual((x, y, int(new) - int(old)), ("p", "t", 0))
            else:
                self.assertEqual((x, int(new) - int(old)), (y, 2))

    def test_grade_names(self):
        def grades(*args, code=0):
            return self.call(*args, code=code, program="Grades")
        self.assertEqual(grades("a", "HL"), ["a · HL · oral · guṇa (1.1.2)"])
        self.assertEqual(grades("a", "HLLL", "nasal"), ["a · HLLL · nasal · vṛddhi (1.1.1)"])
        self.assertEqual(grades("ai", "HHHHHH"), ["ai · HHHHHH · oral · neither grade"])
        grades("a", "HLL", code=1)
        grades("ai", "HH", code=1)
        grades("a", "X", code=2)
        rows = [row for row in grades("table") if row.startswith("| ")]
        self.assertEqual([line.split("|")[-3:-1] for line in rows[1:5]],
                         [[" 18 ", " 18 "], [" 18 ", " 30 "], [" 30 ", " 30 "], [" 30 ", " 42 "]])
        samples = [cell.strip() for row in rows[6:] for cell in row.strip("|").split("|")[1:]]
        self.assertEqual(len(samples), 27)
        self.assertEqual(samples.count("—"), 5)
        self.assertEqual(samples.count("guṇa (1.1.2)"), 3)
        self.assertEqual(samples.count("vṛddhi (1.1.1)"), 3)
        self.assertEqual(samples.count("neither grade"), 16)

    def test_ambiguity(self):
        narrow = self.call("analyze", "phale")
        wider = self.call("read", "phala", "neuter", "phale")
        self.assertEqual(narrow[1:], ["phala · nominative · dual", "phala · accusative · dual"])
        self.assertEqual(wider, narrow[1:] + ["phala · locative · singular"])

    def test_priority(self):
        def traces(*args):
            return [line.split(" → ") for line in self.call(*args, program="Priority")]

        free = traces("span", "ties", "jhi")
        self.assertEqual(len({tuple(row) for row in free}), 6)
        self.assertCountEqual([row[-1] for row in free], ["bhavanti"] * 5 + ["bhuvanti"])
        self.assertEqual(traces("span", "right", "jhi"), [free[-1]])
        self.assertEqual(free[-1][1::2], ["7.1.3", "6.1.97", "6.4.77"])
        self.assertEqual(traces("span", "scope", "jhi")[0][-1], "bhavanti")
        fused = traces("fused", "ties", "jhi")
        self.assertEqual(fused, [free[0]])
        self.assertEqual(fused[0][::2], ["bhū + a + jhi", "bho + a + jhi", "bhava + jhi",
                                         "bhava + anti", "bhavanti"])
        self.assertEqual(traces("fused", "right", "anti"), [free[-1][2:]])
        self.call("span", "typo", "jhi", program="Priority", code=2)

    def test_experiments(self):
        rows = [line.strip("| ").split(" | ") for line in self.call(program="Experiments")
                if line.startswith(("| Scope |", "| Right |"))]
        self.assertEqual(len(rows), 24)
        self.assertTrue(all(len(r) == 11 and "Unsupported reading" not in r for r in rows))
        self.assertEqual(len({tuple(r[:4]) for r in rows}), 24)
        self.assertEqual(len({tuple(r[4:7]) for r in rows}), 8)
        self.assertEqual(len({tuple(r[4:8]) for r in rows}), 12)
        self.assertEqual(len({tuple(r[5:10]) for r in rows}), 24)
        goal = ["bhavanti", "ajābhiḥ", "bhavya"]
        self.assertEqual(sum(r[4:7] == goal for r in rows), 6)
        for r in rows:
            self.assertEqual(r[-1] == "Yes", r[4:7] == goal)
            self.assertEqual(r[7] == "bhuvanti", r[0] == "Right")
            self.assertEqual(r[8] == "Yes", r[1] == "Span")
            self.assertEqual(r[9] == "ajā", r[2] == "First")

    def test_derivations(self):
        self.assertEqual(self.call("derive", "phala", "acc", "3")[-1].strip(), "6.4.8  phalāni")
        self.assertEqual(self.call("derive", "phala", "gen", "9")[-1].strip(), "surface  phalānām")
        self.assertEqual(self.call("join", "vṛkṣas", "śete"), ["vṛkṣaḥśete", "vṛkṣaśśete"])

    def test_table(self):
        rows = self.call("paradigm", "rāma", "masc")
        self.assertEqual(len(rows), 21)
        self.assertEqual(rows[6], "instrumental · singular · rāmeṇa")
        self.assertEqual(rows[12], "ablative · singular · rāmāt / rāmād")
        self.assertEqual(self.call("read", "rāma", "masc", "rāmād"), ["rāma · ablative · singular"])

    def test_rejection(self):
        self.call("derive", "phala", "gen", "0", code=1)
        self.call("derive", "patra", "nom", "3", code=1)
        self.call("paradigm", "nadī", "neuter", code=1)
        self.call("read", "phala", "neuter", "devau", code=1)
        self.call("derive", "phala", "xyz", "3", code=2)

    def test_verb_readback(self):
        chart = self.call("pac")
        self.assertEqual(len(chart), 60)
        analyses = {}
        for line in chart:
            label, forms = line.rsplit(" · ", 1)
            for word in forms.split(" / "):
                analyses.setdefault(word, []).append(label)
        self.assertEqual(len(analyses), 41)
        self.assertEqual(sum(map(len, analyses.values())), 78)
        self.assertEqual([word for word, rows in analyses.items() if len(rows) > 2], ["pacatām"])
        for w in ["pacatām", "pacatam", "pacataḥ", "pacāmaḥ", "pacyante"]:
            self.assertEqual(self.call("pac", w), analyses[w])
        self.assertEqual(analyses["pacyante"], ["present · third person · plural · passive"])
        self.assertEqual(analyses["pacatam"][0], "imperative · second person · dual · agent · for another")
        self.call("pac", "pacatas", code=1)

    def test_clause(self):
        self.assertEqual(self.call("clause", "passive", "1", "8"), ["bālenaphalānipacyante"])
        self.assertEqual(self.call("parse-clause", "bālaḥphalaṃpacati"),
                         ["active · bāla singular · phala singular"])
        self.call("parse-clause", "bālenaphalānipacyate", code=1)
        self.call("clause", "active", "0", "2", code=1)

    def test_reading_list(self):
        rows = self.call("phala", "acc", "3", program="Sources")
        self.assertEqual(rows[0], "Direct citations (9)")
        self.assertEqual(rows[2], "With all recorded sources (32)")
        full = rows[3].split()
        self.assertEqual(len(set(full)), 32)
        self.assertTrue(set(rows[1].split()) <= set(full))
        self.assertIn("4.2.110 4.2.111", self.call("4.2.112", program="Sources")[1])
        self.assertIn("21 steps", self.call("6.4.117", program="Sources")[0])
        self.assertEqual(self.call("1.1.3", program="Sources")[3], "Minimal index      1.1.1 1.1.2")
        self.assertEqual(self.call("6.1.123", program="Sources")[3], "Minimal index      6.1.122")
        self.call("8.4.69", code=2, program="Sources")


if __name__ == "__main__":
    main()
