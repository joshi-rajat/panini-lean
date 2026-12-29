import Panini.Labels
import Panini.Batch.B001
import Panini.Batch.B002
import Panini.Batch.B115
import Panini.Batch.B160
import Panini.Batch.B170
import Panini.Batch.B175
import Panini.Batch.B185
import Panini.Batch.B198

/-!
# Where technical names change a derivation

The lexical analyses come from Labels. The other fragments independently
compute root classifications, case operations, affix selection or elision.
We keep the original analysis separate from later spelling. Each result
concerns the indicated operation, before unrelated rules or sandhi.

## Ghu

Compare the nine candidates of B001, with pā as the outside control.
In the pra-ni test the preverbs are directly connected to a simple root.
The caller supplies its finite realization in SLP1. On these keys none of
the other lists or original k, kh and ṣ restrictions of 8.4.17–18 apply.
The praṇi examples in the Kāśikā on 1.1.20 illustrate this test.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.20.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.18.htm
-/

namespace Panini.Derivation.TechnicalNames

open Panini.Batch

def lexicalRoot : B001.Root → Labels.Root
  | .duda => .«ḍudāñ»
  | .dan => .«dāṇ»
  | .doRoot => .«do»
  | .deng => .«deṅ»
  | .dudha => .«ḍudhāñ»
  | .dhet => .«dheṭ»
  | .dap => .«dāp»
  | .daip => .daip
  | .paa => .other

def key : B001.Root → String
  | .duda | .dan | .dap => "dA"
  | .doRoot => "do"
  | .deng => "de"
  | .dudha => "DA"
  | .dhet => "De"
  | .daip => "dE"
  | .paa => "pA"

-- coverage: 1.1.20 | ghu_agrees | The six roots identified by lexical family coincide with the possible dā or dhā shapes after the marker exclusion.
-- connects: Panini.Labels | Panini.Batch.B001 | ghu_agrees | Lexical and possible-shape tests agree on both families, both exclusions and pā.
theorem ghu_agrees (r : B001.Root) : Labels.ghu (lexicalRoot r) = B001.isGhu r := by
  cases r <;> decide

def praNi (r : B001.Root) (surface : String) :=
  B198.ni .pra (key r) surface (Labels.ghu (lexicalRoot r))

-- coverage: 8.4.17 | praNi_eq | With pra as trigger, ghu alone among the nine roots forces the retroflex in ni.
-- coverage: 8.4.18 | praNi_eq | The residual candidates dāp, daip and pā instead allow both variants.
-- connects: Panini.Labels | Panini.Batch.B198 | praNi_eq | Supply the lexical ghu flag to the actual prefix operation.
-- connects: Panini.Batch.B001 | Panini.Batch.B198 | praNi_eq | Possible root shape plus marker history predicts whether the preverb ni has an optional spelling.
theorem praNi_eq (r : B001.Root) (surface : String) :
    praNi r surface =
      if B001.isGhu r then ["praRi" ++ surface]
      else ["prani" ++ surface, "praRi" ++ surface] := by
  unfold praNi
  rw [ghu_agrees]
  cases h : B001.isGhu r with
  | true =>
    rw [B198.niMandatory _ _ _ _ (by decide) (.inl rfl)]
    simp [B198.Preverb.text, ← String.append_assoc]
  | false =>
    rw [B198.niResidual _ _ _ (by decide) (by cases r <;> decide)
      (by cases r <;> decide) (by cases r <;> decide) (by cases r <;> decide)]
    simp [B198.Preverb.text, ← String.append_assoc]

theorem shape_insufficient (surface : B001.Root → String) :
    ¬ ∃ test : List B001.Segment → Nat,
      ∀ r : B001.Root, test (B001.possibleShape r) = (praNi r (surface r)).length := by
  rintro ⟨test, h⟩
  have eq := congrArg test B001.same_shape_different_contact.1
  rw [h, h, praNi_eq, praNi_eq] at eq
  exact (by decide : (1 : Nat) ≠ 2) eq

theorem praNi_examples :
    praNi .duda "dadAti" = ["praRidadAti"] ∧
    praNi .dudha "daDAti" = ["praRidaDAti"] ∧
    praNi .dhet "Dayati" = ["praRiDayati"] := by decide

/-!
## The singleton remaining from idam

Use the masculine slots, at the stage where the visible initial of the
ending is known. Only the output of id-lopa enters the singleton test.
The affix record below carries just the number and visible onset used by
B175. Uppercase A is the SLP1 long vowel.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.21.htm
* https://avg-sanskrit.org/sutras/7-2-113.html
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.102.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.103.htm
-/

def number : B170.NumName → B175.Number
  | .sg => .sg
  | .du => .du
  | .pl => .pl

def onset (s : B170.Slot) : B175.Affix := {kind := .sup (number s.num), first := s.initial}

def single (s : B170.Slot) : Option (List Char) :=
  let b := B170.idamMasc s
  if b.length = 1 then some (Labels.atFinal (fun _ => B175.aReplacement (onset s)) b)
  else none

-- coverage: 1.1.21 | single_eq | A single remaining a is a valid final locus for both lengthening and e substitution.
-- coverage: 7.2.113 | single_eq | Only the masculine idam slots with deletion of id enter this test.
-- connects: Panini.Labels | Panini.Batch.B170 | single_eq | The id-lopa result supplies a genuine singleton for endpoint replacement.
-- connects: Panini.Batch.B170 | Panini.Batch.B175 | single_eq | Across all 21 slots the singleton computation agrees with the full final-a routine on precisely its domain.
theorem single_eq (s : B170.Slot) :
    single s = if B170.idamMasc s = ['a'] then
      some (B175.aStem (B170.idamMasc s) (onset s)) else none := by
  obtain ⟨c, n⟩ := s
  cases c <;> cases n <;> decide

-- coverage: 7.3.102 | idam_lengths | The singleton lengthens just for instrumental, dative and ablative dual among these slots.
-- coverage: 7.3.103 | idam_lengths | Plural obliques instead give e, including before bh where the two onset classes overlap.
theorem idam_lengths (s : B170.Slot) :
    (single s = some ['A'] ↔ s.num = .du ∧ s.cas ∈ [B170.CaseName.ins, .dat, .abl]) ∧
    (single s = some ['e'] ↔ s.num = .pl ∧ s.cas ≠ .nom ∧ s.cas ≠ .acc) := by
  obtain ⟨c, n⟩ := s
  cases c <;> cases n <;> decide

-- connects: Panini.Batch.B002 | Panini.Batch.B175 | bhyam_sya | The singleton extension required by ābhyām changes nothing before sya in asya.
theorem bhyam_sya (u : B002.Sup) :
    let s : B170.Slot := match u with
      | .bhyam => ⟨.ins, .du⟩
      | .sya => ⟨.gen, .sg⟩
    let iast := fun c => if c = 'A' then 'ā' else c
    (single s).map (List.map iast) = some (B002.beforeSup true (B170.idamMasc s) u) ∧
    ((single s).map (List.map iast) ≠ some (B002.beforeSup false (B170.idamMasc s) u) ↔
      u = .bhyam) := by
  cases u <;> decide

/-!
## Gha before shortening and āmu

The two inventories overlap in tarap and tamap. For shortening the
body precedes feminine ṅī, and common excludes proper names. The
second test concerns the availability of long āmu, even where a
Vedic alternative is available. Neither test renders the final word.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.22.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.43.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.11.htm
-/

def feminineAffix : B002.Affix → Labels.Affix
  | .tarap => .tarap
  | .tamap => .tamap
  | .datara | .datama => .other

def degreeAffix : B115.Comparison → Labels.Affix
  | .tarap => .tarap
  | .tamap => .tamap
  | .iyasun | .isthan | .none => .other

-- coverage: 1.1.22 | shortening_iff | In the shortening test only underlying tarap and tamap qualify as gha.
-- coverage: 6.3.43 | shortening_iff | Gha branch of shortening for multisyllabic feminine common nouns in ṅī.
-- connects: Panini.Labels | Panini.Batch.B002 | shortening_iff | The affix identity required for shortening is exactly the gha label.
theorem shortening_iff (body : List Sound) (ngi common : Bool) (a : B002.Affix) :
    B002.shortens body ngi common a = true ↔
      Labels.affixLabel (feminineAffix a) = some .gha ∧ ngi = true ∧ common = true ∧
        ∃ x ∈ body, x ∈ decode .a 4 := by
  rw [B002.shorteningCriterion, Labels.gha_iff]
  cases a <;> simp [feminineAffix]

-- coverage: 5.4.11 | amu_iff | Long āmu requires gha, an eligible base and a non-substance comparison.
-- connects: Panini.Labels | Panini.Batch.B115 | amu_iff | Gha selects the same two suffixes in both registers.
theorem amu_iff (w : String) (cls : B115.WordClass) (a : B115.Comparison)
    (t : B115.Target) (reg : B115.Register) :
    B115.Ending.longAmu ∈ B115.degree w cls a t reg ↔
      (w = "kim" ∨ w.toList.getLast? = some 'e' ∨ cls = .finiteVerb ∨ cls = .indeclinable) ∧
      Labels.affixLabel (degreeAffix a) = some .gha ∧ t ≠ .substance := by
  rw [B115.longDegree, Labels.gha_iff]
  cases a <;> simp [degreeAffix]

theorem shortening_not_visible :
    ¬ ∃ f : String → Bool, ∀ a, f (B002.exposed a) =
      B002.shortens [.k, .u, .m, .a, .r] true true a := by
  rintro ⟨f, h⟩
  have yes : f "tara" = true := h .tarap
  have no : f "tara" = false := h .datara
  exact Bool.noConfusion (yes.symm.trans no)

/-!
## Numerals in the two direct plurals

Assume a principal nominal with its lexical analysis, original IAST
spelling and the possibly changed base presented to the ending rule.
The general theorem needs only agreement of the two representations
about the original final ṣ or n test. The small lexicon below verifies
this agreement directly. A supplied long aṣṭā is the 7.2.84 branch.
We do not derive that alternation here. For words outside the numeral
classes, use the common-noun branch as the control.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.25.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.21.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.22.htm
-/

abbrev EdgesAgree (s : Labels.Stem) (citation : String) : Prop :=
  ((Labels.original s).getLast? = some .«ṣ» ∨ (Labels.original s).getLast? = some .n) ↔
    (citation.toList.getLast? = some 'ṣ' ∨ citation.toList.getLast? = some 'n')

/-- Route an analysis to the inflector without consulting the ṣaṭ flag. -/
def kind (s : Labels.Stem) (citation : String) : B160.Kind :=
  if Labels.from25 s then .dati
  else if Labels.samkhya s then .numeral citation.toList else .common

def direct (s : Labels.Stem) (citation current : String) (d : B160.Direct) (neuter : Bool) :=
  B160.rewriteSup .ordinary ⟨current.toList, kind s citation, neuter⟩ (.direct d .pl)

-- coverage: 1.1.24 | direct_luk_iff | Original ṣ or n, with numeral status, contributes ṣaṭ even when the supplied base has changed.
-- coverage: 1.1.25 | direct_luk_iff | Only the numeral ḍati analysis independently supplies ṣaṭ.
-- coverage: 7.1.22 | direct_luk_iff | The principal nominal loses jas or śas exactly for ṣaṭ outside the long eight branch.
-- connects: Panini.Labels | Panini.Batch.B160 | direct_luk_iff | The lexical ṣaṭ test predicts the actual direct plural output for aligned citations of either gender class.
theorem direct_luk_iff (s : Labels.Stem) (citation current : String) (d : B160.Direct)
    (g : Bool) (ha : EdgesAgree s citation) :
    direct s citation current d g = [.luk] ↔
      Labels.sat s = true ∧ ¬ (citation.toList = "aṣṭan".toList ∧ current.toList = "aṣṭā".toList) := by
  have h24 : Labels.from24 s = true ↔ Labels.samkhya s = true ∧
      (citation.toList.getLast? = some 'ṣ' ∨ citation.toList.getLast? = some 'n') := by
    unfold EdgesAgree at ha
    simp [Labels.from24, ha]
  cases hd : Labels.from25 s with
  | true =>
    have hx : citation.toList ≠ "aṣṭan".toList := by
      intro he
      apply Labels.sat_unique_rule s
      refine ⟨h24.mpr ⟨Labels.sat_implies_samkhya s (by simp [Labels.sat, hd]), ?_⟩, hd⟩
      rw [he]
      decide
    simp only [hx, false_and]
    simp [direct, kind, hd, B160.rewriteSup, B160.directEnding, B160.numeralPlural, Labels.sat]
  | false =>
    simp only [Labels.sat, Bool.or_eq_true, h24, hd, direct, kind, B160.rewriteSup,
      B160.directEnding]
    cases hn : Labels.samkhya s <;> cases g <;>
      simp only [Bool.false_eq_true, if_false, if_true, B160.numeralPlural,
        B160.Kind.pronominal, false_and, and_false, true_and, or_false] <;>
      repeat' first | rfl | (split <;> simp_all)
    all_goals simp

def eight : Labels.Stem := .ordinaryNumeral .a [.«ṣ», .«ṭ», .a, .n]

-- coverage: 7.1.21 | eight_priority | Despite ṣaṭ status, long aṣṭā receives auś in both direct plurals.
theorem eight_priority (d : B160.Direct) (g : Bool) :
    Labels.sat eight = true ∧
    direct eight "aṣṭan" "aṣṭā" d g = [.replace "auś"] ∧
    direct eight "aṣṭan" "aṣṭan" d g = [.luk] :=
  ⟨rfl, B160.eightContrast .ordinary d g⟩

/-- The ordinary numeral inventory of B002 omits eight. The four
members it does contain, the nonnumeral control rājan and all of
its nonsimple analyses form the comparison domain. -/
inductive Entry where
  | five | six | seven | hundred | king
  | bahu (sense : Labels.Sense)
  | gana (sense : Labels.Sense)
  | tavat | kati | pati
  deriving DecidableEq, Repr

def Entry.base : Entry → B002.Base
  | .five => .simple "pañcan"
  | .six => .simple "ṣaṣ"
  | .seven => .simple "saptan"
  | .hundred => .simple "śata"
  | .king => .simple "rājan"
  | .bahu s => .bahu (s == .number)
  | .gana s => .gana (s == .number)
  | .tavat => .vatup
  | .kati => .datiTaddhita
  | .pati => .datiKrt

def Entry.analysis : Entry → Labels.Stem
  | .five => .ordinaryNumeral .p [.a, .«ñ», .c, .a, .n]
  | .six => .ordinaryNumeral .«ṣ» [.a, .«ṣ»]
  | .seven => .ordinaryNumeral .s [.a, .p, .t, .a, .n]
  | .hundred => .ordinaryNumeral .«ś» [.a, .t, .a]
  | .king => .other .r [.a, .j, .a, .n]
  | .bahu s => .bahu s
  | .gana s => .gana s
  | .tavat => .vatup [.t, .a]
  | .kati => .dati .taddhita [.k]
  | .pati => .dati .krt [.p]

def Entry.citation (x : Entry) := B002.original x.base

-- coverage: 1.1.23 | numeral_agreement | Both senses of bahu and gaṇa, tāvat, kati and the kṛt control pati agree across two implementations.
-- connects: Panini.Labels | Panini.Batch.B002 | numeral_agreement | Lexical and string classifications agree for saṃkhyā, ṣaṭ and the original ending test on the shared inventory.
theorem numeral_agreement (x : Entry) :
    B002.samkhya x.base = Labels.samkhya x.analysis ∧
    B002.sat x.base = Labels.sat x.analysis ∧
    EdgesAgree x.analysis x.citation ∧ x.citation.toList ≠ "aṣṭan".toList := by
  cases x with
  | bahu s | gana s => cases s <;> decide
  | _ => decide

def ending : B160.Direct → B002.Ending
  | .nom => .jas
  | .acc => .sas

-- connects: Panini.Batch.B002 | Panini.Batch.B160 | principal_luk | On the common inventory a subordinate numeral blocks the prediction made for the bare stem.
theorem principal_luk (x : Entry) (principal : Bool) (current : String)
    (d : B160.Direct) (g : Bool) :
    B002.numeralLuk x.base principal (ending d) = true ↔
      principal = true ∧ direct x.analysis x.citation current d g = [.luk] := by
  obtain ⟨_, hs, ha, hx⟩ := numeral_agreement x
  rw [direct_luk_iff _ _ _ _ _ ha]
  simp only [hx, false_and, not_false_eq_true, and_true]
  cases d <;> simp [B002.numeralLuk, ending, hs]

/-!
Use the branch where the base is unchanged before luk. In the absence
of a following compound member the deleted direct plural leaves a pada
edge. We return only derivations which also lose a final n. The
locative and vocative protections in 8.2.8 cannot apply here.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.8.htm
-/

def bareN (s : Labels.Stem) (citation : String) (d : B160.Direct) (g : Bool) :
    Option (List Sound) :=
  if direct s citation citation d g = [.luk] ∧ (Labels.original s).getLast? = some .n
  then some (B185.nLopa ⟨(Labels.original s).dropLast, .n⟩ true true .other)
  else none

-- coverage: 8.2.7 | bareN_iff | For unchanged principal stems, direct plural luk followed by n loss recovers precisely the body of an n-final numeral.
-- connects: Panini.Batch.B160 | Panini.Batch.B185 | bareN_iff | The actual ending decision licenses a pada-final n operation, with exact inverse on the unchanged branch.
theorem bareN_iff (s : Labels.Stem) (citation : String) (d : B160.Direct) (g : Bool)
    (out : List Sound) (ha : EdgesAgree s citation) :
    bareN s citation d g = some out ↔
      Labels.samkhya s = true ∧ Labels.original s = out ++ [.n] := by
  unfold bareN
  split
  · rename_i h
    have hs := Labels.sat_implies_samkhya s ((direct_luk_iff _ _ _ _ _ ha).mp h.1).1
    obtain ⟨xs, hx⟩ := List.getLast?_eq_some_iff.mp h.2
    simp [B185.nLopa, hs, hx]
  · rename_i h
    refine ⟨by simp, ?_⟩
    rintro ⟨hs, hx⟩
    apply False.elim
    apply h
    refine ⟨(direct_luk_iff _ _ _ _ _ ha).mpr ⟨?_, ?_⟩, by simp [hx]⟩
    · simp [Labels.sat, Labels.from24, hs, hx]
    · rintro ⟨h₁, h₂⟩
      exact (by decide : "aṣṭan".toList ≠ "aṣṭā".toList) (h₁.symm.trans h₂)

theorem n_controls (d : B160.Direct) (g : Bool) :
    bareN Entry.five.analysis "pañcan" d g = some [.p, .a, .«ñ», .c, .a] ∧
    bareN Entry.seven.analysis "saptan" d g = some [.s, .a, .p, .t, .a] ∧
    bareN Entry.king.analysis "rājan" d g = none ∧
    bareN Entry.six.analysis "ṣaṣ" d g = none ∧
    direct Entry.six.analysis "ṣaṣ" "ṣaṣ" d g = [.luk] := by
  cases d <;> cases g <;> decide

/-- Even the last three sound classes of kati and pati coincide. -/
theorem dati_not_visible (d : B160.Direct) :
    ¬ ∃ f : List Sound → List B160.Ending, ∀ x : Entry,
      f (((Labels.original x.analysis).reverse.take 3).reverse) =
        direct x.analysis x.citation x.citation d false := by
  rintro ⟨f, h⟩
  have yes : f [.a, .t, .i] = [.luk] := h .kati
  have no : f [.a, .t, .i] = [.keep (.direct d .pl)] := by
    cases d <;> exact h .pati
  rw [yes] at no
  cases no

/-!
## Bahu in event counts

The speaker supplies the 'many' reading and a contextual time window.
Within B115 this reading requires at least two events. We require
distinct event times as well, taking the time units fine enough to
separate successive occurrences (Nyāsa on 5.4.17). The test checks
one actor performing actions of one kind. The preparatory kṛtvasuc
analysis of B002 admits the numerical sense to this more specific
choice of suffixes.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.20.htm
-/

def bahuFrequency (s : Labels.Sense) (es : List B115.Event) (window : Nat) :
    List B115.Step :=
  match B002.repeated (Entry.bahu s).base true with
  | some (.krtvasuc b) =>
    if (es.map B115.Event.time).Nodup then
      B115.frequencies (B002.original b) .frequency es window
    else []
  | _ => []

-- coverage: 1.1.23 | bahu_iff | The numerical sense of bahu is necessary even for an otherwise admissible set of events.
-- coverage: 5.4.17 | bahu_iff | Numerical bahu gives kṛtvasuc for at least two homogeneous occurrences at distinct times.
-- coverage: 5.4.20 | bahu_iff | Dhā is an additional option exactly when all these events lie within the supplied window.
-- connects: Panini.Batch.B002 | Panini.Batch.B115 | bahu_iff | Pass the sense-sensitive count proposal through event homogeneity and proximity checks.
-- connects: Panini.Labels | Panini.Batch.B115 | bahu_iff | The lexical saṃkhyā label supplies the exact sense guard for the two suffix alternatives.
theorem bahu_iff (s : Labels.Sense) (es : List B115.Event) (window : Nat) :
    let eligible := Labels.samkhya (.bahu s) = true ∧ (es.map B115.Event.time).Nodup ∧
      B115.homogeneous es = true ∧ 2 ≤ es.length
    (("bahu", B115.Ending.krtvasuc) ∈ bahuFrequency s es window ↔ eligible) ∧
    (("bahu", B115.Ending.dha) ∈ bahuFrequency s es window ↔ eligible ∧
      ∀ x ∈ es, ∀ y ∈ es, x.time ≤ y.time + window) := by
  dsimp only
  rw [← B115.closeWithinIff]
  cases s with
  | other =>
    simp [bahuFrequency, B002.repeated, B002.samkhya, Entry.base, Labels.samkhya, Labels.from23]
  | number =>
    by_cases ht : (es.map B115.Event.time).Nodup
    · unfold bahuFrequency
      cases hm : B115.homogeneous es <;> by_cases hn : 2 ≤ es.length <;>
        cases hc : B115.closeWithin es window <;>
        simp [B002.repeated, B002.samkhya, Entry.base, B002.original, B115.frequencies,
          Labels.samkhya, Labels.from23, hm, hn, hc, ht]
    · simp [bahuFrequency, B002.repeated, B002.samkhya, Entry.base, ht]

theorem frequency_controls :
    let es : List B115.Event := [⟨1, "read", 2⟩, ⟨1, "read", 3⟩, ⟨1, "read", 7⟩]
    bahuFrequency .number es 5 = [("bahu", .krtvasuc), ("bahu", .dha)] ∧
    bahuFrequency .number es 4 = [("bahu", .krtvasuc)] ∧
    bahuFrequency .other es 5 = [] ∧
    bahuFrequency .number (⟨2, "read", 4⟩ :: es) 5 = [] ∧
    bahuFrequency .number (⟨1, "read", 2⟩ :: es) 5 = [] := by decide

end Panini.Derivation.TechnicalNames
