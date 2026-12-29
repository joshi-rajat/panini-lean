import Panini.Batch.B016
import Panini.Batch.B017
import Panini.Batch.B058
import Panini.Batch.B126
import Panini.Batch.B152
import Panini.Batch.B161
import Panini.Batch.B193
import Panini.Grammar.Visarga

/-!
# What a gati designation predicts

A linked pair comes with a lexical analysis, one verb and two pre-fusion
slots. No competing karmapravacanīya designation, stacked preverbs or
unexpressed intervening words. A free reading only has to use distinct
slots *in this filter*. No assertion that the sentence as a whole, or
every supplied sense with every root, is valid.

For the affirmative, unrepeated absolutives below take the gati compound
as the only source of lyap. We compute the right member, leaving the
phonology of the first word and its boundary open. A separate experiment
with finite karoti tests whether the designation is audible at the seam.

Sources for the lexical readings and position are the Kāśikā and the
comments collected with it. Use the numbers in the Kāśikā text, one
above the file numbers here.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.67.htm
through https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.81.htm
https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/चतुर्थः_पादः
https://sanskritvidya.com/panini/1/4/74
-/

namespace Panini.Derivation.MotionLabels

open Batch
open B016

/-- Preserve the analysis and its order of alternatives. -/
def placed (x : Expression) (v : Verb) (reg : B017.Register) (i j : Nat) : List Bool :=
  (paths x v).filter fun g =>
    if g then B017.placement reg .gati i j else decide (i ≠ j)

-- coverage: 1.4.80 | ordinary | Only a gati reading requires immediate precedence here. A free reading needs distinct slots.
-- connects: Panini.Batch.B016 | Panini.Batch.B017 | ordinary | Filter the actual lexical alternatives by their own placement constraints.
theorem ordinary (x : Expression) (v : Verb) (i j : Nat) (g : Bool) :
    g ∈ placed x v .ordinary i j ↔
      g ∈ paths x v ∧ (if g then j = i + 1 else i ≠ j) := by
  cases g <;> simp [placed, B017.ordinary_placement]

theorem adjacent (x : Expression) (v : Verb) (i : Nat) :
    placed x v .ordinary i (i + 1) = paths x v := by
  apply List.filter_eq_self.mpr
  intro g _
  cases g <;> simp [B017.ordinary_placement]

-- coverage: 1.4.81 | vedic | Reversing two distinct slots preserves every lexical designation in the Vedic filter.
-- coverage: 1.4.82 | vedic | Separation by any number of intervening slots preserves the same paths in that register.
theorem vedic (x : Expression) (v : Verb) (i j : Nat) (h : i ≠ j) :
    placed x v .vedic i j = paths x v := by
  apply List.filter_eq_self.mpr
  intro g _
  cases g <;> simp [B017.vedic_distinct, h]

/-- An optional designation is lost under separation, while a mandatory
one makes the entire local analysis fail. -/
theorem displaced (x : Expression) (v : Verb) (i j : Nat) (hne : i ≠ j)
    (hoff : j ≠ i + 1) :
    placed x v .ordinary i j = if paths x v = [true] then [] else [false] := by
  have h : B017.placement .ordinary .gati i j = false := by
    exact Bool.eq_false_iff.mpr fun e => hoff ((B017.ordinary_placement _ _ _).mp e)
  unfold placed paths
  cases (classify x (some v)).gati <;> simp [h, hne]

-- coverage: 1.4.69 | accha_rejection | At distinct noncanonical slots accha blocks the ordinary pair exactly in the four indeclinable readings of the root sample.
theorem accha_rejection (v : Verb) (m : Morph) (i j : Nat)
    (hne : i ≠ j) (hoff : j ≠ i + 1) :
    placed (.lexical .accha m .ordinary) v .ordinary i j = [] ↔
      m = .indeclinable ∧ (v = .gam ∨ v = .i ∨ v = .dhav ∨ v = .vad) := by
  rw [displaced _ _ _ _ hne hoff, ← acchaVerbs]
  split <;> simp_all

/-! ## From a designation to phonetic outcomes

References for the restricted compound, ktvā, lyap, nasal loss and tuk
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.21.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.37.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.37.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.38.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.71.htm
-/

inductive Head where
  | gam | kr
  deriving DecidableEq, Repr

def Head.verb : Head → Verb
  | .gam => .gam
  | .kr => .kr

def replacement (g : Bool) : B152.Suffix := if g then .lyap else .ktva

/-- Compare with B161 on its whole two-member domain. In the affirmative
application below, gati is precisely the case with such a first member. -/
theorem replacement_agreement (first : Option B161.First) :
    replacement (decide (first ≠ none ∧ first ≠ some .negation)) =
      if B161.absolutiveChoices .ordinary first "ktvā" = ["lyap"]
      then .lyap else .ktva := by
  cases first with
  | none => decide
  | some f => cases f <;> decide

/-- Supply separated markers and the pronounced residue only for the
two affixes in scope. -/
def affix : B152.Suffix → Option B126.Affix
  | .lyap => some ⟨.krt, [.l, .p], [.p .y, .p .a]⟩
  | .ktva => some ⟨.krt, [.k], [.p .t, .p .v, .aa]⟩
  | _ => none

def spell (p : B126.Phone) : String :=
  match p with
  | .p sound => Grammar.Visarga.iast sound
  | .aa => "ā" | .ii => "ī" | .uu => "ū" | .rr => "ṝ"

/-- Split exactly the possible root shapes into prefix and final phone.
Use IAST for kṛ and the shared ASCII subset for B152's gam and ga. -/
def splitRoot : String → Option (B126.Form × B126.Phone)
  | "gam" => some ([.p .g, .p .a], .p .m)
  | "ga" => some ([.p .g], .p .a)
  | "kṛ" => some ([.p .k], .p .«ṛ»)
  | _ => none

def finish (s : B152.Suffix) (stem : String) : Option String := do
  let (pre, last) ← splitRoot stem
  let k ← affix s
  let base := B126.beforeKrt pre last k
  return String.join ((base ++ k.body).map spell)

def realize (head : Head) (g : Bool) : List String :=
  let s := replacement g
  let stems := match head with
    | .gam => B152.finalNasal "gam" s
    | .kr => ["kṛ"]
  stems.filterMap (finish s)

-- coverage: 6.4.37 | gam_forms | The free ktvā branch loses m and gets its t directly from the suffix.
-- coverage: 6.4.38 | gam_forms | Lyap allows both retained m and loss followed by tuk in this root.
-- coverage: 6.1.71 | gam_forms | The exposed short a before p-marked lyap receives t. Retained m blocks it.
-- connects: Panini.Batch.B152 | Panini.Batch.B126 | gam_forms | Compute tuk on each post-deletion stem before appending the residue.
theorem gam_forms (g : Bool) :
    realize .gam g = if g then ["gatya", "gamya"] else ["gatvā"] := by
  cases g <;> decide

theorem kr_forms (g : Bool) :
    realize .kr g = [if g then "kṛtya" else "kṛtvā"] := by
  cases g <;> decide

open B058 (Event prior)

/-- The empty list records a failed event license or a failed placement.
Do not identify these two ways of failing with the free construction. -/
def forms (x : Expression) (head : Head) (a b : Event) (i j : Nat) : List String :=
  if B058.sequenceForms a b (.plain 0) = [.single .ktva] then
    (placed x head.verb .ordinary i j).flatMap (realize head)
  else []

/-- Parse just the five possible right members of this model. -/
def recover (w : String) : Option (Head × Bool) :=
  if w = "gatya" then some (.gam, true)
  else if w = "gamya" then some (.gam, true)
  else if w = "gatvā" then some (.gam, false)
  else if w = "kṛtya" then some (.kr, true)
  else if w = "kṛtvā" then some (.kr, false)
  else none

theorem recover_iff (w : String) (head : Head) (g : Bool) :
    recover w = some (head, g) ↔ w ∈ realize head g := by
  cases head <;> cases g <;> simp [gam_forms, kr_forms]
  all_goals
    unfold recover
    repeat' split
    all_goals simp_all

-- coverage: 3.4.21 | parse_iff | Every output belongs to a strictly earlier event of the same actor in the plain unrepeated sequence.
-- coverage: 7.1.37 | parse_iff | With positive gati compounding as the only lyap source, recovering the right member determines the compound decision.
-- connects: Panini.Batch.B058 | Panini.Batch.B016 | parse_iff | Recover both the required event relation and the lexical path from the pronounced right member.
-- connects: Panini.Batch.B017 | Panini.Batch.B126 | parse_iff | Relate pre-fusion positions to right members computed with tuk.
theorem parse_iff (x : Expression) (head : Head) (a b : Event) (i j : Nat) (w : String) :
    w ∈ forms x head a b i j ↔
      prior a b ∧ ∃ g, recover w = some (head, g) ∧ g ∈ paths x head.verb ∧
        (if g then j = i + 1 else i ≠ j) := by
  unfold forms
  by_cases h : prior a b
  · rw [if_pos ((B058.earlierAgent _ _).mpr h), and_iff_right h, List.mem_flatMap]
    simp only [ordinary, recover_iff]
    exact exists_congr fun _ => and_comm
  · rw [if_neg (mt (B058.earlierAgent _ _).mp h)]
    simp [h]

/-- Exhaustive reasons for a failed derivation. The phonetic steps
never silently remove an otherwise admissible branch. -/
theorem rejected (x : Expression) (head : Head) (a b : Event) (i j : Nat) :
    forms x head a b i j = [] ↔
      ¬ prior a b ∨ i = j ∨ (j ≠ i + 1 ∧ paths x head.verb = [true]) := by
  have total (xs : List Bool) : xs.flatMap (realize head) = [] ↔ xs = [] := by
    cases xs with
    | nil => simp
    | cons g rest => cases head <;> cases g <;> simp [gam_forms, kr_forms]
  unfold forms
  by_cases h : prior a b
  · rw [if_pos ((B058.earlierAgent _ _).mpr h), total]
    by_cases he : i = j
    · subst j
      have blocked : B017.placement .ordinary .gati i i = false :=
        Bool.eq_false_iff.mpr fun e => by
          have := (B017.ordinary_placement _ _ _).mp e
          omega
      simp [placed, blocked]
    by_cases ha : j = i + 1
    · subst j
      simp [adjacent, h, (paths_nonempty_nodup x head.verb).1]
    · rw [displaced _ _ _ _ he ha]
      split <;> simp_all
  · rw [if_neg (mt (B058.earlierAgent _ _).mp h)]
    simp [h]

-- connects: Panini.Batch.B016 | Panini.Batch.B126 | compatible | Computing kṛ with the two actual affixes recovers the lexical gerund projection at adjacent slots.
theorem compatible (x : Expression) (a b : Event) (i : Nat) (h : prior a b) :
    forms x .kr a b i (i+1) = gerunds x := by
  rw [forms, if_pos ((B058.earlierAgent _ _).mpr h), adjacent]
  unfold gerunds
  change (paths x .kr).flatMap _ = _
  unfold paths
  cases (classify x (some .kr)).gati <;> simp [kr_forms]

theorem kr_readback (x : Expression) (a b : Event) (i j : Nat) :
    ("kṛtya" ∈ forms x .kr a b i j ↔ prior a b ∧ true ∈ paths x .kr ∧ j = i + 1) ∧
    ("kṛtvā" ∈ forms x .kr a b i j ↔ prior a b ∧ false ∈ paths x .kr ∧ i ≠ j) := by
  simp [parse_iff, recover, Head.verb]

/-- Two spellings can encode just one lexical path. For gam this is
*exactly* the obligatory gati case with successful placement and time.
In particular optional nasal loss never introduces a free ktvā path. -/
-- connects: Panini.Batch.B016 | Panini.Batch.B152 | gam_pair | The two m-final root outcomes diagnose a single obligatory gati designation.
theorem gam_pair (x : Expression) (a b : Event) (i j : Nat) :
    forms x .gam a b i j = ["gatya", "gamya"] ↔
      prior a b ∧ j = i + 1 ∧ paths x .gam = [true] := by
  have hn : paths x .gam ≠ [true, false] := by simp [optional_iff]
  constructor
  · intro e
    have hw : "gatya" ∈ forms x .gam a b i j := by simp [e]
    simp [parse_iff, recover, Head.verb] at hw
    refine ⟨hw.1, hw.2.2, ?_⟩
    have ht := hw.2.1
    unfold paths at ht hn ⊢
    cases hg : (classify x (some .gam)).gati <;> simp_all
  · rintro ⟨h, rfl, hp⟩
    rw [forms, if_pos ((B058.earlierAgent _ _).mpr h), adjacent]
    simp [Head.verb, hp, gam_forms]

/-- For kṛ two right members instead diagnose two different paths. -/
theorem kr_pair (x : Expression) (a b : Event) (i j : Nat) :
    ("kṛtya" ∈ forms x .kr a b i j ∧ "kṛtvā" ∈ forms x .kr a b i j) ↔
      prior a b ∧ j = i + 1 ∧ paths x .kr = [true, false] := by
  rw [(kr_readback _ _ _ _ _).1, (kr_readback _ _ _ _ _).2]
  unfold paths
  cases (classify x (some .kr)).gati <;> simp
  exact fun h _ => ⟨h, by omega⟩

theorem kr_forced (x : Expression) (a b : Event) (i j : Nat) :
    ("kṛtya" ∈ forms x .kr a b i j ∧ "kṛtvā" ∉ forms x .kr a b i j) ↔
      prior a b ∧ j = i + 1 ∧ paths x .kr = [true] := by
  rw [(kr_readback _ _ _ _ _).1, (kr_readback _ _ _ _ _).2]
  unfold paths
  cases (classify x (some .kr)).gati <;> simp
  exact fun h _ => ⟨h, by omega⟩

/-! ## Recovering the lexical condition from downstream choices -/

def both (x : Expression) (a b : Event) (i j : Nat) : Prop :=
  "kṛtya" ∈ forms x .kr a b i j ∧ "kṛtvā" ∈ forms x .kr a b i j

def forced (x : Expression) (a b : Event) (i j : Nat) : Prop :=
  "kṛtya" ∈ forms x .kr a b i j ∧ "kṛtvā" ∉ forms x .kr a b i j

variable (a b : Event) (i j : Nat)

-- coverage: 1.4.68 | to_setting | With gam the two lyap stems require indeclinable astam, valid event order and immediate precedence.
theorem to_setting (m : Morph) :
    forms (.lexical .astam m .ordinary) .gam a b i j = ["gatya", "gamya"] ↔
      prior a b ∧ j = i + 1 ∧ m = .indeclinable := by
  simp [gam_pair, astamInheritance, purasMorphology]

-- coverage: 1.4.70 | audience | The telling-another reading blocks the otherwise obligatory kṛtya analysis with adas.
theorem audience (s : Sense) :
    forced (.lexical .adas .inflected s) a b i j ↔
      prior a b ∧ j = i + 1 ∧ s ≠ .tellingAnother := by
  simp [forced, kr_forced, adasAudience]

/-- The same test for a pair of outputs has different explanations.
With gam the single designation permits two pronunciations, while
with kṛ concealment allows both the free and the compound reading. -/
-- coverage: 1.4.71 | concealment | Tiras plus gam gives the two compound stems exactly in concealment at an eligible adjacent pair.
-- coverage: 1.4.72 | concealment | The same condition with kṛ licenses one compound and one free right member.
theorem concealment (s : Sense) :
    (forms (particle .tiras s) .gam a b i j = ["gatya", "gamya"] ↔
      prior a b ∧ j = i + 1 ∧ s = .concealment) ∧
    (both (particle .tiras s) a b i j ↔
      prior a b ∧ j = i + 1 ∧ s = .concealment) := by
  rw [gam_pair, tirasRegular _ (by decide), both, kr_pair, (tirasException s).2]
  by_cases h : s = .concealment <;> simp [h]

-- coverage: 1.4.73 | strengthened | Both strengthening particles yield two kṛ choices precisely on the licensed strengthening reading.
theorem strengthened (w : Word) (hw : w ∈ [.upaje, .anvaje]) (s : Sense) :
    both (particle w s) a b i j ↔ prior a b ∧ j = i + 1 ∧ s = .strengthening := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rw [both, kr_pair]
  obtain ⟨hu, ha⟩ := strengtheningPair .kr s
  rcases hw with rfl | rfl <;> simp only [hu, ha] <;>
    by_cases h : s = .strengthening <;> simp [h]

-- coverage: 1.4.74 | newly_acquired | Four bare words yield the two kṛ readings only when a property changes from absent to present.
theorem newly_acquired (w : Word) (hw : w ∈ [.saksat, .mithya, .lavanam, .udakam])
    (m : Morph) (before after : Bool) :
    both (.lexical w m (.transition before after)) a b i j ↔
      prior a b ∧ j = i + 1 ∧ before = false ∧ after = true := by
  rw [both, kr_pair, changeOfState _ hw]
  cases before <;> cases after <;> simp

-- coverage: 1.4.75 | contact | Urasi and manasi lose the kṛtya branch on physical application.
-- coverage: 1.4.76 | contact | Madhye, pade and nivacane inherit the same contrast after positional filtering.
theorem contact (w : Word) (hw : w ∈ [.urasi, .manasi, .madhye, .pade, .nivacane])
    (s : Sense) :
    both (.lexical w .inflected s) a b i j ↔ prior a b ∧ j = i + 1 ∧ s ≠ .placement := by
  rw [both, kr_pair]
  have h : paths (.lexical w .inflected s) .kr =
      (if s ≠ .placement ∧ Verb.kr = .kr then [true, false] else [false]) := by
    rw [List.mem_cons, List.mem_cons] at hw
    rcases hw with rfl | rfl | h
    · exact (urasiManasi _ _ _).1
    · exact (urasiManasi _ _ _).2
    · exact placementInheritance _ h _ _ _
  rw [h]
  by_cases e : s = .placement <;> simp [e]

/-- Beyond the optional series, nityam excludes the free right member
precisely in the relevant sense. In particular, separating a pair in
that sense cannot restore the free reading. -/
-- coverage: 1.4.77 | union | In the marriage reading the two locatives trigger obligatory kṛtya and exclude free kṛtvā.
theorem union (w : Word) (hw : w ∈ [.haste, .panau]) (s : Sense) :
    forced (.lexical w .inflected s) a b i j ↔
      prior a b ∧ j = i + 1 ∧ s = .marriage := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rw [forced, kr_forced]
  obtain ⟨hh, hp⟩ := marriage .kr s .inflected
  rcases hw with rfl | rfl <;> simp [hh, hp]

-- coverage: 1.4.78 | arranged | A favourable result without binding fails the test for mandatory kṛtya with prādhvam.
theorem arranged (tied : Bool) :
    forced (particle .pradhvam (.favour tied)) a b i j ↔
      prior a b ∧ j = i + 1 ∧ tied = true := by
  simp [forced, kr_forced, binding]

-- coverage: 1.4.79 | compared | For jīvikā and upaniṣad the compulsory compound right member identifies a comparison reading.
theorem compared (w : Word) (hw : w ∈ [.jivika, .upanisad]) (m : Morph) (s : Sense) :
    forced (.lexical w m s) a b i j ↔ prior a b ∧ j = i + 1 ∧ s = .comparison := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rw [forced, kr_forced]
  obtain ⟨hj, hu⟩ := likeness .kr s m
  rcases hw with rfl | rfl <;> simp [hj, hu]

/-! ## A seam where sound can hide the analysis

Now supply adjacent karoti as a finite realization of kṛ, assuming
saṃhitā. Use the gati restriction in the Kāśikā on 8.3.42 and the
Bālamanoramā on 1.4.72. The latter reports a competing reading without
that restriction. As in B193, do not further expand a retained ḥ under
the special gati rule. The collision proved below only uses plain ḥ.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.71.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.37.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.40.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.42.htm
-/

inductive Initial where
  | puras (m : Morph)
  | tiras (s : Sense)
  deriving DecidableEq, Repr

def Initial.expr : Initial → Expression
  | .puras m => .lexical .puras m .ordinary
  | .tiras s => particle .tiras s

def Initial.site (z : Initial) (g : Bool) : B193.Site :=
  let link : B193.Link := if g then .gati else .free
  match z with
  | .puras m =>
    { left := "pura", right := "karoti", link := link,
      indeclinable := decide (m = .indeclinable),
      origin := if m = .indeclinable then .bare else .affixal }
  | .tiras _ =>
    { left := "tira", right := "karoti", link := link,
      indeclinable := true, origin := .bare }

/-- Keep separate derivations even if their pronunciations coincide. -/
def finite (z : Initial) (slot : Nat) : List (Bool × String) :=
  (placed z.expr .kr .ordinary slot (slot+1)).flatMap fun g =>
    (B193.forms (z.site g)).map fun w => (g, w)

-- coverage: 1.4.67 | puras_seam | The indeclinable and inflected homonyms are distinguished before karoti.
-- coverage: 8.3.40 | puras_seam | A computed gati designation forces s for indeclinable puras.
-- connects: Panini.Batch.B016 | Panini.Batch.B193 | puras_seam | Morphology determines whether the ordinary visarga alternatives are overridden.
theorem puras_seam (m : Morph) :
    finite (.puras m) i =
      if m = .indeclinable then [(true, "puraskaroti")]
      else [(false, "puraḥkaroti"), (false, "puraẖkaroti")] := by
  rw [finite, adjacent, Initial.expr, purasMorphology]
  cases m <;> decide

-- coverage: 8.3.37 | tiras_seam | Free tiras before karoti admits visarga and jihvāmūlīya in the local model.
-- coverage: 8.3.42 | tiras_seam | In concealment the extra gati reading contributes both ḥ and s through the special rule.
-- connects: Panini.Batch.B016 | Panini.Batch.B193 | tiras_seam | The optional designation and the optional s substitution branch independently within their respective domains.
theorem tiras_seam (s : Sense) :
    finite (.tiras s) i =
      (if s = .concealment then [(true, "tiraḥkaroti"), (true, "tiraskaroti")] else []) ++
      [(false, "tiraḥkaroti"), (false, "tiraẖkaroti")] := by
  rw [finite, adjacent, Initial.expr, (tirasException s).2]
  split <;> rfl

/-- Exact failure of recovery for this finite sample. -/
theorem ambiguous_iff (z : Initial) (w : String) :
    ((true, w) ∈ finite z i ∧ (false, w) ∈ finite z i) ↔
      z = .tiras .concealment ∧ w = "tiraḥkaroti" := by
  cases z with
  | puras m => rw [puras_seam]; split <;> simp
  | tiras s =>
    rw [tiras_seam]
    by_cases h : s = .concealment
    · simp [h]
      constructor
      · rintro ⟨rfl | rfl, h₂⟩ <;> simp_all
      · intro e
        simp [e]
    · simp [h]

theorem no_single_parser (f : String → Bool) :
    ¬ ∀ g w, (g, w) ∈ finite (.tiras .concealment) i → f w = g := by
  intro h
  obtain ⟨ht, hf⟩ := (ambiguous_iff i (.tiras .concealment) "tiraḥkaroti").mpr ⟨rfl, rfl⟩
  exact Bool.noConfusion ((h _ _ ht).symm.trans (h _ _ hf))

private def first : Event := ⟨7, 1, 2, by decide⟩
private def nextEvent : Event := ⟨7, 3, 5, by decide⟩
private def concurrent : Event := ⟨7, 2, 4, by decide⟩
private def otherActor : Event := ⟨8, 3, 5, by decide⟩

theorem positional_tests :
    placed (particle .accha) .vad .ordinary 2 0 = [] ∧
    placed (particle .accha) .vac .ordinary 2 0 = [false] ∧
    placed (particle .accha) .vad .vedic 2 0 = [true] ∧
    forms (particle .astam) .gam first nextEvent 0 1 = ["gatya", "gamya"] ∧
    forms (particle .astam) .gam first nextEvent 0 2 = [] ∧
    forms (particle .tiras .concealment) .kr first nextEvent 0 1 = ["kṛtya", "kṛtvā"] ∧
    forms (particle .tiras .concealment) .kr first nextEvent 0 2 = ["kṛtvā"] ∧
    forms (particle .tiras .concealment) .kr first nextEvent 1 1 = [] := by decide

theorem licensing_tests :
    forms (.lexical .haste .inflected .marriage) .kr first nextEvent 0 1 = ["kṛtya"] ∧
    forms (.lexical .haste .inflected .marriage) .kr first nextEvent 0 2 = [] ∧
    forms (.lexical .haste .inflected .ordinary) .kr first nextEvent 0 2 = ["kṛtvā"] ∧
    forms (.lexical .pade .inflected .placement) .kr first nextEvent 0 1 = ["kṛtvā"] ∧
    forms (particle .upaje .strengthening) .kr first concurrent 0 1 = [] ∧
    forms (particle .upaje .strengthening) .kr first otherActor 0 1 = [] ∧
    forms (particle .upaje .strengthening) .kr first nextEvent 0 1 = ["kṛtya", "kṛtvā"] := by
  decide

end Panini.Derivation.MotionLabels
