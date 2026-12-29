import Panini.Integration.PronounEnding
import Panini.Grammar.Paradigm
import Panini.Batch.B027

/-!
# How much of a designation analysis can be read off the forms?

This extends the four masculine queries of PronounEnding to the seven
case rows, the four singular feminine ṅit slots of selected āp stems,
and the compound examples below. The input already fixes the correct
lexeme, sense, construction, gender and intended number. We test local
inflection assuming such a referent. We explicitly reject the dual of
ubhaya, following the commentary at 7.1.52. We take the conventional
unvoiced ablative at pause, preserving grammatical alternatives. We
exclude Vedic options, address, accent and sandhi across words.

On the shared vocabulary the designation hypotheses are exactly those
of Pronouns, including the Nyāsa restriction for ubhaya at 1.1.33.
Compound spellings are supplied, with only one representative per
construction, and the actual expanded phrase for 1.1.30. An empty list
is rejection in this fragment. No claim of independent formation of a
compound or a feminine base is made.

Kāśikā and Nyāsa on the lexical and constructional controls
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.27.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.29.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.30.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.31.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.33.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.34.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.36.htm

For the two longer inflectional paths, see also
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.52.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.103.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.114.htm
-/

namespace Panini.Derivation.PronounPractice

open Panini.Batch Panini.Pronouns Panini.Grammar Panini.Integration
open B063 (Case Count)

abbrev purva : Stem := .relative .purva true false

inductive Item where
  | single (s : Stem)
  | priyaVisva | uttaraPurva | masaPurva (expanded : Bool) | kataraKatama
  deriving DecidableEq, Repr

def Item.base : Item → Base
  | .single s => .single s
  | .priyaVisva => .withFinal (.bahuvrihi false) (.core .visva) rfl
  | .uttaraPurva => .withFinal (.bahuvrihi true) purva rfl
  | .masaPurva e => .withFinal (.trtiya e) purva rfl
  | .kataraKatama => .withFinal .dvandva (.core .katama) rfl

def Item.body : Item → String
  | .single s => PronounEnding.body s
  | .priyaVisva => "priyaviśv"
  | .uttaraPurva => "uttarapūrv"
  | .masaPurva e => if e then "māsena pūrv" else "māsapūrv"
  | .kataraKatama => "katarakatam"

inductive Slot where
  | masc (c : Case) (n : Count)
  | fem (k : B176.Ngit)
  deriving Repr

def task : Slot → Pronouns.Task
  | .masc .nom .pl => .jas
  | _ => .other

def supported : Item → Slot → Bool
  | .single (.core .ubhaya), .masc _ .du => false
  | .single _, .masc _ _ => true
  | .single (.core .sarva), .fem _
  | .single (.relative .purva true false), .fem _
  | .uttaraPurva, .fem _ => true
  | .priyaVisva, .masc .dat .sg
  | .masaPurva _, .masc .dat .sg
  | .kataraKatama, .masc .nom .pl
  | .kataraKatama, .masc .gen .pl => true
  | _, _ => false

/-- Only the final short vowel enters the SLP1 operations. Nuṭ goes to
the ordinary paradigm with its own lengthening and ṇatva. On the suṭ
branch e must be produced before affixal ṣ is tested. -/
def pluralGen (b : String) (mark : Bool) : List String :=
  let k := if mark then B162.Kind.pronoun else .ordinary
  (B162.amStep .speech .genPlural k .basic ['a']).flatMap fun pair =>
    match pair.2 with
    | ['n', 'A', 'm'] => Paradigm.forms b .masc .gen .pl
    | ['s', 'A', 'm'] =>
      let edited := B175.withEnding pair.1 {kind := .sup .pl, first := 's', rest := ['A','m']}
      if edited = "esAm".toList then
        match B194.inflect .affix [.sound .e] [.longA, .sound .m] with
        | [.sound .e, .sound .«ṣ», .longA, .sound .m] => [b ++ "eṣām"]
        | _ => []
      else []
    | _ => []

-- connects: Panini.Batch.B162 | Panini.Batch.B175 | genitive_branches | Pronominal suṭ creates the plural jhal environment.
-- connects: Panini.Batch.B175 | Panini.Batch.B194 | genitive_branches | The newly produced e triggers ṣ in the affix.
-- connects: Panini.Batch.B162 | Panini.Grammar.Paradigm | genitive_branches | Ordinary nuṭ retains the independent paradigm's length and nasal analysis.
-- coverage: 7.1.52 | genitive_branches | Pronominal short a takes suṭ in the masculine genitive plural.
-- coverage: 7.1.54 | genitive_branches | Undesignated short a receives nuṭ instead.
-- coverage: 7.3.103 | genitive_branches | The s of sām gives e for final a in the plural.
-- coverage: 8.3.59 | genitive_branches | The resulting e changes that affixal s to ṣ.
theorem genitive_branches (b : String) :
    pluralGen b true = [b ++ "eṣām"] ∧
    pluralGen b false = [b ++ (if Retroflex.nasalAfter b = 'R' then "āṇām" else "ānām")] := by
  refine ⟨rfl, ?_⟩
  have h := (Paradigm.oblique_nasals b .masc).2.1
  rw [Retroflex.across_long_a] at h
  change Paradigm.forms b .masc .gen .pl ++ [] = _
  rw [List.append_nil, h]

/-- At pause. The small join table handles only the marker-stripped
endings returned by B176 after an ā-final augment. -/
def apJoin (f : B176.Form) : Option String :=
  match f.ending with
  | "ām" => B176.joinLocative f
  | "as" | "e" =>
    if f.aug.toList.getLast? = some 'ā' then
      some (f.base ++ f.last ++ String.mk f.aug.toList.dropLast ++
        (if f.ending = "e" then "ai" else "āḥ"))
    else none
  | _ => none

def feminine (b : String) (k : B176.Ngit) (mark : Bool) : List String :=
  (B176.decline (.ap b (if mark then .pronoun else .ordinary)) (.ngit k)).filterMap apJoin

def apTail : B176.Ngit → String
  | .dat => "ai" | .abl | .gen => "āḥ" | .loc => "ām"

-- coverage: 7.3.113 | feminine_branches | Ordinary non-ordinal āp retains ā and takes yāṭ in all four singular ṅit cells.
-- coverage: 7.3.114 | feminine_branches | Designation combines shortening with syāṭ across all four cells.
theorem feminine_branches (b : String) (k : B176.Ngit) (m : Bool)
    (h₂ : b ≠ "dvitīy") (h₃ : b ≠ "tṛtīy") :
    feminine b k m = [b ++ ((if m then "asy" else "āy") ++ apTail k)] := by
  unfold feminine
  cases m <;> simp only [Bool.false_eq_true, if_false, if_true]
  · rw [B176.apAugment b k h₂ h₃]
    cases k <;> simp only [List.filterMap_cons, B176.Ngit.afterApOrNadi, B176.Ngit.sound, apJoin, String.append_assoc] <;> rfl
  · rw [(B176.pronounAugment b k).1]
    cases k <;> simp only [List.filterMap_cons, B176.Ngit.afterApOrNadi, B176.Ngit.sound, apJoin, String.append_assoc] <;> rfl

/-! ## The combined inflector -/

def Item.finalStem : Item → Stem
  | .single s => s
  | .priyaVisva => .core .visva
  | .uttaraPurva | .masaPurva _ => purva
  | .kataraKatama => .core .katama

def Item.left : Item → String
  | .single _ => ""
  | .priyaVisva => "priya"
  | .uttaraPurva => "uttara"
  | .masaPurva e => if e then "māsena " else "māsa"
  | .kataraKatama => "katara"

theorem segmentation (i : Item) :
    i.body = i.left ++ PronounEnding.body i.finalStem := by
  cases i with
  | masaPurva e => cases e <;> rfl
  | _ => rfl

/-- Only jas and dative are tested on compounds through this route.
Their substitutions are independent of the word's being one of the nine. -/
def four (i : Item) (c : PronounEnding.Cell) (m : Bool) : List String :=
  ((PronounEnding.rewrite i.finalStem c m).filterMap
    (PronounEnding.render i.finalStem)).map (i.left ++ ·)

def realize (i : Item) (s : Slot) (m : Bool) : List String :=
  match s with
  | .masc .nom .pl => four i .nomPl m
  | .masc .dat .sg => four i .dat m
  | .masc .abl .sg => four i .abl m
  | .masc .loc .sg => four i .loc m
  | .masc .gen .pl => pluralGen i.body m
  | .masc c n => [Paradigm.form i.body .masc c n]
  | .fem k => feminine i.body k m

structure Question where
  item : Item
  slot : Slot
  deriving Repr

def ask (p : Priority) (q : Question) : List String :=
  if supported q.item q.slot then
    (outcomes p q.item.base (task q.slot)).flatMap (realize q.item q.slot)
  else []

def masculine (s : Stem) (c : Case) (n : Count) : List String :=
  ask layered ⟨.single s, .masc c n⟩

private theorem single_support (s : Stem) (c : Case) (n : Count) :
    supported (.single s) (.masc c n) =
      !(s == .core .ubhaya && n == .du) := by
  cases s with
  | core w => cases w <;> cases n <;> rfl
  | relative r v a => cases r <;> cases v <;> cases a <;> rfl
  | _ => rfl

-- connects: Panini.Pronouns | Panini.Integration.PronounEnding | four_exact | Reuse of the complete designation and surface alternatives in each of the four original masculine cells.
-- coverage: 7.1.16 | four_exact | Both ablative and locative branches of the qualified nine are preserved.
theorem four_exact (s : Stem) (c : PronounEnding.Cell) :
    masculine s (PronounEnding.coordinates c).1 (PronounEnding.coordinates c).2 =
      PronounEnding.forms s c := by
  have eq : supported (.single s)
      (.masc (PronounEnding.coordinates c).1 (PronounEnding.coordinates c).2) = true := by
    rw [single_support]
    cases c <;> simp [PronounEnding.coordinates]
  unfold masculine ask
  rw [if_pos eq]
  change (outcomes layered (.single s) _).flatMap _ = _
  have render (m : Bool) :
      four (.single s) c m =
      (PronounEnding.rewrite s c m).filterMap (PronounEnding.render s) := by
    simp [four, Item.finalStem, Item.left]
  have aux : ∀ bs : List Bool, bs.flatMap (four (.single s) c) =
      (bs.flatMap (PronounEnding.rewrite s c)).filterMap (PronounEnding.render s) := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih => simp only [List.flatMap_cons, render, List.filterMap_append, ih]
  cases c <;> exact aux _

-- connects: Panini.Pronouns | Panini.Batch.B162 | genitive_default | All single stems select the genitive plural augment by their ordinary designation, even when jas is optional.
-- coverage: 1.1.27 | genitive_default | Exact general sarvādi contrast in the genitive plural including the nasal of the unmarked form.
theorem genitive_default (s : Stem) :
    masculine s .gen .pl = [PronounEnding.body s ++
      (if s.sarvadi then "eṣām"
       else if Retroflex.nasalAfter (PronounEnding.body s) = 'R' then "āṇām" else "ānām")] := by
  have h : supported (.single s) (.masc .gen .pl) = true := by rw [single_support]; simp
  unfold masculine ask
  rw [if_pos h]
  change (outcomes layered (.single s) .other).flatMap (pluralGen (PronounEnding.body s)) = _
  rw [single_other, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  cases s.sarvadi
  · exact (genitive_branches _).2
  · exact (genitive_branches _).1

def five : Case → Count → Bool
  | .nom, .pl | .dat, .sg | .abl, .sg | .loc, .sg | .gen, .pl => true
  | _, _ => false

-- connects: Panini.Pronouns | Panini.Grammar.Paradigm | remaining_cells | The sixteen shared slots use ordinary short-a forms, subject to the lexical number restriction on ubhaya.
theorem remaining_cells (s : Stem) (c : Case) (n : Count) (h : five c n = false) :
    masculine s c n =
      if s = .core .ubhaya ∧ n = .du then []
      else [Paradigm.form (PronounEnding.body s) .masc c n] := by
  have ht : task (.masc c n) = .other := by cases c <;> cases n <;> first | rfl | contradiction
  have hr : realize (.single s) (.masc c n) =
      fun _ => [Paradigm.form (PronounEnding.body s) .masc c n] := by
    cases c <;> cases n <;> first | rfl | contradiction
  simp only [masculine, ask, single_support, Item.base, ht, hr, single_other]
  by_cases hx : s = .core .ubhaya <;> cases n <;> simp [hx]

theorem ubhaya_dual (c : Case) : masculine (.core .ubhaya) c .du = [] := by
  rw [remaining_cells _ _ _ (by cases c <;> rfl)]
  simp

theorem contrasts :
    masculine (.core .ubhaya) .nom .pl = ["ubhaye"] ∧
    masculine (.first .nema) .gen .pl = ["nemeṣām"] ∧
    masculine (.first .prathama) .gen .pl = ["prathamānām"] ∧
    masculine (.relative .uttara true true) .gen .pl = ["uttarāṇām"] ∧
    masculine (.relative .uttara true false) .gen .pl = ["uttareṣām"] ∧
    ask layered ⟨.uttaraPurva, .fem .dat⟩ = ["uttarapūrvasyai", "uttarapūrvāyai"] ∧
    ask layered ⟨.kataraKatama, .masc .gen .pl⟩ = ["katarakatamānām"] ∧
    ask layered ⟨.kataraKatama, .masc .nom .pl⟩ = ["katarakatame", "katarakatamāḥ"] := by
  decide

/-! ## Nine single-cell tests

We compare complete lists, including all optional forms. The competitor
list in each test occurs independently of any scores. The test for the
first group has to use nema. Prathama by itself has only one candidate.
-/

inductive Test where
  | direction | bahu | month | coord | coordJas | first | relative | own | outside
  deriving DecidableEq, Repr

def Test.question : Test → Question
  | .direction => ⟨.uttaraPurva, .fem .dat⟩
  | .bahu => ⟨.priyaVisva, .masc .dat .sg⟩
  | .month => ⟨.masaPurva false, .masc .dat .sg⟩
  | .coord => ⟨.kataraKatama, .masc .gen .pl⟩
  | .coordJas => ⟨.kataraKatama, .masc .nom .pl⟩
  | .first => ⟨.single (.first .nema), .masc .nom .pl⟩
  | .relative => ⟨.single purva, .masc .nom .pl⟩
  | .own => ⟨.single (.sva .own), .masc .nom .pl⟩
  | .outside => ⟨.single (.antara .external), .masc .nom .pl⟩

def Test.expected : Test → List String
  | .direction => ["uttarapūrvasyai", "uttarapūrvāyai"]
  | .bahu => ["priyaviśvāya"]
  | .month => ["māsapūrvāya"]
  | .coord => ["katarakatamānām"]
  | .coordJas => ["katarakatame", "katarakatamāḥ"]
  | .first => ["neme", "nemāḥ"]
  | .relative => ["pūrve", "pūrvāḥ"]
  | .own => ["sve", "svāḥ"]
  | .outside => ["antare", "antarāḥ"]

def signature (q : Question) : List Rule :=
  candidates q.item.base (task q.slot)

theorem observed (j : Test) : ask layered j.question = j.expected := by
  cases j <;> decide

private theorem distinguish (f : Bool → List String)
    (h : (f true).length = 1 ∧ (f false).length = 1 ∧ f true ≠ f false)
    (xs ys : List Bool) (eq : xs.flatMap f = ys.flatMap f) : xs = ys := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h.1
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp h.2.1
  have ne : a ≠ b := by intro same; exact h.2.2 (by rw [ha, hb, same])
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => cases y <;> simp [ha, hb] at eq
  | cons x xs ih =>
    cases ys with
    | nil => cases x <;> simp [ha, hb] at eq
    | cons y ys =>
      cases x <;> cases y <;> simp [ha, hb, ne, Ne.symm ne] at eq
      all_goals rw [ih ys eq]

theorem diagnostic (j : Test) (p r : Priority) :
    ask p j.question = ask r j.question ↔
      alternatives p (signature j.question) = alternatives r (signature j.question) := by
  let f := realize j.question.item j.question.slot
  have h : supported j.question.item j.question.slot = true := by cases j <;> decide
  unfold ask
  rw [if_pos h, if_pos h]
  constructor
  · exact distinguish f (by unfold f; cases j <;> decide) _ _
  · exact fun he => congrArg (List.flatMap f) he

private theorem list_fixed (p : Priority) (l : List Rule)
    (h : l = [] ∨ ∃ r, l = [r]) :
    alternatives p l = alternatives layered l := by
  rcases h with rfl | ⟨r, rfl⟩
  · rfl
  · simp [alternatives, winners]

private theorem classification (b : Base) (t : Pronouns.Task) :
    (∃ j : Test, candidates b t = signature j.question) ∨
    (candidates b t = [] ∨ ∃ r, candidates b t = [r]) := by
  cases b with
  | withFinal c s h =>
    cases c with
    | trtiya _ => exact .inl ⟨.month, rfl⟩
    | bahuvrihi d =>
      cases d
      · exact .inl ⟨.bahu, rfl⟩
      · exact .inl ⟨.direction, rfl⟩
    | dvandva =>
      cases t
      · exact .inl ⟨.coordJas, rfl⟩
      · exact .inl ⟨.coord, rfl⟩
  | single s =>
    cases t with
    | other =>
      right
      cases h : s.sarvadi <;> simp [candidates, h]
    | jas =>
      cases s with
      | core w => exact .inr (.inr ⟨.r27, rfl⟩)
      | first w =>
        cases h : (Stem.first w).sarvadi
        · right; simp [candidates, h, jasRules]
        · left; exact ⟨.first, by simp only [candidates, h]; rfl⟩
      | relative w v n =>
        cases h : (Stem.relative w v n).sarvadi
        · right; simp [candidates, h, jasRules]
        · left; exact ⟨.relative, by simp only [candidates, jasRules, h]; rfl⟩
      | sva sense =>
        cases h : (Stem.sva sense).sarvadi
        · right; simp [candidates, h, jasRules]
        · left; exact ⟨.own, by simp only [candidates, jasRules, h]; rfl⟩
      | antara sense =>
        cases h : (Stem.antara sense).sarvadi
        · right; simp [candidates, h, jasRules]
        · left; exact ⟨.outside, by simp only [candidates, jasRules, h]; rfl⟩

def Passes (p : Priority) := ∀ j : Test, ask p j.question = j.expected

-- connects: Panini.Pronouns | Panini.Batch.B176 | complete | The directional feminine dative is a separating witness for the exception to a general ban.
-- connects: Panini.Pronouns | Panini.Batch.B162 | complete | The genitive plural of the coordinate compound detects the prohibition independently of the jas option.
-- connects: Panini.Pronouns | Panini.Batch.B160 | complete | Nine surface observations are equivalent to correct designation on the whole domain of the scored model.
-- coverage: 1.1.28 | complete | Both directional feminine dative forms force the directional exception to survive.
-- coverage: 1.1.29 | complete | The exclusive priyaviśvāya dative forces the ordinary bahuvrīhi prohibition.
-- coverage: 1.1.30 | complete | The māsapūrvāya test forces the instrumental prohibition, including the expanded case with identical competitors.
-- coverage: 1.1.31 | complete | The ordinary genitive plural katarakatamānām forces the dvandva prohibition.
-- coverage: 1.1.32 | complete | The same compound must permit both jas outcomes independently.
-- coverage: 1.1.33 | complete | Neme and nemāḥ test the actual competition in the first group, unlike prathama.
-- coverage: 1.1.34 | complete | The ordered common pūrva jas pair tests the option for qualified relatives.
-- coverage: 1.1.35 | complete | Possessive sva tests the jas option against its default designation.
-- coverage: 1.1.36 | complete | External antara tests the jas option against its default designation.
theorem complete (p : Priority) : Passes p ↔ Fits p := by
  constructor
  · intro h b t
    rw [← layered_fits b t]
    unfold outcomes
    rcases classification b t with ⟨j, hj⟩ | fixed
    · rw [hj]
      exact (diagnostic j p layered).mp ((h j).trans (observed j).symm)
    · exact list_fixed p _ fixed
  · intro h j
    rw [← observed]
    unfold ask
    rw [h, layered_fits]

theorem score_recovery (p : Priority) : Passes p ↔ Constraints p :=
  (complete p).trans (priority_iff p)

theorem all_forms (p : Priority) (h : Passes p) (q : Question) :
    ask p q = ask layered q := by
  unfold ask
  rw [(complete p).mp h, layered_fits]

/-! ## A lower bound for *any* list of individual questions

For each competition lower the associated rule, retaining the other
eight correct observations. Singletons and empty candidate sets never
separate scores. Consequently one cell, even if it returns two forms,
can rule out at most one of these nine faulty rankings.
-/

def Test.rule : Test → Rule
  | .direction => .r28
  | .bahu => .r29
  | .month => .r30
  | .coord => .r31
  | .coordJas => .r32
  | .first => .r33
  | .relative => .r34
  | .own => .r35
  | .outside => .r36

def lowered (i : Test) : Priority :=
  fun r => if r = i.rule then 0 else layered r + 1

theorem isolate (i j : Test) :
    alternatives (lowered i) (signature j.question) =
      alternatives layered (signature j.question) ↔ i ≠ j := by
  cases i <;> cases j <;> decide

theorem fails_one (i j : Test) :
    ask (lowered i) j.question = j.expected ↔ i ≠ j := by
  rw [← observed, diagnostic, isolate]

def Sufficient (qs : List Question) : Prop :=
  ∀ p, (∀ q ∈ qs, ask p q = ask layered q) → Fits p

def tests : List Test :=
  [.direction, .bahu, .month, .coord, .coordJas, .first, .relative, .own, .outside]

theorem nine_suffice : Sufficient (tests.map Test.question) := by
  intro p h
  apply (complete p).mp
  intro j
  have mem : j ∈ tests := by cases j <;> decide
  exact (h j.question (List.mem_map_of_mem mem)).trans (observed j)

theorem required (qs : List Question) (h : Sufficient qs) (i : Test) :
    signature i.question ∈ qs.map signature := by
  apply Classical.byContradiction
  intro no
  refine (fails_one i i).mp ?_ rfl
  apply (complete _).mpr (h _ ?_) i
  intro q hq
  have eq : alternatives (lowered i) (signature q) = alternatives layered (signature q) := by
    rcases classification q.item.base (task q.slot) with ⟨j, hj⟩ | fixed
    · change signature q = _ at hj
      rw [hj, isolate]
      rintro rfl
      exact no (List.mem_map.mpr ⟨q, hq, hj⟩)
    · exact list_fixed _ _ fixed
  change outcomes (lowered i) q.item.base (task q.slot) =
    outcomes layered q.item.base (task q.slot) at eq
  unfold ask
  rw [eq]

private theorem subset_length {α : Type} [DecidableEq α] {xs ys : List α}
    (distinct : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    have mem : x ∈ ys := sub (by simp)
    have sub' : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := by rintro rfl; exact fresh hy
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hy))
    have le := ih rest sub'
    rw [List.length_erase_of_mem mem] at le
    have pos := List.length_pos_iff_exists_mem.mpr ⟨x, mem⟩
    rw [List.length_cons]
    omega

theorem minimum_nine (qs : List Question) (h : Sufficient qs) : 9 ≤ qs.length := by
  have sub : (tests.map Test.question).map signature ⊆ qs.map signature := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    exact required qs h j
  have bound := subset_length (by decide) sub
  simp only [List.length_map] at bound
  exact bound

/-! ## When the governed pronoun can show the genitive plural

We ask about a plural masculine dependent of a single kṛt head.
Representative readings are past patient kṛta, present patient mata,
an intransitive place derivative such as śayita, agent kṛtavat and
the tṛc control sraṣṭṛ. We exclude śeṣa, ditransitives and competing
agents or objects. An expressed role has no open dependent slot.
The two kta exceptions override the niṣṭhā clause without changing
the designation of the suffix itself.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.69.htm
-/

inductive Governor where
  | kta (reading : B027.KtaReading)
  | ktavatu | trc
  deriving DecidableEq

def Governor.krt : Governor → B002.Krt
  | .kta _ => .kta
  | .ktavatu => .ktavatu
  | .trc => .trc

def Governor.head : Governor → B027.Head
  | .kta r => .kta r
  | .ktavatu => .ktavatu
  | .trc => .trc

def restored (g : Governor) : Bool :=
  g == .kta .presentPatient || g == .kta .intransitivePlace

def caseOf : B027.Vibhakti → Case
  | .gen => .gen | .instr => .instr | .acc => .acc | .dat => .dat

def dependent (s : Stem) (g : Governor) (role : B027.Role) : List String :=
  (B027.markKrt g.head ⟨0, role⟩ []).flatMap fun c => masculine s (caseOf c) .pl

-- connects: Panini.Batch.B002 | Panini.Batch.B027 | dependent_exact | The niṣṭhā clause predicts the ordinary fallback after checking for expressed roles and the two kta exceptions.
-- coverage: 1.1.26 | dependent_exact | Kta and ktavatu, contrasting with tṛc, govern the two different fallbacks in the unexceptional readings.
-- coverage: 2.3.67 | dependent_exact | The agent of present patient kta obtains a genitive even under niṣṭhā.
-- coverage: 2.3.68 | dependent_exact | The agent of intransitive place kta also receives the restored genitive.
-- coverage: 2.3.69 | dependent_exact | Ordinary past patient kta gives instrumental agent, ktavatu accusative object.
theorem dependent_exact (s : Stem) (g : Governor) (r : B027.Role) :
    dependent s g r =
      if !B027.openRole g.head r then []
      else if r = .instrument then masculine s .instr .pl
      else if B002.nistha g.krt && !restored g then
        masculine s (if r = .agent then .instr else .acc) .pl
      else masculine s .gen .pl := by
  have resolve : B027.markKrt g.head ⟨0, r⟩ [] =
      if !B027.openRole g.head r then []
      else if r = .instrument then [.instr]
      else if B002.nistha g.krt && !restored g then
        [if r = .agent then .instr else .acc]
      else [.gen] := by
    cases g with
    | kta k => cases k <;> cases r <;> decide
    | _ => cases r <;> decide
  rw [dependent, resolve]
  split
  · rfl
  split
  · simp [caseOf]
  split
  · split <;> simp [caseOf]
  · simp [caseOf]

private theorem fixed_plurals (s : Stem) :
    masculine s .instr .pl = [PronounEnding.body s ++ "aiḥ"] ∧
    masculine s .acc .pl = [PronounEnding.body s ++ "ān"] := by
  rw [remaining_cells _ _ _ rfl, remaining_cells _ _ _ rfl]
  simp only [reduceCtorEq, and_false, if_false, List.cons.injEq, and_true]
  have hi := Paradigm.form_mem (PronounEnding.body s) .masc .instr .pl
  have ha := Paradigm.form_mem (PronounEnding.body s) .masc .acc .pl
  have eq : Paradigm.forms (PronounEnding.body s) .masc .instr .pl =
      [PronounEnding.body s ++ "aiḥ"] := by
    unfold Paradigm.forms
    cases (Retroflex.nasalAfter (PronounEnding.body s) == 'R') <;> rfl
  rw [eq, List.mem_singleton] at hi
  rw [(Paradigm.oblique_nasals _ .masc).2.2, List.mem_singleton] at ha
  exact ⟨hi, ha⟩

private theorem same_end (b x y : String) : b ++ x = b ++ y ↔ x = y := by
  constructor
  · intro h
    have H : b.toList ++ x.toList = b.toList ++ y.toList := congrArg String.toList h
    exact congrArg String.mk (List.append_cancel_left H)
  · exact fun h => congrArg (b ++ ·) h

-- connects: Panini.Batch.B027 | Panini.Batch.B162 | recover_genitive | The surface eṣām requires both a genitive-licensing relation and independent sarvādi membership.
theorem recover_genitive (s : Stem) (g : Governor) (r : B027.Role) :
    PronounEnding.body s ++ "eṣām" ∈ dependent s g r ↔
    s.sarvadi = true ∧ ((g = .trc ∧ r = .object) ∨ (restored g = true ∧ r = .agent)) := by
  have tests : (PronounEnding.body s ++ "eṣām" ∈ masculine s .gen .pl ↔
      s.sarvadi = true) ∧
      PronounEnding.body s ++ "eṣām" ∉ masculine s .instr .pl ∧
      PronounEnding.body s ++ "eṣām" ∉ masculine s .acc .pl := by
    rw [genitive_default, (fixed_plurals s).1, (fixed_plurals s).2]
    cases s.sarvadi <;> by_cases hn : Retroflex.nasalAfter (PronounEnding.body s) = 'R' <;>
      simp [hn, same_end]
  obtain ⟨hg, hi, ha⟩ := tests
  rw [dependent_exact]
  cases g with
  | kta k =>
    cases k <;> cases r <;>
      simp [Governor.head, Governor.krt, B027.openRole, B002.nistha, restored, hg, hi, ha]
  | _ =>
    cases r <;> simp [Governor.head, Governor.krt, B027.openRole, B002.nistha, restored, hg, hi, ha]

theorem governed_examples :
    dependent (.core .sarva) (.kta .pastPatient) .agent = ["sarvaiḥ"] ∧
    dependent (.core .sarva) (.kta .presentPatient) .agent = ["sarveṣām"] ∧
    dependent (.core .sarva) .ktavatu .agent = [] ∧
    dependent (.core .sarva) .ktavatu .object = ["sarvān"] ∧
    dependent (.core .sarva) .trc .object = ["sarveṣām"] ∧
    dependent (.first .prathama) .trc .object = ["prathamānām"] := by decide

/-! ## Independent layer analysis and a limit of the nine tests

B002 carries a choice through a history. For the genitive plural the
non-jas purpose uses the dative as a proxy for designation only. The
fold treats all non-jas purposes alike. No dative suffix is used to
realize a genitive. In the nested example we follow Nyāsa on 1.1.29,
with vasana in the sense of a dwelling. The general fold theorem is
about the implementation on lists. The linguistic comparison covers
only the listed constructions and this one attested nested history.
-/

def Test.lexeme : Test → B002.Lexeme
  | .direction | .month | .relative => .purva .fixedByLimit
  | .bahu => .visva
  | .coord | .coordJas => .katama
  | .first => .nema
  | .own => .sva .sons true
  | .outside => .antara .external

def Test.layers : Test → List B002.Layer
  | .direction => [.directionalCompound]
  | .bahu => [.bahuvrihi]
  | .month => [.instrumental false]
  | .coord | .coordJas => [.dvandva]
  | _ => []

def proxy : Slot → B002.Query
  | .fem _ => .feminineDative
  | .masc .nom .pl => .jas
  | _ => .dative

def flags : B002.Choice → List Bool
  | .regular => [false]
  | .pronoun => [true]
  | .both => [true, false]

def byLayers (i : Test) : List String :=
  let q := i.question
  (flags (B002.through i.lexeme (proxy q.slot) i.layers)).flatMap
    (realize q.item q.slot)

theorem nonjas_proxy (w : B002.Lexeme) (ls : List B002.Layer)
    (q : B002.Query) (h : q ≠ .jas) :
    B002.through w q ls = B002.through w .dative ls := by
  have hi : B002.initial w q = B002.initial w .dative := by
    cases q <;> first | rfl | contradiction
  have hs : B002.step q = B002.step .dative := by
    funext c l
    cases l <;> cases q <;> first | rfl | contradiction
  rw [B002.through, hi, hs]
  rfl

-- connects: Panini.Batch.B002 | Panini.Pronouns | independent_iff | Matching B002's independent choice fold on the nine realized witnesses characterizes fit on all single-layer designation queries.
theorem independent_iff (p : Priority) :
    (∀ i : Test, ask p i.question = byLayers i) ↔ Fits p := by
  have agree : ∀ i : Test, byLayers i = i.expected := by intro i; cases i <;> decide
  simp only [agree]
  exact complete p

theorem expanded :
    ask layered ⟨.masaPurva true, .masc .dat .sg⟩ = ["māsena pūrvāya"] ∧
    ask layered ⟨.single purva, .masc .dat .sg⟩ = ["pūrvasmai"] ∧
    flags (B002.through (.purva .fixedByLimit) .dative [.instrumental true]) =
      outcomes layered (Item.masaPurva true).base .other := by decide

def barrier (q : B002.Query) : B002.Layer → Bool
  | .bahuvrihi | .instrumental _ => true
  | .dvandva => q != .jas
  | _ => false

theorem history (q : B002.Query) (ls : List B002.Layer) (c : B002.Choice) :
    ls.foldl (B002.step q) c = .regular ↔
      c = .regular ∨ ∃ l ∈ ls, barrier q l = true := by
  induction ls generalizing c with
  | nil => simp
  | cons l ls ih =>
    have step : B002.step q c l = .regular ↔ c = .regular ∨ barrier q l = true := by
      cases l <;> cases q <;> cases c <;> simp [B002.step, barrier]
    rw [List.foldl_cons, ih, step]
    simp [or_assoc]

/-- The ordinary and pronominal branches both pass through the actual
short-a rewrite. Only the left component of the form is supplied. -/
def coordinateJas (b : String) (w : B002.Lexeme) (inside : List B002.Layer) : List String :=
  (flags (B002.through w .jas (inside ++ [.dvandva]))).flatMap fun mark =>
    let noun : B160.Nominal :=
      ⟨b.toList ++ ['a'], if mark then .pronoun else .common, false⟩
    (B160.rewriteSup .ordinary noun (.direct .nom .pl)).filterMap fun e =>
      match e with
      | .replace "śī" => some (b ++ "e")
      | .keep (.direct .nom .pl) => some (b ++ "āḥ")
      | _ => none

-- connects: Panini.Batch.B002 | Panini.Batch.B160 | coordinate_exact | A prior barrier extinguishes the śī branch even though the final layer is dvandva.
-- coverage: 1.1.29 | coordinate_exact | A prior ordinary bahuvrīhi survives the outer dvandva in the Nyāsa history.
-- coverage: 1.1.32 | coordinate_exact | The optional jas realization requires a surviving designation on entry to the final layer.
theorem coordinate_exact (b : String) (w : B002.Lexeme) (inside : List B002.Layer) :
    coordinateJas b w inside =
      if B002.initial w .jas = .regular ∨ ∃ l ∈ inside, barrier .jas l = true
      then [b ++ "āḥ"] else [b ++ "e", b ++ "āḥ"] := by
  simp only [coordinateJas, B002.through, List.foldl_append, List.foldl_cons, List.foldl_nil,
    ← history]
  cases inside.foldl (B002.step .jas) (B002.initial w .jas) <;>
    simp [B002.step, flags, B160.rewriteSup, B160.directEnding, B160.numeralPlural,
      B160.Kind.pronominal]

theorem nested_contrast :
    coordinateJas "katarakatam" .katama [] =
      ask layered ⟨.kataraKatama, .masc .nom .pl⟩ ∧
    coordinateJas "vastrāntaravasanāntar" (.antara .external) [.bahuvrihi] =
      ["vastrāntaravasanāntarāḥ"] ∧
    "vastrāntaravasanāntare" ∉
      coordinateJas "vastrāntaravasanāntar" (.antara .external) [.bahuvrihi] ∧
    outcomes layered (.withFinal .dvandva (.antara .external) rfl) .jas =
      [true, false] := by decide

end Panini.Derivation.PronounPractice
