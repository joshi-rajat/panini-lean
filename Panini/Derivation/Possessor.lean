import Panini.Batch.B106
import Panini.Batch.B107
import Panini.Batch.B108
import Panini.Batch.B163
import Panini.Batch.B185
import Panini.Batch.B186
import Panini.Grammar.Paradigm

/-!
# Possession, competing taddhitas and masculine nominatives

The input distinguishes the item present (nominative), its intended
genitive possessor or locative locus, and the number of masculine
referents to describe. The count of items witnessing possession is
independent of that last number. Ordinary prose, nonvocative, at pause.
The caller supplies the intended relation and a suitable referent.
No accent, compounds, proper names or Vedic extensions.

Use the Kāśikā's sensory reading of rasādi. The emotion reading
permits the ordinary proposals, exemplified by rasika. For yava we
study just the matup branch as a control for yavādi. The inventory
is limited to these derivational families and readings.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.95.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.99.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.131.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.136.htm
-/

namespace Panini.Derivation.Possessor

open Batch Grammar
open Batch.B063 (Count)
open Batch.B106 (Support Affix)

inductive Item where
  | staff | taste | emotion | foam | happiness | strength | barley
  deriving Repr, DecidableEq

/-- All the selected bases end in short a. Aspirates are single sounds. -/
def Item.initial : Item → List Sound
  | .staff => [.d, .a, .«ṇ», .«ḍ»]
  | .taste | .emotion => [.r, .a, .s]
  | .foam => [.ph, .e, .n]
  | .happiness => [.s, .u, .kh]
  | .strength => [.b, .a, .l]
  | .barley => [.y, .a, .v]

def Item.edge (x : Item) : B185.Edge := ⟨x.initial, .a⟩

def spell : Sound → String
  | .a => "a" | .i => "i" | .u => "u" | .«ṛ» => "ṛ" | .«ḷ» => "ḷ"
  | .e => "e" | .o => "o" | .ai => "ai" | .au => "au"
  | .k => "k" | .kh => "kh" | .g => "g" | .gh => "gh" | .«ṅ» => "ṅ"
  | .c => "c" | .ch => "ch" | .j => "j" | .jh => "jh" | .«ñ» => "ñ"
  | .«ṭ» => "ṭ" | .«ṭh» => "ṭh" | .«ḍ» => "ḍ" | .«ḍh» => "ḍh" | .«ṇ» => "ṇ"
  | .t => "t" | .th => "th" | .d => "d" | .dh => "dh" | .n => "n"
  | .p => "p" | .ph => "ph" | .b => "b" | .bh => "bh" | .m => "m"
  | .y => "y" | .r => "r" | .l => "l" | .v => "v"
  | .«ś» => "ś" | .«ṣ» => "ṣ" | .s => "s" | .h => "h"

def iast (xs : List Sound) := String.join (xs.map spell)
def Item.word (x : Item) := iast x.edge.sounds

def relation (f : Support) : B107.Relation :=
  if f.relatedCase = .gen then .possessor else .locus

/-- B106 asks whether the pair is actually proposed. Supply the
ordinary short-a proposal before testing the lexical restrictions. -/
def propose (x : Item) (f : Support) : Bool :=
  decide (x ≠ .barley ∧ .ini ∈ B107.ordinary x.word (relation f))

def initialOptions (x : Item) (f : Support) : List Affix :=
  B106.possessives f x.word (.literal (if x = .taste then .sensory else .ordinary))
    (propose x f)

def iniRule (x : Item) : List Affix :=
  (B108.iniRoutes (.simple x.word) .ordinary .elsewhere).filterMap fun
    | .matup => some .matup
    | .ini => some .ini
    | _ => none

/-- The later ini prescriptions specialize the suffix set within a
licensed possession relation. Their fixed lists supersede the ordinary
pair. A special list alone does not establish possession. -/
def select (x : Item) (f : Support) : List Affix :=
  let opts := initialOptions x f
  if opts.isEmpty || (iniRule x).isEmpty then opts else iniRule x

def inventory (x : Item) (c : B106.Vibhakti) : List Affix :=
  match x with
  | .staff | .emotion => if c = .gen then [.matup, .ini, .«ṭhan»] else [.matup]
  | .taste | .barley => [.matup]
  | .foam => [.matup, .lac, .ilac]
  | .happiness => [.ini]
  | .strength => [.matup, .ini]

-- coverage: 5.2.115 | proposal_iff | On ordinary eligible short-a readings propose ini and ṭhan for a genitive possessor, excluding the locative.
-- connects: Panini.Batch.B106 | Panini.Batch.B107 | proposal_iff | The case in the existential support determines both members of the proposed pair.
theorem proposal_iff (x : Item) (f : Support) :
    (propose x f = true ↔ x ≠ .barley ∧ f.relatedCase = .gen) ∧
    (propose x f = true ↔ x ≠ .barley ∧
      .than ∈ B107.ordinary x.word (relation f)) := by
  have ha : x.word.toList.getLast? = some 'a' := by cases x <;> decide
  obtain ⟨hi, ht, _⟩ := B107.shortA_iff x.word (relation f)
  simp only [propose, decide_eq_true_eq, hi, ht, ha]
  simp [relation]

-- coverage: 5.2.94 | selected | An intended positive witness with nominative item and genitive possessor or locative locus gates the entire derivation.
-- coverage: 5.2.95 | selected | Sensory rasa suppresses the pair available in the emotional reading.
-- coverage: 5.2.99 | selected | Phena licenses lac and ilac beside matup, excluding the ordinary short-a pair.
-- coverage: 5.2.131 | selected | Sukha has only ini in this possessive reading.
-- coverage: 5.2.136 | selected | Bala retains both matup and ini, suppressing ordinary ṭhan.
-- connects: Panini.Batch.B106 | Panini.Batch.B108 | selected | The sukha and bala special lists replace ordinary choices only after existential licensing.
theorem selected (x : Item) (f : Support) :
    select x f = (if f.valid then inventory x f.relatedCase else []) ∧
    (B108.iniRoutes (.simple x.word) .ordinary .elsewhere ≠ [] ↔
      x = .happiness ∨ x = .strength) := by
  have aux : B108.iniRoutes (.simple x.word) .ordinary .elsewhere ≠ [] ↔
      x = .happiness ∨ x = .strength := by cases x <;> decide
  refine ⟨?_, aux⟩
  unfold select initialOptions B106.possessives
  cases h : f.valid
  · rfl
  · simp only [propose, relation]
    rcases f with ⟨b, c, z, t⟩
    cases c <;> cases x <;> rfl

theorem licensed (x : Item) (f : Support) :
    select x f ≠ [] ↔ f.baseCase = .nom ∧
      (f.relatedCase = .gen ∨ f.relatedCase = .loc) ∧ 0 < f.count ∧ f.intended = true := by
  have hn : inventory x f.relatedCase ≠ [] := by cases x <;> cases f.relatedCase <;> decide
  rw [(selected x f).1]
  simp [hn, B106.Support.valid]

/-!
## Preserve the derivational category

The stem spelling anticipates the visible m or v. Inflection instead
works on the underlying mat until the length and num decisions are
complete. The dictionary argument tested on the original base supplies
the initial consonant only at the later Tripādī step.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.9.htm
-/

/-- A local stem carries its inflectional class. The abstract ini
window presupposes that no earlier sound triggers ṇatva. The selected
ini bases have no such trigger or have an intervening blocker (s in rasa). -/
inductive Stem where
  | matup (e : B185.Edge)
  | ini (pre : String)
  | thematic (pre : String)
  deriving Repr, DecidableEq

def Stem.text : Stem → String
  | .matup e => iast e.sounds ++ iast (B185.matup B185.sampleYavadi e)
  | .ini pre => pre ++ "in"
  | .thematic pre => pre ++ "a"

def realize (x : Item) : Affix → Option Stem
  | .matup => some (.matup x.edge)
  | .ini => some (.ini ((B107.realize x.word .ini).dropRight 2))
  | .«ṭhan» => some (.thematic ((B107.realize x.word .than).dropRight 1))
  | .lac => some (.thematic (x.word ++ "l"))
  | .ilac => some (.thematic ((B107.realize x.word .ilac).dropRight 1))
  | _ => none

def stems (x : Item) (f : Support) :=
  ((select x f).filterMap (realize x)).map Stem.text

-- coverage: 8.2.9 | matup_edge | Final a turns mat into vat on these stems except yavādi yava, with arbitrary dictionary and initial material in the general test.
theorem matup_edge (ys : List (List Sound)) (pre : List Sound) :
    B185.matup ys ⟨pre, .a⟩ =
      (if pre ++ [.a] ∈ ys then [.m, .a, .t] else [.v, .a, .t]) := by
  by_cases h : pre ++ [.a] ∈ ys <;> simp [B185.matup, B185.maEdge, B185.Edge.sounds, h]

-- connects: Panini.Batch.B185 | Panini.Batch.B107 | edge_check | On these bases the short-a local rendering agrees with the dictionary decision precisely outside yava.
theorem edge_check (x : Item) :
    (x.edge.sounds ∈ B185.sampleYavadi ↔ x = .barley) ∧
    (B185.matup B185.sampleYavadi x.edge =
      if x = .barley then [.m, .a, .t] else [.v, .a, .t]) ∧
    ((realize x .matup).map Stem.text = some (B107.realize x.word .matup) ↔
      x ≠ .barley) ∧
    (realize x .ini).map Stem.text = some (B107.realize x.word .ini) ∧
    (realize x .«ṭhan»).map Stem.text = some (B107.realize x.word .than) := by
  cases x <;> decide

-- connects: Panini.Batch.B106 | Panini.Batch.B108 | special_stems | For every valid frame realize exactly the independent sukha and bala ini-rule stem lists.
theorem special_stems (f : Support) (hf : f.valid = true) :
    stems .happiness f = B108.iniForms (.simple "sukha") .ordinary ∧
    stems .strength f = B108.iniForms (.simple "bala") .ordinary ∧
    stems .foam f = ["phenavat", "phenala", "phenila"] := by
  unfold stems
  rw [(selected .happiness f).1, (selected .strength f).1, (selected .foam f).1, hf]
  exact ⟨rfl, rfl, rfl⟩

/-!
## Strong endings

We compute length on the *pre-num* suffix, as in the Kāśikā on
6.4.14. Both -in and -mat need just their two final segments for this
decision. Prefix independence is proved on arbitrary reversed strings.
The affix matup has the marker u, ini does not have a uk marker.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.13.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.23.htm
-/

def lengthSlot : Count → B151.Ending
  | .sg => .su | .du => .au | .pl => .jas

def numSlot : Count → B163.Ending
  | .sg => .su | .du => .au | .pl => .jas

def longMat (n : Count) :=
  B151.nominal .ordinary (lengthSlot n) .atu ['t','a','m']

def longIn (n : Count) :=
  B151.nominal .ordinary (lengthSlot n) .lexical ['n','i']

-- coverage: 6.4.12 | length_window | Restrict -in lengthening in the dual and plural despite strong nominative au and jas.
-- coverage: 6.4.13 | length_window | The -in i lengthens before nonvocative su, independently of all earlier sounds.
-- coverage: 6.4.14 | length_window | Matup a lengthens before su prior to insertion of n, excluding the other nominatives.
-- connects: Panini.Batch.B151 | Panini.Batch.B163 | length_window | Translate strong slots to the same number, separating general strong status from su-specific length.
theorem length_window (rev : List Char) (n : Count) :
    B151.strong (lengthSlot n) = true ∧ B163.strong false (numSlot n) = true ∧
    B151.nominal .ordinary (lengthSlot n) .atu ('t' :: 'a' :: 'm' :: rev) =
      (longMat n).map (· ++ rev) ∧
    B151.nominal .ordinary (lengthSlot n) .lexical ('n' :: 'i' :: rev) =
      (longIn n).map (· ++ rev) ∧
    longMat n = [['t', if n = .sg then 'A' else 'a', 'm']] ∧
    longIn n = [['n', if n = .sg then 'I' else 'i']] := by
  cases n <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def toMat : List Char → Option B163.Stem
  | ['t','a','m'] => some [.listed .m, .listed .a, .listed .t]
  | ['t','A','m'] => some [.listed .m, .aa, .listed .t]
  | _ => none

def nasal (pre : B163.Stem) (n : Count) :=
  ((longMat n).filterMap toMat).flatMap fun xs =>
    B163.nonNeuter (pre ++ xs) (.affix (some .u)) (numSlot n)

def quantity : Count → B163.Phone
  | .sg => .aa | _ => .listed .a

-- coverage: 7.1.70 | nasal_window | Matup supplies the uk marker for num throughout the masculine nominative. Loss of the marker would miss every insertion.
-- coverage: 1.1.47 | nasal_window | Place n between the quantity-adjusted a vowel and final t, independent of earlier vowels.
-- connects: Panini.Batch.B151 | Panini.Batch.B163 | nasal_window | The selected length survives u-triggered num insertion with any preceding material.
theorem nasal_window (pre : B163.Stem) (n : Count) :
    (B151.nominal .ordinary (lengthSlot n) .atu ['t','a','m']).filterMap toMat =
      [[.listed .m, quantity n, .listed .t]] ∧
    nasal pre n = B163.one (pre ++ [.listed .m, quantity n, .listed .n, .listed .t]) ∧
    B163.nonNeuter (pre ++ [.listed .m, quantity n, .listed .t])
      (.affix none) (numSlot n) = B163.one (pre ++ [.listed .m, quantity n, .listed .t]) := by
  have hv : B163.vowel (quantity n) = true := by cases n <;> decide
  have hm := B163.num_at_last_vowel (pre ++ [.listed .m]) [.listed .t]
    (quantity n) hv (by decide)
  rw [List.append_assoc, List.append_assoc] at hm
  refine ⟨by cases n <;> rfl, ?_, by cases n <;> rfl⟩
  have eq : nasal pre n = B163.one (B163.num (pre ++ [.listed .m, quantity n, .listed .t])) :=
    by cases n <;> rfl
  exact eq.trans (congrArg B163.one hm)

/-- Adding n first moves a out of the penultimate position. -/
theorem reversed_order_fails (rev : List Char) :
    B151.nominal .ordinary .su .atu ('t' :: 'n' :: 'a' :: 'm' :: rev) =
      ['t' :: 'n' :: 'a' :: 'm' :: rev] ∧
    B151.nominal .ordinary .su .atu ('t' :: 'n' :: 'a' :: 'm' :: rev) ≠
      ['t' :: 'n' :: 'A' :: 'm' :: rev] := by
  exact ⟨rfl, by
    change ['t' :: 'n' :: 'a' :: 'm' :: rev] ≠ ['t' :: 'n' :: 'A' :: 'm' :: rev]
    simp⟩

/-!
## Nominal boundaries

The nominative s is elided after both consonantal stems. Before
8.2.23 the matup stem still ends in t. Thus 8.2.7 cannot delete the n
which only becomes final through the later loss of t.
https://avg-sanskrit.org/sutras/6-1-68.html
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm
-/

def ending (n : Count) (last : Sound) : List Sound :=
  match B063.sup .nom n with
  | "su" => (B126.endingResidue (.p last) .neither .su [.p .s]).map B126.Phone.radical
  | "au" => [.au]
  | "jas" => [.a, .s]
  | _ => []

def boundary (n : Count) (last : Sound) :=
  B185.nLopa ⟨[], last⟩ true (ending n last).isEmpty .other ++ ending n last

-- coverage: 6.1.68 | ending_window | Single s of su elides after both consonants, contrasting thematic a.
-- coverage: 8.2.7 | ending_window | The ini nasal is word-final after su loss, retaining n before au or as. The matup t is still present.
-- connects: Panini.Batch.B063 | Panini.Batch.B126 | ending_window | The nominative slot determines whether the consonant-conditioned loss of s applies.
-- connects: Panini.Batch.B126 | Panini.Batch.B185 | ending_window | Establish simultaneous word and stem edge through su elision before dental n loss.
theorem ending_window (n : Count) :
    (B063.sup .nom n = "su" ↔ n = .sg) ∧
    B126.endingResidue (.p .a) .neither .su [.p .s] = [.p .s] ∧
    (ending n .n = [] ↔ n = .sg) ∧
    boundary n .n = (if n = .sg then [] else .n :: ending n .n) ∧
    B185.nLopa ⟨[], .t⟩ true (ending n .t).isEmpty .other = [.t] ∧
    boundary n .t = .t :: ending n .t := by
  cases n <;> decide

def translate : B163.Phone → B186.Phone
  | .listed phon => .basic phon
  | .aa => .«ā» | .ii => .«ī» | .uu => .«ū» | .rr => .«ṝ»

def display : B186.Phone → String
  | .basic phon => spell phon
  | .«ā» => "ā" | .«ī» => "ī" | .«ū» => "ū" | .«ṝ» => "ṝ"

/-- Apply the single change of suffix onset while keeping the actual
post-num vowel and nasal. The lexical choice is made on the base. -/
def assemble (n : Count) (head : Sound) (f : B163.Form) : Option B186.Form :=
  match f.body with
  | [.listed .m, v, .listed .n, .listed .t] =>
    some (.basic head :: translate v :: .basic .n :: (boundary n .t).map B186.Phone.basic)
  | _ => none

def matWindow (n : Count) (head : Sound) :=
  ((nasal [] n).filterMap (assemble n head)).map B186.padaLopa

-- coverage: 8.2.23 | mat_contact | Only the singular loses t of nt. The dual and plural retain both consonants before a vowel.
-- connects: Panini.Batch.B163 | Panini.Batch.B186 | mat_contact | The post-num nasal survives the single final cluster deletion, whichever matup onset is selected.
theorem mat_contact (n : Count) (head : Sound) :
    (nasal [] n).map B163.Form.body =
      [[.listed .m, quantity n, .listed .n, .listed .t]] ∧
    matWindow n head = [B186.padaLopa
      (.basic head :: translate (quantity n) :: .basic .n :: (boundary n .t).map B186.Phone.basic)] ∧
    matWindow n head = [match n with
      | .sg => [.basic head, .«ā», .basic .n]
      | .du => [.basic head, .basic .a, .basic .n, .basic .t, .basic .au]
      | .pl => [.basic head, .basic .a, .basic .n, .basic .t, .basic .a, .basic .s]] := by
  cases n <;> exact ⟨rfl, rfl, rfl⟩

-- coverage: 8.2.1 | final_order | For 8.2.7 the deletion of t by 8.2.23 is invisible. A second pass would lose the surviving n.
-- connects: Panini.Batch.B185 | Panini.Batch.B186 | final_order | A general nt-final input shows why the late cluster loss must not feed earlier n-lopa.
theorem final_order (pre : B186.Form) :
    let late := B186.padaLopa (pre ++ [.basic .n, .basic .t])
    late = pre ++ [.basic .n] ∧
    B185.view (.ordinary 23) 7 .other (pre ++ [.basic .n, .basic .t]) late =
      pre ++ [.basic .n, .basic .t] ∧
    B186.dropN late ≠ late := by
  have he := (B186.final_loss_iff pre (.basic .n) (.basic .t)).mpr (by decide)
  dsimp only
  rw [he]
  refine ⟨rfl, rfl, ?_⟩
  simp [B186.dropN]

def matTails (e : B185.Edge) (n : Count) : List String :=
  match B185.matup B185.sampleYavadi e with
  | [head, .a, .t] =>
    (matWindow n head).flatMap fun z => Paradigm.pause (String.join (z.map display))
  | _ => []

def inTails (n : Count) : List String :=
  (longIn n).flatMap fun
    | ['n', v] => Paradigm.pause ((if v = 'I' then "ī" else "i") ++ iast (boundary n .n))
    | _ => []

def Stem.nominatives (n : Count) : Stem → List String
  | .matup e => (matTails e n).map (iast e.sounds ++ ·)
  | .ini pre => (inTails n).map (pre ++ ·)
  | .thematic pre => Paradigm.forms pre .masc .nom n

-- connects: Panini.Batch.B185 | Panini.Grammar.Paradigm | mat_nominatives | Decline both realizations of matup with the same pausal conversion for the plural.
theorem mat_nominatives (pre : List Sound) (n : Count) :
    let e : B185.Edge := ⟨pre, .a⟩
    let onset := if e.sounds ∈ B185.sampleYavadi then "m" else "v"
    let right := match n with | .sg => "ān" | .du => "antau" | .pl => "antas"
    (Stem.matup e).nominatives n =
      (Paradigm.pause (onset ++ right)).map (iast e.sounds ++ ·) ∧
    (Stem.matup e).nominatives n =
      [iast e.sounds ++ (onset ++ match n with
        | .sg => "ān" | .du => "antau" | .pl => "antaḥ")] := by
  dsimp only [Stem.nominatives, matTails]
  rw [matup_edge]
  by_cases h : pre ++ [.a] ∈ B185.sampleYavadi <;>
    simp only [B185.Edge.sounds, h, if_true, if_false] <;> cases n <;> exact ⟨rfl, rfl⟩

-- connects: Panini.Batch.B151 | Panini.Grammar.Paradigm | in_nominatives | The -in nominatives have singular-only lengthening and plural final-s treatment at pause.
theorem in_nominatives (pre : String) (n : Count) :
    B151.nominal .ordinary (lengthSlot n) .lexical ['n','i'] = longIn n ∧
    (Stem.ini pre).nominatives n =
      (Paradigm.pause (match n with | .sg => "ī" | .du => "inau" | .pl => "inas")).map
        (pre ++ ·) ∧
    (Stem.ini pre).nominatives n =
      [pre ++ (match n with | .sg => "ī" | .du => "inau" | .pl => "inaḥ")] := by
  cases n <;> exact ⟨rfl, rfl, rfl⟩

/-!
## One output per licensed branch

The algorithm retains the affix and typed stem beside the final word
so a caller can inspect the derivation without guessing from a string.
-/

structure Row where
  affix : Affix
  stem : Stem
  surface : String
  deriving Repr, DecidableEq

def branch (x : Item) (n : Count) (a : Affix) : List Row :=
  (realize x a).toList.flatMap fun s =>
    (s.nominatives n).map fun w => ⟨a, s, w⟩

def generate (x : Item) (f : Support) (n : Count) :=
  (select x f).flatMap (branch x n)

def forms (x : Item) (f : Support) (n : Count) :=
  (generate x f n).map Row.surface

theorem row_iff (x : Item) (f : Support) (n : Count) (a : Affix) (s : Stem) (w : String) :
    ⟨a,s,w⟩ ∈ generate x f n ↔
      a ∈ select x f ∧ realize x a = some s ∧ w ∈ s.nominatives n := by
  simp [generate, branch, List.mem_flatMap]
  constructor
  · rintro ⟨b, hb, t, ht, u, hu, rfl, rfl, rfl⟩
    exact ⟨hb, ht, hu⟩
  · rintro ⟨hb, ht, hu⟩
    exact ⟨a, hb, s, ht, w, hu, rfl, rfl, rfl⟩

theorem supported (x : Item) (f : Support) (a : Affix) (h : a ∈ select x f) :
    a = .matup ∨ a = .ini ∨ a = .«ṭhan» ∨ a = .lac ∨ a = .ilac := by
  rw [(selected x f).1] at h
  split at h
  · cases x <;> simp only [inventory] at h <;>
      try split at h
    all_goals cases a <;> first | decide | simp at h
  · contradiction

-- connects: Panini.Batch.B106 | Panini.Grammar.Paradigm | one_branch | Semantic licensing guarantees exactly one masculine nominative on each selected route, including the three thematic suffixes.
theorem one_branch (x : Item) (f : Support) (n : Count) (a : Affix) (h : a ∈ select x f) :
    ∃ s w, branch x n a = [⟨a, s, w⟩] := by
  have build (s : Stem) (hs : realize x a = some s) (hc : (s.nominatives n).length = 1) :
      ∃ t w, branch x n a = [⟨a, t, w⟩] := by
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hc
    exact ⟨s, w, by simp [branch, hs, hw]⟩
  have themed (p : String) : ((Stem.thematic p).nominatives n).length = 1 := by
    simpa [Stem.nominatives] using Paradigm.alternatives p .masc .nom n
  rcases supported x f a h with rfl | rfl | rfl | rfl | rfl
  · apply build (.matup x.edge) rfl
    unfold Item.edge
    rw [(mat_nominatives x.initial n).2]
    rfl
  · apply build (.ini ((B107.realize x.word .ini).dropRight 2)) rfl
    rw [(in_nominatives _ n).2.2]
    rfl
  · exact build _ rfl (themed _)
  · exact build _ rfl (themed _)
  · exact build _ rfl (themed _)

theorem branches_preserved (x : Item) (f : Support) (n : Count) :
    (generate x f n).map Row.affix = select x f := by
  suffices aux : ∀ as : List Affix, (∀ a ∈ as, a ∈ select x f) →
      (as.flatMap (branch x n)).map Row.affix = as from aux _ fun _ ha => ha
  intro as
  induction as with
  | nil => intro; rfl
  | cons a as ih =>
    intro hs
    obtain ⟨s, w, hw⟩ := one_branch x f n a (hs a (by simp))
    have tail := ih fun b hb => hs b (List.mem_cons_of_mem a hb)
    rw [List.flatMap_cons, hw, List.map_append, tail]
    rfl

theorem exact_count (x : Item) (f : Support) (n : Count) :
    (forms x f n).length = (select x f).length ∧
    (forms x f n ≠ [] ↔ f.valid = true) := by
  have hl : (forms x f n).length = (select x f).length := by
    rw [forms, List.length_map, ← branches_preserved x f n, List.length_map]
  refine ⟨hl, ?_⟩
  rw [← List.length_pos_iff, hl, List.length_pos_iff, licensed]
  simp [B106.Support.valid]

def possession (k : Nat) : Support := ⟨.nom, .gen, k, true⟩
def location (k : Nat) : Support := ⟨.nom, .loc, k, true⟩

theorem witness_independent (x : Item) (f : Support) (n : Count) (j k : Nat)
    (hj : 0 < j) (hk : 0 < k) :
    forms x {f with count := j} n = forms x {f with count := k} n ∧
    forms x {f with count := 0} n = [] := by
  unfold forms generate
  rw [(selected x {f with count := j}).1, (selected x {f with count := k}).1,
    (selected x {f with count := 0}).1]
  simp [B106.Support.valid, hj, hk]

/-- With any positive witness count, changing only the supporting
case removes exactly two staff alternatives. -/
theorem staff_contrast (k : Nat) (hk : 0 < k) (n : Count) :
    forms .staff (location k) n =
      (forms .staff (possession k) n).take 1 ∧
    (forms .staff (possession k) n).length = 3 ∧
    (forms .staff (location k) n).length = 1 := by
  rw [show forms .staff (location k) n = forms .staff (location 1) n from
        (witness_independent .staff (location k) n k 1 hk (by decide)).1,
      show forms .staff (possession k) n = forms .staff (possession 1) n from
        (witness_independent .staff (possession k) n k 1 hk (by decide)).1]
  cases n <;> decide

/-- Sharing a stem spelling leaves the sensory and emotional readings
distinct. The latter alone contributes rasika in the genitive frame. -/
theorem rasa_contrast (f : Support) :
    Item.taste.word = Item.emotion.word ∧
    (select .taste f ≠ select .emotion f ↔ f.valid = true ∧ f.relatedCase = .gen) ∧
    ("rasikaḥ" ∈ forms .emotion f .sg ↔ f.valid = true ∧ f.relatedCase = .gen) ∧
    "rasikaḥ" ∉ forms .taste f .sg := by
  refine ⟨rfl, ?_⟩
  unfold forms generate
  rw [(selected .taste f).1, (selected .emotion f).1]
  cases f.valid
  · simp
  · rcases f with ⟨b, c, z, t⟩
    dsimp only
    cases c <;> decide

def table (x : Item) := [Count.sg, .du, .pl].map (forms x (possession 1))

theorem staff_and_foam :
    table .staff = [["daṇḍavān", "daṇḍī", "daṇḍikaḥ"],
      ["daṇḍavantau", "daṇḍinau", "daṇḍikau"], ["daṇḍavantaḥ", "daṇḍinaḥ", "daṇḍikāḥ"]] ∧
    table .foam = [["phenavān", "phenalaḥ", "phenilaḥ"],
      ["phenavantau", "phenalau", "phenilau"], ["phenavantaḥ", "phenalāḥ", "phenilāḥ"]] := by
  decide

theorem lexically_restricted :
    table .happiness = [["sukhī"], ["sukhinau"], ["sukhinaḥ"]] ∧
    table .strength = [["balavān", "balī"], ["balavantau", "balinau"], ["balavantaḥ", "balinaḥ"]] ∧
    table .barley = [["yavamān"], ["yavamantau"], ["yavamantaḥ"]] ∧
    table .taste = [["rasavān"], ["rasavantau"], ["rasavantaḥ"]] := by
  decide

theorem rejected :
    "yavavān" ∉ forms .barley (possession 1) .sg ∧
    "balikaḥ" ∉ forms .strength (possession 1) .sg ∧
    "daṇḍavā" ∉ forms .staff (possession 1) .sg ∧
    "daṇḍī" ∉ forms .staff (location 1) .sg ∧
    forms .happiness ⟨.nom, .gen, 1, false⟩ .sg = [] ∧
    forms .strength ⟨.nom, .instr, 1, true⟩ .sg = [] ∧
    forms .foam ⟨.acc, .loc, 1, true⟩ .pl = [] := by
  decide

end Panini.Derivation.Possessor
