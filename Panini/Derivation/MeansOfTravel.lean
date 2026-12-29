import Panini.Batch.B015
import Panini.Batch.B024
import Panini.Batch.B064
import Panini.Batch.B065
import Panini.Batch.B088
import Panini.Batch.B126
import Panini.Batch.B158
import Panini.Batch.B170
import Panini.Batch.B171
import Panini.Batch.B173
import Panini.Batch.B175
import Panini.Derivation.PreparedForms

/-!
# Crossing, travelling and the force of the instrumental

Use the nominal instrument in an analysed event. B024 assigns the case
of the paraphrase, B088 tests the means relation and selects a technical
suffix. The visible exponent, its original markers and the target gender
matter independently. We use selected agent and result readings, with
ordinary nominatives at pause. No accent or automatic inference of the
speaker's intent. Names of instruments are SLP1, output words IAST.

Follow the Kāśikā (Puṣpā text) for the curd reading dādhika in 8,
the pāda substitution in the gaṇa in 10, and the two feminine forms
śvāgaṇikī and śvagaṇikī in 11. The Sanskrit Documents transcription
of 11 has conflicting indications for the second suffix and prints
a feminine in ā. The selected text agrees with B088 in retaining ṣṭhan.
The ṣ of the sandhi spelling in 7 is not such a marker.
For the k-penultimate seasoning, use the Bālamanoramā's tintiṇīka.
The supplementary comparisons jāla and uḍupa use 12 and 15.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.7.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.9.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.10.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.11.htm
-/

namespace Panini.Derivation.MeansOfTravel

open Batch Grammar
open B088 (Affix Sense Link)
open B063 (Count)

/-- Semantic compatibility is supplied by this closed list. For
example, ākarṣa denotes a touchstone. The list also includes aṅguli as
a negative test in the digging frame. -/
def samples : Sense → List String
  | .plays | .won => ["akza", "SalAkA"]
  | .digs => ["aBri", "kuddAla", "aNguli"]
  | .wins => ["akza"]
  | .prepared => ["daDi", "kulatTa", "tintiRIka"]
  | .crosses => ["kARqaplava", "uqupa", "gopucCa", "nO", "Gawa", "plava", "bAhu"]
  | .carati => ["daDi", "hastin", "Sakawa", "Akarza", "parpa", "aSva", "raTa",
      "jAla", "pAda", "SvagaRa"]
  | .livelihood => ["jAla"]
  | .transports => ["uqupa"]
  | .broughtAbout => []

/-- Agent and means can both take third-case endings. Only the second
analysis licenses the taddhita. We use the ordinary object frame. -/
def link (ms : List B024.Mark) (s : B024.Slot) : Link :=
  if .ins ∈ B024.assign ms s .plain then
    if s.role = .karana then .instrument else .instrumentalAgent
  else .otherCase

theorem link_iff (ms : List B024.Mark) (s : B024.Slot) :
    link ms s = .instrument ↔ s.role = .karana ∧ B024.expressed ms s = false := by
  unfold link B024.assign
  cases h : B024.expressed ms s <;> cases hs : s.role <;> decide

def support : B024.Slot := ⟨0, 1, .karana⟩

def choose (x : String) (m : Sense) (ms : List B024.Mark) (s : B024.Slot) : List Affix :=
  if x ∈ samples m then B088.select m x (link ms s) else []

-- coverage: 4.4.1 | chosen | Each sampled semantic heading restarts from ṭhak before its own lexical exceptions are applied.
-- connects: Panini.Batch.B024 | Panini.Batch.B088 | chosen | A surviving instrumental must mark the means rather than the agent.
theorem chosen (x : String) (m : Sense) (ms : List B024.Mark) (s : B024.Slot) (a : Affix) :
    a ∈ choose x m ms s ↔ x ∈ samples m ∧
      (s.role = .karana ∧ B024.expressed ms s = false) ∧
      a ∈ B088.proposals [.Wak] x m := by
  rw [← link_iff, ← B088.renewDefault]
  by_cases h : link ms s = .instrument <;> simp [choose, B088.select, h]

/-! ## Deriving the stem

The substitution of ik or k sees the original last sound. The
lexical replacement pad for pāda is confined to the parpādi choice.
The special election for śvagaṇa is based on the i-initial substitute
as described in the vārttika on 7.3.8.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.51.htm
-/

def iast (s : List Char) : String :=
  String.join (s.map fun c => match c with
    | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'E' => "ai" | 'O' => "au"
    | 'B' => "bh" | 'T' => "th" | 'D' => "dh" | 'w' => "ṭ" | 'q' => "ḍ"
    | 'S' => "ś" | 'z' => "ṣ" | 'R' => "ṇ" | 'N' => "ṅ" | 'G' => "gh" | 'C' => "ch"
    | _ => String.singleton c)

def marker : Affix → B170.Marker
  | .Wak => .kit | .WaY => .nyit | .aR => .nit | _ => .plain

def citation : Affix → String
  | .Wak => "ṭhak" | .WaY => "ṭhañ" | .Wan => "ṭhan" | .zWan => "ṣṭhan"
  | .zWal => "ṣṭhal" | .aR => "aṇ" | .Ca => "cha" | .aY => "añ"
  | .yat => "yat" | .yaY => "yañ"

def exponent (x : String) : Affix → List Char
  | .Wak | .WaY | .Wan | .zWan | .zWal => B173.thaSuffix x "" ['W','a']
  | .aR | .aY => ['a']
  | .Ca => ['I','y','a']
  | .yat | .yaY => ['y','a']

def gradeWith (x : String) (a : Affix) (visible : List Char) : List Char :=
  let s := if x = "pAda" ∧ a = .zWan then "pad" else x
  if x = "SvagaRa" ∧ a = .WaY ∧ visible.head? ≠ some 'i' then
    B171.insertAic s.data
  else B170.strengthen (.taddhita (marker a) false) s.data

def graded (x : String) (a : Affix) := gradeWith x a (exponent x a)

/-- Only the au plus i junction of nau needs special handling in
this inventory. Keep the long ā in B126's output. -/
def slp : B126.Phone → Char
  | .p phon => B175.code phon
  | .aa => 'A' | .ii => 'I' | .uu => 'U' | .rr => 'F'

def attach (base e : List Char) : List Char :=
  if base.getLast? = some 'O' ∧ e.head? = some 'i' then
    let j := B126.junction true ⟨.internal, .nominal, some 0⟩ [] (.p .au) (.p .i) []
    base.dropLast ++ (j.head?.getD []).map slp ++ e.drop 1
  else base ++ e

def stem (x : String) (a : Affix) : List Char :=
  let b := B158.aiEdit (.tad .other) (B158.nEdit (.tad .other) (graded x a))
  attach b (exponent x a)

/-- Before vowel-initial ika, au resolves into āv independently of
the material before au and after i. -/
-- coverage: 6.1.78 | boat_join | When the final au of nau meets i the resulting āvi precedes the rest of the suffix.
theorem boat_join (p q : List Char) :
    attach (p ++ ['O']) ('i' :: q) = p ++ ['A', 'v', 'i'] ++ q := by
  have h : (p ++ ['O']).getLast? = some 'O' := by simp
  have d : (p ++ ['O']).dropLast = p := by simp
  simp only [attach, h, List.head?_cons, d, eq_self, and_self, if_true]
  rfl

-- coverage: 4.4.5 | crossing | Crossing by uḍupa or kāṇḍaplava retains ṭhak. A disyllabic plava instead has the ungraded ṭhan form.
-- coverage: 4.4.6 | crossing | Gopuccha selects ṭhañ despite its identical unaccented result with hypothetical ṭhak.
-- coverage: 4.4.7 | crossing | Nau and disyllabic ghaṭa, plava and bāhu all take ṭhan. The last uses k instead of ik.
-- connects: Panini.Batch.B088 | Panini.Batch.B173 | crossing | The nucleus count selects the marker while the intact last sound decides between ik and k.
-- connects: Panini.Batch.B088 | Panini.Batch.B126 | crossing | The independently selected boat suffix reaches the au boundary and preserves the vowel quantity of the expansion.
theorem crossing :
    (samples .crosses).map (fun x =>
      (choose x .crosses [] support).map fun a => (a, iast (stem x a))) =
    [[(.Wak,"kāṇḍaplavika")], [(.Wak,"auḍupika")], [(.WaY,"gaupucchika")],
     [(.Wan,"nāvika")], [(.Wan,"ghaṭika")], [(.Wan,"plavika")], [(.Wan,"bāhuka")]] ∧
    stem "gopucCa" .WaY = stem "gopucCa" .Wak ∧
    exponent "bAhu" .Wan = ['k','a'] ∧
    B088.regularStems .crosses "nO" = none ∧ B088.regularStems .crosses "bAhu" = none := by
  decide


-- coverage: 7.3.8 | dog_head | Use the Kāśikā's i-initial extension to block the dvārādi augment on śvagaṇa before substituted ika.
-- connects: Panini.Batch.B171 | Panini.Batch.B173 | dog_head | The narrower iñ-only operation would give au. The ṭh substitution exposes i and prevents that outcome.
theorem dog_head :
    B171.onset "Sva" "gaRa" "WaY" = ["SOvagaRa"] ∧
    gradeWith "SvagaRa" .WaY ['W','a'] = "SOvagaRa".data ∧
    exponent "SvagaRa" .WaY = ['i','k','a'] ∧
    graded "SvagaRa" .WaY = "SvAgaRa".data ∧
    graded "SvagaRa" .zWan = "SvagaRa".data := by decide

/-- The shared inventory is the regular a/ā/i ending subset of B088.
It excludes the n-final hastin, the nau and bāhu boundaries and the
gaṇa replacement on pāda. -/
def regular (m : Sense) := (samples m).filter fun x =>
  !["hastin", "nO", "bAhu", "pAda"].contains x

-- connects: Panini.Batch.B088 | Panini.Batch.B170 | common_stems | On every compatible regular entry, grading before the bha edit agrees with B088's independent final-vowel-first renderer.
theorem common_stems (m : Sense) : ∀ x ∈ regular m,
    B088.regularStems m x =
      some ((choose x m [] support).map fun a => String.mk (stem x a)) := by
  cases m <;> decide +kernel

/-! ## Feminine selection and inflection

Ṭhak and ṭhañ are named in 4.1.15. A genuine ṣ marker independently
licenses ṅīṣ under 4.1.41. Retain the difference in B065's form,
using the common long-ī inflection for either suffix on these stems.
For ṭhan the short-a bases take ṭāp. Before k the left vowels of the
resulting -ika and -uka are i and u, so neither requires a → i.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.41.htm
-/

def base (x : String) (a : Affix) := iast (stem x a).dropLast

def stri (x : String) (a : Affix) : B065.Form :=
  let pre := base x a
  let it := if a = .zWan ∨ a = .zWal then some 'ṣ' else none
  match (B065.markedOrGaura pre it).head? with
  | some f => f
  | none => if B064.fromSuffix (citation a) false = .ngip then B065.nip pre
            else B065.tap pre

-- coverage: 4.1.41 | s_marker | Both ṣṭhan and ṣṭhal require ṅīṣ, even if the unaccented masculine would obscure the marker.
theorem s_marker (x : String) (a : Affix) (h : a = .zWan ∨ a = .zWal) :
    stri x a = B065.nis (base x a) := by
  simp only [stri, h, if_true, (B065.marker_and_list _ none).1]
  rfl

-- coverage: 4.1.15 | named_marker | For the two marked ṭha affixes ṭhak and ṭhañ, distinguish the named ṅīp route from the ordinary ṭhan route.
theorem named_marker (x : String) (a : Affix) (ha : a = .Wak ∨ a = .WaY ∨ a = .Wan)
    (h : base x a ∉ B065.gauraSample) :
    stri x a = if a = .Wan then B065.tap (base x a) else B065.nip (base x a) := by
  have h1 : B064.fromSuffix (citation .Wak) false = .ngip := by decide
  have h2 : B064.fromSuffix (citation .WaY) false = .ngip := by decide
  have h3 : B064.fromSuffix (citation .Wan) false = .tap := by decide
  rcases ha with rfl | rfl | rfl <;> simp [stri, B065.markedOrGaura, h, h1, h2, h3]

inductive Gender where
  | man | woman | thing
  deriving Repr, DecidableEq

def compatible (m : Sense) (g : Gender) : Bool :=
  match m with
  | .won | .prepared => g == .thing
  | _ => g != .thing

def extension : B065.Affix → B063.Stri
  | .nip | .nis => .ngip
  | _ => .tap

def nominal (x : String) (a : Affix) (n : Count) : Gender → List String
  | .man => Paradigm.forms (base x a) .masc .nom n
  | .thing => Paradigm.forms (base x a) .neuter .nom n
  | .woman =>
    let f := stri x a
    Feminine.inflect f.base (extension f.suffix) .nom (PreparedForms.toNumber n)

theorem feminine_sg (x : String) (a : Affix) :
    nominal x a .sg .woman = [B065.spell (stri x a)] := by
  have good : (stri x a).suffix ≠ .none := by
    by_cases hg : (if a = .zWan ∨ a = .zWal then some 'ṣ' else none) = some 'ṣ' ∨
        base x a ∈ B065.gauraSample <;>
      by_cases h : B064.fromSuffix (citation a) false = .ngip <;>
      simp only [stri, B065.markedOrGaura, h, hg, if_true, if_false] <;> exact (by intro he; cases he)
  simp only [nominal, Feminine.inflect_eq]
  cases hf : stri x a with
  | mk pre suffix tone =>
    rw [hf] at good
    cases suffix <;> first | rfl | exact False.elim (good rfl)

def derive (x : String) (m : Sense) (ms : List B024.Mark) (s : B024.Slot)
    (g : Gender) (n : Count) : List (Affix × String) :=
  if compatible m g then
    (choose x m ms s).flatMap fun a => (nominal x a n g).map (a, ·)
  else []

theorem derived (x : String) (m : Sense) (ms : List B024.Mark) (s : B024.Slot)
    (g : Gender) (n : Count) (a : Affix) (w : String) :
    (a,w) ∈ derive x m ms s g n ↔ compatible m g = true ∧ x ∈ samples m ∧
      (s.role = .karana ∧ B024.expressed ms s = false) ∧
      a ∈ B088.proposals [.Wak] x m ∧ w ∈ nominal x a n g := by
  simp [derive, List.mem_flatMap, chosen, and_assoc]

def words (x : String) (m : Sense) (g : Gender) (n : Count := .sg) : List String :=
  (derive x m [] support g n).map Prod.snd

-- coverage: 4.4.7 | unmarked | Ṭhan gives feminine ā even in the sandhi spelling with ṣ. Supplying a genuine ṣ to the same stem would wrongly yield ī.
-- connects: Panini.Batch.B088 | Panini.Batch.B065 | unmarked | The two ṭha analyses have the same masculine stem and distinct feminine marker histories.
theorem unmarked :
    words "bAhu" .crosses .man = ["bāhukaḥ"] ∧
    words "bAhu" .crosses .woman = ["bāhukā"] ∧
    stem "bAhu" .Wan = stem "bAhu" .zWan ∧
    nominal "bAhu" .zWan .sg .woman = ["bāhukī"] ∧
    words "nO" .crosses .man = ["nāvikaḥ"] ∧
    words "nO" .crosses .woman = ["nāvikā"] := by decide

-- coverage: 4.4.8 | carati | Ordinary ṭhak on curd, elephant and cart. The n-final elephant also requires ṭi loss.
-- coverage: 4.4.9 | carati | Ākarṣa in the touchstone use gives ṣṭhal and corresponding feminine ī.
-- coverage: 4.4.10 | carati | Compare parpa and aśva with the gaṇa's special pad replacement on pāda.
theorem carati :
    words "daDi" .carati .man = ["dādhikaḥ"] ∧
    words "hastin" .carati .man = ["hāstikaḥ"] ∧
    words "Sakawa" .carati .man = ["śākaṭikaḥ"] ∧
    choose "Akarza" .carati [] support = [.zWal] ∧
    words "Akarza" .carati .woman = ["ākarṣikī"] ∧
    words "parpa" .carati .woman = ["parpikī"] ∧
    words "aSva" .carati .woman = ["aśvikī"] ∧
    words "pAda" .carati .man = ["padikaḥ"] := by decide

-- coverage: 4.4.11 | both_dog_forms | Ṭhañ and ṣṭhan on śvagaṇa retain the vowel contrast in both genders and select distinct feminine suffixes.
-- connects: Panini.Batch.B088 | Panini.Derivation.Feminine | both_dog_forms | The two inherited marker histories independently feed the feminine nominative.
theorem both_dog_forms :
    words "SvagaRa" .carati .man = ["śvāgaṇikaḥ", "śvagaṇikaḥ"] ∧
    words "SvagaRa" .carati .woman = ["śvāgaṇikī", "śvagaṇikī"] ∧
    (stri "SvagaRa" .WaY).suffix = .nip ∧ (stri "SvagaRa" .zWan).suffix = .nis ∧
    words "SvagaRa" .carati .woman .du = ["śvāgaṇikyau", "śvagaṇikyau"] := by decide


/-! ## Designation, expression and the dice examples

B015's rank is a supplied measure of efficacy. Tied maxima are
possible. An alternative designation of the same throw as object
must not allow the third-case instrumental derivation.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.43.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.18.htm
-/

theorem normalize (x : String) (m : Sense) (ms : List B024.Mark) (s : B024.Slot)
    (g : Gender) (n : Count) :
    derive x m ms s g n =
      if s.role = .karana ∧ B024.expressed ms s = false
      then derive x m [] support g n else [] := by
  simp only [← link_iff]
  have hs : link [] support = .instrument := rfl
  by_cases h : link ms s = .instrument <;>
    simp [derive, choose, B088.select, h, hs]

def readingsOfDice (xs : List Nat) (rank : Nat → Nat) (i : Nat) : List B024.Role :=
  (B015.means .divPlay xs rank i).filterMap fun
    | .karana => some .karana | .karman => some .karman | _ => none

def dice (xs : List Nat) (rank : Nat → Nat) (e i : Nat) (ms : List B024.Mark) :
    List (Affix × String) :=
  (readingsOfDice xs rank i).flatMap fun role =>
    derive "akza" .plays ms ⟨e, i, role⟩ .man .sg

-- coverage: 1.4.43 | dice_eq | The maximally effective dice permit both karaṇa and karman. Only karaṇa can support the instrumental derivative.
-- coverage: 4.4.2 | dice_eq | Derive ākṣikaḥ from the positive maximal means in play if its role is not already expressed.
-- connects: Panini.Batch.B015 | Panini.Batch.B024 | dice_eq | The same event and participant reach the expression test with two different roles.
-- connects: Panini.Batch.B024 | Panini.Batch.B088 | dice_eq | The accusative branch drops out even when the same dice have another valid analysis.
theorem dice_eq (xs : List Nat) (rank : Nat → Nat) (e i : Nat) (ms : List B024.Mark) :
    dice xs rank e i ms =
      if B015.prominent xs rank i ∧ B024.expressed ms ⟨e,i,.karana⟩ = false
      then [(.Wak, "ākṣikaḥ")] else [] := by
  simp only [dice, readingsOfDice, B015.means]
  cases h : B015.prominent xs rank i with
  | false => simp
  | true =>
    simp only [List.filterMap_cons, List.filterMap_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, true_and, eq_self, if_true]
    rw [normalize, normalize "akza" .plays ms ⟨e,i,.karman⟩]
    simp only [eq_self, true_and, ne_eq, reduceCtorEq, false_and, if_false, List.append_nil]
    split <;> rfl

-- coverage: 2.3.18 | passive | A finite marker of the patient leaves both instrumental assignments. The agent, despite third case, is excluded.
theorem passive (e agent tool patient : Nat) :
    let ms : List B024.Mark := [⟨⟨e,patient,.karman⟩, .ting⟩]
    B024.assign ms ⟨e,agent,.kartr⟩ .plain = [.ins] ∧
    B024.assign ms ⟨e,tool,.karana⟩ .plain = [.ins] ∧
    derive "akza" .won ms ⟨e,agent,.kartr⟩ .thing .sg = [] ∧
    derive "akza" .won ms ⟨e,tool,.karana⟩ .thing .sg = [(.Wak, "ākṣikam")] := by
  have h := B024.passive_roles e patient agent tool .plain
  refine ⟨h.1, h.2.1, ?_⟩
  simp only [derive, choose, link, h.1, h.2.1]
  exact ⟨rfl,rfl⟩

theorem contrasts :
    dice [1,2] id 3 1 [] = [] ∧
    dice [1,2] id 3 2 [⟨⟨3,2,.karman⟩,.ting⟩] = [(.Wak,"ākṣikaḥ")] ∧
    dice [1,2] id 3 2 [⟨⟨3,2,.karana⟩,.compound⟩] = [] ∧
    words "SalAkA" .plays .man = ["śālākikaḥ"] ∧
    words "akza" .wins .man = ["ākṣikaḥ"] ∧
    words "aBri" .digs .man = ["ābhrikaḥ"] ∧
    words "kuddAla" .digs .man = ["kauddālikaḥ"] ∧
    words "aNguli" .digs .man = [] := by decide

-- coverage: 4.4.3 | preparation | The instrumental improvement frame on curd has a neuter outcome, against carati's agent with the same underlying suffix.
-- coverage: 4.4.4 | preparation | Both the lexical kulattha and the computed penultimate k of tintiṇīka switch to aṇ before neuter inflection.
-- connects: Panini.Batch.B088 | Panini.Derivation.PreparedForms | preparation | Reproduce both shared prepared-with paradigms using explicit instrumental case assignment.
theorem preparation (i : PreparedForms.Ingredient) (n : Count) :
    let x := PreparedForms.Item.improvedBy i
    words x.slp .prepared .thing n =
      (PreparedForms.generate x (PreparedForms.standard x) n).map Prod.snd ∧
    words "daDi" .prepared .thing = ["dādhikam"] ∧ words "daDi" .carati .man = ["dādhikaḥ"] ∧
    words "kulatTa" .prepared .thing = ["kaulattham"] ∧
    choose "tintiRIka" .prepared [] support = [.aR] ∧
    words "tintiRIka" .prepared .thing = ["taintiṇīkam"] := by
  cases i <;> cases n <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩


/-! ## Recovery

Given the lexical instrument and target gender, search all sampled
headings and numbers. Recovery is sound and complete even if the
original event and its expression history are unknown. For a fixed
heading it identifies both the affix and the number. -/

def senses : List Sense := [.plays, .digs, .wins, .won, .prepared, .crosses, .carati,
  .livelihood, .transports, .broughtAbout]

def recover (x : String) (g : Gender) (w : String) : List (Sense × Count × Affix) :=
  senses.flatMap fun m =>
    ([.sg, .du, .pl] : List Count).flatMap fun n =>
      ((derive x m [] support g n).filter fun y => decide (y.2 = w)).map fun y => (m,n,y.1)

theorem recovery (x : String) (g : Gender) (w : String) (m : Sense) (n : Count) (a : Affix) :
    (m,n,a) ∈ recover x g w ↔ ∃ ms s, (a,w) ∈ derive x m ms s g n := by
  have hs : m ∈ senses := by cases m <;> decide
  have hn : n ∈ ([.sg,.du,.pl] : List Count) := by cases n <;> decide
  unfold recover
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨u, _, h⟩
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨b,z⟩, hp, he⟩ := List.mem_map.mp hk
    obtain ⟨rfl,hpair⟩ := Prod.mk.inj he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
    obtain ⟨hd, hz⟩ := List.mem_filter.mp hp
    have : z = w := of_decide_eq_true hz
    exact ⟨[],support, this ▸ hd⟩
  · rintro ⟨ms,s,h⟩
    rw [normalize] at h
    split at h
    · exact ⟨m,hs,List.mem_flatMap.mpr ⟨n,hn,List.mem_map.mpr ⟨(a,w),by simp [h],rfl⟩⟩⟩
    · contradiction

private theorem small_pair (xs : List Affix) (h : xs.length ≤ 2) (a b : Affix)
    (ha : a ∈ xs) (hb : b ∈ xs) (ne : a ≠ b) : xs.length = 2 := by
  match xs with
  | [] => contradiction
  | [_] => simp at ha hb; exact False.elim (ne (ha.trans hb.symm))
  | _ :: _ :: tail => simpa using h

private theorem dog_separates (g : Gender) (n k : Count) (w : String)
    (h : w ∈ nominal "SvagaRa" .WaY n g)
    (h' : w ∈ nominal "SvagaRa" .zWan k g) : False := by
  have grade : (nominal "SvagaRa" .WaY n g).map (fun z => z.take 3) = ["śvā"] := by
    cases g <;> cases n <;> rfl
  have plain : (nominal "SvagaRa" .zWan k g).map (fun z => z.take 3) = ["śva"] := by
    cases g <;> cases k <;> rfl
  have a := List.mem_map_of_mem (f := fun z => z.take 3) h
  have b := List.mem_map_of_mem (f := fun z => z.take 3) h'
  rw [grade, List.mem_singleton] at a
  rw [plain, List.mem_singleton] at b
  exact (by decide : "śvā" ≠ "śva") (a.symm.trans b)

theorem affix_unique (x : String) (m : Sense) (g : Gender) (w : String) (n k : Count)
    (a b : Affix) (ha : (m,n,a) ∈ recover x g w) (hb : (m,k,b) ∈ recover x g w) : a = b := by
  obtain ⟨ma,sa,ha⟩ := (recovery ..).mp ha
  obtain ⟨mb,sb,hb⟩ := (recovery ..).mp hb
  obtain ⟨_, hx, _, aa, aw⟩ := (derived ..).mp ha
  obtain ⟨_, _, _, ab, bw⟩ := (derived ..).mp hb
  rw [← B088.renewDefault] at aa ab
  by_cases h : a = b
  · exact h
  have two := small_pair _ (B088.boundedDistinct m x .instrument).1 a b aa ab h
  rcases (B088.twoChoices m x).mp two with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl, hv⟩
  · rw [(B088.dogPack _).mpr rfl] at aa ab
    simp at aa ab
    rcases aa with rfl | rfl <;> rcases ab with rfl | rfl
    · rfl
    · exact False.elim (dog_separates _ _ _ _ aw bw)
    · exact False.elim (dog_separates _ _ _ _ bw aw)
    · rfl
  · simp [samples] at hx
  · rcases hv with rfl | rfl <;> simp [samples] at hx

private theorem count_unique (x : String) (a : Affix) (g : Gender) (n k : Count) (w : String)
    (h : w ∈ nominal x a n g) (h' : w ∈ nominal x a k g) : n = k := by
  cases g with
  | man =>
    simp only [nominal] at h h'
    exact Paradigm.masculine_number h h'
  | thing =>
    simp only [nominal] at h h'
    have hm := (Paradigm.mem_search_iff _ _ _ _ _).mpr h'
    rw [Paradigm.search_exact h] at hm
    cases n <;> cases k <;> first | rfl | revert hm; decide
  | woman =>
    simp only [nominal, Feminine.inflect_eq, List.mem_singleton] at h h'
    have he := ((Feminine.cells_eq_iff ..).mp (h.symm.trans h')).2.1
    cases n <;> cases k <;> first | rfl | cases he

-- connects: Panini.Derivation.Feminine | Panini.Grammar.Paradigm | fixed_sense | All three gender routes determine number. Surviving alternatives on śvagaṇa also identify their own suffix.
theorem fixed_sense (x : String) (m : Sense) (g : Gender) (w : String) (n k : Count)
    (a b : Affix) (ha : (m,n,a) ∈ recover x g w) (hb : (m,k,b) ∈ recover x g w) :
    n = k ∧ a = b := by
  obtain rfl := affix_unique _ _ _ _ _ _ _ _ ha hb
  obtain ⟨_,_,ha⟩ := (recovery ..).mp ha
  obtain ⟨_,_,hb⟩ := (recovery ..).mp hb
  exact ⟨count_unique _ _ _ _ _ _ ((derived ..).mp ha).2.2.2.2
    ((derived ..).mp hb).2.2.2.2, rfl⟩

/-- The three collisions differ in what was lost. Jāla even has two
distinct feminine suffix histories, despite agreement in sound. -/
theorem collisions :
    recover "akza" .man "ākṣikaḥ" = [(.plays,.sg,.Wak), (.wins,.sg,.Wak)] ∧
    recover "uqupa" .man "auḍupikaḥ" = [(.crosses,.sg,.Wak), (.transports,.sg,.Wak)] ∧
    recover "jAla" .woman "jālikī" = [(.carati,.sg,.zWan), (.livelihood,.sg,.Wak)] ∧
    (stri "jAla" .zWan).suffix ≠ (stri "jAla" .Wak).suffix := by
  exact ⟨rfl, rfl, rfl, by decide⟩

theorem controls :
    recover "SvagaRa" .woman "śvāgaṇikyau" = [(.carati,.du,.WaY)] ∧
    recover "SvagaRa" .woman "śvagaṇikyau" = [(.carati,.du,.zWan)] ∧
    recover "bAhu" .woman "bāhukī" = [] ∧
    recover "gopucCa" .man "gaupucchikaḥ" = [(.crosses,.sg,.WaY)] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Panini.Derivation.MeansOfTravel
