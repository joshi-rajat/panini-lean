import Panini.Batch.B053
import Panini.Batch.B057
import Panini.Batch.B152
import Panini.Batch.B153
import Panini.Batch.B165
import Panini.Batch.B192
import Panini.Grammar.Paradigm

/-!
# The two ti suffixes after nasal-final roots

An unprefixed CVC base, a kṛt interpretation and a non-address
nominative number are supplied. We follow two branches with audible
ti. The first is regular feminine event ktin. The second is the ktic
part of a benedictive name, on the four attested examples below.
We preserve the accompanying kta choice at selection but decline only
the ti derivatives. We use ordinary short-i inflection at pause. No
accent is rendered and no statement about how often a name is used
in the dual or plural is intended.

The simple-root entries in this sample exclude other lexical and
semantic overrides. The san here is the verb of giving, distinct from
the desiderative suffix. The van is vanati as in the commentary on 37.
The root transcriptions use one SLP1 code per sound.

* Kāśikā on ordinary feminine forms and the different naming use
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.94.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.174.htm
* For yati, rati, vati and the naming forms yanti, vanti and tanti
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.37.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.39.htm
* For the overriding long vowel in jāti, sāti and khāti and the
  three alternatives sāti, santi, sati before ktic
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.42.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.45.htm
-/

namespace Panini.Derivation.AngaChange

open Batch Grammar
open Batch.B063 (Count)

inductive Root where
  | yam | ram | gam | van | tan | jan | san | khan
  deriving DecidableEq, Repr

/-- Preserve the shared lexical analysis exactly where B153 supplies one. -/
def Root.analysis : Root → Option B153.NasalRoot
  | .gam => some .gam | .tan => some .tan
  | .jan => some .jan | .san => some .san | .khan => some .khan
  | _ => none

def Root.raw : Root → String
  | .yam => "yam" | .ram => "ram" | .van => "van"
  | .gam => "gam" | .tan => "tan" | .jan => "jan" | .san => "san" | .khan => "Kan"

def Root.naming (r : Root) : Bool := [Root.yam, .van, .tan, .san].contains r

def Root.shape (r : Root) : List B053.Sound :=
  r.raw.toList.map fun ch => if B152.hal ch then .consonant else .short

-- connects: Panini.Batch.B053 | Panini.Batch.B152 | structure_check | The consonant test identifies short a followed by one final nasal in the regular ktin selector.
-- connects: Panini.Batch.B152 | Panini.Batch.B153 | structure_check | The structured final-nasal roots and the lexical strings agree down to the last segment.
theorem structure_check (r : Root) :
    r.shape = [.consonant, .short, .consonant] ∧
    B053.hasGuru r.shape = false ∧
    r.raw.toList.getLast?.any (fun ch => B152.hal ch && (ch == 'm' || ch == 'n')) = true ∧
    r.analysis.map B153.NasalRoot.bare = r.analysis.map (fun _ => r.raw.toList) := by
  cases r <;> decide

inductive Ti where
  | ktin | ktic
  deriving DecidableEq, Repr

inductive Request where
  | event (feminine : Bool) (role : B053.Role) (nisthaSet : Bool)
  | blessing (wanted attained : List Nat) (goal : Nat) (use : B057.Use)
  deriving DecidableEq, Repr

/-- The niṣṭhā seṭ parameter of the ordinary selector is immaterial
for these bases. The event reading is unmarked for naming. -/
def select (r : Root) : Request → Option Ti
  | .event fem role takesIt =>
    if B053.regular fem ⟨role, false⟩ (.simple r.shape takesIt) = some .ktin
      then some .ktin else none
  | .blessing wanted attained goal use =>
    if r.naming ∧ .ktic ∈ B057.benediction wanted attained goal use
      then some .ktic else none

-- coverage: 3.3.94 | regular_event | On all eight simple light roots only the feminine event request gives ktin among the unmarked roles.
-- connects: Panini.Batch.B053 | Panini.Batch.B152 | regular_event | The computed CVC profile defeats the structural override for either value of the niṣṭhā seṭ parameter.
theorem regular_event (r : Root) (fem takesIt : Bool) (role : B053.Role) :
    (r.raw.toList.map (fun ch => if B152.hal ch then B053.Sound.consonant else .short)) =
      [.consonant, .short, .consonant] ∧
    select r (.event fem role takesIt) =
      (if fem ∧ role = .event then some .ktin else none) := by
  refine ⟨(structure_check r).1, ?_⟩
  rw [select, (structure_check r).1]
  cases fem <;> cases role <;> cases takesIt <;> decide

-- coverage: 3.3.174 | proper_name | A benedictive name needs an unrealized desired goal. Record both choices before restricting the output to ti.
theorem proper_name (r : Root) (ws done : List Nat) (g : Nat) (u : B057.Use) :
    select r (.blessing ws done g u) =
      (if r.naming ∧ g ∈ ws ∧ g ∉ done ∧ u = .properName then some .ktic else none) ∧
    (select r (.blessing ws done g u) = some .ktic →
      B057.benediction ws done g u = [.ktic, .kta]) := by
  unfold select B057.benediction
  by_cases h : g ∈ ws <;> by_cases hd : g ∈ done <;> cases u <;> simp [h, hd]

def Ti.augment : Ti → B165.Suffix
  | .ktin => .ktin | .ktic => .ktic

def Ti.early : Ti → B152.Suffix
  | .ktin => .ktin | .ktic => .ktic

def Ti.late : Ti → B153.NasalAffix
  | .ktin => .ktin | .ktic => .ktic

-- coverage: 7.2.9 | same_body | The unaugmented kṛt suffix ti is the sole outcome of both marker histories for arbitrary roots in the nonexceptional iṭ fragment.
-- connects: Panini.Batch.B165 | Panini.Batch.B152 | same_body | The unaugmented t onset and the k feature supply B152's jhal and marker tests.
-- connects: Panini.Batch.B165 | Panini.Batch.B153 | same_body | The same ti realizes the onset of B153 without erasing its ktic exception.
theorem same_body (root : B165.Root) (a : Ti) :
    B165.slot root a.augment = ["ti"] ∧
    a.augment.body.toList.head? = a.early.onset ∧
    a.early.onset = a.late.initial ∧
    a.augment.kit = true ∧ a.early.jhalKngit = true ∧ a.late.kitOrNgit = true ∧
    Ti.ktin.early ≠ Ti.ktic.early ∧ Ti.ktin.late ≠ Ti.ktic.late := by
  cases a <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

/-!
## Competing edits at one nasal

B152 covers a sample including tan and gam. Add just the early
candidate for san of the tanādi group, following the discussion of
the conflict under 6.4.42. We never apply an early edit and then
look for a final nasal on its result. The later prescription has
access to the original lexical entry in both suffix environments.
-/

def shortened (r : Root) := String.mk r.raw.toList.dropLast

def early (r : Root) (a : Ti) : List String :=
  if B152.selected r.raw then B152.finalNasal r.raw a.early
  else if r = .san ∧ a.early.jhalKngit ∧ a.early ≠ .ktic then [shortened r]
  else [r.raw]

def resolve (r : Root) (a : Ti) : List String :=
  match r.analysis with
  | some q => if q.trio then (B153.nasal q a.late).map String.mk else early r a
  | none => early r a

-- coverage: 6.4.37 | ordinary_window | Within the selected class ktin deletes precisely the last nasal, leaving all preceding segments intact.
-- coverage: 6.4.39 | ordinary_window | With ktic preserve the whole input in the same environment despite the shared jhal onset and k marker.
theorem ordinary_window (pre : List Char) (last : Char)
    (h : B152.selected (String.mk (pre ++ [last])) = true) :
    B152.finalNasal (String.mk (pre ++ [last])) .ktin = [String.mk pre] ∧
    B152.finalNasal (String.mk (pre ++ [last])) .ktic = [String.mk (pre ++ [last])] := by
  refine ⟨?_, (B152.ktic_preserves _ h).2⟩
  simp [B152.finalNasal, h]
  rfl

/-- Exhaustive split on the roots with both representations. On gam
and tan the specialized operation alone is silent. Even there the
earlier ktin operation is obligatory. -/
-- connects: Panini.Batch.B152 | Panini.Batch.B153 | shared_input | Identity from the specialized operation on gam and tan cannot cancel the earlier deletion.
theorem shared_input (r : Root) (q : B153.NasalRoot) (a : Ti)
    (hq : r.analysis = some q) :
    String.mk q.bare = r.raw ∧
    (B153.nasal q a.late = [q.bare] ↔ q.trio = false) ∧
    (q.trio = false →
      B152.selected r.raw = true ∧ resolve r a = B152.finalNasal r.raw a.early ∧
      resolve r a = [if a = .ktin then shortened r else r.raw]) ∧
    (q.trio = true → resolve r a = (B153.nasal q a.late).map String.mk) := by
  cases r <;> simp [Root.analysis] at hq <;> subst q <;> cases a <;> decide

-- coverage: 6.4.42 | trio_priority | Before ktin the ā replacement overrides a competing short output for san and applies also to jan and khan.
-- coverage: 6.4.45 | trio_priority | Before the homophonous ktic san gives ā, retention and loss, all before the same visible ti.
-- connects: Panini.Batch.B152 | Panini.Batch.B153 | trio_priority | The shared jhal condition does not collapse the special three-way ktic choice into the ordinary retention path.
theorem trio_priority :
    B152.Suffix.ktin.jhalKngit = true ∧ B152.Suffix.ktic.jhalKngit = true ∧
    (B153.nasal .san .ktic).map String.mk = resolve .san .ktic ∧
    [Root.jan, .san, .khan].map (fun r => resolve r .ktin) = [["jA"], ["sA"], ["KA"]] ∧
    early .san .ktin = ["sa"] ∧ resolve .san .ktin ≠ early .san .ktin ∧
    early .san .ktic = ["san"] ∧ resolve .san .ktic = ["sA", "san", "sa"] := by decide

theorem ordinary_contrast (r : Root) (h : B152.selected r.raw = true) :
    resolve r .ktin = [shortened r] ∧ resolve r .ktic = [r.raw] ∧
    resolve r .ktic ≠ [B152.lengthen r.raw] ∧
    resolve r .ktin ≠ resolve r .ktic := by
  cases r <;> first | decide | contradiction

/-!
## Nasal contact and stem formation

The retained m of yam and the retained dental nasals pass through
internal anusvāra before t. At that site only dental n emerges.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.24.htm
https://sanskritvidya.com/panini/8/4/58
-/

def dental (p : B192.Place) : List Char :=
  (B192.nasals .internal [] p (.stop .dental .tenuis) [.vowel .i]).flatMap fun
    | .anusvara => (B200.parasavarna .anusvara .t false).filterMap fun
      | .bare x => some (B165.letter x)
      | _ => none
    | _ => []

def contact (left : List Char) : List Char :=
  match left.reverse with
  | 'm' :: rest => rest.reverse ++ dental .labial
  | 'n' :: rest => rest.reverse ++ dental .dental
  | _ => left

/-- A wrong vowel-initial reconstruction such as iti cannot enter
the contact rule for an unaugmented ti suffix. -/
def combine (left right : String) : Option (List Char) :=
  if right = "ti" then some (contact left.toList ++ right.toList) else none

-- coverage: 8.3.24 | retained_nasal | Both retained labial and dental nasals yield internal anusvāra before t.
-- coverage: 8.4.58 | retained_nasal | Internal anusvāra yields just n before dental t. A word boundary would incorrectly permit retention.
-- connects: Panini.Batch.B192 | Panini.Batch.B200 | retained_nasal | Hand off the internal nasal to homorganic replacement without inserting a word boundary.
theorem retained_nasal (pre : List Char) (p : B192.Place)
    (h : p = .labial ∨ p = .dental) :
    B192.nasals .internal [] p (.stop .dental .tenuis) [.vowel .i] = [.anusvara] ∧
    B200.parasavarna .anusvara .t false = [.bare .n] ∧
    B200.parasavarna .anusvara .t true = [.anusvara, .bare .n] ∧
    contact (pre ++ [if p = .labial then 'm' else 'n']) = pre ++ ['n'] ∧
    contact (pre ++ ['a']) = pre ++ ['a'] ∧ contact (pre ++ ['A']) = pre ++ ['A'] := by
  rcases h with rfl | rfl <;> simp [contact] <;> exact ⟨rfl, rfl, rfl, rfl⟩

def iast (xs : List Char) : String :=
  String.join (xs.map fun ch => match ch with
    | 'A' => "ā" | 'I' => "ī" | 'K' => "kh" | _ => String.singleton ch)

structure Stem where
  root : Root
  history : Ti
  left : String
  suffix : String
  phones : List Char
  deriving Repr, DecidableEq

def Stem.text (s : Stem) := iast s.phones

def derive (r : Root) (a : Ti) : List Stem :=
  (B165.slot (B165.root r.raw) a.augment).flatMap fun suffix =>
    (resolve r a).filterMap fun left =>
      (combine left suffix).map (fun p => ⟨r, a, left, suffix, p⟩)

def generate (r : Root) (u : Request) :=
  (select r u).toList.flatMap (derive r)

-- connects: Panini.Batch.B165 | Panini.Batch.B153 | all_branches | Both suffix histories preserve every resolved left alternative in order and all and only their original ti endings.
theorem all_branches (r : Root) (a : Ti) :
    (derive r a).map Stem.left = resolve r a ∧
    (derive r a).map Stem.suffix = List.replicate (resolve r a).length a.augment.body ∧
    (derive r a).map Stem.history = List.replicate (resolve r a).length a ∧
    (a = .ktic → (derive .san a).length = (B153.nasal .san .ktic).length) := by
  cases r <;> cases a <;> decide

-- coverage: 3.3.97 | san_lexical | The marked lexical ktin form for san has suffix accent and the independently composed stem sāti.
-- connects: Panini.Batch.B053 | Panini.Batch.B153 | san_lexical | The compositional ktin output for san agrees with the special 3.3.97 example before accent display.
theorem san_lexical :
    (derive .san .ktin).map Stem.text = [(B053.accentedTi false "san").stem] ∧
    (B053.accentedTi false "san").tone = .suffix ∧
    ((B153.nasal .san .ktin).map (fun left => iast (left ++ ['t','i']))) =
      (derive .san .ktin).map Stem.text := by decide

theorem derive_iff (r : Root) (a : Ti) (t : Stem) :
    t ∈ derive r a ↔ t.root = r ∧ t.history = a ∧ t.left ∈ resolve r a ∧
      t.suffix = "ti" ∧ t.phones = contact t.left.toList ++ ['t','i'] := by
  rw [derive, (same_body _ _).1, List.flatMap_singleton]
  rcases t with ⟨r', a', b, s, p⟩
  simp [List.mem_filterMap, combine]
  constructor
  · rintro ⟨x, hx, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, hx, rfl, rfl⟩
  · rintro ⟨rfl, rfl, hb, rfl, rfl⟩
    exact ⟨b, hb, rfl, rfl, rfl, rfl, rfl⟩

/-!
## Inflection

The three short-i nominatives are common to the two nonneuter
genders. For the dual use pūrvasavarṇa. For jas the short i instead
becomes e, giving ay before the residual as.
https://dlbs.liberal.ntu.edu.tw/DLMBS/en/lesson/fan/sanskrit/skt-gr14.htm
-/

def nominalSlot : Count → B176.Slot
  | .sg => .nom | .du => .nomDual | .pl => .jas

def endings (f : B176.Form) : List String :=
  if f.aug ≠ "" then [] else
  let raw := match f.last, f.ending with
    | "i", "s" => B128.nominal .i .short .su .fem .ordinary
    | "i", "au" => B128.nominal .i .short .au .fem .ordinary
    | "e", "as" =>
      (B126.junction true ⟨.internal, .nominal, none⟩ [] (.p .e) (.p .a) [.p .s]).map
        fun (xs : B126.Form) => xs.map (fun (phon : B126.Phone) => B165.letter phon.radical)
    | _, _ => []
  (raw.flatMap (fun tail => Paradigm.pause (iast tail))).map (f.base ++ ·)

def decline (base : String) (g : B176.Gender) (n : Count) :=
  (B176.decline (.short base .i g) (nominalSlot n)).flatMap endings

def surfaceEnding : Count → String
  | .sg => "iḥ" | .du => "ī" | .pl => "ayaḥ"

-- coverage: 6.1.102 | nominatives | In the dual short i merges with au to ī.
-- coverage: 7.3.109 | nominatives | The nominative plural jas causes i to e, unlike the same visible as of śas.
-- coverage: 6.1.78 | nominatives | Plural e plus as becomes ayas before pause.
-- connects: Panini.Batch.B176 | Panini.Batch.B128 | nominatives | The dual stays short through stem selection, then merges with the case vowel.
-- connects: Panini.Batch.B176 | Panini.Batch.B126 | nominatives | The guṇa output of the jas branch feeds e to ay at the vowel junction.
theorem nominatives (base : String) (g : B176.Gender) (n : Count) :
    B176.decline (.short base .i g) .jas = [⟨base, "e", "", "as"⟩] ∧
    B176.decline (.short base .i g) .accPlural = [⟨base, "i", "", "as"⟩] ∧
    B176.decline (.short base .i g) .nomDual = [⟨base, "i", "", "au"⟩] ∧
    B128.nominal .i .short .au .fem .ordinary = [['I']] ∧
    B126.junction true ⟨.internal, .nominal, none⟩ [] (.p .e) (.p .a) [.p .s] =
      [[.p .a,.p .y,.p .a,.p .s]] ∧
    decline base g n = [base ++ surfaceEnding n] := by
  cases g <;> cases n <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def inflect (n : Count) (s : Stem) : List String :=
  match s.phones.reverse with
  | 'i' :: rev => decline (iast rev.reverse) .fem n
  | _ => []

def forms (r : Root) (u : Request) (n : Count) :=
  (generate r u).flatMap (inflect n)

theorem inflect_derived (r : Root) (a : Ti) (t : Stem) (n : Count) (h : t ∈ derive r a) :
    inflect n t = [iast (contact t.left.toList ++ ['t']) ++ surfaceEnding n] := by
  obtain ⟨_, _, _, _, he⟩ := (derive_iff r a t).mp h
  rw [inflect, he]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.cons_append, List.reverse_reverse]
  exact (nominatives _ .fem n).2.2.2.2.2

/-- A reversible specification for any semantic request and spelling.
It retains the branch choice even when the unaccented word is ambiguous. -/
theorem forms_iff (r : Root) (u : Request) (n : Count) (w : String) :
    w ∈ forms r u n ↔ ∃ a, select r u = some a ∧ ∃ left ∈ resolve r a,
      w = iast (contact left.toList ++ ['t']) ++ surfaceEnding n := by
  simp only [forms, generate, List.mem_flatMap, Option.mem_toList]
  constructor
  · rintro ⟨t, ⟨a, ha, ht⟩, hw⟩
    rw [inflect_derived r a t n ht, List.mem_singleton] at hw
    exact ⟨a, ha, t.left, ((derive_iff r a t).mp ht).2.2.1, hw⟩
  · rintro ⟨a, ha, left, hl, rfl⟩
    let t : Stem := ⟨r, a, left, "ti", contact left.toList ++ ['t','i']⟩
    have ht := (derive_iff r a t).mpr ⟨rfl, rfl, hl, rfl, rfl⟩
    refine ⟨t, ⟨a, ha, ht⟩, ?_⟩
    rw [inflect_derived r a t n ht]
    exact List.mem_singleton_self _

def emit (n : Count) (left : String) :=
  iast (contact left.toList ++ ['t']) ++ surfaceEnding n

/-- Stronger than membership, this also records order and multiplicity. -/
theorem ordered_forms (r : Root) (u : Request) (n : Count) :
    forms r u n = ((select r u).toList.flatMap (resolve r)).map (emit n) := by
  unfold forms generate
  cases h : select r u with
  | none => rfl
  | some a =>
    have aux (ts : List Stem) (ht : ∀ t ∈ ts, t ∈ derive r a) :
        ts.flatMap (inflect n) = (ts.map Stem.left).map (emit n) := by
      induction ts with
      | nil => rfl
      | cons t ts ih =>
        rw [List.flatMap_cons, inflect_derived r a t n (ht _ (by simp)),
          ih (fun x hx => ht _ (List.mem_cons_of_mem _ hx))]
        rfl
    rw [Option.toList_some, List.flatMap_singleton, List.flatMap_singleton,
      aux _ (fun _ hx => hx), (all_branches r a).1]

theorem exact_count (r : Root) (u : Request) (n : Count) :
    (forms r u n).length =
      match select r u with
      | none => 0
      | some a => if r = .san ∧ a = .ktic then 3 else 1 := by
  rw [ordered_forms, List.length_map]
  cases select r u with
  | none => rfl
  | some a => cases r <;> cases a <;> decide

def action : Request := .event true .event false
def name : Request := .blessing [0] [] 0 .properName

theorem event_independent (r : Root) (n : Count) (takesIt : Bool) :
    forms r (.event true .event takesIt) n = forms r action n := by
  unfold action
  rw [ordered_forms, ordered_forms, (regular_event _ _ _ _).2, (regular_event r true false _).2]

theorem names (r : Root) (n : Count) (ws done : List Nat) (g : Nat) (u : B057.Use) :
    forms r (.blessing ws done g u) n =
      if g ∈ ws ∧ g ∉ done ∧ u = .properName then forms r name n else [] := by
  unfold name
  rw [ordered_forms, ordered_forms, (proper_name r ws done g u).1,
    (proper_name r [0] [] 0 .properName).1]
  by_cases h : g ∈ ws ∧ g ∉ done ∧ u = .properName
  · simp [h]
  · have h' : ¬ (r.naming = true ∧ g ∈ ws ∧ g ∉ done ∧ u = .properName) :=
      fun hh => h hh.2
    rw [if_neg h', if_neg h]
    rfl

private theorem share (r : Root) (n : Count) :
    ((forms r action n).any (fun w => (forms r name n).contains w)) = decide (r = .san) := by
  rw [ordered_forms, ordered_forms]
  cases r <;> cases n <;> decide

/-- The coincidence of sāti is genuine. In the other naming examples
the two homophonous suffixes still give disjoint surface word lists. -/
theorem ambiguity_iff (r : Root) (n : Count) (ws done : List Nat) (g : Nat) (u : B057.Use) :
    (∃ w, w ∈ forms r action n ∧ w ∈ forms r (.blessing ws done g u) n) ↔
      r = .san ∧ g ∈ ws ∧ g ∉ done ∧ u = .properName := by
  rw [names]
  split
  · rename_i h
    have aux := congrArg (· = true) (share r n)
    simpa [List.any_eq_true, h] using Iff.of_eq aux
  · rename_i h
    simp [h]

theorem event_examples :
    [Root.yam, .ram, .gam, .van, .tan, .jan, .san, .khan].map (fun r => forms r action .sg) =
      [["yatiḥ"], ["ratiḥ"], ["gatiḥ"], ["vatiḥ"], ["tatiḥ"], ["jātiḥ"], ["sātiḥ"], ["khātiḥ"]] := by
  decide

theorem blessing_examples :
    [Root.yam, .van, .tan, .san].map (fun r => forms r name .sg) =
      [["yantiḥ"], ["vantiḥ"], ["tantiḥ"], ["sātiḥ","santiḥ","satiḥ"]] ∧
    forms .san name .du = ["sātī","santī","satī"] ∧
    forms .san name .pl = ["sātayaḥ","santayaḥ","satayaḥ"] := by decide

theorem controls :
    forms .san (.blessing [1] [1] 1 .properName) .sg = [] ∧
    forms .tan (.blessing [1] [] 1 .ordinaryNoun) .sg = [] ∧
    forms .gam (.event false .event false) .sg = [] ∧
    forms .jan (.event true .agent false) .sg = [] ∧
    combine "yam" "iti" = none ∧
    "yāntiḥ" ∉ forms .yam name .sg ∧ "yatiḥ" ∉ forms .yam name .sg ∧
    "santiḥ" ∉ forms .san action .sg ∧ "satiḥ" ∉ forms .san action .sg := by decide

/-- The complete san name projection, from an arbitrary blessing
context to the three left-hand alternatives in the late rule. -/
-- connects: Panini.Batch.B057 | Panini.Batch.B153 | name_projection | The ktic alternative in a benedictive name licenses precisely the three san realizations in every nominative number.
theorem name_projection (ws done : List Nat) (g : Nat) (u : B057.Use) (n : Count) :
    forms .san (.blessing ws done g u) n =
      if B057.Affix.ktic ∈ B057.benediction ws done g u then
        (B153.nasal .san .ktic).map (fun xs => emit n (String.mk xs))
      else [] := by
  rw [ordered_forms, select]
  have hy : Root.san.naming = true := by decide
  simp only [hy, true_and]
  split <;> rfl

/-- For roots shared with the earlier rule family, inflecting a
feminine event derivative starts exactly from the earlier ktin output. -/
-- connects: Panini.Batch.B053 | Panini.Batch.B152 | event_projection | The regular event suffix reaches the nasal loss operation for every selected lexical root.
theorem event_projection (r : Root) (n : Count) (h : B152.selected r.raw = true) :
    B053.regular true B053.action (.simple r.shape false) = some .ktin ∧
    forms r action n = (B152.finalNasal r.raw .ktin).map (emit n) := by
  rw [ordered_forms, action, (regular_event _ _ _ _).2]
  cases r <;> first | exact ⟨rfl, rfl⟩ | contradiction

end Panini.Derivation.AngaChange
