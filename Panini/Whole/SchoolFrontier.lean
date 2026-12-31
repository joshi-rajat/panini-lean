import Panini.Whole.SchoolPlace
import Panini.Whole.PlaceNames
import Panini.Certified.RegionalDerivation
import Panini.Certified.Schools

/-!
# From a named district to a residual derivative

The earlier naming and the later relation have different participants.
In particular Nyāsa on 4.2.103 derives the *district* Varṇu from proximity
to the river, with aṇ from suvāstvādi and lup in the janapada. The new
support is kanthā. It is the location of that support, independently of
the location of the head, that can make vuk displace ṭhak. Use the actual
silent proposal of SchoolPlace before any review for direct naming.

Here 4.2.92 admits birth (4.3.25) or a residual relation lacking a
separate meaning instruction, with its independently required case.
The semantic index must describe the same reading consistently. Take
the ordinary register, non-temporal readings, no eastern or other
non-phonetic vṛddha ground and no competing special prescription outside
4.2.93–103. This excludes e.g. the distinct later locational ṭhañ for
grāma and the temporal indeclinables of 4.3.23. We reject non-animal
raṅku requests, including humans, to leave the other readings to
4.2.133–134. Assume disambiguated lexical citations in Schools' SLP1,
including its gaṇa variants, and a complete list of possible Varṇu
district analyses and location edges. The derivative branch of 4.1.82
is fixed. Output preserves marked IAST suffixes and kuḍyā's concomitant
base change, before grading, accent, marker removal or inflection.

Use the Kāśikā's separate grāma pair and its entry under katryādi
together in this reading. Nyāsa at both rules explains displacement of
ordinary cha or aṇ. At 100 aṇ can itself be a special grant.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.95.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.103.htm
-/

namespace Panini.Whole.SchoolFrontier

open Certified Schools
open Associations (Frame Related linked linked_iff)
open RegionalDerivation (Entry Fresh)
open Grammar

structure Request where
  frame : Frame
  sense : OriginSense.Sense := .birth
  time : OriginSense.TimeKind := .nonTemporal
  target : Denotation := .other
  indecl : Bool := false
  intended : Nat := 1
  index : List Entry := []
  districts : List SchoolPlace.Request := []
  locations : List (Nat × Nat) := []

def Request.stem (q : Request) := q.frame.source.stem

/-! A district is identified by its role in a second dependency, not
by the strings alone. Exclude the separate varaṇādi loss and compounds
ending in roṇī. Do not input either the earlier suffix or a Varṇu flag. -/

def context (q : Request) (d : SchoolPlace.Request) :=
  (q.frame.source.token,d.frame.focus) ∈ q.locations ∧
  d.stem = "varRu" ∧ d.citation = "varRu" ∧ d.site.ground = .nearby ∧
  d.site.feature = .janapada ∧ d.site.finalMember = none ∧ .varana ∉ d.site.classes

def witness (q : Request) (d : SchoolPlace.Request) :=
  q.locations.contains (q.frame.source.token,d.frame.focus) &&
    d.stem == "varRu" && d.citation == "varRu" && d.site.ground == .nearby &&
    d.site.feature == .janapada && d.site.finalMember.isNone &&
    !d.site.classes.contains .varana && (SchoolPlace.choices d).contains (.lup "aṇ")

def Evidence (q : Request) (d : SchoolPlace.Request) :=
  context q d ∧ SchoolPlace.Qualified d ∧
    .suvastu ∈ d.site.classes ∧ d.stem ∈ d.site.names

theorem witness_iff (q : Request) (d : SchoolPlace.Request) :
    witness q d = true ↔ Evidence q d := by
  have test : witness q d = true ↔
      context q d ∧ SchoolPlace.Licensed d (.lup "aṇ") := by
    simp [witness, context, SchoolPlace.choices_iff, and_assoc]
  rw [test, SchoolPlace.loss_iff, Evidence]
  apply and_congr_right
  rintro ⟨_,k,_,_,j,f,n⟩
  have shift : SchoolPlace.Shift d := .inl (by rw [k]; exact (u_iff _).mp (by decide))
  have noK : ¬Penultimate d.stem 'k' := by
    rw [k, ← penult_iff]
    decide
  have restore : SchoolPlace.Restore d ↔ .suvastu ∈ d.site.classes := by
    simp only [SchoolPlace.Restore, noK]
    simp [k,f]
  simp [SchoolPlace.Ordinary, restore, shift, SchoolPlace.Mandatory, j,
    n, SchoolPlace.VariableLoss, k]

def ByVarnu (q : Request) := ∃ d ∈ q.districts, Evidence q d

def lex (q : Request) : Lex :=
  {sense := q.sense, time := q.time, target := q.target, indecl := q.indecl,
   varnu := q.districts.any (witness q)}

theorem location_iff (q : Request) : (lex q).varnu = true ↔ ByVarnu q := by
  simp only [lex, List.any_eq_true, witness_iff, ByVarnu]

/-! ## Check the actual sup, relation and semantic index -/

def Qualified (q : Request) :=
  Related q.frame (residual.row (lex q)) ∧ residual.meaning (lex q)

def valid (q : Request) :=
  linked q.frame (residual.row (lex q)) && residual.test (lex q)

theorem valid_iff (q : Request) : valid q = true ↔ Qualified q := by
  rw [valid, Bool.and_eq_true, linked_iff, residual.check, Qualified]

def Animal (q : Request) :=
  q.target = .dog ∨ q.target = .bull ∨ q.target = .otherCreature

def Selected (q : Request) :=
  (q.sense = .birth ∨ ∃ c, q.sense = .remaining c) ∧ q.time = .nonTemporal ∧
    (q.stem ≠ "raNku" ∨ Animal q)

def selected (q : Request) : Bool :=
  (match q.sense with | .birth | .remaining _ => true | _ => false) &&
    q.time == .nonTemporal &&
    (q.stem != "raNku" || [Denotation.dog,.bull,.otherCreature].contains q.target)

theorem selected_iff (q : Request) : selected q = true ↔ Selected q := by
  cases h : q.sense <;> simp [selected, Selected, h, Animal, and_assoc]

def origin (q : Request) : OriginSense.Frame :=
  {stem := q.stem, relation := q.sense, time := q.time, indecl := q.indecl,
   source := q.frame.source.token, head := q.frame.focus, order := q.frame.arguments,
   links := q.frame.dependencies, role := match q.sense with
      | .remaining c => c
      | _ => .loc}

theorem supported (q : Request) (h : Qualified q) (s : Selected q) :
    OriginSense.Residual (origin q) := by
  refine ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1⟩,?_⟩
  rcases s.1 with b | ⟨c,r⟩
  · exact ⟨.born,b,by simp [OriginSense.environment,origin,b]⟩
  · exact ⟨.further c,r,by simp [OriginSense.environment,origin,r]⟩

/-- Only the general vṛddha and ordinary proposal interface of
PlaceNames is used. Its local geographical and clan menu is outside
this window. The non-eastern projection supplies no extra designation. -/
def source (q : Request) : PlaceNames.Request :=
  {frame := origin q, reading := .place false, intended := q.intended, index := q.index}

def trial (q : Request) (v : Bool) (t : String) : RegionalDerivation.Scope :=
  {frame := origin q, intended := q.intended, entries := q.index,
   governing := if q.sense = .birth then some ⟨3,25⟩ else none,
   grant := ⟨if v then ⟨2,114⟩ else ⟨1,83⟩, t⟩,
   result := (q.frame.source.token,q.stem,t)}

private theorem serve_iff (q : Request) (h : Qualified q) (s : Selected q)
    (v : Bool) (t : String) :
    RegionalDerivation.serve (trial q v t) = true ↔ Fresh q.intended q.index := by
  rw [RegionalDerivation.exactResidual.iff_spec, RegionalDerivation.scopeSpec]
  have a : RegionalDerivation.Within (trial q v t) := by
    by_cases b : q.sense = .birth
    · exact .inr ⟨25,by simp [trial,b],by decide,by decide⟩
    · exact .inl (by simp [trial,b])
  have b : RegionalDerivation.Inherited (trial q v t).grant.origin := by
    cases v <;> simp [trial,RegionalDerivation.Inherited]
  rw [and_iff_right (show OriginSense.Residual (trial q v t).frame from supported q h s)]
  simp only [a,b,true_and]
  exact and_iff_left ⟨rfl,rfl,rfl⟩

abbrev Sounds := Batch.B163.Stem

def Ready (q : Request) (xs : Sounds) :=
  Phonemes.slp xs = q.stem ∧ (∃ x ∈ xs, Batch.B163.vowel x = true) ∧
  Qualified q ∧ Selected q ∧ Fresh q.intended q.index

def Baseline (q : Request) (v : Bool) (t : String) :=
  ∃ xs, Ready q xs ∧ (v = true ↔ PlaceNames.Vrddha (source q) xs) ∧
    ((v = true ∧ t = "cha") ∨ (v = false ∧ t = "aṇ"))

def start (q : Request) : List (Bool × String) :=
  match Phonemes.readSLP? q.stem with
  | none => []
  | some xs =>
    if xs.any Batch.B163.vowel && valid q && selected q then
      let v := PlaceNames.mark (source q) xs
      ((PlaceNames.fallback (source q) v).filter fun t =>
        RegionalDerivation.serve (trial q v t)).map fun t => (v,t)
    else []

theorem start_shape (q : Request) (xs : Sounds)
    (e : Phonemes.readSLP? q.stem = some xs) :
    let v := PlaceNames.mark (source q) xs
    (Ready q xs ∧ start q = [(v,if v then "cha" else "aṇ")]) ∨
      (¬Ready q xs ∧ start q = []) := by
  have k := (Phonemes.readSLP_iff _ _).mp e
  unfold start
  simp only [e]
  split
  · rename_i ok
    simp only [Bool.and_eq_true, List.any_eq_true, valid_iff, selected_iff] at ok
    have r : OriginSense.Residual (source q).frame := supported q ok.1.2 ok.2
    rw [PlaceNames.fallback_eq r]
    by_cases f : Fresh q.intended q.index
    · left
      refine ⟨⟨k,ok.1.1,ok.1.2,ok.2,f⟩,?_⟩
      simp [List.filter_cons, serve_iff q ok.1.2 ok.2, f]
    · right
      refine ⟨fun g => f g.2.2.2.2,?_⟩
      simp [List.filter_cons, serve_iff q ok.1.2 ok.2, f]
  · rename_i fail
    simp only [Bool.and_eq_true, List.any_eq_true, valid_iff, selected_iff] at fail
    exact .inr ⟨fun h => fail ⟨⟨h.2.1,h.2.2.1⟩,h.2.2.2.1⟩,rfl⟩

theorem start_iff (q : Request) (v : Bool) (t : String) :
    (v,t) ∈ start q ↔ Baseline q v t := by
  constructor
  · intro h
    cases e : Phonemes.readSLP? q.stem with
    | none => simp [start,e] at h
    | some xs =>
      rcases start_shape q xs e with ⟨ok,eq⟩ | ⟨_,eq⟩
      · rw [eq,List.mem_singleton,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨xs,ok,PlaceNames.mark_iff _ _,
          by cases PlaceNames.mark (source q) xs <;> simp⟩
      · simp [eq] at h
  · rintro ⟨xs,ok,mark,s⟩
    have e := (Phonemes.readSLP_iff _ _).mpr ok.1
    obtain ⟨_,eq⟩ := (start_shape q xs e).resolve_right (fun n => n.1 ok)
    have same := Bool.eq_iff_iff.mpr ((PlaceNames.mark_iff _ _).trans mark.symm)
    rw [eq,same]
    rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

/-! ## Competing proposals at that same occurrence -/

private theorem suffix_iff {n : String} {p : Selection Lex}
    {P : String → Lex → String → Prop}
    (h : RuleExact n (propose residual p) (Accepts residual P))
    (q : Request) (hq : Qualified q) (t : String) :
    t ∈ p q.stem (lex q) ↔ P q.stem (lex q) t := by
  have e := h.iff_spec ⟨q.frame,lex q,(q.frame.source.token,q.stem,.add t)⟩
  have l := (linked_iff ..).mpr hq.1
  have g := (residual.check _).mpr hq.2
  simpa [propose, Schools.run, derive, Accepts, Law, l, g, hq.1, hq.2, Request.stem] using e

def Katri (k : String) (a : Act) :=
  (k = "kuqyA" ∧ a = .alter "kuqA" "ḍhakañ") ∨
  ((k = "katri" ∨ k = "umBi" ∨ k = "puzkara" ∨ k = "puzkala" ∨ k = "modana" ∨
    k = "kumBI" ∨ k = "kuRqina" ∨ k = "nagara" ∨ k = "vaYjI" ∨ k = "Bakti" ∨
    k = "mAhizmatI" ∨ k = "carmaRvatI" ∨ k = "grAma" ∨ k = "uKyA") ∧ a = .add "ḍhakañ")

private theorem katri_iff (q : Request) (hq : Qualified q) (a : Act) :
    a ∈ katri q.stem (lex q) ↔ Katri q.stem a := by
  have e := exactKatri.iff_spec ⟨q.frame,lex q,(q.frame.source.token,q.stem,a)⟩
  have l := (linked_iff ..).mpr hq.1
  have g := (residual.check _).mpr hq.2
  simpa only [Schools.run, derive, l, g, Bool.true_and, if_true, List.contains_iff_mem,
    List.mem_map, Prod.mk.injEq, true_and, exists_eq_right, Law, hq.1, hq.2,
    Request.stem, Katri] using e

def border (q : Request) :=
  let vs := varnu q.stem (lex q)
  if vs = [] then kantha q.stem (lex q) else vs

def Border (q : Request) (t : String) :=
  q.stem = "kanTA" ∧
    ((ByVarnu q ∧ t = "vuk") ∨ (¬ByVarnu q ∧ t = "ṭhak"))

-- connects: Panini.Whole.SchoolPlace | Panini.Certified.Schools | border_iff | Only a linked Varṇu district with the required naming history can replace kanthā's ordinary ṭhak by vuk.
theorem border_iff (q : Request) (h : Qualified q) (t : String) :
    t ∈ border q ↔ Border q t := by
  have v (m : String) : m ∈ varnu q.stem (lex q) ↔
      q.stem = "kanTA" ∧ ByVarnu q ∧ m = "vuk" := by
    rw [suffix_iff exactVarnu q h, location_iff]
  have empty : varnu q.stem (lex q) = [] ↔ ¬(q.stem = "kanTA" ∧ ByVarnu q) := by
    constructor
    · rintro e ⟨k,b⟩
      have m := (v "vuk").mpr ⟨k,b,rfl⟩
      simp [e] at m
    · intro ne
      apply Classical.byContradiction
      intro g
      obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ g
      obtain ⟨k,b,_⟩ := (v m).mp hm
      exact ne ⟨k,b⟩
  simp only [border]
  split <;> rename_i cond <;> rw [empty] at cond
  · rw [suffix_iff exactKantha q h]
    by_cases k : q.stem = "kanTA"
    · have n : ¬ ByVarnu q := fun b => cond ⟨k,b⟩
      simp [Border,k,n]
    · simp [Border,k]
  · obtain ⟨k,b⟩ := Classical.byContradiction cond
    rw [v]
    simp [Border,k,b]

def offers (q : Request) : List Act :=
  let k := q.stem
  let l := lex q
  katri k l ++
    ((banks k l ++ grama k l ++ trio k l ++ nadi k l ++ positions k l ++
      kapishi k l ++ ranku k l ++ directional k l ++ border q).map Act.add)

def Fixed (q : Request) (t : String) :=
  let k := q.stem
  (k = "rAzwra" ∧ t = "gha") ∨
  ((k = "avArapAra" ∨ k = "avAra" ∨ k = "pAra" ∨ k = "pArAvAra") ∧ t = "kha") ∨
  (k = "grAma" ∧ (t = "ya" ∨ t = "khañ")) ∨
  (((k = "kula" ∧ q.target = .dog) ∨ (k = "kukzi" ∧ q.target = .sword) ∨
    (k = "grIvA" ∧ q.target = .ornament)) ∧ t = "ḍhakañ") ∨
  ((k = "nadI" ∨ k = "mahI" ∨ k = "vArARasI" ∨ k = "SrAvastI" ∨ k = "kOSAmbI" ∨
    k = "navakOSAmbI" ∨ k = "kASaParI" ∨ k = "KAdirI" ∨ k = "pUrvanagarI" ∨
    k = "pAvA" ∨ k = "mAvA" ∨ k = "sAlvA" ∨ k = "dArvA" ∨ k = "dAlvA" ∨
    k = "vAsenakI" ∨ (k = "vaqavA" ∧ q.target = .bull)) ∧ t = "ḍhak") ∨
  (q.indecl = true ∧ (k = "dakziRA" ∨ k = "paScAt" ∨ k = "puras") ∧ t = "tyak") ∨
  (k = "kApiSI" ∧ t = "ṣphak") ∨
  (k = "raNku" ∧ Animal q ∧ (t = "aṇ" ∨ t = "ṣphak")) ∨
  ((k = "div" ∨ k = "prAc" ∨ k = "apAc" ∨ k = "udac" ∨ k = "pratyac") ∧
    (q.indecl = true → q.time = .nonTemporal) ∧ t = "yat") ∨
  Border q t

def Special (q : Request) (a : Act) :=
  Katri q.stem a ∨ ∃ t, Fixed q t ∧ Act.add t = a

theorem offers_iff (q : Request) (h : Qualified q) (a : Act) :
    a ∈ offers q ↔ Special q a := by
  simp only [offers, List.mem_append, List.mem_map, katri_iff q h,
    suffix_iff exactBanks q h, suffix_iff exactGrama q h, suffix_iff exactTrio q h,
    suffix_iff exactNadi q h, suffix_iff exactPositions q h, suffix_iff exactKapishi q h,
    suffix_iff exactRanku q h, suffix_iff exactDirectional q h, border_iff q h,
    Special, Fixed, Animal, or_assoc]
  rfl

/-- Enumerate each possible treatment once. An altered base and a
plain addition are distinct even with an identical marked suffix. -/
def inventory : List Act :=
  [.add "gha",.add "kha",.add "ya",.add "khañ",.add "ḍhakañ",
   .alter "kuqA" "ḍhakañ",.add "ḍhak",.add "tyak",.add "ṣphak",.add "aṇ",
   .add "yat",.add "ṭhak",.add "vuk"]

theorem in_inventory (q : Request) (a : Act) (h : Special q a) : a ∈ inventory := by
  rcases h with (⟨_,rfl⟩|⟨_,rfl⟩)|⟨t,gr,rfl⟩
  · decide
  · decide
  rcases gr with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl|rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl⟩|
    ⟨_,rfl⟩|⟨_,_,rfl|rfl⟩|⟨_,_,rfl⟩|⟨_,⟨_,rfl⟩|⟨_,rfl⟩⟩ <;> decide

def narrow (q : Request) : List Act :=
  let xs := offers q
  inventory.filter fun a => xs.contains a

theorem narrow_iff (q : Request) (h : Qualified q) (a : Act) :
    a ∈ narrow q ↔ Special q a := by
  simp only [narrow,List.mem_filter,List.contains_iff_mem,offers_iff q h]
  exact and_iff_right_of_imp (in_inventory q a)

def resolve (q : Request) (t : String) :=
  match narrow q with
  | [] => [Act.add t]
  | a :: as => a :: as

def Effective (q : Request) (t : String) (a : Act) :=
  Special q a ∨ ((∀ b, ¬Special q b) ∧ a = .add t)

theorem resolve_iff (q : Request) (h : Qualified q) (t : String) (a : Act) :
    a ∈ resolve q t ↔ Effective q t a := by
  simp only [Effective, ← narrow_iff q h]
  unfold resolve
  cases narrow q with
  | nil => simp
  | cons b bs =>
    have ne : ¬ (∀ c, c ∉ b :: bs) := fun n => n b (by simp)
    simp only [ne, false_and, or_false]

theorem finite (q : Request) (t : String) :
    (resolve q t).Nodup ∧ (resolve q t).length ≤ 13 ∧ resolve q t ≠ [] := by
  have nd : (narrow q).Nodup :=
    List.Nodup.sublist List.filter_sublist (show inventory.Nodup by decide)
  have le : (narrow q).length ≤ 13 := List.length_filter_le _ _
  unfold resolve
  cases e : narrow q with
  | nil => simp
  | cons a as => rw [e] at nd le; exact ⟨nd,le,List.cons_ne_nil _ _⟩

/-! ## The full pass and the preserved trace -/

def run (q : Request) : List ((Bool × String) × Act) :=
  (start q).flatMap fun d => (resolve q d.2).map fun a => (d,a)

def Reading (q : Request) (d : Bool × String) (a : Act) :=
  Baseline q d.1 d.2 ∧ Effective q d.2 a

-- connects: Panini.Whole.PlaceNames | Panini.Certified.Schools | complete | The ordinary proposal from the parsed stem survives exactly in the absence of a qualifying special treatment.
-- connects: Panini.Certified.RegionalDerivation | Panini.Whole.SchoolPlace | complete | The fresh reading is checked on the current support while the district evidence behind vuk is obtained from an earlier distinct place-name derivation.
theorem complete (q : Request) (d : Bool × String) (a : Act) :
    (d,a) ∈ run q ↔ Reading q d a := by
  have qual : Baseline q d.1 d.2 → Qualified q := by
    rintro ⟨_,h,_⟩
    exact h.2.2.1
  simp only [run, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨r,hr,_,ha,rfl,rfl⟩
    have b := (start_iff q _ _).mp hr
    exact ⟨b,(resolve_iff q (qual b) _ _).mp ha⟩
  · rintro ⟨b,h⟩
    exact ⟨d,(start_iff q _ _).mpr b,a,(resolve_iff q (qual b) _ _).mpr h,rfl,rfl⟩

theorem progress (q : Request) :
    (∃ xs, Ready q xs) ↔ ∃ d a, Reading q d a := by
  constructor
  · rintro ⟨xs,ok⟩
    let v := PlaceNames.mark (source q) xs
    let t := if v then "cha" else "aṇ"
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (finite q t).2.2
    refine ⟨(v,t),a,⟨xs,ok,PlaceNames.mark_iff _ _,?_⟩,(resolve_iff q ok.2.2.1 _ _).mp ha⟩
    change (v = true ∧ t = "cha") ∨ (v = false ∧ t = "aṇ")
    unfold t
    cases v <;> simp
  · rintro ⟨_,_,⟨xs,ok,_⟩,_⟩
    exact ⟨xs,ok⟩

def grammar : Pass Request (Bool × String) Act where
  accepts q := ∃ xs, Ready q xs
  allows := Reading
  run := run
  checked := complete
  progress := progress

theorem productive (q : Request) :
    grammar.run q ≠ [] ↔ ∃ xs, Ready q xs := (grammar.productive q).symm

/-- At most one parse and one ordinary proposal. All location,
classification and lexical tests use finite scans with no feedback.
The bound uses the full inventory and does not claim simultaneous
availability of every treatment. -/
theorem bounded (q : Request) :
    (grammar.outputs q).Nodup ∧ (grammar.outputs q).length ≤ 13 := by
  change ((run q).map Prod.snd).Nodup ∧ ((run q).map Prod.snd).length ≤ 13
  unfold run
  cases e : Phonemes.readSLP? q.stem with
  | none => simp [start,e]
  | some xs =>
    rcases start_shape q xs e with ⟨_,h⟩ | ⟨_,h⟩
    · simp only [h,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_map,
        Function.comp_def,List.map_id']
      exact ⟨(finite _ _).1,(finite _ _).2.1⟩
    · simp [h]

/-! ## Inverting the resulting derivation -/

theorem exceptional (q : Request) (a : Act) (nc : a ≠ .add "cha") (na : a ≠ .add "aṇ") :
    a ∈ grammar.outputs q ↔ (∃ xs, Ready q xs) ∧ Special q a := by
  rw [Pass.realizes]
  change (∃ d, Reading q d a) ↔ _
  constructor
  · rintro ⟨⟨v,t⟩,⟨xs,ok,_,alt⟩,ha⟩
    refine ⟨⟨xs,ok⟩,?_⟩
    rcases ha with h | ⟨_,e⟩
    · exact h
    · rcases alt with ⟨_,h⟩|⟨_,h⟩
      · exact (nc (e.trans (congrArg Act.add h))).elim
      · exact (na (e.trans (congrArg Act.add h))).elim
  · rintro ⟨ok,h⟩
    obtain ⟨d,_,b,_⟩ := (progress q).mp ok
    exact ⟨d,b,.inl h⟩

/-- This criterion mentions no suffix of the earlier place derivation.
It recovers the two separate occurrences and the relevant location
edge, the proper name and case, list membership and convention. -/
-- connects: Panini.Whole.SchoolPlace | Panini.Certified.RegionalDerivation | vuk_iff | Inverting a successful vuk recovers the right district alongside the residual scope for the new occurrence.
theorem vuk_iff (q : Request) :
    Act.add "vuk" ∈ grammar.outputs q ↔
      (∃ xs, Ready q xs) ∧ q.stem = "kanTA" ∧ ByVarnu q := by
  rw [exceptional q _ (by decide) (by decide)]
  simp [Special,Katri,Fixed,Border]

theorem thak_iff (q : Request) :
    Act.add "ṭhak" ∈ grammar.outputs q ↔
      (∃ xs, Ready q xs) ∧ q.stem = "kanTA" ∧ ¬ ByVarnu q := by
  rw [exceptional q _ (by decide) (by decide)]
  simp [Special,Katri,Fixed,Border]

theorem village_iff (q : Request) :
    (.add "ya" ∈ grammar.outputs q ∧ .add "khañ" ∈ grammar.outputs q ∧
       .add "ḍhakañ" ∈ grammar.outputs q) ↔
      (∃ xs, Ready q xs) ∧ q.stem = "grAma" := by
  rw [exceptional q _ (by decide) (by decide), exceptional q _ (by decide) (by decide),
    exceptional q _ (by decide) (by decide)]
  by_cases k : q.stem = "grAma" <;> simp [Special,Katri,Fixed,Border,k]

/-! ## Worked proposals and near misses -/

private def exampleAt (s : String) (i : Fin 21 := 18) : Request :=
  {frame := ⟨⟨1,s,.sup i⟩,2,[1,2],[(1,2)]⟩}

private def district : SchoolPlace.Request :=
  {frame := ⟨⟨3,"varRu",.sup 15⟩,4,[3,4],[(3,4)]⟩,
   site := {ground := .nearby, feature := .janapada, classes := [.suvastu],
            names := ["varRu"]},
   citation := "varRu"}

private def frontier : Request :=
  {exampleAt "kanTA" with districts := [district],locations := [(1,4)]}

example : SchoolPlace.choices district = [.lup "aṇ"] ∧
    grammar.outputs frontier = [.add "vuk"] := by decide

-- A link from the head, or a genuine earlier loss of the wrong suffix,
-- leaves ṭhak in force.
example : grammar.outputs {frontier with locations := [(2,4)]} = [.add "ṭhak"] := by decide

private def unlisted := {district with site := {district.site with classes := []}}

example : SchoolPlace.choices unlisted = [.lup "añ"] ∧
    grammar.outputs {frontier with districts := [unlisted]} = [.add "ṭhak"] := by decide

-- The actual residual support must be locative at birth.
example : grammar.outputs {frontier with frame := (exampleAt "kanTA" 15).frame} = [] := by decide

example : grammar.outputs {frontier with index := [(1,⟨2,70⟩)]} = [] ∧
    grammar.outputs {frontier with index := [(7,⟨2,70⟩)]} = [.add "vuk"] := by decide

example : start (exampleAt "grAma") = [(true,"cha")] ∧
    grammar.outputs (exampleAt "grAma") = [.add "ya",.add "khañ",.add "ḍhakañ"] := by decide

example : grammar.outputs (exampleAt "rAzwra") = [.add "gha"] ∧
    grammar.outputs (exampleAt "pArAvAra") = [.add "kha"] := by decide

example : grammar.outputs (exampleAt "kuqyA") = [.alter "kuqA" "ḍhakañ"] := by decide

example : grammar.outputs {exampleAt "kula" with target := .dog} = [.add "ḍhakañ"] ∧
    grammar.outputs {exampleAt "kula" with target := .sword} = [.add "aṇ"] := by decide

example : grammar.outputs (exampleAt "nadI") = [.add "ḍhak"] ∧
    grammar.outputs (exampleAt "kApiSI") = [.add "ṣphak"] := by decide

example : grammar.outputs {exampleAt "raNku" with target := .bull} =
      [.add "ṣphak",.add "aṇ"] ∧
    grammar.outputs {exampleAt "raNku" with target := .human} = [] := by decide

example : grammar.outputs {exampleAt "puras" with indecl := true} = [.add "tyak"] ∧
    grammar.outputs {exampleAt "prAc" with indecl := true} = [.add "yat"] ∧
    grammar.outputs {exampleAt "prAc" with indecl := true,time := .direct} = [] := by decide

example : grammar.outputs {exampleAt "cakzus" 6 with sense := .remaining .ins} = [.add "aṇ"] ∧
    grammar.outputs {exampleAt "cakzus" 15 with sense := .remaining .ins} = [] := by decide

end Panini.Whole.SchoolFrontier
