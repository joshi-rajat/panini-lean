import Panini.Derivation.Coreference
import Panini.Grammar.VowelJunction
import Panini.Integration.Direct
import Panini.Batch.B016
import Panini.Batch.B117
import Panini.Batch.B119
import Panini.Batch.B136
import Panini.Batch.B178

/-!
# The order of co-predicates and its consequences

The two connected subantas have a common supplied case and number.
Their reference indices, lexical senses, transferred predication in a
simile and the purpose of a numeral compound are supplied separately.
A successful B021 analysis orders the members *before* Coreference
constructs the two source occurrences and removes their internal sup.
No independent order is supplied to the later operations.

This is a set of local routes on B021's vocabulary. An empty return
excludes that route alone. We assume no intervening lexical exceptions
or retention of sup. Illustrations stop at the indicated grammatical
stage. Only the lotus fragment contrasts inflected joined and free forms.

Kāśikā and Nyāsa. These chapter 2 pāda 1 page indices are one lower
than the project numbering.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.52.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.53.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.54.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.55.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.56.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.57.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.58.htm
-/

namespace Panini.Derivation.CompoundOrder

open Batch Grammar Integration
open B021 (Nominal Analysis Purpose word)

structure Slot where
  form : Coreference.Case
  number : Coreference.Number
  deriving DecidableEq, Repr

structure Trace where
  history : Coreference.Result
  dvigu : Bool
  deriving DecidableEq, Repr

def pack (s : Slot) (a : Analysis) : Trace :=
  ⟨Coreference.build ⟨a.first,s.form,s.number⟩ ⟨a.last,s.form,s.number⟩, a.dvigu⟩

-- connects: Panini.Batch.B021 | Panini.Derivation.Coreference | pack_spec | Each ordered member leaves its own case and number in the source history, with the dvigu flag separately retained.
-- coverage: 2.4.71 | pack_spec | Remove both internal sup endings while preserving the ordered lexical keys.
theorem pack_spec (s : Slot) (a : Analysis) :
    (pack s a).history.members = [a.first.key,a.last.key] ∧
    ((pack s a).history.karmadharaya = true ↔ a.first.locus = a.last.locus) ∧
    B018.classify (pack s a).history.source₁.ending =
      some (.nominal (Coreference.row s.form),s.number) ∧
    B018.classify (pack s a).history.source₂.ending =
      some (.nominal (Coreference.row s.form),s.number) ∧
    (pack s a).dvigu = a.dvigu := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Coreference.build_spec
    ⟨a.first,s.form,s.number⟩ ⟨a.last,s.form,s.number⟩
  exact ⟨h₁,h₂,h₃,h₄,rfl⟩

def counted (s : Slot) (p : Purpose) (x y : Nominal) : Option Trace :=
  (B021.directionNumber p x y).map (pack s)

/-- Naming alone orders the pair without assigning dvigu. -/
-- coverage: 2.1.50 | naming | A sampled direction or number sharing the reference gives the ordered source history in the naming use.
theorem naming (s : Slot) (x y : Nominal) :
    counted s .name x y =
      if (x.key ∈ B021.numerals ∨ x.key ∈ B021.directions) ∧ x.locus = y.locus
      then some (pack s ⟨x,y,false⟩) else none := by
  simp [counted, B021.directionNumber, B021.offer, apply_ite Option.map]

/-! ## A boat inside a larger construction

For a derivative the caller supplies whether the secondary suffix
undergoes luk. In the other environments the only deletion recorded
is that of the two internal sup endings. The output is the intermediate
stem with ṭac, before a further member, inflection or derivation.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.99.htm
-/

def typeOf : Purpose → B119.Construction
  | .aggregate => .collectiveDvigu
  | .beforeFurtherMember => .embeddedDvigu
  | .taddhita => .derivativeDvigu
  | _ => .tatpurusa

def historyOf (p : Purpose) (deleted : Bool) : B119.History :=
  if p = .taddhita then
    if deleted then .taddhitaLuk else .taddhitaPresent
  else .supLuk

def addBoat (p : Purpose) (deleted : Bool) (t : Trace) : Option (B119.Affix × String) :=
  match t.history.members with
  | [left,"nau"] => do
    guard t.dvigu
    let (affix,right) ← B119.derive
      {first := left, construction := typeOf p, history := historyOf p deleted} .nau
    return (affix, left ++ right)
  | _ => none

def boat (s : Slot) (p : Purpose) (x : Nominal) (j : Nat) (deleted : Bool) :=
  (counted s p x (word "nau" j)).bind (addBoat p deleted)

private theorem boat_stage (s : Slot) (p : Purpose) (x : Nominal) (j : Nat)
    (d deleted : Bool) (h : d = true → p ≠ .ordinary ∧ p ≠ .name) :
    addBoat p deleted (pack s ⟨x,word "nau" j,d⟩) =
      if d = true ∧ (p ≠ .taddhita ∨ deleted = false)
      then some (.tac,x.key ++ "nāva") else none := by
  cases d
  · rfl
  · have hh := h rfl
    cases p <;> cases deleted <;> first | rfl | simp at hh

-- connects: Panini.Batch.B021 | Panini.Batch.B119 | boat_eq | Only dvigu analyses reach the ṭac operation and the secondary affix history determines whether it survives.
-- coverage: 2.1.51 | boat_eq | A related numeral with nau may use the aggregate, further-member or taddhita environment.
-- coverage: 2.1.52 | boat_eq | Only numeral-first compounds in those three environments supply the dvigu designation.
-- coverage: 5.4.99 | boat_eq | With nau a secondary-suffix luk excludes ṭac, unlike the ordinary deletion of internal sup.
theorem boat_eq (s : Slot) (p : Purpose) (x : Nominal) (j : Nat) (deleted : Bool) :
    boat s p x j deleted =
      if x.key ∈ B021.numerals ∧ x.locus = j ∧
          (p = .aggregate ∨ p = .beforeFurtherMember ∨ (p = .taddhita ∧ deleted = false))
      then some (.tac,x.key ++ "nāva") else none := by
  have step (d : Bool) (h : d = true → p ≠ .ordinary ∧ p ≠ .name) :=
    boat_stage s p x j d deleted h
  by_cases hx : x.key ∈ B021.numerals <;> cases p <;>
    simp [boat, counted, B021.directionNumber, B021.offer, hx, B021.word,
      apply_ite Option.map, apply_ite (fun t => Option.bind t _)] <;>
    (repeat' split) <;> simp_all [B021.word]


/-! ## A member at opposite ends

Compare the underlying endings rather than the occurrence numbers.
The word that occupies the right slot in one analysis may occupy the
left in another, with a different occurrence number. -/

def sameMember (a b : Trace) : Prop :=
  a.history.source₂.stem = b.history.source₁.stem ∧
  a.history.source₂.ending = b.history.source₁.ending

private theorem same_slot (s t : Slot) (a b : Analysis) :
    sameMember (pack s a) (pack t b) ↔ a.last.key = b.first.key ∧ s = t := by
  constructor
  · intro h
    have eq := congrArg B018.classify h.2
    rw [(pack_spec s a).2.2.2.1, (pack_spec t b).2.2.1] at eq
    obtain ⟨r,n⟩ := Prod.mk.inj (Option.some.inj eq)
    have rc := B018.Triplet.nominal.inj r
    refine ⟨h.1, ?_⟩
    rcases s with ⟨c,v⟩
    rcases t with ⟨d,w⟩
    change v = w at n
    subst w
    change Coreference.row c = Coreference.row d at rc
    have inj (x y : Coreference.Case) : Coreference.row x = Coreference.row y → x = y := by
      cases x <;> cases y <;> decide
    rw [inj c d rc]
  · rintro ⟨hk,rfl⟩
    exact ⟨hk,rfl⟩

private theorem lift_iff (s : Slot) (q : Option Analysis) (o : Trace) :
    q.map (pack s) = some o ↔ ∃ a, q = some a ∧ pack s a = o := by
  cases q <;> simp

def censure (s : Slot) (who term : Nominal) (f : B021.Focus) :=
  (B021.censure who term f).map (pack s)

-- connects: Panini.Batch.B021 | Panini.Batch.B018 | censure_switch | The same censured nominal can switch position with its original ending exactly when both sources have the same coordinates.
-- coverage: 2.1.53 | censure_switch | The ordinary censure terms follow the subject only in a criticism of the capacity as described.
-- coverage: 2.1.54 | censure_switch | Pāpa or aṇaka goes first, moving the same participant to the second source.
theorem censure_switch (s t : Slot) (who exceptional ordinary : Nominal) (f : B021.Focus)
    (he : exceptional.key = "pāpa" ∨ exceptional.key = "aṇaka")
    (ho : ordinary.key ∉ B021.initialCensure) :
    (∃ a b, censure s who exceptional f = some a ∧ censure t who ordinary f = some b ∧
        sameMember a b) ↔
      f = .asDescribed ∧ exceptional.locus = who.locus ∧
      ordinary.key ∈ B021.ordinaryCensure ∧ who.locus = ordinary.locus ∧ s = t := by
  simp only [censure, lift_iff, B021.censure_first _ _ _ _ he,
    B021.censured_first _ _ _ _ ho]
  constructor
  · rintro ⟨a,b,⟨x,⟨hf,hr,rfl⟩,rfl⟩,⟨y,⟨_,hk,hl,rfl⟩,rfl⟩,h⟩
    exact ⟨hf,hr,hk,hl,((same_slot ..).mp h).2⟩
  · rintro ⟨hf,hr,hk,hl,rfl⟩
    exact ⟨_,_,⟨_,⟨hf,hr,rfl⟩,rfl⟩,⟨_,⟨hf,hk,hl,rfl⟩,rfl⟩,(same_slot ..).mpr ⟨rfl,rfl⟩⟩

def compare (s : Slot) (x standard : Nominal) (u v : List String) (q : Option Nominal) :=
  (B021.simile x standard u v q).map (pack s)

-- connects: Panini.Batch.B021 | Panini.Derivation.Coreference | standard_switch | A common overt quality is sufficient for the overlap test of the implicit construction and changes the surviving members.
-- coverage: 2.1.55 | standard_switch | The shared overt quality follows the standard and leaves the target outside the ordered pair.
-- coverage: 2.1.56 | standard_switch | The same vyāghrādi standard follows the target only in the implicit comparison.
theorem standard_switch (s t : Slot) (x standard q : Nominal) (u v : List String) :
    (∃ a b, compare s x standard u v none = some a ∧
        compare t x standard u v (some q) = some b ∧ sameMember a b) ↔
      standard.key ∈ B021.standards ∧ q.key ∈ u ∧ q.key ∈ v ∧
      x.locus = q.locus ∧ standard.locus = q.locus ∧ s = t := by
  simp only [compare, lift_iff, B021.implicit_comparison, B021.explicit_comparison]
  constructor
  · rintro ⟨a,b,⟨i,⟨hs,_,_,rfl⟩,rfl⟩,⟨j,⟨hu,hv,hx,hy,rfl⟩,rfl⟩,h⟩
    exact ⟨hs,hu,hv,hx,hy,((same_slot ..).mp h).2⟩
  · rintro ⟨hs,hu,hv,hx,hy,rfl⟩
    exact ⟨_,_,⟨_,⟨hs,⟨q.key,hu,hv⟩,hx.trans hy.symm,rfl⟩,rfl⟩,
      ⟨_,⟨hu,hv,hx,hy,rfl⟩,rfl⟩,(same_slot ..).mpr ⟨rfl,rfl⟩⟩


/-! ## Optional union in nīlam utpalam

Use the ordinary neuter direct-case endings also for agreeing nīla.
The adjective and noun share the case and number, and all three bases
in this example keep dental n in the plural. The free reading returns
two citation words before external sandhi. The compound branch joins
a and u by guṇa after internal sup loss, then inflects only once.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm
-/

def directSlot (d : B160.Direct) (n : Fruit.Number) : Slot :=
  ⟨match d with | .nom => .nom | .acc => .acc,
   match n with | .singular => .eka | .dual => .dvi | .plural => .bahu⟩

private def joinLotus (t : Trace) : List String :=
  match t.history.members with
  | [x,y] =>
    VowelJunction.surfaces (x.dropRight 1) .internal false .a .u ((y.drop 1).dropRight 1)
  | _ => []

def lotus (i j : Nat) (d : B160.Direct) (n : Fruit.Number) : List (List String) :=
  let x := word "nīla" i
  let y := word "utpala" j
  let q := B021.adjective x y
  let compounds := (q.compound.map (pack (directSlot d n))).toList.flatMap joinLotus
  let phrases := if q.phrase then [[x.key.dropRight 1,y.key.dropRight 1]] else []
  (compounds.map (fun b => [b]) ++ phrases).map fun bs => bs.map (fun b => Direct.form b d n)

-- connects: Panini.Batch.B021 | Panini.Grammar.VowelJunction | lotus_eq | The optional compound loses sup before a plus u coalesces, whereas the free phrase keeps two separate words.
-- connects: Panini.Grammar.VowelJunction | Panini.Integration.Direct | lotus_eq | A single neuter direct ending follows the guṇa junction, beside two agreeing inflections.
-- coverage: 2.1.57 | lotus_eq | In the optional nīla and utpala reading with shared reference, both compound and free agreement survive.
-- coverage: 6.1.87 | lotus_eq | The internal a and u give o in the compound nīlotpala.
theorem lotus_eq (i j : Nat) (d : B160.Direct) (n : Fruit.Number) :
    lotus i j d n = if i = j then
      [[Direct.form "nīlotpal" d n], [Direct.form "nīl" d n,Direct.form "utpal" d n]]
    else [] := by
  by_cases eq : i = j
  · subst j
    rw [if_pos rfl]
    simp only [lotus, B021.adjective, B021.offer, B021.word, beq_self_eq_true]
    rfl
  · simp [lotus, B021.adjective, B021.offer, B021.word, eq]

-- connects: Panini.Batch.B021 | Panini.Integration.Direct | lotus_inverse | In either realization number survives while the two cases remain indistinguishable.
theorem lotus_inverse (i j : Nat) (d e : B160.Direct) (n m : Fruit.Number) :
    (lotus i i d n).Nodup ∧
    (∀ xs ∈ lotus i i d n, xs ∈ lotus j j e m ↔ n = m) := by
  simp [lotus_eq, Direct.form_eq_iff]

/-- Pūrva and apara in these modifier readings are not geographical
directions. An ordinary directional query does not authorize the same
compound by the naming route. -/
def person (s : Slot) (x : Nominal) (j : Nat) : Option Trace :=
  (B021.specialModifier x (word "puruṣa" j)).map (pack s)

-- coverage: 2.1.58 | person_eq | The sampled modifiers occupy the first slot before puruṣa only with the same reference.
theorem person_eq (s : Slot) (x : Nominal) (j : Nat) :
    (person s x j).map (fun t => t.history.members) =
      (if x.key ∈ B021.initialModifiers ∧ x.locus = j then some [x.key,"puruṣa"] else none) ∧
    counted s .ordinary x (word "puruṣa" j) = none := by
  simp [person, B021.specialModifier, B021.offer, B021.word,
    apply_ite Option.map, counted, B021.directionNumber, pack, Coreference.build]
  rfl


/-! ## A change into a new state with kṛ

The same transformation admits two distinct analyses of the first
member. With only the sense of cvi, the eligible śreṇyādi member and
kṛta form a karmadhāraya. With actual cvi, we test the derived gati
and the stem operation. The latter branch has no first nominal sup.
For this second branch we report the unaccented stem only.

The property lists are exhaustive for one indivisible subject before
and after the change. The subject and the participant described by
kṛta must agree in identity. The lexical marks are those in Kāśikā
6.2.46. The page index for 1.4.61 is one lower on this site.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.60.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.46.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.32.htm
-/

inductive State where
  | sreni | puga
  deriving DecidableEq, Repr

def State.base : State → B178.Base
  | .sreni => ⟨"śreṇ",.i⟩
  | .puga => ⟨"pūg",.a⟩

def State.key (k : State) := k.base.text

def State.accent : State → B136.Mark
  | .sreni => B136.high 0
  | .puga => B136.high 1

structure Change where
  subject : Nat
  described : Nat
  before : List String
  after : List String
  deriving DecidableEq, Repr

def Novel (k : State) (q : Change) : Prop :=
  k.key ∉ q.before ∧ k.key ∈ q.after ∧ q.subject = q.described

instance (k : State) (q : Change) : Decidable (Novel k q) := by
  unfold Novel
  infer_instance

def resultWord (q : Change) : Nominal :=
  {word "kṛta" q.described with origin := .kta ⟨"kṛ",[]⟩ false}

def resultState (k : State) (q : Change) (o : B021.Origin) : Nominal :=
  {word k.key q.subject with origin := o}

def statePair (s : Slot) (k : State) (q : Change) (o : B021.Origin) : Option Trace :=
  if k.key ∈ q.after then
    (B021.transition (resultState k q o) (resultWord q) q.before).map (pack s)
  else none

-- coverage: 2.1.59 | state_eq | A new state and common reference allow śreṇi or pūga first with kṛta, excluding actual cvi from this route.
theorem state_eq (s : Slot) (k : State) (q : Change) (o : B021.Origin) :
    statePair s k q o =
      if Novel k q ∧ o ≠ .cvi
      then some (pack s ⟨resultState k q o, resultWord q, false⟩)
      else none := by
  have hs : k.key ∈ B021.states := by cases k <;> decide
  have he : "kṛta" ∈ B021.effects := by decide
  by_cases ha : k.key ∈ q.after <;>
    simp [statePair, ha, B021.transition, B021.offer, resultState, resultWord, B021.word,
      hs, he, apply_ite Option.map, Novel, and_assoc, and_comm, and_left_comm]

def accentedState (s : Slot) (k : State) (q : Change) : List (String × List B136.Mark) :=
  (statePair s k q .other).toList.flatMap fun t =>
    if t.history.karmadharaya then
      match t.history.members with
      | [x,y] => (B136.byRelation ⟨x,k.accent⟩ .ordinary .apposition
          (.kta y .object []) .other).map fun marks => (x ++ y, marks)
      | _ => []
    else []

-- connects: Panini.Batch.B021 | Panini.Batch.B136 | retained | The kṛta apposition receives lexical accent only after a successful state change.
-- coverage: 6.2.46 | retained | Non-niṣṭhā śreṇi retains initial and pūga final udātta before the kta member.
theorem retained (s : Slot) (k : State) (q : Change) :
    accentedState s k q =
      if Novel k q then [(k.key ++ "kṛta", [k.accent])] else [] := by
  unfold accentedState
  rw [state_eq]
  by_cases h : Novel k q
  · rw [if_pos ⟨h,by decide⟩, if_pos h]
    have ha : (pack s ⟨resultState k q .other, resultWord q,false⟩).history.karmadharaya =
        true := (pack_spec ..).2.1.mpr h.2.2
    simp only [Option.toList_some, List.flatMap_cons, ha]
    cases k <;> rfl
  · simp [h]

def scope (k : State) (q : Change) : B117.Scope :=
  .item [⟨q.before.contains k.key, q.after.contains k.key⟩]

def withCvi (k : State) (q : Change) : Option String := do
  let w ← B117.cvi k.key (scope k q) (q.subject == q.described) .kr
  guard ((B016.classify (.derived [.cvi]) (some .kr)).gati == .required)
  return B178.ordinary ⟨w.dropRight 1,k.base.vowel⟩ .cvi ++ (resultWord q).key

-- connects: Panini.Batch.B117 | Panini.Batch.B016 | cvi_eq | The transformed subject must acquire the property before the derived gati is combined with kṛta.
-- connects: Panini.Batch.B117 | Panini.Batch.B178 | cvi_eq | The unchanged pre-cvi stem feeds distinct operations on short i and short a.
-- coverage: 5.4.50 | cvi_eq | In the one-subject kṛ analysis a formerly absent property must hold after the transformation.
-- coverage: 1.4.61 | cvi_eq | The derivative ending in cvi is a required gati when linked to kṛ.
-- coverage: 2.2.18 | cvi_eq | The connected derived gati precedes kṛta in the single compound output.
-- coverage: 7.4.26 | cvi_eq | Derive śreṇīkṛta with lengthening of the first member's i.
-- coverage: 7.4.32 | cvi_eq | Derive pūgīkṛta with replacement of a by ī.
theorem cvi_eq (k : State) (q : Change) :
    withCvi k q = if Novel k q then some (k.base.body ++ "īkṛta") else none := by
  have pre : B117.cvi k.key (scope k q) (q.subject == q.described) .kr =
      if Novel k q then some k.key else none := by
    have keep : B117.beforeCvi k.key = k.key := by cases k <;> decide
    simp [B117.cvi, scope, B117.Scope.novel, B117.Scope.objects, B117.basic,
      B117.offer, keep, Novel, and_assoc, and_comm, and_left_comm]
  unfold withCvi
  rw [pre]
  split
  · cases k <;> rfl
  · rfl

theorem state_contrast (s : Slot) (k : State) (q : Change) :
    statePair s k q .cvi = none ∧
    ((∃ x a y, accentedState s k q = [(x,a)] ∧ withCvi k q = some y ∧ x ≠ y) ↔
      Novel k q) := by
  rw [state_eq, retained, cvi_eq]
  by_cases h : Novel k q
  · have ne : k.key ++ "kṛta" ≠ k.base.body ++ "īkṛta" := by cases k <;> decide
    simp [h,ne]
  · simp [h]


/-! ## Executable controls -/

theorem boats :
    let p := word "pañca" 4
    let s : Slot := ⟨.ins,.bahu⟩
    boat s .beforeFurtherMember p 4 false = some (.tac,"pañcanāva") ∧
    boat s .taddhita p 4 true = none ∧
    boat s .aggregate p 5 false = none ∧
    boat s .aggregate (word "pūrva" 4) 4 false = none ∧
    (counted ⟨.nom,.bahu⟩ .name (word "sapta" 4) (word "ṛṣi" 4)).map Trace.dvigu =
      some false := by decide

theorem two_positions :
    let s : Slot := ⟨.nom,.eka⟩
    let heads (t : Trace) := t.history.members
    (censure s (word "yājñika" 1) (word "kitava" 1) .asDescribed).map heads =
      some ["yājñika","kitava"] ∧
    (censure s (word "nāpita" 1) (word "pāpa" 1) .asDescribed).map heads =
      some ["pāpa","nāpita"] ∧
    censure s (word "nāpita" 1) (word "pāpa" 1) .unrelated = none ∧
    (person s (word "apara" 1) 1).map heads = some ["apara","puruṣa"] ∧
    person s (word "apara" 1) 2 = none := by decide

theorem water_lilies :
    lotus 7 7 .nom .singular = [["nīlotpalam"],["nīlam","utpalam"]] ∧
    lotus 7 7 .acc .dual = [["nīlotpale"],["nīle","utpale"]] ∧
    lotus 7 7 .acc .plural = [["nīlotpalāni"],["nīlāni","utpalāni"]] ∧
    lotus 7 8 .nom .singular = [] := by decide

theorem two_changes :
    let s : Slot := ⟨.nom,.bahu⟩
    let q : Change := ⟨1,1,[],["śreṇi"]⟩
    let r : Change := ⟨2,2,[],["pūga"]⟩
    accentedState s .sreni q = [("śreṇikṛta",[B136.high 0])] ∧
    withCvi .sreni q = some "śreṇīkṛta" ∧
    accentedState s .puga r = [("pūgakṛta",[B136.high 1])] ∧
    withCvi .puga r = some "pūgīkṛta" ∧
    accentedState s .sreni {q with before := ["śreṇi"]} = [] ∧
    withCvi .sreni {q with before := ["śreṇi"]} = none ∧
    accentedState s .puga q = [] ∧
    withCvi .puga {r with described := 1} = none := by decide

end Panini.Derivation.CompoundOrder
