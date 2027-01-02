import Panini.Certified.Coordination
import Panini.Certified.CompoundLimits
import Panini.Certified.AttestedLimits
import Panini.Certified.AttributeUsage

/-!
# Structural choices, residual designation and order at 2.2

The argument pair belongs to one interpretation. The dependency graph,
part and whole relationship, scope of counting, semantic alternatives
and lexical evidence all refer to these occurrences. A different
interpretation gets a separate query. Keep structural order (including
the two different analyses in 2.2.3–4) distinct from a subsequent
permutation. In particular a three-member duration must not preempt
an analysis of its last two words by itself.

Try the local tatpuruṣas of 2.2.1–7, attributive usage of 2.1.57 and
the pair coordination of 2.2.29. Add successful pair designations to
the independent record before testing residual status. The positive
circumstances in 24 and 25 are tested before that subtraction, by
using an initially empty record. Retain their free alternative only
on passing the residual test, as in the two certificates. Check
2.1.72 on each occurrence of every actual combination, including
an independent time numeral. A nonformation retains its supports.

Order scope is deliberately local. A licensed attribute is already a
co-referential tatpuruṣa with the modifier identified, hence eligible
to test 38. For a dvandva, use the coordinate entries of 31 ahead of
the general 34, 33, 32 preferences. For bahuvrīhi, test just the
niṣṭhā directives 36–37, so without a niṣṭhā both orders pass this
filter. No conclusion about 35 or supplementary preferences is drawn.
Other structures keep their formation order. The separate sequence
records argument identity only. No ending changes, sandhi or later
internal grouping of the three-word construction are attempted.

Keys in Coordination are normalized IAST. The occurrence lexicon supplies
SLP1 segments, suffix history, ghi status, semantic data and, when
applicable, the separate whole-entry Devanagari citation of 2.1.72.
As in Certified.AttributeUsage, inflectional units are identified
through junctions. Its structural test only reads nominal status, so
the representative of a case row uses its first slot.

Sources and local interpretations follow the four imports, in particular
the discussion of 5 in Certified.Coordination, 31 and 37 in
Certified.CompoundLimits, and restrictive ca in Certified.AttestedLimits.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.71.htm
-/

namespace Panini.Whole.CompoundJoinOrder
open Batch Certified
open Certified.Coordination

structure Entry where
  key : String
  vedic : Bool := false
  denotation : AttestedLimits.Denotation := .other
  habitual : Bool := false
  continuous : Bool := false
  origin : AttestedLimits.Source := .idiom
  more : List (String × AttestedLimits.Source) := []

structure Analysis where
  ref : Nat := 0
  ground : Nat := 0
  unit : Nat := 0
  sense : String := ""
  possible : List Nat := []
  krt : Option String := none
  sounds : List Char := []
  entry : Option Entry := none

structure Input where
  pair : Pair
  info : Nat → Analysis := fun _ => {}
  source : Option Nat := none
  wholes : List Nat := []
  gender : B022.Gender := .neuter
  amount : Nat := 0
  remaining : Nat := 0
  measures : Option (Dimension × Nat) := none
  numeral : Option Word := none
  numerals : List Nat := []
  counts : List (Nat × Nat) := []
  indeclinables : List Nat := []
  useOfSecond : Denotation := .other
  meaning : Predication := .other
  usage : List AttributeUsage.Citation := []
  ca : Option B023.Ca := none
  target : Nat := 0
  links : List (Nat × Nat × B023.Vibhakti) := []
  prior : Record := []
  ghi : List Nat := []
  furtherPairs : List CompoundLimits.Keys := []

def part (x : Input) : Partition :=
  ⟨x.pair,x.source,x.wholes,x.gender,x.amount,x.remaining⟩

def duration (x : Input) : Measure :=
  ⟨x.pair,x.measures,x.numeral,x.numerals,x.counts⟩

def localTat (x : Input) (p : Plan) :=
  partStep portion .optional ⟨part x,p⟩ ||
  partStep equalPart .optional ⟨part x,p⟩ ||
  negateStep ⟨x.pair,p⟩ ||
  degreeStep ⟨⟨x.pair,x.meaning,(x.info x.pair.y.id).krt⟩,p⟩ ||
  partStep fractional .reversible ⟨part x,p⟩ ||
  attain ⟨x.pair,p⟩ || timeStep ⟨duration x,p⟩

def Single (x : Input) := ∃ i, x.source = some i ∧ x.wholes = [i]

def Ordinary (x : Input) :=
  let a := x.pair.x.key
  ((Single x ∧ (a = "pūrva" ∨ a = "apara" ∨ a = "adhara" ∨ a = "uttara")) ∨
   (Single x ∧ a = "ardha" ∧ x.gender = .neuter ∧
    ∃ i, 0 < i ∧ x.amount = i ∧ x.remaining = i) ∨
   a = "nañ" ∨
   (a = "īṣat" ∧ x.meaning = .quality ∧ ∀ k, (x.info x.pair.y.id).krt ≠ some k))

def Reversible (x : Input) :=
  let a := x.pair.x.key
  (Single x ∧ (a = "dvitīya" ∨ a = "tṛtīya" ∨ a = "caturtha" ∨
    a = "turya" ∨ a = "turīya")) ∨
  (x.pair.y.vibhakti = some .acc ∧ (a = "prāpta" ∨ a = "āpanna"))

def Duration (x : Input) (p : Plan) :=
  x.measures = some (.time,x.pair.y.id) ∧
    ((x.numeral = none ∧ Choice .tatpurusa x.pair.ids p) ∨
     ∃ n, x.numeral = some n ∧ NumberOfUnits (duration x) n ∧
       Choice .tatpurusa [n.id,x.pair.x.id,x.pair.y.id] p)

def LocalTat (x : Input) (p : Plan) :=
  Supported x.pair ∧ ((Ordinary x ∧ Choice .tatpurusa x.pair.ids p) ∨
    (Reversible x ∧ EitherOrder x.pair.x.id x.pair.y.id p) ∨ Duration x p)

theorem localTat_iff (x : Input) (p : Plan) : localTat x p = true ↔ LocalTat x p := by
  simp only [localTat, Bool.or_eq_true, exactPortion.iff_spec, exactHalf.iff_spec,
    exactFractions.iff_spec, exactAttainment.iff_spec, exactMeasure.iff_spec,
    exactNegative.iff_spec, exactDegree.iff_spec, regionSpec, halfSpec, fractionSpec,
    attainSpec, timeSpec, negativeSpec, degreeSpec, PartOf, part, duration, LocalTat,
    Ordinary, Reversible, Single, Duration, Pair.ids, and_assoc, or_and_right,
    and_or_left, or_assoc]

/-! ## Independent pair classifications -/

def slot : Option B023.Vibhakti → B018.Affix
  | none => .ting 0
  | some .nom => .sup 0
  | some .acc => .sup 3
  | some .ins => .sup 6
  | some .dat => .sup 9
  | some .abl => .sup 12
  | some .gen => .sup 15
  | some .loc => .sup 18

def reading (x : Input) (w : Word) : AttributeUsage.Reading :=
  let d := x.info w.id
  ⟨⟨⟨w.id,w.key,slot w.vibhakti⟩,d.unit,d.ref,d.ground,x.indeclinables.contains w.id⟩,
    d.sense,d.possible⟩

def attributes (x : Input) : AttributeUsage.Input :=
  ⟨reading x x.pair.x,reading x x.pair.y,x.usage⟩

def qualifier (x : Input) (p : Plan) :=
  let a := attributes x
  let u := a.modifier.term.word
  let v := a.head.term.word
  (p == .join .tatpurusa x.pair.ids && AttributeUsage.offers ⟨a,.joined .tatpurusa [u,v]⟩) ||
  (p == .separate x.pair.ids && AttributeUsage.offers ⟨a,.apart u v⟩)

def Attribute (x : Input) (p : Plan) :=
  let a := attributes x
  AttributeUsage.Linked a.modifier a.head ∧
    ((p = .join .tatpurusa x.pair.ids ∧
      AttributeUsage.Warrant a.modifier.key a.head.key x.usage true) ∨
     (p = .separate x.pair.ids ∧
      AttributeUsage.Warrant a.modifier.key a.head.key x.usage false))

theorem qualifier_iff (x : Input) (p : Plan) : qualifier x p = true ↔ Attribute x p := by
  simp [qualifier, AttributeUsage.exactAttribute.iff_spec, AttributeUsage.Prescription,
    Attribute, attributes, and_or_left, and_assoc, and_comm, and_left_comm]

def caPair (x : Input) (p : Plan) :=
  x.pair.x.id != x.pair.y.id &&
    coordinate ⟨⟨[x.pair.x,x.pair.y],x.ca⟩,p⟩

def CoordinationOf (x : Input) (p : Plan) :=
  x.pair.x.id ≠ x.pair.y.id ∧ (∃ c, x.pair.x.vibhakti = some c) ∧
  (∃ c, x.pair.y.vibhakti = some c) ∧
  (x.ca = some .itaretara ∨ x.ca = some .samahara) ∧ Choice .dvandva x.pair.ids p

theorem caPair_iff (x : Input) (p : Plan) : caPair x p = true ↔ CoordinationOf x p := by
  simp [caPair, exactCoordination.iff_spec, coordinateSpec, Many, Pair.ids, CoordinationOf,
    and_assoc]

def pairTat (x : Input) := Plan.join .tatpurusa x.pair.ids
def pairDvandva (x : Input) := Plan.join .dvandva x.pair.ids
def pairBahu (x : Input) := Plan.join .bahuvrihi x.pair.ids

def assigned (x : Input) : Record :=
  let t := if localTat x (pairTat x) || qualifier x (pairTat x)
    then [(OtherClass.tatpurusa,x.pair.ids)] else []
  let d := if caPair x (pairDvandva x) then [(OtherClass.dvandva,x.pair.ids)] else []
  t ++ d ++ x.prior

def Unassigned (x : Input) :=
  ¬LocalTat x (pairTat x) ∧ ¬Attribute x (pairTat x) ∧
    ¬CoordinationOf x (pairDvandva x) ∧ Residual x.prior x.pair.ids

theorem assigned_iff (x : Input) : Residual (assigned x) x.pair.ids ↔ Unassigned x := by
  rw [← unused_iff]
  simp [assigned,unused,Unassigned,← unused_iff,localTat_iff,qualifier_iff,caPair_iff,
    List.mem_ite_nil_right, and_assoc]

def external (x : Input) : CompoundLimits.Group :=
  ⟨[(x.pair.x,(x.info x.pair.x.id).ref),(x.pair.y,(x.info x.pair.y.id).ref)],
    x.target,x.links,[]⟩

def counted (x : Input) : Description Counted :=
  ⟨x.pair,[],⟨x.numerals,x.indeclinables,x.useOfSecond⟩⟩

def candidates (x : Input) : Inventory :=
  let possible := CompoundLimits.manyToOne ⟨external x,pairBahu x⟩ ||
    describe countable ⟨counted x,pairBahu x⟩
  ⟨if possible then [x.pair.ids] else [],assigned x⟩

def Counts (x : Input) :=
  Supported x.pair ∧ x.useOfSecond = .counted ∧ x.pair.y.id ∈ x.numerals ∧
    (x.pair.x.id ∈ x.indeclinables ∨ x.pair.x.key = "āsanna" ∨
     x.pair.x.key = "adūra" ∨ x.pair.x.key = "adhika" ∨ x.pair.x.id ∈ x.numerals)

def Eligible (x : Input) :=
  (CompoundLimits.Internal (external x) ∧ x.pair.x.id ≠ x.pair.y.id) ∨ Counts x

def bahu (x : Input) (p : Plan) :=
  residualRun ⟨candidates x,pairBahu x⟩ && issue .bahuvrihi x.pair.ids .optional p

theorem bahu_iff (x : Input) (p : Plan) :
    bahu x p = true ↔ Eligible x ∧ Unassigned x ∧ Choice .bahuvrihi x.pair.ids p := by
  have e : CompoundLimits.manyToOne ⟨external x,pairBahu x⟩ = true ↔
      CompoundLimits.Internal (external x) ∧ x.pair.x.id ≠ x.pair.y.id := by
    rw [CompoundLimits.exactExternal.iff_spec]
    simp [CompoundLimits.ManyToOne, CompoundLimits.Group.ids, external, pairBahu,
      Residual, Choice, Pair.ids]
  have c : describe countable ⟨counted x,pairBahu x⟩ = true ↔ Counts x := by
    rw [exactCounted.iff_spec]
    simp [countedSpec,Contextual,counted,Counts,Residual,Choice,pairBahu,and_assoc]
  unfold pairBahu at e c
  simp [bahu,exactResidual.iff_spec,residualSpec,candidates,optional_iff,
    List.mem_ite_nil_right, e,c,assigned_iff,Eligible,pairBahu,and_assoc]

/-! ## Further compounding is tested over the actual member list -/

def citation (i : Nat) (e : Entry) : AttestedLimits.Whole :=
  ⟨i,e.key,e.vedic,e.denotation,e.habitual,e.continuous,e.origin,e.more,
    ⟨i,e.key,.tatpurusa,false⟩⟩

def fixed (x : Input) (i : Nat) :=
  (x.info i).entry.any fun e => AttestedLimits.mayura (citation i e)

def Fixed (x : Input) (i : Nat) :=
  ∃ e, (x.info i).entry = some e ∧ AttestedLimits.LexicalSource (citation i e)

theorem fixed_iff (x : Input) (i : Nat) : fixed x i = true ↔ Fixed x i := by
  cases h : (x.info i).entry <;>
    simp [fixed, Fixed, h, AttestedLimits.exactMayura.iff_spec, AttestedLimits.mayuraSpec,
      citation]

def available (x : Input) : Plan → Bool
  | .join _ ids => ids.all (fun i => !fixed x i)
  | .separate _ => true
  | .exclude _ _ => false

def Available (x : Input) : Plan → Prop
  | .join _ ids => ∀ i ∈ ids, ¬ Fixed x i
  | .separate _ => True
  | .exclude _ _ => False

def form (x : Input) (p : Plan) :=
  available x p && (localTat x p || qualifier x p || caPair x p || bahu x p)

def Formed (x : Input) (p : Plan) :=
  Available x p ∧
    (LocalTat x p ∨ Attribute x p ∨ CoordinationOf x p ∨
     (Eligible x ∧ Unassigned x ∧ Choice .bahuvrihi x.pair.ids p))

theorem form_iff (x : Input) (p : Plan) : form x p = true ↔ Formed x p := by
  have h : available x p = true ↔ Available x p := by
    cases p <;> simp [available,Available,List.all_eq_true,Bool.eq_false_iff,ne_eq,fixed_iff]
  simp only [form, Bool.and_eq_true, Bool.or_eq_true, h, localTat_iff, qualifier_iff,
    caPair_iff, bahu_iff, Formed, or_assoc]

/-! ## Ordering the licensed pair -/

def member (x : Input) (w : Word) : Member :=
  ⟨w.id,(x.info w.id).sounds,w.vibhakti,(x.info w.id).krt⟩

def front (x : Input) (swap : Bool) := if swap then x.pair.y else x.pair.x
def back (x : Input) (swap : Bool) := if swap then x.pair.x else x.pair.y

def order (x : Input) (k : Class) (swap : Bool) : Coordination.Ordering :=
  {kind := k, members := [member x x.pair.x,member x x.pair.y], ghi := x.ghi
   proposed := [member x (front x swap),member x (back x swap)]}

def ordered (x : Input) (swap : Bool) := [(front x swap).id,(back x swap).id]

private theorem keeps (x : Input) (k : Class) (swap : Bool) :
    Preserves (order x k swap) := by
  refine ⟨⟨_,_,[],rfl⟩,?_⟩
  rw [← List.perm_iff_count]
  cases swap
  · exact .refl _
  · exact .swap _ _ _

private theorem starts (x : Input) (k : Class) (b : Bool) (P : Member → Prop) :
    First P (order x k b) ↔ P (member x (front x b)) := by
  rw [First, and_iff_right (keeps _ _ _)]
  simp [order]

def nistha (x : Input) (w : Word) :=
  (x.info w.id).krt = some "kta" ∨ (x.info w.id).krt = some "ktavatu"

def alternate (x : Input) (w v : Word) (b : Bool) : CompoundLimits.Participial :=
  ⟨.bahuvrihi,w,v,(x.info w.id).krt,x.furtherPairs,ordered x b⟩

def registered (x : Input) :=
  (x.pair.x.key,x.pair.y.key) ∈ CompoundLimits.ahitaEntries ∨
  (x.pair.y.key,x.pair.x.key) ∈ CompoundLimits.ahitaEntries ∨
  (x.pair.x.key,x.pair.y.key) ∈ x.furtherPairs ∨
  (x.pair.y.key,x.pair.x.key) ∈ x.furtherPairs

def bahuOrder (x : Input) (b : Bool) :=
  let test := fun s => participleFirst (order x .bahuvrihi s)
  if test false || test true then
    test b || CompoundLimits.flexible (alternate x x.pair.x x.pair.y b) ||
      CompoundLimits.flexible (alternate x x.pair.y x.pair.x b)
  else true

def BahuOrder (x : Input) (b : Bool) : Prop :=
  (nistha x x.pair.x ∨ nistha x x.pair.y) →
    nistha x (front x b) ∨ (x.pair.x.id ≠ x.pair.y.id ∧ registered x)

private theorem participle (x : Input) (b : Bool) :
    participleFirst (order x .bahuvrihi b) = true ↔ nistha x (front x b) := by
  rw [exactParticiple.iff_spec, participleSpec, starts, and_iff_right (show (order x .bahuvrihi b).kind = .bahuvrihi from rfl)]
  rfl

theorem bahuOrder_iff (x : Input) (b : Bool) : bahuOrder x b = true ↔ BahuOrder x b := by
  have a : CompoundLimits.flexible (alternate x x.pair.x x.pair.y b) = true ↔
      x.pair.x.id ≠ x.pair.y.id ∧ registered x ∧ nistha x x.pair.x := by
    have h : (ordered x b).Perm [x.pair.x.id,x.pair.y.id] := by
      cases b
      · exact .refl _
      · exact .swap _ _ _
    rw [CompoundLimits.exactFlexible.iff_spec]
    simp only [CompoundLimits.Flexible,alternate,CompoundLimits.Registered,h,
      registered,nistha,true_and,and_true]
  have d : CompoundLimits.flexible (alternate x x.pair.y x.pair.x b) = true ↔
      x.pair.x.id ≠ x.pair.y.id ∧ registered x ∧ nistha x x.pair.y := by
    have h : (ordered x b).Perm [x.pair.y.id,x.pair.x.id] := by
      cases b
      · exact .swap _ _ _
      · exact .refl _
    rw [CompoundLimits.exactFlexible.iff_spec]
    simp only [CompoundLimits.Flexible,alternate,CompoundLimits.Registered,h,
      registered,nistha,true_and,and_true,ne_comm,or_comm,or_left_comm,or_assoc]
  have c : (participleFirst (order x .bahuvrihi false) ||
      participleFirst (order x .bahuvrihi true)) = true ↔
      nistha x x.pair.x ∨ nistha x x.pair.y := by
    rw [Bool.or_eq_true,participle,participle]
    rfl
  unfold bahuOrder BahuOrder
  dsimp only
  split
  · next h =>
    have yes := c.mp h
    rw [imp_iff_right yes]
    simp only [Bool.or_eq_true,participle,a,d,or_assoc,← and_or_left,yes,and_true]
  · next h => simp [mt c.mpr h]

/-! In coordination the existence of a lexical arrangement is tested
over both orientations before considering the requested orientation. -/

def exception31 (x : Input) (b : Bool) :=
  CompoundLimits.rajadanta ⟨x.pair.x,x.pair.y,.coordinate,ordered x b⟩

def Listed (x : Input) (b : Bool) :=
  CompoundLimits.Rajadanta ⟨x.pair.x,x.pair.y,.coordinate,ordered x b⟩

def dvandvaOrder (x : Input) (b : Bool) :=
  if exception31 x false || exception31 x true then exception31 x b
  else orderedDvandva (order x .dvandva b)

def Prefer (applies first fallback : Prop) :=
  (applies ∧ first) ∨ (¬applies ∧ fallback)

def Default (o : Coordination.Ordering) :=
  Prefer (∃ m ∈ o.members, Least o.members m) (shortSpec o)
    (Prefer (∃ m ∈ o.members, VowelA m) (acASpec o)
      (Prefer (∃ m ∈ o.members, m.id ∈ o.ghi) (ghiSpec o)
        (o.kind = .dvandva ∧ Preserves o)))

def DvandvaOrder (x : Input) (b : Bool) :=
  Listed x b ∨ (¬(Listed x false ∨ Listed x true) ∧ Default (order x .dvandva b))

private theorem ordinary_iff (o : Coordination.Ordering) :
    orderedDvandva o = true ↔ Default o := by
  unfold orderedDvandva Default
  split
  · next e =>
    simp only [List.any_eq_true,shortest_iff] at e
    simp [Prefer,e,exactFewest.iff_spec]
  · next e =>
    simp only [List.any_eq_true,shortest_iff] at e
    split
    · next h =>
      simp only [List.any_eq_true,acA_iff] at h
      simp [Prefer,e,h,exactAcA.iff_spec]
    · next h =>
      simp only [List.any_eq_true,acA_iff] at h
      split
      · next g =>
        simp only [List.any_eq_true,List.contains_iff_mem] at g
        simp [Prefer,e,h,g,exactGhi.iff_spec]
      · next g =>
        simp only [List.any_eq_true,List.contains_iff_mem] at g
        simp [Prefer,e,h,g,permutation_iff]

theorem dvandvaOrder_iff (x : Input) (b : Bool) :
    dvandvaOrder x b = true ↔ DvandvaOrder x b := by
  have h (s : Bool) : exception31 x s = true ↔ Listed x s := CompoundLimits.exactRajadanta.iff_spec _
  unfold dvandvaOrder DvandvaOrder
  split
  · next e =>
    rw [Bool.or_eq_true,h,h] at e
    simp [e,h]
  · next e =>
    rw [Bool.or_eq_true,h,h] at e
    have h' : ¬ Listed x b := fun p => e (by cases b <;> simp [p])
    simp [e,h',ordinary_iff]

/-! ## Realization of one structural plan

The attribution branch supplies the modifier and shared denotation.
Reversal cannot be obtained merely by finding a lexical key in the
kaḍāra list. In particular, other tatpuruṣas have no such option. -/

def kadaraPair (x : Input) : QualityOrder :=
  ⟨.karmadharaya,x.pair.x,x.pair.y,ordered x true⟩

def orderOK (x : Input) (p : Plan) (b : Bool) : Bool :=
  match p with
  | .join .tatpurusa _ => !b || (qualifier x p && exchange (kadaraPair x))
  | .join .dvandva _ => dvandvaOrder x b
  | .join .bahuvrihi _ => bahuOrder x b
  | _ => !b

def AllowedOrder (x : Input) (p : Plan) (b : Bool) : Prop :=
  match p with
  | .join .tatpurusa _ => b = false ∨ (Attribute x p ∧ x.pair.x.key ∈ kadara)
  | .join .dvandva _ => DvandvaOrder x b
  | .join .bahuvrihi _ => BahuOrder x b
  | _ => b = false

private theorem orderOK_iff (x : Input) (p : Plan) (b : Bool) :
    orderOK x p b = true ↔ AllowedOrder x p b := by
  have h : exchange (kadaraPair x) = true ↔ x.pair.x.key ∈ kadara := by
    rw [exactKadara.iff_spec]
    simp [kadaraPair,exchangeSpec,kadara,twoOrders,ordered,front,back]
  match p with
  | .join .tatpurusa _ => simp [orderOK,AllowedOrder,qualifier_iff,h]
  | .join .dvandva _ => exact dvandvaOrder_iff x b
  | .join .bahuvrihi _ => exact bahuOrder_iff x b
  | .join .avyayibhava _ | .separate _ | .exclude _ _ => simp [orderOK,AllowedOrder]

def members : Plan → List Nat
  | .join _ ids | .separate ids | .exclude _ ids => ids

def orders (x : Input) (p : Plan) : List (List Nat) :=
  if form x p then
    ([false,true].filter (orderOK x p)).map fun b =>
      if b then (members p).reverse else members p
  else []

def Realized (x : Input) (p : Plan) (ids : List Nat) :=
  Formed x p ∧ ((ids = members p ∧ AllowedOrder x p false) ∨
    (ids = (members p).reverse ∧ AllowedOrder x p true))

-- connects: Panini.Certified.AttestedLimits | Panini.Certified.Coordination | orders_iff | Test whole-entry closure on the licensed sequence, including a numeral added to the two-word time analysis.
-- connects: Panini.Certified.Coordination | Panini.Certified.CompoundLimits | orders_iff | Determine residual eligibility from other grants for this pair, then apply participle and lexical ordering alternatives to the surviving class.
-- connects: Panini.Certified.AttributeUsage | Panini.Certified.Coordination | orders_iff | Usage must support the joined modifier construction before kaḍāra can reverse its order.
theorem orders_iff (x : Input) (p : Plan) (ids : List Nat) :
    ids ∈ orders x p ↔ Realized x p ids := by
  simp only [orders,List.mem_ite_nil_right,form_iff,List.mem_map,List.mem_filter,
    List.mem_cons,List.not_mem_nil,or_false,orderOK_iff,Realized]
  apply and_congr_right'
  constructor
  · rintro ⟨b,⟨(rfl|rfl),h⟩,rfl⟩
    · exact .inl ⟨rfl,h⟩
    · exact .inr ⟨rfl,h⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact ⟨false,⟨.inl rfl,h⟩,rfl⟩
    · exact ⟨true,⟨.inr rfl,h⟩,rfl⟩

/-- Recover the positive source and absence of competing labels from
any output, including a reversed one, before attributing an order. -/
theorem recover_bahu (x : Input) (ids : List Nat) (h : ids ∈ orders x (pairBahu x)) :
    Eligible x ∧ Unassigned x := by
  have h' := ((orders_iff _ _ _).mp h).1.2
  simp [LocalTat, Duration, Attribute, CoordinationOf, Choice, EitherOrder, pairBahu] at h'
  exact h'

/-- No alternative arrangement can conceal a closed member. -/
theorem no_embedding (x : Input) (k : Class) (ids : List Nat) (i : Nat)
    (hi : i ∈ ids) (hf : Fixed x i) : orders x (.join k ids) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro ys h
  exact ((orders_iff _ _ _).mp h).1.1 i hi hf

/-- Ordering preserves the entire inventory of occurrences, also
when a three-word duration is accepted. -/
theorem preserves (x : Input) (p : Plan) (ids : List Nat) (h : ids ∈ orders x p) :
    ids.Perm (members p) := by
  rcases ((orders_iff _ _ _).mp h).2 with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact .refl _
  · exact List.reverse_perm _

/-- A three-member measure alone cannot preempt the residual pair. -/
theorem distinct_scope (x : Input) (n : Word) (h : x.numeral = some n) :
    ¬Duration x (pairTat x) := by
  simp [Duration, h, Choice, pairTat, Pair.ids]

theorem preempt (x : Input) (h : LocalTat x (pairTat x) ∨ Attribute x (pairTat x) ∨
    CoordinationOf x (pairDvandva x)) : orders x (pairBahu x) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro ids hi
  have hu := (recover_bahu x ids hi).2
  exact h.elim hu.1 (fun e => e.elim hu.2.1 hu.2.2.1)

/-! ## Checks

The lexical contrasts use the witnesses and lists in the imported
certificates. Comparison sets, additional usages, external links and
changes to competing analyses below are controlled test data.
-/

private def words (a b : String) (c : B023.Vibhakti := .nom) : Pair :=
  ⟨⟨1,a,some .nom⟩,⟨2,b,some c⟩,[(1,2)]⟩

private def region : Input :=
  {pair := words "pūrva" "kāya" .gen, source := some 7, wholes := [7]}

private def fraction : Input := {region with pair := words "turīya" "bhikṣā" .gen}
private def attained : Input := {pair := words "āpanna" "jīvikā" .acc}

example :
    orders region (.join .tatpurusa [1,2]) = [[1,2]] ∧
    orders region (.join .tatpurusa [2,1]) = [] ∧
    orders fraction (.join .tatpurusa [1,2]) = [[1,2]] ∧
    orders fraction (.join .tatpurusa [2,1]) = [[2,1]] ∧
    orders fraction (.separate [1,2]) = [[1,2]] ∧
    orders {fraction with wholes := [7,8]} (.join .tatpurusa [2,1]) = [] ∧
    orders attained (.join .tatpurusa [2,1]) = [[2,1]] ∧
    orders {attained with pair := words "āpanna" "jīvikā" .gen} (.join .tatpurusa [2,1]) = [] :=
  by decide +kernel

private def measured : Input :=
  {pair := {words "ahan" "jāta" with dependencies := [(3,1),(1,2)]}
   measures := some (.time,2), numeral := some ⟨3,"dvi",some .nom⟩
   numerals := [3], counts := [(3,1)]}

example :
    orders measured (.join .tatpurusa [3,1,2]) = [[3,1,2]] ∧
    orders measured (.join .tatpurusa [1,2]) = [] ∧
    orders measured (.separate [3,1,2]) = [[3,1,2]] ∧
    orders {measured with counts := [(3,2)]} (.join .tatpurusa [3,1,2]) = [] :=
  by decide +kernel

private def number : Input :=
  {pair := words "adhika" "viṃśati", useOfSecond := .counted, numerals := [2]}

example :
    orders number (.separate [1,2]) = [[1,2]] ∧
    orders {number with useOfSecond := .abstractNumber} (pairBahu number) = [] ∧
    orders {number with prior := [(.tatpurusa,[2,1])]} (pairBahu number) = [[1,2],[2,1]] ∧
    orders {number with prior := [(.tatpurusa,[1,2])]} (pairBahu number) = [] ∧
    orders {number with ca := some .samahara} (pairBahu number) = [] := by decide +kernel

private def description (x y : String) (i : Nat) : Input :=
  {pair := words x y, target := 6, links := [(5,6,.gen)]
   info := fun n => {ref := 5, krt := if n = i then some "kta" else none}}

example :
    orders (description "kṛta" "kaṭa" 1) (.join .bahuvrihi [1,2]) = [[1,2]] ∧
    orders (description "kaṭa" "kṛta" 2) (.join .bahuvrihi [1,2]) = [[2,1]] ∧
    orders (description "ghṛta" "pīta" 2) (.join .bahuvrihi [1,2]) = [[1,2],[2,1]] ∧
    orders {description "kṛta" "kaṭa" 1 with links := []} (.join .bahuvrihi [1,2]) = [] :=
  by decide +kernel

private def degree : Input :=
  {pair := words "īṣat" "piṅgala", meaning := .quality}

example :
    orders degree (pairTat degree) = [[1,2]] ∧
    orders {degree with info := fun _ => {krt := some "kta"}} (pairTat degree) = [] :=
  by decide +kernel

private def implements : Input :=
  {pair := words "musala" "ulūkhala", ca := some .itaretara
   info := fun n => {sounds := if n = 1 then "musala".toList else "ulUKala".toList}}

example :
    orderedDvandva (order implements .dvandva false) = true ∧
    orders implements (pairDvandva implements) = [[2,1]] ∧
    orders {implements with ca := some .anvacaya} (pairDvandva implements) = [] ∧
    orders {implements with
      pair := words "śabda" "artha",
      info := fun n => {sounds := if n = 1 then "Sabda".toList else "arTa".toList}}
      (pairDvandva implements) = [[1,2],[2,1]] := by decide +kernel

private def modified (a b : String) (e : Option Entry) : Input :=
  {pair := words a b
   info := fun n =>
     {ground := n, possible := [0,n], entry := if n = 2 then e else none}
   usage := [[[ (a,""),(b,"") ]], [[(a,"")],[(b,"")]]]}

example :
    orders (modified "piṅgala" "go" none) (.join .tatpurusa [1,2]) = [[1,2],[2,1]] ∧
    orders (modified "parama" "go" none) (.join .tatpurusa [1,2]) = [[1,2]] ∧
    orders {modified "piṅgala" "go" none with usage := []} (.join .tatpurusa [1,2]) = [] :=
  by decide +kernel

private def peacock := modified "parama" "mayūravyaṃsaka" (some {key := "मयूरव्यंसकः"})

example :
    qualifier peacock (pairTat peacock) = true ∧
    orders peacock (pairTat peacock) = [] ∧
    orders peacock (.separate [1,2]) = [[1,2]] := by decide +kernel

end Panini.Whole.CompoundJoinOrder
