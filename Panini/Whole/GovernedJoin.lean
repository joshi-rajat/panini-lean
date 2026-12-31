import Panini.Whole.GenitiveJoin
import Panini.Whole.Coarguments

/-!
# From actual kṛt dependents to structural alternatives

A slot's predicate must be the intended governor. The same list of
unexpressed coarguments that determined case supplies the competition
test. Only an ordinary object grant can be the 2.3.66 input to 2.2.14.

A label refines the case analysis for the compound rules. For kta we
cover the three present readings of 2.2.12 and the three site readings
of 2.2.13. An unclassified present kta cannot use this adapter. Occurrence
numbers for members are separate from semantic referent numbers.
-/

namespace Panini.Whole.GovernedJoin
open Batch Certified Coordination CompoundLimits GenitiveJoin
open CaseAssignment (Slot)
open Dependent (Facts Group focus Independent Together)
open B063 (Count)

structure Label where
  predicate : Nat
  head : String
  referent : Nat
  occurrence : Nat
  origin : Kta := .other
  meaning : Denotes := .other
  sense : HeadSense := .other
  use : Use := .other

def form (d : Facts) (l : Label) : Formation :=
  match d.g.head.affix with
  | .kta => .kta l.origin
  | .satr => .satr
  | .other => if d.extra = .aka then .aka l.meaning else .other
  | _ => .other

def restored (d : Facts) :=
  d.g.head.affix == .kta && (d.source == .present || d.locus)

def supported (d : Facts) (l : Label) :=
  if d.g.head.affix = .kta then
    (d.source == .present) == [Kta.presentMati,.presentKnowledge,.presentHonour].contains l.origin &&
    d.locus == [Kta.siteOfIntransitive,.siteOfMotion,.siteOfConsumption].contains l.origin
  else l.origin == .other

def Matches (d : Facts) (l : Label) :=
  (d.g.head.affix = .kta →
    ((d.source = .present ↔ l.origin = .presentMati ∨ l.origin = .presentKnowledge ∨
       l.origin = .presentHonour) ∧
     (d.locus = true ↔ l.origin = .siteOfIntransitive ∨ l.origin = .siteOfMotion ∨
       l.origin = .siteOfConsumption))) ∧
  (d.g.head.affix ≠ .kta → l.origin = .other)

theorem supported_iff (d : Facts) (l : Label) : supported d l = true ↔ Matches d l := by
  by_cases h : d.g.head.affix = .kta
  · simp only [supported,h,if_true,Bool.and_eq_true,beq_iff_eq,Matches]
    conv => lhs; arg 1; rw [Bool.eq_iff_iff]
    conv => lhs; arg 2; rw [Bool.eq_iff_iff]
    simp
  · simp [supported,Matches,h]

def role (d : Facts) : Relation :=
  match d.g.argument.target.role with
  | .agent => .agent
  | .object =>
    if !restored d && CaseOptions.opposed d.g then .objectWithBothRoles else .object
  | _ => .other

def query (d : Facts) (l : Label) (id : Nat) (stem : String) : Gen :=
  {pair := ⟨⟨id,stem,some .gen⟩,⟨l.occurrence,l.head,some .nom⟩,[(id,l.occurrence)]⟩
   dependentRef := d.g.argument.target.nominal, headRef := l.referent
   formation := form d l, relation := role d, sense := l.sense, use := l.use
   indeclinables := if d.g.head.indeclinable then [l.occurrence] else []}

theorem source (d : Facts) (l : Label) (id : Nat) (w : String) :
    Source (query d l id w) ↔ id ≠ l.occurrence := by
  simp [Source,Supported,query]

theorem opposed_iff (d : Facts) : CaseOptions.opposed d.g = true ↔ CaseOptions.Opposed d.g := by
  simp [CaseOptions.opposed,CaseOptions.Opposed,CaseAssignment.exactScope.iff_spec,and_assoc]

theorem independent_iff (g : Dependent.Group) (t : Slot) :
    restored (focus g t) = true ↔ Independent g := by
  simp [restored,Independent,focus]

theorem present_or_site {g : Dependent.Group} {t : Slot} {l : Label} (m : Matches (focus g t) l)
    (h : Independent g) (id : Nat) (w : String) :
    Present (query (focus g t) l id w) ∨ Place (query (focus g t) l id w) := by
  have e := m.1 h.1
  simp only [Present,Place,query,form,focus,h.1,Formation.kta.injEq]
  exact h.2.imp e.1.mp e.2.mp


theorem ordinary_object {g : Dependent.Group} {a o : Slot} (h : Together g a o)
    (k : ¬Independent g) : role (focus g o) = .objectWithBothRoles := by
  have f : (focus g o).g.argument.target.role = .object := h.2.1.2.1
  have b : CaseOptions.opposed (focus g o).g = true :=
    (opposed_iff _).mpr (Dependent.opposed h).2
  have t : restored (focus g o) = false := Bool.eq_false_iff.mpr (mt (independent_iff _ _).mp k)
  simp [role,f,b,t]

theorem ordinary_bar {g : Dependent.Group} {a o : Slot} (h : Together g a o)
    (k : ¬Independent g) (l : Label) (id : Nat) (w : String) :
    Barred (query (focus g o) l id w) :=
  .inr (.inr (.inr (.inr (.inl (ordinary_object h k)))))

theorem independent_bar {g : Dependent.Group} {t : Slot} {l : Label}
    (m : Matches (focus g t) l) (h : Independent g) (id : Nat) (w : String) :
    Barred (query (focus g t) l id w) := by
  rcases present_or_site m h id w with p|p
  · exact .inr (.inr (.inl p))
  · exact .inr (.inr (.inr (.inl p)))

theorem coargument_bar {g : Dependent.Group} {a o t : Slot} {l : Label}
    (h : Together g a o) (side : t = a ∨ t = o)
    (m : Matches (focus g t) l) (e : Dependent.Genitive (focus g t))
    (id : Nat) (w : String) : Barred (query (focus g t) l id w) := by
  by_cases k : Independent g
  · exact independent_bar m k id w
  rcases side with rfl|rfl
  · exact (k ((Dependent.agent h).mp e)).elim
  · exact ordinary_bar h k l id w

structure Input where
  group : Dependent.Group
  slot : Slot
  label : Label
  id : Nat
  entry : Nouns.Entry
  count : Nat

def Input.facts (x : Input) := focus x.group x.slot
def Input.interpretation (x : Input) := query x.facts x.label x.id x.entry.stem
def Input.context (x : Input) : Nouns.Context Facts := ⟨x.facts,x.entry,x.count⟩

def Fits (x : Input) :=
  x.slot ∈ x.group.slots ∧ x.slot.predicate = x.label.predicate ∧
  Matches x.facts x.label ∧ x.id ≠ x.label.occurrence

def fits (x : Input) :=
  x.group.slots.contains x.slot && x.slot.predicate == x.label.predicate &&
  supported x.facts x.label && x.id != x.label.occurrence

theorem fits_iff (x : Input) : fits x = true ↔ Fits x := by
  simp [fits,Fits,supported_iff,and_assoc]

def Declined (x : Input) (n : Count) :=
  x.entry.Available ∧ Nominal.Numbered x.count n ∧ Dependent.Genitive x.facts

def rows (x : Input) (n : Count) :=
  if fits x &&
     (Nouns.queries Dependent.test.plan x.context).any (fun r => r.1 == (.gen,n))
  then plans x.interpretation else []

theorem selected (x : Input) (n : Count) :
    (Nouns.queries Dependent.test.plan x.context).any (fun r => r.1 == (.gen,n)) = true ↔
      Declined x n := by
  simp only [List.any_eq_true,Prod.exists,beq_iff_eq,Nouns.selected,Nouns.Eligible,
    exists_eq_right,exists_eq_right',exists_eq_left,exists_eq_left']
  simp [Input.context,Declined,Dependent.row_iff,Dependent.genitive_iff]

-- connects: Panini.Whole.GenitiveJoin | Panini.Whole.Coarguments | rows_iff | A supported genitive and its surviving structural alternatives are computed for the very same slot, head, noun and number.
theorem rows_iff (x : Input) (n : Count) (p : Plan) :
    p ∈ rows x n ↔ Fits x ∧ Declined x n ∧ Allows x.interpretation p := by
  unfold rows
  split
  · next h =>
    rw [Bool.and_eq_true,fits_iff,selected] at h
    simp [h.1,h.2,plans_iff]
  · next h =>
    rw [Bool.and_eq_true,fits_iff,selected] at h
    simp [← and_assoc,h]

theorem progress (x : Input) (n : Count) :
    rows x n ≠ [] ↔ Fits x ∧ Declined x n := by
  unfold rows
  split
  · next h =>
    rw [Bool.and_eq_true,fits_iff,selected] at h
    exact iff_of_true ((productive _).mpr ((source ..).mpr h.1.2.2.2)) h
  · next h =>
    rw [Bool.and_eq_true,fits_iff,selected] at h
    simp [h]

theorem coarguments (x : Input) (n : Count) {a o : Slot} (h : Together x.group a o)
    (side : x.slot = a ∨ x.slot = o) (p : Plan) :
    p ∈ rows x n ↔ Fits x ∧ Declined x n ∧ p = phrase x.interpretation := by
  rw [rows_iff]
  refine and_congr_right fun f => and_congr_right fun d => ?_
  have s : Source x.interpretation := (source ..).mpr f.2.2.2
  have b : Barred x.interpretation := coargument_bar h side f.2.2.1 d.2.2 _ _
  simp [Allows,s,b]

end Panini.Whole.GovernedJoin
