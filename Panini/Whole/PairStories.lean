import Panini.Whole.Aka
import Panini.Whole.Internal
import Panini.Whole.UniqueRow

/-!
# Three word pairs and five supplied readings

Use the genitive relation of caura to putra, with and without an
invective reading. Compare two agent nouns. Pūjaka belongs to the
lexical restoration. Pācaka is tested with ordinary and livelihood
uses. These are supplied lexical analyses, prior to any head derivation.
All three second members begin with an unaspirated p.
-/

namespace Panini.Whole.Pairs
open Batch Certified Coordination
open Internal (Mode)
open B063 (Count)

inductive Story where
  | son | insult | worship | cooking | trade
  deriving Repr, DecidableEq

def left : Story → String
  | .son | .insult => "caura"
  | .worship => "deva"
  | .cooking | .trade => "odana"

def right : Story → String
  | .son | .insult => "putra"
  | .worship => "pūjaka"
  | .cooking | .trade => "pācaka"

def sounds : Story → MemberOrder.Pair
  | .son | .insult => ⟨"cOra","putra",none⟩
  | .worship => ⟨"deva","pUjaka",some "aka"⟩
  | .cooking | .trade => ⟨"odana","pAcaka",some "aka"⟩

def patient (z : Story) (k : Nat) : Aka.Input :=
  {event := 7,actor := 1,patient := 2,referent := 1,
   root := if z = .worship then "pūj" else "pac",stem := right z,
   noun := .ordinary (left z) (if z = .worship then .masc else .neuter),
   count := k,reading := .agent,use := if z = .trade then .livelihood else .other}

def kin (z : Story) := z == .son || z == .insult

def alternatives (z : Story) (k : Nat) (n : Count) :=
  if kin z then
    if Nominal.acceptsNumber .gen k n then Residual.routes Residual.family (left z) (right z) n
    else []
  else Aka.run (patient z k) n

def expansion (z : Story) (n m : Count) : Internal.Expansion :=
  {sounds := sounds z,number := m,head := .masc
   left := if z = .cooking ∨ z = .trade then .neuter else .masc
   site := ⟨left z,right z,n,.other,if kin z then .kin else .other,z == .insult⟩}

def modes (z : Story) (k : Nat) (n m : Count) :=
  Internal.run (expansion z n m) (alternatives z k n)

def table : Story → List Mode
  | .son | .worship => [.free,.bare]
  | .insult => [.free,.bare,.kept]
  | .cooking => [.free]
  | .trade => [.bare]

theorem correct (z : Story) (n m : Count) : Internal.Valid (expansion z n m) := by
  refine ⟨?_,?_⟩
  · cases z <;> exact ⟨rfl,rfl⟩
  · simp [Residual.Intrinsic,expansion]

theorem available (z : Story) (k : Nat) (n : Count) :
    Aka.Available (patient z k) n ↔ Nominal.Numbered k n := by
  have a : (patient z k).noun.Available := by
    cases z
    all_goals exact ⟨_,(Nominal.parse_iff ..).mp rfl⟩
  have h : Aka.Live (patient z k) ∧ (patient z k).domain ≠ .future := by
    simp [Aka.Live,CaseAssignment.Unexpressed,patient]
  rw [Aka.Available,and_iff_right a,and_iff_left h]
  rfl

theorem clear (z : Story) (k : Nat) : Aka.Clear (patient z k) := by
  simp [Aka.Clear,Aka.Rival,patient]

theorem free (z : Story) (k : Nat) (n : Count) :
    .separate [0,1] ∈ alternatives z k n ↔ Nominal.Numbered k n ∧ z ≠ .trade := by
  unfold alternatives
  split
  · next h =>
    have t : z ≠ .trade := by rintro rfl; contradiction
    split <;> simp_all [Nominal.number_iff,Residual.routes_iff,Residual.example_edge]
  · rw [Aka.free_iff,available,and_iff_right (clear ..)]
    cases z <;> simp [Aka.Mandated,patient]

theorem compound (z : Story) (k : Nat) (n : Count) :
    .join .tatpurusa [0,1] ∈ alternatives z k n ↔ Nominal.Numbered k n ∧ z ≠ .cooking := by
  unfold alternatives
  split
  · next h =>
    have t : z ≠ .cooking := by rintro rfl; contradiction
    split <;> simp_all [Nominal.number_iff,Residual.routes_iff,Residual.example_edge]
  · next h =>
    rw [Aka.compound_iff,available,and_iff_right (clear ..)]
    cases z <;> simp_all [kin,Aka.Mandated,Aka.Ordinary,patient,CompoundLimits.Listed,right]


theorem effect (z : Story) (n m : Count) (r : Mode) :
    Internal.Effect (expansion z n m) r ↔ (r = .kept → z = .insult) := by
  cases r <;> cases z <;>
    simp [Internal.Effect,expansion,Retention.Keep,Retention.Drop,Retention.Related,
      WordJoins.Relation,right]

-- connects: Panini.Whole.Internal | Panini.Whole.Aka | modes_iff | Compare empty, optional, mandatory and retaining genitive routes on five readings using the actual raw dependent count.
theorem modes_iff (z : Story) (k : Nat) (n m : Count) (r : Mode) :
    r ∈ modes z k n m ↔ Nominal.Numbered k n ∧ r ∈ table z := by
  rw [modes,Internal.modes,and_iff_right (correct ..),effect]
  cases r <;> simp only [Mode.plan,free,compound] <;> cases z <;> simp [table]

theorem bound (z : Story) (k : Nat) (n m : Count) :
    (modes z k n m).Nodup ∧ (modes z k n m).length ≤ 3 := by
  refine ⟨Internal.nodup ..,?_⟩
  unfold modes Internal.run
  split
  · exact List.length_filter_le ..
  · decide

end Panini.Whole.Pairs
