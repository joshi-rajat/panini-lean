import Panini.Whole.Instigation

/-!
# Recovery of both nominal forms, including the assigned role

Project away the two records only after checking their common event.
For the alternative in 1.4.53 a final word of the second noun suffices
to tell which choice was made in this representation.
-/

namespace Panini.Whole.Instigation
open Batch Designation
open Certified.CaseAssignment (Role)
open B063 (Count)

theorem number_of {I : Type} {d : Designator I} {s : Bool} {x : Input I}
    {r : Role} {w : String} (h : Gives d s x r w) : ∃ n, Nominal.Numbered x.count n := by
  obtain ⟨y,t,v⟩ := h
  have pre := (Designation.full _ _ _ _ _ _ _).mp v
  exact (Alternating.has_number _).mp pre.1.2

theorem recover (s : Bool) (p : Pair) (r : Role) (u v : String) :
    Realizes s p r u v ↔ Relates p.event ∧ Causee.Offered p.event.base r ∧
      (∃ n, Nominal.Numbered p.firstCount n ∧ (p.first,.nom,n) ∈ Unknown.identify u) ∧
      (∃ n, Nominal.Numbered p.secondCount n ∧
        (p.second,Arguments.row r,n) ∈ Unknown.identify v) := by
  constructor
  · intro h
    obtain ⟨f,g⟩ := (pair _ _ _ _ _).mp h
    obtain ⟨n,a⟩ := number_of f
    obtain ⟨m,b⟩ := number_of g
    obtain ⟨i,t,w,z⟩ := (finished s p r u v n m a b).mp h
    exact ⟨i,t,⟨n,a,w⟩,m,b,z⟩
  · rintro ⟨i,t,⟨n,a,w⟩,m,b,z⟩
    exact (finished s p r u v n m a b).mpr ⟨i,t,w,z⟩

-- connects: Panini.Whole.Instigation | Panini.Whole.Parallel | outputs | Characterize both spellings at once for arbitrary cardinalities, projecting away the role names only at the very end.
theorem outputs (s : Bool) (p : Pair) (u v : String) :
    (u,v) ∈ (deriveBoth s).outputs p ↔ Relates p.event ∧
      (∃ n, Nominal.Numbered p.firstCount n ∧ (p.first,.nom,n) ∈ Unknown.identify u) ∧
      ∃ r, Causee.Offered p.event.base r ∧ ∃ n, Nominal.Numbered p.secondCount n ∧
        (p.second,Arguments.row r,n) ∈ Unknown.identify v := by
  constructor
  · intro h
    obtain ⟨⟨⟨⟨a,x⟩,r,y⟩,⟨u,v⟩⟩,j,e⟩ := List.mem_map.mp h
    have k := (Pass.paired _ _ _ _ _ _ _ _ _).mp j
    have f := (Designation.full _ _ _ _ _ _ _).mp k.1
    have ha : a = .agent := f.2.1.2.2
    subst a
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨b,d,m,n⟩ := (recover s p r _ _).mp ⟨x,y,j⟩
    exact ⟨b,m,r,d,n⟩
  · rintro ⟨b,m,r,d,n⟩
    obtain ⟨x,y,j⟩ := (recover s p r u v).mpr ⟨b,d,m,n⟩
    exact List.mem_map.mpr ⟨_,j,rfl⟩

theorem role_unique (s t : Bool) (p q : Pair) (r r' : Role) (u u' v : String)
    (h : Realizes s p r u v) (k : Realizes t q r' u' v) : r = r' := by
  obtain ⟨_,a,_,_,_,m⟩ := (recover _ _ _ _ _).mp h
  obtain ⟨_,b,_,_,_,n⟩ := (recover _ _ _ _ _).mp k
  have two {x : Causee.InputData} {z : Role} (u : Causee.Offered x z) :
      z = .agent ∨ z = .object := by
    rcases u.2 with ⟨_,e|e⟩|⟨_,_,e⟩ <;> simp [e]
  rcases two a with rfl|rfl <;> rcases two b with rfl|rfl
  · rfl
  · exact (CaseSets.separates ⟨_,_,n⟩ ⟨_,_,m⟩).elim
  · exact (CaseSets.separates ⟨_,_,m⟩ ⟨_,_,n⟩).elim
  · rfl

def trial (who : Nat) : Pair :=
  let a : Causee.InputData :=
    {token := 9,prior := ⟨[1,2],[],[],[]⟩,person := 1,root := .kr,themes := [.other]}
  ⟨⟨a,3,[(3,.action 9),(1,.action 9)],[(3,who)]⟩,
    .ordinary "deva" .masc,1,.ordinary "rāma" .masc,1⟩

theorem controls :
    let words := (deriveBoth false).outputs
    words (trial 1) = [("devaḥ","rāmeṇa"),("devaḥ","rāmam")] ∧
    Certified.Designations.instigate (prompt (trial 2).event) = true ∧
    words (trial 2) = [] ∧ words {(trial 1) with firstCount := 0} = [] ∧
    words {(trial 1) with secondCount := 0} = [] := by decide +kernel

end Panini.Whole.Instigation
