import Panini.Whole.Lexical
import Panini.Certified.Relations

/-!
# From a semantic role decision to the word

The input supplies an analyzed event and its participants, plus records
of relations already expressed elsewhere. A designator offers zero, one
or multiple alternative roles. Only after the choice do we ask whether
that particular event, participant and role has already been expressed.
This stage models a single outstanding relation per reading. Two names
held simultaneously require a separate account.
-/

namespace Panini.Whole.Designation
open Batch Grammar Nouns Cases
open Certified.CaseAssignment (Role Slot Argument Expression Unexpressed)
open B063 (Case Count)

structure Designator (I : Type) where
  event : I → Nat
  participant : I → Nat
  proposes : I → Role → Bool
  grants : I → Role → Prop
  correct : ∀ i r, proposes i r = true ↔ grants i r

structure Input (I : Type) where
  facts : I
  marks : List Expression
  entry : Entry
  count : Nat

variable {I : Type} (d : Designator I)

def roles : List Role := [.agent,.object,.instrument,.recipient,.source,.locus]

def arg (x : Input I) (r : Role) : Argument :=
  ⟨⟨d.event x.facts,d.participant x.facts,r⟩,x.marks⟩

def context (x : Input I) (r : Role) : Context Argument :=
  ⟨arg d x r,x.entry,x.count⟩

def ready (x : Input I) := x.entry.Available ∧ 0 < x.count

def choose (x : Input I) :=
  if x.entry.check && decide (0 < x.count) then
    (roles.filter (d.proposes x.facts)).map fun r => (r,context d x r)
  else []

theorem choice (x : Input I) (r : Role) (y : Context Argument) :
    (r,y) ∈ choose d x ↔ ready x ∧ d.grants x.facts r ∧ y = context d x r := by
  have hr : r ∈ roles := by cases r <;> decide
  unfold choose
  split
  · rename_i h
    have ok : ready x := by simpa [ready,available_iff] using h
    simp [ok,List.mem_map,hr,d.correct,eq_comm (a := y)]
    constructor
    · rintro ⟨_,⟨_,a⟩,rfl,h⟩
      exact ⟨a,h⟩
    · rintro ⟨a,h⟩
      exact ⟨r,⟨hr,a⟩,rfl,h⟩
  · rename_i h
    have no : ¬ready x := by simpa [ready,available_iff] using h
    simp [no]

def select : Pass (Input I) Role (Context Argument) where
  accepts x := ready x ∧ ∃ r, d.grants x.facts r
  allows x r y := ready x ∧ d.grants x.facts r ∧ y = context d x r
  run := choose d
  checked := choice d
  progress _ := by simp

def CaseFor (a : Argument) (c : Case) :=
  (Unexpressed a ∧ c = Arguments.row a.target.role) ∨ (¬Unexpressed a ∧ c = .nom)

theorem permits (a : Argument) (n : Count) (c : Case) :
    Arguments.simple.plan.permits a n c ↔ CaseFor a c := by
  change Arguments.Prescribed (canonical _ _ _) ↔ _
  simp only [Arguments.Prescribed,reads_iff]
  rfl

theorem unique_case (a : Argument) (c u : Case)
    (h : CaseFor a c) (k : CaseFor a u) : c = u := by
  rcases h with ⟨b,e⟩ | ⟨b,e⟩ <;> rcases k with ⟨f,j⟩ | ⟨f,j⟩ <;> simp_all

theorem safe (s : Bool) : (select d).Feeds (grammar Arguments.simple.plan s) := by
  rintro x r y ⟨⟨a,p⟩,_,rfl⟩
  obtain ⟨n,h⟩ := (Alternating.has_number x.count).mp p
  refine ⟨a,n,?_⟩
  by_cases u : Unexpressed (arg d x r)
  · exact ⟨Arguments.row r,h,(permits _ _ _).mpr (.inl ⟨u,rfl⟩)⟩
  · exact ⟨.nom,h,(permits _ _ _).mpr (.inr ⟨u,rfl⟩)⟩

def derive (s : Bool) := (select d).chain (grammar Arguments.simple.plan s) (safe d s)

theorem total (s : Bool) (x : Input I) :
    (derive d s).run x ≠ [] ↔ ready x ∧ ∃ r, d.grants x.facts r :=
  ((derive d s).productive x).symm

theorem full (s : Bool) (x : Input I) (r : Role) (y : Context Argument) (t : Path) (w : String) :
    ((r,y,t),w) ∈ (derive d s).run x ↔
      ready x ∧ d.grants x.facts r ∧ y = context d x r ∧
        replay Arguments.simple s y t w = true := by
  rw [derive,Pass.checked,Nouns.replay_iff,Pass.checked]
  simp only [Pass.chain,select,and_assoc]

theorem every (s : Bool) (x : Input I) (r : Role) (a : ready x) (b : d.grants x.facts r) :
    ∃ t w, ((r,context d x r,t),w) ∈ (derive d s).run x :=
  (select d).continues _ (safe d s) ((choice d _ _ _).mpr ⟨a,b,rfl⟩)

theorem inverse (s : Bool) (x : Input I) (r : Role) (c : Case) (n : Count) (w : String) :
    (∃ y z h, ((r,y,(c,n),z,h),w) ∈ (derive d s).run x) ↔
      d.grants x.facts r ∧ CaseFor (arg d x r) c ∧ Nominal.Numbered x.count n ∧
      (x.entry,c,n) ∈ Unknown.identify w := by
  have back := Nouns.inverse Arguments.simple.plan s (context d x r) w c n
  rw [Nouns.read_iff,permits] at back
  rw [Unknown.identify_iff]
  simp only [full,Nouns.replay_iff]
  constructor
  · rintro ⟨_,z,h,_,a,rfl,k⟩
    obtain ⟨b,f,g⟩ := back.mp ⟨z,h,k⟩
    exact ⟨a,g,b,f⟩
  · rintro ⟨a,g,b,f⟩
    obtain ⟨z,h,k⟩ := back.mpr ⟨b,f,g⟩
    have v := (Nouns.full _ _ _ _ _ _ _).mp k
    exact ⟨_,z,h,⟨v.1.1,(Alternating.has_number _).mpr ⟨n,b⟩⟩,a,rfl,k⟩


theorem produces (s : Bool) (x : Input I) (w : String) :
    w ∈ (derive d s).outputs x ↔ ∃ r c n,
      d.grants x.facts r ∧ CaseFor (arg d x r) c ∧ Nominal.Numbered x.count n ∧
      (x.entry,c,n) ∈ Unknown.identify w := by
  simp only [← inverse d s x,Pass.outputs,List.mem_map]
  constructor
  · rintro ⟨⟨⟨r,y,⟨c,n⟩,z,h⟩,w⟩,k,rfl⟩
    exact ⟨r,c,n,y,z,h,k⟩
  · rintro ⟨r,c,n,y,z,h,k⟩
    exact ⟨_,k,rfl⟩

end Panini.Whole.Designation
