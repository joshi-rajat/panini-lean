import Panini.Whole.EvidenceRow
import Panini.Whole.LocalWitness

/-!
# Deriving a cited case at a positive raw count

Produce a local history for every supported reading and only those.
The affix selection and noun path carry a real raw count through
the case selection. The evidence report records its column, slot
and lexical base. A replay checks one proposed history directly.
-/

namespace Panini.Whole.Citation
open Batch Integration
open B063 (Count)

structure Input where
  context : Context
  word : Lexeme
  count : Nat

abbrev Decision := String × Count × Slot
abbrev Path := Decision × Nominal.Request × Nominal.History

def Suits (i : Input) (b : String) (n : Count) (t : Slot) :=
  Valid i.word b ∧ Nominal.Numbered i.count n ∧ Allowed i.context i.word b n t

def Domain (i : Input) := ∃ b n t, Suits i b n t

def slots : List Slot := [.means,.recipient,.genitive]

theorem listed (t : Slot) : t ∈ slots := by cases t <;> decide

def select (i : Input) :=
  (parse i.word).toList.flatMap fun b =>
    (NumberCase.number? i.count).toList.flatMap fun n =>
      (slots.filter (permit i.context i.word b n)).map fun t =>
        ((b,n,t),demand i.word i.count t)

def Requests (i : Input) (p : Decision) (x : Nominal.Request) :=
  Suits i p.1 p.2.1 p.2.2 ∧ x = demand i.word i.count p.2.2

theorem selected (i : Input) (p : Decision) (x : Nominal.Request) :
    (p,x) ∈ select i ↔ Requests i p x := by
  rcases p with ⟨b,n,t⟩
  simp only [select,List.mem_flatMap,List.mem_map,List.mem_filter,Option.mem_toList,
    Option.mem_def,parse_iff,Nominal.column,permission,listed,true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨_,k,_,z,_,a,⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨⟨k,z,a⟩,rfl⟩
  · rintro ⟨⟨k,z,a⟩,rfl⟩
    exact ⟨b,k,n,z,t,a,⟨rfl,rfl,rfl⟩,rfl⟩

def selection : Pass Input Decision Nominal.Request where
  accepts := Domain
  allows := Requests
  run := select
  checked := selected
  progress i := by
    constructor
    · rintro ⟨b,n,t,k⟩
      exact ⟨(b,n,t),_,k,rfl⟩
    · rintro ⟨⟨b,n,t⟩,_,k,_⟩
      exact ⟨b,n,t,k⟩

theorem safe (s : Bool) : selection.Feeds (Nominal.grammar s) := by
  rintro i ⟨b,n,t⟩ _ ⟨⟨h,m,_⟩,rfl⟩
  refine ⟨⟨b,h.2⟩,?_⟩
  change 0 < i.count
  cases n <;> simp [Nominal.Numbered] at m <;> omega

def grammar (s : Bool) : Pass Input Path String :=
  selection.chain (Nominal.grammar s) (safe s)

theorem produces (s : Bool) (i : Input) : (grammar s).run i ≠ [] ↔ Domain i :=
  ((grammar s).productive i).symm

theorem full (s : Bool) (i : Input) (p : Decision) (x : Nominal.Request)
    (h : Nominal.History) (w : String) :
    ((p,x,h),w) ∈ (grammar s).run i ↔ Requests i p x ∧ Nominal.Licenses x h w :=
  (grammar s).checked ..

def check (s : Bool) (i : Input) (p : Path) (w : String) :=
  let (b,n,t) := p.1
  (parse i.word == some b) && (NumberCase.number? i.count == some n) &&
    permit i.context i.word b n t && (p.2.1 == demand i.word i.count t) &&
    Evidence.replay s p.2.1 p.2.2 w

-- connects: Panini.Whole.EvidenceRow | Panini.Whole.LocalWitness | checks | Check a complete noun history including the transmitted SLP1 evidence for the role, case and number actually selected.
theorem checks (s : Bool) (i : Input) (p : Path) (w : String) :
    check s i p w = true ↔ (p,w) ∈ (grammar s).run i := by
  rcases p with ⟨⟨b,n,t⟩,x,h⟩
  simp only [check,Bool.and_eq_true,beq_iff_eq,parse_iff,Nominal.column,permission,
    Evidence.validates,Nominal.sound_complete,full,Requests,Suits,and_assoc]


-- connects: Panini.Whole.Citation | Panini.Whole.EvidenceRow | transmitted | At any count a generated spelling is precisely the rendering of its own cited SLP1 form in the keyed context.
theorem transmitted (s : Bool) (i : Input) (b : String) (n : Count) (t : Slot) (w : String) :
    (∃ x h, (((b,n,t),x,h),w) ∈ (grammar s).run i) ↔
      Suits i b n t ∧ (proposal i.word b n t).read = some w := by
  simp only [full,Requests]
  constructor
  · rintro ⟨_,h,⟨q,rfl⟩,j⟩
    refine ⟨q,?_⟩
    rw [← Option.mem_def,← Option.mem_toList,equivalent q.1 q.2.1 s,Nominal.words]
    exact ⟨h,j⟩
  · rintro ⟨q,k⟩
    rw [← Option.mem_def,← Option.mem_toList,equivalent q.1 q.2.1 s,Nominal.words] at k
    obtain ⟨h,j⟩ := k
    exact ⟨_,h,⟨q,rfl⟩,j⟩

theorem realizes (s : Bool) (i : Input) (b : String) (n : Count) (t : Slot) :
    Suits i b n t ↔ ∃ x h w, (((b,n,t),x,h),w) ∈ (grammar s).run i := by
  constructor
  · intro q
    obtain ⟨h,w,j⟩ := (Nominal.grammar s).progress _ |>.mp
      (safe s i (b,n,t) _ ⟨q,rfl⟩)
    exact ⟨_,h,w,(full ..).mpr ⟨⟨q,rfl⟩,j⟩⟩
  · rintro ⟨_,_,_,m⟩
    exact ((full ..).mp m).1.1

end Panini.Whole.Citation
