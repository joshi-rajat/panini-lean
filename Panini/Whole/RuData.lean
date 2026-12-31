import Panini.Whole.RuContrast

/-!
# Minimal experiments at the output of the final-as procedure

Take any collection of observations compatible with a single policy.
The observed words need not identify which optional pronunciations
produced them. Determine exactly when the whole behavior is identifiable.
-/

namespace Panini.Whole.Ru
open Batch Certified
open B126 (Phone)
open ConsonantChoice (PlaceInText Seen)

abbrev Data := List (Site × String)

def Fits (p : Policy) (xs : Data) :=
  ∀ i w, (i,w) ∈ xs → w ∈ (grammar p).outputs i

def Tested (xs : Data) (z : Zone) :=
  ∃ i w, (i,w) ∈ xs ∧ zone i.onset = z

def Determines (xs : Data) (p : Policy) :=
  ∀ q, Fits q xs → equivalent p q

def Enough (xs : Data) := Tested xs .shortA ∧ Tested xs .hash

theorem compatible {p : Policy} {xs : Data} (h : Fits p xs) (q : Policy) :
    Fits q xs ↔
      (Tested xs .shortA → (effective p).a = (effective q).a) ∧
      (Tested xs .hash → (effective p).hash = (effective q).hash) := by
  have point {i w} (m : (i,w) ∈ xs) :
      w ∈ (grammar q).outputs i ↔
      usesO (effective p) (zone i.onset) = usesO (effective q) (zone i.onset) :=
    ⟨fun v => (common ..).mp ⟨w,h _ _ m,v⟩,fun u => (same p q i u) ▸ h i w m⟩
  constructor
  · intro k
    constructor
    · rintro ⟨i,w,m,z⟩
      simpa [z,usesO] using (point m).mp (k i w m)
    · rintro ⟨i,w,m,z⟩
      simpa [z,usesO] using (point m).mp (k i w m)
  · rintro ⟨a,b⟩ i w m
    apply (point m).mpr
    cases z : zone i.onset
    · rfl
    · rfl
    · exact a ⟨i,w,m,z⟩
    · exact b ⟨i,w,m,z⟩
    · rfl

theorem necessary {p : Policy} {xs : Data} (h : Fits p xs) :
    Determines xs p ↔ Enough xs := by
  constructor
  · intro k
    constructor
    · apply Classical.byContradiction
      intro m
      let q : Policy := ⟨⟨!(effective p).a,(effective p).hash⟩,true⟩
      have eq := (equivalence p q).mp (k q ((compatible h q).mpr
        ⟨fun a => (m a).elim,fun _ => by simp [effective,q]⟩))
      have z := congrArg Access.a eq
      obtain ⟨⟨b,c⟩,f⟩ := p
      cases b <;> cases c <;> cases f <;> contradiction
    · apply Classical.byContradiction
      intro m
      let q : Policy := ⟨⟨(effective p).a,!(effective p).hash⟩,true⟩
      have eq := (equivalence p q).mp (k q ((compatible h q).mpr
        ⟨fun _ => by simp [q,effective],fun a => (m a).elim⟩))
      have z := congrArg Access.hash eq
      obtain ⟨⟨b,c⟩,f⟩ := p
      cases b <;> cases c <;> cases f <;> contradiction
  · rintro ⟨a,b⟩ q r
    obtain ⟨j,k⟩ := (compatible h q).mp r
    have y := j a
    have u := k b
    rw [equivalence]
    have ext (a b : Access) (v : a.a = b.a) (w : a.hash = b.hash) : a = b := by
      cases a; cases b
      simp_all only [Access.mk.injEq,and_self]
    exact ext _ _ y u

def Identifies (xs : Data) (p : Policy) := ∀ q, Fits q xs → q = p

theorem unique_choice {xs : Data} (h : Fits chosen xs) :
    Identifies xs chosen ↔ Enough xs := by
  rw [← necessary h]
  have reverse (q : Policy) : equivalent chosen q ↔ q = chosen := by
    rw [equivalence,eq_comm,← equivalence,identifies]
  simp only [Determines,Identifies,reverse]

theorem lower_bound {xs : Data} {p : Policy} (h : Fits p xs) (d : Determines xs p) :
    2 ≤ xs.length := by
  obtain ⟨⟨i,w,m,k⟩,j,v,n,t⟩ := (necessary h).mp d
  cases xs with
  | nil => contradiction
  | cons a rest =>
    cases rest with
    | nil =>
      obtain rfl := List.mem_singleton.mp m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp n)
      rw [k] at t
      contradiction
    | cons => simp

def trial : Data :=
  [({body := "vṛkṣ",right := [.p .a,.p .t,.p .r,.p .a]},"vṛkṣotra"),
   ({body := "yaś",right := [.p .bh,.p .a,.p .g,.p .a]},"yaśobhaga")]

theorem attained : Fits chosen trial ∧ Identifies trial chosen ∧ trial.length = 2 := by
  have h : Fits chosen trial := by
    intro i w m
    simp only [trial,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  exact ⟨h,(unique_choice h).mpr ⟨⟨_,_,List.mem_cons_self,rfl⟩,
    ⟨_,_,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩⟩,rfl⟩

end Panini.Whole.Ru
