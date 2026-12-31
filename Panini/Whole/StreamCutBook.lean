import Panini.Whole.StreamCutFinest

/-!
# A dictionary can make the division unique

A book lists object bases without their last a. For a book that
excludes every accidental merger, compute all the legal cuts of the
unrestricted language and check the resulting pieces once.
-/

namespace Panini.Whole.StreamCut
open Liquid

abbrev Book := List String
def Clean (b : Book) := ∀ t ∈ b, Safe t
def check (b : Book) (s : Text) := (parse (String.mk s)).any fun r => b.contains r.base
def Known (b : Book) (s : Text) := ∃ x : Input, x.base ∈ b ∧ String.mk s ∈ run x
def Division (b : Book) (s : Text) (js : List Nat) :=
  ∀ v ∈ pieces s 0 js, Known b v

theorem checks (b : Book) (s : Text) : check b s = true ↔ Known b s := by
  have q : check b s = true ↔ ∃ r, parse (String.mk s) = some r ∧ r.base ∈ b := by
    unfold check
    cases parse (String.mk s) <;> simp
  rw [q]
  constructor
  · rintro ⟨r,h,t⟩
    exact ⟨_,t,Liquid.replay h .neuter⟩
  · rintro ⟨x,t,h⟩
    obtain ⟨_,r,k,_,a,_⟩ := (recover ..).mp h
    exact ⟨_,k,a.symm ▸ t⟩

theorem fixed {b : Book} (h : Clean b) {s : Text} {js : List Nat}
    (d : Division b s js) : js = cuts s := by
  apply finest
  · intro v m
    obtain ⟨x,_,a⟩ := d v m
    exact ⟨x,a⟩
  · intro v m
    obtain ⟨x,g,a⟩ := d v m
    obtain ⟨_,r,k,_,e,_⟩ := (recover ..).mp a
    exact atomic k (h _ (e.symm ▸ g))

def solve (b : Book) (s : Text) : Option (List Nat) :=
  let js := cuts s
  if (pieces s 0 js).all (check b) then some js else none

-- connects: Panini.Whole.StreamCutFinest | Panini.Whole.LiquidReplay | unique | Under the no-merger condition, the finest cut list is the sole possible dictionary reading if every piece passes.
theorem unique (b : Book) (safe : Clean b) (s : Text) (js : List Nat) :
    solve b s = some js ↔ Division b s js := by
  simp only [solve,Option.ite_none_right_eq_some,Option.some.injEq,List.all_eq_true,checks]
  constructor
  · rintro ⟨h,rfl⟩
    exact h
  · intro d
    obtain rfl := fixed safe d
    exact ⟨d,rfl⟩

theorem lengths (b : Book) (h : ∀ t ∈ b, t.data.length < 20) (s : Text) (js : List Nat) :
    solve b s = some js ↔ Division b s js :=
  unique b (fun t m => short t (h t m)) s js

theorem alphabet (b : Book) (h : ∀ t ∈ b, 'ī' ∉ t.data) (s : Text) (js : List Nat) :
    solve b s = some js ↔ Division b s js :=
  unique b (fun t m => no_long_i t (h t m)) s js

def counter := [seed.base,(fuse seed seed).base]

theorem limit :
    (∀ t ∈ counter, t.data.length ≤ 20) ∧
    ∃ s, Division counter s [] ∧ Division counter s [19] := by
  have a : Known counter (render seed).data :=
    ⟨build seed .neuter,List.mem_cons_self,Liquid.replay sharp.2.1 _⟩
  have k : Known counter (render seed ++ render seed).data :=
    ⟨build (fuse seed seed) .neuter,List.mem_cons_of_mem _ List.mem_cons_self,
      Liquid.replay sharp.2.2 _⟩
  refine ⟨?_,(render seed ++ render seed).data,?_,?_⟩
  · rw [counter,List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨by decide,Nat.le_of_eq sharp.1,by simp⟩
  · simpa only [Division,pieces,List.drop_zero,List.forall_mem_singleton] using k
  · have e : pieces (render seed ++ render seed).data 0 [19] =
        [(render seed).data,(render seed).data] := by decide +kernel
    rw [Division,e]
    simp [a]

end Panini.Whole.StreamCut
