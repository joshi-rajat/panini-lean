import Panini.Whole.NayaProfile

/-!
# Recovering the reasons for a written command

A single form distinguishes the preverb and the series. Learning
the entire list of alternatives in that context can still leave
many compatible explanations for an obligatory middle.
-/

namespace Panini.Whole.Naya
open Batch
open B018 (Pada)

def codes := [Pre.aa,.upa,.pra,.pari].flatMap fun b =>
  [Pada.parasmai,.atmane].map fun p => (b,p)

def read (w : String) := codes.find? fun z => output z.1 z.2 == w

theorem read_output (b : Pre) (p : Pada) : read (output b p) = some (b,p) := by
  cases b <;> cases p <;> decide

theorem read_iff (w : String) (b : Pre) (p : Pada) :
    read w = some (b,p) ↔ w = output b p := by
  constructor
  · intro h
    exact (eq_of_beq (List.find?_some (p := fun z : Pre × Pada => output z.1 z.2 == w) h)).symm
  · rintro rfl
    exact read_output ..

theorem separate {b d : Pre} {p q : Pada} :
    output b p = output d q ↔ b = d ∧ p = q := by
  constructor
  · intro h
    have k := congrArg read h
    rwa [read_output,read_output,Option.some.injEq,Prod.mk.injEq] at k
  · rintro ⟨rfl,rfl⟩
    rfl

def infer (w : String) :=
  (read w).toList.flatMap fun z => possible z.2

theorem reading (w : String) (r : Record) :
    r ∈ infer w ↔ ∃ x t, (t,w) ∈ run x ∧ t.reasons = r := by
  have atWord (v : Pre × Pada) : v ∈ read w ↔ read w = some v := Iff.rfl
  simp only [infer,List.mem_flatMap,Prod.exists,Option.mem_toList,atWord,read_iff,
    possible,List.mem_filter,List.contains_iff_mem]
  constructor
  · rintro ⟨b,p,rfl,hr,hp⟩
    obtain ⟨x,a,h,k⟩ := (profiles b _).mp hr
    have f : p ∈ series x := by rwa [(summary x).2,k]
    exact ⟨x,expected x p,(exact ..).mpr (h ▸ build x p a ((voices ..).mp f)),k⟩
  · rintro ⟨x,t,h,rfl⟩
    obtain ⟨_,j,k,_,_,_,_,_,v⟩ := (exact ..).mp h
    have e := (records ..).mp k
    exact ⟨x.pre,t.choice,v,(feasible _).mpr (by rw [e]; exact (summary _).1),
      by rw [e,← (summary x).2,voices]; exact j⟩

def inferAll (b : Pre) (ws : List String) :=
  all.filter fun r => (choices r).map (output b) == ws

theorem inventory (b : Pre) (ws : List String) (r : Record) :
    r ∈ inferAll b ws ↔ ∃ x, Eligible x ∧ x.pre = b ∧
      record x = r ∧ grammar.outputs x = ws := by
  rw [inferAll,List.mem_filter,beq_iff_eq,profiles b]
  constructor
  · rintro ⟨⟨x,h,rfl,rfl⟩,rfl⟩
    exact ⟨x,h,rfl,rfl,by rw [all_words _ h,(summary _).2]⟩
  · rintro ⟨x,h,rfl,rfl,rfl⟩
    exact ⟨⟨x,h,rfl,rfl⟩,by rw [all_words _ h,(summary _).2]⟩

theorem reconstruction (b : Pre) :
    (infer (output b .parasmai)).length = 2 ∧
    (infer (output b .atmane)).length = 11 ∧
    (inferAll b [output b .parasmai]).length = 1 ∧
    (inferAll b [output b .atmane]).length = 10 ∧
    (inferAll b [output b .parasmai,output b .atmane]).length = 1 := by
  cases b <;> decide

theorem unambiguous (w : String) (x : Input) (t u : Trace)
    (h : (t,w) ∈ run x) (k : (u,w) ∈ run x) : t = u := by
  obtain ⟨_,_,f,m⟩ := (evidence ..).mp ((exact ..).mp h)
  obtain ⟨_,_,g,n⟩ := (evidence ..).mp ((exact ..).mp k)
  have j := (separate.mp (m.symm.trans n)).2
  exact f.trans ((congrArg (expected x) j).trans g.symm)

end Panini.Whole.Naya
