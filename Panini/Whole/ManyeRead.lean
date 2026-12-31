import Panini.Whole.ManyeCompare

namespace Panini.Whole.Manye
open Batch Grammar Certified SentenceAccent
open B183 (Contour Tone nighata)

/-!
# What is identifiable from the two words?

Use only the two spellings, ignoring the incoming and outgoing
pitches, the referents and the number of unrelated words. A matching
history is a witness that the spelling can occur in this branch.
-/

def read (p : PairWords) : Option Bool :=
  if p == table true then some true else if p == table false then some false else none

theorem inverse (p : PairWords) (j : Bool) : read p = some j ↔ p = table j := by
  have h : table true ≠ table false := by decide
  unfold read
  by_cases a : p = table true
  · rw [a]
    cases j <;> simp [h]
  · cases j <;> by_cases b : p = table false <;> simp [a,b,show table false ≠ table true from Ne.symm h]

theorem recovers {i : Input} {w : Form} (e : w ∈ grammar.outputs i) :
    read w.1 = some i.analysis.joking := by
  obtain ⟨h,k⟩ := (grammar.realizes i w).mp e
  exact (inverse ..).mpr (origin (i := i) (h := h) (o := w) k).2

def exampleReading (j : Bool) : Reading :=
  ⟨1,2,[⟨.asmad,1,0,.understood,2⟩],[⟨.yusmad,2,0,.spoken,0⟩],j⟩

def subject := prior {key := "odana",kind := .sup}

def sample (j : Bool) : Input :=
  ⟨exampleReading j,[subject],{},if j then [.udatta,.anudatta,.anudatta] else [.udatta,.anudatta]⟩

theorem good (j : Bool) : Ready (sample j) := by
  apply (admitted ..).mp
  cases j <;> rfl

theorem reads (p : PairWords) (j : Bool) :
    read p = some j ↔
      ∃ i : Input, i.analysis.joking = j ∧ ∃ u, (p,u) ∈ grammar.outputs i := by
  constructor
  · intro h
    obtain ⟨t,w,e⟩ := (progress _).mp (good j)
    obtain ⟨_,z⟩ := origin e
    have v := (inverse ..).mp h
    have k : p = w.1 := v.trans z.symm
    rw [k]
    exact ⟨sample j,rfl,w.2,(grammar.realizes ..).mpr ⟨t,e⟩⟩
  · rintro ⟨i,rfl,u,h⟩
    exact recovers h

theorem incompatibility {i j : Input} {p : PairWords} {a b : Contour}
    (x : (p,a) ∈ grammar.outputs i) (y : (p,b) ∈ grammar.outputs j) :
    i.analysis.joking = j.analysis.joking :=
  Option.some.inj ((recovers x).symm.trans (recovers (w := (p,b)) y))

def withYat (j : Bool) :=
  {sample j with context := {prior := [prior {key := "yat",kind := .nipata,link := .direct}]}}

theorem examples :
    grammar.outputs (sample true) = [(table true,[.udatta,.anudatta,.anudatta])] ∧
    grammar.outputs (sample false) = [(table false,[.anudatta,.anudatta])] ∧
    grammar.outputs (withYat false) = [(table false,[.udatta,.anudatta])] ∧
    (without .discourse (sample true)).map Prod.snd =
      [(table true,[.anudatta,.anudatta,.anudatta])] ∧
    (without .discourse (withYat true)).map Prod.snd = grammar.outputs (withYat true) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    read ⟨"bhokṣye","manye"⟩ = none ∧ read ⟨"bhokṣyase","manyase"⟩ = none ∧
    generate {sample true with pitch := [.udatta,.anudatta]} = [] ∧
    generate {sample true with gap := []} = [] ∧
    generate {sample false with gap := [prior {key := "deva",kind := .sup,vocative := true}]} = [] ∧
    generate {sample false with analysis := {exampleReading false with
      onAction := [⟨.asmad,1,1,.understood,2⟩]}} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.Manye
