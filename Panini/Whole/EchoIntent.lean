import Panini.Whole.EchoPitch

/-!
# Reading the attitude from a complete pronunciation

A high prolonged vowel on either copy identifies a threat.
Without such a vowel the same result is possible for each
of the four other attitudes, for a fixed underlying noun.
-/

namespace Panini.Whole.Echo
open Certified WordEndings
open Pluta (Beat line)

def highLong (z : Line) := z.any (fun x => x.pluta && x.tone == .high)

def warning (o : Spoken) := highLong o.1 || highLong o.2

theorem ordinary (xs : List Beat) : highLong (line xs) = false := by
  simp [highLong,line,Pluta.note]

theorem raised_high (s : Tone) (xs : List Beat) (a : xs ≠ []) :
    highLong (raised s xs) = (s == .high) := by
  obtain ⟨l,x,rfl⟩ := Pluta.terminal a
  rw [at_end,highLong,List.any_append]
  change (highLong (line l) || _) = _
  simp [ordinary,rise,prolong]

theorem intent {q : Request} {o : Output} (m : o ∈ calls.outputs q) :
    warning o.2 = threatens q := by
  obtain ⟨⟨_,_,t⟩,a,b,c⟩ := (calls.realizes ..).mp m
  have e : o.2 ∈ options (threatens q) t := (precise a b _).mp c
  obtain ⟨_,u,v⟩ := common b
  change t.1 ≠ [] at u
  change t.2 ≠ [] at v
  cases h : threatens q <;> simp [options,h] at e <;> rcases e with k|k <;>
    simp [k,warning,firstHigh,otherHigh,firstFall,unchanged,ordinary,
      raised_high _ _ u,raised_high _ _ v]

def attitudes (o : Spoken) : List Repetition.Attitude :=
  if warning o then [.threat] else [.envy,.approval,.anger,.reproach]

theorem selected (o : Spoken) (u : Repetition.Attitude) :
    u ∈ attitudes o ↔ Expressive u ∧ (u == .threat) = warning o := by
  cases u <;> cases e : warning o <;> simp [attitudes,e,Expressive]

theorem possibilities {q : Request} {o : Output} (m : o ∈ calls.outputs q)
    (u : Repetition.Attitude) :
    o ∈ calls.outputs {q with use := u} ↔ u ∈ attitudes o.2 := by
  rw [selected,intent m]
  constructor
  · intro v
    obtain ⟨_,h⟩ := (calls.realizes ..).mp v
    exact ⟨((shape ..).mp h.1).2.1.2,(intent v).symm.trans (intent m)⟩
  · rintro ⟨e,j⟩
    obtain ⟨⟨h,p,t⟩,a,b,c⟩ := (calls.realizes ..).mp m
    obtain ⟨v,⟨d,_⟩,f⟩ := (shape ..).mp a
    have g := (shape {q with use := u} h o.1 p).mpr ⟨v,⟨d,e⟩,f⟩
    rw [readings g b]
    exact ⟨rfl,by change o.2 ∈ options (u == .threat) t; rw [j]; exact (precise a b _).mp c⟩

end Panini.Whole.Echo
