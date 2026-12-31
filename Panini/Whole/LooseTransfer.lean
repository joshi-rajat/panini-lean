import Panini.Whole.LooseRoots

/-!
# Changing episode counts and timing while preserving the spelling

Given two independently accepted inputs, the finite choice, segmental
output and legal suffix histories depend only on the clipped blocks.
The actual accent contours and the value of the time bound can differ.
-/

namespace Panini.Whole.Loose
open Bhuj

theorem predict {bs ts : List Block} (k : outline bs = outline ts) :
    next bs = next ts := by
  cases bs with
  | nil => cases ts <;> first | rfl | contradiction
  | cons b bs =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      have j : clipped b = clipped t := (List.cons.inj k).1
      exact congrArg onset (congrArg Group.Part.act j)

theorem size {b t : Block} (j : clipped b = clipped t) :
    b.head.act = t.head.act ∧ frequent b = frequent t := by
  rw [two,two] at j
  cases p : frequent b <;> cases q : frequent t <;> simp [p,q] at j ⊢ <;> exact j

theorem reproduce {x y : Main} {bs ts : List Block} {cs : List Choice}
    (k : outline bs = outline ts) (a : Accepts y ts) (h : Authorized x bs cs) :
    Authorized y ts cs ∧ render bs cs = render ts cs := by
  induction bs generalizing ts cs with
  | nil =>
    cases ts with
    | cons => contradiction
    | nil =>
      cases cs with
      | nil => exact ⟨a.1,rfl⟩
      | cons => contradiction
  | cons b bs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      cases cs with
      | nil => contradiction
      | cons c cs =>
        obtain ⟨j,f⟩ : clipped b = clipped t ∧ outline bs = outline ts := List.cons.inj k
        have u := size j
        have v := ih f ⟨a.1,fun z m => a.2 z (.tail _ m)⟩ h.2.2
        refine ⟨⟨a.2 _ (.head _),u.2 ▸ h.2.1,v.1⟩,?_⟩
        rw [render,render,v.2,predict f,sounded,sounded,u.1,u.2]

theorem transfer {x y : Main} {bs ts : List Block} {cs : List Choice} {w : String}
    (k : outline bs = outline ts) (a : Accepts y ts) (h : Derives x bs cs w) :
    Derives y ts cs w := by
  obtain ⟨f,rfl⟩ := (normal ..).mp h
  exact (normal ..).mpr (reproduce k a f)

end Panini.Whole.Loose
