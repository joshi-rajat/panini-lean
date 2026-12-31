import Panini.Whole.OverlayContact

/-!
# Checking the proposed words by their historical junctions

Use the first client's view to read the two sounds to hand to the
contact decision. The final client supplies the two sounds to spell.
The traces have to agree at each intermediate, even if two views have
identical sounds. Offsets are counted in sounds, not IAST letters.
-/

namespace Panini.Whole.Overlay
open Snapshot RetroContact

def boundary (i : Nat) (v : View) : Option Pair :=
  match v.2.drop i with
  | left::right::_ => some (left,right)
  | _ => none

theorem pair (p q : Span) (k : Pair) (n : Nat) :
    boundary p.length (n,changed p q k) = some k := by
  simp [boundary,changed,List.append_assoc]

def checkWindow (x : Input) (p q : Span) (b : Window) (k : Pair) : Option String := do
  let early ← view (checkpoint voice) (start x p q) (steps x p b k)
  let (left,z) ← boundary p.length early
  if left = b.stop ∧ z = onset b.verb ∧ k ∈ moves {b with stop := left} then
    let late ← view (checkpoint (later x.verb)) (start x p q) (steps x p b k)
    let sounds ← boundary p.length late
    return spell b sounds
  else none

theorem windows (x : Input) (p q : Span) (b : Window) (k : Pair)
    {t} (h : Prepared x t b) :
    checkWindow x p q b k = if k ∈ moves b then some (spell b k) else none := by
  have r : voice < later x.verb := by cases x.verb <;> decide
  have e : boundary p.length (1,voiced x p q) = some (b.stop,onset b.verb) := by
    rw [h.2.2.2]
    exact pair p q (.d,onset x.verb) 1
  have f := all_views x p q b k voice h
  have g := all_views x p q b k (later x.verb) h
  have n : ¬ later x.verb < voice := by cases x.verb <;> decide
  simp [expected,r,n] at f g
  simp [checkWindow,f,g,e,pair]
  <;> rfl

def verifies (x : Input) (p q : Span) (z : Path) : Option String :=
  if (prepare x).any (fun a => a.1 == z.1 && a.2.body == z.2.1.body &&
      a.2.stop == z.2.1.stop && a.2.verb == z.2.1.verb) then
    checkWindow x p q z.2.1 z.2.2
  else none

theorem prefix_ok (x : Input) (z : Path) :
    (prepare x).any (fun a => a.1 == z.1 && a.2.body == z.2.1.body &&
      a.2.stop == z.2.1.stop && a.2.verb == z.2.1.verb) = true ↔ Prepared x z.1 z.2.1 := by
  rw [← prepare_iff,List.any_eq_true]
  constructor
  · rintro ⟨⟨u,⟨body,stop,verb⟩⟩,m,g⟩
    simp only [Bool.and_eq_true,beq_iff_eq] at g
    rw [g.1.1.1,g.1.1.2,g.1.2,g.2] at m
    exact m
  · intro h
    exact ⟨_,h,by simp⟩

-- connects: Panini.Whole.OverlayContact | Panini.Whole.RetroContact | replay | Read the input and output of the contact at two points in the history. Recover exactly the old grammar's licensed paths and spellings.
theorem replay (x : Input) (p q : Span) (z : Path) (w : String) :
    verifies x p q z = some w ↔ (z,w) ∈ grammar.run x := by
  rw [verifies,Option.ite_none_right_eq_some,prefix_ok,sound_complete,Derives]
  apply and_congr_right
  intro h
  rw [windows x p q _ _ h,Option.ite_none_right_eq_some,Option.some.injEq]
  have d := finish_iff z.2.1 z.2.2 w
  have s : z.2.1.stop = .d := by rw [h.2.2.2]
  simp only [finish,if_true,Final,s,true_and,List.mem_map,Prod.mk.injEq] at d
  have f : z.2.1.verb = x.verb := by rw [h.2.2.2]
  have g : z.2.1.body = stem x := by rw [h.2.2.2]
  rw [f,g] at d
  rw [← d]
  constructor
  · exact fun ⟨a,e⟩ => ⟨_,a,rfl,e⟩
  · rintro ⟨_,a,rfl,e⟩
    exact ⟨a,e⟩

theorem progress (x : Input) (p q : Span) :
    Domain x ↔ ∃ z w, verifies x p q z = some w := by
  simp only [replay,sound_complete,RetroContact.progress]

end Panini.Whole.Overlay
