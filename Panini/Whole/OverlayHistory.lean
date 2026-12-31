import Panini.Whole.OverlayChange

/-!
# A whole-word record for each actual change

Lift the trace once. Keep each original producer and its exceptions.
Queries retain their original visibility decisions. Physical consistency
of the trace and availability of a single historical view are different
questions. A failed view does not invalidate the trace.
-/

namespace Panini.Whole.Overlay
open Snapshot Visibility

def record (a : Change) (x y : Span) : Edit :=
  { a.edit with old := x, new := y }

theorem hidden (c : Client) (a : Change) (x y : Span) :
    Hidden (record a x y) c ↔ Hidden a.edit c := by rfl

inductive Maps : Span → List Change → List Edit → Span → Prop where
  | nil {x} : Maps x [] [] x
  | step {a x y z as es} : Replaces a x y → Maps y as es z →
      Maps x (a::as) (record a x y::es) z

def expand : Span → List Change → Option (List Edit × Span)
  | x,[] => some ([],x)
  | x,a::as => do
    let y ← applyAt a x
    let t ← expand y as
    return (record a x y :: t.1,t.2)

theorem expand_iff (x : Span) (as : List Change) (es : List Edit) (z : Span) :
    expand x as = some (es,z) ↔ Maps x as es z := by
  induction as generalizing x es z with
  | nil =>
    constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact .nil
    · intro h; cases h; rfl
  | cons a as ih =>
    constructor
    · intro h
      rw [expand] at h
      cases f : applyAt a x with
      | none => simp [f] at h
      | some y =>
        cases g : expand y as with
        | none => simp [f,g] at h
        | some t =>
          rcases t with ⟨es',v⟩
          simp [f,g] at h
          obtain ⟨rfl,rfl⟩ := h
          exact .step ((exact ..).mp f) ((ih ..).mp g)
    · intro h
      cases h with
      | step d t => simp [expand,(exact ..).mpr d,(ih ..).mpr t]

theorem physical {x z : Span} {as : List Change} {es : List Edit}
    (t : Maps x as es z) : Chain x es ∧ atCut x es = z ∧ es.length = as.length := by
  induction t with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | step _ _ ih => exact ⟨⟨rfl,ih.1⟩,ih.2.1,congrArg Nat.succ ih.2.2⟩

theorem decisions (c : Client) {x z : Span} {as : List Change} {es : List Edit}
    (t : Maps x as es z) :
    es.map (concealed c) = as.map (fun a => concealed c a.edit) := by
  induction t with
  | nil => rfl
  | @step a x y _ _ _ _ _ ih =>
    have h : concealed c (record a x y) = concealed c a.edit := by
      rw [Bool.eq_iff_iff,local_iff,local_iff,hidden]
    simp only [List.map_cons,h,ih]

def view (c : Client) (x : Span) (as : List Change) : Option View :=
  (expand x as).bind fun p => scan c x p.1

-- connects: Panini.Whole.OverlayChange | Panini.Whole.SnapshotView | view_iff | Every visible prefix comes from actual splices at the stated offsets and meets all the local side requirements.
theorem view_iff (c : Client) (x : Span) (as : List Change) (v : View) :
    view c x as = some v ↔ ∃ es z, Maps x as es z ∧ Describes c x es v := by
  constructor
  · intro d
    cases t : expand x as with
    | none => simp [view,t] at d
    | some p =>
      rcases p with ⟨es,z⟩
      exact ⟨es,z,(expand_iff ..).mp t,(scan_iff ..).mp (by simpa [view,t] using d)⟩
  · rintro ⟨es,z,g,d⟩
    simp [view,(expand_iff ..).mpr g,(scan_iff ..).mpr d]

theorem clash (c : Client) {x z : Span} {as : List Change} {es : List Edit}
    (h : Maps x as es z) : view c x as = none ↔ Clash c es := by
  have f := (physical h).1
  rw [← reject c x es f]
  simp [view,(expand_iff ..).mpr h,inspect,(chain_iff ..).mpr f]

end Panini.Whole.Overlay
