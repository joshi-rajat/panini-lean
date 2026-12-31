import Panini.Whole.KharEdge

/-!
# Every intermediate spelling extends

On a hard onset the output list is exactly the list of final
edge sounds with the unchanged left and right material restored.
Off the hard route we preserve the earlier output list verbatim.
-/

namespace Panini.Whole.Khar.Edge

theorem continues (p : Policy) (i : Ru.Site) (t : Ru.Treatment) (u : String)
    (a : (t,u) ∈ (Ru.grammar p.early).run i) :
    ∃ r w, (⟨t,u,r⟩,w) ∈ run p i := by
  have f : ∃ q w, (q,w) ∈ continueAt p.late i t u := by
    cases h : next i with
    | none =>
      exact ⟨⟨t,u,none⟩,u,by simp [continueAt,h]⟩
    | some j =>
      obtain ⟨v,z,k⟩ := ((Khar.grammar p.late).progress j).mp (valid h)
      rw [earlier _ h] at a
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp a)
      exact ⟨⟨_,_,some (v,z)⟩,render i z,(finishes ..).mpr
        ⟨rfl,rfl,by simp only [Finishes,h]; exact ⟨trivial,k,trivial⟩⟩⟩
  obtain ⟨⟨b,d,r⟩,w,k⟩ := f
  obtain ⟨e,y,_⟩ := (finishes ..).mp k
  change b = t at e
  change d = u at y
  subst b d
  exact ⟨r,w,List.mem_flatMap.mpr ⟨_,a,k⟩⟩

def grammar (p : Policy) : Pass Ru.Site History String where
  accepts _ := True
  allows := Permits p
  run := run p
  checked := exact p
  progress i := by
    obtain ⟨t,u,a⟩ := ((Ru.grammar p.early).progress i).mp trivial
    obtain ⟨r,w,j⟩ := continues p i t u (((Ru.grammar _).checked ..).mpr a)
    exact iff_of_true trivial ⟨_,_,(exact ..).mp j⟩

theorem ordinary (p : Policy) {i} (h : next i = none) :
    (grammar p).outputs i = (Ru.grammar p.early).outputs i := by
  change (run p i).map Prod.snd = _
  unfold run
  generalize e : (Ru.grammar p.early).run i = xs
  rw [Pass.outputs,e]
  clear e
  induction xs with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons,List.map_append,List.map_cons]
    rw [ih]
    simp [continueAt,h]

theorem hard (p : Policy) {i j} (h : next i = some j) :
    (grammar p).outputs i = ((Khar.grammar p.late).outputs j).map (render i) := by
  change (run p i).map Prod.snd = _
  simp [run,earlier _ h,continueAt,h,Pass.outputs,List.map_map,Function.comp_def]

theorem same_marks (i : Ru.Site) (xs ys : List Char) :
    xs.map (render i) = ys.map (render i) ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons a l ih => cases ys <;> simp [injective,ih]

theorem recover (p : Policy) {i j} (h : next i = some j) (z : Char) :
    render i z ∈ (grammar p).outputs i ↔ z ∈ (Khar.grammar p.late).outputs j := by
  simp [hard _ h,List.mem_map,injective]

end Panini.Whole.Khar.Edge
