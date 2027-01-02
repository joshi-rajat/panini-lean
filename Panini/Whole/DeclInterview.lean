import Panini.Whole.DeclFixedTests

/-!
# From a short transcript to all later readings

The decoder gets only the sequence of yes-or-no answers, with both
the order and the lexical policies hidden. It can return a different
representative of the same observational class. The guarantees apply
to the full index and the underlying histories, not only to future
yes-or-no answers.
-/

namespace Panini.Whole.DeclInterview
open Grammar
open DeclIntervention (Setting Question index History)
open DeclAdaptive (plan trace ask settings)
open DeclScopeChoice (key)
open DeclSurvey (predict)

def decode (bs : List Bool) := settings.find? fun h => trace predict h plan == bs

theorem lookup (h : Setting) :
    ∃ t, decode (trace ask h plan) = some t ∧ key t = key h := by
  have e : ask = predict := funext fun u => funext (DeclSurvey.observed u)
  have ne : decode (trace ask h plan) ≠ none := by
    rw [decode,ne_eq,List.find?_eq_none]
    intro k
    exact k h (DeclAdaptive.all_settings h) (by rw [e]; simp)
  obtain ⟨t,k⟩ := Option.ne_none_iff_exists'.mp ne
  refine ⟨t,k,DeclAdaptive.upper t h ?_⟩
  have m := List.find?_some k
  rw [← e] at m
  exact beq_iff_eq.mp m

theorem agree {h t : Setting} (k : decode (trace ask h plan) = some t) (w : Question) :
    index t.order t.policy w.input w.scene w.rest =
    index h.order h.policy w.input w.scene w.rest := by
  obtain ⟨u,m,r⟩ := lookup h
  obtain rfl := Option.some.inj (m.symm.trans k)
  exact DeclScopeChoice.identical r w

-- connects: Panini.Whole.DeclAdaptive | Panini.Whole.DeclIntervention | transfer | A representative selected by the adaptive tree implements the original conditions on every future linked derivation.
theorem transfer {h t : Setting} (k : decode (trace ask h plan) = some t) (w : Question)
    (p : Personal.Party) (i : Gomati.Item) (u n a : Nat)
    (xs : List DeclLine.Item) (zs : List DeclStory.Reading) :
    (∃ j rg, (index t.order t.policy w.input w.scene w.rest).2 j =
        some ((p,⟨i,u,rg⟩,(a,xs)),zs) ∧ rg.contains n = true) ↔
    History h.order h.policy w.input w.scene w.rest p i u n a xs zs := by
  rw [agree k,DeclIntervention.exact]

end Panini.Whole.DeclInterview
