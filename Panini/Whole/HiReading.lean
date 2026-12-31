import Panini.Whole.HiSpectrum
import Panini.Whole.Pass

namespace Panini.Whole.CausalHi
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

/-- Describe the output using the individual rule specifications on
the original utterance. Access by number follows one branch at each
position, without first generating all the preceding contours. -/
def Reading (c : Context) (ts : List Term) (ps : List Contour) :=
  let xs := sites c ts
  Series ts ∧
  (∀ x ∈ xs, recover x = raw c ts ∧
    (surrounding (Tin.actual x.verb))[x.index]? = some hi) ∧
  Each xs ps ∧ CorrelatedSpec ⟨hi,List.zipWith row xs ps⟩

theorem connected (c : Context) (ts : List Term) (ps : List Contour) :
    Joint hi (sites c ts) ps ↔ Reading c ts ps := by
  constructor
  · intro h
    exact ⟨(domain c ts).mp ((reduce ..).mp h).1,
      fun x a => ⟨shared c ts x a,same_marker c ts x a⟩,h.2⟩
  · rintro ⟨a,_,q,k⟩
    exact ⟨((domain ..).mpr a).1,q,k⟩

theorem indexed_sentence (c : Context) (ts : List Term) (ps : List Contour) :
    Reading c ts ps ↔
      ∃ i, find hi (sites c ts) i = some ps ∧
      ∀ j, find hi (sites c ts) j = some ps → j = i := by
  rw [← connected,bijective]

def grammar (c : Context) : Pass (List Term) Unit (List Contour) where
  accepts := Series
  allows ts _ ps := Reading c ts ps
  run ts := (contours hi (sites c ts)).map ((),·)
  checked ts _ ps := by simp [exact,connected]
  progress ts := by
    simp only [← connected,← progress,domain,exists_const]

theorem accepted (c : Context) (ts : List Term) :
    (grammar c).outputs ts ≠ [] ↔ Series ts := by
  rw [← live c,length,List.length_pos_iff]
  simp [Pass.outputs,grammar,List.map_map,Function.comp_def]

end Panini.Whole.CausalHi
