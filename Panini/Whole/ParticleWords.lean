import Panini.Whole.Observation
import Panini.Whole.ParticlePriority

/-!
# When the order of the two operations changes the observable words

Identify the exact failure of first merging possible interpretations
of a single target and then suppressing the default. This experiment
is about alternative dependencies, not simultaneous ones.
-/

namespace Panini.Whole.Particles
open Batch Certified.CaseAssignment Certified.CaseOptions Cases
open B017 (Frame)
open B063 (Case Count)
open Nouns Contrast

theorem rows (f : Frame) (s : Side) :
    prediction f s = .acc ∨ prediction f s = .loc ∨ prediction f s = .abl := by
  cases f <;> cases s <;> simp [prediction]

theorem types {g : Graph Edge} {c : Case} (h : Opportunity g c) :
    c = .acc ∨ c = .loc ∨ c = .abl := by
  obtain ⟨x,_,_,rfl⟩ := h
  exact rows _ _

theorem apart (b : Contrast.Kind) (n : Count) {c d : Case}
    (v : c = .acc ∨ c = .loc ∨ c = .abl)
    (u : d = .acc ∨ d = .loc ∨ d = .abl)
    (h : key b n c = key b n d) : c = d := by
  rcases v with rfl|rfl|rfl <;> rcases u with rfl|rfl|rfl <;> try rfl
  all_goals cases n <;> cases b <;> simp [key] at h
  all_goals split at h <;> contradiction

def Mixed (g : Graph Edge) := Opportunity g .acc ∧ Exception g

theorem subset (s t : Bool) (g : Graph Edge) (e : Entry)
    (a : e.Available) {k : Nat} (h : 0 < k) :
    merged.language s g e k ⊆ separate.language t g e k := by
  obtain ⟨_,m⟩ := (Alternating.has_number k).mp h
  rw [Test.subset_iff _ _ _ _ _ _ _ a m m]
  intro c y
  exact ⟨c,(alternatives ..).mpr ((pooling ..).mp y).1,rfl⟩

-- connects: Panini.Whole.ParticlePriority | Panini.Whole.Observation | detects | Merging possible dependencies loses a spelling precisely when the target has a default and an exceptional reading.
theorem detects (s t : Bool) (g : Graph Edge) (e : Entry)
    (a : e.Available) {k : Nat} (h : 0 < k) :
    (∃ w, w ∈ separate.language s g e k ∧ w ∉ merged.language t g e k) ↔ Mixed g := by
  obtain ⟨n,m⟩ := (Alternating.has_number k).mp h
  have diff : (∃ w, w ∈ separate.language s g e k ∧ w ∉ merged.language t g e k) ↔
      ¬separate.language s g e k ⊆ merged.language t g e k := by
    constructor
    · rintro ⟨w,r,u⟩ j
      exact u (j r)
    · intro b
      exact Classical.byContradiction fun f => b fun w r =>
        Classical.byContradiction fun j => f ⟨w,r,j⟩
  rw [diff,Test.subset_iff _ _ _ _ _ _ _ a m m]
  constructor
  · intro l
    apply Classical.byContradiction
    intro z
    apply l
    intro c u
    have p := (alternatives ..).mp u
    refine ⟨c,(pooling ..).mpr ⟨p,?_⟩,rfl⟩
    by_cases j : c = .acc
    · subst c
      exact .inr fun b => z ⟨p,b⟩
    · exact .inl j
  · rintro ⟨p,b⟩ f
    obtain ⟨d,r,m'⟩ := f .acc ((alternatives ..).mpr p)
    obtain ⟨q,z⟩ := (pooling ..).mp r
    obtain rfl := apart (kind e) n (types p) (types q) m'
    exact z.elim (fun j => j rfl) (fun j => j b)


def trial (k : Nat) : Graph Edge :=
  ⟨7,[(⟨⟨.pari,.exclusion⟩,.base⟩,7),
      (⟨⟨.pari,.reference .landmark⟩,.base⟩,k),
      (⟨⟨.upa,.measure 2 1⟩,.base⟩,19)]⟩

theorem example_mixed : Mixed (trial 7) ∧ ¬Mixed (trial 8) := by
  have m : Opportunity (trial 7) .acc :=
    (alternatives _ .sg _).mp ((separate.agrees _).mp rfl)
  have k : Active ⟨⟨.pari,.exclusion⟩,.base⟩ := ⟨(names ..).mpr (by decide),rfl⟩
  refine ⟨⟨m,⟨_,List.mem_cons_self,k,by decide⟩⟩,?_⟩
  exact fun z => Bool.noConfusion ((separate.agrees (canonical (trial 8) .sg .acc)).mpr
    ((alternatives _ _ _).mpr z.1))

theorem example_words :
    let e := Entry.ordinary "vṛkṣa" .masc
    separate.language false (trial 7) e 1 = ["vṛkṣam","vṛkṣāt","vṛkṣād"] ∧
    merged.language false (trial 7) e 1 = ["vṛkṣāt","vṛkṣād"] ∧
    separate.language false (trial 8) e 1 = ["vṛkṣāt","vṛkṣād"] ∧
    merged.language false (trial 8) e 1 = ["vṛkṣāt","vṛkṣād"] := by
  decide +kernel

end Panini.Whole.Particles
