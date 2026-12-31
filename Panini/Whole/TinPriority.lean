import Panini.Whole.TinFocus

namespace Panini.Whole.Tin
open Batch Certified SentenceAccent
open B183 (Contour Tone Treatment nighata realize)

/-- A partial order on competing grounds, prior to taking the
independent contributions together. -/
inductive Overrides : Ground → Ground → Prop where
  | praise : Overrides .contact .measure
  | gap : Overrides .prefixGap .measure
  | command : Overrides .qualified .command
  | hanta : Overrides .exhortation .nine

def exceptions : Ground → List Ground
  | .measure => [.contact,.prefixGap]
  | .command => [.qualified]
  | .nine => [.exhortation]
  | _ => []

theorem defeats (s g : Ground) : s ∈ exceptions g ↔ Overrides s g := by
  constructor
  · cases g <;> simp [exceptions]
    all_goals intro h
    all_goals first | subst s; constructor | rcases h with rfl | rfl <;> constructor
  · intro h
    cases h <;> decide

theorem ordered {s g : Ground} (h : Overrides s g) : number g < number s := by
  cases h <;> decide

/-- No special rule can revoke protection in a frame where its
own broader rule could not have granted it. -/
theorem narrower {s g : Ground} (h : Overrides s g) {f : Frame} {p : Contour} :
    Live s f p → Live g f p := by
  cases h
  · rintro ⟨u,a,⟨w,ws,e,k,d,_⟩,_⟩
    dsimp only at e
    exact ⟨p,a,⟨w,.inl (by simp [e]),k,d⟩,rfl⟩
  · rintro ⟨u,a,⟨v,vs,e,_,pre,w,rest,b,_,_,k,d,_⟩,_⟩
    dsimp only at e
    exact ⟨p,a,⟨w,.inl (by simp [e,b]),k,d⟩,rfl⟩
  · rintro ⟨u,a,b,_⟩
    exact ⟨p,a,b,rfl⟩
  · rintro ⟨u,a,_,_,⟨w,l,d,b,e⟩,_⟩
    exact ⟨p,a,⟨w,l,d,b,.inr (.inr (.inl e))⟩,rfl⟩

/-- Compare protections at individual occurrences where the
exception can depend on which occurrence licensed the rule. -/
def localize : Ground → Bool
  | .nine | .measure => true
  | _ => false

def Site (g : Ground) (f x : Frame) : Prop :=
  if localize g then
    ∃ i < (surrounding (earlier f)).length, x = focus (earlier f) i
  else x = if g = .silentKim then f else earlier f

def sites (g : Ground) (f : Frame) : List Frame :=
  if localize g then
    (List.range (surrounding (earlier f)).length).map (focus (earlier f))
  else [if g = .silentKim then f else earlier f]

theorem sites_iff (g : Ground) (f x : Frame) : x ∈ sites g f ↔ Site g f x := by
  unfold sites Site
  split
  · simp only [List.mem_map,List.mem_range,eq_comm]
  · simp

theorem location {g : Ground} {f x : Frame} (h : Site g f x) :
    Candidate x ↔ Candidate f := by
  unfold Site at h
  split at h
  · obtain ⟨_,_,rfl⟩ := h
    rw [candidate_focus,candidate_earlier]
  · rw [h]
    split <;> rfl

def Available (g : Ground) (f : Frame) (p : Contour) :=
  ∃ x, Site g f x ∧ Live g x p ∧ ∀ s, Overrides s g → ¬ Live s x p

def wins (g : Ground) (f : Frame) :=
  (sites g f).any fun x => enabled g x && !(exceptions g).any (fun s => enabled s x)

theorem winner (g : Ground) (f : Frame) (p : Contour) :
    wins g f = true ↔ Available g f p := by
  simp only [wins,Available,List.any_eq_true,sites_iff,Bool.and_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,active _ _ p,defeats,not_exists,not_and]

theorem inside {g : Ground} {f : Frame} {p : Contour} (h : Available g f p) :
    Candidate f := by
  obtain ⟨x,a,h,_⟩ := h
  exact (location a).mp (candidate_of_live h)

def appeals (g : Ground) (f : Frame) (p : Contour) :=
  Live g (if g = .silentKim then f else earlier f) p

theorem link_law (g : Ground) (a : localize g = true) (f : Frame) (p : Contour) :
    Live g f p ↔ ∃ i < (surrounding f).length, Live g (focus f i) p := by
  cases g <;> try contradiction
  all_goals
    simp only [Live,law,ParticleAccent,Measure,Keeps,candidate_focus]
    rw [witness f]
    exact ⟨fun ⟨u,b,⟨i,t,c⟩,e⟩ => ⟨i,t,u,b,c,e⟩,
      fun ⟨i,t,u,b,c,e⟩ => ⟨u,b,⟨i,t,c⟩,e⟩⟩

theorem exhaustive (g : Ground) (f : Frame) (p : Contour) :
    appeals g f p ↔ ∃ x, Site g f x ∧ Live g x p := by
  unfold appeals Site
  by_cases a : localize g = true
  · have b : g ≠ .silentKim := by intro e; subst g; contradiction
    rw [if_neg b,link_law g a]
    simp only [if_pos a]
    exact ⟨fun ⟨i,t,h⟩ => ⟨_,⟨i,t,rfl⟩,h⟩,fun ⟨_,⟨i,t,rfl⟩,h⟩ => ⟨i,t,h⟩⟩
  · simp [a]

theorem undisturbed (g : Ground) (f : Frame) (p : Contour)
    (b : ∀ s, Overrides s g → ∀ x, Site g f x → ¬ Live s x p) :
    Available g f p ↔ appeals g f p := by
  rw [exhaustive]
  exact ⟨fun ⟨x,a,c,_⟩ => ⟨x,a,c⟩,fun ⟨x,a,c⟩ => ⟨x,a,c,fun s h => b s h x a⟩⟩

end Panini.Whole.Tin
