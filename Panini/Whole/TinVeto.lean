import Panini.Whole.TinSentence

namespace Panini.Whole.Tin
open Batch Certified SentenceAccent
open B183 (Contour Tone Treatment nighata realize)

/-!
# Two scopes for an exception

Compare the occurrence reading with a blanket veto. In the latter
model an exception at any site defeats every use of its parent rule
for this verb. Neither policy changes the tested local readings.
-/

def Veto (g : Ground) (f : Frame) (p : Contour) :=
  ∃ x, Site g f x ∧ ∃ s, Overrides s g ∧ Live s x p

def veto (g : Ground) (f : Frame) :=
  (sites g f).any fun x => (exceptions g).any fun s => enabled s x

theorem vetoed (g : Ground) (f : Frame) (p : Contour) :
    veto g f = true ↔ Veto g f p := by
  simp only [veto,Veto,List.any_eq_true,sites_iff,defeats,active _ _ p]

def Split (g : Ground) (f : Frame) (p : Contour) :=
  Available g f p ∧ Veto g f p

/-- A blanket veto can only lose a mandatory protection. It
requires at least two different positions in the spoken context. -/
theorem separate {g : Ground} {f : Frame} {p : Contour} (h : Split g f p) :
    (g = .nine ∨ g = .measure) ∧ action g = .retain ∧
    ∃ i < (surrounding (earlier f)).length, ∃ j < (surrounding (earlier f)).length,
      i ≠ j ∧ Live g (focus (earlier f) i) p ∧ Live g (focus (earlier f) j) p := by
  obtain ⟨⟨x,a,k,e⟩,y,b,s,h,l⟩ := h
  have d : x ≠ y := by
    rintro rfl
    exact e s h l
  by_cases z : localize g = true
  · have m : (g = .nine ∨ g = .measure) ∧ action g = .retain := by
      cases g <;> simp_all only [localize,Bool.false_eq_true,action,or_true,true_or,and_self]
    simp only [Site,if_pos z] at a b
    obtain ⟨i,r,rfl⟩ := a
    obtain ⟨j,t,rfl⟩ := b
    exact ⟨m.1,m.2,i,r,j,t,fun a => d (congrArg _ a),k,narrower h l⟩
  · simp only [Site,if_neg z] at a b
    exact (d (a.trans b.symm)).elim

def Uniform (c : Analysis) (f : Frame) (p : Contour) : Cause → Prop
  | .prior g => appeals g f p ∧ ¬ Veto g f p
  | .post i b => Behind f i b
  | .finalRule g => LateLive g c f p

def survives (f : Frame) : Cause → Bool
  | .prior g => !veto g f
  | _ => true

def blanket (c : Analysis) (f : Frame) := (evidence c f).filter (survives f)

theorem uniform (c : Analysis) (f : Frame) (p : Contour) (r : Cause) :
    r ∈ blanket c f ↔ Uniform c f p r := by
  rw [blanket,List.mem_filter,listed c f p]
  cases r with
  | prior g =>
    simp only [Holds,survives,Bool.not_eq_true',← Bool.not_eq_true,vetoed g f p,Uniform]
    by_cases v : Veto g f p
    · simp [v]
    · rw [undisturbed g f p (fun s e x a k => v ⟨x,a,s,e,k⟩)]
  | _ => simp [Holds,survives,Uniform]

theorem removal (c : Analysis) (f : Frame) (p : Contour) (r : Cause) :
    r ∈ evidence c f ∧ r ∉ blanket c f ↔
      ∃ g, r = .prior g ∧ Split g f p := by
  rw [blanket,List.mem_filter,listed c f p]
  cases r <;> simp [Holds,survives,vetoed _ _ p,Split]
  exact Or.inl

theorem necessary_iff (c : Analysis) (f : Frame) (p : Contour) :
    necessary (evidence c f) = true ↔
    necessary (blanket c f) = true ∨ ∃ g, Split g f p := by
  simp only [necessary,List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨r,h,k⟩
    by_cases b : r ∈ blanket c f
    · exact .inl ⟨r,b,k⟩
    · obtain ⟨g,_,t⟩ := (removal c f p r).mp ⟨h,b⟩
      exact .inr ⟨g,t⟩
  · rintro (⟨r,h,k⟩|⟨g,a,b⟩)
    · exact ⟨r,(List.mem_filter.mp h).1,k⟩
    · exact ⟨.prior g,(listed c f p _).mpr a,(separate ⟨a,b⟩).2.1⟩


def alternative (c : Analysis) (f : Frame) (p : Contour) :=
  choices (proposes f p) (blanket c f)

def Dispute (c : Analysis) (f : Frame) (p : Contour) :=
  (∃ g, Split g f p) ∧ ¬ ∃ r, Uniform c f p r ∧ treatment r = .retain

theorem retains (xs : List Cause) (base : Bool) (h : necessary xs = true) :
    choices base xs = [true] := by simp [choices,h]

theorem agreement (c : Analysis) (f : Frame) (p : Contour)
    (h : ¬ Dispute c f p) : resolve c f p = alternative c f p := by
  by_cases e : ∃ g, Split g f p
  · have a : necessary (blanket c f) = true := by
      simp only [necessary,List.any_eq_true,uniform c f p,beq_iff_eq]
      exact Classical.byContradiction fun b => h ⟨e,b⟩
    exact (retains _ _ ((necessary_iff c f p).mpr (.inl a))).trans (retains _ _ a).symm
  · have k : blanket c f = evidence c f := by
      apply List.filter_eq_self.mpr
      intro r hr
      have z : r ∈ blanket c f := by
        apply Classical.byContradiction
        intro u
        obtain ⟨g,_,t⟩ := (removal c f p r).mp ⟨hr,u⟩
        exact e ⟨g,t⟩
      exact (List.mem_filter.mp z).2
    rw [resolve,alternative,k]

theorem disagreement (c : Analysis) (f : Frame) (p : Contour)
    (h : Dispute c f p) :
    resolve c f p = [true] ∧ false ∈ alternative c f p := by
  refine ⟨retains _ _ ((necessary_iff c f p).mpr (.inr h.1)),?_⟩
  rw [alternative,choice,if_neg (by decide)]
  obtain ⟨g,e,_⟩ := h.1
  refine ⟨(proposal ..).mpr (inside e),?_⟩
  simp only [ne_eq,necessary,List.any_eq_true,uniform c f p,beq_iff_eq]
  exact h.2

theorem disputed (c : Analysis) (f : Frame) (p : Contour) :
    resolve c f p ≠ alternative c f p ↔ Dispute c f p := by
  constructor
  · intro e
    exact Classical.byContradiction fun h => e (agreement c f p h)
  · intro h e
    obtain ⟨u,k⟩ := disagreement c f p h
    simp [← e,u] at k


def SameSounds (c : Analysis) (f : Frame) (p : Contour) :=
  ∀ u, u ∈ tones c f p ↔ u ∈ (alternative c f p).map (pitch p)

theorem flat (p : Contour) : p = nighata p ↔ ∀ t ∈ p, t = .anudatta := by
  simp [nighata,List.eq_replicate_iff]

/-- With a non-low vowel the blanket policy gives one decisive
test. It permits a completely lowered form the local policy forbids. -/
theorem distinguishes (c : Analysis) (f : Frame) (p : Contour) :
    ¬ SameSounds c f p ↔ Dispute c f p ∧ ∃ t ∈ p, t ≠ .anudatta := by
  constructor
  · intro h
    have d : Dispute c f p := by
      apply Classical.byContradiction
      intro k
      apply h
      intro u
      rw [tones,agreement c f p k]
    refine ⟨d,?_⟩
    apply Classical.byContradiction
    intro a
    have k : p = nighata p := (flat p).mpr (by simpa using a)
    have same (b : Bool) : pitch p b = p := by cases b; exact k.symm; rfl
    obtain ⟨r,l⟩ := disagreement c f p d
    apply h
    intro u
    rw [tones,r,List.map_singleton,List.mem_singleton,same,List.mem_map]
    exact ⟨fun e => ⟨false,l,(same _).trans e.symm⟩,
      fun ⟨b,_,e⟩ => e.symm.trans (same b)⟩
  · rintro ⟨d,t,a,k⟩ h
    obtain ⟨r,l⟩ := disagreement c f p d
    have u := (h (pitch p false)).mpr (List.mem_map_of_mem l)
    rw [tones,r,List.map_singleton,List.mem_singleton] at u
    exact k ((flat p).mp u.symm t a)

end Panini.Whole.Tin
