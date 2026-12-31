import Panini.Whole.RegionClan

/-!
# Can an observer recover the ranking of territorial grants?

Vary only the order of the seven trials of RegionClan. Each ordering
is a counterfactual experiment, not a claim about Sanskrit. Retain the
fixed grant conditions, including the exclusion in 4.1.171, and all
subsequent loss rules. Observe the marked list before realization.
-/

namespace Panini.Whole.RegionOrder
open RegionClan Certified

/-- Test a proposal before it receives its technical name. -/
def grant (x : Request) (g : Route) :=
  if g = .ordinary then trial x g else Lineage.confirmed (derivative x g)

-- connects: Panini.Certified.Lineage | Panini.Whole.RegionClan | grant_iff | Test the six source grants before assigning the technical name, alongside the separate descent use of kuru.
theorem grant_iff (x : Request) (g : Route) : grant x g = true ↔ Fits x g := by
  by_cases e : g = .ordinary
  · rw [grant,if_pos e,trial_iff]
  · rw [grant,if_neg e,Lineage.confirmed_iff,Fits,if_neg e]

def pick (x : Request) (l : List Route) : Option Route :=
  if 0 < x.number then l.find? (grant x) else none

theorem standard (x : Request) : pick x order = choose x := by
  have e : grant x = trial x := by
    funext g
    rw [Bool.eq_iff_iff,grant_iff,trial_iff]
  rw [pick,e,choose]

theorem member (g : Route) : g ∈ order := by cases g <;> decide

theorem valid {x : Request} {l : List Route} {g : Route} (p : pick x l = some g) :
    0 < x.number ∧ Fits x g := by
  unfold pick at p
  split at p
  · exact ⟨by assumption,(grant_iff ..).mp (List.find?_some p)⟩
  · contradiction

theorem possible (x : Request) (g : Route) :
    (∃ l, l.Perm order ∧ pick x l = some g) ↔ 0 < x.number ∧ Fits x g := by
  constructor
  · rintro ⟨_,_,h⟩
    exact valid h
  · rintro ⟨n,h⟩
    exact ⟨_,(List.perm_cons_erase (member g)).symm,by
      simp [pick,n,(grant_iff ..).mpr h]⟩

theorem same_domain (x : Request) {l : List Route} (p : l.Perm order) :
    (pick x l).isSome = true ↔ Domain x := by
  have eq : (pick x l).isSome = true ↔ (pick x order).isSome = true := by
    by_cases h : 0 < x.number
    · simp only [pick,if_pos h,List.find?_isSome,p.mem_iff]
    · simp [pick,h]
  rw [eq,standard]
  have h := introduce.progress x
  change Domain x ↔ ∃ (t : Event) (m : Stage), Wins x m.2 ∧ m.1 = x ∧ t = event x m.2 at h
  rw [h]
  constructor
  · intro b
    obtain ⟨g,m⟩ := Option.isSome_iff_exists.mp b
    exact ⟨_,(x,g),(choose_iff ..).mp m,rfl,rfl⟩
  · rintro ⟨t,m,w,_⟩
    exact Option.isSome_iff_exists.mpr ⟨_,(choose_iff ..).mpr w⟩

def observe (x : Request) (l : List Route) :=
  (pick x l).map fun g => (edit x g).2

theorem reference (x : Request) (y : List String) :
    observe x order = some y ↔ y ∈ grammar.outputs x := by
  rw [observe,standard,forms]
  constructor
  · cases h : choose x with
    | none => simp
    | some g =>
      intro eq
      have w := (choose_iff ..).mp h
      have e : (edit x g).2 = y := Option.some.inj eq
      exact ⟨g,(edit x g).1,w,(edit_iff w.2.1 ..).mp (by rw [← e])⟩
  · rintro ⟨g,b,w,e⟩
    rw [(choose_iff ..).mpr w]
    change some (edit x g).2 = some y
    exact congrArg some (congrArg Prod.snd ((edit_iff w.2.1 ..).mpr e).symm)

end Panini.Whole.RegionOrder
