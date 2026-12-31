import Panini.Whole.PairReader
import Panini.Whole.LocalWitness

/-!
# Verify a supplied structural path without searching the spelling inventory

Check case, membership of the plan, any pre-junction noun history, the
choice of boundary sound and the final inflection. The separate inverse
uses representative counts and returns every matching pronunciation.
-/

namespace Panini.Whole.Pairs
open Batch Nominal
open B063 (Count)
open Internal (Mode)

def limbOK (s : Bool) (x : Input) : Option Part → Bool
  | none => true
  | some (t,v,_) =>
    let a := t.2.1
    produce (firstRequest x) == some (t.1,a) &&
    a.suffix == B063.sup a.cas a.num &&
    Whole.Evidence.approve s a t.2.2 &&
    v == (⟨a.base,underlying a.gender a.cas a.num⟩ : Tail)

theorem limb_iff (s : Bool) (x : Input) (u : Option Part) :
    limbOK s x u = true ↔ Evidence x u := by
  have a (i t) : produce (firstRequest x) = some (i,t) ↔ Attached (firstRequest x) i t := by
    rw [← attached_iff,Option.mem_toList,Option.mem_def]
  cases u with
  | none => exact iff_of_true rfl trivial
  | some p =>
    simp only [limbOK,Evidence,Bool.and_eq_true,beq_iff_eq,a,Whole.Evidence.approve_iff,
      Resolved,Whole.Evidence.selection_iff s,and_assoc]

def linkOK (r : Mode) (u : Option Part) (b : String) :=
  match u with
  | none => r == Mode.bare && b == ""
  | some (_,v,e) => r != Mode.bare && (edges (text v)).contains (e,b)

theorem link_iff (s : Bool) (x : Input) (d : Reading)
    (a : Numbers x d) (u : Option Part) (b : String) :
    (limbOK s x u && linkOK d.mode u b) = true ↔
    Evidence x u ∧ (idOf u,b) ∈ initialOptions x.story d.n d.mode := by
  rw [Bool.and_eq_true,limb_iff]
  refine and_congr_right fun ev => ?_
  cases u with
  | none =>
    by_cases j : d.mode = .bare <;> simp [linkOK,initialOptions,idOf,j]
  | some p =>
    rcases p with ⟨t,v,e⟩
    have m := ((prePause s).realizes (firstRequest x) v).mpr ⟨t,ev⟩
    rw [firstOut s x d.n a.1,List.mem_singleton] at m
    by_cases j : d.mode = .bare <;> simp [linkOK,initialOptions,idOf,j,m,calculated]

def verify (s : Bool) (x : Input) (d : Reading) (h : History) (w : String) :=
  (readings x).contains d && (limbOK s x h.start && linkOK d.mode h.start h.pre) &&
  Whole.Evidence.replay s (finalRequest x d.mode) h.last h.tail && w == h.pre ++ h.tail

theorem replay_iff (s : Bool) (x : Input) (d : Reading) (h : History) (w : String) :
    verify s x d h w = true ↔ ((d,h),w) ∈ run s x := by
  simp only [verify,Bool.and_eq_true,List.contains_iff,readings_iff,
    Whole.Evidence.validates,sound_complete,beq_iff_eq,run_iff,Legal,Path,and_assoc]
  refine and_congr_right fun a => ?_
  have l := link_iff s x d a.1 h.start h.pre
  rw [Bool.and_eq_true] at l
  rw [← and_assoc,l,and_assoc]

def SiteProof (z : Story) (n : Count) : Option Edge → Prop
  | none => True
  | some .vowel => n = .sg
  | some .breath | some .lip =>
      n = .du ∧ Certified.Pause.Ru (ru (before z n)) ∧
      Certified.Pause.Visarga (vis (before z n)) ∧
      ∀ l, breathTest (before z n) l = true ↔ l = .visarga ∨ l = .upadhmaniya
  | some .nasal => n = .pl ∧ Certified.Sibilants.FinalMSpec contact ∧
      Certified.Consonants.wordNasalSpec (nasalSite .anusvara)
  | some .labial => n = .pl ∧ Certified.Sibilants.FinalMSpec contact ∧
      Certified.Consonants.wordNasalSpec (nasalSite (.bare .m))

theorem onsets (z : Story) (n : Count) (r : Mode) (e : Option Edge) (b : String)
    (k : (e,b) ∈ initialOptions z n r) : SiteProof z n e := by
  by_cases h : r = .bare
  · simp [initialOptions,h] at k
    rw [k.1]
    trivial
  cases n <;> simp [initialOptions,h,referenceEdge,traces] at k
  · rw [k.1]
    exact rfl
  · rcases k with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact ⟨rfl,both_breaths z⟩
  · rcases k with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ⟨rfl,(both_nasals _).mpr (.inl rfl)⟩
    · exact ⟨rfl,(both_nasals _).mpr (.inr rfl)⟩

-- connects: Panini.Whole.PairBoundary | Panini.Whole.PairRun | certified | Recheck both histories and account for the pronunciation choices represented by each spelling.
theorem certified (s : Bool) (x : Input) (d : Reading) (h : History) (w : String) :
    verify s x d h w = true ↔
    Legal x (d,h) w ∧ SiteProof x.story d.n (idOf h.start) := by
  rw [replay_iff,run_iff]
  exact (and_iff_left_of_imp fun p => onsets _ _ d.mode _ _ p.2.2.1).symm


abbrev Trail := Analysis × History
def build (s : Bool) (a : Analysis) :=
  (render s (sample a) a.2.mode).map fun t => ((a,t.1),t.2)
def atlas (s : Bool) := all.flatMap (build s)

theorem atlas_count (s : Bool) : (atlas s).length = 111 := by
  have h (a : Analysis) : (build s a).length = (spell a.1 a.2).length := by
    rw [build,List.length_map]
    exact (List.length_map (f := fun p : History × String => (idOf p.1.start,p.2))).symm.trans
      (congrArg List.length (projection s (sample a) a.2 (example_numbers a)))
  rw [atlas,List.length_flatMap,← census.2.2.1,List.length_flatMap]
  simp [Function.comp_def,h]

def explain (s : Bool) (w : String) :=
  (analyze w).flatMap fun a =>
    (render s (sample a) a.2.mode).filterMap fun p =>
      if p.2 == w then some (a,p.1) else none

theorem build_iff (s : Bool) (a : Analysis) (h : History) (w : String) :
    (a ∈ all ∧ (h,w) ∈ render s (sample a) a.2.mode) ↔
      verify s (sample a) a.2 h w = true := by
  rw [replay_iff,run_iff,Legal,Admits,and_iff_right (example_numbers a),
    render_iff _ _ _ _ _ (example_numbers a)]
  exact and_congr (enumerated a.1 a.2) Iff.rfl

theorem explain_iff (s : Bool) (a : Analysis) (h : History) (w : String) :
    (a,h) ∈ explain s w ↔ verify s (sample a) a.2 h w = true := by
  simp only [explain,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨b,m,⟨t,u⟩,g,k⟩
    split at k
    · next e =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj k)
      have z := ((recover ..).mp ((generates_sample s _ _).mp m)).2
      have q := (matches_iff ..).mp z
      exact (build_iff ..).mp ⟨(enumerated ..).mpr q.1,(beq_iff_eq.mp e : u = w) ▸ g⟩
    · contradiction
  · intro p
    have k := (build_iff ..).mpr p
    exact ⟨a,(generates_sample s a w).mpr ⟨h,(replay_iff ..).mp p⟩,
      (h,w),k.2,by simp⟩

theorem all_readings (s : Bool) (a : Analysis) (w : String) :
    a ∈ analyze w ↔ ∃ h, (a,h) ∈ explain s w := by
  simp only [explain_iff,replay_iff,generates_sample s,Gives]

end Panini.Whole.Pairs
