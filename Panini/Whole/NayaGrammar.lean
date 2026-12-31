import Panini.Whole.NayaCommand

/-!
# Exact commands with a record of the four individual decisions

The reference text is tabulated separately in output. Each legal
trace has an explicit agreement, stem history and retroflexion site.
-/

namespace Panini.Whole.Naya
open Batch Certified
open B018 (Pada)

def Evidence (x : Input) (t : Trace) (w : String) :=
  Eligible x ∧ Permits x t.choice ∧ Records x t.reasons ∧
  Scope x t.choice ∧ History x.pre t.choice ∧ t.before = body t.choice ∧
  ¬ClusterChanges.ImperativeSpec (restore x.pre x.id x.id) ∧
  (ClusterChanges.RestoredSpec (restore x.pre x.id x.id) ↔ Retracts x.pre) ∧
  w = output x.pre t.choice

theorem build (x : Input) (p : Pada) (a : Eligible x) (j : Permits x p) :
    Evidence x (expected x p) (output x.pre p) :=
  ⟨a,j,(records ..).mpr rfl,in_scope _ a _,(stem ..).2,rfl,
   (prior ..).1,(prior ..).2,rfl⟩

theorem evidence (x : Input) (t : Trace) (w : String) :
    Evidence x t w ↔ Eligible x ∧ Permits x t.choice ∧
      t = expected x t.choice ∧ w = output x.pre t.choice := by
  constructor
  · rintro ⟨h,j,k,_,_,u,_,_,v⟩
    refine ⟨h,j,?_,v⟩
    cases t
    simp only [expected,Trace.mk.injEq,true_and]
    exact ⟨(records ..).mp k,u⟩
  · rintro ⟨a,b,c,d⟩
    simpa only [← c,← d] using build x t.choice a b

-- connects: Panini.Whole.NayaCore | Panini.Whole.NayaVoice | exact | Every proposed command trace agrees with the licensed series, the four decisions, the stem and the prefixed spelling.
theorem exact (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Evidence x t w := by
  rw [evidence]
  by_cases h : Eligible x
  · rw [enumerate x h,List.mem_map]
    simp only [voices,put,Prod.mk.injEq,h,true_and]
    constructor
    · rintro ⟨p,k,rfl,rfl⟩
      exact ⟨k,rfl,rfl⟩
    · exact fun ⟨k,a,b⟩ => ⟨_,k,a.symm,b.symm⟩
  · simp [run,if_neg (mt (accepted x).mp h),h]

theorem alternatives (x : Input) :
    series x = [.parasmai] ∨ series x = [.atmane] ∨ series x = [.parasmai,.atmane] := by
  unfold series
  split
  · split <;> simp
  · simp

def grammar : Pass Input Trace String where
  accepts := Eligible
  allows := Evidence
  run := run
  checked := exact
  progress x := by
    constructor
    · intro h
      have j : ∃ p, p ∈ series x := by
        rcases alternatives x with e|e|e <;> rw [e] <;> simp
      obtain ⟨p,k⟩ := j
      exact ⟨_,_,build _ p h ((voices ..).mp k)⟩
    · exact fun ⟨_,_,a⟩ => a.1

theorem outputs (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Eligible x ∧ ∃ p, Permits x p ∧ w = output x.pre p := by
  rw [Pass.realizes]
  change (∃ t, Evidence x t w) ↔ _
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨a,b,_,d⟩ := (evidence ..).mp h
    exact ⟨a,_,b,d⟩
  · rintro ⟨a,p,b,rfl⟩
    exact ⟨_,build _ _ a b⟩

theorem all_words (x : Input) (a : Eligible x) :
    grammar.outputs x = (series x).map (output x.pre) := by
  change (run x).map Prod.snd = _
  rw [enumerate x a,List.map_map]
  rfl

theorem no_words (x : Input) (h : ¬Eligible x) : grammar.outputs x = [] := by
  change (run x).map Prod.snd = []
  rw [run,if_neg (mt (accepted x).mp h)]
  rfl

end Panini.Whole.Naya
