import Panini.Whole.DivSpan
import Panini.Whole.Observation
import Panini.Whole.ScoreErrors

/-!
# Can the priority experiment be repeated with an actual particle?

Hold the word prati and the token and action identifiers fixed.
Change its interpretation, then the register. Compare sets of output
spellings using the previous four-rule contest without supplying any
preverbs to the test scenes.
-/

namespace Panini.Whole.DivSpan
open Batch Stack Cases Certified Genitives
open B063 (Case Count)
open Nouns

theorem transfer (p : Test Genitives.Frame) (s : Bool) (e : Entry) (k : Nat)
    (x : Scene) (w : String) :
    w ∈ (setup p).language s x e k ↔ Aligned x ∧ Stake.Emits p s e k (frame x) w := by
  change _ ↔ Aligned x ∧ w ∈ p.language s (frame x) e k
  simp only [Test.generated,Test.realized_iff,setup_iff]
  exact ⟨fun ⟨c,n,h,t,a,m⟩ => ⟨a,c,n,h,t,m⟩,fun ⟨a,c,n,h,t,m⟩ => ⟨c,n,h,t,a,m⟩⟩

theorem words (s : Bool) (e : Entry) (k : Nat) (x : Scene) (w : String) :
    w ∈ test.language s x e k ↔
      ∃ c, Allowed x c ∧ ∃ n, Nominal.Numbered k n ∧ (e,c,n) ∈ Unknown.identify w := by
  simp only [Test.generated,Test.realized_iff,permits,Unknown.identify_iff]
  exact ⟨fun ⟨c,n,h,t,m⟩ => ⟨c,m,n,h,t⟩,fun ⟨c,m,n,h,t⟩ => ⟨c,n,h,t,m⟩⟩

theorem total (s : Bool) (e : Entry) (k : Nat) (x : Scene) :
    (grammar test.plan s).run ⟨x,e,k⟩ ≠ [] ↔
      e.Available ∧ 0 < k ∧ Aligned x ∧ Direct x := by
  rw [Nouns.total,Nouns.Valid,Alternating.has_number]
  simp only [permits,Allowed]
  apply and_congr_right'
  constructor
  · rintro ⟨n,c,m,a,d,_⟩
    exact ⟨⟨n,m⟩,a,d⟩
  · rintro ⟨⟨n,m⟩,a,d⟩
    by_cases h : Deal x
    · by_cases b : x.text = .brahmana
      · exact ⟨n,.acc,m,a,d,.inr ⟨rfl,.inr (.inr b)⟩⟩
      · exact ⟨n,.gen,m,a,d,.inl ⟨rfl,h,.inr b⟩⟩
    · exact ⟨n,.acc,m,a,d,.inr ⟨rfl,.inl h⟩⟩

def trial (f : B017.Frame) (r : Genitives.Register) : Scene :=
  {event := 1, before := [{word := "prati",sense := f,related := [1]}], after := [],
    text := r, sense := .trade, argument := ⟨⟨1,2,.object⟩,[]⟩}

def exampleAt : Stake.Scene → Scene
  | .plain => trial (.reference .landmark) .ordinary
  | .prefixed => trial .other .ordinary
  | .text => trial (.reference .landmark) .brahmana

def gold : Stake.Scene → Genitives.Frame
  | .plain => Stake.first
  | .prefixed => Stake.second
  | .text => Stake.third

theorem prepared (j : Stake.Scene) : Aligned (exampleAt j) ∧
    frame (exampleAt j) = gold j ∧ DivObject (gold j) ∧ Stake.scene (gold j) = j := by
  cases j <;> exact ⟨(placement _).mp rfl,rfl,(Stake.appropriate ..).1,rfl⟩

def Included (p q : Test Scene) :=
  ∀ s e k x, p.language s x e k ⊆ q.language s x e k

theorem lift_inclusion {p q : Test Genitives.Frame} (h : Stake.Subset p q) :
    Included (setup p) (setup q) := by
  intro s e k x w m
  obtain ⟨a,i⟩ := (transfer ..).mp m
  exact (transfer ..).mpr ⟨a,h _ _ _ _ _ i⟩

theorem check (w : Stake.Scores) (j : Stake.Scene) {s : Bool} {e : Entry} {k : Nat}
    {c : Case} {u : String} (b : c = .gen ∨ c = .acc) (h : Stake.Form s e k c u) :
    u ∈ (ranked w).language s (exampleAt j) e k ↔
      (c = .gen ∧ Stake.gen w j) ∨ (c = .acc ∧ Stake.acc w j) := by
  obtain ⟨a,r,v,i⟩ := prepared j
  rw [ranked,transfer,and_iff_right a,r,Stake.detects b h,Stake.outcomes w v,i]


-- connects: Panini.Whole.DivSpan | Panini.Whole.ScoreErrors | exhaustive_tests | Any inclusion between score policies holds on all placed tokens exactly when it holds for both case probes at all three test readings.
theorem exhaustive_tests (p q : Stake.Scores) :
    Included (ranked p) (ranked q) ↔ Stake.Subset (Stake.contest.ranked p) (Stake.contest.ranked q) := by
  refine ⟨fun z => (Stake.contains_every ..).mpr ?_,lift_inclusion⟩
  intro j
  have u (w : Stake.Scores) :
      "dhanasya" ∈ (ranked w).language false (exampleAt j) Stake.gold 1 ↔ Stake.gen w j := by
    simpa using check w j (.inl rfl) Stake.examples.1
  have v (w : Stake.Scores) :
      "dhanam" ∈ (ranked w).language false (exampleAt j) Stake.gold 1 ↔ Stake.acc w j := by
    simpa using check w j (.inr rfl) Stake.examples.2
  exact ⟨fun h => (u _).mp (z _ _ _ _ ((u _).mpr h)),
    fun h => (v _).mp (z _ _ _ _ ((v _).mpr h))⟩

theorem agrees {w : Stake.Scores} (p : Stake.Faithful w) : (ranked w).plan = test.plan :=
  Test.eq_plan fun x n c => (scored p x n c).trans (permits x n c).symm

theorem directions (w : Stake.Scores) :
    (Included (ranked w) test ↔ Stake.Safe w) ∧ (Included test (ranked w) ↔ Stake.Covers w) := by
  have d := agrees Stake.standard
  have t := Stake.equal_plans Stake.standard
  have e := exhaustive_tests w (Stake.scores 0 1 1 2)
  have f := exhaustive_tests (Stake.scores 0 1 1 2) w
  unfold Included Test.language Stake.Subset Stake.Emits at e f
  rw [d,t] at e f
  exact ⟨e.trans (Stake.safe w),f.trans (Stake.covers w)⟩

def Probe (p : Test Scene) (s : Bool) (e : Entry) (k : Nat) (u v : String) :=
  v ∉ p.language s (exampleAt .plain) e k ∧
    v ∈ p.language s (exampleAt .prefixed) e k ∧ u ∉ p.language s (exampleAt .text) e k

theorem probes (w : Stake.Scores) {s : Bool} {e : Entry} {k : Nat} {u v : String}
    (f : Stake.Form s e k .gen u) (g : Stake.Form s e k .acc v) :
    Probe (ranked w) s e k u v ↔ Stake.Faithful w := by
  rw [Probe,check w _ (.inr rfl) g,check w _ (.inr rfl) g,check w _ (.inl rfl) f]
  simp [Stake.gen,Stake.acc,Stake.Faithful]
  omega

def Same (w : Stake.Scores) (x : Scene) :=
  ∀ s e k, (grammar (ranked w).plan s).run ⟨x,e,k⟩ = (grammar test.plan s).run ⟨x,e,k⟩

theorem recovers (w : Stake.Scores) : (∀ x, Same w x) ↔ Stake.Faithful w := by
  constructor
  · intro h
    rw [← probes w Stake.examples.1 Stake.examples.2]
    have k := (probes _ Stake.examples.1 Stake.examples.2).mpr Stake.standard
    unfold Same at h
    unfold Probe Test.language Pass.outputs at k ⊢
    rw [agrees Stake.standard] at k
    simp only [h]
    exact k
  · intro h x s e k
    rw [agrees h]

theorem local_history (p : Test Genitives.Frame) (s : Bool) (e : Entry) (k : Nat)
    (x : Scene) (v : Aligned x) :
    (grammar (setup p).plan s).run ⟨x,e,k⟩ =
    (grammar p.plan s).run ⟨frame x,e,k⟩ := by
  have rows : (setup p).plan.rows x = p.plan.rows (frame x) := by
    funext n
    simp only [Test.plan]
    apply List.filter_congr
    intro c _
    rw [Bool.eq_iff_iff,Test.agrees,Test.agrees]
    exact (setup_iff p x _ c).trans (and_iff_right v)
  have q : queries (setup p).plan ⟨x,e,k⟩ = queries p.plan ⟨frame x,e,k⟩ := by
    simp only [queries,rows]
    rfl
  simp only [grammar,Pass.chain,selection,q]

theorem fails_closed (p : Test Genitives.Frame) (s : Bool) (e : Entry) (k : Nat)
    (x : Scene) (h : ¬Aligned x) :
    (grammar (setup p).plan s).run ⟨x,e,k⟩ = [] := by
  apply Classical.byContradiction
  intro z
  obtain ⟨_,n,c,_,t⟩ := (Nouns.total ..).mp z
  exact h ((setup_iff ..).mp t).1

theorem two_fail (x y : Scene) :
    ∃ w, ¬ (∀ z, Same w z) ∧ Same w x ∧ Same w y := by
  obtain ⟨w,r,p,q⟩ := Stake.insufficient (frame x) (frame y)
  have transferHist (v : Scene) (b : Stake.SameAt w (frame v)) : Same w v := by
    intro s e k
    unfold ranked test
    by_cases c : Aligned v
    · rw [local_history _ _ _ _ _ c,local_history _ _ _ _ _ c,b]
    · rw [fails_closed _ _ _ _ _ c,fails_closed _ _ _ _ _ c]
  exact ⟨w,fun i => r ((Stake.correct_iff _).mpr ((recovers _).mp i)),transferHist x p,transferHist y q⟩

end Panini.Whole.DivSpan
