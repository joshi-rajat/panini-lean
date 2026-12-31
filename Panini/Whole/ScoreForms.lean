import Panini.Whole.StakeContest

/-!
# Reading off score constraints without inspecting rule histories

At a fixed count, the two relevant cases cannot produce a common
surface form. Use this separation to recover a decision from a
successful word alone, and to disprove a decision from its absence.
-/

namespace Panini.Whole.Cases.Test
open Batch
open B063 (Case Count)

theorem eq_plan {I : Type} {p q : Test I}
    (h : ∀ i n c, p.plan.permits i n c ↔ q.plan.permits i n c) :
    p.plan = q.plan := by
  have predicate : p.plan.permits = q.plan.permits :=
    funext fun i => funext fun n => funext fun c => propext (h i n c)
  change (Construction.mk _ _ _ : Construction I) = Construction.mk _ _ _
  rw [Construction.mk.injEq]
  refine ⟨?_,predicate⟩
  funext i n
  apply List.filter_congr
  intro c _
  rw [Bool.eq_iff_iff,p.agrees,q.agrees]
  exact h i (count n) c

end Panini.Whole.Cases.Test

namespace Panini.Whole.Stake
open Batch Cases Nouns Certified.Genitives
open B063 (Case Count)

theorem equal_plans {w : Scores} (k : Faithful w) :
    (contest.ranked w).plan = reference.plan := Test.eq_plan (faithful k)

def Emits (p : Test Frame) (s : Bool) (e : Entry) (k : Nat) (f : Frame) (u : String) :=
  u ∈ (grammar p.plan s).outputs ⟨f,e,k⟩

theorem spellings (p : Test Frame) (s : Bool) (e : Entry) (k : Nat) (f : Frame) (u : String)
    {n : Count} (m : Nominal.Numbered k n) :
    Emits p s e k f u ↔ ∃ c, p.plan.permits f n c ∧ Form s e k c u := by
  have h (c : Case) : (∃ x h, (((c,n),x,h),u) ∈ (grammar p.plan s).run ⟨f,e,k⟩) ↔
      p.plan.permits f n c ∧ Form s e k c u := by
    rw [inverse,read_iff,Form,Nouns.reverse]
    constructor
    · rintro ⟨_,a,r⟩
      exact ⟨r,n,m,a⟩
    · rintro ⟨r,d,v,a⟩
      obtain rfl := Construction.number_unique m v
      exact ⟨m,a,r⟩
  simp only [← h]
  rw [Emits,Pass.outputs,List.mem_map]
  constructor
  · rintro ⟨⟨⟨⟨c,d⟩,x,t⟩,_⟩,j,rfl⟩
    have a := (full p.plan s _ _ _ _ _).mp j
    obtain rfl := Construction.number_unique m a.1.2.1
    exact ⟨c,x,t,j⟩
  · rintro ⟨c,x,t,j⟩
    exact ⟨(((c,n),x,t),u),j,rfl⟩

theorem detects {s : Bool} {e : Entry} {k : Nat} {c : Case} {u : String}
    (a : c = .gen ∨ c = .acc) (m : Form s e k c u) (f : Frame) (w : Scores) :
    Emits (contest.ranked w) s e k f u ↔ Result w f c := by
  obtain ⟨n,h,_⟩ := (form_iff ..).mp m
  rw [spellings _ _ _ _ _ _ h]
  simp only [result]
  constructor
  · rintro ⟨d,r,b⟩
    rcases a with rfl|rfl <;> rcases permitted r with rfl|rfl
    · exact r
    · exact (separate m b).elim
    · exact (separate b m).elim
    · exact r
  · exact fun r => ⟨c,r,m⟩

theorem two_forms (s : Bool) (e : Entry) (k : Nat) (a : e.Available) (h : 0 < k) :
    ∃ x y, Form s e k .gen x ∧ Form s e k .acc y ∧ x ≠ y := by
  have realizable (c : Case) : ∃ x, Form s e k c x := by
    obtain ⟨t,w,q⟩ := ((inflect s).progress ⟨e,c,k⟩).mp ⟨a,h⟩
    exact ⟨w,((inflect s).realizes _ _).mpr ⟨t,q⟩⟩
  obtain ⟨x,i⟩ := realizable .gen
  obtain ⟨y,j⟩ := realizable .acc
  exact ⟨x,y,i,j,fun v => separate i (v.symm ▸ j)⟩

end Panini.Whole.Stake
