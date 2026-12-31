import Panini.Whole.CompoundUse

/-!
# When a word cannot distinguish the internal bracketing

The two analyses must be for the same ordered lexical input. Within
the unchanged-boundary fragment, either all full parses reach a given
inflection history or none does. Compute the outer inflection once and
share its list. Keep each distinct tree paired with the result.
-/

namespace Panini.Whole.CompoundText
open Batch Grammar Nested
open Construction (Path)
open B063 (Count Case)

theorem same_head {a b : Tree} (e : a.tokens = b.tokens) : a.head = b.head := by
  have h := congrArg List.getLast? e
  rw [last a,last b] at h
  simpa [List.getLast?_append] using h

theorem same_build {i : Input} {a b : Tree} (p : Analysis i a) (q : Analysis i b) :
    build i.lexicon i.context a = build i.lexicon i.context b := by
  have e := p.2.1.trans q.2.1.symm
  have h (x : Piece) :
      build i.lexicon i.context a = some x ↔ build i.lexicon i.context b = some x := by
    rw [build_iff,build_iff,and_iff_right p.2.2.1,and_iff_right q.2.2.1,flat_eq e,e]
  cases m : build i.lexicon i.context a with
  | some x => exact ((h _).mp m).symm
  | none =>
    cases k : build i.lexicon i.context b with
    | none => rfl
    | some y =>
      have t := (h _).mpr k
      rw [m] at t
      contradiction

theorem same_issue {i : Input} {a b : Tree} (p : Analysis i a) (q : Analysis i b) (s : Bool) :
    issue s i a = issue s i b := by
  have e := p.2.1.trans q.2.1.symm
  unfold issue request target
  rw [same_build p q,same_head e,frame_eq e]

theorem path_iff (s : Bool) (i : Input) (a : Tree) (h : Path) (w : String) :
    ((a,h),w) ∈ run s i ↔ Analysis i a ∧ (h,w) ∈ issue s i a := by
  simp only [run,List.mem_flatMap,List.mem_map,Prod.mk.injEq,analysis_iff]
  constructor
  · rintro ⟨_,k,⟨_,_⟩,e,⟨rfl,rfl⟩,rfl⟩
    exact ⟨k,e⟩
  · exact fun ⟨k,e⟩ => ⟨a,k,(h,w),e,⟨rfl,rfl⟩,rfl⟩

theorem invisible {i : Input} {a b : Tree} (p : Analysis i a) (q : Analysis i b)
    (s : Bool) (h : Path) (w : String) :
    ((a,h),w) ∈ run s i ↔ ((b,h),w) ∈ run s i := by
  rw [path_iff,path_iff,and_iff_right p,and_iff_right q,same_issue p q]

def shared (s : Bool) (i : Input) :=
  let ts := fast i.context i.tokens
  let results := match ts with
    | [] => []
    | a :: _ => issue s i a
  ts.flatMap fun t => results.map fun z => ((t,z.1),z.2)

theorem shared_eq (s : Bool) (i : Input) : shared s i = run s i := by
  unfold shared run
  cases e : fast i.context i.tokens with
  | nil => rfl
  | cons a rest =>
    change ((a :: rest).map _).flatten = ((a :: rest).map _).flatten
    apply congrArg List.flatten
    apply List.map_congr_left
    intro t m
    have p := (analysis_iff i a).mp (by rw [e]; exact List.mem_cons_self)
    have q := (analysis_iff i t).mp (by rw [e]; exact m)
    simp only [same_issue p q]

theorem end_to_end (s : Bool) (i : Input) (t : Tree) (c : Case) (n : Count) (w : String) :
    (∃ x h, ((t,(c,n),x,h),w) ∈ shared s i) ↔
      Eligible i t ∧ n = t.head.number ∧ c = row (target i t) ∧
      (c,n) ∈ Paradigm.analyze (flat i.lexicon t).stem (flat i.lexicon t).gender w := by
  rw [shared_eq]
  have m (x h) : ((t,(c,n),x,h),w) ∈ run s i ↔ Eligible i t ∧
      (((c,n),x,h),w) ∈ (test.plan.derive s).run (query i t) := by
    rw [run_iff,test.plan.history_iff]
    rfl
  simp only [m,exists_and_left,test.plan.readback,permits]
  refine and_congr_right fun a => ?_
  have v : Nominal.Numbered i.count n ↔ n = t.head.number :=
    ⟨fun k => Construction.number_unique k a.2.2.1,fun e => e.symm ▸ a.2.2.1⟩
  simp only [query,request,v,a.2.2.2,true_and]


def check (s : Bool) (i : Input) (t : Tree) (h : Path) (w : String) :=
  Nested.verify i.context i.tokens [t] && (one [t]).isSome &&
  Nominal.acceptsNumber .nom i.count t.head.number &&
  (build i.lexicon i.context t).any fun x =>
    Evidence.checkPath test s (request i t x) h w

theorem node_iff (t : Tree) : (one [t]).isSome = true ↔ Compound t := by
  cases t <;> simp [one,Compound]

-- connects: Panini.Whole.CompoundUse | Panini.Whole.EndToEnd | checks | Check one supplied tree and its outer case and inflection path against the shared generator for all raw counts.
theorem checks (s : Bool) (i : Input) (t : Tree) (h : Path) (w : String) :
    check s i t h w = true ↔ ((t,h),w) ∈ shared s i := by
  have a : (Nested.verify i.context i.tokens [t] && (one [t]).isSome) = true ↔
      Analysis i t := by
    simp [Analysis,verifies,Spans,flatten,Valid,node_iff,and_assoc]
  rw [shared_eq,path_iff,check,Bool.and_eq_true,Bool.and_eq_true,a]
  simp only [Nominal.number_iff,and_assoc]
  unfold issue
  split <;> cases b : build i.lexicon i.context t <;>
    simp_all [Nominal.number_iff,Evidence.path_iff]

def reader (s : Bool) (i : Input) (w : String) :=
  ((shared s i).filter fun z => z.2 == w).map Prod.fst

theorem reader_iff (s : Bool) (i : Input) (w : String) (t : Tree) (h : Path) :
    (t,h) ∈ reader s i w ↔ check s i t h w = true := by
  rw [checks]
  simp [reader]

theorem exact_ambiguity {s : Bool} {i : Input} {w : String} {a : Tree} {h : Path}
    (k : (a,h) ∈ reader s i w) (t : Tree) :
    (t,h) ∈ reader s i w ↔ t ∈ compounds i.context i.tokens := by
  rw [reader_iff,checks,shared_eq] at k ⊢
  rw [← fast_iff,analysis_iff]
  exact ⟨fun q => ((path_iff ..).mp q).1,
    fun p => (invisible ((path_iff ..).mp k).1 p ..).mp k⟩

end Panini.Whole.CompoundText
