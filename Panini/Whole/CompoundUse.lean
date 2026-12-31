import Panini.Whole.OuterCase
import Panini.Whole.FastGrouping

/-!
# From a sequence of entries to all the inflected compounds

Choose a full parse without fixing its bracketing beforehand. Every
internal case slot is resolved by the stem builder. At the root accept
a raw count only if it agrees with the number of the final token.
Apply ordinary case assignment and inflect the new word at pause.
-/

namespace Panini.Whole.CompoundText
open Batch Grammar Nested
open B063 (Count Case)
open Construction (Path)
open Nominal (Numbered)

structure Input where
  lexicon : Lexicon
  context : Context
  tokens : List Token
  use : Use
  count : Nat

def target (i : Input) (t : Tree) := frame i.context t i.use

def request (i : Input) (t : Tree) (x : Piece) : Construction.Input Frame :=
  ⟨target i t,x.stem,x.gender,i.count⟩

def query (i : Input) (t : Tree) := request i t (flat i.lexicon t)

def issue (s : Bool) (i : Input) (t : Tree) :=
  if Nominal.acceptsNumber .nom i.count t.head.number then
    (build i.lexicon i.context t).toList.flatMap fun x =>
      (test.plan.derive s).run (request i t x)
  else []

def run (s : Bool) (i : Input) :=
  (fast i.context i.tokens).flatMap fun t =>
    (issue s i t).map fun z => ((t,z.1),z.2)

def Analysis (i : Input) (t : Tree) :=
  Domain i.tokens ∧ t.tokens = i.tokens ∧ Licensed i.context t ∧ Compound t

def Eligible (i : Input) (t : Tree) :=
  Analysis i t ∧ Vocabulary i.lexicon i.tokens ∧ Numbered i.count t.head.number ∧
  Admits (target i t)

def Inflected (i : Input) (t : Tree) (h : Path) (w : String) :=
  test.plan.Selects (query i t) h.1 h.2.1 ∧ Nominal.Licenses h.2.1 h.2.2 w

theorem analysis_iff (i : Input) (t : Tree) :
    t ∈ fast i.context i.tokens ↔ Analysis i t :=
  (fast_iff ..).trans (compounds_iff ..)

theorem issue_iff (s : Bool) (i : Input) (t : Tree) (h : Path) (w : String) :
    (h,w) ∈ issue s i t ↔ Numbered i.count t.head.number ∧
      Vocabulary i.lexicon t.tokens ∧ Licensed i.context t ∧ Inflected i t h w := by
  unfold issue
  split
  · next a =>
    rw [Nominal.number_iff] at a
    simp only [List.mem_flatMap,Option.mem_toList,Option.mem_def,build_iff,a,true_and]
    constructor
    · rintro ⟨_,⟨v,k,rfl⟩,e⟩
      exact ⟨v,k,(test.plan.history_iff ..).mp e⟩
    · rintro ⟨v,k,m⟩
      exact ⟨_,⟨v,k,rfl⟩,(test.plan.history_iff ..).mpr m⟩
  · next a => simp [Nominal.number_iff] at a; simp [a]

theorem has_case {i : Input} {t : Tree} {h : Path} {w : String} (e : Inflected i t h w) :
    Admits (target i t) ∧ h.1.1 = row (target i t) :=
  (permits ..).mp e.1.2.2.1

-- connects: Panini.Whole.FastGrouping | Panini.Whole.OuterCase | run_iff | The same occurrence and interpretation feed every internal genitive decision, stem construction, outer case and final inflection.
theorem run_iff (s : Bool) (i : Input) (t : Tree) (h : Path) (w : String) :
    ((t,h),w) ∈ run s i ↔ Eligible i t ∧ Inflected i t h w := by
  simp only [run,List.mem_flatMap,List.mem_map,Prod.mk.injEq,analysis_iff]
  constructor
  · rintro ⟨_,a,⟨_,_⟩,r,⟨rfl,rfl⟩,rfl⟩
    obtain ⟨n,v,_,p⟩ := (issue_iff ..).mp r
    exact ⟨⟨a,a.2.1 ▸ v,n,(has_case p).1⟩,p⟩
  · rintro ⟨⟨a,v,n,_⟩,p⟩
    exact ⟨t,a,(h,w),(issue_iff ..).mpr ⟨n,a.2.1.symm ▸ v,a.2.2.1,p⟩,⟨rfl,rfl⟩,rfl⟩

theorem finishes (s : Bool) (i : Input) (t : Tree) :
    Eligible i t ↔ ∃ h w, ((t,h),w) ∈ run s i := by
  simp only [run_iff]
  constructor
  · intro a
    have v := well_formed i.lexicon t (a.1.2.1.symm ▸ a.2.1)
    have e : test.plan.Valid (query i t) :=
      ⟨v.2.1,_,_,a.2.2.1,(permits ..).mpr ⟨a.2.2.2,rfl⟩⟩
    obtain ⟨⟨h,w⟩,p⟩ := List.exists_mem_of_ne_nil _ ((test.plan.domain_iff s _).mpr e)
    exact ⟨h,w,a,(test.plan.history_iff ..).mp p⟩
  · rintro ⟨_,_,a,_⟩
    exact a

end Panini.Whole.CompoundText
