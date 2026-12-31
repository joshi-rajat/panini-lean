import Panini.Whole.PairBoundary

/-!
# Two ways of reaching the rightmost inflection

After luk inflect the combined stem. For a free expression or an
aluk compound, realize the internal genitive before p and inflect
the right-hand stem. The head endings are always nominative. On
these words their realization at pause is independent of the left
context. Keep the source of the head inflection in the trace.
-/

namespace Panini.Whole.Pairs
open Batch Grammar Nominal
open Internal (Mode)
open B063 (Count)

structure Input where
  story : Story
  dependents : Nat
  heads : Nat
  deriving Repr, DecidableEq

def firstRequest (x : Input) : Request :=
  ⟨left x.story,if x.story = .cooking ∨ x.story = .trade then .neuter else .masc,
    .gen,x.dependents⟩

def finalRequest (x : Input) (r : Mode) : Request :=
  ⟨if r = .bare then left x.story ++ right x.story else right x.story,.masc,.nom,x.heads⟩

def endBase : Story → String
  | .son | .insult => "putr"
  | .worship => "pūjak"
  | .cooking | .trade => "pācak"

def endWord (z : Story) (m : Count) :=
  endBase z ++ match m with
    | .sg => "aḥ" | .du => "au" | .pl => "āḥ"

def finalWord (z : Story) (r : Mode) (m : Count) :=
  if r = .bare then left z ++ endWord z m else endWord z m

theorem firstBase (x : Input) : BaseOf (firstRequest x).stem (base x.story) := by
  rw [← parse_iff]
  cases x with
  | mk z k j => cases z <;> rfl

theorem firstOut (s : Bool) (x : Input) (n : Count) (a : Numbered x.dependents n) :
    (prePause s).outputs (firstRequest x) = [initial x.story n] :=
  pre_eq s _ _ n (firstBase x) a

theorem finalOut (s : Bool) (x : Input) (r : Mode) (m : Count) (b : Numbered x.heads m) :
    (grammar s).outputs (finalRequest x r) = [finalWord x.story r m] := by
  rw [agreement]
  simp only [finalRequest,Paradigm.derive?,(column x.heads m).mpr b]
  cases x with
  | mk z k j => cases z <;> cases r <;> cases m <;> rfl

abbrev Part := PrefixHistory × Tail × Edge
abbrev Fragment := Option Part × String

def fragments (s : Bool) (x : Input) (r : Mode) : List Fragment :=
  if r = .bare then [(none,"")]
  else ((prePause s).run (firstRequest x)).flatMap fun (h,t) =>
    (edges (text t)).map fun (e,a) => (some (h,t,e),a)

def initialOptions (z : Story) (n : Count) (r : Mode) : List (Option Edge × String) :=
  if r = .bare then [(none,"")]
  else (referenceEdge z n).map fun (e,a) => (some e,a)

def idOf (u : Option Part) := u.map fun p => p.2.2

def Evidence (x : Input) (u : Option Part) :=
  match u with
  | none => True
  | some (t,b,_) => Attached (firstRequest x) t.1 t.2.1 ∧ Resolved t.2.1 t.2.2 b

theorem fragment_iff (s : Bool) (x : Input) (r : Mode) (n : Count)
    (k : Numbered x.dependents n) (u : Option Part) (b : String) :
    (u,b) ∈ fragments s x r ↔
      Evidence x u ∧ (idOf u,b) ∈ initialOptions x.story n r := by
  have fix (t : PrefixHistory) (v : Tail)
      (p : (t,v) ∈ (prePause s).run (firstRequest x)) : v = initial x.story n := by
    have h := ((prePause s).realizes (firstRequest x) v).mpr ⟨t,(pre_exact ..).mp p⟩
    rwa [firstOut s x n k,List.mem_singleton] at h
  by_cases f : r = .bare
  · cases u <;> simp [fragments,initialOptions,f,idOf,Evidence]
  cases u with
  | none => simp [fragments,initialOptions,f,idOf]
  | some p =>
    rcases p with ⟨t,v,e⟩
    simp only [fragments,initialOptions,if_neg f,List.mem_flatMap,List.mem_map,
      Prod.exists,idOf,Option.map,Prod.mk.injEq,Option.some.injEq,Evidence]
    constructor
    · rintro ⟨_,_,_,_,a,_,_,c,⟨rfl,rfl,rfl⟩,rfl⟩
      rw [fix _ _ a,calculated] at c
      exact ⟨(pre_exact ..).mp a,_,_,c,rfl,rfl⟩
    · rintro ⟨a,_,_,c,rfl,rfl⟩
      have h := (pre_exact s (firstRequest x) t v).mpr a
      exact ⟨t.1,t.2.1,t.2.2,v,h,_,_,by rwa [fix _ _ h,calculated],⟨rfl,rfl,rfl⟩,rfl⟩


theorem possibilities (s : Bool) (x : Input) (r : Mode) (n : Count)
    (k : Numbered x.dependents n) :
    (fragments s x r).map (fun p => (idOf p.1,p.2)) = initialOptions x.story n r := by
  by_cases b : r = .bare
  · simp [fragments,initialOptions,b,idOf]
  calc
    _ = ((prePause s).outputs (firstRequest x)).flatMap fun t =>
        (edges (text t)).map fun u => (some u.1,u.2) := by
      simp [fragments,b,Pass.outputs,List.map_flatMap,List.flatMap_map,idOf,Function.comp_def]
    _ = _ := by simp [initialOptions,b,firstOut s x n k,calculated]

end Panini.Whole.Pairs
