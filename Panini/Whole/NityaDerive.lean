import Panini.Whole.NityaContact

/-!
# Execute in the order required by 8.1.4

Realize a choice of voice once. Double the complete form and only
then add any exterior degree material. The stored trace distinguishes
the two pitch tracks from the unaccented joined spelling.
-/

namespace Panini.Whole.Nitya
open Batch Certified Repetition
open B018 (Pada)

def form (x : Request) (v : String) : Form :=
  {key := (entry x.story.event.root).entry,front := [v],tones := x.contour}

structure Trace where
  pada : Pada
  pair : Echo.Pair
  phrase : Result
  deriving DecidableEq

def render (u : Result) :=
  String.join (u.copies.flatMap fun f => f.front ++ f.ending) ++ String.join u.outer

def emit (x : Request) (p : Pada) (v : String) (d : List String) : Trace :=
  let k := Echo.pair (form x v)
  ⟨p,k,{k.copies with outer := d}⟩

def double (x : Request) (p : Pada) (v : String) (d : List String) :=
  let t := emit x p v d
  if doubling x.story .tin (form x v) d t.pair t.phrase then [(t,render t.phrase)] else []

def follow (x : Request) (p : Pada) :=
  (verb x.story.event.root p).flatMap fun v =>
    (grade x.scale).flatMap fun d => double x p v d

def run (x : Request) :=
  if allow x then (series x.story.event).flatMap (follow x) else []

def base (x : Request) (p : Pada) := word x.story.event.root p
def expected (x : Request) (p : Pada) : Trace :=
  let f := form x (base x p)
  ⟨p,Echo.pair f,repeatForm f [] (outer x.scale)⟩

def said (v : String) (d : List String) := (v ++ v) ++ String.join d
def output (x : Request) (p : Pada) := said (base x p) (outer x.scale)

theorem ordered (x : Request) (p : Pada) (v : String) (d : List String)
    [Decidable (Recurrent x.story)] :
    double x p v d =
      if Recurrent x.story then [(emit x p v d,said v d)] else [] := by
  have j : render (emit x p v d).phrase = said v d := by
    simp [render,emit,Echo.pair,repeatForm,List.replicate,form,said,String.join]
  rw [double]
  simp only [copy _ (.inl rfl),j]
  have a : (emit x p v d).pair = Echo.pair (form x v) := rfl
  have b : (emit x p v d).phrase = repeatForm (form x v) [] d := rfl
  simp only [a,b,and_self,and_true]

theorem gradedList (q : Option Scale) [Decidable (Above q)] :
    grade q = if Above q then [outer q] else [] := by
  cases q with
  | none => rw [if_pos (by trivial)]; rfl
  | some s =>
    have e : text (selected s.frame) = written s.frame := by cases s.frame <;> rfl
    rw [grade,filtered]
    by_cases h : s.standard < s.rank
    · rw [if_pos h,if_pos (show Above (some s) from h)]
      simp [outer,e]
    · rw [if_neg h,if_neg (show ¬Above (some s) from h)]
      rfl

def Applicable (x : Request) :=
  Recurrent x.story ∧ Eligible x .parasmai ∧ Above x.scale

def result (x : Request) (p : Pada) := (expected x p,output x p)

theorem past_checks (x : Request) (p : Pada) (h : allow x = true)
    [Decidable (Applicable x)] :
    follow x p = if Applicable x then [result x p] else [] := by
  classical
  simp only [follow,(finite ..).1,gradedList,List.flatMap_cons,List.flatMap_nil,
    List.append_nil]
  by_cases a : Above x.scale
  · rw [if_pos a]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ordered]
    by_cases j : Recurrent x.story
    · rw [if_pos j,if_pos (show Applicable x from ⟨j,(admit _ _ j).mp h,a⟩)]
      rfl
    · rw [if_neg j,if_neg (show ¬Applicable x from fun z => j z.1)]
  · rw [if_neg a,if_neg (show ¬Applicable x from fun z => a z.2.2)]
    rfl

theorem enumerate (x : Request) [Decidable (Applicable x)] :
    run x = if Applicable x then (series x.story.event).map (result x) else [] := by
  rw [run]
  split
  · rename_i h
    have e := funext fun p => past_checks x p h
    rw [e]
    split
    · generalize series x.story.event = l
      induction l <;> simp_all
    · simp_all
  · rename_i h
    rw [if_neg (show ¬ Applicable x from fun j => h ((admit _ _ j.1).mpr j.2.1))]

end Panini.Whole.Nitya
