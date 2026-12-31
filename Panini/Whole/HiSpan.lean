import Panini.Whole.HiIndex

namespace Panini.Whole.CausalHi
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

/-!
# One sentence with one shared causal particle

This construction places hi before the series. Words, including
their links to the correlation, are supplied in utterance order.
Each finite member receives its own nearest-first prior context,
with all intervening words included before the visibility scan.
-/

def hi : Word := {key := "hi",kind := .nipata,link := .direct}
def marker : Calls.Prior := ⟨⟨hi,0,[]⟩,.internal⟩

structure Term where
  gap : List Calls.Prior := []
  word : Word
  pitch : Contour
  side : Side
  opening : Opening := .internal
  omitted : List Word := []
  analysis : Tin.Analysis := {}

structure Context where
  start : List Calls.Prior := []
  stop : List Word := []

def block (t : Term) : List Calls.Prior :=
  t.gap ++ [⟨⟨t.word,0,[]⟩,t.opening⟩]

def raw (c : Context) (xs : List Term) :=
  Calls.words c.start ++ hi :: Calls.words (xs.flatMap block) ++ c.stop

def build (c : Context) (l : List Term) (t : Term) (r : List Term) : Site :=
  let near := (l.flatMap block ++ t.gap).reverse
  let left := near ++ marker :: c.start.reverse
  let right := Calls.words (r.flatMap block) ++ c.stop
  let ctx : Tin.Context :=
    {prior := left,right := right,opening := t.opening,vedic := true,omitted := t.omitted,
     earlierVerbs := List.range l.length,laterVerbs := List.range' (l.length+1) r.length,
     analysis := t.analysis}
  ⟨⟨t.word,t.pitch,ctx⟩,t.side,(Calls.bare near).length⟩

def scan (c : Context) (l : List Term) : List Term → List Site
  | [] => []
  | t :: r => build c l t r :: scan c (l ++ [t]) r

def sites (c : Context) := scan c []

theorem positions (c : Context) (b l : List Term) (t : Term) (r : List Term) :
    (scan c b (l ++ t :: r))[l.length]? = some (build c (b ++ l) t r) := by
  induction l generalizing b with
  | nil => simp [scan]
  | cons u l ih => simp [scan,ih]

theorem all_sites (c : Context) (b xs : List Term) (x : Site) :
    x ∈ scan c b xs ↔ ∃ l t r, xs = l ++ t :: r ∧ x = build c (b ++ l) t r := by
  constructor
  · induction xs generalizing b with
    | nil => simp [scan]
    | cons t r ih =>
      rw [scan]
      intro h
      rcases List.mem_cons.mp h with a|a
      · exact ⟨[],t,r,rfl,by simpa using a⟩
      · obtain ⟨l,v,u,rfl,d⟩ := ih (b ++ [t]) a
        exact ⟨t :: l,v,u,rfl,by simpa using d⟩
  · rintro ⟨l,t,r,rfl,rfl⟩
    exact List.mem_iff_getElem?.mpr ⟨_,positions ..⟩

theorem size (c : Context) (b xs : List Term) :
    (scan c b xs).length = xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons t r ih => simp [scan,ih]

def recover (x : Site) :=
  (Calls.words x.verb.context.prior).reverse ++ x.verb.word :: x.verb.context.right

theorem shared (c : Context) (xs : List Term) (x : Site) (a : x ∈ sites c xs) :
    recover x = raw c xs := by
  obtain ⟨l,t,r,rfl,rfl⟩ := (all_sites ..).mp a
  simp [recover,raw,build,Calls.words,block,marker]

theorem bare_append (xs ys : List Calls.Prior) :
    Calls.bare (xs ++ ys) = Calls.bare xs ++ Calls.bare ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,Calls.bare,Calls.bare]
    split <;> simp [ih]

theorem same_marker (c : Context) (xs : List Term) (x : Site) (a : x ∈ sites c xs) :
    (surrounding (Tin.actual x.verb))[x.index]? = some hi := by
  obtain ⟨l,t,r,_,rfl⟩ := (all_sites ..).mp a
  simp only [Tin.actual,Tin.frame,build,surrounding,bare_append,List.append_assoc]
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

end Panini.Whole.CausalHi
