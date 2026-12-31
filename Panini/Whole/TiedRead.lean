import Panini.Whole.TiedRoot

/-!
# Joint explanations and negative results

A record consists of a lexical pair with numbers, one role choice for
each observation and the divisions in the joined text. Alternatives
within a fixed record, such as different population sizes for a plural,
are deliberately identified. Both inputs may be arbitrarily long.
-/

namespace Panini.Whole.Tied
open Series StreamCut
open Sight (Side Sentence)

abbrev Answer := Pair × List Side × List Nat

variable (j : Side)

def Licensed (u : Sentence) (us : List Sentence) (s : Text) (v : Answer) :=
  ∃ x y, Shared x y v.1 ∧ Tells x y (u::us) v.2.1 ∧ Across (group j v.1) s v.2.2

def pairs (u : Sentence) (us : List Sentence) :=
  (observed u (extra u us)).filter (eligible j u)

def extend (u : Sentence) (us : List Sentence) (js : List Nat) (p : Pair) :=
  (histories p (u::us)).map (fun l => (p,l,js))

def read (u : Sentence) (us : List Sentence) (s : Text) : List Answer :=
  match recover j u s with
  | none => []
  | some js => (pairs j u us).flatMap (extend u us js)

theorem pairs_iff (u : Sentence) (us : List Sentence) (p : Pair) :
    p ∈ pairs j u us ↔ p ∈ observed u us ∧ eligible j u p = true := by
  rw [pairs,reduce,List.mem_filter]

theorem first {u : Sentence} {us : List Sentence} {p : Pair}
    (h : p ∈ observed u us) : ∃ a, a ∈ roles p u :=
  (observe ..).mp h u List.mem_cons_self

-- connects: Panini.Whole.SeriesHistory | Panini.Whole.TiedRoot | exact | Accept exactly the joint readings licensed by both forward grammars, without supplying any lexical entry.
theorem exact (u : Sentence) (us : List Sentence) (s : Text) (v : Answer) :
    v ∈ read j u us s ↔ Licensed j u us s v := by
  rcases v with ⟨p,l,js⟩
  have eq : (p,l,js) ∈ read j u us s ↔
      recover j u s = some js ∧ p ∈ pairs j u us ∧ l ∈ histories p (u::us) := by
    cases h : recover j u s with
    | none => simp [read,h]
    | some r =>
      simp only [read,h,List.mem_flatMap,extend,List.mem_map,Prod.mk.injEq,Option.some.injEq]
      constructor
      · rintro ⟨_,d,_,k,rfl,rfl,rfl⟩
        exact ⟨rfl,d,k⟩
      · rintro ⟨rfl,d,k⟩
        exact ⟨_,d,_,k,rfl,rfl,rfl⟩
  rw [eq,pairs_iff]
  constructor
  · rintro ⟨r,⟨d,b⟩,m⟩
    obtain ⟨_,k⟩ := first d
    exact ⟨_,_,sample_pair p,(history (sample_pair p) ..).mp m,(align j k ..).mpr ⟨b,r⟩⟩
  · rintro ⟨x,y,h,t,z⟩
    have d : p ∈ observed u us := (readings h ..).mpr ((coherent ..).mp ⟨_,t⟩)
    obtain ⟨_,k⟩ := first d
    obtain ⟨b,r⟩ := (align j k ..).mp z
    exact ⟨r,⟨d,b⟩,(history h ..).mpr t⟩

theorem distinct (u : Sentence) (us : List Sentence) (s : Text) : (read j u us s).Nodup := by
  unfold read
  split
  · simp
  · rw [List.Nodup,List.pairwise_flatMap]
    constructor
    · intro p _
      rw [extend,List.pairwise_map]
      exact List.Pairwise.imp (by intro a b ne eq; exact ne (Prod.mk.inj (Prod.mk.inj eq).2).1)
        (unique_histories _ _)
    · apply List.Pairwise.imp _ ((Series.distinct u (extra u us)).filter (eligible j u))
      intro a b ne x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact fun e => ne (Prod.mk.inj e).1

theorem breaks {u : Sentence} {us : List Sentence} {s : Text} {v : Answer}
    (h : Licensed j u us s v) : recover j u s = some v.2.2 := by
  obtain ⟨x,y,k,t,z⟩ := h
  have d := (readings k u us).mpr ((coherent ..).mp ⟨_,t⟩)
  obtain ⟨_,q⟩ := first d
  exact ((align j q ..).mp z).2

theorem determined {u : Sentence} {us : List Sentence} {s : Text} {v w : Answer}
    (h : Licensed j u us s v) (k : Licensed j u us s w) : v.2.2 = w.2.2 :=
  Option.some.inj ((breaks j h).symm.trans (breaks j k))

end Panini.Whole.Tied
