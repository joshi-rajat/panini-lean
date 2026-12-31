import Panini.Whole.AgendaRun
import Panini.Whole.DistinctForests

/-!
# No schedule-dependent multiplicity

The strategy is a function of the actual partial state. A fixed target
history determines every next decision, including the pronounced strings.
That excludes collisions even for adaptive strategies.
-/

namespace Panini.Whole.Agenda
open Bhuj (Main Choice)
open Integration

theorem offerOnce (x : Main) (b : Bhuj.Block) (e : Bhuj.Next) :
    (offers x b e).Nodup := by
  unfold offers
  refine List.Pairwise.filterMap _ ?_ (show Bhuj.all.Nodup by decide)
  intro c k ne u a v d q
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some.mp a
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some.mp d
  exact ne (Prod.mk.inj q).1

theorem editOnce (x : Main) (s : State) (i : Nat) : (edits x s i).Nodup := by
  induction s generalizing i with
  | nil => simp [edits]
  | cons a s ih =>
    rcases a with ⟨b,r⟩
    cases i with
    | zero =>
      cases r with
      | some => simp [edits]
      | none =>
        cases e : observe s with
        | none => simp [edits,e]
        | some k =>
          simp only [edits,e,Option.toList_some,List.flatMap_singleton]
          apply List.pairwise_map.mpr
          exact (offerOnce x b k).imp fun n q =>
            n (Option.some.inj (Prod.mk.inj (List.cons.inj q).1).2)
    | succ i =>
      rw [edits]
      apply List.pairwise_map.mpr
      exact (ih i).imp fun n q => n (List.cons.inj q).2

theorem moveOnce (x : Main) (p : Strategy) (s : State) : ((system x p).next s).Nodup := by
  apply List.pairwise_map.mpr
  exact (editOnce x s (p.pick s)).imp fun n q => n (Prod.mk.inj q).2

theorem forced {x : Main} {s u v : State} {i : Nat} {cs : List Choice}
    (a : u ∈ edits x s i) (b : v ∈ edits x s i) (f : Solves x u cs)
    (g : Solves x v cs) : u = v := by
  induction s generalizing u v i cs with
  | nil => simp [edits] at a
  | cons y s ih =>
    rcases y with ⟨z,r⟩
    cases i with
    | zero =>
      cases r with
      | some => simp [edits] at a
      | none =>
        obtain ⟨_,_,_,_,_,rfl⟩ := (now ..).mp a
        obtain ⟨_,_,_,_,_,rfl⟩ := (now ..).mp b
        cases cs with
        | nil => contradiction
        | cons c cs =>
          obtain ⟨⟨_,j,h⟩,_⟩ := f
          obtain ⟨⟨_,k,l⟩,_⟩ := g
          obtain ⟨_,_,rfl⟩ := (Bhuj.trial ..).mp j
          obtain ⟨_,_,rfl⟩ := (Bhuj.trial ..).mp k
          simp [Fits] at h l
          rw [h.1,h.2,l.1,l.2]
    | succ i =>
      rw [edits] at a b
      obtain ⟨_,m,rfl⟩ := List.mem_map.mp a
      obtain ⟨_,n,rfl⟩ := List.mem_map.mp b
      cases cs with
      | nil => contradiction
      | cons => rw [ih m n f.2 g.2]

theorem unique {x : Main} {p : Strategy} {s u v : State} {a b : History}
    (f : Engine.Legal (system x p) s a u) (g : Engine.Legal (system x p) s b v)
    (h : Viable x s) (w : readout u = readout v) : a = b ∧ u = v := by
  induction f generalizing v b with
  | stop r =>
    cases g with
    | stop => exact ⟨rfl,rfl⟩
    | step n _ => exact (List.ne_nil_of_mem n r).elim
  | step m q ih =>
    cases g with
    | stop r => exact (List.ne_nil_of_mem m r).elim
    | step n t =>
      obtain ⟨rfl,k⟩ := (chosen ..).mp m
      obtain ⟨rfl,l⟩ := (chosen ..).mp n
      have d := progress k h
      obtain ⟨_,cs,a,e⟩ := finishes q d
      obtain ⟨_,ds,b,j⟩ := finishes t (progress l h)
      obtain rfl := (Prod.mk.inj (e.symm.trans (w.trans j))).1
      obtain rfl := forced k l a b
      obtain ⟨rfl,rfl⟩ := ih t d w
      exact ⟨rfl,rfl⟩

theorem once (p : Strategy) (r : Bhuj.Scene) : (run p r).Nodup := by
  rw [run]
  split
  · rename_i a
    have d := (ready ..).mpr ((Bhuj.preflight_iff ..).mp a)
    apply List.pairwise_map.mpr
    refine (distinct_runs (system r.main p) (moveOnce _ _) (initial r.blocks)).imp_of_mem ?_
    rintro ⟨_,_⟩ ⟨_,_⟩ f g n w
    exact n (Prod.ext (unique (Engine.mem_runs.mp f) (Engine.mem_runs.mp g) d w).1
      (unique (Engine.mem_runs.mp f) (Engine.mem_runs.mp g) d w).2)
  · simp

end Panini.Whole.Agenda
