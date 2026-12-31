import Panini.Whole.VisargaStemReplay

/-!
# Exactly one replayable history per reading at pause
-/

namespace Panini.Whole.VisargaStem
open Batch Grammar Integration
open B063 (Case Count)
open Nouns (History Entry)
open Unknown (Reading)
open Lexical (representative represents Explanation)

theorem separate (b : String) (g : Paradigm.Gender) (c : Case) (n : Count) :
    (Paradigm.forms b g c n).Nodup := by
  have j (v : Bool) (a : Paradigm.Gender) (d : Case) (m : Count) :
      (Paradigm.tails a v d m).Nodup := by
    cases v <;> cases a <;> cases d <;> cases m <;> decide +kernel
  apply List.Pairwise.map _ _ (j ..)
  intro u v h e
  have r := congrArg String.data e
  simp only [String.data_append,List.append_cancel_left_eq] at r
  exact h (congrArg String.mk r)

theorem unique (s : Bool) (e : Entry) (c : Case) (n : Count) :
    ((run s ⟨e,c,representative n⟩).map Prod.snd).Nodup := by
  cases e with
  | alternating r => exact Lexical.distinct s (.alternating r) c n
  | ordinary a g =>
    simp only [run,List.map_map,Function.comp_def]
    change ((grammar s).outputs ⟨a,g,c,representative n⟩).Nodup
    rw [agreement]
    cases hb : read a <;>
      simp [reference,hb,(Nominal.column _ _).mpr (represents n),separate]

def matching (w : String) (r : Reading) : List Explanation :=
  ((run false ⟨r.1,r.2.1,representative r.2.2⟩).filter (·.2 == w)).map fun t => (r,t.1)

def explain (w : String) := (identify w).flatMap (matching w)

theorem valid_iff (w : String) (r : Reading) (h : History) :
    valid w r h = true ↔ (r,h) ∈ explain w := by
  obtain ⟨e,c,n⟩ := r
  rw [valid,replay_iff]
  simp only [explain,List.mem_flatMap,matching,List.mem_map,List.mem_filter,
    Prod.exists,Prod.mk.injEq,beq_iff_eq]
  constructor
  · intro a
    have g := ((inflect false).realizes ⟨e,c,representative n⟩ w).mpr ⟨h,a⟩
    obtain ⟨k,j,p⟩ := (VisargaStem.reverse ..).mp g
    obtain rfl := Construction.number_unique (represents n) j
    exact ⟨_,_,_,(readings ..).mpr p,h,w,⟨(exact ..).mpr a,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩
  · rintro ⟨_,_,_,_,_,_,⟨v,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩
    exact (exact ..).mp v

theorem project (w : String) : (explain w).map Prod.fst = identify w := by
  have proj (r : Reading) (a : r ∈ identify w) : (matching w r).map Prod.fst = [r] := by
    rcases r with ⟨e,c,n⟩
    have hw : w ∈ (inflect false).outputs ⟨e,c,representative n⟩ :=
      (VisargaStem.reverse ..).mpr ⟨n,represents n,(readings ..).mp a⟩
    obtain ⟨x,eq⟩ := Lexical.filter_one _ _ (unique false e c n) hw
    simp only [matching,eq,List.map_singleton]
  rw [explain,List.map_flatMap]
  revert proj
  induction identify w with
  | nil => intro; rfl
  | cons a l ih =>
    intro proj
    simp only [List.flatMap_cons,proj a (by simp),List.singleton_append]
    rw [ih (fun r hr => proj r (by simp [hr]))]

end Panini.Whole.VisargaStem
