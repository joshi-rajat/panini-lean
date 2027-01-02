import Panini.Whole.DeclPitch

/-!
# The finite-word pitch track of a linked report

A report fixes the individual readings. Given one incoming contour
and outer context per event, index the possible histories of retention
and lowering. Index histories, not just their audible contours.
-/

namespace Panini.Whole.DeclPitchTrack
open Batch Grammar
open DeclChain (Scene Report)
open DeclStory (Reading)
open DeclPitch (Score pitches)
open DeclChainIndex (Block lift merge Correct)

abbrev Note := Bool × B183.Contour
abbrev Line := Score × Scene
abbrev Track := List Note

variable (vedic : Bool)

def all : List Line → List Reading → List Track
  | [],[] => [[]]
  | (d,s) :: ds,z :: zs =>
    let rest := all ds zs
    (pitches d vedic s z).flatMap fun p => rest.map (p :: ·)
  | _,_ => []

def build : List Line → List Reading → Block Track
  | [],[] => (1,fun i => ([[]] : List Track)[i]?)
  | (d,s) :: ds,z :: zs =>
    let rest := build ds zs
    merge ((pitches d vedic s z).map fun p => lift (p :: ·) rest)
  | _,_ => (0,fun _ => none)

theorem correct (ds : List Line) (zs : List Reading) :
    Correct (build vedic ds zs) (all vedic ds zs) := by
  induction ds generalizing zs with
  | nil =>
    cases zs with
    | nil => exact ⟨rfl,fun _ => rfl⟩
    | cons => exact ⟨rfl,fun _ => by simp [build,all]⟩
  | cons p ds ih =>
    cases zs with
    | nil => exact ⟨rfl,fun _ => by simp [build,all]⟩
    | cons z zs =>
      rw [build,all]
      apply DeclChainIndex.merged
      exact fun _ _ => DeclChainIndex.mapped (ih _) _

def Aligned : List Line → List Reading → Prop
  | [],[] => True
  | (_,s) :: ds,z :: zs => DeclStory.Replays s.roster z.1 z.2 s.text ∧ Aligned ds zs
  | _,_ => False

def Derives : List Line → List Reading → Track → Prop
  | [],[],[] => True
  | (d,s) :: ds,z :: zs,p :: ps =>
    DeclPitch.Derives d vedic s z p.1 p.2 ∧ Derives ds zs ps
  | _,_,_ => False

variable {ds : List Line} {zs : List Reading}

theorem member (h : Aligned ds zs) (ps : Track) :
    ps ∈ all vedic ds zs ↔ Derives vedic ds zs ps := by
  induction ds generalizing zs ps with
  | nil => cases zs <;> cases ps <;> simp [all,Derives]
  | cons p ds ih =>
    cases zs with
    | nil => exact False.elim h
    | cons z zs =>
      rw [Aligned] at h
      cases ps with
      | nil => simp [all,Derives,List.mem_flatMap]
      | cons a ps =>
        simp only [all,Derives,List.mem_flatMap,List.mem_map,List.cons.injEq]
        constructor
        · rintro ⟨_,m,_,k,rfl,rfl⟩
          exact ⟨(DeclPitch.exact (s:=p.2) (z:=z) h.1 ..).mp m,(ih h.2 _).mp k⟩
        · rintro ⟨c,k⟩
          exact ⟨a,(DeclPitch.exact (s:=p.2) (z:=z) h.1 ..).mpr c,ps,
            (ih h.2 _).mpr k,rfl,rfl⟩

theorem distinct (h : Aligned ds zs) : (all vedic ds zs).Nodup := by
  induction ds generalizing zs with
  | nil => cases zs <;> simp [all]
  | cons p ds ih =>
    cases zs with
    | nil => exact False.elim h
    | cons z zs =>
      rw [Aligned] at h
      rw [all]
      apply List.pairwise_flatMap.mpr
      constructor
      · intro t _
        exact List.pairwise_map.mpr ((ih h.2).imp fun ne e => ne (List.cons.inj e).2)
      · refine List.Pairwise.imp ?_ (DeclPitch.range (s:=p.2) (z:=z) h.1 p.1 vedic).1
        intro u v ne a g b k
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp g
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
        exact fun e => ne (List.cons.inj e).1

def optional : List Line → List Reading → Nat
  | (d,s) :: ds,z :: zs =>
    optional ds zs + if (pitches d vedic s z).length = 2 then 1 else 0
  | _,_ => 0

private theorem product {α β : Type} (xs : List α) (ys : List β) (f : α → β → Track) :
    (xs.flatMap fun x => ys.map (f x)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,
      Nat.one_mul,Nat.add_comm]

theorem count (h : Aligned ds zs) :
    (build vedic ds zs).1 = 2 ^ optional vedic ds zs := by
  rw [(correct ..).1]
  induction ds generalizing zs with
  | nil => cases zs with
    | nil => rfl
    | cons => exact False.elim h
  | cons p ds ih =>
    cases zs with
    | nil => exact False.elim h
    | cons z zs =>
      rw [Aligned] at h
      rw [all,optional,product,ih h.2]
      rcases (DeclPitch.range (s:=p.2) (z:=z) h.1 p.1 vedic).2 with k|k <;>
        simp [k,Nat.pow_succ,Nat.mul_comm]

-- connects: Panini.Whole.DeclPitch | Panini.Whole.DeclChainIndex | exact | Shared suffix blocks index histories of sentence accent for an arbitrary finite sequence.
theorem exact (h : Aligned ds zs) (ps : Track) :
    (∃ j, (build vedic ds zs).2 j = some ps) ↔ Derives vedic ds zs ps := by
  simp only [(correct ..).2,← List.mem_iff_getElem?,member vedic h]

theorem unique (h : Aligned ds zs) {i j : Nat} {ps : Track}
    (k : (build vedic ds zs).2 i = some ps) (m : (build vedic ds zs).2 j = some ps) :
    i = j := by
  rw [(correct ..).2] at k m
  exact List.getElem?_inj (List.getElem?_eq_some_iff.mp k).choose (distinct vedic h)
    (k.trans m.symm)

end Panini.Whole.DeclPitchTrack
