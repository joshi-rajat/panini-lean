import Panini.Whole.PairRun

/-!
# Precisely which distinctions survive in writing?

A key stores the lexical pair, the head number, and the dependent
number when the genitive is visible. The key forgets whether the genitive
is internal and which breath was used. Prove both directions for
arbitrary raw counts, including those outside the grammar.
-/

namespace Panini.Whole.Pairs
open Batch Nominal
open B063 (Count)
open Internal (Mode)

inductive Family where
  | son | worship | cooking
  deriving DecidableEq, Repr

def family : Story → Family
  | .son | .insult => .son
  | .worship => .worship
  | .cooking | .trade => .cooking

def representative : Family → Story
  | .son => .son | .worship => .worship | .cooking => .cooking

structure Key where
  words : Family
  dependent : Option Count
  head : Count
  deriving DecidableEq, Repr

def key (z : Story) (d : Reading) : Key :=
  ⟨family z,if d.mode = .bare then none else some d.n,d.m⟩

def surfaces (a : Key) :=
  let z := representative a.words
  let endText := endWord z a.head
  match a.dependent with
  | none => [left z ++ endText]
  | some .sg => [before z .sg ++ endText]
  | some .du => [before z .du ++ "ḥ" ++ endText,before z .du ++ "ḫ" ++ endText]
  | some .pl => [before z .pl ++ "ṃ" ++ endText,before z .pl ++ "m" ++ endText]

theorem visible (z : Story) (d : Reading) (w : String) :
    (∃ e, (e,w) ∈ spell z d) ↔ w ∈ surfaces (key z d) := by
  rcases d with ⟨n,m,r⟩
  have l : left (representative (family z)) = left z := by cases z <;> rfl
  have f : endWord (representative (family z)) m = endWord z m := by cases z <;> rfl
  have b (i : Count) : before (representative (family z)) i = before z i := by
    cases z <;> cases i <;> rfl
  cases r <;> cases n <;>
    simp [spell,initialOptions,referenceEdge,finalWord,traces,surfaces,key,b,l,f,
      exists_or,eq_comm]

def counts := [Count.sg,.du,.pl]
def keys :=
  [Family.son,.worship,.cooking].flatMap fun y =>
    [none,some Count.sg,some .du,some .pl].flatMap fun n =>
      counts.map fun m => Key.mk y n m

theorem listed (a : Key) : a ∈ keys := by
  rcases a with ⟨y,n,m⟩
  have u : y ∈ [Family.son,.worship,.cooking] := by cases y <;> decide
  have v : n ∈ [none,some Count.sg,some .du,some .pl] := by
    cases n with
    | none => decide
    | some n => cases n <;> decide
  have t : m ∈ counts := by cases m <;> decide
  exact List.mem_flatMap.mpr ⟨y,u,List.mem_flatMap.mpr ⟨n,v,List.mem_map.mpr ⟨m,t,rfl⟩⟩⟩

def inventory := keys.flatMap surfaces

theorem size : keys.length = 36 ∧ inventory.length = 54 ∧ inventory.Nodup := by
  decide +kernel

def identify (w : String) := keys.filter fun a => (surfaces a).contains w

theorem identify_iff (w : String) (a : Key) :
    identify w = [a] ↔ w ∈ surfaces a :=
  UniqueRow.recover keys surfaces size.2.2 w a (listed a)

def Gives (s : Bool) (x : Input) (d : Reading) (w : String) :=
  ∃ h, ((d,h),w) ∈ run s x

-- connects: Panini.Whole.PairRun | Panini.Whole.UniqueRow | reading_iff | A derivable string recovers the pair and the head number and shows the dependent number precisely when the genitive survives.
theorem reading_iff (s : Bool) (x : Input) (d : Reading) (w : String) :
    Gives s x d w ↔ Admits x d ∧ identify w = [key x.story d] := by
  rw [identify_iff,← visible]
  constructor
  · rintro ⟨h,u⟩
    have k := (generates s x d (idOf h.start) w).mp ⟨h,u,rfl⟩
    exact ⟨k.1,_,k.2⟩
  · rintro ⟨a,e,m⟩
    obtain ⟨h,p,_⟩ := (generates s x d e w).mpr ⟨a,m⟩
    exact ⟨h,p⟩

theorem overlap (s t : Bool) (x y : Input) (d f : Reading) :
    (∃ w, Gives s x d w ∧ Gives t y f w) ↔
    Admits x d ∧ Admits y f ∧ key x.story d = key y.story f := by
  simp only [reading_iff]
  constructor
  · rintro ⟨w,⟨a,p⟩,b,q⟩
    exact ⟨a,b,(List.cons.inj (p.symm.trans q)).1⟩
  · rintro ⟨a,b,h⟩
    have n : surfaces (key x.story d) ≠ [] := by
      unfold surfaces
      split <;> exact List.cons_ne_nil _ _
    obtain ⟨w,u⟩ := List.exists_mem_of_ne_nil _ n
    have k := (identify_iff _ _).mpr u
    exact ⟨w,⟨a,k⟩,b,h ▸ k⟩

theorem same_language (s t : Bool) (x y : Input) (d f : Reading)
    (h : ∃ w, Gives s x d w ∧ Gives t y f w) (u : String) :
    Gives s x d u ↔ Gives t y f u := by
  obtain ⟨a,b,k⟩ := (overlap ..).mp h
  rw [reading_iff,reading_iff,k,and_iff_right a,and_iff_right b]

end Panini.Whole.Pairs
