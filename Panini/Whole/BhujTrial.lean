import Panini.Whole.BhujNasal

/-!
# A complete modifier, including its contact with the following word

Use one bit at each nasal site. The ktvā choice has no such bits.
The heard boundary can be different on the two copies even though
the pair at the copying stage must contain the same expression.
-/

namespace Panini.Whole.Bhuj
open Batch

inductive Choice where
  | gerund
  | nasal (left right : Bool)
  deriving Repr, DecidableEq

def suffix : Choice → Suffix
  | .gerund => .ktva
  | .nasal .. => .namul

def all : List Choice :=
  [.gerund,.nasal false false,.nasal false true,.nasal true false,.nasal true true]

def menus (twice : Bool) := if twice then all else [Choice.gerund]

theorem menu (b : Block) (c : Choice) :
    c ∈ menus (frequent b) ↔ Compatible b (suffix c) := by
  rw [Compatible,← repeated_iff]
  cases frequent b <;> cases c with
  | gerund => decide
  | nasal u v => cases u <;> cases v <;> decide

def say (twice : Bool) (e : Next) (w : String) : Choice → List String
  | .gerund => if twice then [w,w] else [w]
  | .nasal u v => [finish w (readHead w |>.getD .verb) u,finish w e v]

def sounded (b : Block) (e : Next) (c : Choice) :=
  say (frequent b) e (text b.head.act (suffix c)) c

def Junction (e : Next) (w : String) : Choice → Prop
  | .gerund => w.toList.getLast? = some 'ā' ∧ Quiet e ∧
    ∃ k, readHead w = some k ∧ Quiet k
  | .nasal u v => w.toList.getLast? = some 'm' ∧ Nasal e (segment e v) ∧
    ∃ k, readHead w = some k ∧ Nasal k (segment k u)

def attempt (e : Next) (w : String) : Choice → Bool
  | .gerund => w.toList.getLast? == some 'ā'
  | .nasal u v => w.toList.getLast? == some 'm' && tryM e (segment e v) &&
    (readHead w).any fun k => tryM k (segment k u)

theorem contacts (a : Act) (e : Next) (c : Choice) :
    attempt e (text a (suffix c)) c = true ∧ Junction e (text a (suffix c)) c := by
  cases c with
  | gerund =>
    exact ⟨by cases a <;> rfl,(edgeForm a).2,quiet e,_,begins _ _,quiet _⟩
  | nasal u v =>
    have m (k : Next) (j : Bool) := (nasal k (segment k j)).mpr ⟨j,rfl⟩
    refine ⟨?_,(edgeForm a).1,m e v,_,begins _ _,m _ u⟩
    simp only [attempt,suffix,begins,Option.any_some,Bool.and_eq_true,
      beq_iff_eq,nasal_test]
    exact ⟨⟨(edgeForm a).1,m e v⟩,m _ u⟩

def Trial (x : Main) (b : Block) (e : Next) (c : Choice) (ys : List String) :=
  Eligible x b ∧ Compatible b (suffix c) ∧
  ∃ w, Realizes b.head.act (suffix c) w ∧
    b.tones.length = B132.nuclei (String.mk (changes b.head.act (suffix c) ++ slp (suffix c))) ∧
    ValidCopy b w (multiplicity b w) ∧ Junction e w c ∧ ys = say (frequent b) e w c

theorem trial (x : Main) (b : Block) (e : Next) (c : Choice) (ys : List String) :
    Trial x b e c ys ↔
    Eligible x b ∧ c ∈ menus (frequent b) ∧ ys = sounded b e c := by
  rw [menu]
  constructor
  · rintro ⟨h,m,w,a,_,_,_,rfl⟩
    rw [← forms_iff,(forms ..).1,Option.some.injEq] at a
    exact ⟨h,m,by rw [← a]; rfl⟩
  · rintro ⟨h,m,rfl⟩
    exact ⟨h,m,_,(forms ..).2,toneFit _ _ h.2.2.1,
      (determined _ _ _ h.2.1 h.2.2.1).mpr rfl,(contacts ..).2,rfl⟩

def propose (x : Main) (b : Block) (e : Next) (c : Choice) :=
  if select x b (suffix c) then
    (realize b.head.act (suffix c)).bind fun w =>
      if checkCopy b w && attempt e w c then some (say (frequent b) e w c) else none
  else none

theorem proposal (x : Main) (b : Block) (e : Next) (c : Choice) :
    propose x b e c =
      if select x b (suffix c) then some (sounded b e c) else none := by
  unfold propose
  split
  · rename_i sel
    have h := ((selection ..).mp sel).1
    rw [(forms ..).1,Option.some_bind]
    simp [no_gap _ _ h.2.1 h.2.2.1,(contacts ..).1,sounded]
  · rfl

end Panini.Whole.Bhuj
