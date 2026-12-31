import Panini.Whole.AddressShape

/-!
# The overlapping headings of 8.1.16–18

Execute the three transmissions in textual order on the environment
already present. A recipient can inherit the condition on a pada
without requiring a preceding word. A requirement can carry on into
the Tripādī even after the accent instructions have ended.
-/

namespace Panini.Whole.Headings
open Certified Repetition SentenceAccent
open Repetition (Address Requirement)

abbrev Location := Repetition.Address
abbrev Context := List Requirement

def within (a : Location) :=
  a.chapter = 8 ∧
    ((a.quarter = 1 ∧ 17 ≤ a.number ∧ a.number ≤ 74) ∨
     (a.quarter = 2 ∧ 1 ≤ a.number ∧ a.number ≤ 108) ∨
     (a.quarter = 3 ∧ 1 ≤ a.number ∧ a.number ≤ 54))

def preceding (a : Location) :=
  a.chapter = 8 ∧ a.quarter = 1 ∧ 18 ≤ a.number ∧ a.number ≤ 68

def accent (a : Location) :=
  a.chapter = 8 ∧ a.quarter = 1 ∧ 19 ≤ a.number ∧ a.number ≤ 74

def add (a : Location) (test : Scope → Bool) (xs ys : Context) :=
  if test ⟨a,xs,xs ++ ys⟩ then xs ++ ys else xs

def first (a : Location) (xs : Context) :=
  add a (transmit genitiveDomain [.genitivePada]) xs [.genitivePada]

def second (a : Location) (xs : Context) :=
  add a (transmit (fun x => segment x 1 18 51) [.precedingPada]) xs [.precedingPada]

def third (a : Location) (xs : Context) :=
  add a (transmit (fun x => segment x 1 19 56) accentConditions) xs accentConditions

def inheritAt (a : Location) (xs : Context := []) :=
  third a (second a (first a xs))

theorem one (a : Location) (xs : Context) :
    transmit genitiveDomain [.genitivePada] ⟨a,xs,xs ++ [.genitivePada]⟩ = true ↔
    within a := by
  rw [exactGenitive.iff_spec]
  simp [GenitiveSpec,within]
  omega

theorem two (a : Location) (xs : Context) :
    transmit (fun x => segment x 1 18 51) [.precedingPada] ⟨a,xs,xs ++ [.precedingPada]⟩ =
      true ↔ preceding a := by
  rw [exactPredecessor.iff_spec]
  simp [PredecessorSpec,preceding]
  omega

theorem three (a : Location) (xs : Context) :
    transmit (fun x => segment x 1 19 56) accentConditions ⟨a,xs,xs ++ accentConditions⟩ =
      true ↔ accent a := by
  rw [exactWholeLow.iff_spec]
  simp [WholeLowSpec,accent,accentConditions]
  omega

def full : Context := [.genitivePada,.precedingPada,.lowPitch,.entire,
    .nonInitial .rc,.nonInitial .sloka]

def late : Context := [.genitivePada,.lowPitch,.entire,.nonInitial .rc,.nonInitial .sloka]

theorem nominal (a : Location) (xs : Context) (j : within a) :
    first a xs = xs ++ [.genitivePada] :=
  if_pos ((one ..).mpr j)

theorem both (a : Location) (xs : Context) (h : preceding a) (j : accent a) :
    inheritAt a xs = xs ++ full := by
  have e : within a := ⟨j.1,.inl ⟨j.2.1,by have := j.2.2.1; omega,j.2.2.2⟩⟩
  rw [inheritAt,third,add,if_pos ((three ..).mpr j),second,add,
    if_pos ((two ..).mpr h),nominal _ _ e]
  simp [full,accentConditions]

theorem later (a : Location) (xs : Context) (h : ¬ preceding a) (j : accent a) :
    inheritAt a xs = xs ++ late := by
  have e : within a := ⟨j.1,.inl ⟨j.2.1,by have := j.2.2.1; omega,j.2.2.2⟩⟩
  rw [inheritAt,third,add,if_pos ((three ..).mpr j),second,add,
    if_neg (mt (two ..).mp h),nominal _ _ e]
  simp [late,accentConditions]


def atRule (i : Nat) : Location := ⟨8,1,i⟩

theorem span (i : Nat) (h : 19 ≤ i) (k : i ≤ 68) :
    inheritAt (atRule i) = full :=
  both (atRule i) [] ⟨rfl,rfl,by change 18 ≤ i; omega,k⟩
    ⟨rfl,rfl,h,by change i ≤ 74; omega⟩

theorem final_six (i : Nat) (h : 69 ≤ i) (k : i ≤ 74) :
    inheritAt (atRule i) = late :=
  later (atRule i) [] (by simp [preceding,atRule]; omega)
    ⟨rfl,rfl,by change 19 ≤ i; omega,k⟩

theorem other (a : Location) (xs : Context) (h : ¬ preceding a) (j : ¬ accent a) :
    inheritAt a xs = first a xs := by
  rw [inheritAt,third,add,if_neg (mt (three ..).mp j),second,add,if_neg (mt (two ..).mp h)]

theorem carry (a : Location) (xs : Context) (h : a.quarter ≠ 1) :
    (within a → inheritAt a xs = xs ++ [.genitivePada]) ∧
    (¬ within a → inheritAt a xs = xs) := by
  have v : ¬ preceding a := fun u => h u.2.1
  have k : ¬ accent a := fun u => h u.2.1
  rw [other a xs v k]
  exact ⟨nominal a xs,fun t => if_neg (mt (one ..).mp t)⟩

/-- Project just the positional constraints. The head itself is a
pada. The receiving operation determines its role. -/
def position (f : SentenceAccent.Frame) : Requirement → Bool
  | .precedingPada => !f.left.isEmpty
  | .nonInitial .rc => f.opening != .rc
  | .nonInitial .sloka => f.opening != .sloka
  | _ => true

def permitted (i : Nat) (f : SentenceAccent.Frame) :=
  (inheritAt (atRule i)).all (position f)

theorem requires (i : Nat) (h : 19 ≤ i) (k : i ≤ 68) (f : SentenceAccent.Frame) :
    permitted i f = true ↔ Interior f := by
  rw [permitted,span _ h k]
  cases o : f.opening <;> cases e : f.left <;> simp [Interior,o,e,full,position]

theorem released (i : Nat) (h : 69 ≤ i) (k : i ≤ 74) (f : SentenceAccent.Frame) :
    permitted i f = true ↔ f.opening = .internal := by
  rw [permitted,final_six _ h k]
  cases o : f.opening <;> simp [o,late,position]

def imposed (i : Nat) (f : SentenceAccent.Frame) (p : Batch.B183.Contour) :=
  if permitted i f && (inheritAt (atRule i)).contains .entire &&
    (inheritAt (atRule i)).contains .lowPitch then some (Batch.B183.nighata p) else none

theorem applies (i : Nat) (h : 19 ≤ i) (k : i ≤ 68) (q : SentenceAccent.Query) :
    imposed i q.f q.input = some q.result ↔ Interior q.f ∧ Low q := by
  rw [imposed,span _ h k]
  have e : full.contains .entire = true := by decide
  have d : full.contains .lowPitch = true := by decide
  simp only [e,d,Bool.and_true]
  by_cases a : permitted i q.f = true
  · rw [if_pos a,and_iff_right ((requires i h k _).mp a),Option.some.injEq,eq_comm]
    simp [Low,Batch.B183.nighata,List.eq_replicate_iff]
  · rw [if_neg a]
    simp [mt (requires i h k _).mpr a]


theorem vocative (q : SentenceAccent.Query) :
    SentenceAccent.run address .lower q = true ↔
    q.f.head.vocative = true ∧ imposed 19 q.f q.input = some q.result := by
  rw [exactCall.iff_spec,Vocative,applies 19 (by decide) (by decide)]
  exact and_left_comm

theorem finite (q : SentenceAccent.Query) :
    SentenceAccent.run candidate .lower q = true ↔
    q.f.head.kind = .tin ∧ (∃ p ps, q.f.left = p :: ps ∧ p.kind ≠ .tin) ∧
    imposed 28 q.f q.input = some q.result := by
  rw [exactFinite.iff_spec,DefaultAccent,Candidate,applies 28 (by decide) (by decide)]
  constructor
  · rintro ⟨⟨a,b,p,ps,d,e⟩,k⟩
    exact ⟨b,⟨p,ps,d,e⟩,⟨a,p,ps,d⟩,k⟩
  · rintro ⟨b,c,⟨a,_⟩,k⟩
    exact ⟨⟨a,b,c⟩,k⟩


/-- No earlier vocative can be restored before a nonvocative target.
This remains true even when its referent and attributes match. -/
theorem ordinary (t : Repetition.Finite.Description) (a : t.word.vocative = false)
    (xs : List Calls.Prior) (ws : List Word) :
    (∃ vs, Calls.Valid t [] xs vs ∧ Calls.effective xs vs = ws) ↔
    ws = Calls.bare xs := by
  have b : Calls.possibilities t xs = (true,false) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [Calls.possibilities]
      split
      · rename_i e
        have g := (Calls.internal_iff x).mp e
        have k : ¬ Calls.General x t := by simp [Calls.General,a]
        have h : Calls.test x t true false = true := by simp [Calls.test_iff,Calls.Licensed,g,k]
        have u : Calls.test x t true true = false := by
          simp [← Bool.not_eq_true,Calls.test_iff,Calls.Licensed,g,k]
        rw [if_pos h,ih,u]; rfl
      · rfl
  simp only [← Calls.exhaustive]
  change Calls.Visible t true xs ws ↔ _
  constructor
  · intro j
    have y := Calls.shapes j
    simp [Calls.Shape,b] at y
    exact y
  · rintro rfl
    exact (Calls.attain t xs).1 (by simp [b])

end Panini.Whole.Headings
