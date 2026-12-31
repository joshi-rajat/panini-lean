import Panini.Whole.Attachment
import Panini.Whole.Boundary

/-!
# The conflict in the full ordinary short-a table

An affix spelling alone is insufficient: e.g. the dative and ablative
plurals share bhyas. Check its origin against the retained case and number
before dispatching. Seven cells across both genders enter the live conflict
subsystem. The rest use the existing Paradigm substitution and contact rules.

The independent specification states the expected tail *before* pause
and ṇatva, and the admissible conflict winner when one was required.
The two routes are compared with the original direct table implementation.
-/
namespace Panini.Whole.Nominal

open Batch Conflict Grammar.Paradigm Boundary
open B063 (Case Count)

structure Tail where
  base : String
  text : String
  deriving Repr, DecidableEq

def site : Case → Count → Option Slot
  | .instr, .pl => some .instrumental
  | .dat, .pl | .abl, .pl => some .sharedPlural
  | .instr, .du | .dat, .du | .abl, .du => some .sharedDual
  | .loc, .pl => some .locative
  | _, _ => none

theorem site_iff (c : Case) (n : Count) :
    Boundary.read (B063.sup c n) = site c n := by
  cases c <;> cases n <;> decide

/-- Explicit reference table, without final voicing, visarga or ṇatva.
A short-a base is stored without its last vowel. -/
def underlying (g : Gender) : Case → Count → String
  | .nom, .sg => if g == .masc then "as" else "am"
  | .acc, .sg => "am"
  | .nom, .du | .acc, .du => if g == .masc then "au" else "e"
  | .nom, .pl => if g == .masc then "ās" else "āni"
  | .acc, .pl => if g == .masc then "ān" else "āni"
  | .instr, .sg => "ena"
  | .dat, .sg => "āya"
  | .abl, .sg => "āt"
  | .gen, .sg => "asya"
  | .loc, .sg => "e"
  | .instr, .du | .dat, .du | .abl, .du => "ābhyām"
  | .gen, .du | .loc, .du => "ayos"
  | .instr, .pl => "ais"
  | .dat, .pl | .abl, .pl => "ebhyas"
  | .gen, .pl => "ānām"
  | .loc, .pl => "eṣu"

def Decision (c : Case) (n : Count) (r : Option Rule) : Prop :=
  match site c n with
  | none => r = none
  | some u => ∃ q, r = some q ∧ Wins u q

theorem decision_iff (c : Case) (n : Count) (r : Option Rule) :
    Decision c n r ↔ r = (site c n).map principal := by
  unfold Decision
  cases site c n <;> simp [wins_iff]

def Resolved (a : Affixed) (r : Option Rule) (s : Tail) :=
  a.suffix = B063.sup a.cas a.num ∧ Decision a.cas a.num r ∧
    s = ⟨a.base,underlying a.gender a.cas a.num⟩

def compute (split : Bool) (a : Affixed) : List (Option Rule × Tail) :=
  if Certified.Feminines.inflect
    ⟨.stem,a.base ++ "a",a.cas,a.num,(a.base ++ "a",a.suffix)⟩ then
    match Boundary.read a.suffix with
    | some u => (winning a.base split u).map fun r =>
        (some r,⟨a.base, junction (effect (start u.ending) r)⟩)
    | none => (Grammar.Paradigm.joined a.gender a.cas a.num).map fun txt =>
        (none,⟨a.base,txt⟩)
  else []

theorem unranked (g : Gender) (c : Case) (n : Count) (h : site c n = none) :
    Grammar.Paradigm.joined g c n = [underlying g c n] := by
  cases c <;> cases n <;> first | contradiction | (cases g <;> decide +kernel)

theorem ranked (g : Gender) (c : Case) (n : Count) (u : Slot) (h : site c n = some u) :
    beforePause u = underlying g c n := by
  cases c <;> cases n <;> simp [site] at h <;> subst u <;> rfl

theorem computed (split : Bool) (a : Affixed) :
    compute split a =
      if a.suffix = B063.sup a.cas a.num then
        [((site a.cas a.num).map principal,⟨a.base, underlying a.gender a.cas a.num⟩)]
      else [] := by
  unfold compute
  have hv : Certified.Feminines.inflect
      ⟨.stem,a.base ++ "a",a.cas,a.num,(a.base ++ "a",a.suffix)⟩ = true ↔
      a.suffix = B063.sup a.cas a.num := by
    rw [Certified.Feminines.exactSup.iff_spec]
    simp [Certified.Feminines.isInflection, Certified.Feminines.Nominal]
  simp only [hv]
  split
  · rename_i h
    rw [h,site_iff]
    cases hu : site a.cas a.num with
    | none => rw [unranked a.gender _ _ hu]; rfl
    | some u => simp [unique, Boundary.joined,ranked a.gender _ _ _ hu]
  · rfl

-- coverage: 7.1.9 | resolve_exact | Replace bhis only for the instrumental plural in this paradigm and preserve the winning rule before vowel coalescence.
-- coverage: 7.3.102 | resolve_exact | The three dual bhyām slots each select lengthening at the common short-a boundary.
-- coverage: 7.3.103 | resolve_exact | Establish the shared plural and locative edits before pause, including the locative ṣatva result.
-- connects: Panini.Whole.Boundary | Panini.Grammar.Paradigm | resolve_exact | Compare all live edits and the remaining nominal contacts to a separate 42-cell specification before pause.
theorem resolve_exact (split : Bool) (a : Affixed) (r : Option Rule) (s : Tail) :
    (r,s) ∈ compute split a ↔ Resolved a r s := by
  rw [computed]
  unfold Resolved
  rw [decision_iff]
  split <;> simp_all

def resolution (split : Bool) : Pass Affixed (Option Rule) Tail where
  accepts a := a.suffix = B063.sup a.cas a.num
  allows := Resolved
  run := compute split
  checked := resolve_exact split
  progress a := by
    constructor
    · intro h
      exact ⟨_,_,h,(decision_iff _ _ _).mpr rfl,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem attach_safe (split : Bool) : attachment.Feeds (resolution split) := by
  rintro x i a ⟨_,_,_,_,_,rfl⟩
  rfl

/-- Independent cross-check even at the seven cells for which the new
computation bypasses Paradigm.joined. -/
theorem table_agrees (g : Gender) (c : Case) (n : Count) :
    Grammar.Paradigm.joined g c n = [underlying g c n] := by
  cases g <;> cases c <;> cases n <;> decide +kernel

end Panini.Whole.Nominal
