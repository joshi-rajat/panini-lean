import Panini.Whole.Meal
import Panini.Whole.PrePause

/-!
# From bhuj and the kta proposal to an inflected locus head

Check the intermediate g, the inapplicability of the ṣ alternative
and the later unvoiced stop. Reuse the existing B187/B200 calculation
and feed the derived stem into the short-a inflector.
-/

namespace Panini.Whole.Meal
open Batch Grammar Derivation Certified ConsonantChoice
open B063 (Count)
open Nominal (Numbered)

def first : Contact :=
  {x := .j,right := [.t,.a],padaEnd := false,root := some "bhuj",affixes := ["kta"],out := .g}

def rival : Contact := {first with out := .«ṣ»}

def next : Contact := {first with x := first.out,out := .k}

def legalStem := CuSpec first ∧ ¬TurnSpec rival ∧ HardContactSpec next

def build := if cu first && !turn rival && hardContact next then KrtRoles.eaten else []

-- connects: Panini.Certified.ConsonantChoice | Panini.Derivation.KrtRoles | derived | Check bhuj to bhug before t, exclude ṣ and harden to bhuk on the selected kta route.
theorem derived : legalStem ∧ build = ["bhukta"] := by
  have h : cu first = true := rfl
  have b : turn rival = false := rfl
  have k : hardContact next = true := rfl
  refine ⟨⟨(exactCu.iff_spec _).mp h,?_,(exactHard.iff_spec _).mp k⟩,?_⟩
  · rw [← exactTurn.iff_spec,b]
    decide
  · rw [build,h,b,k]
    rfl

def headRequest (k : Nat) (t : String) : Nominal.Request := ⟨t,.neuter,.nom,k⟩

def head (s : Bool) (k : Nat) :=
  build.flatMap fun t => (Nominal.grammar s).run (headRequest k t)

def HeadHistory (k : Nat) (h : Nominal.History) (w : String) :=
  legalStem ∧ Nominal.Licenses (headRequest k "bhukta") h w

theorem head_iff (s : Bool) (k : Nat) (h : Nominal.History) (w : String) :
    (h,w) ∈ head s k ↔ HeadHistory k h w := by
  simp [head,derived.2,Nominal.sound_complete,HeadHistory,derived.1]

def word : Count → String
  | .sg => "bhuktam"
  | .du => "bhukte"
  | .pl => "bhuktāni"

theorem words (s : Bool) (k : Nat) (n : Count) (h : Numbered k n) :
    (head s k).map Prod.snd = [word n] := by
  simp only [head,derived.2,List.flatMap_singleton,List.flatMap_cons,List.flatMap_nil,
    List.append_nil]
  change (Nominal.grammar s).outputs (headRequest k "bhukta") = _
  rw [Nominal.agreement]
  simp only [headRequest,Paradigm.derive?,(Nominal.column k n).mpr h]
  cases n <;> rfl

theorem at_pause (s : Bool) (k : Nat) (w : String) :
    (∃ h, (h,w) ∈ head s k) ↔ ∃ n, Numbered k n ∧ w = word n := by
  have m : w ∈ (head s k).map Prod.snd ↔ ∃ h, (h,w) ∈ head s k := by simp
  rw [← m]
  constructor
  · intro e
    obtain ⟨h,a⟩ := m.mp e
    obtain ⟨n,b,_⟩ := (Nominal.inverse _ _).mp ⟨h,((head_iff _ _ _ _).mp a).2⟩
    exact ⟨n,b,by rwa [words s k n b,List.mem_singleton] at e⟩
  · rintro ⟨n,b,rfl⟩
    rw [words s k n b]
    simp

end Panini.Whole.Meal
