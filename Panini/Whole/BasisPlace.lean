import Panini.Certified.Technical
import Panini.Whole.LostNasal

/-!
# Finding the two sides of śnam before deleting the second nasal

LostNasal.input supplies a vocalized split. Here the sole lexical input
is its unsplit Banj (dental n before assimilation). We retain that study's
rudhādi and ordinary third-person active present assumptions. We find the
position in this host from the audible body and *deleted* markers of the
actual class sign, then pass the same two sides to 6.4.23. The old split
appears only in the proof comparing derivations.

Kāśikā 1.1.47 explicitly includes śnam of 3.1.78 in the last-vowel rule.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
Kāśikā 6.4.23 cites bhanakti. Bālamanoramā there gives bha na n j ti
before loss of the lexical n. The two SLP1 strings below are model
predictions at the pre-tripādī stage, not citations of finished forms.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.23.htm
No other roots, numbers, voices, accent or final consonant processing.
-/

namespace Panini.Whole.BasisPlace

open Certified Derivation
open LostNasal (Size Frame)
open Technical (Form)

def host := LostNasal.text .bhanj

def marker : Batch.B008.Phone → Option Sound
  | .c .sh => some .«ś»
  | .c (.stop .labial .nasal) => some .m
  | _ => none

def sign : Technical.Addition :=
  .other BhujVoice.signBody ((Markers.deleted BhujVoice.signLog).filterMap marker)

def trial (i : Nat) : Technical.Insert :=
  ⟨.other host,sign,host.take i ++ sign.bodyOf ++ host.drop i⟩

def seam (i : Nat) (w : Form) : StemChanges.NaBoundary :=
  ⟨host.take i,.snam,host.drop i,w⟩

def afterLoss (i : Nat) := host.take i ++ sign.bodyOf ++ (host.drop i).tail

/-- Even offsets beyond the end, whose slices coincide with final
attachment, are ruled out by the *insertion* test alone. -/
-- connects: Panini.Certified.Technical | Panini.Whole.BhujVoice | location | The parsed class sign supplies both the surviving na and the markers for 1.1.47.
theorem location (i : Nat) : Technical.insertSpec (trial i) ↔ i = 2 := by
  rw [← Technical.exactMit.iff_spec]
  match i with
  | 0 | 1 | 2 | 3 => decide
  | _ + 4 => exact iff_of_false (fun h => Bool.false_ne_true h) (by omega)

def Prepares (n : Size) (i : Nat) (f : Frame) : Prop :=
  Technical.insertSpec (trial i) ∧
    ∃ w, StemChanges.PostInfix (seam i w) ∧ LostNasal.Reduced n w f

-- connects: Panini.Certified.Technical | Panini.Whole.LostNasal | transfer | Recover the earlier Rudhādi split and transport the very same deletion and weak-stem reading in both directions.
theorem transfer (n : Size) (i : Nat) (f : Frame) :
    Prepares n i f ↔ i = 2 ∧ LostNasal.FiniteStem n f := by
  rw [Prepares,location]
  constructor
  · rintro ⟨rfl,w,j,r⟩
    exact ⟨rfl,LostNasal.ending_ok n,LostNasal.sign_ok,LostNasal.placed n,w,
      (LostNasal.placement_iff ..).mpr rfl,rfl,j,r⟩
  · rintro ⟨rfl,_,_,p,w,h,_,j,r⟩
    rw [(LostNasal.placement_iff ..).mp h] at j
    exact ⟨rfl,w,j,r⟩

/-- Enumerate each cut once, testing the uncontracted spelling first. -/
def prepare (n : Size) :=
  (List.range (host.length + 1)).filterMap fun i =>
    if Technical.insertRun (trial i) && StemChanges.joinNa (seam i (afterLoss i))
    then some (i,LostNasal.reduce n (afterLoss i)) else none

theorem prepare_iff (n : Size) (i : Nat) (f : Frame) :
    (i,f) ∈ prepare n ↔ Prepares n i f := by
  have e : prepare n = (LostNasal.finite n).map (fun z => (2,z)) := by cases n <;> rfl
  rw [e,transfer]
  simp only [List.mem_map,Prod.mk.injEq,LostNasal.finite_iff]
  constructor
  · rintro ⟨_,h,rfl,rfl⟩
    exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨f,h,rfl,rfl⟩

def stage : Pass Size Nat Frame where
  accepts _ := True
  allows := Prepares
  run := prepare
  checked := prepare_iff
  progress n := by
    refine iff_of_true trivial ⟨2,LostNasal.reduce n (afterLoss 2), (prepare_iff ..).mp ?_⟩
    cases n <;> exact List.mem_singleton_self _

def machine := stage.chain LostNasal.editPass (fun _ _ _ _ => trivial)

-- connects: Panini.Certified.StemChanges | Panini.Whole.LostNasal | path_iff | The right flank selected by mit determines which n disappears before ending-sensitive processing.
theorem path_iff (n : Size) (i : Nat) (f : Frame) (c : LostNasal.Cause) (w : Form) :
    ((i,f,c),w) ∈ machine.run n ↔ Prepares n i f ∧
      ∃ u, LostNasal.Edited f c u ∧ w = u ++ f.ending :=
  machine.checked n (i,f,c) w

theorem recover (n : Size) (i : Nat) (f : Frame) (c : LostNasal.Cause) (w : Form) :
    ((i,f,c),w) ∈ machine.run n ↔ i = 2 ∧
      ((Sum.inl n,f,c),w) ∈ LostNasal.grammar.run (.present .bhanj n) := by
  rw [path_iff,transfer,LostNasal.path_iff]
  simp only [LostNasal.Derivation,LostNasal.Analysis,true_and,and_assoc]

theorem progress (n : Size) : ∃ w, w ∈ machine.outputs n := by
  obtain ⟨t,w,h⟩ := (machine.progress n).mp trivial
  exact ⟨w,(machine.realizes n w).mpr ⟨t,h⟩⟩

/-- Five cuts, one frame and one continuation. All passes are finite. -/
theorem bound (n : Size) :
    host.length + 1 = 5 ∧ (prepare n).length = 1 ∧ (machine.run n).length = 1 := by
  cases n <;> exact ⟨rfl,rfl,rfl⟩

theorem witnesses :
    (trial 2).proposed = "Bananj".toList ∧ afterLoss 2 = "Banaj".toList ∧
    machine.outputs .one = ["Banajti".toList] ∧ machine.outputs .two = ["Banjtas".toList] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    ¬ Technical.insertSpec {trial 2 with add := .other sign.bodyOf [.«ś»]} ∧
    (∀ w, ¬ StemChanges.PostInfix (seam 3 w)) ∧
    (∀ n f c w, ((3,f,c),w) ∉ machine.run n) := by
  refine ⟨?_,?_,?_⟩
  · rw [← Technical.exactMit.iff_spec]
    exact Bool.false_ne_true
  · rintro w ⟨_,r,h,_⟩
    change ['j'] = 'n' :: r at h
    exact (by decide : 'j' ≠ 'n') (List.cons.inj h).1
  · intro n f c w h
    exact (by decide : 3 ≠ 2) ((recover ..).mp h).1

end Panini.Whole.BasisPlace
