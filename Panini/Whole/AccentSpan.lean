import Panini.Whole.GroupContrast
import Panini.Whole.GatiPrefix

namespace Panini.Whole.VerbalGroup
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

/-!
# Licensing the attached words

This branch asks for a contiguous block of attached upasargas.
A gati-only word, even if accepted in the same position by the
general placement procedure, cannot enter this block.
-/

structure Request where
  verb : Word
  action : Particles.Action
  before : List (Gati.Word × Contour)
  stem : Contour
  ending : Contour
  external : Tin.Context
  blame : Blame := {}

def span (z : Request) : Gati.Span :=
  ⟨z.action,z.verb.key,z.before.map Prod.fst,[]⟩

def mode (z : Request) : B017.Register :=
  if z.external.vedic then .vedic else .ordinary

def input (z : Request) : Input :=
  ⟨{z.verb with motion := z.action.motion},z.before.map (fun (w,p) => (Gati.key w.item,p)),
    z.stem,z.ending,z.external,z.blame⟩

def attached (xs : List Gati.Site) := xs.map fun _ => Gati.Result.preverb

def Licensed (z : Request) :=
  Gati.Reading (mode z) true (Gati.left (span z)) (attached (Gati.left (span z)))

def approved (x : Gati.Site) (j : Nat) :=
  Gati.checked x j true && Gati.decode x true == .preverb

theorem approval (x : Gati.Site) (j : Nat) :
    approved x j = true ↔ Gati.Legal x .preverb := by
  rw [approved,Bool.and_eq_true,Gati.checked_iff,beq_iff_eq]
  constructor
  · rintro ⟨p,e⟩
    exact e ▸ (Gati.resolves _ _ p).1
  · exact Gati.recovers x .preverb

def validate (j : Nat) : List Gati.Site → Bool
  | [] => true
  | x :: xs => approved x j && validate (j+1) xs

theorem validation (j : Nat) (xs : List Gati.Site) :
    validate j xs = true ↔ Gati.Assign xs (attached xs) := by
  induction xs generalizing j with
  | nil => exact iff_of_true rfl trivial
  | cons x xs ih =>
    rw [validate,Bool.and_eq_true,approval,ih]
    rfl

theorem aligned (xs : List Gati.Site) (reg : B017.Register) :
    Gati.Positions reg true (attached xs) := by
  intro m t r e _
  refine .inr ⟨rfl,?_⟩
  intro u h
  have d : u ∈ attached xs := e.symm ▸ List.mem_append_left (r :: t) h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp d
  exact (Gati.verbal_iff _).mpr rfl

def test (z : Request) := validate 0 (Gati.left (span z))

theorem admitted (z : Request) :
    test z = true ↔ Licensed z := by
  rw [test,validation,Licensed,Gati.Reading,and_iff_left (aligned (Gati.left (span z)) (mode z))]

theorem label_path (z : Request) :
    test z = true ↔ (attached (Gati.left (span z)),[]) ∈
      (Gati.analyze (mode z)).outputs (span z) := by
  rw [admitted,Gati.full]
  exact (and_iff_left (show Gati.Reading (mode z) false (Gati.right (span z)) [] from
    ⟨trivial,by simp [Gati.Positions]⟩)).symm


theorem collect_all (xs : List Gati.Site) :
    Gati.collect xs (attached xs) = (xs.map Gati.token).map Stack.Token.word := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (Gati.token x).word :: Gati.collect xs (attached xs) =
      (Gati.token x).word :: (xs.map Gati.token).map Stack.Token.word
    rw [ih]

theorem names (z : Request) :
    Gati.prefixes (span z) (attached (Gati.left (span z))) [] = (head (input z)).preverbs := by
  rw [Gati.prefixes,collect_all]
  simp only [Gati.left,List.map_reverse,(Gati.prepared ..).1,List.reverse_reverse]
  change (((z.before.map Prod.fst).map Gati.toToken).map Stack.Token.word) ++ [] = _
  simp [head,input,Function.comp_def,Gati.toToken]

def run (z : Request) := if test z then generate (input z) else []

def Parse (z : Request) (bs : Bool × Bool) (p : Pitches) :=
  Licensed z ∧ Derives (input z) bs p

theorem parses (z : Request) (bs : Bool × Bool) (p : Pitches) :
    (bs,p) ∈ run z ↔ Parse z bs p := by
  unfold run Parse
  cases a : test z <;> simp [← admitted,a,checked]

def attachedWord : Pass Request (Bool × Bool) Pitches where
  accepts z := Licensed z ∧ Valid (input z)
  allows := Parse
  run := run
  checked := parses
  progress z := by
    simp only [Parse,progress,exists_and_left]

theorem group (z : Request) (p : Pitches) :
    p ∈ attachedWord.outputs z ↔
    (attached (Gati.left (span z)),[]) ∈ (Gati.analyze (mode z)).outputs (span z) ∧
    (head (input z)).preverbs = Gati.prefixes (span z) (attached (Gati.left (span z))) [] ∧
    ∃ bs, Derives (input z) bs p := by
  rw [Pass.realizes,← label_path,admitted,names]
  change (∃ bs, Parse z bs p) ↔ _
  simp only [Parse,exists_and_left,eq_self_iff_true,true_and]

theorem attainable (z : Request) :
    (∃ x ∈ attachedWord.outputs z, ∃ y ∈ attachedWord.outputs z,
      ∃ v ∈ attachedWord.outputs z, x ≠ y ∧ x ≠ v ∧ y ≠ v) ↔
    Licensed z ∧ Triple (input z) := by
  have e (x : Pitches) : x ∈ attachedWord.outputs z ↔
      Licensed z ∧ x ∈ grammar.outputs (input z) := by
    rw [group,← label_path,admitted,names,complete]
    simp
  simp only [e,Triple]
  constructor
  · rintro ⟨x,⟨a,k⟩,y,⟨_,l⟩,v,⟨_,m⟩,h⟩
    exact ⟨a,x,k,y,l,v,m,h⟩
  · rintro ⟨a,x,k,y,l,v,m,h⟩
    exact ⟨x,⟨a,k⟩,y,⟨a,l⟩,v,⟨a,m⟩,h⟩

end Panini.Whole.VerbalGroup
