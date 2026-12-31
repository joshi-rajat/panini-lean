import Panini.Whole.Predicate

/-!
# Joined clauses with two noun histories and a verb record

The left and middle word are read directly from the retained pre-pause
states. The verb alone is finalized at pause. The reference for the
resulting utterance lists separate participant variants and final verbs.
The finite language and the data assumptions are those of Panini.Clause.
-/

namespace Panini.Whole.Frame
open Grammar Batch Derivation Integration
open Clause (Reading actorCase)
open VerbalStem (Branch)

structure Record where
  agent : Limb
  patient : Limb
  verb : Branch

/-- Phrase junctions consume the genuine pre-pause segments. -/
def join (a p v : String) : List String :=
  (Clause.verbAtPause v).flatMap fun final =>
    (Clause.patientBefore p final).flatMap fun right =>
      Clause.actorBefore a right

def realize (s : Bool) (r : Reading) : List (Record × String) :=
  ((nouns s).run (boys r)).flatMap fun a =>
  ((nouns s).run (fruit r)).flatMap fun p =>
  (verbs r).flatMap fun v =>
    (join (spells a) (spells p) (VerbalStem.render v)).map fun w => (⟨a,p,v⟩,w)

/-- The specification is independent of the phrase operations. -/
def Licensed (r : Reading) (h : Record) (w : String) :=
  Proper (boys r) h.agent ∧ Proper (fruit r) h.patient ∧
    h.verb = expected r ∧ w ∈ Clause.spellings r

theorem initial (s : Bool) (r : Reading) :
    ((nouns s).run (boys r)).map spells =
      ["bāl" ++ Nominal.underlying .masc (actorCase r.voice) r.cooks] := by
  have a := actors s r
  rw [Clause.beforePause,Nominal.table_agrees,List.map_singleton] at a
  simpa only [Pass.outputs,List.map_map,Function.comp_def,spells] using a

theorem middle (s : Bool) (r : Reading) :
    ((nouns s).run (fruit r)).map spells = [Clause.patientWord r.fruit] :=
  by simpa only [Pass.outputs,List.map_map,Function.comp_def,spells] using patients s r

theorem joint (r : Reading) :
    join ("bāl" ++ Nominal.underlying .masc (actorCase r.voice) r.cooks)
      (Clause.patientWord r.fruit) (Clause.finite r.voice (Clause.governs r)) =
      Clause.spellings r := by
  rcases r with ⟨v,a,p⟩
  cases v <;> cases a <;> cases p <;> rfl

theorem realize_iff (s : Bool) (r : Reading) (h : Record) (w : String) :
    (h,w) ∈ realize s r ↔ Licensed r h w := by
  rcases h with ⟨a,p,v⟩
  simp only [realize,List.mem_flatMap,List.mem_map,one_verb,List.mem_singleton,
    Prod.mk.injEq,Record.mk.injEq,Licensed]
  constructor
  · rintro ⟨_,ha,_,hp,_,rfl,_,hw,⟨rfl,rfl,rfl⟩,rfl⟩
    have ea := List.mem_map_of_mem (f := spells) ha
    have ep := List.mem_map_of_mem (f := spells) hp
    rw [initial,List.mem_singleton] at ea
    rw [middle,List.mem_singleton] at ep
    rw [ea,ep,one_text,joint] at hw
    exact ⟨(proper_iff _ _ _).mp ha,(proper_iff _ _ _).mp hp,rfl,hw⟩
  · rintro ⟨ha,hp,rfl,hw⟩
    have a' := (proper_iff s _ _).mpr ha
    have p' := (proper_iff s _ _).mpr hp
    have ea := List.mem_map_of_mem (f := spells) a'
    have ep := List.mem_map_of_mem (f := spells) p'
    rw [initial,List.mem_singleton] at ea
    rw [middle,List.mem_singleton] at ep
    refine ⟨a,a',p,p',_,rfl,w,?_,⟨rfl,rfl,rfl⟩,rfl⟩
    rw [ea,ep,one_text,joint]
    exact hw

-- connects: Panini.Whole.Frame | Panini.Clause | projected | Projecting actual pre-pause paths recovers all earlier utterances in the same order with the same multiplicities.
theorem projected (s : Bool) (r : Reading) :
    (realize s r).map Prod.snd = Clause.utter r := by
  let f := fun a => (((nouns s).run (fruit r)).map spells).flatMap fun p =>
    join a p (VerbalStem.render (expected r))
  calc
    _ = (((nouns s).run (boys r)).map spells).flatMap f := by
      simp [f,realize,one_verb,List.map_flatMap,List.flatMap_map,Function.comp_def]
    _ = Clause.utter r := by
      rw [initial]
      simp [f,middle,one_text,joint,Clause.utter_exact]

theorem nonempty (r : Reading) : Clause.spellings r ≠ [] := by
  rcases r with ⟨v,a,p⟩
  cases v <;> cases a <;> cases p <;> decide

def sentence (s : Bool) : Pass Reading Record String where
  accepts _ := True
  allows := Licensed
  run := realize s
  checked := realize_iff s
  progress r := by
    have h : (realize s r).map Prod.snd ≠ [] := by
      rw [projected,Clause.utter_exact]
      exact nonempty r
    simp only [← realize_iff s]
    cases hm : realize s r with
    | nil => rw [hm] at h; exact (h rfl).elim
    | cons p ps => exact iff_of_true trivial ⟨p.1,p.2,by simp⟩

theorem complete (s : Bool) (r : Reading) (w : String) :
    w ∈ (sentence s).outputs r ↔ ∃ h, Licensed r h w := (sentence s).realizes r w

theorem outputs (s : Bool) (r : Reading) : (sentence s).outputs r = Clause.utter r :=
  projected s r

theorem recover (s : Bool) (r : Reading) (w : String) :
    w ∈ (sentence s).outputs r ↔ Clause.analyze w = [r] := by
  rw [outputs]
  refine ⟨Clause.inverse, fun h => ?_⟩
  rw [← Clause.mem_analyze,h]
  simp

theorem distinct (s : Bool) :
    (Clause.all.flatMap (sentence s).outputs).length = 40 ∧
    (Clause.all.flatMap (sentence s).outputs).Nodup := by
  rw [show (sentence s).outputs = Clause.utter from funext (outputs s)]
  exact Clause.size_and_unique.2

end Panini.Whole.Frame
