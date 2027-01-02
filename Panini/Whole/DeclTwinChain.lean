import Panini.Whole.DeclAdjacent
import Panini.Whole.DeclPitchActor

/-!
# Identifying namesakes from pairwise evidence

The second person in every sighting is the same object, 9. After the
first sighting the object comes first. Both 7 and 8 can be the actor,
and have identical names. Each adjacent pair receives its own supplied
accent frame. No frame supplies an actor's identity.
-/

namespace Panini.Whole.DeclTwinChain

open DeclAdjacent (Step Test link paths build)
open DeclChain (Scene)
open DeclStory (Reading)
open DeclPitchActor (high low score scene)
open DeclInfer (trial)

inductive Clue where
  | same
  | different
  | either
  deriving DecidableEq, Repr

def test : Clue → Test
  | .same => ⟨score "aha" 0,low⟩
  | .different => ⟨score "ca" 0,low⟩
  | .either => ⟨score "ca" 0,high⟩

def next : Scene := ⟨{DeclStory.twins with plan := .free},"avastāramavatārotrapaśyati"⟩

def chain (cs : List Clue) : List Step := cs.map fun c => (test c,next)

def who (b : Bool) : Nat := if b then 8 else 7

def atScene (first : Bool) := if first then scene else next

def reading (first i : Bool) : Reading :=
  let a := who i
  if first then
    (a,[⟨⟨a,1⟩,.agent,"avatār",.masc⟩,⟨⟨9,1⟩,.object,"vastār",.masc⟩])
  else
    (a,[⟨⟨9,1⟩,.object,"avastār",.masc⟩,⟨⟨a,1⟩,.agent,"vatār",.masc⟩])

def starts (u : Nat) :=
  (DeclInfer.read (trial u) true scene.roster scene.text).map fun r => r.2.2

theorem initial :
    starts 4 = [reading true false,reading true true] ∧
    starts 7 = [reading true true] ∧ starts 8 = [reading true false] := by
  decide +kernel

def allowed (i : Bool) : Clue → List Bool
  | .same => [i]
  | .different => [!i]
  | .either => [false,true]

theorem options (u : Nat) :
    DeclChain.options (trial u) true next = [reading false false,reading false true] := by
  change DeclChain.options (trial 4) true next = _
  decide +kernel

theorem transition (u : Nat) (first i : Bool) (c : Clue) :
    (DeclChain.options (trial u) true next).filter
      (link (trial u).vedic (atScene first) (reading first i) (test c)) =
      (allowed i c).map (reading false) := by
  rw [options]
  change List.filter (link false (atScene first) (reading first i) (test c))
      [reading false false,reading false true] = _
  cases first <;> cases i <;> cases c <;> decide +kernel

end Panini.Whole.DeclTwinChain
