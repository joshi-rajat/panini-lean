import Panini.Whole.RuCompetition

/-!
# The possible pronunciations of y from ru

Keep optional light articulation separate from retention and
loss. A compulsory loss must also remove the light option.
-/

namespace Panini.Whole.Ru
open Batch Certified
open B126 (Phone)
open ConsonantChoice (PlaceInText Seen)

open Sibilants

inductive Voice where | light | full | lost
  deriving DecidableEq, Repr

def stage (r : Phone) (unj : Bool) (x : Letter) (xs : List Letter) : Glide :=
  {c := {x,y := .plain r,before := [lit .a],out := ⟨xs,[.plain r]⟩},
    sourceRu := true,next := if unj then .unj else .other}

def forced (r : Phone) (unj : Bool) (x : Letter) :=
  let q := stage r unj x []
  particleU q || allSchools q

def defers (r : Phone) := soften (stage r false (lit .y) [lit .y])
def weak (r : Phone) := soften (stage r false (lit .y) [.weakY])

def free (r : Phone) (v : Voice) :=
  match v with
  | .light => weak r
  | .full => defers r && sakalya (stage r false (lit .y) [lit .y])
  | .lost => defers r && sakalya (stage r false (lit .y) [])

def Force (r : Phone) (unj : Bool) :=
  (unj = true ∧ r.radical = .u) ∨ zone (some r) = .hash

theorem force_iff (r : Phone) (unj : Bool) (x : Letter) (h : x = lit .y ∨ x = .weakY) :
    forced r unj x = true ↔ Force r unj := by
  have k : Among (.plain r) soft ↔ zone (some r) = .hash := by
    simp [Among,base]
    cases r with
    | p sym => cases sym <;> decide
    | _ => decide
  have a : ABefore (stage r unj x []).c := ⟨lit .a,rfl,rfl⟩
  have l : Left (stage r unj x []) := .inl a
  rw [forced,Bool.or_eq_true,exactParticle.iff_spec,exactAll.iff_spec,ParticleSpec,AllSpec]
  simp only [a,l]
  rcases h with rfl|rfl <;> cases unj <;> simp [stage,Lost,base,k,Force]

theorem free_iff (r : Phone) (v : Voice) :
    free r v = true ↔ zone (some r) ≠ .hard := by
  have k : Ash (.plain r) ↔ zone (some r) ≠ .hard := by
    rw [← ash_iff]
    cases r with
    | p sym => cases sym <;> decide +kernel
    | _ => decide +kernel
  cases v <;> simp [free,weak,defers,exactLight.iff_spec,exactSakalya.iff_spec,stage,
    LightSpec,SakalyaSpec,AtAsh,k,Left,ABefore,base,lit,Phone.radical,Same,Output,Lost]

def voices (r : Phone) (unj : Bool) :=
  [Voice.light,.full,.lost].filter fun v =>
    let src := if v = .light then Letter.weakY else lit .y
    if forced r unj src then v == .lost else free r v

theorem stated (r : Phone) (unj : Bool) (h : zone (some r) ≠ .hard) :
    voices r unj =
      if (unj && r.radical == .u) || zone (some r) == .hash then [.lost]
      else [.light,.full,.lost] := by
  have k (x : Letter) (b : x = lit .y ∨ x = .weakY) :
      forced r unj x = ((unj && r.radical == .u) || zone (some r) == .hash) := by
    apply Bool.eq_iff_iff.mpr
    simp [force_iff r unj x b,Force]
  have s (v : Voice) := (free_iff r v).mpr h
  simp only [voices,List.filter_cons,List.filter_nil,↓reduceIte,
    show Voice.full ≠ .light by decide,show Voice.lost ≠ .light by decide,
    k .weakY (.inr rfl),k (lit .y) (.inl rfl),s]
  cases (unj && r.radical == .u || zone (some r) == .hash) <;> rfl

end Panini.Whole.Ru
