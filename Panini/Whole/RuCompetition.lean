import Panini.Whole.RuRoute

/-!
# Resolve the competition before continuing the boundary derivation

Keep the two named visibility exceptions independent. A third switch
decides which rule wins when both u and y can replace ru.
-/

namespace Panini.Whole.Ru
open Batch Certified
open B126 (Phone)
open ConsonantChoice (PlaceInText Seen)

structure Policy where
  access : Access
  preferU : Bool
  deriving DecidableEq, Repr

def chosen : Policy := ⟨named,true⟩

structure Offers where
  u : Bool
  y : Bool
  h : Bool
  deriving DecidableEq, Repr

inductive Step where | u | y | visarga
  deriving DecidableEq, Repr

def propose (p : Access) (body : List Char) (r : Option Phone) : Offers :=
  if ru body (body ++ ['a'],.ru) then
    ⟨r.any (early p),r.any (glide p),breath body r⟩
  else ⟨false,false,false⟩

def forecast (p : Access) : Zone → Offers
  | .pause | .hard => ⟨false,false,true⟩
  | .shortA => ⟨p.a,true,false⟩
  | .hash => ⟨p.hash,true,false⟩
  | .rest => ⟨false,true,false⟩

theorem not_pause (r : Phone) : zone (some r) ≠ .pause := by
  cases r with
  | p sym => cases sym <;> decide
  | _ => decide

theorem offers (p : Access) (body : List Char) (r : Option Phone) :
    propose p body r = forecast p (zone r) := by
  have k := (tagged body _).mpr rfl
  rw [propose,if_pos k]
  cases r with
  | none =>
    have a := (breath_iff body none).mpr (.inl rfl)
    rw [a]
    rfl
  | some x =>
    have a := early_iff p x
    have b := glide_iff p x
    have c := breath_iff body (some x)
    have j := not_pause x
    simp only [Option.any_some]
    cases hz : zone (some x) <;>
      simp [hz,forecast] at a b c j ⊢ <;> simp_all

def resolve (first : Bool) (v : Offers) : Option Step :=
  if v.h then some .visarga
  else if v.u && (first || !v.y) then some .u
  else if v.y then some .y
  else none

def run (p : Policy) (body : List Char) (r : Option Phone) :=
  resolve p.preferU (propose p.access body r)

def effective (p : Policy) : Access :=
  ⟨p.access.a && p.preferU,p.access.hash && p.preferU⟩

def outcome (a : Access) : Zone → Step
  | .pause | .hard => .visarga
  | .shortA => if a.a then .u else .y
  | .hash => if a.hash then .u else .y
  | .rest => .y

-- connects: Panini.Whole.Visibility | Panini.Certified.Hiatus | total | Derive a unique next operation at every final short as for all visibility and priority choices.
theorem total (p : Policy) (body : List Char) (r : Option Phone) :
    run p body r = some (outcome (effective p) (zone r)) := by
  rw [run,offers]
  obtain ⟨⟨a,b⟩,u⟩ := p
  cases zone r <;> cases a <;> cases b <;> cases u <;> decide

def sensitive (a : Access) (body : List Char) (r : Option Phone) :=
  run ⟨a,true⟩ body r ≠ run ⟨a,false⟩ body r

theorem priority (a : Access) (body : List Char) (r : Option Phone) :
    sensitive a body r ↔
      (zone r = .shortA ∧ a.a = true) ∨ (zone r = .hash ∧ a.hash = true) := by
  rw [sensitive,total,total]
  obtain ⟨b,c⟩ := a
  cases zone r <;> cases b <;> cases c <;> decide

def equivalent (p q : Policy) := ∀ body r, run p body r = run q body r

theorem pair (p q : Policy) :
    (run p [] (some (.p .a)) = run q [] (some (.p .a)) ∧
     run p [] (some (.p .bh)) = run q [] (some (.p .bh))) ↔
    effective p = effective q := by
  simp only [total,Option.some.injEq]
  obtain ⟨b,c⟩ := effective p
  obtain ⟨u,v⟩ := effective q
  cases b <;> cases c <;> cases u <;> cases v <;> decide

theorem equivalence (p q : Policy) : equivalent p q ↔ effective p = effective q := by
  constructor
  · intro h
    exact (pair p q).mp ⟨h ..,h ..⟩
  · intro h body r
    rw [total,total,h]

theorem identifies (p : Policy) : equivalent p chosen ↔ p = chosen := by
  rw [equivalence]
  obtain ⟨⟨a,b⟩,u⟩ := p
  cases a <;> cases b <;> cases u <;> decide

end Panini.Whole.Ru
