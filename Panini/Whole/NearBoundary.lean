import Panini.Whole.NearGlide
import Panini.Whole.NearSoft

/-!
# Two internal boundaries and the onset of the dependent noun

Represent each complete repeated adverb by its own reading.
The unaccented display removes spaces and avagraha.
-/

namespace Panini.Whole.Near
open Batch Certified
open Repetition (Form Nearness)

inductive Mode where
  | upKeep | upGlide | onKeep | onGlide | downKeep | downMerge
  deriving DecidableEq, Repr

def Mode.head : Mode → Head
  | .upKeep | .upGlide => .upari
  | .onKeep | .onGlide => .adhi
  | .downKeep | .downMerge => .adhas

def Mode.text : Mode → String
  | .upKeep => "upariupari"
  | .upGlide => "uparyupari"
  | .onKeep => "adhiadhi"
  | .onGlide => "adhyadhi"
  | .downKeep => "adhoadho"
  | .downMerge => "adhodho"

def modes (m : Manner) : Head → List Mode
  | .upari => [.upKeep,.upGlide]
  | .adhi => [.onKeep,.onGlide]
  | .adhas => [if unmerged m then .downKeep else .downMerge]

def result (v : Mode) (w : String) := (v,v.text ++ w)

def assemble (m : Manner) (h : Head) (p : Echo.Pair) (w : String) :
    List (Mode × String) :=
  if (first w).isSome then
    match h with
    | .upari =>
      ([Action.keep,.glide].filter (test {} .u)).map fun a =>
        (if a = .keep then Mode.upKeep else .upGlide,
         "upar" ++ (if a = .keep then "i" else "y") ++ "upari" ++ w)
    | .adhi =>
      ([Action.keep,.glide].filter (test {} .a)).map fun a =>
        (if a = .keep then Mode.onKeep else .onGlide,
         "adh" ++ (if a = .keep then "i" else "y") ++ "adhi" ++ w)
    | .adhas =>
      ((Ru.grammar Ru.chosen).outputs (middle m p)).flatMap fun s =>
        let v := if s = "adhoadhas" then Mode.downKeep else .downMerge
        (finalS (s.dropRight 2) w).map (v,·)
  else []

theorem options (n : Next) :
    [Action.keep,.glide].filter (test {} n) = [.keep,.glide] := by
  rw [List.filter_eq_self]
  intro a _
  rw [exactly]
  cases a <;> simp [Allowed]

theorem sequence {i h p} (a : (h,p) ∈ generate i) (m : Manner) (w : String) :
    assemble m h p w =
      if (first w).isSome then (modes m h).map (fun v => result v w) else [] := by
  cases h with
  | upari => simp only [assemble,options]; rfl
  | adhi => simp only [assemble,options]; rfl
  | adhas =>
    simp only [assemble,adhas a m,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      outer,modes,inside]
    cases (first w).isSome <;> cases unmerged m <;> rfl

theorem surface {i h p} (a : (h,p) ∈ generate i) (m : Manner) (w : String)
    (v : Mode) (z : String) :
    (v,z) ∈ assemble m h p w ↔
      Soft w ∧ v ∈ modes m h ∧ z = v.text ++ w := by
  rw [sequence a]
  split
  · rename_i j
    simp [Soft,j,List.mem_map,result,eq_comm (a := z),and_left_comm]
  · rename_i j
    simp [Soft,j]

theorem source {m h v} (k : v ∈ modes m h) : Mode.head v = h := by
  cases h <;> cases v <;> cases hz : unmerged m <;> simp [modes,hz,Mode.head] at k ⊢

end Panini.Whole.Near
