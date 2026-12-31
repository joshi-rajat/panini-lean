import Panini.Whole.GroupRuns

/-!
# Scope of an unmarked repetition count

The grammar records all the episodes, but copies a repeated block
twice regardless of its length. Keep the root and the distinction
between one and many. Do not impose a bound on the hidden count.
-/

namespace Panini.Whole.Loose
open Bhuj
open Group (Part part flatten expand)

def trim (p : Part) : Part := ⟨p.act,min p.extra 1⟩

def core (ps : List Part) := ps.map trim

theorem fixed (ps : List Part) : core ps = ps ↔ Group.Short ps := by
  induction ps with
  | nil => simp [Group.Short,core]
  | cons p ps ih =>
    have s : Group.Short (p :: ps) ↔ p.extra ≤ 1 ∧ Group.Short ps := by simp [Group.Short]
    change trim p :: core ps = p :: ps ↔ _
    rw [List.cons.injEq,ih,s]
    cases p
    simp [trim]
    omega

theorem bounded (ps : List Part) : Group.Short (core ps) := by
  intro p m
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
  exact Nat.min_le_right _ _

theorem idem (ps : List Part) : core (core ps) = core ps := (fixed _).mpr (bounded _)

def outline (bs : List Block) := core (bs.map part)

def clipped (b : Block) := trim (part b)

theorem two (b : Block) :
    clipped b = ⟨b.head.act,if frequent b then 1 else 0⟩ := by
  cases h : b.tail with
  | nil => simp [clipped,trim,part,h,frequent]
  | cons => simp [clipped,trim,part,h,frequent]

def Letters (w : String) (ps : List Part) (cs : List Choice) :=
  ∃ r : Scene, r.blocks.map part = ps ∧ (cs,w) ∈ run r

def roots (w : String) : List Act :=
  w.data.filterMap fun ch =>
    if ch = 'b' then some .eat else if ch = 'p' then some .drink else none

theorem append (u v : String) : roots (u ++ v) = roots u ++ roots v := by
  simp [roots,List.filterMap_append]

theorem local_roots (a : Act) (d : Bool) (e : Next) (c : Choice) :
    roots (chunk a d e c) = if d || decide (c ≠ .gerund) then [a,a] else [a] := by
  cases c with
  | gerund => cases d <;> cases a <;> rfl
  | nasal u v =>
    cases d <;> cases a <;> cases e <;> cases u <;> cases v <;> rfl

theorem whole_roots {x : Main} {bs : List Block} {cs : List Choice}
    (g : Authorized x bs cs) : roots (render bs cs) = flatten (outline bs) := by
  induction bs generalizing cs with
  | nil => cases cs <;> rfl
  | cons b bs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [Authorized] at g
      have lic := g.2.1
      have eq : (frequent b || decide (c ≠ .gerund)) = frequent b := by
        cases t : frequent b
        · simp [t,menus] at lic
          simp [lic]
        · rfl
      rw [render,append,ih g.2.2]
      change roots (chunk b.head.act (frequent b) (next bs) c) ++ _ =
        expand (clipped b) ++ flatten (outline bs)
      rw [local_roots,two,eq]
      cases frequent b <;> rfl

theorem recover_roots {w : String} {ps : List Part} {cs : List Choice}
    (h : Letters w ps cs) : roots w = flatten (core ps) := by
  obtain ⟨r,rfl,k⟩ := h
  obtain ⟨g,rfl⟩ := (normal ..).mp ((Bhuj.exact ..).mp k)
  exact whole_roots g


end Panini.Whole.Loose
