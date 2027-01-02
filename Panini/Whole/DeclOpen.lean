import Panini.Whole.DeclOpenVowel
import Panini.Whole.DeclOpenS
import Panini.Whole.DeclOpenStops
import Panini.Whole.DeclReading
import Panini.Whole.DeclParty

/-!
# Any ordinary right continuation starting with short a

The left-hand word is a counted, inflected regular short-a nominal.
The right-hand word is supplied as phones with an initial short a
already identified. Its entire remaining sequence is arbitrary. The
three procedures retain their ordinary environment (no special lexical
analysis, pluta or additional accent rules). This distinction matters
when the following word is itself the result of further junctions.
-/
namespace Panini.Whole.DeclOpen
open Batch Grammar
open B063 (Count Case)
open B126 (Form)
open Paradigm (Gender)
open DeclParty (View Coherent row)
open Nominal (Numbered BaseOf)
open DeclCode (core)

def contact (s : String) (du : Bool) (t : Form) :=
  DeclOpenVowel.run du s t ++ DeclOpenS.run s t ++ DeclOpenStops.run s t

private theorem cells (live : Bool) (g : Gender) (d : Case) (n : Count) :
    let s := Nominal.writes live (Nominal.underlying g d n)
    DeclOpenVowel.core (n == .du) s ++ DeclOpenS.core s ++ DeclOpenStops.core s =
      core live g d n := by
  cases live <;> cases g <;> cases d <;> cases n <;> rfl

-- connects: Panini.Whole.DeclOpenS | Panini.Whole.DeclOpenVowel | contacts | The complete cell calculation commutes with attaching any remainder of the following word.
theorem contacts (b : String) (g : Gender) (d : Case) (n : Count) (t : Form) :
    contact (DeclBefore.ending b g d n) (n == .du) t =
      (core (Nominal.scan b) g d n).map (· ++ Ru.spell t) := by
  rw [contact,DeclOpenVowel.exact,DeclOpenS.exact,DeclOpenStops.exact,
    ← List.map_append,← List.map_append,DeclBefore.ending,cells]

def inflect (x : Nominal.Request) (t : Form) :=
  (DeclBefore.run x).flatMap fun u =>
    (contact u.2.1 u.2.2 t).map (u.1 ++ ·)

theorem admitted (x : Nominal.Request) (t : Form) (w : String) :
    w ∈ inflect x t ↔ ∃ b n, BaseOf x.stem b ∧ Numbered x.count n ∧
      ∃ s ∈ core (Nominal.scan b) x.gender x.cas n, w = b ++ s ++ Ru.spell t := by
  rw [inflect,List.mem_flatMap]
  constructor
  · rintro ⟨⟨b,s,d⟩,e,h⟩
    obtain ⟨hb,n,hn,j,rfl⟩ := (DeclBefore.licensed ..).mp e
    rw [(DeclBefore.spells_iff hb ..).mp j,contacts] at h
    obtain ⟨_,f,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,r,rfl⟩ := List.mem_map.mp f
    exact ⟨b,n,hb,hn,x,r,(String.append_assoc ..).symm⟩
  · rintro ⟨b,n,hb,hn,s,h,rfl⟩
    refine ⟨(b,_,_),(DeclBefore.licensed ..).mpr
      ⟨hb,n,hn,(DeclBefore.spells_iff hb ..).mpr rfl,rfl⟩,?_⟩
    rw [contacts]
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨s,h,rfl⟩,(String.append_assoc ..).symm⟩

def run (v : View) (b : String) (g : Gender) (t : Form) :=
  if DeclParty.fits v then
    (Arguments.simple.plan.select (DeclParty.input v (b ++ "a") g)).flatMap fun z =>
      inflect z.2 t
  else []

def Piece (v : View) (b : String) (g : Gender) (s : String) :=
  Coherent v ∧ BaseOf (b ++ "a") b ∧
    ∃ n, Numbered v.focus.count n ∧ s ∈ core (Nominal.scan b) g (row v.role) n

-- connects: Panini.Whole.DeclParty | Panini.Whole.DeclBefore | exact | Check a fully counted argument against the actual remaining sounds instead of a supplied word class.
theorem exact (v : View) (b : String) (g : Gender) (t : Form) (w : String) :
    w ∈ run v b g t ↔ ∃ s, Piece v b g s ∧ w = b ++ s ++ Ru.spell t := by
  simp only [run,List.mem_ite_nil_right,DeclParty.fits_iff,List.mem_flatMap,admitted]
  constructor
  · rintro ⟨hv,⟨⟨d,m⟩,x⟩,h,p,n,hb,hn,s,j,e⟩
    obtain ⟨_,k,r,rfl⟩ := (Arguments.simple.plan.select_exact ..).mp h
    have pp : p = b := DeclReading.unique hb
    subst p
    have a : d = row v.role := (DeclParty.permits v hv m d).mp r
    have eq : m = n := Construction.number_unique k hn
    subst d n
    exact ⟨s,⟨hv,hb,m,k,j⟩,e⟩
  · rintro ⟨s,⟨hv,hb,n,hn,j⟩,e⟩
    refine ⟨hv,((row v.role,n),_),(Arguments.simple.plan.select_exact ..).mpr
      ⟨⟨_,hb⟩,hn,(DeclParty.permits v hv n _).mpr rfl,rfl⟩,b,n,hb,hn,s,j,e⟩

theorem inhabited (v : View) (b : String) (g : Gender) :
    (∃ s, Piece v b g s) ↔ Coherent v ∧ BaseOf (b ++ "a") b := by
  constructor
  · exact fun ⟨_,h,a,_⟩ => ⟨h,a⟩
  · rintro ⟨a,h⟩
    have num : ∃ n, Numbered v.focus.count n := by
      have k := a.2.1
      by_cases i : v.focus.count = 1
      · exact ⟨.sg,i⟩
      by_cases j : v.focus.count = 2
      · exact ⟨.du,j⟩
      exact ⟨.pl,show 3 ≤ v.focus.count by omega⟩
    obtain ⟨n,k⟩ := num
    obtain ⟨w,j⟩ := List.length_pos_iff_exists_mem.mp
      (DeclCode.sizes b g (row v.role) n .place).2.1
    obtain ⟨s,f,_⟩ := (DeclCode.form_iff ..).mp j
    exact ⟨s,a,h,n,k,f⟩

theorem progress (v : View) (b : String) (g : Gender) (t : Form) :
    run v b g t ≠ [] ↔ Coherent v ∧ BaseOf (b ++ "a") b := by
  rw [← inhabited v b g]
  constructor
  · intro h
    obtain ⟨_,a⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨s,p,_⟩ := (exact ..).mp a
    exact ⟨s,p⟩
  · rintro ⟨s,p⟩
    exact List.ne_nil_of_mem ((exact ..).mpr ⟨s,p,rfl⟩)

end Panini.Whole.DeclOpen
