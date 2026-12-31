import Panini.Whole.HiMarks

/-!
# Where hi can change or be lost

The supplied SLP1 aṅga is the one immediately before the command
ending. The origin of its last segment distinguishes affixal u from
root material. The comparison excludes an augment before hi, tātaṅ,
ciṇ and subsequent changes to the stem or the ending.
-/

namespace Panini.Whole.Directive
open Batch Certified.StemElisions

structure Site where
  key : Stem
  before : Text
  last : Char
  source : UOrigin

def current (s : Site) := s.before ++ [s.last]

def order (s : Site) (v : Bool) (x : B062.Imperative) (r : Slot) : Order :=
  ⟨s.key,current s,following x,v,r⟩

def onU (s : Site) (v : Bool) (x : B062.Imperative) (r : Slot) : UCommand :=
  {left := s.before, last := s.last,origin := s.source,following := following x,
   vedic := v,out := r}

def changed := Slot.visible ['D','i']
def retained := Slot.visible ['h','i']

def RegularChange (s : Site) := s.key = .hu ∨ Jhal s.last

def Listed (s : Site) := s.key = .sru ∨ s.key = .srnu ∨ s.key = .prFill ∨
  s.key = .kr ∨ s.key = .vrN ∨ s.key = .vrY

def Change (s : Site) (v p : Bool) :=
  RegularChange s ∨ (v = true ∧ Listed s) ∨ (v = true ∧ p = true)

def WeakU (s : Site) :=
  s.last = 'u' ∧ (s.source = .u ∨ s.source = .otherAffix) ∧ ¬Cluster s.before

def lose (s : Site) (v : Bool) (x : B062.Imperative) :=
  afterA (order s v x .luk) || afterU (onU s v x .luk)

def Drop (s : Site) := s.last = 'a' ∨ WeakU s

def shift (s : Site) (v : Bool) (x : B062.Imperative) :=
  let q := order s v x changed
  dhi regular q || dhi vedicList q || dhi notNgit q

theorem terminal (s : Site) (c : Char) :
    (∃ z, current s = z ++ [c]) ↔ s.last = c := by
  constructor
  · rintro ⟨z,h⟩
    have k := congrArg List.getLast? h
    simpa [current] using k
  · rintro rfl
    exact ⟨_,rfl⟩

theorem con (p : Bool) : Consonant (following (hi p)) :=
  ⟨'h',['i'],(inherited p).1,by unfold Hal Jhal; decide⟩

theorem change_iff (s : Site) (v p : Bool) :
    shift s v (hi p) = true ↔ Change s v p := by
  have j : (∃ z c, current s = z ++ [c] ∧ Jhal c) ↔ Jhal s.last := by
    constructor
    · rintro ⟨z,c,e,h⟩
      rw [(terminal ..).mp ⟨z,e⟩]
      exact h
    · exact fun h => ⟨_,_,rfl,h⟩
  have k : ('N' ∉ (following (hi p)).marks) ↔ p = true := by
    rw [(inherited p).2]
    cases p <;> decide
  have d : Dhi (order s v (hi p) changed) := ⟨rfl,rfl⟩
  simp only [shift,Bool.or_eq_true,exactRegular.iff_spec,exactVedicList.iff_spec,
    exactNotNgit.iff_spec,Regular,VedicList,NotNgit,d,true_and]
  simp only [order,con,true_and,j,k,Change,RegularChange,Listed,or_assoc]

theorem drop_iff (s : Site) (v : Bool) (x : B062.Imperative) :
    lose s v x = true ↔ Drop s := by
  have tag : (following x).tag = .hi := rfl
  simp only [lose,Bool.or_eq_true,exactAfterA.iff_spec,exactAfterU.iff_spec,AfterA,
    AfterU,UDomain,order,onU,terminal,tag,true_or,and_true,Drop,WeakU]

theorem extra_iff (s : Site) (v p : Bool) :
    afterU (onU s v (hi p) retained) = true ↔ WeakU s ∧ v = true := by
  have tag : (following (hi p)).tag = .hi := rfl
  simp [exactAfterU.iff_spec,AfterU,onU,retained,UDomain,WeakU,tag,(inherited p).1]

end Panini.Whole.Directive
