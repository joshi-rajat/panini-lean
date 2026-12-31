import Panini.Whole.AccentGroup
import Panini.Whole.TinVeto

namespace Panini.Whole.VerbalGroup
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

/-!
# How many different contours can the group have?

The decisions on the verb and the group vary independently. Taking
the second lowering erases the first decision. The converse depends
on which tones entered on the verb and on the last preverb.
-/

def first (i : Input) (b : Bool) :=
  Tin.Derives (inner i) b (incoming i b).verb

def second (i : Input) := Authorized i.blame (outer i)

def give (i : Input) (b k : Bool) := finish i.external.opening (adjust (incoming i b) k)

theorem factor (i : Input) (b k : Bool) (r : Pitches) :
    Derives i (b,k) r ↔ first i b ∧ second i k ∧ r = give i b k := by
  simp only [Derives,← exact_group,renewed,eq_self_iff_true,and_true,← last,first,second,give]
  rw [eq_comm]

def low (i : Input) : Pitches :=
  ⟨(i.prefixes.map Prod.snd).map nighata,nighata i.stem,nighata i.ending⟩

theorem erase (i : Input) (b : Bool) : give i b false = low i := by
  have e (p : Contour) : nighata (Tin.pitch p b) = nighata p := by
    cases b <;> simp [Tin.pitch,nighata]
  change Pitches.mk (cascade i.external.opening _ _ ((i.prefixes.map Prod.snd).map nighata))
    (nighata (Tin.pitch i.stem b)) (nighata (Tin.pitch i.ending b)) = _
  rw [reset,e,e]
  rfl

theorem preserve (i : Input) (b : Bool) :
    give i b true = finish i.external.opening (incoming i b) := by
  simp [give,adjust,Tin.pitch]

theorem possibilities (i : Input) (r : Pitches) :
    r ∈ grammar.outputs i ↔
    (first i true ∧ second i true ∧ r = give i true true) ∨
    (first i false ∧ second i true ∧ r = give i false true) ∨
    ((first i true ∨ first i false) ∧ second i false ∧ r = low i) := by
  rw [complete]
  constructor
  · rintro ⟨⟨b,k⟩,h⟩
    obtain ⟨a,d,e⟩ := (factor ..).mp h
    cases k
    · exact .inr (.inr ⟨by cases b <;> simp [a],d,e.trans (erase ..)⟩)
    · cases b
      · exact .inr (.inl ⟨a,d,e⟩)
      · exact .inl ⟨a,d,e⟩
  · rintro (⟨a,d,e⟩|⟨a,d,e⟩|⟨a,d,e⟩)
    · exact ⟨_,(factor ..).mpr ⟨a,d,e⟩⟩
    · exact ⟨_,(factor ..).mpr ⟨a,d,e⟩⟩
    · rcases a with a|a
      · exact ⟨(true,false),(factor ..).mpr ⟨a,d,e.trans (erase ..).symm⟩⟩
      · exact ⟨(false,false),(factor ..).mpr ⟨a,d,e.trans (erase ..).symm⟩⟩

theorem three {i : Input} {r : Pitches} (h : r ∈ grammar.outputs i) :
    r ∈ [give i true true,give i false true,low i] := by
  simp only [List.mem_cons,List.mem_singleton]
  rcases (possibilities ..).mp h with ⟨_,_,e⟩|⟨_,_,e⟩|⟨_,_,e⟩ <;> simp [e]


theorem verb_changes (i : Input) :
    give i true true ≠ give i false true ↔
      ∃ t ∈ i.stem ++ i.ending, t ≠ Tone.anudatta := by
  rw [preserve,preserve]
  have e : (∃ t ∈ i.stem ++ i.ending, t ≠ Tone.anudatta) ↔
      ¬ (i.stem = nighata i.stem ∧ i.ending = nighata i.ending) := by
    rw [Tin.flat,Tin.flat,← List.forall_mem_append]
    simp
  rw [e]
  constructor
  · rintro h ⟨u,v⟩
    apply h
    have a : incoming i true = incoming i false := by
      simp [incoming,Tin.pitch]
      exact ⟨u,v⟩
    rw [a]
  · intro h a
    exact h ⟨congrArg Pitches.stem a,congrArg Pitches.ending a⟩

theorem last_changes (i : Input) (h : i.external.opening = .internal) :
    give i false true ≠ low i ↔
      ∃ p, (i.prefixes.map Prod.snd).getLast? = some p ∧ ∃ t ∈ p, t ≠ Tone.anudatta := by
  rw [preserve,h]
  have e : Tone.udatta ∉ nighata i.stem ++ nighata i.ending := by
    simp [nighata,List.mem_replicate]
  cases k : (i.prefixes.map Prod.snd).getLast? with
  | none =>
    have a := List.getLast?_eq_none_iff.mp k
    simp [finish,incoming,low,a,cascade,Tin.pitch]
  | some p =>
    obtain ⟨ps,d⟩ := List.getLast?_eq_some_iff.mp k
    simp [finish,incoming,Tin.pitch,low,d,interior,e,Tin.flat]


def Triple (i : Input) :=
  ∃ x ∈ grammar.outputs i, ∃ y ∈ grammar.outputs i, ∃ z ∈ grammar.outputs i,
    x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem too_few {i : Input} (a : Triple i) (r s : Pitches)
    (h : ∀ u ∈ grammar.outputs i, u = r ∨ u = s) : False := by
  obtain ⟨x,p,y,q,z,t,d,e,k⟩ := a
  rcases h x p with rfl|rfl <;> rcases h y q with rfl|rfl <;>
    rcases h z t with rfl|rfl <;> contradiction

theorem choices_of_three {i : Input} (h : Triple i) :
    first i true ∧ first i false ∧ second i true ∧ second i false ∧
    give i true true ≠ give i false true ∧ give i false true ≠ low i := by
  have a : first i true ∧ second i true := by
    apply Classical.byContradiction
    intro b
    apply too_few h (give i false true) (low i)
    intro u j
    rcases (possibilities ..).mp j with ⟨s,t,_⟩|⟨_,_,e⟩|⟨_,_,e⟩
    · exact (b ⟨s,t⟩).elim
    · exact .inl e
    · exact .inr e
  have b : first i false := by
    apply Classical.byContradiction
    intro k
    apply too_few h (give i true true) (low i)
    intro u j
    rcases (possibilities ..).mp j with ⟨_,_,e⟩|⟨s,_,_⟩|⟨_,_,e⟩
    · exact .inl e
    · exact (k s).elim
    · exact .inr e
  have c : second i false := by
    apply Classical.byContradiction
    intro k
    apply too_few h (give i true true) (give i false true)
    intro u j
    rcases (possibilities ..).mp j with ⟨_,_,e⟩|⟨_,_,e⟩|⟨_,s,_⟩
    · exact .inl e
    · exact .inr e
    · exact (k s).elim
  refine ⟨a.1,b,a.2,c,?_,?_⟩
  · intro e
    apply too_few h (give i false true) (low i)
    intro u j
    simpa [e] using three j
  · intro e
    apply too_few h (give i true true) (low i)
    intro u j
    simpa [e] using three j

theorem group_option (i : Input) :
    second i true ∧ second i false ↔
      ¬ Admired (outer i) ∧ Blamed i.blame (outer i) ∧ i.blame.plural = true := by
  simp only [second,Authorized,if_true,Bool.false_eq_true,if_false]
  constructor
  · rintro ⟨⟨h,k⟩,d⟩
    have u := d.resolve_left h
    exact ⟨h,u,k u⟩
  · rintro ⟨h,k,d⟩
    exact ⟨⟨h,fun _ => d⟩,.inr k⟩


def VerbOption (i : Input) :=
  Valid i ∧ Tin.Protected i.external.analysis (Tin.actual (inner i)) (i.stem ++ i.ending) ∧
  ¬ Tin.Required i.external.analysis (Tin.actual (inner i)) (i.stem ++ i.ending)

theorem verb_option (i : Input) :
    first i true ∧ first i false ↔ VerbOption i := by
  have e (b : Bool) : first i b ↔ Valid i ∧
      Tin.Allowed i.external.analysis (Tin.actual (inner i)) (i.stem ++ i.ending) b := by
    rw [first,Tin.Derives,finite_pitch,and_iff_right rfl]
    exact and_congr_right fun a => Tin.visibility a b
  rw [e,e]
  simp only [Tin.Allowed,if_true,Bool.false_eq_true,if_false,VerbOption]
  constructor
  · rintro ⟨⟨a,h⟩,_,k,d⟩
    exact ⟨a,h.resolve_left (fun n => n k),d⟩
  · rintro ⟨a,h,d⟩
    refine ⟨⟨a,.inr h⟩,a,?_,d⟩
    obtain ⟨r,k,_⟩ := h
    exact Tin.applicable k

def Prominent (p : Contour) := ∃ t ∈ p, t ≠ Tone.anudatta

theorem exactly_three (i : Input) :
    Triple i ↔ VerbOption i ∧
      ¬ Admired (outer i) ∧ Blamed i.blame (outer i) ∧ i.blame.plural = true ∧
      Prominent (i.stem ++ i.ending) ∧
      ∃ p, (i.prefixes.map Prod.snd).getLast? = some p ∧ Prominent p := by
  constructor
  · intro h
    obtain ⟨a,b,c,d,e,k⟩ := choices_of_three h
    obtain ⟨u,v,w⟩ := (group_option i).mp ⟨c,d⟩
    exact ⟨(verb_option i).mp ⟨a,b⟩,u,v,w,(verb_changes i).mp e,
      (last_changes i v.2.1).mp k⟩
  · rintro ⟨x,u,v,w,m,n⟩
    obtain ⟨a,b⟩ := (verb_option i).mpr x
    obtain ⟨c,d⟩ := (group_option i).mpr ⟨u,v,w⟩
    have e := (verb_changes i).mpr m
    have k := (last_changes i v.2.1).mpr n
    refine ⟨_,(possibilities ..).mpr (.inl ⟨a,c,rfl⟩),
      _,(possibilities ..).mpr (.inr (.inl ⟨b,c,rfl⟩)),
      _,(possibilities ..).mpr (.inr (.inr ⟨.inl a,d,rfl⟩)),e,?_,k⟩
    intro eq
    apply e
    rw [preserve,preserve]
    rw [preserve] at eq
    have j : incoming i true = incoming i false := by
      have s : i.stem = nighata i.stem := congrArg Pitches.stem eq
      have y : i.ending = nighata i.ending := congrArg Pitches.ending eq
      simp [incoming,Tin.pitch]
      exact ⟨s,y⟩
    rw [j]

end Panini.Whole.VerbalGroup
