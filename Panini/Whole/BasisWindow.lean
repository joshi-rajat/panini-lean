import Panini.Whole.LostStop
import Panini.Certified.Technical
import Panini.Certified.AugmentBans
import Panini.Certified.AugmentChoices

/-!
# Which t of ktavatu can touch the d of madī?

LostStop takes a list of intervening sounds. Here the list is *derived*
from the root's deleted nasal marker and the normal ārdhadhātuka analysis
of ktavatu. Number the live segments from zero after marker loss. Resolve
the ablative of 8.2.42 first. Despite that opportunity, 8.2.57 keeps d,t.
Read the locative of 8.4.55 on that intermediate spelling. The *same*
occurrence must be the operative t both times, even though tavat has two.

Kāśikā on adjacency and direction
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.66.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.67.htm
Kāśikā on the default iṭ and īdit exception. The Nyāsa at 7.2.14 explains
why an intervening iṭ would defeat adjacency in a niṣṭhā example.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.14.htm
Kāśikā on the general nasal change, its veto and devoicing. The Nyāsa
at 57 specifically identifies madī in joy and invokes the īdit ban.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.42.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.57.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm

Only unprefixed madī, past ktavatu, before inflection. Kāśikā 57 cites
mattavān. The output here is its predicted stem mattavat. Changing the
nasal marker is a counterfactual test of the two iṭ prescriptions alone.
No assertion about other roots, roles, pitch or competing derivations.
-/

namespace Panini.Whole.BasisWindow

open Certified Derivation
open Batch.B008 (Vowel Phone oral)
open LostStop (Text Trace)

structure Input where
  marker : Vowel
  time : Tense.Calendar

def log (v : Vowel) := Markers.parse .root
  [.c (.stop .labial .nasal), oral .a, .c (.stop .dental .voiced),
   .v v .unspecified true]

def source (v : Vowel) : AugmentBans.Input :=
  {root := .lex "madī", host := Markers.spell (Markers.audible (log v)),
   markers := (Markers.deleted (log v)).filterMap fun p => match p with
     | .v nucleus _ _ => some (Markers.vowel nucleus)
     | _ => none
   affix := .krt "ktavatu", kit := true,
   suffix := String.mk (LostStop.overt (LostStop.long .mad))}

def defaultSite : AugmentChoices.Query :=
  {root := "mad", onset := 't', tail := LostStop.tail .ktavatu, affix := .ktavatu,
   out := 'i' :: LostStop.overt (LostStop.long .mad)}

def gap (v : Vowel) : Text :=
  if AugmentBans.run AugmentBans.bright (AugmentBans.trial (source v)) then []
  else if AugmentChoices.defaultRun defaultSite then ['i'] else []

-- connects: Panini.Certified.AugmentBans | Panini.Certified.AugmentChoices | gap_eq | The erased root marker overrides an actual short-i proposal before tavat.
theorem gap_eq (v : Vowel) : gap v = if v = .ii then [] else ['i'] := by
  have grant : AugmentChoices.defaultRun defaultSite = true :=
    (AugmentChoices.exactDefault.iff_spec _).mpr
      ⟨⟨rfl,rfl,by unfold AugmentChoices.Val; decide⟩,rfl⟩
  have ban : AugmentBans.run AugmentBans.bright (AugmentBans.trial (source v)) = true
      ↔ v = .ii := by
    rw [AugmentBans.exactBright.iff_spec,AugmentBans.Bright]
    have n : AugmentBans.Nistha (source v) := .inr rfl
    have b : AugmentBans.Bare (AugmentBans.trial (source v)) :=
      (AugmentBans.bare_iff _).mp rfl
    rw [and_iff_left b]
    simp only [AugmentBans.trial,n,true_and]
    change ((AugmentBans.Base.lex "madī" = .lex "śvi" ∨
      AugmentBans.Base.lex "madī" = .lex "ḍīṅ.fly" ∨ "ī" ∈ [Markers.vowel v]) ↔ v = .ii)
    cases v <;> decide
  simp only [gap,ban,grant,if_true]

def feed (x : Input) : LostStop.Input :=
  {LostStop.long .mad with gap := gap x.marker, time := x.time}

def before (x : Input) :=
  (source x.marker).host.toList ++ (feed x).gap ++ LostStop.overt (feed x)

/-- Both t occurrences are collected independently of the contact test. -/
def candidates (w : Text) := (List.range w.length).filter fun i =>
  w[2]? == some 'd' && w[i]? == some 't'

def following (w : Text) := (candidates w).filter fun i =>
  Technical.ablRun ⟨.abl,List.range w.length,2,i⟩

def preceding (w : Text) := (candidates w).filter fun i =>
  Technical.locRun ⟨.loc,List.range w.length,i,2⟩

theorem reverse_window (w : Text) : preceding w = following w := by
  apply List.filter_congr
  intro i _
  rw [Bool.eq_iff_iff,Technical.exactLocative.iff_spec,Technical.exactAblative.iff_spec]
  simp only [Technical.locSpec,Technical.ablSpec,true_and]

theorem window (x : Input) :
    following (before x) = if x.marker = .ii then [3] else [] := by
  change following ("mad".toList ++ gap x.marker ++ "tavat".toList) = _
  rw [gap_eq]
  split <;> rfl

def retained : Trace := ⟨"tavat".toList,"madtavat".toList⟩

-- connects: Panini.Certified.Technical | Panini.Whole.LostStop | transfer | A t found after d supplies the missing gap premise and persists as the khar immediately after d in the vetoed branch.
theorem transfer (x : Input) (i : Nat) (h : i ∈ following (before x)) (z : Trace) (w : Text) :
    ((z,w) ∈ LostStop.run (feed x) ∧ i ∈ preceding z.joint) ↔
      Tense.Past x.time ∧ z = retained ∧ w = "mattavat".toList := by
  rw [window,List.mem_ite_nil_right,List.mem_singleton] at h
  obtain ⟨hm,rfl⟩ := h
  have e : (feed x).gap = [] := by change gap x.marker = []; rw [gap_eq,if_pos hm]
  have d : (z,w) ∈ LostStop.run (feed x) ↔
      Tense.Past x.time ∧ z = retained ∧ w = "mattavat".toList := by
    rw [LostStop.exact_run,LostStop.Derives,e]
    simp only [feed,LostStop.long,LostStop.Outcome,LostStop.taught,
      reduceCtorEq,false_and,false_or,true_and,or_true]
    rfl
  rw [d]
  refine and_iff_left_of_imp ?_
  rintro ⟨_,rfl,_⟩
  rw [reverse_window]
  exact .head _

abbrev History := Nat × Trace

def run (x : Input) : List (History × Text) :=
  (following (before x)).flatMap fun i =>
    ((LostStop.run (feed x)).filter fun r => (preceding r.1.joint).contains i).map
      fun r => ((i,r.1),r.2)

def Domain (x : Input) := x.marker = .ii ∧ Tense.Past x.time
def Reading (x : Input) (p : History) (w : Text) :=
  Domain x ∧ p = (3,retained) ∧ w = "mattavat".toList

theorem sound_complete (x : Input) (p : History) (w : Text) :
    (p,w) ∈ run x ↔ Reading x p w := by
  rw [run,List.mem_flatMap]
  constructor
  · rintro ⟨i,h,k⟩
    obtain ⟨⟨z,s⟩,hs,e⟩ := List.mem_map.mp k
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have a := List.mem_filter.mp hs
    obtain ⟨ht,rfl,rfl⟩ := (transfer x i h z s).mp ⟨a.1,List.contains_iff_mem.mp a.2⟩
    rw [window,List.mem_ite_nil_right,List.mem_singleton] at h
    exact ⟨⟨h.1,ht⟩,Prod.ext h.2 rfl,rfl⟩
  · rintro ⟨⟨hm,ht⟩,rfl,rfl⟩
    have h : 3 ∈ following (before x) := by rw [window,if_pos hm]; exact .head _
    have a := (transfer x 3 h retained "mattavat".toList).mpr ⟨ht,rfl,rfl⟩
    exact ⟨3,h,List.mem_map.mpr ⟨(retained,"mattavat".toList),
      List.mem_filter.mpr ⟨a.1,List.contains_iff_mem.mpr a.2⟩,rfl⟩⟩

theorem progress (x : Input) : Domain x ↔ ∃ p w, Reading x p w :=
  ⟨fun h => ⟨_,_,h,rfl,rfl⟩,fun ⟨_,_,h⟩ => h.1⟩

def grammar : Pass Input History Text := ⟨Domain,Reading,run,sound_complete,progress⟩

/-- Finite marker scans, at most one surviving site and one inherited run. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  rw [run,window]
  split
  · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map]
    apply Nat.le_trans (List.length_filter_le ..)
    have b := LostStop.bound (feed x)
    have n : (LostStop.run (feed x)).length ≠ 2 := by
      intro h
      have k := ((LostStop.alternatives _).mp h).2
      contradiction
    omega
  · exact Nat.zero_le _

theorem contrast :
    candidates (before ⟨.ii,LostStop.past⟩) = [3,7] ∧
    run ⟨.ii,LostStop.past⟩ = [((3,retained),"mattavat".toList)] ∧
    candidates (before ⟨.i,LostStop.past⟩) = [4,8] ∧
    run ⟨.i,LostStop.past⟩ = [] ∧
    preceding "mannavat".toList = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.BasisWindow
