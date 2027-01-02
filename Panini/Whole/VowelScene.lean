import Panini.Whole.VowelClause
import Panini.Whole.VowelAdverb

/-!
# Recover the adverb, noun and finite reading together

The place or time request must license an a-initial continuation.
Its actual phones supply the boundary in VowelClause. The listener
does not know which request was made, where the noun ended, what
stem it had, who acted, or which of the three predicates was used.
The verb is still supplied as a separate word at pause.

In particular no rule choosing the interpretation by plausibility is
assumed. All examples are constructed tests of the licensed forms.
See FordAdverb for etad with tral and idam with adhunā. The choice
of two readings is a restriction of this experiment.
-/

namespace Panini.Whole.VowelScene
open Batch Certified
open VowelClause (Sense)
open FordAdverb (Request Suitable)
open DrinkGrade (Cue)
open VowelCase (View)
open ShortGrant (Conditions)
open VowelDual (Body)

def plain (q : Cue) : Request := {cue := q,host := FordAdverb.sourceHost q}

theorem canonical (a : Request) : Suitable a ↔ a = plain a.cue := by
  rcases a with ⟨q,x,d,b⟩
  simp [Suitable,plain,and_comm,and_left_comm,and_assoc,eq_comm]

theorem genuine (q : Cue) : Suitable (plain q) := (canonical ..).mpr rfl

def run (a : Request) (e : Sight.Event) (t : Tense.Calendar) (v : View) (xs : Body)
    (c : Conditions) : List VowelClause.Sound :=
  (VowelAdverb.words a).flatMap fun n => VowelClause.run e t v xs n c

-- connects: Panini.Whole.VowelAdverb | Panini.Whole.VowelClause | run_iff | Only a licensed adverb can supply the following word for the case and agreement derivation.
theorem run_iff (a : Request) (e : Sight.Event) (t : Tense.Calendar) (v : View) (xs : Body)
    (c : Conditions) (o : VowelClause.Sound) :
    o ∈ run a e t v xs c ↔ Suitable a ∧ o ∈ VowelClause.run e t v xs (VowelAdverb.next a.cue) c := by
  simp only [run,List.mem_flatMap,VowelAdverb.words_iff]
  exact ⟨fun ⟨_,⟨g,rfl⟩,h⟩ => ⟨g,h⟩,fun ⟨g,h⟩ => ⟨_,⟨g,rfl⟩,h⟩⟩

def Possible (t : Tense.Calendar) (c : Conditions) (o : VowelClause.Sound) (a : Request) (s : Sense) :=
  ∃ v : View, v.role = s.role ∧ v.focus.count = s.count ∧
    Nominal.Numbered v.actor.count s.agreement ∧ o ∈ run a s.action t v s.body c

def listen (o : VowelClause.Sound) : List (Cue × Sense) :=
  (VowelAdverb.read o.1).toList.flatMap fun q =>
    (VowelClause.listen (VowelAdverb.next q) o).map fun u => (q,u)

theorem cue {o : VowelClause.Sound} {q : Cue} {s : Sense}
    (h : s ∈ VowelClause.listen (VowelAdverb.next q) o) :
    VowelAdverb.read o.1 = some q := by
  have h' := ((VowelClause.listened ..).mp h).1
  obtain ⟨_,a⟩ := (VowelTail.read_iff _ _ _ _ {}).mp h'
  exact VowelAdverb.recover a

theorem listened (o : VowelClause.Sound) (q : Cue) (s : Sense) :
    (q,s) ∈ listen o ↔ s ∈ VowelClause.listen (VowelAdverb.next q) o := by
  simp only [listen,List.mem_flatMap,Option.mem_toList,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,h,rfl,rfl⟩
    exact h
  · exact fun h => ⟨_,cue h,_,h,rfl,rfl⟩

-- connects: Panini.Whole.VowelAdverb | Panini.Whole.VowelClause | inverse | Derive every interpretation from actual participant and adverb requests, including both dual roles.
theorem inverse (t : Tense.Calendar) (c : Conditions) (o : VowelClause.Sound) (a : Request) (s : Sense) :
    Possible t c o a s ↔ Tense.Present t ∧ a = plain a.cue ∧ (a.cue,s) ∈ listen o := by
  rw [listened,← canonical,and_left_comm,← VowelClause.inverse t _ c]
  simp only [Possible,run_iff,VowelClause.Possible]
  exact ⟨fun ⟨v,r,k,m,g,h⟩ => ⟨g,v,r,k,m,h⟩,fun ⟨g,v,r,k,m,h⟩ => ⟨v,r,k,m,g,h⟩⟩

theorem all_readings {o : VowelClause.Sound} {q : Cue} {s : Sense} (h : (q,s) ∈ listen o) :
    listen o = (VowelClause.roles s.count s.agreement).map fun r => (q,{s with role := r}) := by
  have a := (listened ..).mp h
  rw [listen,cue a]
  simp [VowelClause.readings _ _ a,List.map_map,Function.comp_def]

theorem unique {t : Tense.Calendar} {c : Conditions} {o : VowelClause.Sound} {a b : Request} {s u : Sense}
    (h : Possible t c o a s) (j : Possible t c o b u) :
    a = b ∧ u = {s with role := u.role} ∧ (u ≠ s → s.count = 2 ∧ s.agreement = .du) := by
  obtain ⟨p,eq,f⟩ := (inverse ..).mp h
  obtain ⟨_,eq',g⟩ := (inverse ..).mp j
  have a1 := (listened ..).mp f
  have a2 := (listened ..).mp g
  have k := Option.some.inj ((cue a1).symm.trans (cue a2))
  have e : a = b := eq.trans ((congrArg plain k).trans eq'.symm)
  subst b
  rw [all_readings f,List.mem_map] at g
  obtain ⟨r,_,z⟩ := g
  have u' := (Prod.mk.inj z).2.symm
  refine ⟨rfl,?_,fun d => (VowelClause.ambiguity
    ((VowelClause.inverse _ _ c _ _).mpr ⟨p,a1⟩)).mp
      ⟨u,(VowelClause.inverse ..).mpr ⟨p,a2⟩,d⟩⟩
  rw [u']

open VowelClause (twoFriends mitr now scene)

theorem samples :
    listen (twoFriends,"paśyataḥ") =
      [(.place,⟨mitr,2,.see,.du,.agent⟩),(.place,⟨mitr,2,.see,.du,.object⟩)] ∧
    run FordAdverb.here .see now (scene 2 .du .agent) mitr {} = [(twoFriends,"paśyataḥ")] ∧
    run FordAdverb.now .drink now (scene 1 .pl .locus) VowelDual.phal {} =
      [([.p .ph,.p .a,.p .l,.p .e,.p .dh,.p .u,.p .n,.aa].map WordContact.oral,"pibanti")] ∧
    run {FordAdverb.here with origin := .acc} .see now (scene 2 .du .agent) mitr {} = [] := by
  decide +kernel

end Panini.Whole.VowelScene
