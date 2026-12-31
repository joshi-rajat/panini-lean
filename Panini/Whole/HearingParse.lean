import Panini.Whole.SightTest
import Panini.Whole.Unknown

/-!
# Hearing a triple without a lexicon or known participant counts

The input is an ordered triple of citation words, each at pause. The
reader infers both noun entries, two number categories, the agent
position and the predicate. It never guesses an upper bound on either
population. The lexical assumptions and limitations of Sight remain.
-/

namespace Panini.Whole.Hearing
open Batch
open Sight (Side Sentence Event Scene)
open B063 (Count Case)

abbrev Group := Nouns.Entry × Count

structure Reading where
  action : Event
  agent : Side
  first : Group
  second : Group
  deriving DecidableEq, Repr

def names (w : String) (c : Case) : List Group :=
  (Unknown.identify w).filterMap fun r =>
    if r.2.1 = c then some (r.1,r.2.2) else none

theorem name_iff (w : String) (c : Case) (g : Group) :
    g ∈ names w c ↔ (c,g.2) ∈ Nouns.analyze g.1 w := by
  rcases g with ⟨e,n⟩
  simp only [names,List.mem_filterMap,Prod.exists,Unknown.identify_iff,
    Option.ite_none_right_eq_some,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,h,rfl,rfl,rfl⟩
    exact h
  · intro h
    exact ⟨e,c,n,h,rfl,rfl⟩

def controller (a : Side) (g h : Group) :=
  if a = .first then g.2 else h.2

def events := [Event.see,.drink,.cross]
def sides := [Side.first,.second]

def parse (w : Sentence) : List Reading :=
  Unknown.unique (sides.flatMap fun a =>
    (names w.1 (Sight.role a .first)).flatMap fun f =>
      (names w.2.1 (Sight.role a .second)).flatMap fun s =>
        events.filterMap fun e => if w.2.2 = Sight.finite e (controller a f s) then
          some ⟨e,a,f,s⟩ else none)

def Reads (w : Sentence) (r : Reading) :=
  (Sight.role r.agent .first,r.first.2) ∈ Nouns.analyze r.first.1 w.1 ∧
  (Sight.role r.agent .second,r.second.2) ∈ Nouns.analyze r.second.1 w.2.1 ∧
  w.2.2 = Sight.finite r.action (controller r.agent r.first r.second)

theorem exact (w : Sentence) (r : Reading) : r ∈ parse w ↔ Reads w r := by
  rcases r with ⟨e,a,f,s⟩
  simp only [parse,Unknown.mem_unique,List.mem_flatMap,List.mem_filterMap,
    Option.ite_none_right_eq_some,name_iff,Reading.mk.injEq]
  constructor
  · rintro ⟨_,_,_,p,_,q,_,_,h,rfl,rfl,rfl,rfl⟩
    exact ⟨p,q,h⟩
  · rintro ⟨p,q,h⟩
    exact ⟨a,by cases a <;> decide,f,p,s,q,e,by cases e <;> decide,h,rfl⟩

theorem distinct (w : Sentence) : (parse w).Nodup := Unknown.nodup _

def Fits (p : Sight.Participant) (g : Group) :=
  p.noun = g.1 ∧ Nominal.Numbered p.count g.2

def Matches (x : Scene) (a : Side) (r : Reading) :=
  x.action = r.action ∧ a = r.agent ∧ Fits x.first r.first ∧ Fits x.second r.second

def Context (x : Scene) :=
  x.first.id ≠ x.second.id ∧ Certified.Tense.Present x.time

-- connects: Panini.Whole.SightSentence | Panini.Whole.Unknown | recover | Every possible lexical and role assignment is recovered from the three words alone.
theorem recover (x : Scene) (a : Side) (w : Sentence) :
    w ∈ Sight.run x a ↔ Context x ∧ ∃ r ∈ parse w, Matches x a r := by
  rw [Sight.exact]
  simp only [exact]
  constructor
  · rintro ⟨d,⟨t,n,k,g⟩,⟨i,p,f⟩,j,q,s⟩
    refine ⟨⟨d,t⟩,⟨x.action,a,(x.first.noun,i),(x.second.noun,j)⟩,
      ⟨f,s,?_⟩,rfl,rfl,⟨rfl,p⟩,rfl,q⟩
    cases a with
    | first => rw [Construction.number_unique k p] at g; exact g
    | second => rw [Construction.number_unique k q] at g; exact g
  · rintro ⟨⟨d,t⟩,r,⟨f,s,g⟩,⟨e,rfl,⟨j,p⟩,b,q⟩⟩
    rw [← j] at f
    rw [← b] at s
    rw [← e] at g
    refine ⟨d,⟨t,_,?_,g⟩,⟨_,p,f⟩,_,q,s⟩
    cases k : r.agent <;> simp [controller,Sight.who] <;> assumption

end Panini.Whole.Hearing
