import Panini.Whole.DeclIntent

/-!
# Reconstructing references from a supplied event

The inputs are facts of the action, population and naming options for
each identity, the time, adverb and overt role plan. Which participant
controls the verb, how many are mentioned and in which order are now
questions. Repeated mentions are permitted. A participant's population
is fixed across the entire analysis. No model of discourse preference
is imposed.
-/

namespace Panini.Whole.DeclRoster
open Grammar Certified Batch
open DeclChunk (Tag)
open DeclLine (Item)
open Personal (Party)
open B063 (Count)
open DeclLexicon (Plan Book Need start)

structure Context where
  facts : DeclGround.Facts
  pop : Nat → Nat
  names : Nat → Book
  adverb : FordAdverb.Request
  time : Tense.Calendar
  plan : Plan

abbrev Pick := Nat × Tag
abbrev Route := List Pick
abbrev Analysis := Nat × Route

def party (r : Context) (i : Nat) : Party := ⟨i,r.pop i⟩

def people (r : Context) (xs : Route) := xs.map fun x => party r x.1

def tags (xs : Route) := xs.map Prod.snd

def items (r : Context) (xs : Route) :=
  xs.map fun x => DeclIntent.item (party r x.1) x.2

def request (r : Context) (a : Nat) (xs : Route) : DeclIntent.Request :=
  ⟨r.facts,party r a,people r xs,r.names,r.adverb,r.time,r.plan⟩

def test (r : Context) (a : Nat) (first : Bool) (x : Pick) :=
  DeclIntent.check (request r a []) (party r x.1) first x.2

def scan (r : Context) (a : Nat) (m : Count) (first : Bool) (u : String) : List Pick :=
  Unknown.unique ((DeclChunk.read m first u).flatMap fun z =>
    (r.facts.participants.filter (fun i => test r a first (i,z))).map (·,z))

def machine (p : Plan) : DeclState.Machine Pick Need where
  states := (DeclLexicon.machine [] p).states
  covers := (DeclLexicon.machine [] p).covers
  step s _ x := DeclLexicon.advance p s x.2.role
  accept := (DeclLexicon.machine [] p).accept

def initial := DeclLexicon.start

def ready (r : Context) (a : Nat) (w : String) :=
  DeclIntent.ready (request r a []) w

def read (r : Context) (a : Nat) (w : String) : List Route :=
  (DeclListen.header w).toList.flatMap fun h =>
    if h.1 ≠ "" ∧ ready r a w = true then
      (DeclChart.read (scan r a h.2.2.2) true h.1.data).filter
        (DeclState.allows (machine r.plan) initial true) else []

def actors (r : Context) := Unknown.unique (r.facts.participants.filter (DeclGround.agent r.facts))

def all (r : Context) (w : String) : List Analysis :=
  (actors r).flatMap fun a => (read r a w).map (a,·)

end Panini.Whole.DeclRoster
