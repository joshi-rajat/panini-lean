import Panini.Whole.DeclName
import Panini.Whole.DeclGround
import Panini.Whole.DeclProgram
import Panini.Whole.DeclSlots

/-!
# Start with an event, a vocabulary and an ordered list of referents

Each participant can have several names. Each occurrence chooses one
and asks which roles its evidence supports. The ordered list fixes
identities and populations only. No role, case, realization of a name,
ending, or word boundary is supplied. The actor who controls the active
verb is specified. The independent actor test applies even to an
unmentioned actor. Repetitions must agree in population.

For the action and facts of DeclGround we consider the ordinary agent,
object, instrument and locus. Keep competing analyses separate. The
underlying evidence and intended order are inputs, not recovered facts.
-/

namespace Panini.Whole.DeclIntent
open Batch Grammar Certified
open Personal (Party)
open DeclLine (Item Frame)
open DeclLexicon (Plan Book entry)
open DeclChunk (Tag)
open DeclGround (Facts)
open DeclName (Permits)
open DeclProgram (Input)
open DeclListen (Reading)

structure Request where
  facts : Facts
  actor : Party
  people : List Party
  names : Nat → Book
  adverb : FordAdverb.Request
  time : Tense.Calendar
  plan : Plan

def Request.frame (r : Request) : Frame := ⟨r.facts.event,r.actor⟩

def Request.book (r : Request) := r.people.flatMap fun p => r.names p.id

def offer (r : Request) := DeclGround.offers r.facts r.actor.id

def input (r : Request) (x : Item) (xs : List Item) : Input :=
  ⟨r.frame,x,xs,r.adverb,r.facts.action,r.time⟩

/-- Conditions on the source of each overt mention. -/
def Licensed (r : Request) : Bool → List Party → List Item → Prop
  | _,[],[] => True
  | first,p :: ps,x :: xs =>
    x.focus = p ∧ DeclName.name first x ∈ r.names p.id ∧
    DeclGround.Grants r.facts r.actor.id p.id x.role ∧ Licensed r false ps xs
  | _,_,_ => False

theorem names (r : Request) (first : Bool) (ps : List Party) (xs : List Item) :
    Permits r.names (offer r) first ps xs ↔ Licensed r first ps xs := by
  induction ps generalizing first xs with
  | nil => cases xs <;> simp [Permits,Licensed]
  | cons p ps ih =>
    cases xs <;> simp [Permits,Licensed,ih] <;> simp [offer,DeclGround.exact]

theorem in_book {r : Request} {first : Bool} {ps : List Party} {xs : List Item}
    (a : Licensed r first ps xs) (b : ps ⊆ r.people) :
    DeclLexicon.nouns first xs ⊆ r.book := by
  induction ps generalizing first xs with
  | nil => cases xs <;> simp_all [Licensed,DeclLexicon.nouns]
  | cons p ps ih =>
    cases xs with
    | nil => exact False.elim a
    | cons x xs =>
      obtain ⟨_,j,_,l⟩ := a
      rw [DeclLexicon.nouns,List.cons_subset]
      exact ⟨List.mem_flatMap.mpr ⟨p,b List.mem_cons_self,j⟩,ih l (List.cons_subset.mp b).2⟩

def check (r : Request) (p : Party) (first : Bool) (z : Tag) : Bool :=
  (r.names p.id).contains (entry first z) && offer r p.id z.role &&
    Integration.NumberCase.number? p.count == some z.num

def item (p : Party) (z : Tag) : Item := ⟨p,z.role,z.body,z.gender⟩

theorem alignment (r : Request) (first : Bool) (ps : List Party) (zs : List Tag) :
    DeclSlots.Match (check r) first ps zs ↔
      ∃ xs, Licensed r first ps xs ∧ DeclRepresent.Matches zs xs := by
  induction ps generalizing first zs with
  | nil =>
    cases zs <;> simp [DeclSlots.Match] <;>
      first
      | exact ⟨[],trivial,trivial⟩
      | intro xs; cases xs <;> simp [Licensed,DeclRepresent.Matches]
  | cons p ps ih =>
    cases zs with
    | nil =>
      change False ↔ _
      constructor
      · exact False.elim
      · rintro ⟨xs,h,j⟩; cases xs <;> simp_all [Licensed,DeclRepresent.Matches]
    | cons z zs =>
      simp only [DeclSlots.Match,check,Bool.and_eq_true,List.contains_iff_mem,
        beq_iff_eq,Nominal.column,offer,DeclGround.exact,ih]
      constructor
      · rintro ⟨⟨⟨a,k⟩,n⟩,xs,d,l⟩
        exact ⟨item p z :: xs,⟨rfl,a,k,d⟩,⟨rfl,rfl,rfl,n⟩,l⟩
      · rintro ⟨xs,a,d⟩
        cases xs with
        | nil => exact False.elim a
        | cons x xs =>
          obtain ⟨⟨b,g,h,n⟩,k⟩ := d
          obtain ⟨f,j,v,l⟩ := a
          have e : entry first z = DeclName.name first x := by
            simp [entry,DeclName.name,DeclLine.base,Tag.item,b,g]
          rw [e,h,← f]
          subst p
          exact ⟨⟨⟨j,v⟩,n⟩,xs,l,k⟩

def candidates (r : Request) :=
  DeclName.enumerate r.names (offer r) true r.people

def run (r : Request) (order : List Nat) : List (List Item × String) :=
  (candidates r).flatMap fun xs => match xs with
    | [] => []
    | x :: tail =>
      (DeclProgram.run r.book r.plan (input r x tail) order).map (xs,·)

def Approved (r : Request) (xs : List Item) (w : String) :=
  Licensed r true r.people xs ∧
  match xs with
  | [] => False
  | x :: tail => DeclProgram.Derives r.book r.plan (input r x tail) w

def Schedule (r : Request) (order : List Nat) :=
  order.Perm (List.range r.people.length)

theorem candidates_iff (r : Request) (xs : List Item) :
    xs ∈ candidates r ↔ Licensed r true r.people xs := by
  rw [candidates,DeclName.exact,names]

theorem expand (r : Request) (order : List Nat) (xs : List Item) (w : String) :
    (xs,w) ∈ run r order ↔
      xs ∈ candidates r ∧
        match xs with
        | [] => False
        | x :: tail => w ∈ DeclProgram.run r.book r.plan (input r x tail) order := by
  rw [run,List.mem_flatMap]
  constructor
  · rintro ⟨_|⟨x,ys⟩,h,g⟩
    · contradiction
    obtain ⟨v,k,e⟩ := List.mem_map.mp g
    cases e
    exact ⟨h,k⟩
  · cases xs with
    | nil => exact fun h => False.elim h.2
    | cons x t =>
      exact fun h => ⟨_,h.1,List.mem_map.mpr ⟨_,h.2,rfl⟩⟩

-- connects: Panini.Whole.DeclGround | Panini.Whole.DeclProgram | complete | Roles inferred from rankings, effects and control links enter a single scheduled noun and verb derivation.
theorem complete (r : Request) (order : List Nat) (xs : List Item) (w : String) :
    (xs,w) ∈ run r order ↔ Schedule r order ∧ Approved r xs w := by
  rw [expand,candidates_iff]
  have len (h : Licensed r true r.people xs) : xs.length = r.people.length :=
    DeclName.length ((names ..).mpr h)
  cases xs with
  | nil => simp [Approved]
  | cons x xs =>
    simp only [DeclProgram.complete,Approved,DeclProgram.Scheduled,Schedule]
    constructor
    · rintro ⟨h,k,d⟩
      exact ⟨by rw [← len h];exact k,h,d⟩
    · rintro ⟨k,h,d⟩
      rw [← len h] at k
      exact ⟨h,k,d⟩

/-- The local scanner works with tags. Move all tests of known
participants into its finite state, retaining the order of the results. -/
def machine (r : Request) :=
  DeclSlots.machine (DeclLexicon.machine r.book r.plan) (check r) r.people

def guard (r : Request) (q : DrinkGrade.Cue) (e : Sight.Event) (m : B063.Count) :=
  DeclIdentity.locate (r.actor :: r.people) == none &&
    FordAdverb.grant r.adverb (DrinkGrade.rest r.adverb.cue) &&
    Tense.ongoing {time := r.time,result := .give .lat} &&
    r.adverb.cue == q && r.facts.action == e &&
    Integration.NumberCase.number? r.actor.count == some m

def ready (r : Request) (w : String) :=
  (DeclListen.header w).any fun a => guard r a.2.1 a.2.2.1 a.2.2.2

def read (r : Request) (w : String) :=
  if ready r w then DeclQuery.read (machine r) (DeclLexicon.start,0) w else []

def count (r : Request) (w : String) :=
  if ready r w then DeclQuery.count (machine r) (DeclLexicon.start,0) w else 0

def get (r : Request) (w : String) (i : Nat) :=
  if ready r w then DeclQuery.unrank (machine r) (DeclLexicon.start,0) w i else none

theorem length (r : Request) (w : String) : count r w = (read r w).length := by
  unfold count read
  split <;> simp [DeclQuery.exact]

theorem at_index (r : Request) (w : String) (i : Nat) : get r w i = (read r w)[i]? := by
  unfold get read
  split <;> simp [DeclQuery.at_index]

variable {r : Request} {x : Item} {xs : List Item} {zs : List Tag} {w : String}
  {q : DrinkGrade.Cue} {e : Sight.Event} {m : B063.Count}

theorem align_parties (a : Licensed r true r.people (x :: xs)) :
    DeclIdentity.locate (r.actor :: r.people) = none ↔ DeclReplay.Compatible r.frame x xs := by
  have g := (names ..).mpr a
  have c : DeclIdentity.locate (r.actor :: r.people) = DeclIdentity.diagnose r.frame x xs := by
    unfold DeclIdentity.diagnose DeclIdentity.parties
    rw [DeclName.focus g]
    rfl
  rw [c,DeclIdentity.consistent]
  exact ⟨fun k => ⟨k,fun _ h => DeclGround.controller
    ((DeclGround.exact ..).mp (DeclName.offered g h))⟩,And.left⟩

theorem recheck (a : Licensed r true r.people (x :: xs))
    (d : DeclRepresent.Matches zs (x :: xs)) (h : (zs,q,e,m) ∈ DeclListen.read w) :
    ready r w = true ↔
      w ∈ DeclIdentity.run r.frame x xs r.adverb r.facts.action r.time := by
  obtain ⟨_,_,k,_⟩ := (DeclListen.read_iff ..).mp h
  rw [DeclReplay.replay d h,ready,(DeclListen.header_iff ..).mpr k]
  simp only [Option.any_some,guard,Bool.and_eq_true,beq_iff_eq,align_parties a,
    FordAdverb.grant_iff,Tense.exactPresent.iff_spec,Tense.OngoingLaw,
    true_and,Nominal.column,and_true,Request.frame,and_comm,
    and_left_comm,and_assoc]

/-- The index remembers the supplied IDs and exact counts. -/
def result (r : Request) (w : String) (i : Nat) :=
  (get r w i).map fun h => List.zipWith item r.people h.1

theorem zip {ps : List Party} {first : Bool} (a : Licensed r first ps xs)
    (d : DeclRepresent.Matches zs xs) : List.zipWith item ps zs = xs := by
  induction xs generalizing first ps zs with
  | nil =>
    cases ps <;> cases zs <;> simp_all [Licensed,DeclRepresent.Matches]
  | cons x xs ih =>
    cases ps with
    | nil => exact False.elim a
    | cons p ps =>
      cases zs with
      | nil => exact False.elim d
      | cons z zs =>
        obtain ⟨f,_,_,v⟩ := a
        obtain ⟨⟨b,g,k,_⟩,t⟩ := d
        simp [item,ih v t,b,g,k,← f]

theorem sound {order : List Nat} (o : Schedule r order)
    (h : (zs,q,e,m) ∈ read r w) :
    (List.zipWith item r.people zs,w) ∈ run r order := by
  obtain ⟨g,k⟩ := List.mem_ite_nil_right.mp h
  obtain ⟨j,d⟩ := List.mem_filter.mp k
  obtain ⟨l,m⟩ := (DeclSlots.exact ..).mp d
  obtain ⟨xs,a,t⟩ := (alignment ..).mp m
  rw [zip a t,expand,candidates_iff]
  refine ⟨a,?_⟩
  cases xs with
  | nil =>
    cases zs with
    | nil => exact ((DeclListen.read_iff ..).mp j).1 rfl
    | cons => exact False.elim t
  | cons x xs =>
    obtain ⟨b,f⟩ := (DeclLexicon.allows ..).mp l
    obtain ⟨n,k⟩ := DeclLexicon.recover t true
    rw [n] at b
    rw [k] at f
    have len := DeclName.length ((names ..).mpr a)
    rw [Schedule,← len] at o
    exact (DeclProgram.output ..).mpr ⟨o,⟨b,f⟩,(recheck a t j).mp g⟩

theorem covered {order : List Nat} (h : (xs,w) ∈ run r order) :
    ∃ k, result r w k = some xs := by
  obtain ⟨a,b⟩ := (expand ..).mp h
  rw [candidates_iff] at a
  cases xs with
  | nil => exact False.elim b
  | cons x xs =>
    obtain ⟨_,⟨v,f⟩,g⟩ := (DeclProgram.output ..).mp b
    obtain ⟨_,_,_,zs,n,d,_,j⟩ := (DeclReplay.exact ..).mp g
    obtain ⟨b,l⟩ := DeclLexicon.recover d true
    have eq : ready r w = true := (recheck a d j).mpr g
    have t : (zs,r.adverb.cue,r.facts.action,n) ∈ read r w := by
      rw [read,if_pos eq]
      refine List.mem_filter.mpr ⟨j,(DeclSlots.exact ..).mpr ⟨?_,(alignment ..).mpr
        ⟨_,a,d⟩⟩⟩
      exact (DeclLexicon.allows ..).mpr (by rw [b,l]; exact ⟨v,f⟩)
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp t
    refine ⟨k,?_⟩
    rw [result,at_index,hk]
    exact congrArg some (zip a d)

-- connects: Panini.Whole.DeclSlots | Panini.Whole.DeclProgram | bidirectional | The finite selector reattaches actual parties and recognizes the same histories of roles and names as generation.
theorem bidirectional (r : Request) (order : List Nat) (xs : List Item) (w : String) :
    (xs,w) ∈ run r order ↔ Schedule r order ∧ ∃ k, result r w k = some xs := by
  refine ⟨fun h => ⟨((complete ..).mp h).1,covered h⟩,?_⟩
  rintro ⟨o,i,h⟩
  rw [result,at_index,Option.map_eq_some'] at h
  obtain ⟨⟨zs,q,e,m⟩,k,rfl⟩ := h
  exact sound o (List.mem_of_getElem? k)

end Panini.Whole.DeclIntent
