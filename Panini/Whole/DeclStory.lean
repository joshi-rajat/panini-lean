import Panini.Whole.DeclFollow
import Panini.Whole.DeclChanges

/-!
# Keeping the actual referent across three observations

The earlier journey and sighting constrain the first noun of a new
unspaced line. Unlike DeclFollow, the third event has an explicit
roster, so even two participants with the same name and population
cannot be exchanged freely. The third verb's controller and the
mention sequence are unknown. Name analyses come from the same
pool throughout. The three events have no imposed chronology.
-/

namespace Panini.Whole.DeclStory
open Certified Grammar
open DeclOrders (catalog)
open DeclRoster (Context)
open DeclLine (Item)
open DeclRosterExact (Valid ask ids)
open DeclChanges (blank Changes Normal)
open TripFord (Input Joint)

def Replays (r : Context) (a : Nat) (xs : List Item) (w : String) :=
  ∀ order, order.Perm (List.range xs.length) →
    (xs,w) ∈ DeclIntent.run (ask r a (ids xs)) order

def Settled (r : Context) (a : Nat) (xs : List Item) :=
  ∀ js, Changes catalog r.facts a blank js →
    Normal catalog r.facts a (DeclSettle.pass catalog r.facts a blank js) →
    ∀ z ∈ xs, DeclSettle.pass catalog r.facts a blank js z.focus.id = some z.role

theorem replay (r : Context) (a : Nat) (xs : List Item) (w : String) :
    Replays r a xs w ↔ Valid r a xs w := by
  constructor
  · exact fun h => ((DeclIntent.complete ..).mp (h _ (List.Perm.refl _))).2
  · intro k order c
    exact (DeclIntent.complete ..).mpr
      ⟨by simpa only [DeclIntent.Schedule,ask,ids,List.length_map] using c,k⟩

theorem third (r : Context) (a : Nat) (xs : List Item) (w : String) :
    (∃ k, DeclResolve.get r w k = some (a,xs)) ↔
      Replays r a xs w ∧ Settled r a xs := by
  rw [replay]
  constructor
  · intro k
    refine ⟨((DeclResolve.exact ..).mp k).1,?_⟩
    intro js c n
    exact ((DeclChanges.exact a r w xs js c n).2.mp k).2
  · rintro ⟨v,s⟩
    obtain ⟨c,n⟩ := DeclChanges.exists_schedule catalog r.facts a (by decide)
    exact (DeclChanges.exact a r w xs _ c n).2.mpr ⟨v,s _ c n⟩

def same (q : Input) (xs : List Item) :=
  match xs with
  | [] => false
  | z :: _ => z.focus == q.patient && z.gender == Paradigm.Gender.masc &&
      (FordContact.read q.sight).any fun (pair : Gomati.Item × String) => z.body == pair.2

def linked (q : Input) (b : Bool) (x : Trip.Request) (xs : List Item) :=
  match xs with
  | [] => False
  | z :: _ => z.focus = q.patient ∧ z.gender = Paradigm.Gender.masc ∧
      (∃ e ∈ q.names, FordScene.Licenses b e (z.body ++ "a")) ∧
      FordContact.Derives (FordSight.spell (TripFord.seeing q x.lead.owner) z.body) q.sight

theorem identity {q : Input} {b : Bool} {i : Gomati.Item} {u n : Nat} {x : Trip.Request}
    (j : Joint q b i u n x) (xs : List Item) : same q xs = true ↔ linked q b x xs := by
  cases xs with
  | nil => simp [same,linked]
  | cons z zs =>
    obtain ⟨_,e,h,s,name,l,v,d⟩ := j.2.2
    have eq : s = name ++ "a" := String.ext v.1
    subst s
    have read : FordContact.read q.sight = some (x.lead.owner.item,name) :=
      (FordContact.reader ..).mpr ((FordContact.join_iff ..).mpr d)
    simp only [same,read,Option.any_some,Bool.and_eq_true,beq_iff_eq,linked]
    constructor
    · rintro ⟨⟨f,g⟩,t⟩
      change z.body = name at t
      subst name
      exact ⟨f,g,⟨e,h,l⟩,d⟩
    · rintro ⟨f,g,_,k⟩
      have t : FordContact.read q.sight = some (x.lead.owner.item,z.body) :=
        (FordContact.reader ..).mpr ((FordContact.join_iff ..).mpr k)
      exact ⟨⟨f,g⟩,(Prod.mk.inj (Option.some.inj (t.symm.trans read))).2⟩

def licensed (q : Input) (b : Bool) (xs : List Item) :=
  (DeclLexicon.nouns true xs).all (DeclFollow.book q b).contains

theorem pool (q : Input) (b : Bool) (xs : List Item) :
    licensed q b xs = true ↔ DeclSupply.Covers b q.names (DeclLexicon.nouns true xs) := by
  rw [← DeclSupply.covered]
  simp only [licensed,DeclFollow.book,List.all_eq_true,List.contains_iff_mem,List.subset_def]

def get (q : Input) (b : Bool) (r : Context) (w : String) (i : Gomati.Item) (u n k : Nat) :=
  (DeclResolve.get r w k).filter fun z =>
    TripFord.supports q b i u n && same q z.2 && licensed q b z.2

def History (q : Input) (b : Bool) (r : Context) (w : String) (i : Gomati.Item)
    (u n a : Nat) (xs : List Item) :=
  ∃ x, Joint q b i u n x ∧ linked q b x xs ∧
    DeclSupply.Covers b q.names (DeclLexicon.nouns true xs) ∧
    Replays r a xs w ∧ Settled r a xs

-- connects: Panini.Whole.TripFord | Panini.Whole.DeclChanges | exact | Third-clause role updates and contact schedules preserve the shared referent and lexical evidence recovered from a journey and sighting.
theorem exact (q : Input) (b : Bool) (r : Context) (w : String) (i : Gomati.Item)
    (u n a : Nat) (xs : List Item) :
    (∃ k, get q b r w i u n k = some (a,xs)) ↔ History q b r w i u n a xs := by
  simp only [get,Option.filter_eq_some,Option.mem_def,Bool.and_eq_true,TripFord.complete,pool,
    exists_and_right,third]
  constructor
  · rintro ⟨z,⟨⟨x,j⟩,m⟩,v⟩
    exact ⟨x,j,(identity j xs).mp m,v,z⟩
  · rintro ⟨x,j,m,v,z⟩
    exact ⟨z,⟨⟨x,j⟩,(identity j xs).mpr m⟩,v⟩

/-- A finite report can stand for arbitrarily many episode counts. -/
abbrev Reading := Nat × List Item

def ranked (r : Context) (w : String) : List Reading :=
  ((DeclRoster.all r w).filter (DeclRosterFilter.test (DeclResolve.standard r))).map
    fun z => (z.1,DeclRoster.items r z.2)

theorem index (r : Context) (w : String) (k : Nat) :
    DeclResolve.get r w k = (ranked r w)[k]? := by
  rw [DeclResolve.get,DeclRosterFilter.at_index,ranked,List.getElem?_map]

def read (q : Input) (b : Bool) (r : Context) (w : String) :=
  let zs := (ranked r w).filter fun z => same q z.2 && licensed q b z.2
  (TripFord.read q b).flatMap fun report => zs.map (report,·)

theorem member (q : Input) (b : Bool) (r : Context) (w : String) (t : TripFord.Report)
    (z : Reading) :
    (t,z) ∈ read q b r w ↔ t ∈ TripFord.read q b ∧ z ∈ ranked r w ∧
      same q z.2 = true ∧ licensed q b z.2 = true := by
  simp only [read,List.mem_flatMap,List.mem_map,Prod.mk.injEq,List.mem_filter,
    Bool.and_eq_true]
  exact ⟨by rintro ⟨_,h,_,k,rfl,rfl⟩; exact ⟨h,k⟩,
    fun ⟨h,k⟩ => ⟨_,h,_,k,rfl,rfl⟩⟩

-- connects: Panini.Whole.TripFord | Panini.Whole.DeclRosterFilter | recover | Each returned interval of episode counts is paired with a resolved analysis of the third line.
theorem recover (q : Input) (b : Bool) (r : Context) (w : String) (i : Gomati.Item)
    (u n a : Nat) (xs : List Item) :
    (∃ rg, (⟨i,u,rg⟩,(a,xs)) ∈ read q b r w ∧ rg.contains n = true) ↔
      History q b r w i u n a xs := by
  rw [← exact]
  simp only [member,get,Option.filter_eq_some,Option.mem_def,index,Bool.and_eq_true,
    exists_and_right,← List.mem_iff_getElem?,TripFord.supports,List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨rg,⟨m,l,t,p⟩,k⟩
    exact ⟨l,⟨⟨_,m,⟨rfl,rfl⟩,k⟩,t⟩,p⟩
  · rintro ⟨l,⟨⟨⟨j,v,rg⟩,m,⟨e,g⟩,k⟩,t⟩,p⟩
    change j = i at e
    change v = u at g
    subst j v
    exact ⟨rg,⟨m,l,t,p⟩,k⟩

/-- Two potential actors have the same masculine name. The earlier
sighting ties that name to participant 7. -/
def twins : Context where
  facts := {
    event := 10,participants := [7,8,9], controls := [(7,9),(8,9)],
    goals := fun _ i => if i == 9 then 1 else 0}
  pop := fun _ => 1
  names := fun i => [.ordinary (if i == 9 then "avastāra" else "avatāra") .masc]
  adverb := FordAdverb.here
  time := DeclFollow.sample.calendar
  plan := .pair

def line := "avatārovastāramatrapaśyati"

theorem distinguish :
    (ranked twins line).map Prod.fst = [7,8] ∧
    (read DeclFollow.sample true twins line).map (fun z => z.2.1) = [7] := by
  decide +kernel

end Panini.Whole.DeclStory
