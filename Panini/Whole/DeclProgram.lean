import Panini.Whole.DeclAgenda
import Panini.Whole.DeclLexicon
import Panini.Whole.DeclQuery
import Panini.Whole.DeclReplay

/-!
# From a participant assignment to a spelling and back

The input provides a vocabulary, the assignment of roles, numbers,
time and identity, and a schedule of nominal contacts. The inverse
sees only the text, vocabulary and a restriction on overt arguments.
A supplied interpretation can be checked at a single returned index.
Agreement of a single participant count with all its occurrences is
required in the forward direction even if this fact cannot be read
off the spelling.
-/

namespace Panini.Whole.DeclProgram
open Batch Certified
open DeclLine (Item Frame)
open DeclLexicon (Book Plan nouns Fits machine start)
open DeclChunk (Tag)
open CaseAssignment (Role)
open B063 (Count)
open Tense (Calendar)
open FordAdverb (Request)
open Sight (Event)
open DrinkGrade (Cue)

structure Input where
  frame : Frame
  head : Item
  rest : List Item
  adverb : Request
  event : Event
  time : Calendar

def Input.items (y : Input) := y.head :: y.rest

def selected (b : Book) (p : Plan) (xs : List Item) : Bool :=
  let rs := xs.map Item.role
  (nouns true xs).all b.contains &&
    (p == .free || (rs.count .agent == 1 && rs.count .object == 1 &&
      (p != .pair || rs.all fun r => r == .agent || r == .object)))

def Eligible (b : Book) (p : Plan) (xs : List Item) :=
  nouns true xs ⊆ b ∧ Fits p (xs.map Item.role)

theorem selected_iff (b : Book) (p : Plan) (xs : List Item) :
    selected b p xs = true ↔ Eligible b p xs := by
  cases p <;> simp [selected,Eligible,Fits,List.all_eq_true,List.subset_def,and_assoc]

def Scheduled (y : Input) (order : List Nat) :=
  order.Perm (List.range y.items.length)

def run (b : Book) (p : Plan) (y : Input) (order : List Nat) :=
  if selected b p y.items ∧ DeclIdentity.diagnose y.frame y.head y.rest = none then
    (DeclContact.right y.adverb).flatMap fun q =>
      (VowelVerb.run y.event y.time y.frame.actor.id y.frame.actor.count).flatMap fun v =>
        (DeclAgenda.run y.frame q true y.items order).map (· ++ v)
  else []

theorem output (b : Book) (p : Plan) (y : Input) (order : List Nat) (w : String) :
    w ∈ run b p y order ↔ Scheduled y order ∧ Eligible b p y.items ∧
      w ∈ DeclIdentity.run y.frame y.head y.rest y.adverb y.event y.time := by
  simp only [run,DeclIdentity.run,DeclLine.run,List.mem_ite_nil_right,selected_iff,
    List.mem_flatMap,List.mem_map,DeclAgenda.exact,DeclLine.exact,Scheduled,Input.items]
  constructor
  · rintro ⟨⟨a,g⟩,q,u,v,h,s,⟨order,k⟩,rfl⟩
    exact ⟨order,a,g,q,u,v,h,s,k,rfl⟩
  · rintro ⟨order,a,g,q,u,v,h,s,k,rfl⟩
    exact ⟨⟨a,g⟩,q,u,v,h,s,⟨order,k⟩,rfl⟩

def Derives (b : Book) (p : Plan) (y : Input) (w : String) :=
  Eligible b p y.items ∧ DeclIdentity.Coherent y.frame y.head y.rest ∧
    FordAdverb.Suitable y.adverb ∧ Tense.Present y.time ∧
      ∃ u m, Nominal.Numbered y.frame.actor.count m ∧
        DeclLine.Pieces y.frame y.adverb.cue true y.items u ∧ w = u ++ Sight.finite y.event m

-- connects: Panini.Whole.DeclAgenda | Panini.Whole.DeclIdentity | complete | The current right contexts and the participant consistency test allow every licensed spelling under every full schedule.
theorem complete (b : Book) (p : Plan) (y : Input) (order : List Nat) (w : String) :
    w ∈ run b p y order ↔ Scheduled y order ∧ Derives b p y w := by
  rw [output,DeclIdentity.complete]
  simp only [VerbTail.read_iff,Derives,Input.items,and_comm,and_left_comm,and_assoc]

theorem progress (b : Book) (p : Plan) (y : Input) (order : List Nat) :
    run b p y order ≠ [] ↔ Scheduled y order ∧ Eligible b p y.items ∧
      DeclIdentity.Domain y.frame y.head y.rest y.adverb y.time := by
  rw [← DeclIdentity.progress _ _ _ _ y.event]
  have ne (xs : List String) : xs ≠ [] ↔ ∃ a, a ∈ xs :=
    ⟨List.exists_mem_of_ne_nil xs,fun ⟨_,h⟩ => List.ne_nil_of_mem h⟩
  simp only [ne,output,exists_and_left]

def interpretation (y : Input) (zs : List Tag) (q : Cue) (e : Event) (m : Count) :=
  y.adverb.cue = q ∧ y.event = e ∧ Nominal.Numbered y.frame.actor.count m ∧
    DeclRepresent.Matches zs y.items

def get (b : Book) (p : Plan) (w : String) (k : Nat) :=
  DeclQuery.unrank (machine b p) start w k

/-- A derivation of the actual assignment is found in the index.
Conversely, no returned reading depends on a lucky schedule. -/
-- connects: Panini.Whole.DeclQuery | Panini.Whole.DeclAgenda | inverse | Recover the same event across all orders using only vocabulary and overt role constraints in the chart.
theorem inverse (b : Book) (p : Plan) (t : Calendar) (ht : Tense.Present t)
    (w : String) (zs : List Tag) (q : Cue) (e : Event) (m : Count) :
    (∃ k, get b p w k = some (zs,q,e,m)) ↔
      ∃ y : Input, y.time = t ∧ interpretation y zs q e m ∧
        ∀ order, Scheduled y order → w ∈ run b p y order := by
  unfold get
  rw [DeclQuery.gets _ _ t ht,DeclLexicon.allows]
  constructor
  · rintro ⟨⟨f,x,xs,a,ha,hm,d,g⟩,k⟩
    obtain ⟨r,l⟩ := DeclLexicon.recover d true
    rw [r,l] at k
    exact ⟨⟨f,x,xs,a,e,t⟩,rfl,⟨ha,rfl,hm,d⟩,fun o h =>
      (output ..).mpr ⟨h,k,g⟩⟩
  · rintro ⟨y,rfl,⟨rfl,rfl,hm,d⟩,h⟩
    obtain ⟨_,v,g⟩ := (output ..).mp (h _ (List.Perm.refl _))
    obtain ⟨r,l⟩ := DeclLexicon.recover d true
    rw [r,l]
    exact ⟨⟨y.frame,y.head,y.rest,y.adverb,rfl,hm,d,g⟩,v⟩

def agrees (b : Book) (p : Plan) (y : Input) (w : String) (k : Nat) :=
  (get b p w k).any fun r =>
    DeclReplay.check r y.frame y.head y.rest y.adverb y.event y.time

theorem index (b : Book) (p : Plan) (y : Input) (w : String) (k : Nat) :
    agrees b p y w k = true ↔
      Eligible b p y.items ∧ w ∈ DeclIdentity.run y.frame y.head y.rest y.adverb y.event y.time ∧
        ∃ r, get b p w k = some r ∧ DeclRepresent.Matches r.1 y.items := by
  unfold agrees
  cases h : get b p w k with
  | none => simp
  | some r =>
    obtain ⟨zs,q,e,m⟩ := r
    have a := h
    rw [get,DeclQuery.at_index] at a
    obtain ⟨u,v⟩ := List.mem_filter.mp (List.mem_of_getElem? a)
    simp only [Option.any_some,DeclReplay.check_iff u,Option.some.injEq,exists_eq_left',
      and_assoc,Input.items]
    constructor
    · rintro ⟨d,g⟩
      have ok := (DeclLexicon.allows ..).mp v
      obtain ⟨r,l⟩ := DeclLexicon.recover d true
      rw [r,l] at ok
      exact ⟨ok,g,d⟩
    · exact fun h => ⟨h.2.2,h.2.1⟩

-- connects: Panini.Whole.DeclReplay | Panini.Whole.DeclQuery | position | Check the supplied interpretation at a unique position without enumerating the filtered readings.
theorem position (b : Book) (p : Plan) (y : Input) (order : List Nat) (w : String) :
    w ∈ run b p y order ↔ Scheduled y order ∧
      ∃ i, agrees b p y w i = true ∧ ∀ j, agrees b p y w j = true → j = i := by
  rw [output]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨v,g⟩
    obtain ⟨_,_,_,zs,m,d,_,h⟩ := (DeclReplay.exact ..).mp g
    have f := DeclLexicon.recover d true
    have k : (zs,y.adverb.cue,y.event,m) ∈ DeclQuery.read (machine b p) start w :=
      List.mem_filter.mpr ⟨h,(DeclLexicon.allows ..).mpr (by rw [f.1,f.2];exact v)⟩
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp k
    have a : get b p w i = some (zs,y.adverb.cue,y.event,m) := by
      rw [get,DeclQuery.at_index]; exact hi
    refine ⟨i,(index ..).mpr ⟨v,g,_,a,d⟩,?_⟩
    intro j r
    obtain ⟨_,_,⟨rs,q,e,l⟩,hj,d'⟩ := (index ..).mp r
    have t := (DeclRepresent.tags_iff ..).mpr d
    have eq : rs = zs := Option.some.inj (((DeclRepresent.tags_iff ..).mpr d').symm.trans t)
    rw [get,DeclQuery.at_index] at hj
    have m1 := List.mem_filter.mp (List.mem_of_getElem? hj)
    obtain ⟨rfl,rfl,rfl⟩ := DeclReplay.fixed m1.1 h
    subst rs
    exact List.getElem?_inj (List.getElem?_eq_some_iff.mp hj).choose
      (DeclQuery.distinct ..) (hj.trans hi.symm)
  · rintro ⟨i,h,_⟩
    obtain ⟨v,g,_⟩ := (index ..).mp h
    exact ⟨v,g⟩

end Panini.Whole.DeclProgram
