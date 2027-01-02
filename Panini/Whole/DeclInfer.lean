import Panini.Whole.DeclStory
import Panini.Whole.DeclRefer

/-!
# Inferring the sighting's patient

Drop the identity and population of the object from the earlier
input. The first mention of the third clause supplies a candidate.
The earlier clause can reject that candidate, for example because
the observer cannot be the object of this controlled sighting.
-/

namespace Panini.Whole.DeclInfer
open Batch Certified Grammar
open Personal (Party)
open DeclLine (Item)
open DeclRoster (Context)
open DeclStory (Reading History)

structure Input where
  trip : String
  sight : String
  school : B200.Doubling
  vedic : Bool := false
  records : List (String × Nat × Possess.Sense)
  source : B106.Vibhakti := .nom
  target : B106.Vibhakti := .gen
  names : List ToolRivals.Input
  event : Nat
  calendar : Tense.Calendar

def fill (q : Input) (p : Party) : TripFord.Input :=
  ⟨q.trip,q.sight,q.school,q.vedic,q.records,q.source,q.target,q.names,q.event,q.calendar,p⟩

def forget (q : TripFord.Input) : Input :=
  ⟨q.trip,q.sight,q.school,q.vedic,q.records,q.source,q.target,q.names,q.event,q.calendar⟩

def attach (q : Input) (b : Bool) (z : Reading) : List (Party × TripFord.Report) :=
  match z.2 with
  | [] => []
  | y :: _ =>
    let g := fill q y.focus
    if DeclStory.same g z.2 && DeclStory.licensed g b z.2 then
      (TripFord.read g b).map (y.focus,·)
    else []

def read (q : Input) (b : Bool) (r : Context) (w : String) :=
  (DeclStory.ranked r w).flatMap fun z =>
    (attach q b z).map fun t => (t.1,t.2,z)

theorem attach_iff (q : Input) (b : Bool) (z : Reading) (p : Party) (t : TripFord.Report) :
    (p,t) ∈ attach q b z ↔ t ∈ TripFord.read (fill q p) b ∧
    DeclStory.same (fill q p) z.2 = true ∧ DeclStory.licensed (fill q p) b z.2 = true := by
  obtain ⟨a,_|⟨y,ys⟩⟩ := z
  · simp [attach,DeclStory.same]
  simp only [attach,List.mem_ite_nil_right,Bool.and_eq_true,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨k,l⟩,_,m,rfl,rfl⟩
    exact ⟨m,k,l⟩
  · rintro ⟨m,k,l⟩
    have e := k
    simp only [DeclStory.same,Bool.and_eq_true,beq_iff_eq] at e
    have d : y.focus = p := e.1.1
    subst p
    exact ⟨⟨k,l⟩,_,m,rfl,rfl⟩

theorem member (q : Input) (b : Bool) (r : Context) (w : String)
    (p : Party) (t : TripFord.Report) (z : Reading) :
    (p,t,z) ∈ read q b r w ↔ (t,z) ∈ DeclStory.read (fill q p) b r w := by
  rw [DeclStory.member]
  simp only [read,List.mem_flatMap,List.mem_map,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨i,zs,k,_,_,m,rfl,rfl,rfl⟩
    obtain ⟨v,l⟩ := (attach_iff ..).mp m
    exact ⟨v,k,l⟩
  · rintro ⟨v,k,l⟩
    exact ⟨_,_,k,_,_,(attach_iff ..).mpr ⟨v,l⟩,rfl,rfl,rfl⟩

-- connects: Panini.Whole.DeclStory | Panini.Whole.TripFord | exact | Every inferred patient recovers a compatible journey and a complete assignment of roles and mentions.
theorem exact (q : Input) (b : Bool) (r : Context) (w : String)
    (p : Party) (i : Gomati.Item) (u n a : Nat) (xs : List Item) :
    (∃ rg, (p,⟨i,u,rg⟩,(a,xs)) ∈ read q b r w ∧ rg.contains n = true) ↔
      History (fill q p) b r w i u n a xs := by
  simp only [member,DeclStory.recover]

def trial (u : Nat) : Input :=
  {forget DeclFollow.sample with records := [("go",u,.ordinary)]}

def candidates (u : Nat) :=
  (read (trial u) true DeclStory.twins DeclStory.line).map fun z => (z.1.id,z.2.2.1)

theorem contrast :
    candidates 4 = [(7,7),(8,8)] ∧ candidates 7 = [(8,8)] ∧
    candidates 8 = [(7,7)] := by decide +kernel

variable {q : Input} {b : Bool} {r : Context} {w : String} {p p' : Party}
variable {i i' : Gomati.Item} {u n a u' n' a' : Nat} {xs ys : List Item}

theorem different (h : History (fill q p) b r w i u n a xs) : u ≠ p.id := by
  obtain ⟨x,j,_⟩ := h
  have k := j.2.2.1.1
  rw [j.2.1] at k
  exact k

/-- Keep the first reading's exact journey and episode count. Exchange
the patient together with the entire analysis of the third clause. -/
theorem mix (h : History (fill q p) b r w i u n a xs)
    (k : History (fill q p') b r w i' u' n' a' ys) :
    History (fill q p') b r w i u n a' ys ↔ u ≠ p'.id := by
  constructor
  · exact different
  · intro ne
    obtain ⟨x,j,_⟩ := h
    obtain ⟨y,t,l,z⟩ := k
    have new : TripFord.Joint (fill q p') b i u n x := by
      obtain ⟨trip,who,⟨_,o,c,_,g,time⟩,other⟩ := j
      refine ⟨trip,who,⟨?_,o,c,t.2.2.1.2.2.2.1,g,time⟩,other⟩
      rw [who]
      exact ne
    exact ⟨x,new,(DeclStory.identity new ys).mp ((DeclStory.identity t ys).mpr l),z⟩

/-- This also holds directly for the finite output with ranges,
without picking a representative number of episodes. -/
theorem exchange {t t' : TripFord.Report} {z z' : Reading}
    (h : (p,t,z) ∈ read q b r w) (k : (p',t',z') ∈ read q b r w) :
    (p',t,z') ∈ read q b r w ↔ t.agent ≠ p'.id := by
  obtain ⟨item,owner,rg⟩ := t
  obtain ⟨item',owner',rg'⟩ := t'
  simp only [member,DeclStory.member,TripFord.reports,TripFord.seen,TripFord.current_iff,
    TripFord.bearers_iff] at h k ⊢
  obtain ⟨⟨i0,e0,b0,⟨_,v⟩,s,_,claim⟩,_⟩ := h
  obtain ⟨⟨_,_,_,⟨one,_⟩,_⟩,res⟩ := k
  exact ⟨fun d => d.1.2.2.2.2.2.1,fun ne =>
    ⟨⟨i0,e0,b0,⟨one,v⟩,s,ne,claim⟩,res⟩⟩

end Panini.Whole.DeclInfer
