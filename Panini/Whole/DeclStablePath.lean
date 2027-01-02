import Panini.Whole.DeclInterview
import Panini.Whole.DeclFiniteChanges

/-!
# Complete histories under arbitrary effective updates after the sighting

On an acyclic input one need not posit a simultaneous assignment.
Ask instead for agreement after every terminal sequence of effective
role changes, from every initial assignment. Such sequences always
exist and have a uniform bound for each event.
-/

namespace Panini.Whole.DeclStablePath
open Grammar
open DeclAdaptive (trace ask plan)
open DeclChain (Scene targets opening)
open DeclIntervention (Setting Question index)
open DeclStory (Reading)
open DeclInfer (Input fill)
open DeclChanges (Changes Normal)
open DeclSettle (pass)
open DeclDependency (Acyclic)
open DeclLine (Item)
open DeclOrders (Rank)

variable (x : Rank) (q : Input) (b : Bool)

def Stable (s : Scene) (z : Reading) :=
  ∀ m js, Changes x s.roster.facts z.1 m js →
    Normal x s.roster.facts z.1 (pass x s.roster.facts z.1 m js) →
    ∀ t ∈ z.2, pass x s.roster.facts z.1 m js t.focus.id = some t.role

def Valid (s : Scene) (z : Reading) :=
  DeclSupply.Covers b q.names (DeclLexicon.nouns true z.2) ∧
  DeclStory.Replays s.roster z.1 z.2 s.text ∧ Stable x s z

theorem event (s : Scene) (z : Reading) (ac : Acyclic s.roster.facts) :
    DeclJointPath.Valid x q b s z ↔ Valid x q b s z := by
  obtain ⟨a,xs⟩ := z
  simp only [DeclJointPath.Valid,Valid,DeclStory.replay,Stable]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro v
  have hv := DeclJoint.exact x 1 s.roster a xs s.text
  rw [and_iff_right v] at hv
  rw [← hv]
  constructor
  · intro h m js _ n
    exact ((DeclFiniteChanges.exact x a s.roster s.text xs 1 ac _ n).mp h).2
  · intro h
    obtain ⟨c,n⟩ := DeclFiniteChanges.finishes x s.roster.facts a ac DeclChanges.blank
    exact (DeclFiniteChanges.exact x a s.roster s.text xs 1 ac _ n).mpr ⟨v,h _ _ c n⟩

def Follows : List Item → List Scene → List Reading → Prop
  | _,[],[] => True
  | xs,s :: ss,z :: zs =>
    (∃ t, targets true xs = [t] ∧ opening z.2 = some t) ∧
    Valid x q b s z ∧ Follows z.2 ss zs
  | _,_,_ => False

theorem rest (xs : List Item) (ss : List Scene) (zs : List Reading)
    (ac : ∀ s ∈ ss, Acyclic s.roster.facts) :
    DeclJointPath.Follows x q b xs ss zs ↔ Follows x q b xs ss zs := by
  induction ss generalizing xs zs with
  | nil => cases zs <;> rfl
  | cons s ss ih =>
    cases zs with
    | nil => rfl
    | cons z zs =>
      rw [Follows,DeclJointPath.Follows,event x q b s z (ac _ List.mem_cons_self),
        ih _ _ (fun a m => ac a (List.mem_cons_of_mem s m))]

def History (h : Setting) (w : Question) (p : Personal.Party) (i : Gomati.Item)
    (u n a : Nat) (xs : List Item) (zs : List Reading) :=
  (∃ trip, TripFord.Joint (fill w.input p) h.policy.sight i u n trip ∧
    DeclStory.linked (fill w.input p) h.policy.sight trip xs) ∧
    Valid h.order w.input h.policy.last w.scene (a,xs) ∧
    Follows h.order w.input h.policy.last xs w.rest zs

-- connects: Panini.Whole.DeclInterview | Panini.Whole.DeclFiniteChanges | exact | The inferred reader agrees with arbitrary terminal role updates for every later event in the linked text.
theorem exact {h t : Setting} (k : DeclInterview.decode (trace ask h plan) = some t)
    (w : Question) (ac : ∀ s ∈ w.scene :: w.rest, Acyclic s.roster.facts)
    (p : Personal.Party) (i : Gomati.Item) (u n a : Nat) (xs : List Item)
    (zs : List Reading) :
    (∃ j rg, (index t.order t.policy w.input w.scene w.rest).2 j =
        some ((p,⟨i,u,rg⟩,(a,xs)),zs) ∧ rg.contains n = true) ↔
    History h w p i u n a xs zs := by
  rw [DeclInterview.transfer k,DeclIntervention.History,History,
    event _ _ _ _ _ (ac _ List.mem_cons_self),rest _ _ _ _ _ _
      (fun z m => ac z (List.mem_cons_of_mem _ m))]

end Panini.Whole.DeclStablePath
