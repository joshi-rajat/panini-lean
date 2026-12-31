import Panini.Whole.CausativePair
import Panini.Certified.RootFormation
import Panini.Certified.ActiveChoice
import Panini.Derivation.SecondaryRoots

/-!
# A transitive causative with three distinct participants

Here pac has a food object before the causative is introduced. The
simple actor remains an agent in B015's transitive pac reading. In
contrast to hṛ and kṛ there is no positive 1.4.52–53 grant. The
outer finite expression marks the instigator in the active construction.
-/

namespace Panini.Whole.Cooking
open Batch Certified.Designations Certified.RootFormation
open Certified.Relations (Principal)

structure Event where
  token : Nat
  inner : B015.Scene
  mover : Nat
  cook : Nat
  food : Nat
  links : List (Nat × Head)
  incentives : List (Nat × Nat)
  benefits : List (Nat × Certified.ActiveChoice.Fact) := []

def base (a : Event) : Causee.InputData :=
  {token := a.token,prior := a.inner,person := a.cook,root := .other,themes := [.other]}

def prompt (a : Event) : Instigation.Event := ⟨base a,a.mover,a.links,a.incentives⟩

def Inner (a : Event) :=
  Principal a.inner a.cook ∧ a.food ∈ a.inner.participants ∧ a.food ∈ a.inner.objects ∧
    a.food ≠ a.cook ∧ a.food ≠ a.mover

def Domain (a : Event) :=
  Inner a ∧ Instigation.Relates (prompt a) ∧ (a.food,Head.action a.token) ∈ a.links

/-- The scene represents a controller before its dependent, whereas
the root-formation test records a dependent before its controller. -/
def causing (a : Event) : Causing :=
  ⟨"pac",.root,a.inner.participants,a.inner.controls.map Prod.swap,a.incentives,some a.mover⟩

def ni (a : Event) :=
  run cause ⟨causing a,.add "pac" .nic⟩

-- coverage: 3.1.26 | ni_iff | The dependency arrows in the two inputs have opposite orientation. Reverse them when testing the independence of the actor of pac.
theorem ni_iff (a : Event) : ni a = true ↔
    ∃ x, (a.mover,x) ∈ a.incentives ∧ Principal a.inner x := by
  simp only [ni,Certified.RootFormation.exactCause.iff_spec,causeSpec,causing,Principal,Option.some.injEq,
    true_and,and_true]
  have rev (x y : Nat) : (x,y) ∈ a.inner.controls.map Prod.swap ↔ (y,x) ∈ a.inner.controls := by
    simp only [List.mem_map,Prod.exists,Prod.swap,Prod.mk.injEq]
    exact ⟨by rintro ⟨_,_,k,rfl,rfl⟩; exact k,fun h => ⟨y,x,h,rfl,rfl⟩⟩
  simp only [rev]
  constructor
  · rintro ⟨_,x,m,rfl,b,k⟩
    exact ⟨x,m,b,k⟩
  · rintro ⟨x,m,b,k⟩
    exact ⟨_,x,m,rfl,b,k⟩

def complex : Complex := ⟨"pac",[.localAffix .nic]⟩

def root := run giveStatus ⟨complex,.dhatu complex⟩

-- coverage: 3.1.32 | status | The exact same ṇic history grants dhātu status before present-class operations.
theorem status : root = true := by
  apply (exactRoot.iff_spec ⟨complex,.dhatu complex⟩).mpr
  exact ⟨⟨[],.nic,rfl⟩,rfl⟩

def admit (a : Event) :=
  Causee.initial (base a) && a.inner.participants.contains a.food &&
    a.inner.objects.contains a.food && a.food != a.cook && a.food != a.mover &&
    Instigation.induces (prompt a) && a.links.contains (a.food,Head.action a.token) &&
    ni a && root

-- connects: Panini.Certified.RootFormation | Panini.Whole.Instigation | admitted | The link to this very cook supplies the independent actor required for the causative and matches the three participant checks.
theorem admitted (a : Event) : admit a = true ↔ Domain a := by
  unfold admit
  simp only [Bool.and_eq_true,Causee.initial_iff,List.contains_iff,bne_iff_ne,ni_iff,
    status,and_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨p,f⟩,o⟩,b⟩,m⟩,i⟩,l⟩,_⟩
    exact ⟨⟨p,f,o,b,m⟩,(Instigation.connected _ p).mp i,l⟩
  · rintro ⟨⟨p,f,o,b,m⟩,r,l⟩
    exact ⟨⟨⟨⟨⟨⟨⟨p,f⟩,o⟩,b⟩,m⟩,(Instigation.connected _ p).mpr r⟩,l⟩,
      a.cook,r.2.1,p⟩

theorem designations (a : Event) (h : Domain a) :
    B015.causative a.inner .pac a.mover a.cook a.mover = [[.kartr,.hetu]] ∧
    B015.causative a.inner .pac a.mover a.cook a.cook = [[.kartr]] ∧
    (∀ r, ¬Causee.Offered (base a) r) := by
  have agent : B015.baseAgent a.inner a.cook = some .kartr :=
    (B015.independent_agent _ _).mpr h.1.1
  have ne : a.mover ≠ a.cook := h.2.1.1
  simp [B015.causative,agent,ne,Ne.symm ne,Causee.Offered,base,Causee.special,
    Causee.ordinary]

def sample : Event :=
  {token := 6,inner := ⟨[1,2],[(1,2)],[2],[]⟩,mover := 3,cook := 1,food := 2,
    links := [(1,.action 6),(2,.action 6),(3,.action 6)],incentives := [(3,1)]}

theorem controls : admit sample = true ∧
    admit {sample with inner := {sample.inner with controls := [(2,1)]}} = false ∧
    admit {sample with incentives := [(3,2)]} = false ∧
    admit {sample with links := [(1,.action 6),(2,.noun 6),(3,.action 6)]} = false := by
  decide +kernel

end Panini.Whole.Cooking
