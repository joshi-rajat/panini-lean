import Panini.Whole.LiquidContact

/-!
# A continuous output and its independent description

The initial long ī abuts a consonant in the admitted object class
and stays as it is. No other rule changes this boundary in the model.
The other two contacts are computed from the actual preceding results.
-/

namespace Panini.Whole.Liquid
open Certified
open DrinkGrade (Cue)

def run (x : Input) :=
  if x.agent.id = x.patient.id then [] else
    (actors x).flatMap fun s =>
      (targets x).flatMap fun b =>
        (DrinkGrade.run (actual x)).flatMap fun v =>
          (join b v).map (s ++ ·)

structure Reading where
  item : Gomati.Item
  base : String
  cue : Cue
  labial : Bool
  glide : Bool
  deriving DecidableEq

def render (r : Reading) :=
  r.item.expected ++ (r.base ++ span r.cue r.labial r.glide)

def Domain (x : Input) :=
  x.agent.id ≠ x.patient.id ∧ Person x ∧ x.patient.count = 1 ∧
    Valid x.base ∧ Tense.Present x.time

def reading (x : Input) (m g : Bool) : Reading :=
  ⟨x.owner.item,x.base,x.cue,m,g⟩

def Describes (x : Input) (w : String) :=
  Domain x ∧ ∃ m g, w = render (reading x m g)

-- connects: Panini.Whole.GomatiWord | Panini.Whole.DrinkGrade | exact | One singular controller governs both the feminine description and the joined finite word.
-- connects: Panini.Whole.Nominal | Panini.Whole.CommandEdge | exact | The actual final m of the inflected object supplies the intermediate nasal of the contact.
theorem exact (x : Input) (w : String) : w ∈ run x ↔ Describes x w := by
  by_cases h : x.agent.id = x.patient.id
  · simp [run,h,Describes,Domain]
  simp only [run,if_neg h,List.mem_flatMap,List.mem_map,actor,target]
  constructor
  · rintro ⟨_,⟨p,rfl⟩,_,⟨s,b,rfl⟩,v,k,z,t,rfl⟩
    obtain ⟨a,g,rfl⟩ := (verb x p.2.2 v).mp k
    obtain ⟨m,rfl⟩ := (contact ..).mp t
    exact ⟨⟨h,p,s,b,a⟩,m,g,rfl⟩
  · rintro ⟨⟨_,p,s,b,a⟩,m,g,rfl⟩
    exact ⟨_,⟨p,rfl⟩,_,⟨s,b,rfl⟩,_,(verb x p.2.2 _).mpr ⟨a,g,rfl⟩,
      _,(contact ..).mpr ⟨m,rfl⟩,rfl⟩

theorem progress (x : Input) : run x ≠ [] ↔ Domain x := by
  constructor
  · intro h
    obtain ⟨w,k⟩ := List.exists_mem_of_ne_nil _ h
    exact ((exact x w).mp k).1
  · intro h
    exact List.ne_nil_of_mem ((exact x _).mpr ⟨h,true,true,rfl⟩)

theorem genders (x : Input) (g : Grammar.Paradigm.Gender) (w : String) :
    w ∈ run {x with gender := g} ↔ w ∈ run x := by
  rw [exact,exact]
  rfl

end Panini.Whole.Liquid
