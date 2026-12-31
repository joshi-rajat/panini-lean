import Panini.Whole.Coarguments
import Panini.Certified.Designations
import Panini.Certified.Relations
import Panini.Certified.Obligation
import Panini.Certified.PronounScope
import Panini.Certified.Quantity
import Panini.Certified.Tense
import Panini.Certified.Absolutives
import Panini.Certified.ConsonantChoice
import Panini.Derivation.KrtRoles

/-!
# A kta head denoting the place of eating

Take bhuj in its ingestion reading with an intended object.
A past-time proposal for kta and the locus reading of the head
are separate requirements. Neither the tense nor the technical
head by itself licenses a site in an arbitrary scene.
-/

namespace Panini.Whole.Meal
open Batch Grammar Certified Derivation
open Designations (Head restrict)
open Relations (Principal Maximal)
open CaseAssignment (Slot)
open B063 (Case Count)

structure Event where
  id : Nat
  actor : Nat
  food : Nat
  site : Nat
  graph : B015.Scene
  links : List (Nat × Head)
  priority : Nat → Relations.Scale
  time : Tense.Calendar

def proposed (a : Event) : Tense.Base :=
  {time := a.time,result := .give .kta}

def affix : Obligation.Affix := ⟨"kta",⟨3,2,102⟩,false⟩

def assignment : Absolutives.Assignment :=
  {affix := .kta,result := .locus,valency := .objectIntended,past := true,ingestion := true}

def nominal (a : Event) : Quantity.Expression := ⟨⟨[],[]⟩,a.id,.terminal .krt⟩

def heading (a : Event) :=
  Tense.nistha (proposed a) && PronounScope.tagged .nistha .kta &&
  Obligation.classify ⟨affix,.krt,affix⟩ && Absolutives.locus assignment &&
  Quantity.extended (nominal a)

-- connects: Panini.Certified.Tense | Panini.Certified.Absolutives | heading_iff | Test the past kta proposal, kṛt and niṣṭhā status, locus reading of an ingestion verb and nominal status of its product.
theorem heading_iff (a : Event) : heading a = true ↔ Tense.Past a.time := by
  have l : Absolutives.LocusSpec assignment := by
    exact ⟨rfl,.inr (.inr rfl),.inl rfl⟩
  have k : Obligation.Krt affix := (Obligation.exactKrt.iff_spec ⟨affix,.krt,affix⟩).mp rfl |>.1
  have q : Quantity.stem (nominal a) := .inr (.inl rfl)
  simp only [heading,Bool.and_eq_true,Tense.exactNistha.iff_spec,Tense.NisthaLaw,proposed,
    PronounScope.exactNistha.iff_spec,PronounScope.nisthaPair,Obligation.exactKrt.iff_spec,
    k,Absolutives.exactLocus.iff_spec,l,Quantity.exactExtendedStem.iff_spec,q,true_or,and_true]

def aim (a : Event) : Relations.Aim :=
  ⟨⟨a.graph,a.food,[.karman]⟩,a.actor,a.priority⟩

def location (a : Event) : Relations.Target := ⟨a.graph,a.site,[.adhikarana]⟩

def Scope (a : Event) :=
  (a.actor,Head.action a.id) ∈ a.links ∧ (a.food,Head.action a.id) ∈ a.links ∧
    (a.site,Head.action a.id) ∈ a.links

def scopeTest (a : Event) :=
  restrict (14054,⟨a.id,a.links,a.actor⟩) && restrict (14049,⟨a.id,a.links,a.food⟩) &&
    restrict (14045,⟨a.id,a.links,a.site⟩)

theorem scoped_iff (a : Event) : scopeTest a = true ↔ Scope a := by
  simp [scopeTest,Scope,Designations.exactDomain.iff_spec,Designations.KarakaScope,
    Designations.Contributes,and_assoc]

def Local (a : Event) :=
  a.actor ≠ a.food ∧ a.actor ≠ a.site ∧ a.food ≠ a.site ∧
  a.food ∈ a.graph.objects ∧ Principal a.graph a.actor ∧
  Maximal (aim a).target (a.priority a.actor) ∧
  a.site ∈ a.graph.participants ∧
  ((a.actor,a.site) ∈ a.graph.locations ∨ (a.food,a.site) ∈ a.graph.locations)

def frame (a : Event) : KrtRoles.Frame := ⟨a.actor,a.food,a.site,a.graph.locations⟩

def parties (a : Event) :=
  a.actor != a.food && a.actor != a.site && a.food != a.site &&
  a.graph.objects.contains a.food && Relations.agentRun ⟨a.graph,a.actor,[.kartr]⟩ &&
  Relations.wanted (aim a) && Relations.locus (location a) &&
  (KrtRoles.choices (frame a) .eat).contains .locus

theorem site (a : Event) :
    .locus ∈ KrtRoles.choices (frame a) .eat ↔
    (a.actor,a.site) ∈ a.graph.locations ∨ (a.food,a.site) ∈ a.graph.locations := by
  simp [KrtRoles.place_iff,frame]

-- connects: Panini.Certified.Relations | Panini.Derivation.KrtRoles | parties_iff | Require a registered site with a location edge to the actual agent or intended food in the frame.
theorem parties_iff (a : Event) : parties a = true ↔ Local a := by
  simp only [parties,Bool.and_eq_true,bne_iff_ne,List.contains_iff,site,
    Relations.exactAgent.iff_spec,Relations.agentSpec,Relations.exactGoal.iff_spec,
    Relations.wantedSpec,Relations.exactSupport.iff_spec,Relations.locusSpec,
    Relations.Receives,location,aim,and_true,and_assoc]
  constructor
  · rintro ⟨d,e,f,o,p,_,m,_,b,l⟩
    exact ⟨d,e,f,o,p,m,b,l⟩
  · rintro ⟨d,e,f,o,p,m,b,l⟩
    refine ⟨d,e,f,o,p,p,m,?_,b,l⟩
    exact l.elim (fun z => ⟨_,.inl p,z⟩) (fun z => ⟨_,.inr o,z⟩)

def Valid (a : Event) := Tense.Past a.time ∧ Scope a ∧ Local a

def admits (a : Event) := heading a && scopeTest a && parties a

theorem admissible (a : Event) : admits a = true ↔ Valid a := by
  simp only [admits,Valid,Bool.and_eq_true,heading_iff,scoped_iff,parties_iff,and_assoc]

end Panini.Whole.Meal
