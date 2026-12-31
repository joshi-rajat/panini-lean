import Panini.Whole.ParticleWords
import Panini.Whole.EchoPair

/-!
# One reading for both the repetition and the case of free pari

We test independent, external dependencies. In this construction the
exclusion reading may double. A reference reading leaves the particle
alone. No other source of repetition is postulated here.
-/

namespace Panini.Whole.Pari
open Batch Certified.CaseAssignment Nouns Particles
open B063 (Case Count)

open Certified.Repetition
open B183 (Tone Contour)

abbrev Pitch := Tone × Tone

def form (t : Pitch) : Form := {key := "pari", tones := [t.1,t.2]}

def site (x : Edge) (t : Pitch) : Certified.Repetition.Context :=
  {form := form t, exclusion := decide (x.use.meaning = .exclusion)}

def permit (x : Edge) (t : Pitch) (d : Bool) :=
  let s := site x t
  let p := Echo.pair s.form
  x.use.word == .pari &&
    (if d then exclusion ⟨s,p.copies⟩ && Echo.valid ⟨5,s.form,[]⟩ s.form p
     else !s.exclusion || exclusion ⟨s,single s.form⟩)

theorem permitted (x : Edge) (t : Pitch) (d : Bool) :
    permit x t d = true ↔
      x.use.word = .pari ∧ (d = false ∨ x.use.meaning = .exclusion) := by
  cases d <;> simp [permit,site,Certified.Repetition.exactExclusion.iff_spec,ExclusionSpec,
    Echo.accepted,Echo.presentation,Echo.scope,← repeat_iff,Echo.pair,form]
  exact fun _ => (Classical.em _).symm

/-- The two vowels of the second occurrence are both low. -/
def rendition (t : Pitch) (d : Bool) : List (String × Contour) :=
  let f := form t
  (f.key,f.tones) :: if d then [(f.key,(Echo.pair f).lower)] else []

theorem doubled (t : Pitch) :
    rendition t true = [("pari",[t.1,t.2]),("pari",[.anudatta,.anudatta])] := rfl

theorem distinct (t u : Pitch) (d b : Bool) :
    rendition t d = rendition u b ↔ t = u ∧ d = b := by
  cases t; cases u
  cases d <;> cases b <;> simp [rendition,form,Echo.pair,B183.nighata]

def Excludes (x : Edge) := x.use.word = .pari ∧ x.use.meaning = .exclusion
def Refers (x : Edge) := x.use.word = .pari ∧ ∃ r, x.use.meaning = .reference r

def Reading (x : Edge) (d : Bool) (c : Case) :=
  (Excludes x ∧ c = .abl) ∨ (Refers x ∧ d = false ∧ c = .acc)

-- connects: Panini.Whole.EchoPair | Panini.Whole.ParticleCase | joint | The semantic dependency that permits a second occurrence of pari determines the case of its noun.
theorem joint (x : Edge) (t : Pitch) (d : Bool) (n : Count) (c : Case) :
    permit x t d = true ∧ choose.plan.permits x n c ↔ Reading x d c := by
  rw [permitted,governs]
  obtain ⟨⟨p,f⟩,s⟩ := x
  by_cases hp : p = .pari
  · subst p
    cases f <;> simp [Reading,Excludes,Refers,Active,names,B017.candidates,
      B017.referenceParticles,external,prediction]
    all_goals split <;> simp
  · simp [Reading,Excludes,Refers,hp]

end Panini.Whole.Pari
