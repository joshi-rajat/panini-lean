import Panini.Whole.NityaClock
import Panini.Whole.EchoPair

/-!
# Time of the repeated action as a whole

Read present time on the combined interval. On accepted histories
this is equivalent to locating the speaker's now in one of the
individual episodes. One need not observe all episodes at once.
-/

namespace Panini.Whole.Nitya
open Batch Certified Grammar
open B018 (Pada)

structure Story where
  event : Event
  start : Nat
  episodes : List Episode
  now : Nat

def primary (x : Story) := x.episodes.all (·.primary)
def continuous (x : Story) :=
  decide (2 ≤ x.episodes.length) && scan x.event x.start x.episodes

def Recurrent (x : Story) :=
  (∀ e ∈ x.episodes, e.primary = true) ∧
    2 ≤ x.episodes.length ∧ Aligned x.event x.start x.episodes

theorem recurrent (x : Story) :
    primary x = true ∧ continuous x = true ↔ Recurrent x := by
  simp only [primary,List.all_eq_true,continuous,Bool.and_eq_true,decide_eq_true_eq,
    clock,Recurrent]

def speech (x : Story) : Tense.Base :=
  {time := {now := x.now,dawn := 0,recent := 0, first := ⟨x.start,some (duration x.episodes - 1)⟩},result := .give .lat}

theorem at_present {x : Story} (h : Recurrent x) :
    Tense.ongoing (speech x) = true ↔ Current x.episodes x.now := by
  rw [Tense.exactPresent.iff_spec,range _ _ _ _ h.2.2]
  have pos : 0 < duration x.episodes := by
    have j := h.2.1
    cases e : x.episodes with
    | nil => simp [e] at j
    | cons f l => rw [advance,width]; omega
  simp [Tense.OngoingLaw,Tense.Present,Tense.times,Tense.finish,speech]
  omega

structure Request where
  story : Story
  bhvadi : List ItMarkers.Lexeme
  count : Nat
  associate : Option B018.Associate := none
  scale : Option Scale := none
  contour : B183.Contour

def party (x : Request) : Personal.Party := ⟨x.story.event.actor,x.count⟩

def allow (x : Request) :=
  ItMarkers.root (dictionary x.bhvadi x.story.event.root) &&
  Tense.ongoing (speech x.story) &&
  decide (Personal.controller (party x) x.associate = some Eti.a) &&
  x.contour.length == 3

def Eligible (x : Request) (p : Pada) :=
  entry x.story.event.root ∈ x.bhvadi ∧ Current x.story.episodes x.story.now ∧
  Agreement.CertifiedChoice (party x) x.associate p (Agreement.make p .prathama .eka) ∧
  x.contour.length = 3

theorem admit (x : Request) (p : Pada) (h : Recurrent x.story) :
    allow x = true ↔ Eligible x p := by
  simp only [allow,Bool.and_eq_true,listed,at_present h,decide_eq_true_eq,beq_iff_eq,
    Eligible,Agreement.controls,Eti.a,Agreement.make,and_assoc,true_and]

end Panini.Whole.Nitya
