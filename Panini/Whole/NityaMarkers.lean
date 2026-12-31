import Panini.Whole.NityaOuter
import Panini.Derivation.Markers
import Panini.Certified.ItMarkers

/-!
# Keep the technical degree suffix through loss of final p

Spelling alone does not preserve the p designation. Starting from
the citations, remove the final marker and check that the remaining
form agrees with the existing degree inventory.
-/

namespace Panini.Whole.Nitya
open Batch Certified Derivation
open B008 (Phone oral)
open B112 (Degree)
open Comparisons (Frame)

def tip : Phone := .c (.stop .labial .voiceless)
def dental : Phone := .c (.stop .dental .voiceless)

def middle : Degree → Phone
  | .tarap => .c .r
  | _ => .c (.stop .labial .nasal)

def citation (d : Degree) := [dental,oral .a,middle d,oral .a,tip]
def log (d : Degree) := Markers.parse (.affix true false) (citation d)
def baseText (d : Degree) := Markers.spell (Markers.audible (log d))

def last (d : Degree) : ItMarkers.Site :=
  {domain := .affix true false,text := citation d,pos := 4,span := [tip]}

def loss (d : Degree) : ItMarkers.Deletion :=
  ⟨[.sound dental,.sound (oral .a),.sound (middle d),.sound (oral .a),.it tip []],
    Markers.audible (log d)⟩

def Survives (d : Degree) :=
  ItMarkers.finalSpec (last d) ∧ ItMarkers.deletionSpec (loss d) ∧
    Markers.source (log d) = citation d ∧ baseText d = d.material

theorem survives {d : Degree} (h : gha d = true) : Survives d := by
  rcases (pair _).mp h with rfl|rfl <;>
    exact ⟨(ItMarkers.exactFinal.iff_spec _).mp rfl,(ItMarkers.exactDeletion.iff_spec _).mp rfl,rfl,rfl⟩

def before (d : Degree) := (baseText d).toList.dropLast

def left (d : Degree) : List Sound :=
  [.t,.a,if d = .tarap then .r else .m,.a]

def text (d : Degree) := String.mk (before d) ++ "ām"

def written (f : Frame) := if f = .unmarked then "tamām" else "tarām"

theorem edit_ok (d : Degree) : StemEndings.elideAI (edit (left d) (before d) (before d)) = true :=
  (deleted ..).1.mpr ((deleted ..).2.mpr rfl)

def available (s : Scale) (d : Degree) :=
  licenses s true d && gha d && issue d &&
    StemEndings.elideAI (edit (left d) (before d) (before d)) &&
    Interpretation.classify (layers d ++ [.taddhita ⟨5,4,11⟩])

theorem allowed (s : Scale) (d : Degree) :
    available s d = true ↔ s.standard < s.rank ∧ d = selected s.frame := by
  have b := (Interpretation.exactIndeclinable.iff_spec _).mpr (outermost d).2
  rw [← route s true d]
  simp only [available,Bool.and_eq_true,issues,edit_ok,b,and_true]
  exact and_iff_left_of_imp fun h => (pair _).mp h.2

end Panini.Whole.Nitya
