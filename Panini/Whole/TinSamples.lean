import Panini.Whole.TinVeto

namespace Panini.Whole.Tin
open Batch Certified SentenceAccent
open B183 (Contour Tone Treatment nighata realize)

/-! Constructed diagnostics, with two-vowel probe contours. -/

namespace Tests

def cue (s : String) (u : Sense := .other) : Word :=
  {key := s,kind := .nipata,link := .direct,sense := u}

def prefixWord : Word := {key := "pra",kind := .upasarga,gati := true}
def subject : Word := {key := "devadatta",kind := .sup}
def cooking : Word := {key := "pacati",kind := .tin}
def see : Word :=
  {key := "paśya",kind := .tin,lakara := .lot,person := .addressee,expressed := [.agent 1]}
def enter : Word := {see with key := "viśa",preverbs := ["pra"]}
def come : Word := {see with key := "ehi",motion := true,link := .direct}
def high : Contour := [.udatta,.anudatta]
def allLow := nighata high
def base : Frame := {head := cooking,left := [subject]}
def particle (s : String) (u : Sense := .other) : Frame :=
  {base with left := [cue s u]}
def hidden (s : String) (u : Sense := .other) := {cue s u with audible := false}
def nonInitial : Frame := {base with left := [subject,cue "āho"]}
def motion : Frame := {head := see,left := [subject,come]}
def withPra : Frame := {head := enter,left := [prefixWord,come]}
def hanta : Frame := {head := enter,left := [prefixWord,cue "hanta"]}
def mixed : Frame := {hanta with left := hanta.left ++ [cue "yat"]}
def praise : Frame := {base with left := [cue "yathā" .praise]}
def farther : Frame := {praise with right := [cue "yāvat"]}
def both : Frame := {farther with left := [cue "yathā" .praise,cue "yat"]}
def vedic (w : Word) : Frame := {base with vedic := true,right := [subject,w]}
def material (f : Frame) :=
  ((evidence {} f).map source,resolve {} f high,alternative {} f high)

theorem hanta_split :
    material hanta = ([54],[true,false],[true,false]) ∧
    material mixed = ([30,54],[true],[true,false]) := by
  constructor <;> rfl

theorem degree_split :
    material praise = ([37],[false],[false]) ∧
    material farther = ([36,37],[true],[false]) ∧
    material both = ([30,36,37],[true],[true]) := by
  exact ⟨rfl,rfl,rfl⟩

theorem diagnostic :
    ¬ SameSounds {} mixed high ∧ ¬ SameSounds {} farther high ∧
    SameSounds {} mixed allLow ∧ SameSounds {} farther allLow := by
  have d : Dispute {} mixed high := (disputed ..).mp (by
    change [true] ≠ [true,false]
    decide)
  have e : Dispute {} farther high := (disputed ..).mp (by
    change [true] ≠ [false]
    decide)
  have low (f : Frame) : SameSounds {} f allLow := by
    apply Classical.byContradiction
    intro h
    obtain ⟨t,a,k⟩ := ((distinguishes ..).mp h).2
    exact k ((flat _).mp rfl t a)
  exact ⟨(distinguishes ..).mpr ⟨d,.udatta,by decide,by decide⟩,
    (distinguishes ..).mpr ⟨e,.udatta,by decide,by decide⟩,low _,low _⟩

end Tests

end Panini.Whole.Tin
