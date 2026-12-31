import Panini.Whole.PairStories
import Panini.Whole.PrePause
import Panini.Certified.Pause
import Panini.Certified.Sibilants
import Panini.Certified.Consonants

/-!
# Genitive endings before p

Use ḥ and ḫ for the two breath traces in the dual, following the
transcription in Grammar.Visarga. In the plural write ṃ or m. All three right-hand words have p followed by a vowel.
-/

namespace Panini.Whole.Pairs
open Batch Certified Nominal Sibilants
open B063 (Count)

def ru (b : String) : Pause.RuQuery := ⟨b.toList,'s',true,(b.toList,.ru)⟩

def vis (b : String) : Pause.VisargaQuery :=
  ⟨b.toList,.ru,.across (.unvoiced .labial false),b.toList ++ ['ḥ']⟩

def lipSite (x : Letter) := propose .visarga (lit .p) x

def breathTest (b : String) (x : Letter) :=
  Pause.ruRun (ru b) && Pause.visargaRun (vis b) && breath (lipSite x)

theorem breath_iff (b : String) (x : Letter) :
    breathTest b x = true ↔ Pause.Ru (ru b) ∧ Pause.Visarga (vis b) ∧
      (x = .visarga ∨ x = .upadhmaniya) := by
  simp [breathTest,Pause.exactRu.iff_spec,Pause.exactVisarga.iff_spec,exactBreath.iff_spec,
    BreathSpec,FromH,lipSite,propose,NextShar,Back,Lip,Same,Output,lit,and_assoc]

def contact := propose (lit .m) (lit .p) .anusvara
def nasalSite (x : B200.Segment) : Consonants.NasalSite := ⟨.anusvara,.p,true,true,x⟩

def nasalTest (x : B200.Segment) :=
  finalM contact && Consonants.wordNasal (nasalSite x)

theorem nasal_iff (x : B200.Segment) :
    nasalTest x = true ↔ FinalMSpec contact ∧ Consonants.wordNasalSpec (nasalSite x) := by
  rw [nasalTest,Bool.and_eq_true,exactFinalM.iff_spec,Consonants.exactFinalAnusvara.iff_spec]

inductive Edge where
  | vowel | breath | lip | nasal | labial
  deriving DecidableEq, Repr

def edges (w : String) :=
  let b := String.mk w.toList.dropLast
  match w.toList.getLast? with
  | some 'a' => [(Edge.vowel,w)]
  | some 's' =>
    [(Edge.breath,Letter.visarga),(.lip,.upadhmaniya)].filterMap fun (tag,x) =>
      if breathTest b x then some (tag,b ++ (if tag = Edge.lip then "ḫ" else "ḥ")) else none
  | some 'm' =>
    [(Edge.nasal,B200.Segment.anusvara,"ṃ"),(.labial,.bare .m,"m")].filterMap fun (tag,x,t) =>
      if nasalTest x then some (tag,b ++ t) else none
  | _ => []

def text (t : Tail) := t.base ++ writes (scan t.base) t.text

def base : Story → String
  | .son | .insult => "caur"
  | .worship => "dev"
  | .cooking | .trade => "odan"

def initial (z : Story) (n : Count) : Tail :=
  ⟨base z,underlying (if z = .cooking ∨ z = .trade then .neuter else .masc) .gen n⟩

def before (z : Story) : Count → String
  | .sg => base z ++ "asya"
  | .du => base z ++ "ayo"
  | .pl => base z ++ (if kin z then "āṇā" else "ānā")

def traces : Count → List (Edge × String)
  | .sg => [(.vowel,"")]
  | .du => [(.breath,"ḥ"),(.lip,"ḫ")]
  | .pl => [(.nasal,"ṃ"),(.labial,"m")]

def referenceEdge (z : Story) (n : Count) :=
  (traces n).map fun t => (t.1,before z n ++ t.2)

theorem calculated (z : Story) (n : Count) :
    edges (text (initial z n)) = referenceEdge z n := by
  cases z <;> cases n <;> rfl

theorem both_breaths (z : Story) :
    Pause.Ru (ru (before z .du)) ∧ Pause.Visarga (vis (before z .du)) ∧
    ∀ x, breathTest (before z .du) x = true ↔ x = .visarga ∨ x = .upadhmaniya := by
  have p : breathTest (before z .du) .visarga = true := by cases z <;> rfl
  obtain ⟨r,h,_⟩ := (breath_iff ..).mp p
  exact ⟨r,h,fun x => by simp [breath_iff,r,h]⟩

theorem both_nasals (x : B200.Segment) :
    (FinalMSpec contact ∧ Consonants.wordNasalSpec (nasalSite x)) ↔
      x = .anusvara ∨ x = .bare .m := by
  rw [← nasal_iff,nasalTest,Bool.and_eq_true,and_iff_right (show finalM contact = true from rfl)]
  change [B200.Segment.anusvara,.bare .m].contains x = true ↔ _
  simp

end Panini.Whole.Pairs
