import Panini.Whole.Headings

namespace Panini.Whole.Tin
open Batch Certified SentenceAccent
open B183 (Contour Tone Treatment nighata realize)

/-!
Each ground has its own specification and test. Their domains are
independent of the supplied pitch. In particular, observing an
unchanged low word cannot tell us whether an exception was active.
-/

inductive Ground where
  | future
  | nine
  | retort
  | question
  | assent
  | hi
  | measure
  | contact
  | prefixGap
  | commend
  | exclamation
  | remainder
  | haste
  | permission
  | overtKim
  | silentKim
  | jatu
  | kimCit
  | aho
  | ahoGap
  | consequence
  | command
  | qualified
  | exhortation
  deriving DecidableEq, Repr

def early : List Ground :=
  [.future, .nine, .retort, .question, .assent, .hi,
   .measure, .contact, .prefixGap, .commend, .exclamation, .remainder,
   .haste, .permission, .overtKim, .silentKim, .jatu, .kimCit,
   .aho, .ahoGap, .consequence, .command, .qualified, .exhortation]

theorem present (g : Ground) : g ∈ early := by cases g <;> decide
theorem single : early.Nodup := by decide

def number : Ground → Nat
  | .future => 29
  | .nine => 30
  | .retort => 31
  | .question => 32
  | .assent => 33
  | .hi => 34
  | .measure => 36
  | .contact => 37
  | .prefixGap => 38
  | .commend => 39
  | .exclamation => 40
  | .remainder => 41
  | .haste => 42
  | .permission => 43
  | .overtKim => 44
  | .silentKim => 45
  | .jatu => 47
  | .kimCit => 48
  | .aho => 49
  | .ahoGap => 50
  | .consequence => 51
  | .command => 52
  | .qualified => 53
  | .exhortation => 54

def trigger : Ground → Frame → Bool
  | .future => periphrastic
  | .nine => (linked nine)
  | .retort => (withSense "naha" .renewal)
  | .question => (linked asking)
  | .assent => (withSense "aṅga" .favorable)
  | .hi => (withSense "hi" .favorable)
  | .measure => (linked degree)
  | .contact => touching
  | .prefixGap => throughPrefixes
  | .commend => (linked prompt)
  | .exclamation => (withSense "aho" .praise)
  | .remainder => (linked rest)
  | .haste => (withSense "purā" .haste)
  | .permission => (withSense "nanu" .seekPermission)
  | .overtKim => interrogative
  | .silentKim => unspoken
  | .jatu => firstJatu
  | .kimCit => firstKim
  | .aho => immediate
  | .ahoGap => distantAho
  | .consequence => (pair .lrt)
  | .command => (pair .lot)
  | .qualified => enterOption
  | .exhortation => hantaOption

def action : Ground → Treatment
  | .future => .retain
  | .nine => .retain
  | .retort => .retain
  | .question => .retain
  | .assent => .retain
  | .hi => .retain
  | .measure => .retain
  | .contact => .lower
  | .prefixGap => .lower
  | .commend => .retain
  | .exclamation => .retain
  | .remainder => .either
  | .haste => .either
  | .permission => .retain
  | .overtKim => .retain
  | .silentKim => .either
  | .jatu => .retain
  | .kimCit => .retain
  | .aho => .retain
  | .ahoGap => .either
  | .consequence => .retain
  | .command => .retain
  | .qualified => .either
  | .exhortation => .either

def law : Ground → Query → Prop
  | .future => Future
  | .nine => ParticleAccent
  | .retort => Retort
  | .question => Asks
  | .assent => Assent
  | .hi => WithHi
  | .measure => Measure
  | .contact => Contact
  | .prefixGap => WithPrefixes
  | .commend => Commend
  | .exclamation => Exclaim
  | .remainder => Remainder
  | .haste => Imminent
  | .permission => Request
  | .overtKim => VerbQuestion
  | .silentKim => Ellipsis
  | .jatu => BeginsJatu
  | .kimCit => InitialKim
  | .aho => Abutting
  | .ahoGap => Separated
  | .consequence => Consequence
  | .command => Command
  | .qualified => QualifiedCommand
  | .exhortation => Exhortation

theorem tested (g : Ground) (q : Query) :
    onTin (trigger g) (action g) q = true ↔ law g q := by
  cases g
  · exact exactFuture.iff_spec q
  · exact exactNine.iff_spec q
  · exact exactRetort.iff_spec q
  · exact exactQuestion.iff_spec q
  · exact exactAssent.iff_spec q
  · exact exactHi.iff_spec q
  · exact exactMeasure.iff_spec q
  · exact exactContact.iff_spec q
  · exact exactPrefixGap.iff_spec q
  · exact exactCommend.iff_spec q
  · exact exactExclamation.iff_spec q
  · exact exactRemainder.iff_spec q
  · exact exactHaste.iff_spec q
  · exact exactPermission.iff_spec q
  · exact exactOvertKim.iff_spec q
  · exact exactSilentKim.iff_spec q
  · exact exactJatu.iff_spec q
  · exact exactKimCit.iff_spec q
  · exact exactAho.iff_spec q
  · exact exactAhoGap.iff_spec q
  · exact exactConsequence.iff_spec q
  · exact exactCommand.iff_spec q
  · exact exactQualified.iff_spec q
  · exact exactExhortation.iff_spec q

def enabled (g : Ground) (f : Frame) := candidate f && trigger g f

def Live (g : Ground) (f : Frame) (p : Contour) := ∃ u, law g ⟨f,p,u⟩

theorem effects (a : Treatment) (q : Query) :
    q.result ∈ realize a q.input ↔ Effect q a := by
  cases a <;> simp [Effect,Choice,Keeps,Low,realize,nighata,List.eq_replicate_iff]

theorem factor (g : Ground) (q : Query) :
    law g q ↔ enabled g q.f = true ∧ Effect q (action g) := by
  rw [← tested,onTin,run,List.contains_iff_mem,← effects]
  unfold enabled
  split <;> simp_all

theorem active (g : Ground) (f : Frame) (p : Contour) :
    enabled g f = true ↔ Live g f p := by
  simp only [Live,factor,← effects,← exists_and_left]
  cases action g <;> simp [realize]

theorem candidate_of_live {g : Ground} {f : Frame} {p : Contour} (h : Live g f p) :
    Candidate f :=
  (Repetition.Finite.eligible f).mp (Bool.and_eq_true _ _ |>.mp ((active ..).mpr h)).1

theorem independent (g : Ground) (f : Frame) (p r : Contour) :
    Live g f p ↔ Live g f r := by rw [← active,← active]

end Panini.Whole.Tin
