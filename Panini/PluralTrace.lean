import Panini.Certified.Pause
import Panini.LiveBhis
import Panini.Certified.Bases
import Panini.Certified.Feminines
import Panini.Certified.Sandhi

/-!
# Following the two plurals through rule decisions

The caller supplies a case, a count, and the unchanged prefix of an
ordinary short-a nominal with the same behaviour as mantra. This is
a comparison of two plural endings only. An empty list means the input
is outside that experiment. No claim is made about how to infer a case,
whether an arbitrary prefix is a word, exceptional stems, accent, Vedic
usage or other words adjacent to this one. Earlier and later edits do
not compete with the single conflict step of the small model.
-/

namespace Panini.Conflict.Transfer.Trace

open Batch
open B063 (Case)
open Certified.Bases (many exactMany)
open Certified.Feminines (inflect exactSup)
open Certified.Sandhi (basic elevated exactVrddhi)

def row : Case → Fin 7
  | .nom => 0 | .acc => 1 | .instr => 2 | .dat => 3
  | .abl => 4 | .gen => 5 | .loc => 6

def pluralIndex (c : Case) := B018.selectSup (row c) .bahu

/-- The two recitations are independent. Compare even the two occurrences
of bhyas by their positions in the twenty-one slots. -/
theorem align (c : Case) :
    (pluralIndex c).val = Certified.Feminines.index c .pl ∧
    B018.supNames.get (pluralIndex c) = B063.sup c .pl := by
  cases c <;> decide

def admitPlural (base : String) (n : Nat) (c : Case) (ending : String) : Bool :=
  many ⟨.nominal (row c),some n,.sup (pluralIndex c)⟩ &&
  inflect ⟨.stem,base ++ "a",c,.pl,(base ++ "a",ending)⟩

-- coverage: 1.4.21 | admission | At every supplied case, the count selects a plural cell exactly from three onwards, and the suffix must match that case.
-- coverage: 4.1.2 | admission | Match the twenty-one-position recitation against independent plural case assignments, for any ending offered.
-- connects: Panini.Certified.Feminines | Panini.Certified.Bases | admission | Check both the number-bearing position and the actual proposed suffix, keeping the case row.
theorem admission (base : String) (n : Nat) (c : Case) (suffix : String) :
    admitPlural base n c suffix = true ↔ 3 ≤ n ∧ suffix = B063.sup c .pl := by
  rw [admitPlural,Bool.and_eq_true,exactMany.iff_spec,exactSup.iff_spec]
  simp [Certified.Bases.manySpec, Certified.Bases.cell, pluralIndex,
    Certified.Feminines.isInflection,Certified.Feminines.Nominal]

def chosen (base : String) (n : Nat) (c : Case) : Option Ending :=
  let text := B018.supNames.get (pluralIndex c)
  if admitPlural base n c text then
    if text == "bhis" then some .bhis
    else if text == "bhyas" then some .bhyas
    else none
  else none

def expected : Case → Option Ending
  | .instr => some .bhis
  | .dat | .abl => some .bhyas
  | _ => none

theorem chosen_eq (base : String) (n : Nat) (c : Case) :
    chosen base n c = if 3 ≤ n then expected c else none := by
  simp only [chosen,(align c).2,admission,and_true]
  cases c <;> rfl

def candidatesAfterChoice (base : String) (n : Nat) (c : Case) (slots : Bool) :=
  (chosen base n c).toList.flatMap (fun u => Live.pick base.toList slots (start u))

def wins : Case → List State
  | .instr => [⟨.a,.ais⟩]
  | .dat | .abl => [⟨.e,.bhyas⟩]
  | _ => []

-- coverage: 1.4.2 | decisions | Both placements of the stem and suffix yield one winning edit in each of the three relevant plural slots.
-- connects: Panini.LiveBhis | Panini.Certified.Bases | decisions | Feed the licensed plural occurrence into the three live tests and the two-stage comparison.
theorem decisions (base : String) (n : Nat) (c : Case) (slots : Bool) :
    candidatesAfterChoice base n c slots = if 3 ≤ n then wins c else [] := by
  have use (u : Ending) : Live.pick base.toList slots (start u) =
      outcomes scopeFirst (start u) := by
    simp only [Live.pick, Live.same_choices]
    exact agreement slots _
  simp only [candidatesAfterChoice,chosen_eq,use]
  split <;> cases c <;> rfl

-- coverage: 6.1.88 | joint_unique | At the a plus ais junction, the only accepted replacement span is the single vowel ai.
theorem joint_unique (out : List Certified.Sandhi.Letter) :
    elevated ⟨basic .a,basic .ai,true,out⟩ = true ↔ out = [basic .ai] := by
  rw [exactVrddhi.iff_spec]
  simp [Certified.Sandhi.Elevated,Certified.Sandhi.Ec,Certified.Sandhi.A,
    Certified.Sandhi.Graded,Certified.Sandhi.vrddhiRows,Certified.Sandhi.Letter.base,
    basic,B126.Phone.radical]

/-- A body before the final s. The stem-final a is consumed only on
the joint-replacement branch. Start from the actual winning state. -/
def body (stemChars : List Char) (s : State) : Option (List Char) :=
  match s.vowel,s.ending with
  | .a,.ais =>
    if elevated ⟨basic .a,basic .ai,true,[basic .ai]⟩ then
      some (stemChars ++ ['a','i'])
    else none
  | .e,.bhyas => some (stemChars ++ ['e','b','h','y','a'])
  | _,_ => none


open Certified.Pause (ruRun visargaRun ordinary)

/-- The terminal body omits s. Offer the tagged intermediate, then
test the full output at pause. Both tests must succeed. -/
def finish (xs : List Char) : Option String := do
  let first : List Char × B191.Phone := (xs,.ru)
  guard (ruRun ⟨xs,'s',true,first⟩)
  let surface := first.1 ++ ['ḥ']
  guard (visargaRun ⟨first.1,first.2,.pause,surface⟩)
  return String.mk surface

theorem final_s (xs : List Char) : finish xs = some (String.mk (xs ++ ['ḥ'])) := by
  obtain ⟨ru,mark⟩ := ordinary xs
  simp [finish,ru,mark,guard]

def generate (base : String) (n : Nat) (c : Case) (slots : Bool) :=
  (candidatesAfterChoice base n c slots).filterMap (fun s => (body base.toList s).bind finish)

/-- A witness identifies the winning state, the body after any vowel
coalescence and the actual intermediate consonant with its history.
The caller can propose *any* intermediate and complete result. -/
def Path (base : String) (n : Nat) (c : Case) (slots : Bool) (word : String) : Prop :=
  ∃ s ∈ candidatesAfterChoice base n c slots, ∃ xs, body base.toList s = some xs ∧
    ∃ mid : List Char × B191.Phone,
      ruRun ⟨xs,'s',true,mid⟩ = true ∧
      visargaRun ⟨mid.1,mid.2,.pause,word.toList⟩ = true

-- coverage: 8.3.15 | path_iff | Every generated word has a witnessed two-step end at pause, and every witnessed outcome occurs in the generated list.
-- connects: Panini.Certified.Pause | Panini.LiveBhis | path_iff | Quantify over every proposed tagged intermediate rather than assuming that ru was selected.
theorem path_iff (base : String) (n : Nat) (c : Case) (slots : Bool) (word : String) :
    word ∈ generate base n c slots ↔ Path base n c slots word := by
  rw [generate,List.mem_filterMap]
  constructor
  · rintro ⟨s,h,hs⟩
    cases hx : body base.toList s with
    | none => rw [hx] at hs; contradiction
    | some xs =>
      rw [hx] at hs
      change finish xs = some word at hs
      rw [final_s,Option.some.injEq] at hs
      subst word
      exact ⟨s,h,xs,hx,(xs,.ru),ordinary xs⟩
  · rintro ⟨s,h,xs,hx,mid,hw⟩
    obtain ⟨_,he⟩ := (Certified.Pause.pausal_iff xs mid word.toList).mp hw
    refine ⟨s,h,?_⟩
    rw [hx]
    change finish xs = some word
    rw [final_s,← he]
    rfl

def spell (base : String) : Case → List String
  | .instr => [String.mk (base.toList ++ ['a','i','ḥ'])]
  | .dat | .abl => [String.mk (base.toList ++ ['e','b','h','y','a','ḥ'])]
  | _ => []

-- coverage: 8.2.66 | generated | The winning ending in each relevant case feeds final s to the ru step, with a prefix of any length.
-- coverage: 8.3.15 | generated | After the plural decision, conflict and any vowel coalescence, compute the utterance-final form at pause.
-- connects: Panini.Certified.Pause | Panini.Certified.Sandhi | generated | Derive the two plural endings through live selection, vowel coalescence when needed, ru and final visarga.
theorem generated (base : String) (n : Nat) (c : Case) (slots : Bool) :
    generate base n c slots = if 3 ≤ n then spell base c else [] := by
  rw [generate, decisions]
  have join := (joint_unique [basic .ai]).mpr rfl
  split
  · cases c <;> simp [wins,spell,body,join,final_s]
  · rfl

-- coverage: 4.1.2 | two_readings | With the ordinary mantra analysis at pause, the second spelling is common to the dative and ablative plural and the first is instrumental plural.
-- connects: Panini.Certified.Pause | Panini.Certified.Feminines | two_readings | Recover the exact cases and count bounds from both surface strings within this two-ending subsystem.
theorem two_readings (n : Nat) (c : Case) (slots : Bool) :
    (generate "mantr" n c slots = ["mantraiḥ"] ↔ 3 ≤ n ∧ c = .instr) ∧
    (generate "mantr" n c slots = ["mantrebhyaḥ"] ↔
      3 ≤ n ∧ (c = .dat ∨ c = .abl)) := by
  rw [generated]
  by_cases h : 3 ≤ n
  · simp only [h,if_true,true_and]
    cases c <;> decide +kernel
  · simp [h]

end Panini.Conflict.Transfer.Trace
