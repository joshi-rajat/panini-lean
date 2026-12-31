import Panini.Certified.Opening
import Panini.Derivation.Patronymic
import Panini.Whole.PlaceNames
import Panini.Whole.TradeDescent

/-!
# The measured vowel of a gotra becomes evidence for the next suffix

The Kāśikā on 1.1.1 cites aupagavaḥ and excludes three and four mātrās.
On 1.1.73 it cites aupagavīyaḥ. On 4.2.112 it gives dākṣāḥ as an
exception to cha (compare Bālamanoramā's dākṣeḥ chātrāḥ). On 4.2.114
cha ordinarily displaces aṇ. We predict only the marked attachments.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.73.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.112.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.114.htm

Take Patronymic's coherent masculine kin data and just the single-layer
gotra branch of these two families. Feed a fresh residual genitive, with
neither Kaṇvādi nor an eastern or Bharata restriction. PlaceNames.select
normally takes the earlier affix and a designation computed on ordinary
written quantities. Recover the affix from the path and require independent
timing evidence at its stem's first vowel. A failed measurement rules out
this reading, even when the narrower affix would mask a faulty grade.
No alternative grounds for vṛddha, further stem changes or inflection.
-/

namespace Panini.Whole.BasisGrade

open Certified Batch Derivation.Patronymic
open Grammar.Phonemes (readIAST slp)

inductive Line where
  | upagu | daksa
  deriving DecidableEq

def founder : Line → Founder
  | .upagu => .upagu
  | .daksa => .daksa

def inner (l : Line) := reference (founder l) .gotra

structure Input where
  line : Line
  family : B071.Family
  tone : B071.Tone := .neutral
  genitive : Bool := true
  halves : Nat

def Licensed (x : Input) := x.genitive = true ∧ eligible x.family x.tone .gotra

def origins (x : Input) :=
  (derive (founder x.line) x.family x.tone x.genitive).filter fun r => r.path.length == 1

theorem origins_iff (x : Input) (r : Reading) :
    r ∈ origins x ↔ Licensed x ∧ r = inner x.line := by
  have auth : (inner x.line).stem ∈
      (derive (founder x.line) x.family x.tone x.genitive).map Reading.stem ↔ Licensed x := by
    simp only [inner,spelling_iff,true_and,Licensed]
  rw [← auth,origins,derive_eq]
  cases x.genitive
  · simp
  simp only [if_true,List.mem_filter,List.mem_map,beq_iff_eq]
  have one (d : B071.Designation) :
      (reference (founder x.line) d).path.length = 1 ↔ d = .gotra := by
    cases x.line <;> cases d <;> decide
  constructor
  · rintro ⟨⟨d,h,rfl⟩,e⟩
    obtain rfl := (one d).mp e
    exact ⟨⟨_,⟨_,h,rfl⟩,rfl⟩,rfl⟩
  · rintro ⟨⟨_,⟨d,h,rfl⟩,e⟩,rfl⟩
    obtain rfl := (spelling_injective ..).mp e |>.2
    exact ⟨⟨_,h,rfl⟩,(one .gotra).mpr rfl⟩

/-- Only here the longest initial token is required. Upagu gives one au.
For Dakṣa the search must skip the consonant d. -/
def parse (r : Reading) := (readIAST r.stem).headD []

def measure (n : Nat) : List Technical.Phone → List Technical.Phone
  | [] => []
  | p :: ps => if Technical.ac p then {p with time := n} :: ps else p :: measure n ps

def tape (r : Reading) (n : Nat) := measure n ((parse r).map PlaceNames.timed)

/-- Never round an odd number of half-mātrās down to a whole duration. -/
def test (p : Technical.Phone) :=
  p.time % 2 == 0 &&
    Opening.grade .vrddhi ⟨p.sound,p.time / 2,p.tone,p.nasal,true⟩

-- connects: Panini.Certified.Opening | Panini.Certified.Technical | timed_iff | Check 1.1.1 on the earliest vowel of a half-mātrā recording, including fractional and protracted durations.
theorem timed_iff (w : List Technical.Phone) :
    Technical.starts test w = true ↔ Technical.gradeSpec w := by
  apply Technical.starts_iff
  intro p
  simp only [test,Bool.and_eq_true,beq_iff_eq,Opening.exactVr.iff_spec,Opening.vr]
  rw [← and_assoc]
  exact and_congr_left fun _ => by omega

def strong (r : Reading) (n : Nat) := Technical.starts test (tape r n)

theorem nucleus (l : Line) (n : Nat) :
    (tape (inner l) n).find? Technical.ac =
      some (Technical.phone (if l = .upagu then .au else .a) n) := by
  cases l <;> rfl

theorem measured (l : Line) (n : Nat) :
    strong (inner l) n = true ↔ n = 4 := by
  rw [strong,timed_iff,← Technical.exactVrddha.iff_spec,Technical.gradeRun,
    Technical.starts,nucleus]
  cases l <;> change ((n == 4) && true) = true ↔ n = 4 <;> simp

def next (r : Reading) : PlaceNames.Request :=
  { frame := {stem := slp (parse r),relation := .remaining .gen,role := .gen}
    reading := .derived ⟨(r.path.head?.map TradeDescent.spelling).getD "",true,false,.other⟩
    headStem := "CAtra" }

theorem ready (l : Line) : PlaceNames.Ready (next (inner l)) (parse (inner l)) := by
  rw [← PlaceNames.gate_iff]
  exact ⟨Grammar.Phonemes.slp_roundtrip _,by cases l <;> decide⟩

def continueWith (r : Reading) (n : Nat) : List String :=
  let v := strong r n
  if v then PlaceNames.select (next r) (parse r) v else []

def award : Line → String
  | .upagu => "cha"
  | .daksa => "aṇ"

-- connects: Panini.Certified.Opening | Panini.Whole.PlaceNames | priority | A verified strong nucleus reaches cha except where the recovered gotra iñ wins aṇ first.
theorem priority (l : Line) (n : Nat) (s : String) :
    s ∈ continueWith (inner l) n ↔ n = 4 ∧ s = award l := by
  have h := (ready l).2.1
  have narrow : PlaceNames.narrow (next (inner l)) (parse (inner l)) true =
      (if l = .daksa then ["aṇ"] else []) := by cases l <;> rfl
  by_cases dur : n = 4
  · rw [continueWith,(measured l n).mpr dur,if_pos rfl,PlaceNames.select_iff h]
    simp only [PlaceNames.Winner,← PlaceNames.narrow_iff h,narrow,dur,true_and]
    cases l <;> simp [award]
  · simp [continueWith,measured,dur]

/-- Structural family and phoneme searches followed by one bounded
regional selection. All single-layer readings have the same history. -/
def run (x : Input) : List (Reading × String) :=
  (origins x).flatMap fun r => (continueWith r x.halves).map (r,·)

def Domain (x : Input) := Licensed x ∧ x.halves = 4
def Allows (x : Input) (r : Reading) (s : String) :=
  Domain x ∧ r = inner x.line ∧ s = award x.line

-- connects: Panini.Derivation.Patronymic | Panini.Whole.PlaceNames | sound_complete | A generated single gotra layer supplies both the phones and the earlier prescription for the new śaiṣika competition.
theorem sound_complete (x : Input) (r : Reading) (s : String) :
    (r,s) ∈ run x ↔ Allows x r s := by
  simp only [run,List.mem_flatMap,origins_iff,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,_,h,rfl,rfl⟩
    have p := (priority _ _ _).mp h
    exact ⟨⟨a,p.1⟩,rfl,p.2⟩
  · rintro ⟨⟨a,d⟩,rfl,rfl⟩
    exact ⟨_,⟨a,rfl⟩,_,(priority _ _ _).mpr ⟨d,rfl⟩,rfl,rfl⟩

theorem progress (x : Input) : Domain x ↔ ∃ r s, Allows x r s :=
  ⟨fun h => ⟨_,_,h,rfl,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

def grammar : Pass Input Reading String := ⟨Domain,Allows,run,sound_complete,progress⟩

theorem bounded (x : Input) : (run x).length ≤ 1 := by
  have short : (origins x).length ≤ 1 := by
    rw [origins,derive_eq]
    split
    · have modes : B071.ordinary x.family = [] ∨ B071.ordinary x.family = [.gotra] ∨
          B071.ordinary x.family = [.yuvan] ∨ B071.ordinary x.family = [.gotra,.yuvan] := by
        unfold B071.ordinary
        split
        · exact .inl rfl
        split
        · exact .inr (.inl rfl)
        split
        · exact .inr (.inr (.inl rfl))
        split <;> decide
      unfold B071.address
      rcases modes with h|h|h|h <;> rw [h] <;> cases x.tone <;> cases x.line <;> decide
    · simp
  have bound (r : Reading) (hr : r ∈ origins x) : (continueWith r x.halves).length ≤ 1 := by
    rw [((origins_iff x r).mp hr).2,continueWith]
    split
    · rename_i h
      rw [h]
      cases x.line <;> decide
    · decide
  unfold run
  generalize origins x = rs at short bound ⊢
  match rs with
  | [] => simp
  | [r] => simpa using bound r List.mem_cons_self
  | _ :: _ :: _ => simp at short

private def sample (l : Line) (n : Nat) : Input :=
  {line := l,halves := n,family := {subject := ⟨60,true⟩,ancestors := [⟨30,true⟩,⟨0,false⟩]}}

theorem examples :
    run (sample .upagu 4) = [(⟨[.«aṇ»],"aupagava"⟩,"cha")] ∧
    run (sample .daksa 4) = [(⟨[.«iñ»],"dākṣi"⟩,"aṇ")] := by decide

theorem controls :
    run (sample .upagu 6) = [] ∧ run (sample .upagu 5) = [] ∧
    run (sample .daksa 2) = [] ∧
    run {sample .upagu 4 with genitive := false} = [] ∧
    grammar.outputs (sample .daksa 4) = ["aṇ"] := by decide

end Panini.Whole.BasisGrade
