import Panini.Whole.Nominal

/-!
# Checking nominal decisions against the local RuleExact statements

Express the active candidates, every defeat, and the winning identity
directly in the vocabulary of the certified procedures. The independent
scope characterization of Boundary remains a separate test.
-/

namespace Panini.Whole.Evidence
open Conflict Conflict.Transfer Boundary Nominal
open Certified.EndingChanges (Ais exactAis)
open Certified.Designations (Room room_iff LaterLaw exactLater)
open Certified.VowelStrength (nominalSpec pluralSpec change exactNominal exactPlural)

def Candidate (b : String) (u : Slot) : Rule → Prop
  | .replace => ∃ e, Live.slot u.ending = some e ∧
      Ais ⟨b.data ++ ['a'],e,none,[],['E','s']⟩
  | .lengthen => nominalSpec {Live.boundary .a u.ending with proposed := change .aa}
  | .raise => pluralSpec {Live.boundary .a u.ending with proposed := change .e}

theorem candidate_iff (b : String) (u : Slot) (r : Rule) :
    r ∈ Live.liveChoices b.data (start u.ending) ↔ Candidate b u r := by
  have mem : r ∈ Conflict.rules := by cases r <;> decide
  rw [Live.liveChoices,List.mem_filter,and_iff_right mem]
  cases r with
  | replace =>
    simp only [Live.localTest,Live.suffixEdit,Candidate,start,Live.stemCode]
    cases Live.slot u.ending <;> simp [exactAis.iff_spec]
  | lengthen => exact exactNominal.iff_spec _
  | raise => exact exactPlural.iff_spec _

def Defeats (s : Bool) (u : Slot) (r q : Rule) :=
  let a := action s (start u.ending) q
  let b := action s (start u.ending) r
  (¬Room a b ∧ Room b a) ∨ LaterLaw (test s (start u.ending) r q)

theorem defeats_iff (s : Bool) (u : Slot) (r q : Rule) :
    displaced s (start u.ending) r q = true ↔ Defeats s u r q := by
  simp [displaced,strict,
    ← Bool.not_eq_true,room_iff,exactLater.iff_spec,Defeats]

def Selected (b : String) (s : Bool) (u : Slot) (r : Rule) :=
  Candidate b u r ∧ ∀ q, Candidate b u q → ¬Defeats s u r q

-- connects: Panini.Certified.Designations | Panini.Certified.EndingChanges | winner | The chosen rule satisfies its own specification and no active rule can defeat it under the two local conflict tests.
-- connects: Panini.Certified.VowelStrength | Panini.Whole.Boundary | winner | Compare both stem-edit permissions and the ending proposal with the independent scope calculation.
theorem winner (b : String) (s : Bool) (u : Slot) (r : Rule) :
    Wins u r ↔ Selected b s u r := by
  rw [← winner_iff b s]
  simp [winning,List.any_eq_true,← Bool.not_eq_true,candidate_iff,defeats_iff,Selected]

def Selection (b : String) (s : Bool) (a : Affixed) (r : Option Rule) :=
  match site a.cas a.num with
  | none => r = none
  | some u => ∃ q, r = some q ∧ Selected b s u q

theorem selection_iff (s : Bool) (a : Affixed) (r : Option Rule) :
    Decision a.cas a.num r ↔ Selection a.base s a r := by
  unfold Decision Selection
  cases site a.cas a.num <;> simp [winner a.base s]

def Supported (s : Bool) (x : Request) (h : History) (word : String) :=
  let a := h.2.1
  let tail := h.2.2.2.1
  Attached x h.1 a ∧ a.suffix = Batch.B063.sup a.cas a.num ∧
    Selection a.base s a h.2.2.1 ∧
    tail = (⟨a.base,underlying a.gender a.cas a.num⟩ : Tail) ∧
    Finished tail h.2.2.2.2 word

theorem full (s : Bool) (x : Request) (h : History) (word : String) :
    (h,word) ∈ (grammar s).run x ↔ Supported s x h word := by
  rw [sound_complete]
  simp only [Licenses,Resolved,Supported,selection_iff s,and_assoc]


open Certified.ConsonantChoice
open Certified.Pause (ruRun visargaRun pausal_iff)

def dental (xs out : List Char) (z : Sound) :=
  finalVoiced {x := .t,out := .d} && pause {x := .d,out := z} &&
    decide (out = xs ++ [Batch.B175.code z])

theorem dental_iff (xs out : List Char) (z : Sound) :
    dental xs out z = true ↔
    (z = .d ∨ z = .t) ∧ out = xs ++ [Batch.B175.code z] := by
  simp [dental,exactFinalVoiced.iff_spec,exactPause.iff_spec,FinalVoicedSpec,
    PauseSpec,Voice,Car]

def edge (x y : String) : Bool :=
  match x.data.reverse with
  | 's'::rs =>
    let mid := (rs.reverse,Batch.B191.Phone.ru)
    ruRun ⟨rs.reverse,'s',true,mid⟩ && visargaRun ⟨mid.1,mid.2,.pause,y.data⟩
  | 't'::rs => dental rs.reverse y.data .t || dental rs.reverse y.data .d
  | _ => x == y

theorem edge_iff (x y : String) : edge x y = true ↔ AtPause x y := by
  unfold edge AtPause
  split
  · rw [Bool.and_eq_true]
    rename_i rs he
    rw [he]
    exact (pausal_iff rs.reverse (rs.reverse,.ru) y.data).trans (and_iff_right rfl)
  · rename_i rs he
    simp [he,dental_iff,Batch.B175.code]
  · rename_i ns nt
    rw [beq_iff_eq,eq_comm]
    split
    · rename_i rs he
      exact (ns _ he).elim
    · rename_i rs he
      exact (nt _ he).elim
    · rfl

def approve (s : Bool) (a : Affixed) (r : Option Rule) : Bool :=
  match site a.cas a.num,r with
  | none,none => true
  | some u,some q =>
    let startAt := start u.ending
    let live := Live.localTest a.base.data startAt
    live q && !(Conflict.rules.any fun p => live p && displaced s startAt q p)
  | _,_ => false

theorem approve_iff (s : Bool) (a : Affixed) (r : Option Rule) :
    approve s a r = true ↔ Selection a.base s a r := by
  have valid (u : Slot) (p : Rule) :
      Live.localTest a.base.data (start u.ending) p = true ↔ Candidate a.base u p := by
    rw [← candidate_iff,Live.liveChoices,List.mem_filter,and_iff_right]
    cases p <;> decide
  have mem (p : Rule) : p ∈ Conflict.rules := by cases p <;> decide
  unfold approve Selection
  cases site a.cas a.num <;> cases r <;>
    simp [Selected,valid,← Bool.not_eq_true,List.any_eq_true,mem,defeats_iff]

/-- Local verification of a submitted history. No enumeration of
derivations or surface alternatives is needed. -/
def replay (s : Bool) (x : Request) (h : History) (w : String) :=
  let a := h.2.1
  let tail := h.2.2.2.1
  let f := h.2.2.2.2
  (produce x == some (h.1,a)) && (a.suffix == Batch.B063.sup a.cas a.num) &&
    approve s a h.2.2.1 &&
    (tail == (⟨a.base,underlying a.gender a.cas a.num⟩ : Tail)) &&
    edge tail.text f.1 && (f.2 == scan tail.base) &&
    (w == tail.base ++ writes f.2 f.1)

theorem replay_iff (s : Bool) (x : Request) (h : History) (w : String) :
    replay s x h w = true ↔ Supported s x h w := by
  have attach (i : Fin 21) (a : Affixed) : produce x = some (i,a) ↔ Attached x i a := by
    rw [← attached_iff,Option.mem_toList,Option.mem_def]
  simp only [replay,Supported,Finished,Bool.and_eq_true,beq_iff_eq,approve_iff,
    edge_iff,attach,← scan_iff,← Bool.eq_iff_iff,and_assoc]

-- connects: Panini.Certified.ConsonantChoice | Panini.Whole.Nominal | validates | Local validation of any proposed history accepts exactly the complete histories, including both voiced and voiceless pause alternatives.
theorem validates (s : Bool) (x : Request) (h : History) (w : String) :
    replay s x h w = true ↔ (h,w) ∈ (grammar s).run x := by
  rw [replay_iff,full]

theorem agrees (s : Bool) (x : Request) (h : History) (w : String) :
    replay s x h w = Nominal.check x h w := by
  rw [Bool.eq_iff_iff,validates,sound_complete,check_iff]

end Panini.Whole.Evidence
