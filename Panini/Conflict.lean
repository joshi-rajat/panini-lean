import Panini.Table

/-!
# Which priorities can two declension forms identify?

This fragment starts with an ordinary nominal stem ending in short a. Its
unchanged prefix is left implicit. We compare 7.1.9, 7.3.102 and 7.3.103
at the current step, with four possible case endings. Other rules, lexical
exceptions, Vedic alternatives and access to earlier states are out of scope.

Sources for the local rules and interpretations
* R. Rajpopat, *In Pāṇini We Trust*, printed pp. 50–51, 67–71 and 202.
  https://www.cam.ac.uk/system/files/rajpopat_phd_thesis_15_dec_2022.pdf#page=51
* The mantra example appears in the Cambridge account.
  https://www.cam.ac.uk/stories/solving-grammars-greatest-puzzle
* See also the traditional examples for 7.3.103, including the locative plural.
  https://akshara.ru/sutraani/7/3/103

The two target states are linguistic inputs to the inference. Lean checks
the consequences of those inputs and the rules below. We do not presuppose
that the text universally requires fixed priorities.
-/

namespace Panini.Conflict

inductive Vowel where
  | a | longA | e
  deriving DecidableEq, Repr

inductive Ending where
  | bhis | bhyas | bhyam | su | ais
  deriving DecidableEq, Repr

def Ending.initial : Ending → Sound
  | .bhis | .bhyas | .bhyam => .bh
  | .su => .s
  | .ais => .ai

def Ending.plural : Ending → Bool
  | .bhyam => false
  | _ => true

structure State where
  vowel : Vowel
  ending : Ending
  deriving DecidableEq, Repr

def start (u : Ending) : State := ⟨.a, u⟩

inductive Rule where
  | replace   -- 7.1.9    ato bhisa ais
  | lengthen  -- 7.3.102  supi ca
  | raise     -- 7.3.103  bahuvacane jhaly et
  deriving DecidableEq, Repr

open Rule

def rules := [replace, lengthen, raise]

/-- The two sound sets are decoded from the Śivasūtras. -/
def enabled (s : State) (r : Rule) : Bool :=
  s.vowel == .a && match r with
  | replace => s.ending == .bhis
  | lengthen => (decode .y 8).contains s.ending.initial   -- yaÑ
  | raise => s.ending.plural && (decode .jh 14).contains s.ending.initial  -- jhaL

def candidates (s : State) : List Rule := rules.filter (enabled s)

def effect (s : State) : Rule → State
  | replace => {s with ending := .ais}
  | lengthen => {s with vowel := .longA}
  | raise => {s with vowel := .e}

theorem bhis_candidates : candidates (start .bhis) = [replace, lengthen, raise] := by decide
theorem bhyas_candidates : candidates (start .bhyas) = [lengthen, raise] := by decide
theorem bhyam_candidates : candidates (start .bhyam) = [lengthen] := by decide
theorem su_candidates : candidates (start .su) = [raise] := by decide

/-- Any legal move disables all three rules. Thus each competing branch
is already terminal for this subsystem, regardless of priority. -/
theorem terminal_after_one (s : State) (r : Rule) :
    r ∈ candidates s → candidates (effect s r) = [] := by
  rcases s with ⟨v, u⟩
  cases v <;> cases u <;> cases r <;> decide

abbrev Priority := Rule → Nat

/-- Keep *all* highest-scoring outcomes. A tie does not silently pick a winner. -/
def outcomes (p : Priority) (s : State) : List State :=
  let rs := candidates s
  (rs.filter fun r => rs.all fun q => p q ≤ p r).map (effect s)

/-- The targets correspond to -aiḥ and -ebhyaḥ after regular phonology. -/
def Fits (p : Priority) : Prop :=
  outcomes p (start .bhis) = [⟨.a, .ais⟩] ∧
  outcomes p (start .bhyas) = [⟨.e, .bhyas⟩]

theorem bhis_iff (p : Priority) :
    outcomes p (start .bhis) = [⟨.a, .ais⟩] ↔
    p lengthen < p replace ∧ p raise < p replace := by
  simp only [outcomes, bhis_candidates, List.filter_cons, List.all_cons,
    List.all_nil, List.filter_nil, Bool.and_eq_true, decide_eq_true_eq, Nat.le_refl,
    true_and, and_true]
  repeat' split
  all_goals simp [start, effect] <;> omega

theorem bhyas_iff (p : Priority) :
    outcomes p (start .bhyas) = [⟨.e, .bhyas⟩] ↔ p lengthen < p raise := by
  simp only [outcomes, bhyas_candidates, List.filter_cons, List.all_cons,
    List.all_nil, List.filter_nil, Bool.and_eq_true, decide_eq_true_eq, Nat.le_refl,
    true_and, and_true]
  repeat' split
  all_goals simp [start, effect] <;> omega

/-- Even allowing ties, both unique targets force exactly this strict order.
Numerical scores themselves can vary. -/
theorem priority_iff (p : Priority) :
    Fits p ↔ p lengthen < p raise ∧ p raise < p replace := by
  rw [Fits, bhis_iff, bhyas_iff]
  omega

/-- Each of the two targets can be satisfied by a strict order failing
the other. The remaining two input endings give no further constraints. -/
theorem both_needed :
    (∃ p : Priority, outcomes p (start .bhis) = [⟨.a, .ais⟩] ∧ ¬ Fits p) ∧
    (∃ p : Priority, outcomes p (start .bhyas) = [⟨.e, .bhyas⟩] ∧ ¬ Fits p) := by
  constructor
  · refine ⟨(fun | replace => 3 | lengthen => 2 | raise => 1), ?_⟩
    rw [bhis_iff, priority_iff]
    decide
  · refine ⟨(fun | replace => 1 | lengthen => 2 | raise => 3), ?_⟩
    rw [bhyas_iff, priority_iff]
    decide

theorem controls (p : Priority) :
    outcomes p (start .bhyam) = [⟨.longA, .bhyam⟩] ∧
    outcomes p (start .su) = [⟨.e, .su⟩] := by
  simp only [outcomes, bhyam_candidates, su_candidates]
  simp [List.filter_cons, effect, start]

/-! ## Three policies

These are small, explicit models. In particular, raw textual order ignores
the traditional qualification that the competing rules be equally strong.
The scope test approximates the commentarial reasoning that a rule must
have some opportunity to apply. It compares only these four input endings.
-/

def serial : Priority
  | replace => 1
  | lengthen => 2
  | raise => 3

/-- Prefer the suffix operation. For the two stem operations, the plural
restriction breaks the tie at their shared initial bh. -/
def rightFirst (r : Rule) : Nat :=
  if r == replace then 2 else if r == raise then 1 else 0

def inputs : List Ending := [.bhis, .bhyas, .bhyam, .su]

def narrower (r q : Rule) : Bool :=
  (inputs.all fun u => !(enabled (start u) r) || enabled (start u) q) &&
  (inputs.any fun u => enabled (start u) q && !(enabled (start u) r))

theorem narrower_iff (r q : Rule) :
    narrower r q = true ↔ r = replace ∧ q ≠ replace := by
  cases r <;> cases q <;> decide

/-- Promote any strict exception in this sample and otherwise use serial order. -/
def scopeFirst (r : Rule) : Nat :=
  if rules.any (narrower r) then rules.length + 1 else serial r

theorem serial_fails : ¬ Fits serial := by rw [priority_iff]; decide
theorem right_fits : Fits rightFirst := by rw [priority_iff]; decide
theorem scope_fits : Fits scopeFirst := by rw [priority_iff]; decide

/-- Agreement on the two targets forces agreement on the entire subsystem. -/
theorem fitting_agree {p q : Priority} (hp : Fits p) (hq : Fits q) (s : State) :
    outcomes p s = outcomes q s := by
  rcases s with ⟨v, u⟩
  cases v <;> cases u
  · exact hp.1.trans hq.1.symm
  · exact hp.2.trans hq.2.symm
  · exact (controls p).1.trans (controls q).1.symm
  · exact (controls p).2.trans (controls q).2.symm
  all_goals rfl

theorem policies_indistinguishable (s : State) :
    outcomes rightFirst s = outcomes scopeFirst s :=
  fitting_agree right_fits scope_fits s

/-! ## Rendering at pause

This display collapses the relevant effects of 6.1.88, 8.2.66, 8.3.15
and 8.3.59. It is separate from the priority proof. The argument `base`
omits the final stem vowel. Unhandled combinations return none.
-/

def Vowel.text : Vowel → String
  | .a => "a"
  | .longA => "ā"
  | .e => "e"

def display (base : String) (s : State) : Option String :=
  let stem := base ++ s.vowel.text
  match s.ending with
  | .ais => if s.vowel == .e then none else some (base ++ "aiḥ")
  | .bhis => some (stem ++ "bhiḥ")
  | .bhyas => some (stem ++ "bhyaḥ")
  | .bhyam => some (stem ++ "bhyām")
  | .su => if s.vowel == .e then some (stem ++ "ṣu") else none

def forms (base : String) (p : Priority) (u : Ending) : List (Option String) :=
  (outcomes p (start u)).map (display base)

private theorem forms_singleton_iff {base word : String} {p : Priority} {u : Ending}
    {target : State} (unique : ∀ r ∈ candidates (start u),
      display base (effect (start u) r) = some word ↔ effect (start u) r = target) :
    forms base p u = [some word] ↔ outcomes p (start u) = [target] := by
  have only : ∀ s ∈ outcomes p (start u), display base s = some word ↔ s = target := by
    intro s hs
    unfold outcomes at hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact unique r (List.mem_filter.mp hr).1
  rw [forms, List.map_eq_singleton_iff]
  constructor
  · rintro ⟨s, hs, hw⟩
    have st := (only s (by simp [hs])).mp hw
    rw [hs, st]
  · intro ht
    exact ⟨target, ht, (only target (by simp [ht])).mpr rfl⟩

/-- In this fragment the two surface forms identify the target states
unambiguously, so observing those words suffices for the priority inference. -/
theorem mantra_priority_iff (p : Priority) :
    (forms "mantr" p .bhis = [some "mantraiḥ"] ∧
     forms "mantr" p .bhyas = [some "mantrebhyaḥ"]) ↔
      p lengthen < p raise ∧ p raise < p replace := by
  rw [← priority_iff, Fits]
  apply and_congr <;> apply forms_singleton_iff <;> intro r <;> cases r <;> decide

theorem mantra :
    forms "mantr" serial .bhis = [some "mantrebhiḥ"] ∧
    forms "mantr" rightFirst .bhis = [some "mantraiḥ"] ∧
    forms "mantr" scopeFirst .bhis = [some "mantraiḥ"] := by decide

theorem deva {p : Priority} (h : Fits p) :
    inputs.map (forms "dev" p) =
      [[some "devaiḥ"], [some "devebhyaḥ"], [some "devābhyām"], [some "deveṣu"]] := by
  simp only [inputs, List.map_cons, List.map_nil, forms, h.1, h.2, (controls p).1, (controls p).2]
  decide

/-! ## Why the starting stage matters

P. Scharf's objection on ajābhiḥ considers what would follow if bhis
were already available with the short-a base aja before the feminine ā
was formed. R. Rajpopat's reply requires a completed feminine stem ajā
before that affix can be processed. We isolate the two schedules below.
The long vowel represents the *result* of feminine stem formation, whose
own rules we abstract away. Which schedule is licensed remains external.

* https://www.sanskritlibrary.org/pub/scharf-ReviewOfRajpopat-InPaniniWeTrust.pdf#page=4
* https://list.indology.info/pipermail/indology/attachments/20230410/9738f590/attachment.pdf#page=1
-/

/-- Keep a terminal input unchanged. One legal step suffices otherwise,
by `terminal_after_one`. -/
def normalize (p : Priority) (s : State) : List State :=
  if (candidates s).isEmpty then [s] else outcomes p s

def feminine (u : Ending) : State := ⟨.longA, u⟩

theorem aja_timing {p : Priority} (h : Fits p) :
    (normalize p (start .bhis)).map (fun s => display "aj" (feminine s.ending)) =
      [some "ajaiḥ"] ∧
    (normalize p (feminine .bhis)).map (display "aj") = [some "ajābhiḥ"] := by
  have blocked : candidates (feminine .bhis) = [] := by decide
  simp only [normalize, blocked, bhis_candidates, h.1, List.isEmpty, if_true, Bool.false_eq_true,
    if_false]
  decide

end Panini.Conflict
