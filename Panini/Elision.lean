import Panini.Table

/-!
# Visibility after substitution and elision (Aṣṭādhyāyī 1.1.56–63)

The input is a *local* substitution or a single suffix position in a
derivation. A prescribing rule has already chosen its source, result and
cause. We compute what later operations can observe. `Sound` has the
inventory of `Panini.Table`, so quantity and accent are not represented.
The caller classifies an operation by its grammatical dependency.

The interpretation follows the Kāśikāvṛtti and S. C. Vasu's commentary.
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.56/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.57/
* https://sanskritdictionary.com/panini/1-1-58
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.59/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.60/
* https://sanskritdictionary.com/panini/1-1-61
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.62/
* https://sanskritdictionary.com/panini/1-1-63
-/

namespace Panini.Elision

-- coverage: 1.1.56 | inheritance | Grammatical property tests versus ordinary sound tests at one substitution.
-- coverage: 1.1.57 | preceding_iff | Original vowel for a preceding target under a following cause, excluding 1.1.58.
-- coverage: 1.1.58 | exceptions | Nine named operation classes and the varac context, subject to 1.1.59.
-- coverage: 1.1.59 | reduplication_iff | Restore a vowel in the copy input only for a vowel-initial reduplication trigger.
-- coverage: 1.1.60 | isLopa_iff | Nonappearance at a position with a nonempty source.
-- coverage: 1.1.61 | lumat_iff | Retain the particular named prescription for a whole suffix.
-- coverage: 1.1.62 | process_plain | Preserve suffix-conditioned effects after ordinary loss.
-- coverage: 1.1.63 | process_lumat | Omit base effects for luk, ślu and lup while retaining other effects.

variable {α β : Type}

/-- A nonempty expression, with the first sound directly accessible. -/
structure Form where
  first : Sound
  rest : List Sound
  deriving DecidableEq, Repr

def Form.sounds (f : Form) : List Sound := f.first :: f.rest

def Form.startsWithVowel (f : Form) : Bool := f.first ∈ decode .a 4

def Form.singleVowel (f : Form) : Bool := f.rest.isEmpty && f.startsWithVowel

/-- The label can encode a whole bundle of grammatical features. -/
structure Term (α : Type) where
  label : α
  form : Form
  deriving DecidableEq, Repr

/-- 1.1.60 अदर्शनं लोपः. A silent result requires a source in this
position to count as lopa. An unfilled position has no such source. -/
def isLopa (source : Option Form) (result : List Sound) : Bool :=
  source.isSome && result.isEmpty

theorem isLopa_iff (source : Option Form) (result : List Sound) :
    isLopa source result = true ↔ (∃ f, source = some f) ∧ result = [] := by
  cases source <;> simp [isLopa]

/-! ## Whole suffixes

1.1.61 प्रत्ययस्य लुक्श्लुलुपः. A special name comes from the
prescription of the elision. All three remove the whole suffix. The data
type retains which prescription was used, even where the effects agree.
Deletion of an individual sound in a suffix is outside this interface.
-/

inductive Lumat where
  | luk | shlu | lup
  deriving DecidableEq, Repr

inductive Loss where
  | plain
  | named (kind : Lumat)
  deriving DecidableEq, Repr

inductive Slot (α : Type) where
  | vacant
  | overt (suffix : Term α)
  | elided (how : Loss) (suffix : Term α)
  deriving DecidableEq, Repr

def Slot.original : Slot α → Option (Term α)
  | .vacant => none
  | .overt s | .elided _ s => some s

def Slot.surface : Slot α → List Sound
  | .overt s => s.form.sounds
  | _ => []

def Slot.lumat : Slot α → Option Lumat
  | .elided (.named k) _ => some k
  | _ => none

theorem suffix_lopa_iff (x : Slot α) :
    isLopa (x.original.map Term.form) x.surface = true ↔
      ∃ how s, x = .elided how s := by
  cases x <;> simp [isLopa, Slot.original, Slot.surface, Form.sounds]

theorem lumat_iff (x : Slot α) (k : Lumat) :
    x.lumat = some k ↔ ∃ s, x = .elided (.named k) s := by
  cases x with
  | elided how s => cases how <;> simp [Slot.lumat]
  | _ => simp [Slot.lumat]

/-- Aṅgakārya on the base versus other suffix-conditioned effects,
including the designation of the whole expression as a pada. -/
inductive Scope where
  | anga | other
  deriving DecidableEq, Repr

/-- 1.1.62 प्रत्ययलोपे प्रत्ययलक्षणम् and 1.1.63 न लुमताङ्गस्य.
Only a test that relies on the suffix *as a suffix* consults this label.
A purely phonetic test such as vowel contact uses `Slot.surface`. -/
def Slot.condition (x : Slot α) (scope : Scope) : Option α :=
  if scope = .anga ∧ x.lumat.isSome then none else x.original.map Term.label

theorem condition_iff (x : Slot α) (scope : Scope) (a : α) :
    x.condition scope = some a ↔
      (∃ s, x.original = some s ∧ s.label = a) ∧
      (scope = .other ∨ x.lumat = none) := by
  cases scope <;> cases h : x.lumat <;> simp [Slot.condition, h]

/-- Suffix identity alone can license a transformation. Further checks
on the evolving state, such as inspecting the stem, belong to `action`. -/
structure Effect (α β : Type) where
  scope : Scope
  accepts : α → Bool
  action : β → β

def Effect.run (r : Effect α β) (x : Slot α) (state : β) : β :=
  if (x.condition r.scope).any r.accepts then r.action state else state

def process (x : Slot α) (rules : List (Effect α β)) (state : β) : β :=
  rules.foldl (fun current rule => rule.run x current) state

/-- Ordinary lopa preserves any ordered sequence of suffix-conditioned
effects, even when later effects depend on earlier changes to the state. -/
theorem process_plain (s : Term α) (rules : List (Effect α β)) (state : β) :
    process (.elided .plain s) rules state = process (.overt s) rules state := by
  simp [process, Effect.run, Slot.condition, Slot.original, Slot.lumat]

/-- For a named loss, filter out the aṅga operations from the original
sequence. No commutativity or idempotence of actions is required. -/
theorem process_lumat (s : Term α) (k : Lumat) (rules : List (Effect α β)) (state : β) :
    process (.elided (.named k) s) rules state =
      process (.overt s) (rules.filter (fun r => r.scope == .other)) state := by
  induction rules generalizing state with
  | nil => rfl
  | cons r rs ih =>
    simp only [process, List.foldl_cons, List.filter_cons] at ih ⊢
    rw [ih]
    cases h : r.scope <;>
      simp [Effect.run, Slot.condition, Slot.original, Slot.lumat, h]

/-- No evaluator of the visible sounds alone can recover a nontrivial
aṅga effect. Witness two distinct histories of the very same suffix. -/
theorem no_surface_evaluator (s : Term α) (r : Effect α β) (state : β)
    (base : r.scope = .anga) (matchesLabel : r.accepts s.label = true)
    (changes : r.action state ≠ state) :
    ¬ ∃ f : List Sound → β, ∀ x : Slot α, f x.surface = r.run x state := by
  rintro ⟨f, hf⟩
  have plain := hf (.elided .plain s)
  have luk := hf (.elided (.named .luk) s)
  simp [Slot.surface, Effect.run, Slot.condition, Slot.lumat, Slot.original,
    base, matchesLabel] at plain luk
  exact changes (plain.symm.trans luk)

/-- Two silent histories agree on every sequence of these effects exactly
when their labels agree and they are either both plain or both named.
Two single-rule experiments suffice for the forward direction. A different
kind of rule could still ask for the particular name via `Slot.lumat`. -/
theorem same_effects_iff [DecidableEq α] (s t : Term α) (h k : Loss) :
    (∀ (γ : Type) (rules : List (Effect α γ)) (state : γ),
      process (.elided h s) rules state = process (.elided k t) rules state) ↔
    s.label = t.label ∧ (h = .plain ↔ k = .plain) := by
  constructor
  · intro agree
    have labels := agree Bool [⟨.other, fun a => decide (a = t.label), fun _ => true⟩] false
    have base := agree Bool [⟨.anga, fun _ => true, fun _ => true⟩] false
    cases h <;> cases k <;>
      simp [process, Effect.run, Slot.condition, Slot.original, Slot.lumat] at labels base ⊢ <;>
      exact labels
  · rintro ⟨labels, mode⟩ γ rules state
    cases h <;> cases k <;>
      simp [process, Effect.run, Slot.condition, Slot.original, Slot.lumat, labels] at mode ⊢

/-! ## Substitutions at a single locus

This interface answers tests of inherited properties and local sound
conditions. For an operation conditioned by an entire elided suffix the
specialized interface above applies. We consider a single substitution
and its direct cause, leaving chains of substitutions and precedence
among prescribing rules out of scope.
-/

/-- What prompted the substitution? In the last case the following affix
also triggers reduplication. The varac case isolates वरे in 1.1.58. -/
inductive Cause where
  | independent
  | following
  | varac
  | reduplicating (affix : Form)
  deriving DecidableEq, Repr

/-- The other nine exceptions in 1.1.58. Here `doubling` refers to
phonetic doubling. The reduplicative copy is queried separately below. -/
inductive Special where
  | padaEnd | doubling | yLopa | accent | savarna | anusvara | lengthening | jash | car
  deriving DecidableEq, Repr

/-- Use `copy` for reduplication and `special` for the remaining named
exceptions. Classify other operations by the position of their target. -/
inductive Alvidhi where
  | preceding
  | elsewhere
  | special (operation : Special)
  | copy
  deriving DecidableEq, Repr

structure Substitution (α : Type) where
  source : Term α
  result : List Sound
  cause : Cause
  deriving DecidableEq, Repr

/-- 1.1.57–59. In the Kāśikā reading of 1.1.59 the original vowel
is available during reduplication. The actual result stays unchanged. -/
def Cause.permits : Cause → Alvidhi → Bool
  | .following, .preceding | .reduplicating _, .preceding => true
  | .reduplicating f, .copy => f.startsWithVowel
  | _, _ => false

def Substitution.view (x : Substitution α) (q : Alvidhi) : List Sound :=
  if x.source.form.singleVowel && x.cause.permits q then x.source.form.sounds else x.result

/-- 1.1.56 स्थानिवदादेशोऽनल्विधौ. The two types of probe separate
an inherited grammatical property from a condition on individual sounds. -/
inductive Probe (α : Type) where
  | grammatical (test : α → Bool)
  | phonetic (purpose : Alvidhi) (test : List Sound → Bool)

def Substitution.answers (x : Substitution α) : Probe α → Bool
  | .grammatical test => test x.source.label
  | .phonetic purpose test => test (x.view purpose)

theorem inheritance (x : Substitution α) (property : α → Bool) (sounds : List Sound → Bool) :
    x.answers (.grammatical property) = property x.source.label ∧
    x.answers (.phonetic .elsewhere sounds) = sounds x.result := by
  cases h : x.cause <;> simp [Substitution.answers, Substitution.view, h, Cause.permits]

/-- Requiring a distinguishable output makes equality of views informative.
The operation here is outside the named classes of 1.1.58. -/
theorem preceding_iff (x : Substitution α) (changed : x.result ≠ x.source.form.sounds) :
    x.view .preceding = x.source.form.sounds ↔
      (x.source.form.rest = [] ∧ x.source.form.first ∈ decode .a 4) ∧
        (x.cause = .following ∨ ∃ f, x.cause = .reduplicating f) := by
  cases h : x.cause <;>
    simp [Substitution.view, Cause.permits, h, Form.singleVowel, Form.startsWithVowel, changed]

theorem exceptions (x : Substitution α) :
    (x.cause = .varac → ∀ q, x.view q = x.result) ∧
    (∀ op, x.view (.special op) = x.result) ∧
    ((∀ f, x.cause ≠ .reduplicating f) → x.view .copy = x.result) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h q
    cases q <;> simp [Substitution.view, h, Cause.permits]
  · intro op
    cases h : x.cause <;> simp [Substitution.view, h, Cause.permits]
  · intro h
    cases hc : x.cause <;> simp_all [Substitution.view, Cause.permits]

theorem reduplication_iff (x : Substitution α) (changed : x.result ≠ x.source.form.sounds) :
    x.view .copy = x.source.form.sounds ↔
      (x.source.form.rest = [] ∧ x.source.form.first ∈ decode .a 4) ∧
        ∃ f, x.cause = .reduplicating f ∧ f.first ∈ decode .a 4 := by
  cases h : x.cause <;>
    simp [Substitution.view, Cause.permits, h, Form.singleVowel, Form.startsWithVowel, changed,
      and_assoc]

/-! ## Checks against the commentaries

Each example isolates the indicated step. Earlier substitutions and the
classification of the suffixes are supplied. The two sample effects below
illustrate the distinction in 1.1.62–63 within this tiny nominal domain.
For kati see also the Siddhāntakaumudī on 7.1.22 at
https://akshara.ru/sutraani/7/1/22 and the Bālamanoramā on 1.1.63.
-/

namespace Examples

inductive Ending where
  | su | jas
  deriving DecidableEq, Repr

def su : Term Ending := ⟨.su, ⟨.s, []⟩⟩
def jas : Term Ending := ⟨.jas, ⟨.a, [.s]⟩⟩

structure Nominal where
  stem : List Sound
  pada : Bool
  deriving DecidableEq, Repr

/-- Both endings are members of suP. The designation belongs to the whole. -/
def designate : Effect Ending Nominal :=
  ⟨.other, fun _ => true, fun w => { w with pada := true }⟩

/-- The i → e instance of guṇa before jas, an operation on the base. -/
def grade : Effect Ending Nominal :=
  ⟨.anga, fun e => e == .jas, fun w =>
    if w.stem.getLast? = some .i then { w with stem := w.stem.dropLast ++ [.e] } else w⟩

def agnicit : List Sound := [.a, .g, .n, .i, .c, .i, .t]
def kati : List Sound := [.k, .a, .t, .i]

/-- Ordinary loss of su in agnicit leaves the pada designation available. -/
theorem agnicit_pada :
    process (.elided .plain su) [designate] ⟨agnicit, false⟩ = ⟨agnicit, true⟩ ∧
    process .vacant [designate] ⟨agnicit, false⟩ = ⟨agnicit, false⟩ := by decide

/-- In kati the prescribed luk of jas blocks guṇa while allowing pada.
Substituting plain lopa in the second computation is a counterfactual. -/
theorem kati_luk :
    process (.elided (.named .luk) jas) [grade, designate] ⟨kati, false⟩ = ⟨kati, true⟩ ∧
    process (.elided .plain jas) [grade, designate] ⟨kati, false⟩ =
      ⟨[.k, .a, .t, .e], true⟩ := by decide

/-- The phonetic trigger vanishes even for ordinary lopa. -/
theorem no_contact :
    (Slot.overt jas).surface.head? = some .a ∧
    (Slot.elided .plain jas).surface.head? = none ∧
    (Slot.elided .plain jas).condition .anga = some .jas := by decide

/-- The substitute ka for kim inherits the aṅga property, while the
ordinary test for a final m now fails. See the Tattvabodhinī on 1.1.56,
https://sanskritdictionary.com/panini/1-1-56. -/
theorem kim_ka :
    let x : Substitution Bool := ⟨⟨true, ⟨.k, [.i, .m]⟩⟩, [.k, .a], .following⟩
    x.answers (.grammatical id) = true ∧
      x.answers (.phonetic .elsewhere (fun l => l.getLast? == some .m)) = false := by decide

/-- The lost u in paṭu before ṇic still makes ṭ the penultimate for
the operation on preceding material. The visible paṭ alone would give a. -/
theorem patu :
    let x : Substitution Unit := ⟨⟨(), ⟨.u, []⟩⟩, [], .following⟩
    let left : List Sound := [.p, .a, .«ṭ»]
    isLopa (some x.source.form) x.result = true ∧
      (left ++ x.view .preceding).dropLast.getLast? = some .«ṭ» ∧
      (left ++ x.result).dropLast.getLast? = some .a := by decide

/-- In dadhi + atra the substitution i → y is visible for doubling dh. -/
theorem dadhi_atra :
    let x : Substitution Unit := ⟨⟨(), ⟨.i, []⟩⟩, [.y], .following⟩
    x.view (.special .doubling) = [.y] := by decide

/-- han + atus after loss of a. The copy input contains a, while the
base itself still has the zero replacement. Subsequent changes to h
and the reduplicative syllable are outside this computation. -/
theorem han_atus :
    let x : Substitution Unit :=
      ⟨⟨(), ⟨.a, []⟩⟩, [], .reduplicating ⟨.a, [.t, .u, .s]⟩⟩
    [.h] ++ x.view .copy ++ [.n] = [.h, .a, .n] ∧
      [.h] ++ x.result ++ [.n] = [.h, .n] := by decide

end Examples
end Panini.Elision
