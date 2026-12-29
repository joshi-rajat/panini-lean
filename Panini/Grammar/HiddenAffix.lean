import Panini.Elision
import Panini.Batch.B003
import Panini.Batch.B030
import Panini.Batch.B031
import Panini.Batch.B123
import Panini.Batch.B126
import Panini.Batch.B170

/-!
# What must survive a silent affix?

Each operation below has an already analysed input. We record the
prescription that removed an affix, then apply operations that consume
that record. The outputs are intermediate forms. No lexical selection,
ordering of unrelated changes, accent or final sandhi is inferred.

The distinction between an operation on the base and a designation of
the whole follows the Kāśikā on 1.1.62–63. The examples there include
gargāḥ and juhutaḥ. A rule expressly conditioned by ślu can still apply.
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.62/
* https://sanskritdictionary.com/panini/1-1-63
* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.10/
-/

namespace Panini.Grammar.HiddenAffix

open Panini.Batch Panini.Elision

/-! ## Ordinary non-vocative, non-neuter -an before su, jas or śas

The two decisions concern a single boundary. An internal suP has luk
under 2.4.71, assuming no aluk exception. At an independent boundary
we test 6.1.68 after the final n. We then inspect just the lengthening
of 6.4.8, before any loss of n or other weak-stem operations. The input
excludes special stems and already supplies the grammatical case.
* https://avg-sanskrit.org/sutras/6-1-68.html
* https://brijs.github.io/ashtadhyayi-explorer/sutra/2.4.71/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.4.8/
-/

inductive Sup where
  | su | jas | shas
  deriving DecidableEq, Repr

def Sup.affix : Sup → B031.NominalAffix
  | .su => .sup .nom .sg
  | .jas => .sup .nom .pl
  | .shas => .sup .acc .pl

/-- Keep the script as grammatical label even when the audible forms
of jas and śas agree. The forms here are after it deletion. -/
def Sup.term : Sup → Term B003.Script
  | .su => ⟨[.sound "s", .it "u"], ⟨.s, []⟩⟩
  | .jas => ⟨B003.jas, ⟨.a, [.s]⟩⟩
  | .shas => ⟨B003.shas, ⟨.a, [.s]⟩⟩

def nominal (site : B031.Site) (k : Sup) : Slot B003.Script :=
  if B031.internal site k.affix = .luk then .elided (.named .luk) k.term
  else
    let tag := if k = .su then B126.Ending.su else .other
    let ps := k.term.form.sounds.map B126.Phone.p
    if (B126.endingResidue (.p .n) .neither tag ps).isEmpty then .elided .plain k.term
    else .overt k.term

/-- The base operation may inspect the original script only if its
licence survives. The default keeps the original short a. -/
def lengthStage (pre : B003.Form) (x : Slot B003.Script) : B003.Form :=
  ((x.condition .anga).map (B003.anStem pre)).getD (pre ++ ["a", "n"])

-- coverage: 2.4.71 | sup_history | Internal su, jas and śas have luk before the independent-ending test, excluding aluk.
-- coverage: 6.1.68 | sup_history | Of three endings after independent final n only the surviving s of su is fully elided.
-- coverage: 1.1.60 | sup_history | Nonappearance of a previously present ending holds precisely at internal sites or before su in this domain.
-- connects: Panini.Batch.B031 | Panini.Batch.B126 | sup_history | Separate internal luk from consonant-conditioned ordinary loss at the same n-final boundary.
-- connects: Panini.Batch.B031 | Panini.Elision | sup_history | Internal sup is retained as a grammatical label even though the named loss blocks aṅga access.
theorem sup_history (site : B031.Site) (k : Sup) :
    let x := nominal site k
    x.condition .other = some k.term.label ∧
    (x.lumat = some .luk ↔ site ≠ .independent) ∧
    (x = .elided .plain k.term ↔ site = .independent ∧ k = .su) ∧
    (isLopa (x.original.map Term.form) x.surface = true ↔
      site ≠ .independent ∨ k = .su) := by
  cases site <;> cases k <;> decide

-- coverage: 1.1.43 | length_iff | In ordinary non-neuter inflection the su and jas scripts are strong, unlike śas.
-- coverage: 1.1.62 | length_iff | Plain deletion of su after n preserves the licence to lengthen the penult.
-- coverage: 6.4.8 | length_iff | Lengthen the a of ordinary non-vocative -an exactly in the independent strong branches.
-- connects: Panini.Batch.B003 | Panini.Elision | length_iff | Only the surviving aṅga licence is passed to the an-stem lengthening operation.
theorem length_iff (pre : B003.Form) (site : B031.Site) (k : Sup) :
    lengthStage pre (nominal site k) =
      pre ++ [if site = .independent ∧ k ≠ .shas then "ā" else "a", "n"] := by
  cases site <;> cases k <;> rfl

/-- Even a procedure supplied with the original ending's identity in
addition to its rendering cannot distinguish these two losses of su. -/
theorem no_length_from_identity (pre : B003.Form) :
    ¬ ∃ f : B003.Script → List Sound → B003.Form, ∀ site k,
      f k.term.label (nominal site k).surface = lengthStage pre (nominal site k) := by
  rintro ⟨f, hf⟩
  have plain : f Sup.su.term.label [] = pre ++ ["ā", "n"] := hf .independent .su
  have luk : f Sup.su.term.label [] = pre ++ ["a", "n"] := hf .inPratipadika .su
  have bad := List.append_cancel_left (plain.symm.trans luk)
  exact (by decide : (["ā", "n"] : B003.Form) ≠ ["a", "n"]) bad

/-- The converse control. Even retaining the kind of loss is insufficient
if the two overt endings are reduced to their shared spelling. -/
theorem same_as (pre : B003.Form) :
    let a := nominal .independent .jas
    let b := nominal .independent .shas
    a.surface = b.surface ∧ a.lumat = b.lumat ∧ lengthStage pre a ≠ lengthStage pre b := by
  refine ⟨rfl, rfl, ?_⟩
  exact fun h => (by decide : (["ā", "n"] : B003.Form) ≠ ["a", "n"])
    (List.append_cancel_left (as := pre) h)

/-- The same formal input rājan + su at two different sites. These are
local penult computations, before n-lopa. No compound is generated. -/
theorem rajan_boundaries :
    let free := nominal .independent .su
    let internal := nominal .inPratipadika .su
    free.surface = [] ∧ internal.surface = [] ∧
    free.condition .other = internal.condition .other ∧
    lengthStage ["r", "ā", "j"] free = ["r", "ā", "j", "ā", "n"] ∧
    lengthStage ["r", "ā", "j"] internal = ["r", "ā", "j", "a", "n"] := by decide

/-! ## Gotra luk versus initial vṛddhi

We take yañ or añ as already supplied. First compute the general 2.4.64
candidate, then check 2.4.67 at an isolated member. The three overlapping
añ examples have an independent exception test in B031. No coordinated
pair, further blocking affix, special base or intervening pada boundary
is present. Counts are given as in B030. A failed plurality test only
withholds luk and does not establish any other aspect of well-formedness.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.64.htm
* https://sanskritvidya.com/panini/2/4/67
* https://brijs.github.io/ashtadhyayi-explorer/sutra/7.2.117/
-/

inductive Family where
  | garga | bida | harita | gopavana | shigru
  deriving DecidableEq, Repr

def Family.name : Family → String
  | .garga => "garga"
  | .bida => "bida"
  | .harita => "harita"
  | .gopavana => "gopavana"
  | .shigru => "śigru"

/-- B170 uses SLP1. Here only ś needs transliteration. -/
def Family.base (g : Family) : B170.Sounds :=
  if g = .shigru then "Sigru".toList else g.name.toList

def Family.term : Family → Term B030.Taddhita
  | .garga => ⟨.yaJ, ⟨.y, [.a]⟩⟩
  | _ => ⟨.aJ, ⟨.a, []⟩⟩

def Family.overlap : Family → Option B031.Founder
  | .harita => some .harita
  | .gopavana => some .gopavana
  | .shigru => some .shigru
  | _ => none

/-- The lexical exception is consulted on the candidate plural branch. -/
def Family.permits (g : Family) : Bool :=
  match g.overlap with
  | none => true
  | some f => .luk ∈ B031.gotraActions f .pl false

def gotra (g : Family) (u : B030.Use) : Slot B030.Taddhita :=
  let remaining := B030.plural g.name .other .gotra g.term.label u []
  if remaining = [] ∧ g.permits then .elided (.named .luk) g.term else .overt g.term

-- coverage: 2.4.64 | gotra_luk_iff | Gotra yañ and añ in this five-base sample require the nonfeminine plurality of the descendants themselves.
-- coverage: 2.4.67 | gotra_luk_iff | Gopavana and Śigru block the general plural loss of añ while Harita permits it.
-- connects: Panini.Batch.B030 | Panini.Batch.B031 | gotra_luk_iff | A positive plural deletion candidate is subject to the narrower lexical decision on the overlapping founders.
-- connects: Panini.Batch.B030 | Panini.Elision | gotra_luk_iff | The resolved plural deletion decision is stored as a named luk.
theorem gotra_luk_iff (g : Family) (u : B030.Use) :
    (gotra g u).lumat = some .luk ↔
      (3 ≤ u.count ∧ u.bearer = .stem ∧ u.gender ≠ .feminine) ∧
        g ≠ .gopavana ∧ g ≠ .shigru := by
  have suffix : g.term.label = .yaJ ∨ g.term.label = .aJ := by cases g <;> decide
  have candidate := B030.markedPlural g.name .other g.term.label suffix u []
  have permission : g.permits = true ↔ g ≠ .gopavana ∧ g ≠ .shigru := by cases g <;> decide
  rw [← candidate, ← permission]
  unfold gotra
  dsimp only
  split <;> simp_all [Slot.lumat]

/-- Both selected taddhitas carry ñ. The effect depends on the suffix
and targets the base, so its licence is checked at scope `anga`. -/
def initialGrade : Effect B030.Taddhita B170.Sounds :=
  ⟨.anga, fun t => decide (t = .yaJ ∨ t = .aJ), B170.strengthen (.taddhita .nyit false)⟩

def gradeStage (g : Family) (u : B030.Use) : B170.Sounds :=
  initialGrade.run (gotra g u) g.base

-- coverage: 1.1.63 | grade_iff | Named loss suppresses the aṅga effect of the ñ-marked gotra suffix while preserving its identity.
-- coverage: 7.2.117 | grade_iff | In the five ordinary bases the initial vṛddhi outcome really changes the source exactly when the suffix survives.
-- connects: Panini.Batch.B170 | Panini.Elision | grade_iff | Apply the initial grade transformation through the retained aṅga licence.
-- connects: Panini.Batch.B030 | Panini.Batch.B170 | grade_iff | The corrected plural decision determines whether initial grade actually changes the SLP1 base.
theorem grade_iff (g : Family) (u : B030.Use) :
    (gotra g u).condition .other = some g.term.label ∧
    (gradeStage g u = g.base ↔
      (3 ≤ u.count ∧ u.bearer = .stem ∧ u.gender ≠ .feminine) ∧
        g ≠ .gopavana ∧ g ≠ .shigru) := by
  rw [← gotra_luk_iff, gradeStage]
  have changes : B170.strengthen (.taddhita .nyit false) g.base ≠ g.base := by
    cases g <;> decide
  have suffix : g.term.label = .yaJ ∨ g.term.label = .aJ := by cases g <;> decide
  unfold gotra
  dsimp only
  split <;> simp [Effect.run, initialGrade, Slot.condition, Slot.lumat, Slot.original,
    suffix, changes]

theorem graded_controls :
    let u : B030.Use := ⟨3, .stem, .masculine⟩
    gradeStage .garga u = "garga".toList ∧
    gradeStage .garga {u with count := 2} = "gArga".toList ∧
    gradeStage .bida u = "bida".toList ∧
    gradeStage .harita u = "harita".toList ∧
    gradeStage .gopavana u = "gOpavana".toList ∧
    gradeStage .shigru u = "SEgru".toList := by decide

/-! ## A different use of the name ślu

The preceding effects look for the identity of a suffix. The trigger
of 6.1.10 explicitly looks for a particular type of loss. The caller
supplies the root at the copying stage, with no other trigger active.
The intermediate copy precedes reduction of the abhyāsa. We follow the
ordinary copying branch of B123, excluding optional omission.
-/

variable {α : Type}

def copying (x : Slot α) (s : B123.Stage) : B123.Stage :=
  B123.advance (if x.lumat = some .shlu then .shlu else .ordinary) s

-- coverage: 6.1.10 | nucleus_count | Ślu creates exactly one additional nucleus on a fresh eligible host, while other losses create none.
-- connects: Panini.Elision | Panini.Batch.B123 | nucleus_count | The stored name of a whole-affix loss controls the actual size of the copied host.
theorem nucleus_count (x : Slot α) (i : Nat) (h : B123.Host) :
    (B123.nuclei (copying x (.root i h)).text).length =
      (B123.nuclei h.text).length + if x.lumat = some .shlu then 1 else 0 := by
  unfold copying
  split
  · exact B123.one_extra_nucleus h
  · rfl

theorem copy_equivalence (x y : Slot α) :
    (∀ s, (copying x s).text = (copying y s).text) ↔
      (x.lumat = some .shlu ↔ y.lumat = some .shlu) := by
  constructor
  · intro agree
    have eq := congrArg (fun ps => (B123.nuclei ps).length)
      (agree (.root 0 (.one ⟨[.h], .u, []⟩)))
    simp only [nucleus_count] at eq
    by_cases a : x.lumat = some .shlu <;> by_cases b : y.lumat = some .shlu <;>
      simp_all
  · intro same s
    simp [copying, same]

/-- Three loss classes suffice for the operations being compared. This
summary deliberately forgets the distinction between luk and lup. -/
inductive Mode where
  | plain | shlu | otherNamed
  deriving DecidableEq, Repr

def mode : Loss → Mode
  | .plain => .plain
  | .named .shlu => .shlu
  | .named _ => .otherNamed

/-- Exact information for silent slots. The observer may perform any
sequence of the suffix-conditioned effects in Elision and may also ask
for the result of one copying step. The converse establishes necessity
only for this class of observers. A rule targeting lup by name would
require a finer distinction. -/
-- connects: Panini.Elision | Panini.Batch.B123 | memory_exact | Adding actual reduplication to all ordinary effects splits the named-loss class precisely at ślu.
theorem memory_exact [DecidableEq α] (a b : Term α) (p q : Loss) :
    ((∀ (γ : Type) (rs : List (Effect α γ)) (state : γ),
        process (.elided p a) rs state = process (.elided q b) rs state) ∧
      (∀ s, (copying (.elided p a) s).text = (copying (.elided q b) s).text)) ↔
      (a.label, mode p) = (b.label, mode q) := by
  rw [same_effects_iff, copy_equivalence]
  cases p with
  | plain =>
    cases q with
    | plain => simp [mode, Slot.lumat]
    | named k => cases k <;> simp [mode, Slot.lumat]
  | named j =>
    cases q with
    | plain => cases j <;> simp [mode, Slot.lumat]
    | named k => cases j <;> cases k <;> simp [mode, Slot.lumat]

/-! ## Supplied present-system roots and selected Vedic witnesses

The ordinary branch and the Vedic example branch are separate readings.
An omitted witness gives no result. The four changes between luk and
ślu are from the Kāśikā on 2.4.76, including vivakti for vac.
* https://brijs.github.io/ashtadhyayi-explorer/sutra/2.4.72/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/2.4.75/
* https://sanskritvidya.com/hi/panini/2/4/76
* https://akshara.ru/sutraani/2/4/76
-/

def shap : Term B003.Script :=
  ⟨[.it "ś", .sound "a", .it "p"], ⟨.a, []⟩⟩

/-- The unrelated nominal am replacement is outside the verbal domain. -/
def recordShap : B031.Action → Option (Slot B003.Script)
  | .keep => some (.overt shap)
  | .luk => some (.elided (.named .luk) shap)
  | .shlu => some (.elided (.named .shlu) shap)
  | .replaceAm => none

def ordinary (r : B031.Root) := recordShap (B031.shap r)
def witness (r : B031.Root) := (B031.vedicShap r).bind recordShap

-- coverage: 1.1.61 | ordinary_shap | Preserve the exact named loss of śap from the ordinary class decision.
-- coverage: 2.4.72 | ordinary_shap | An adādi input loses śap by luk and does not trigger copying.
-- coverage: 2.4.75 | ordinary_shap | Only juhotyādi has ślu and a copy in the sampled ordinary classes.
-- connects: Panini.Batch.B031 | Panini.Batch.B123 | ordinary_shap | Class-based deletion feeds the actual doubling operation for arbitrary supplied hosts.
theorem ordinary_shap (r : B031.Root) (i : Nat) (h : B123.Host) :
    ((ordinary r).bind Slot.lumat = some .luk ↔ B031.gana r = .adadi) ∧
    ((ordinary r).bind Slot.lumat = some .shlu ↔ B031.gana r = .juhotyadi) ∧
    (ordinary r).map (fun x => (copying x (.root i h)).text) =
      some (if B031.gana r = .juhotyadi then (B123.double h).text else h.text) := by
  cases r <;> exact ⟨by decide, by decide, rfl⟩

/-- The host is a parameter so the statement concerns the effect of
the class decision, independently of the root spelling supplied to it. -/
-- coverage: 2.4.76 | silent_switch | Exactly four cited Vedic choices change the copy on an unchanged silent śap boundary.
-- connects: Panini.Batch.B031 | Panini.Elision | silent_switch | The Vedic action changes copying through the named-loss history despite the identical zero exponent.
theorem silent_switch (r : B031.Root) (i : Nat) (h : B123.Host) :
    ((ordinary r).map Slot.surface = some [] ∧ (witness r).map Slot.surface = some [] ∧
      (ordinary r).map (fun x => (copying x (.root i h)).text) ≠
        (witness r).map (fun x => (copying x (.root i h)).text)) ↔
    r = .da ∨ r = .dha ∨ r = .vash ∨ r = .vac := by
  have change : (B123.double h).text ≠ h.text := by
    intro eq
    have more := B123.one_extra_nucleus h
    rw [eq] at more
    omega
  cases r <;> simp [ordinary, witness, recordShap, B031.shap, B031.gana,
    B031.vedicShap, Slot.surface, Slot.lumat, copying, B123.advance, B123.Stage.text,
    change, Ne.symm change, shap, Form.sounds]

def vac : B123.Host := .one ⟨[.v], .a, [.c]⟩

/-- Give a proposed procedure even more than the complete local sound
input. Include both ordinary licences in addition to the root and affix
renderings. Only the named prescription is withheld. -/
abbrev Observation := B123.Text × List Sound × Option B003.Script × Option B003.Script

def observe (h : B123.Host) (x : Slot B003.Script) : Observation :=
  (h.text, x.surface, x.condition .anga, x.condition .other)

theorem vac_counterexample :
    let a : Slot B003.Script := .elided (.named .luk) shap
    let b : Slot B003.Script := .elided (.named .shlu) shap
    ordinary .vac = some a ∧ witness .vac = some b ∧
    observe vac a = observe vac b ∧
    (copying a (.root 0 vac)).text = vac.text ∧
    (copying b (.root 0 vac)).text = vac.text ++ vac.text ∧
    vac.text ≠ vac.text ++ vac.text := by decide

/-- The two attested prescriptions for vac defeat a deterministic
procedure on these observations. Register and prescription are *not*
inputs to that procedure. No claim is made about fully inflected words. -/
-- connects: Panini.Batch.B031 | Panini.Batch.B123 | no_rendering_procedure | The two vac readings agree on the visible input and both ordinary licences but differ at the actual copying step.
theorem no_rendering_procedure :
    ¬ ∃ f : Observation → B123.Text, ∀ x,
      ordinary .vac = some x ∨ witness .vac = some x →
        f (observe vac x) = (copying x (.root 0 vac)).text := by
  rintro ⟨f, hf⟩
  obtain ⟨ha, hb, same, left, right, diff⟩ := vac_counterexample
  have a := hf _ (.inl ha)
  have b := hf _ (.inr hb)
  rw [same, left] at a
  rw [right] at b
  exact diff (a.symm.trans b)

end Panini.Grammar.HiddenAffix
