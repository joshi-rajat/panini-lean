import Std

/-!
# Independent boundary checks for Aṣṭādhyāyī 1.1.1–20

The tests compare phonological results of narrowly specified operations.
Morphological analyses, the local applicability of a grade prescription
and the identity of a cause are inputs. No parser, complete derivation,
or unrestricted sandhi procedure is claimed.

References are to the Kāśikā and Nyāsa under the indicated sūtras at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.3.htm
and the neighbouring pages. The numbering here follows the pinned text,
including separate 1.1.17 and 1.1.18.
-/

namespace Panini.Batch.B001

/-! ## Grade names, loci and causes

The Kāśikā on 1.1.1–2 includes vowels produced by other operations.
For example, the output of a + a under 6.1.101 has a grade name even
though 6.1.88 did not produce it. We compare this with 6.1.87–88 on
ordinary junctions. This alphabet omits vocalic liquids and pluta.
See https://sanskritvidya.com/panini/6/1/87 and
https://sanskritvidya.com/panini/6/1/88 .
-/

inductive V where
  | a | aa | i | ii | u | uu | e | o | ai | au
  deriving DecidableEq, Repr

inductive Grade where
  | guna | vrddhi
  deriving DecidableEq, Repr

def gradeOf : V → Option Grade
  | .a | .e | .o => some .guna
  | .aa | .ai | .au => some .vrddhi
  | _ => none

/-- Result for short a plus the indicated right vowel. -/
def afterA : V → V
  | .a | .aa => .aa
  | .i | .ii => .e
  | .u | .uu => .o
  | .e | .ai => .ai
  | .o | .au => .au

-- coverage: 1.1.1 | vrddhi_after_a | Identify every vṛddhi output of ordinary a-junctions in ten vowels, including ā by lengthening.
theorem vrddhi_after_a (v : V) :
    gradeOf (afterA v) = some .vrddhi ↔
      v = .a ∨ v = .aa ∨ v = .e ∨ v = .o ∨ v = .ai ∨ v = .au := by
  cases v <;> decide

-- coverage: 1.1.2 | guna_after_a | Exactly the i and u series yield guṇa after a here, while the left a itself has the name guṇa.
theorem guna_after_a (v : V) :
    gradeOf .a = some .guna ∧ (gradeOf (afterA v) = some .guna ↔
      v = .i ∨ v = .ii ∨ v = .u ∨ v = .uu) := by
  cases v <;> decide

/-!
The Nyāsa on 1.1.4 distinguishes loss of a root part from loss of a
marker or an affix. The same ārdhadhātuka must account for the loss
and for this grade. Its examples include loluváḥ (loss of yaṅ),
lavitā (loss of an indicatory letter), and rāgaḥ (explicit a locus
under 7.2.116). Affix occurrence numbers are local to one derivation,
and all root-part events are relative to the root under examination.
The marker events are effective markings, including attributed ones.
For 1.1.5 we follow the Kāśikā's inclusion of git. Special overrides
such as the optional treatment of mṛj are outside the model.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.4.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.5.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.6.htm
-/

inductive Change where
  | rootLoss | markerLoss | affixLoss | kit | git | ngit | shIt
  deriving DecidableEq, Repr

inductive Source where
  | regular | didhi | vevi | itAugment
  deriving DecidableEq, Repr

structure Request where
  trigger : Nat
  ardha : Bool
  source : Source
  deriving DecidableEq, Repr

abbrev History := List (Nat × Change)

def interferes (r : Request) (event : Nat × Change) : Bool :=
  decide (event.1 = r.trigger) &&
    match event.2 with
    | .rootLoss => r.ardha
    | .kit | .git | .ngit => true
    | _ => false

def correspondence (g : Grade) : V → Option V
  | .i | .ii => some (if g = .guna then .e else .ai)
  | .u | .uu => some (if g = .guna then .o else .au)
  | _ => none

inductive Locus where
  | implicitIk (g : Grade)
  | penultimateA
  deriving DecidableEq, Repr

/-- Failure means no replacement by this prescription at this position. -/
def attempt (r : Request) (h : History) (v : V) : Locus → Option V
  | .penultimateA => if v = .a then some .aa else none
  | .implicitIk g =>
    if r.source = .regular ∧ h.any (interferes r) = false then correspondence g v
    else none

-- coverage: 1.1.3 | different_loci | Distinguish the implicit ik locus from explicitly named penultimate a under 7.2.116 in the reduced inventory.
theorem different_loci (r : Request) (h : History) (g : Grade) (v : V) :
    attempt r h .a (.implicitIk g) = none ∧
    attempt r h .a .penultimateA = some .aa ∧
    ((correspondence g v).isSome = true ↔
      v = .i ∨ v = .ii ∨ v = .u ∨ v = .uu) := by
  refine ⟨by simp [attempt, correspondence], rfl, ?_⟩
  cases v <;> simp [correspondence]

theorem grade_preserved {r : Request} {h : History} {v w : V} {g : Grade}
    (ok : attempt r h v (.implicitIk g) = some w) : gradeOf w = some g := by
  simp only [attempt] at ok
  split at ok
  · cases g <;> cases v <;> simp [correspondence] at ok <;> subst w <;> rfl
  · contradiction

private theorem insert_event (r : Request) (g : Grade) (v : V)
    (before after : History) (e : Nat × Change) :
    attempt r (before ++ e :: after) v (.implicitIk g) =
      if interferes r e then none else attempt r (before ++ after) v (.implicitIk g) := by
  cases hi : interferes r e with
  | false =>
    have unchanged : (before ++ e :: after).any (interferes r) =
        (before ++ after).any (interferes r) := by
      rw [List.any_append, List.any_cons, hi, Bool.false_or, List.any_append]
    simp only [attempt, unchanged, Bool.false_eq_true, if_false]
  | true =>
    simp only [attempt, List.any_append, List.any_cons, hi] <;> simp

-- coverage: 1.1.4 | loss_cause | Inserting a loss anywhere in a history blocks an implicit grade only for root loss caused by its own ārdhadhātuka.
theorem loss_cause (r : Request) (g : Grade) (v : V)
    (before after : History) (n : Nat) (c : Change)
    (hc : c = .rootLoss ∨ c = .markerLoss ∨ c = .affixLoss) :
    attempt r (before ++ (n, c) :: after) v (.implicitIk g) =
      if n = r.trigger ∧ c = .rootLoss ∧ r.ardha = true then none
      else attempt r (before ++ after) v (.implicitIk g) := by
  rw [insert_event]
  rcases hc with rfl | rfl | rfl <;> simp [interferes]

-- coverage: 1.1.5 | marker_cause | A k, g or ṅ marking of the trigger suppresses both implicit grades. A marking of a different affix has no effect.
theorem marker_cause (r : Request) (g : Grade) (v : V)
    (before after : History) (n : Nat) (c : Change)
    (hc : c = .kit ∨ c = .git ∨ c = .ngit) :
    attempt r (before ++ (n, c) :: after) v (.implicitIk g) =
      if n = r.trigger then none else attempt r (before ++ after) v (.implicitIk g) := by
  rw [insert_event]
  rcases hc with rfl | rfl | rfl <;> simp [interferes]

-- coverage: 1.1.6 | source_contrast | Compare dīdhī, vevī and iṭ with ordinary ī and i for the same otherwise unobstructed guṇa request.
theorem source_contrast (r : Request) (h : History)
    (clear : h.any (interferes r) = false) :
    attempt {r with source := .didhi} h .ii (.implicitIk .guna) = none ∧
    attempt {r with source := .vevi} h .ii (.implicitIk .guna) = none ∧
    attempt {r with source := .itAugment} h .i (.implicitIk .guna) = none ∧
    attempt {r with source := .regular} h .ii (.implicitIk .guna) = some .e ∧
    attempt {r with source := .regular} h .i (.implicitIk .guna) = some .e := by
  have eq : interferes {r with source := .regular} = interferes r := rfl
  simp [attempt, eq, clear, correspondence]

/-- Compare a root-part loss, a marker loss, an unrelated marker
and the explicit a of rāgaḥ. Numbers identify affix occurrences only. -/
theorem grade_counterexamples :
    let req : Request := ⟨1, true, .regular⟩
    attempt req [(1, .rootLoss)] .uu (.implicitIk .guna) = none ∧
    attempt req [(1, .markerLoss)] .uu (.implicitIk .guna) = some .o ∧
    attempt req [(2, .kit), (1, .shIt)] .uu (.implicitIk .guna) = some .o ∧
    attempt req [(1, .rootLoss)] .a .penultimateA = some .aa := by decide

/-! ## Contacts across a boundary and phonetic distinctions

The Kāśikā on 1.1.7 allows a group of two or more adjacent consonants.
We ask whether such a group crosses a given splice, ignoring groups
entirely on one side. Each argument is pause-free.

For 1.1.8–10 use the Kāśikā's three quantities, three accents and
nasal versus oral variants for each of the a, i and u series. The
mixed examples are based on daṇḍa + hasta and dadhi + śītam.
See https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.7.htm
through https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.10.htm .
-/

inductive C where
  | d | dh | t | m | n | k | y | v | p | r | h | sh
  deriving DecidableEq, Repr

inductive Segment where
  | vowel (v : V)
  | consonant (c : C)
  | nasalU
  deriving DecidableEq, Repr

open Segment (vowel consonant)

def isConsonant : Segment → Bool
  | .consonant _ => true
  | _ => false

def crossing (left right : List Segment) (pause : Bool) : Bool :=
  !pause && left.getLast?.any isConsonant && right.head?.any isConsonant

-- coverage: 1.1.7 | crossing_iff | Detect exactly a contiguous consonant pair across the given splice of two stretches, excluding a pause.
theorem crossing_iff (l r : List Segment) (pause : Bool) :
    crossing l r pause = true ↔ pause = false ∧
      (∃ xs c, l = xs ++ [consonant c]) ∧ (∃ c xs, r = consonant c :: xs) := by
  have last : l.getLast?.any isConsonant = true ↔ ∃ xs c, l = xs ++ [consonant c] := by
    constructor
    · cases h : l.getLast? with
      | none => simp
      | some s =>
        cases s with
        | consonant c =>
          intro _
          obtain ⟨xs, hx⟩ := List.getLast?_eq_some_iff.mp h
          exact ⟨xs, c, hx⟩
        | _ => simp [isConsonant]
    · rintro ⟨xs, c, rfl⟩
      simp [isConsonant]
  have head : r.head?.any isConsonant = true ↔ ∃ c xs, r = consonant c :: xs := by
    cases r with
    | nil => simp
    | cons s _ => cases s <;> simp [isConsonant]
  simp only [crossing, Bool.and_eq_true, Bool.not_eq_true', last, head, and_assoc]

inductive Place where
  | throat | palate | lips
  deriving DecidableEq, Repr

inductive Duration where
  | short | long | pluta
  deriving DecidableEq, Repr

inductive Accent where
  | udatta | anudatta | svarita
  deriving DecidableEq, Repr

inductive Phone where
  | simple (place : Place) (duration : Duration) (pitch : Accent) (nasal : Bool)
  | h | sh | y | anusvara
  deriving DecidableEq, Repr

/-- Use open derivational a. The second coordinate distinguishes full
opening from the slight contact of y. Anusvāra is a nose-only control. -/
def oralProfile : Phone → Option (Place × Bool)
  | .simple p _ _ _ => some (p, true)
  | .h => some (.throat, true)
  | .sh => some (.palate, true)
  | .y => some (.palate, false)
  | .anusvara => none

def nasalPassage : Phone → Bool
  | .simple _ _ _ n => n
  | .anusvara => true
  | _ => false

def anunasika (p : Phone) : Bool := (oralProfile p).isSome && nasalPassage p

-- coverage: 1.1.8 | nasal_iff | Distinguish nasalized simple vowels from oral vowels, oral h ś y, and nose-only anusvāra.
theorem nasal_iff (x : Phone) :
    anunasika x = true ↔ ∃ p d a, x = .simple p d a true := by
  cases x <;> simp [anunasika, oralProfile, nasalPassage]

def vocalic : Phone → Bool
  | .simple .. => true
  | _ => false

def cognate (x z : Phone) : Bool :=
  decide (oralProfile x = oralProfile z) && (oralProfile x).isSome &&
    decide (vocalic x = vocalic z)

def variants (p : Place) : List Phone :=
  [Duration.short, .long, .pluta].flatMap fun d =>
    [Accent.udatta, .anudatta, .svarita].flatMap fun a =>
      [Phone.simple p d a false, .simple p d a true]

theorem variants_size (p : Place) :
    (variants p).length = 18 ∧ (variants p).Nodup ∧
      ((variants p).filter anunasika).length = 9 := by
  cases p <;> decide

-- coverage: 1.1.9 | variants_exact | Each a, i or u series contains exactly the 18 quantity, accent and nasality variants cognate with its short representative.
theorem variants_exact (p : Place) (x : Phone) :
    x ∈ variants p ↔ cognate (.simple p .short .udatta false) x = true := by
  cases x with
  | simple q d a n =>
    cases d <;> cases a <;> cases n <;>
      simp [variants, cognate, oralProfile, vocalic, eq_comm]
  | _ => simp [variants, cognate, oralProfile, vocalic]

-- coverage: 1.1.10 | mixed_contacts | The h and ś mixed pairs pass the oral test and fail the joint test. Palatal y already differs in effort.
theorem mixed_contacts (d : Duration) (a : Accent) (n : Bool) :
    let va := Phone.simple .throat d a n
    let vi := Phone.simple .palate d a n
    oralProfile va = oralProfile .h ∧ oralProfile vi = oralProfile .sh ∧
    oralProfile vi ≠ oralProfile .y ∧
    cognate va .h = false ∧ cognate .h va = false ∧
    cognate vi .sh = false ∧ cognate .sh vi = false ∧
    cognate vi (.simple .palate .short .anudatta false) = true := by
  simp [cognate, oralProfile, vocalic]

/-! ## Pragṛhya checked against actual boundary outputs

Inputs are already analysed vowel-final words, with a single reason for
testing them. For amū we can test both analyses separately. The prefix
contains all phones preceding the last vowel. For brevity a test that
depends only on the last two sounds may show only that fragment.

We follow the Nyāsa on 1.1.11 for the specific maṇī + iva contraction.
The Bālamanoramā gives another analysis using va. We do not extend the
exception to arbitrary duals before iva. Its kumāryagāram example
motivates keeping deleted dual os distinct from realized dual ī.
The Nyāsa on 1.1.13 contrasts the śe substitute with audible śe in kāśe.
The three uñ readings are the Kāśikā's separate-sūtra interpretation.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.11.htm
  through https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.19.htm
  (the page for 1.1.17 contains the material for 1.1.18 as well).
* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.125/
* https://sanskritvidya.com/panini/6/1/77 and https://sanskritvidya.com/panini/6/1/78
* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.101/
  and https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.109/

The result is only the local junction in continuous speech. Subsequent
optional glide loss, variant Vedic sandhi, accent and pluta are omitted.
-/

inductive Analysis where
  | ordinary | dual | maniDual | deletedOs | adas | sheSubstitution
  | particle | ang | un | vocative | locativeSense
  deriving DecidableEq, Repr

structure Word where
  analysis : Analysis
  initial : List Segment
  finalV : V
  deriving DecidableEq, Repr

inductive Next where
  | iti | vedicIti | iva | otherI | shortA | shortU | initialE
  deriving DecidableEq, Repr

def Next.first : Next → V
  | .shortA => .a
  | .shortU => .u
  | .initialE => .e
  | _ => .i

/-- Ordinary vowel junction assuming no more specific rule intervenes. -/
def combine (l r : V) : List Segment :=
  match l with
  | .a | .aa => [vowel (afterA r)]
  | .i | .ii =>
    if r = .i ∨ r = .ii then [vowel .ii] else [consonant .y, vowel r]
  | .u | .uu =>
    if r = .u ∨ r = .uu then [vowel .uu] else [consonant .v, vowel r]
  | .e => if r = .a then [vowel .e] else [vowel .a, consonant .y, vowel r]
  | .o => if r = .a then [vowel .o] else [vowel .a, consonant .v, vowel r]
  | .ai => [vowel .aa, consonant .y, vowel r]
  | .au => [vowel .aa, consonant .v, vowel r]

def hiatus (l r : V) : List Segment := [vowel l, vowel r]

theorem audible_difference (l r : V) : combine l r ≠ hiatus l r := by
  cases l <;> cases r <;> decide

def dualVowel (v : V) : Bool := decide (v ∈ [V.ii, .uu, .e])

def preserves (w : Word) (n : Next) : Bool :=
  match w.analysis with
  | .dual => dualVowel w.finalV
  | .maniDual => dualVowel w.finalV && !(w.finalV == .ii && n == .iva)
  | .adas => w.initial.getLast? == some (consonant .m) && dualVowel w.finalV
  | .sheSubstitution => w.finalV == .e
  | .particle => w.initial.isEmpty || w.finalV == .o
  | .un => w.initial.isEmpty && w.finalV == .u
  | .vocative => w.finalV == .o && n == .iti
  | .locativeSense => w.finalV == .ii || w.finalV == .uu
  | .ordinary | .deletedOs | .ang => false

/-- Optional branches are exclusive. The uñ branch overrides the ordinary
single-vowel particle treatment exactly before non-Vedic iti. -/
def junctions (w : Word) (n : Next) : List (List Segment) :=
  let keep := hiatus w.finalV n.first
  let join := combine w.finalV n.first
  if preserves w n then
    if w.analysis = .un ∧ n = .iti then [keep, join, [.nasalU, vowel n.first]]
    else if w.analysis = .vocative then [keep, join]
    else [keep]
  else [join]

private theorem separate_nasal (l r : V) :
    combine l r ≠ [.nasalU, vowel r] := by
  cases l <;> cases r <;> decide

theorem distinct_outputs (w : Word) (n : Next) : (junctions w n).Nodup := by
  have h := (audible_difference w.finalV n.first).symm
  have h' := separate_nasal w.finalV n.first
  have h'' : hiatus w.finalV n.first ≠ [.nasalU, vowel n.first] := by
    simp [hiatus]
  unfold junctions
  dsimp only
  split
  · split
    · simp [h, h', h'']
    · split <;> simp [h]
  · simp

theorem hiatus_iff (w : Word) (n : Next) :
    hiatus w.finalV n.first ∈ junctions w n ↔ preserves w n = true := by
  have h := (audible_difference w.finalV n.first).symm
  unfold junctions
  dsimp only
  split
  · next hp =>
    split
    · simp [hp]
    · split <;> simp [hp]
  · next hp => simp [h, hp]

-- coverage: 1.1.11 | dual_boundaries | Check the special maṇīva contraction on the Nyāsa reading, deleted dual os, and ordinary preserved dual ī.
theorem dual_boundaries (xs : List Segment) :
    junctions ⟨.dual, xs, .ii⟩ .iva = [[vowel .ii, vowel .i]] ∧
    junctions ⟨.maniDual, xs, .ii⟩ .iva = [[vowel .ii]] ∧
    junctions ⟨.maniDual, xs, .ii⟩ .iti = [[vowel .ii, vowel .i]] ∧
    junctions ⟨.deletedOs, xs, .ii⟩ .shortA = [[consonant .y, vowel .a]] ∧
    junctions ⟨.dual, xs, .e⟩ .shortA = [[vowel .e, vowel .a]] ∧
    junctions ⟨.dual, xs, .au⟩ .shortA = [[vowel .aa, consonant .v, vowel .a]] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 1.1.12 | adas_boundaries | Compare amī with śamī, amuke without adjacent m, and the two analyses of amū at a vowel boundary.
theorem adas_boundaries (xs : List Segment) (n : Next) :
    junctions ⟨.adas, xs ++ [consonant .m], .ii⟩ .shortA = [[vowel .ii, vowel .a]] ∧
    junctions ⟨.ordinary, xs ++ [consonant .m], .ii⟩ .shortA = [[consonant .y, vowel .a]] ∧
    junctions ⟨.adas, xs ++ [consonant .m, vowel .u, consonant .k], .e⟩ .shortA =
      [[vowel .e]] ∧
    junctions ⟨.adas, xs ++ [consonant .m], .uu⟩ n =
      junctions ⟨.dual, xs ++ [consonant .m], .uu⟩ n := by
  simp [junctions, preserves, dualVowel, Next.first, combine, hiatus]

-- coverage: 1.1.13 | she_boundaries | Test the Vedic śe substitution against an ordinary surface śe before iti and short a.
theorem she_boundaries (xs : List Segment) :
    junctions ⟨.sheSubstitution, xs, .e⟩ .vedicIti = [[vowel .e, vowel .i]] ∧
    junctions ⟨.ordinary, xs ++ [consonant .sh], .e⟩ .vedicIti =
      [[vowel .a, consonant .y, vowel .i]] ∧
    junctions ⟨.sheSubstitution, xs, .e⟩ .shortA = [[vowel .e, vowel .a]] ∧
    junctions ⟨.ordinary, xs ++ [consonant .sh], .e⟩ .shortA = [[vowel .e]] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 1.1.14 | particle_boundaries | Distinguish ā from āṅ in an a-series plus u junction, and one vowel from a one-syllable particle such as pra.
theorem particle_boundaries :
    junctions ⟨.particle, [], .aa⟩ .shortU = [[vowel .aa, vowel .u]] ∧
    junctions ⟨.ang, [], .aa⟩ .shortU = [[vowel .o]] ∧
    junctions ⟨.particle, [], .aa⟩ .initialE = [[vowel .aa, vowel .e]] ∧
    junctions ⟨.particle, [], .a⟩ .shortA = [[vowel .a, vowel .a]] ∧
    junctions ⟨.particle, [consonant .p, consonant .r], .a⟩ .shortA = [[vowel .aa]] := by
  decide

-- coverage: 1.1.15 | particle_o_exact | Among particles of two or more sounds, precisely final o permits a two-vowel hiatus throughout the tested contexts.
theorem particle_o_exact (s : Segment) (xs : List Segment) (v : V) (n : Next) :
    hiatus v n.first ∈ junctions ⟨.particle, s :: xs, v⟩ n ↔ v = .o := by
  simpa [preserves] using hiatus_iff ⟨.particle, s :: xs, v⟩ n

-- coverage: 1.1.16 | vocative_boundaries | Compare vayo iti and vayaviti with the single junctions before Vedic iti and the short a of atra.
theorem vocative_boundaries (xs : List Segment) :
    junctions ⟨.vocative, xs, .o⟩ .iti =
      [[vowel .o, vowel .i], [vowel .a, consonant .v, vowel .i]] ∧
    junctions ⟨.vocative, xs, .o⟩ .vedicIti = [[vowel .a, consonant .v, vowel .i]] ∧
    junctions ⟨.vocative, xs, .o⟩ .shortA = [[vowel .o]] ∧
    junctions ⟨.ordinary, xs, .o⟩ .iti = [[vowel .a, consonant .v, vowel .i]] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def unParticle : Word := ⟨.un, [], .u⟩

-- coverage: 1.1.17 | un_glide_iff | For uñ show when viti coexists with u iti and distinguish another i-initial word and Vedic iti.
theorem un_glide_iff (n : Next) :
    hiatus .u n.first ∈ junctions unParticle n ∧
      ([consonant .v, vowel .i] ∈ junctions unParticle n ↔ n = .iti) := by
  cases n <;> decide

/-- Interpret the special final for an arbitrary accent in the phonetic test. -/
def nasalReading (pitch : Accent) : Phone := .simple .lips .long pitch true

-- coverage: 1.1.18 | un_nasal_iff | Recover all three distinct uñ junctions exactly before non-Vedic iti and verify nasality and savarṇa of the long replacement.
theorem un_nasal_iff (n : Next) (pitch : Accent) :
    (junctions unParticle n =
      [[vowel .u, vowel .i], [consonant .v, vowel .i], [.nasalU, vowel .i]] ↔ n = .iti) ∧
    anunasika (nasalReading pitch) = true ∧
    cognate (nasalReading pitch) (.simple .lips .short pitch false) = true := by
  refine ⟨?_, rfl, rfl⟩
  cases n <;> decide

-- coverage: 1.1.19 | locative_boundaries | The locative sense protects ī and ū from glide substitution. Ordinary long vowels and locative ā or e undergo junctions.
theorem locative_boundaries (xs : List Segment) :
    junctions ⟨.locativeSense, xs, .ii⟩ .shortA = [[vowel .ii, vowel .a]] ∧
    junctions ⟨.locativeSense, xs, .uu⟩ .vedicIti = [[vowel .uu, vowel .i]] ∧
    junctions ⟨.ordinary, xs, .ii⟩ .shortA = [[consonant .y, vowel .a]] ∧
    junctions ⟨.ordinary, xs, .uu⟩ .vedicIti = [[consonant .v, vowel .i]] ∧
    junctions ⟨.locativeSense, xs, .aa⟩ .shortA = [[vowel .aa]] ∧
    junctions ⟨.locativeSense, xs, .e⟩ .shortA = [[vowel .e]] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Ghu tested through the dā substitution

For the eight candidate roots use their post-marker vowels and whether
the lexical marker p was present. In this list a final ec can give ā
under 6.1.45. This is a possible shape test. For the subsequent
7.4.46 test, a dā locus is supplied, excluding independent changes of
the root and more specific prefix rules. We show the literal dad of
the sūtra before subsequent consonant changes. The Kāśikā discusses
alternative final stops, which also form a cluster with the next t.

* https://sanskritvidya.com/panini/1/1/20
* https://sanskritvidya.com/panini/6/1/45
* https://sanskritvidya.com/panini/7/4/46
-/

inductive Root where
  | duda | dan | doRoot | deng | dudha | dhet | dap | daip | paa
  deriving DecidableEq, Repr

def lexical : Root → C × V × Bool
  | .duda | .dan => (.d, .aa, false)
  | .doRoot => (.d, .o, false)
  | .deng => (.d, .e, false)
  | .dudha => (.dh, .aa, false)
  | .dhet => (.dh, .e, false)
  | .dap => (.d, .aa, true)
  | .daip => (.d, .ai, true)
  | .paa => (.p, .aa, false)

def possibleShape (r : Root) : List Segment :=
  let (c, v, _) := lexical r
  [consonant c, vowel (if v ∈ [V.e, .o, .ai, .au] then .aa else v)]

def isGhu (r : Root) : Bool :=
  let xs := possibleShape r
  decide (xs = [consonant .d, vowel .aa] ∨ xs = [consonant .dh, vowel .aa]) &&
    !(lexical r).2.2

theorem ghu_candidates (r : Root) :
    isGhu r = true ↔ r ∈ [Root.duda, .dan, .doRoot, .deng, .dudha, .dhet] := by
  cases r <;> decide

def beforeT (r : Root) (kit : Bool) : List Segment :=
  if isGhu r && kit && possibleShape r == [consonant .d, vowel .aa] then
    [consonant .d, vowel .a, consonant .d]
  else possibleShape r

-- coverage: 1.1.20 | ghu_contact | On the possible ā shapes in a nine-root sample, test which ghu roots yield a cluster by 7.4.46 before t-initial kit.
theorem ghu_contact (r : Root) (kit : Bool) (rest : List Segment) :
    crossing (beforeT r kit) (consonant .t :: rest) false = true ↔
      kit = true ∧ r ∈ [Root.duda, .dan, .doRoot, .deng] := by
  have eq : crossing (beforeT r kit) (consonant .t :: rest) false =
      crossing (beforeT r kit) [consonant .t] false := rfl
  rw [eq]
  cases r <;> cases kit <;> decide

theorem same_shape_different_contact :
    possibleShape .duda = possibleShape .dap ∧
    possibleShape .duda = possibleShape .daip ∧
    beforeT .duda true = [consonant .d, vowel .a, consonant .d] ∧
    beforeT .dap true = [consonant .d, vowel .aa] ∧
    beforeT .daip true = [consonant .d, vowel .aa] := by decide

end Panini.Batch.B001
