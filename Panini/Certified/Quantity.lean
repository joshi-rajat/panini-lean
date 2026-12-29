import Panini.RuleExact
import Panini.Batch.B006

/-!
# Quantity, accent and designation in the second pāda

The unit of evaluation is a local grammatical operation. The query for a
designation tests membership in its extension. For a change the query
includes the proposed result. Absence of a local licence leaves other
rules free to operate. The reading throughout is the Kāśikāvṛtti of
Jayāditya and Vāmana in the sections indicated below.

Sound is a token's Śivasūtra representative. Time, relative register,
and position in a sequence are represented separately. Thus an aspirate
or diphthong occupies one token. Independent consecutive vowels occupy
two, even if their total duration happens to match a quantity.
-/

namespace Panini.Certified.Quantity

open Batch.B006
abbrev Length := Panini.Batch.B006.Quantity

def vowel (x : Sound) : Prop :=
  x ∈ [Sound.a, .i, .u, .«ṛ», .«ḷ», .e, .o, .ai, .au]

def single (xs : List Sound) : Prop := ∃ x, xs = [x] ∧ vowel x

def onVowel : List Sound → Bool
  | [x] => (decode .a 4).contains x
  | _ => false

theorem onVowel_iff (xs : List Sound) : onVowel xs = true ↔ single xs := by
  match xs with
  | [] | [_] | _ :: _ :: _ => simp [onVowel, decode_aC, single, vowel]

structure Measure where
  span : List Sound
  halves : Nat
  proposed : Length

def measure (q : Measure) : Bool :=
  match q.span with
  | [x] => q.halves % 2 == 0 && quantityAt x (q.halves / 2) == some q.proposed
  | _ => false

def measured (q : Measure) : Prop :=
  single q.span ∧ q.halves = 2 * matras q.proposed

-- coverage: 1.2.27 | exactMeasure | Only one vowel with precisely one, two or three mātrās receives the corresponding designation.
-- reading: 1.2.27 | exactMeasure | Kāśikā on the three coalesced u standards, excluding clusters and groups of vowels | Phoneme span and duration in half-mātrās, with a candidate quantity | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
-- connects: Panini.Table | Panini.Batch.B006 | exactMeasure | Sound-table aC and the integral quantity detector determine the extent on arbitrary spans and half-mātrā counts.
theorem exactMeasure : RuleExact "1.2.27" measure measured := by
  refine ⟨?_, ⟨⟨[.a], 6, .pluta⟩, by decide⟩, ⟨⟨[.i, .u], 4, .dirgha⟩, by decide⟩⟩
  rintro ⟨xs, n, q⟩
  match xs with
  | [] | _ :: _ :: _ => simp [measure, measured, single]
  | [x] =>
    simp only [measure, measured, Bool.and_eq_true, beq_iff_eq, quantityAt_iff, ← onVowel_iff,
      onVowel, List.contains_iff_mem]
    by_cases hv : x ∈ decode .a 4
    · simp only [hv, true_and]
      omega
    · simp [hv]

/-! For 1.2.28, distinguish a substitution enjoined by quantity name
from a directly enjoined sound such as the u of div ut. The metarule
constrains the substituendum. It neither selects the site within a
larger base nor determines the replacement's quality. The output
records exactly the old token and the prescribed new quantity.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.28.htm
-/

inductive Prescription where
  | named (q : Length)
  | literal (sound : Sound)
  | other

structure Target where
  order : Prescription
  old : List Sound
  result : Sound × Length

def restrictSite (q : Target) : Bool :=
  match q.order, q.old with
  | .named d, [x] => (retime x d .anudatta).isSome && (x, d) == q.result
  | _, _ => false

def targetSpec (q : Target) : Prop :=
  q.order = .named q.result.2 ∧ q.old = [q.result.1] ∧ vowel q.result.1

-- coverage: 1.2.28 | exactTarget | The metarule constrains only named quantity substitutions, recording the single vowel being replaced and the requested quantity.
-- reading: 1.2.28 | exactTarget | Kāśikā and Nyāsa on sthāniniyama, leaving literal prescriptions outside this restriction | Candidate substitution site supplied by the prescribing rule, independent of word-finality | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.28.htm
-- connects: Panini.Table | Panini.Batch.B006 | exactTarget | Existence of a retiming supplies the target test and the table resolves its vowel class.
theorem exactTarget : RuleExact "1.2.28" restrictSite targetSpec := by
  refine ⟨?_, ⟨⟨.named .pluta, [.i], (.i, .pluta)⟩, by decide⟩,
    ⟨⟨.literal .u, [.v], (.v, .hrasva)⟩, by decide⟩⟩
  rintro ⟨order, xs, x, d⟩
  cases order with
  | named n =>
    match xs with
    | [] | _ :: _ :: _ => simp [restrictSite, targetSpec]
    | [old] =>
      simp only [restrictSite, targetSpec, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq,
        List.cons.injEq, and_true, Prescription.named.injEq]
      by_cases h : old = x
      · subst old
        simp [retime, decode_aC, vowel, and_comm]
      · simp [h]
  | _ => simp [restrictSite, targetSpec]

/-! ## The three accent names and svarita timing

The register observations refer to upper and lower production in
the same place of articulation. Loudness is irrelevant. For 1.2.31
the two qualities occur on a single vowel. Their order and duration
are specified separately by 1.2.32, where the Kāśikā's primary
low-remainder reading is used throughout. The mentioned variant with
a level second half on a short vowel is a different reading.
-/

structure Voice where
  span : List Sound
  observations : List Register

def identify (q : Voice) : Option Accent :=
  if onVowel q.span then
    if q.observations.contains .high then
      if q.observations.contains .low then some .svarita else some .udatta
    else if q.observations.contains .low then some .anudatta else none
  else none

def names (a : Accent) (q : Voice) : Bool := identify q == some a

def uniform (r : Register) (q : Voice) : Prop :=
  single q.span ∧ q.observations ≠ [] ∧ ∀ x ∈ q.observations, x = r

def mixed (q : Voice) : Prop :=
  single q.span ∧ ∃ x ∈ q.observations, ∃ y ∈ q.observations, x ≠ y

private theorem all_one (xs : List Register) (r s : Register) (h : r ≠ s) :
    r ∈ xs ∧ s ∉ xs ↔ xs ≠ [] ∧ ∀ x ∈ xs, x = r := by
  constructor
  · rintro ⟨hr, hs⟩
    refine ⟨fun e => by simp [e] at hr, ?_⟩
    intro x hx
    have nx : x ≠ s := fun e => hs (e ▸ hx)
    cases x <;> cases r <;> cases s <;> first | rfl | contradiction
  · rintro ⟨ne, eq⟩
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs ne
    exact ⟨(eq _ hx) ▸ hx, fun hs => h (eq _ hs).symm⟩

-- coverage: 1.2.29 | exactHigh | Udātta classifies a single vowel with nonempty uniformly upper production.
-- reading: 1.2.29 | exactHigh | Kāśikā on the upper portion of the common articulatory place and the inherited aC | Token span and within-token articulatory observations in either register | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactHigh : RuleExact "1.2.29" (names .udatta) (uniform .high) := by
  refine ⟨?_, ⟨⟨[.i], [.high]⟩, by decide⟩, ⟨⟨[.h], [.high]⟩, by decide⟩⟩
  intro q
  rw [uniform, ← all_one _ _ .low (by decide), ← onVowel_iff]
  simp only [names, identify, beq_iff_eq, List.contains_iff_mem]
  repeat' first | split | solve | simp_all

-- coverage: 1.2.30 | exactLow | Anudātta classifies a single vowel with nonempty uniformly lower production.
-- reading: 1.2.30 | exactLow | Kāśikā on the lower portion of the common articulatory place and the inherited aC | Token span and within-token articulatory observations in either register | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactLow : RuleExact "1.2.30" (names .anudatta) (uniform .low) := by
  refine ⟨?_, ⟨⟨[.ai], [.low]⟩, by decide⟩, ⟨⟨[.i], [.high, .low]⟩, by decide⟩⟩
  intro q
  rw [uniform, ← all_one _ _ .high (by decide), ← onVowel_iff]
  simp only [names, identify, beq_iff_eq, List.contains_iff_mem]
  repeat' first | split | solve | simp_all

-- coverage: 1.2.31 | exactMixture | Svarita combines both articulatory qualities within the same vowel before the timing rule.
-- reading: 1.2.31 | exactMixture | Kāśikā takes samāhāra to combine qualities on one vowel and leaves their arrangement to the following rule | A complete register record for the candidate span | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactMixture : RuleExact "1.2.31" (names .svarita) mixed := by
  refine ⟨?_, ⟨⟨[.a], [.high, .low]⟩, by decide⟩, ⟨⟨[.a,.i], [.high,.low]⟩, by decide⟩⟩
  intro q
  have differ : (∃ x ∈ q.observations, ∃ y ∈ q.observations, x ≠ y) ↔
      Register.high ∈ q.observations ∧ Register.low ∈ q.observations := by
    constructor
    · rintro ⟨x, hx, y, hy, ne⟩
      cases x <;> cases y <;> first | contradiction | exact ⟨hx, hy⟩ | exact ⟨hy, hx⟩
    · exact fun ⟨h, l⟩ => ⟨.high, h, .low, l, by decide⟩
  rw [mixed, differ, ← onVowel_iff]
  simp only [names, identify, beq_iff_eq, List.contains_iff_mem]
  repeat' first | split | solve | simp_all

structure Timing where
  site : Sound
  length : Length
  accent : Accent
  proposed : List Register

def schedule (q : Timing) : Bool :=
  q.accent == .svarita && retime q.site q.length q.accent == some q.proposed

def timed (q : Timing) : Prop :=
  q.accent = .svarita ∧ vowel q.site ∧
  q.proposed.length = 2 * matras q.length ∧ q.proposed.head? = some .high ∧
  ∀ x ∈ q.proposed.tail, x = .low

-- coverage: 1.2.32 | exactTiming | Svarita receives one initial high half-mātrā and a low remainder preserving the full short, long or protracted duration.
-- reading: 1.2.32 | exactTiming | Kāśikā's primary low-remainder analysis for all three lengths | Vowel representative, assigned quantity and accent, proposed half-mātrā sequence | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
-- connects: Panini.Table | Panini.Batch.B006 | exactTiming | The aC restriction and generated contour jointly enforce the pointwise timing specification.
theorem exactTiming : RuleExact "1.2.32" schedule timed := by
  refine ⟨?_, ⟨⟨.a,.dirgha,.svarita,[.high,.low,.low,.low]⟩, by decide⟩,
    ⟨⟨.a,.dirgha,.svarita,[.high,.high,.low,.low]⟩, by decide⟩⟩
  rintro ⟨site, d, a, xs⟩
  simp only [schedule, timed, Bool.and_eq_true, beq_iff_eq]
  by_cases h : a = .svarita
  · subst a
    simp only [true_and, retime, ← show site ∈ decode .a 4 ↔ vowel site by rw [decode_aC]; rfl]
    split
    · next hv =>
      cases xs with
      | nil => simp [hv, contour]
      | cons x tail =>
        simp only [hv, true_and, Option.some.injEq, contour, List.cons.injEq,
          List.length_cons, List.head?_cons, List.tail_cons]
        rw [eq_comm (a := List.replicate _ _), List.eq_replicate_iff]
        cases d <;> simp [matras, eq_comm, and_left_comm, and_comm, and_assoc]
    · next hv => simp [hv]
  · simp [h]

/-! ## Whole recitation units

A reading of type Reading.level n erases all contrasts at all n vocalic
positions. Reading.distinct supplies every accent, even on a one-vowel
unit. Reading.elevatedCry is a unit-level direction, with no invented
per-syllable pitch values. The initial vowel makes each unit nonempty.
Word tags refer to lexical items in the passage, including their
inflected forms. Input accents already include dependent svaritas.

The local licences of 1.2.34 and 1.2.36 precede the prohibition of
1.2.37. The Kāśikā explicitly says that both would give level delivery
in the Subrahmaṇyā. Thus the general Vedic option below also tests
that text. It is never the final reading of that formula. Similarly
the special ritual prescription has its own rule. Here chandas has
the general Vedic reading, with free choice, as opposed to the
reported school division between mantra and brāhmaṇa.
-/

inductive Text where
  | ordinary
  | mantra (kind : Rite)
  | brahmana
  | subrahmanya
  deriving DecidableEq

inductive Scene where
  | statement
  | address (distant : Bool)
  | sacrifice
  | study
  | other

structure Recital where
  text : Text
  scene : Scene
  first : Nucleus
  rest : List Nucleus
  output : Reading

def Recital.line (q : Recital) : List Nucleus := q.first :: q.rest

def flat (q : Recital) : Prop :=
  ∃ n, q.output = .level n ∧ n = q.rest.length + 1

def aligned (p : Nucleus → Accent → Prop) (q : Recital) : Prop :=
  ∃ ys, q.output = .distinct ys ∧
    ∀ i : Nat, match q.line[i]?, ys[i]? with
      | some x, some y => p x y
      | none, none => True
      | _, _ => False

private theorem aligned_iff (p : Nucleus → Accent → Prop) (f : Nucleus → Accent)
    (pf : ∀ x y, p x y ↔ y = f x) (q : Recital) :
    aligned p q ↔ q.output = .distinct (q.line.map f) := by
  have agree (ys : List Accent) : (∀ i : Nat, match q.line[i]?, ys[i]? with
      | some x, some y => p x y
      | none, none => True
      | _, _ => False) ↔ q.line.map f = ys := by
    rw [List.map_eq_iff]
    apply forall_congr'
    intro i
    cases q.line[i]? <;> cases ys[i]? <;> simp [pf]
  simp [aligned, agree]

private theorem flat_iff (q : Recital) :
    flat q ↔ q.output = .level q.line.length := by simp [flat, Recital.line]

def call (q : Recital) : Bool :=
  let args : Bool × Bool := match q.scene with
    | .address d => (true, d)
    | _ => (false, false)
  readings (.speech args.1 args.2) q.line == [q.output] &&
    (match q.output with | .level _ => true | _ => false)

def farCall (q : Recital) : Prop := q.scene = .address true ∧ flat q

-- coverage: 1.2.33 | exactCall | Level every position of the entire utterance exactly in a distant address.
-- reading: 1.2.33 | exactCall | Kāśikā takes sambuddhi as the sentence used to address someone at a distance, irrespective of grammatical number | Communicative occasion and the full ordered line of accented nuclei | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactCall : RuleExact "1.2.33" call farCall := by
  refine ⟨?_, ⟨⟨.ordinary, .address true, (.other,.svarita), [(.other,.udatta)], .level 2⟩, by decide⟩,
    ⟨⟨.ordinary, .address false, (.other,.svarita), [], .level 1⟩, by decide⟩⟩
  rintro ⟨t, e, x, xs, y⟩
  cases e <;> cases y <;> simp [call, farCall, flat_iff, readings, Bool.and_eq_true]
  all_goals split <;> simp_all [eq_comm]

/-- The formula would be an ordinary sacrificial recitation in the
absence of its own special rule. Vauṣaṭ identifies the ritual cry
itself following the Kāśikā's explanation of vaṣaṭkāra. -/
def rite (q : Recital) : Option Rite :=
  match q.scene, q.text with
  | .sacrifice, .mantra k => some k
  | .sacrifice, .subrahmanya => some .ordinary
  | _, _ => none

def sacrifice (q : Recital) : Bool :=
  match rite q, q.output with
  | some k, .level _ => (readings (.sacrifice k) q.line).contains q.output
  | _, _ => false

def ritual (q : Recital) : Prop :=
  q.scene = .sacrifice ∧
    (q.text = .subrahmanya ∨ q.text = .mantra .ordinary ∨ q.text = .mantra .vausat) ∧
    flat q

-- coverage: 1.2.34 | exactSacrifice | The sacrificial mantra default gives full-length level delivery, except for japa, nyūṅkha and sāman.
-- reading: 1.2.34 | exactSacrifice | Kāśikā's ritual default before the explicit Subrahmaṇyā prohibition and the additional cry option | Passage type, sacrificial use and ordered accents, with the three excluded ritual classes distinguished | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactSacrifice : RuleExact "1.2.34" sacrifice ritual := by
  refine ⟨?_, ⟨⟨.mantra .ordinary, .sacrifice, (.other,.udatta), [], .level 1⟩, by decide⟩,
    ⟨⟨.mantra .nyunkha, .sacrifice, (.other,.udatta), [], .level 1⟩, by decide⟩⟩
  rintro ⟨t, e, x, xs, y⟩
  cases e <;> try simp [sacrifice, rite, ritual]
  cases t <;> try cases ‹Rite›
  all_goals cases y <;> simp [sacrifice, rite, ritual, flat_iff, readings]

def cry (q : Recital) : Bool :=
  match rite q with
  | some k =>
    let choices := readings (.sacrifice k) q.line
    choices.contains .elevatedCry && choices.contains q.output
  | none => false

def ritualCry (q : Recital) : Prop :=
  q.text = .mantra .vausat ∧ q.scene = .sacrifice ∧ (flat q ∨ q.output = .elevatedCry)

-- coverage: 1.2.35 | exactCry | The ritual vauṣaṭ alone admits both the elevated cry and the complete level reading.
-- reading: 1.2.35 | exactCry | Kāśikā understands vaṣaṭkāra to denote vauṣaṭ specifically and carries sacrifice and ekaśruti | Identity of the uttered ritual unit, occasion and proposed delivery | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactCry : RuleExact "1.2.35" cry ritualCry := by
  refine ⟨?_, ⟨⟨.mantra .vausat, .sacrifice, (.other,.udatta), [(.other,.anudatta)], .elevatedCry⟩, by decide⟩,
    ⟨⟨.mantra .ordinary, .sacrifice, (.other,.udatta), [(.other,.anudatta)], .elevatedCry⟩, by decide⟩⟩
  rintro ⟨t, e, x, xs, y⟩
  cases e <;> try simp [cry, rite, ritualCry]
  cases t <;> try cases ‹Rite›
  all_goals simp [cry, rite, ritualCry, flat_iff, readings]

def vedic (q : Recital) : Bool :=
  q.text != .ordinary && (readings .study q.line).contains q.output

def eitherReading (q : Recital) : Prop :=
  (q.text = .brahmana ∨ q.text = .subrahmanya ∨ ∃ kind, q.text = .mantra kind) ∧
    (flat q ∨ aligned (fun x a => a = x.2) q)

-- coverage: 1.2.36 | exactVedic | The general Vedic option admits both level delivery and position-by-position retention of the supplied accents, even in study.
-- reading: 1.2.36 | exactVedic | Kāśikā's free Vedic alternative without inheritance of yajñakarman, prior to special prohibitions | Vedic text class, already assigned accents and proposed reading of the same unit | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.36.htm
theorem exactVedic : RuleExact "1.2.36" vedic eitherReading := by
  refine ⟨?_, ⟨⟨.brahmana, .study, (.other,.svarita), [], .distinct [.svarita]⟩, by decide⟩,
    ⟨⟨.mantra .ordinary, .study, (.other,.svarita), [], .distinct [.udatta]⟩, by decide⟩⟩
  intro q
  rw [eitherReading, aligned_iff _ Prod.snd (by intros; rfl), flat_iff]
  cases ht : q.text <;> simp [vedic, ht, readings, or_comm]

/-- In the Subrahmaṇyā the lexical exception has priority exactly
at svaritas of the two specified words. The ban on leveling applies
to the whole formula, even when no svarita is present. -/
def formula (q : Recital) : Bool :=
  q.text == .subrahmanya && (readings .subrahmanya q.line).contains q.output

def exceptional (w : WordTag) : Prop := w = .deva ∨ w = .brahman

def replaceAccent (x : Nucleus) (a : Accent) : Prop :=
  (x.2 ≠ .svarita ∧ a = x.2) ∨
    (x.2 = .svarita ∧ ((exceptional x.1 ∧ a = .anudatta) ∨
                         (¬ exceptional x.1 ∧ a = .udatta)))

def formulaSpec (q : Recital) : Prop :=
  q.text = .subrahmanya ∧ aligned replaceAccent q

-- coverage: 1.2.37 | exactFormula | Subrahmaṇyā disallows leveling throughout and raises all svaritas except those lowered by the lexical exception.
-- reading: 1.2.37 | exactFormula | Kāśikā on the named nigada, in both performance and study, with 1.2.38 resolved on its two words | Passage identity and ordered word-tagged accents including already derived svaritas | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.37.htm
theorem exactFormula : RuleExact "1.2.37" formula formulaSpec := by
  refine ⟨?_, ⟨⟨.subrahmanya, .study, (.other,.svarita), [(.deva,.svarita)],
      .distinct [.udatta,.anudatta]⟩, by decide⟩,
    ⟨⟨.subrahmanya, .sacrifice, (.other,.anudatta), [], .level 1⟩, by decide⟩⟩
  intro q
  have h : ∀ x a, replaceAccent x a ↔ a = formulaAccent x := by
    rintro ⟨w,t⟩ a
    cases w <;> cases t <;> simp [replaceAccent, exceptional, formulaAccent]
  rw [formulaSpec, aligned_iff _ _ h]
  simp [formula, readings]

structure Change where
  context : Text
  current : Nucleus
  result : Accent

def lower (q : Change) : Bool :=
  q.context == .subrahmanya && formulaAccent q.current == .anudatta &&
    q.current.2 != .anudatta && q.result == formulaAccent q.current

def lowerSpec (q : Change) : Prop :=
  q.context = .subrahmanya ∧ exceptional q.current.1 ∧
  q.current.2 = .svarita ∧ q.result = .anudatta

-- coverage: 1.2.38 | exactDeva | An actual replacement by anudātta occurs exactly at the svaritas of deva and brahman within the Subrahmaṇyā.
-- reading: 1.2.38 | exactDeva | Kāśikā on the exception to raising, distinguishing new lows from unchanged lows | Passage and lexical identity of the current nucleus, source accent and proposed result | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.38.htm
theorem exactDeva : RuleExact "1.2.38" lower lowerSpec := by
  refine ⟨?_, ⟨⟨.subrahmanya, (.brahman,.svarita), .anudatta⟩, by decide⟩,
    ⟨⟨.subrahmanya, (.deva,.anudatta), .anudatta⟩, by decide⟩⟩
  rintro ⟨text, ⟨word, a⟩, out⟩
  cases word <;> cases a <;> simp [lower, lowerSpec, exceptional, formulaAccent]

theorem blocked (q : Recital) (h : formula q = true) : ¬ flat q := by
  obtain ⟨_, ys, hy, _⟩ := (exactFormula.iff_spec q).mp h
  simp [flat, hy]

/-! ## Contact and a more deeply lowered vowel

The left and right lists are exactly the portions in contact with
the current vowel, in their ordinary order. A break ends a list.
This permits one scan to describe every position, including those
with empty left or right context. For 1.2.39 we certify the resulting
level sound with 1.2.40 given precedence before a peak. There is no
preceding-svarita condition for 1.2.40 itself.
-/

structure Site where
  left : List Accent
  sound : Accent
  right : List Accent
  proposal : Surface

def audible (q : Site) : Option Surface :=
  ((scan false (q.left ++ q.sound :: q.right)).drop q.left.length).head?

def changedTo (a : Surface) (q : Site) : Bool :=
  q.proposal == a && audible q == some q.proposal

def seen (flag : Bool) : List Accent → Bool
  | [] => flag
  | .udatta :: xs => seen false xs
  | .svarita :: xs => seen true xs
  | .anudatta :: xs => seen flag xs

private theorem scan_suffix (l r : List Accent) (b : Bool) :
    (scan b (l ++ r)).drop l.length = scan (seen b l) r := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => cases a <;> simp [scan, seen, ih]

private theorem seen_append (l r : List Accent) (b : Bool) :
    seen b (l ++ r) = seen (seen b l) r := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => cases a <;> simp [seen, ih]

def follows (l : List Accent) : Prop :=
  ∃ start n, l = start ++ .svarita :: List.replicate n .anudatta

private theorem seen_iff (l : List Accent) : seen false l = true ↔ follows l := by
  constructor
  · rw [← List.reverse_reverse l]
    generalize l.reverse = xs
    induction xs with
    | nil => simp [seen]
    | cons a t ih =>
      rw [List.reverse_cons, seen_append]
      cases a with
      | udatta => simp [seen]
      | svarita => exact fun _ => ⟨t.reverse, 0, rfl⟩
      | anudatta =>
        intro h
        obtain ⟨xs, n, hx⟩ := ih h
        exact ⟨xs, n + 1, by rw [hx, List.append_assoc, List.cons_append,
          List.replicate_succ']⟩
  · rintro ⟨xs, n, rfl⟩
    rw [seen_append, seen]
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, seen, ih]

def peak (xs : List Accent) : Prop :=
  xs.head? = some .udatta ∨ xs.head? = some .svarita

private theorem peak_iff (xs : List Accent) : peakNext xs = true ↔ peak xs := by
  match xs with
  | [] => simp [peakNext, peak]
  | a :: tail => cases a <;> simp [peakNext, peak]

def postSvarita (q : Site) : Prop :=
  q.sound = .anudatta ∧ follows q.left ∧ ¬ peak q.right ∧ q.proposal = .level

def prePeak (q : Site) : Prop :=
  q.sound = .anudatta ∧ peak q.right ∧ q.proposal = .sannatara

-- coverage: 1.2.39 | exactPost | Every low in an unbroken run after a svarita becomes level except immediately before an udātta or svarita.
-- reading: 1.2.39 | exactPost | Kāśikā on anudāttas in saṃhitā, at the output after the more specific 1.2.40 | A focused nucleus with both portions of its contiguous domain and proposed surface value | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactPost : RuleExact "1.2.39" (changedTo .level) postSvarita := by
  refine ⟨?_, ⟨⟨[.svarita,.anudatta], .anudatta, [], .level⟩, by decide⟩,
    ⟨⟨[.svarita,.anudatta], .anudatta, [.udatta], .level⟩, by decide⟩⟩
  intro q
  rw [postSvarita, ← seen_iff, ← peak_iff]
  simp only [changedTo, audible, scan_suffix, Bool.and_eq_true, beq_iff_eq]
  cases q.sound <;> cases seen false q.left <;> cases hp : peakNext q.right <;>
    simp +contextual [scan, hp, and_congr_right_iff]

-- coverage: 1.2.40 | exactPre | A low becomes sannatara exactly before an adjacent udātta or svarita, independently of its entire left context.
-- reading: 1.2.40 | exactPre | Kāśikā carries anudātta and imposes the immediate right accent, overriding post-svarita leveling | Both contiguous contexts and proposed realization of the current nucleus | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.40.htm
theorem exactPre : RuleExact "1.2.40" (changedTo .sannatara) prePeak := by
  refine ⟨?_, ⟨⟨[], .anudatta, [.svarita], .sannatara⟩, by decide⟩,
    ⟨⟨[], .anudatta, [.anudatta,.svarita], .sannatara⟩, by decide⟩⟩
  intro q
  rw [prePeak, ← peak_iff]
  simp only [changedTo, audible, scan_suffix, Bool.and_eq_true, beq_iff_eq]
  cases q.sound <;> cases seen false q.left <;> cases hp : peakNext q.right <;>
    simp +contextual [scan, hp, and_congr_right_iff]

/-! ## Affixes, compounds and their members

An indicator tag is the outcome of the prior it rules. The input for
apṛkta is the affix as delimited at the current grammatical stage.
An affixed word cannot pass by having an isolated final token.
-/

def silent (xs : List Segment) : Prop :=
  ∀ x ∈ xs, ∃ token, x = .indicator token

private theorem silent_iff (xs : List Segment) : silent xs ↔ residual xs = [] := by
  induction xs with
  | nil => simp [silent, residual]
  | cons x xs ih =>
    have split : silent (x :: xs) ↔ (∃ token, x = .indicator token) ∧ silent xs := by
      simp [silent]
    rw [split, ih]
    cases x <;> simp [residual]

def oneAudible (f : Form) : Prop :=
  ∃ before x after, f = .affix (before ++ .audible x :: after) ∧
    silent before ∧ silent after

private theorem findAudible (xs : List Segment) (x : Sound) (h : residual xs = [x]) :
    ∃ before after, xs = before ++ .audible x :: after ∧ silent before ∧ silent after := by
  induction xs with
  | nil => simp [residual] at h
  | cons seg xs ih =>
    cases seg with
    | audible token =>
      change token :: residual xs = [x] at h
      rw [List.cons.injEq] at h
      exact ⟨[], xs, by simp [h.1], by simp [silent], (silent_iff _).mpr h.2⟩
    | indicator token =>
      obtain ⟨l, r, eq, hl, hr⟩ := ih h
      exact ⟨.indicator token :: l, r, by rw [eq]; rfl, by simp [silent] at hl ⊢; exact hl, hr⟩

-- coverage: 1.2.41 | exactAprkta | An affix is apṛkta just when one audible segment is surrounded only by indicators, allowing either surrounding list to be empty.
-- reading: 1.2.41 | exactAprkta | Kāśikā's asahāya reading of eka as a solitary al on the affix itself | Delimited morphological object with prior indicatory marking on segments | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactAprkta : RuleExact "1.2.41" aprkta oneAudible := by
  refine ⟨?_, ⟨.affix [.indicator .k, .audible .v, .indicator .i, .indicator .n], by decide⟩,
    ⟨.suffixed (.simple 5) [.audible .v], by decide⟩⟩
  intro f
  rw [aprkta_iff]
  constructor
  · rintro ⟨xs, x, rfl, h⟩
    obtain ⟨l, r, he, hl, hr⟩ := findAudible xs x h
    exact ⟨l, x, r, by rw [he], hl, hr⟩
  · rintro ⟨l, x, r, rfl, hl, hr⟩
    refine ⟨_, x, rfl, ?_⟩
    rw [silent_iff] at hl hr
    have ap : residual (l ++ .audible x :: r) = residual l ++ x :: residual r := by
      simp [residual]
    rw [ap, hl, hr]
    rfl

/-- These are denotation identifiers on one already disambiguated
analysis. All immediate members are compared, with no upper bound on
arity. A compound designation comes from the compound rules. -/
structure Group where
  compound : Option Compound
  first : Nat
  second : Nat
  remaining : List Nat

def Group.members (q : Group) := q.first :: q.second :: q.remaining

def karmadharaya (q : Group) : Bool :=
  q.compound == some .tatpurusa && (q.second :: q.remaining).all (· == q.first)

def coreferential (q : Group) : Prop :=
  q.compound = some .tatpurusa ∧ ∃ d, ∀ x ∈ q.members, x = d

-- coverage: 1.2.42 | exactKarmadharaya | Exactly a tatpuruṣa whose immediate members all designate a common referent is a karmadhāraya.
-- reading: 1.2.42 | exactKarmadharaya | Kāśikā on common denotation internal to the compound, independent of agreement with an external word | Compound class and member denotations of the particular analysed reading | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.42.htm
theorem exactKarmadharaya : RuleExact "1.2.42" karmadharaya coreferential := by
  refine ⟨?_, ⟨⟨some .tatpurusa, 3, 3, []⟩, by decide⟩,
    ⟨⟨some .bahuvrihi, 3, 3, []⟩, by decide⟩⟩
  intro q
  simp only [karmadharaya, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, coreferential]
  apply and_congr_right
  intro _
  constructor
  · intro h
    refine ⟨q.first, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · exact h _ hz
  · rintro ⟨d, h⟩ z hz
    exact (h z (List.mem_cons_of_mem _ hz)).trans (h _ List.mem_cons_self).symm

/-- A rule's mentions associate its grammatical cases with the classes
of constituents those expressions actually denote. This allows a
nominatively cited class to denote an accusative in the paraphrase.
Expansion rows range over all licensed case pairs for this analysis,
including any alternatives. The first projection is the member at issue.
The two rules are independent grounds for upasarjana status. -/
inductive RuleKind where
  | compound | other
  deriving DecidableEq

structure MemberUse where
  source : RuleKind
  mentions : List (Vibhakti × List Nat)
  member : Nat
  expansions : List (Vibhakti × Vibhakti)
  purpose : Purpose

def nominated (q : MemberUse) : Bool :=
  q.source == .compound &&
    (q.mentions.filter (fun p => p.1 == .nom)).any (fun p => p.2.contains q.member)

def cited (q : MemberUse) : Prop :=
  q.source = .compound ∧ ∃ ids, (Vibhakti.nom, ids) ∈ q.mentions ∧ q.member ∈ ids

-- coverage: 1.2.43 | exactCitation | Upasarjana by nominative citation in a compounding rule is independent of the expansion cases and applies also for ordering.
-- reading: 1.2.43 | exactCitation | Kāśikā understands samāsa here as the rule prescribing compounding | Rule type and case-indexed denotations of its expressions, focused member and intended use | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactCitation : RuleExact "1.2.43" nominated cited := by
  refine ⟨?_, ⟨⟨.compound, [(.nom,[4])], 4, [(.acc,.nom)], .priorPlacement⟩, by decide⟩,
    ⟨⟨.compound, [(.acc,[4])], 4, [(.nom,.nom)], .priorPlacement⟩, by decide⟩⟩
  intro q
  simp only [nominated, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_filter,
    List.contains_iff_mem, cited]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨k, ids⟩, ⟨hm, he⟩, hx⟩
    change k = .nom at he
    subst k
    exact ⟨ids, hm, hx⟩
  · rintro ⟨ids, hm, hx⟩
    exact ⟨(.nom, ids), ⟨hm, rfl⟩, hx⟩

def constantColumn (xs : List Vibhakti) : Bool :=
  xs.all (fun x => some x == xs.head?)

private theorem constant_iff (xs : List Vibhakti) :
    constantColumn xs = true ↔ ∀ x ∈ xs, ∀ y ∈ xs, x = y := by
  simp only [constantColumn, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h x hx y hy
    exact Option.some.inj ((h _ hx).trans (h _ hy).symm)
  · intro h x hx
    cases xs with
    | nil => contradiction
    | cons y ys => simp [h _ hx y List.mem_cons_self]

def fixedMember (q : MemberUse) : Bool :=
  q.source == .compound && q.purpose != .priorPlacement &&
    constantColumn (q.expansions.map Prod.fst) && !constantColumn (q.expansions.map Prod.snd)

def invariantCase (q : MemberUse) : Prop :=
  q.source = .compound ∧ q.purpose = .other ∧
    (∀ a ∈ q.expansions, ∀ b ∈ q.expansions, a.1 = b.1) ∧
    ∃ a ∈ q.expansions, ∃ b ∈ q.expansions, a.2 ≠ b.2

-- coverage: 1.2.44 | exactFixed | A fixed case under variation of the partner yields the additional upasarjana licence for every purpose except prior placement.
-- reading: 1.2.44 | exactFixed | Kāśikā on invariance of the case while the other member varies, with pūrvanipāta excluded from this ground alone | The complete case relation of the expansion, compounding context and purpose of the designation | https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः
theorem exactFixed : RuleExact "1.2.44" fixedMember invariantCase := by
  refine ⟨?_, ⟨⟨.compound, [], 1, [(.abl,.nom),(.abl,.acc)], .other⟩, by decide⟩,
    ⟨⟨.compound, [], 1, [(.abl,.nom),(.abl,.acc)], .priorPlacement⟩, by decide⟩⟩
  intro q
  have use : (q.purpose != Purpose.priorPlacement) = true ↔ q.purpose = .other := by
    cases q.purpose <;> decide
  simp only [fixedMember, invariantCase, Bool.and_eq_true, Bool.not_eq_true', use,
    beq_iff_eq, and_assoc, constant_iff, ← Bool.not_eq_true]
  simp [List.mem_map, constant_iff]
  intro _ _ _
  constructor
  · rintro ⟨x, ⟨i, hi⟩, y, ⟨j, hj⟩, ne⟩
    exact ⟨i, x, hi, j, y, hj, ne⟩
  · rintro ⟨i, x, hi, j, y, hj, ne⟩
    exact ⟨x, ⟨i, hi⟩, y, ⟨j, hj⟩, ne⟩

/-! ## Two steps in prātipadika designation

We use the Laghu Siddhāntakaumudī's explicit exclusion of both an
affix and an affix-final expression in 1.2.45. A denotation may itself
be an absence. It need not exist in the world. The separate proposal
for non-denoting particles is outside this sūtra reading.

The lexical key denotes the whole analysed item at the current step,
so homophones and derived roots need not share a key. The kind and
placement of its outermost affix, or its analysis as a group, come
from the formation rules. Prefixal and internal positions matter here
because they do not make the result suffix-final. See the Nyāsa on
bahuc and akac. The compound restriction of 1.2.46 applies to
aggregates of words. An affix plus its base is not such an aggregate.

The first test is the general licence before the restriction on
meaningful aggregates. The second computes the extended definition
including that restriction, so even a meaningful sentence is excluded.
-/

inductive Kind where
  | krt | taddhita | other
  deriving DecidableEq

inductive Shape where
  | unextended
  | isolated (kind : Kind)
  | initial (kind : Kind)
  | internal (kind : Kind)
  | terminal (kind : Kind)
  | group (compound : Option Compound)
  deriving DecidableEq

structure Expression where
  lexicon : Lexicon
  key : Nat
  form : Shape

/-- Only the distinction between a free object, a suffix and a
suffix-final object matters to the basic lexical test. -/
def asForm (q : Expression) : Form :=
  match q.form with
  | .isolated _ => .affix []
  | .terminal _ => .suffixed (.simple q.key) []
  | _ => .simple q.key

def general (q : Expression) := basicStem q.lexicon (asForm q)

def denoting (q : Expression) : Prop :=
  (∃ meaning, (q.key, meaning) ∈ q.lexicon.senses) ∧
  q.key ∉ q.lexicon.rootKeys ∧
  (∀ k, q.form ≠ .isolated k) ∧ (∀ k, q.form ≠ .terminal k)

-- coverage: 1.2.45 | exactGeneralStem | The general prātipadika licence requires a denotation and excludes roots, isolated affixes and affix-final expressions.
-- reading: 1.2.45 | exactGeneralStem | Laghu Siddhāntakaumudī on apratyaya, before the group restriction of 1.2.46 and without the supplementary nipāta extension | Lexical sense relation, root membership and outer analysis of the whole expression | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.45.htm
theorem exactGeneralStem : RuleExact "1.2.45" general denoting := by
  refine ⟨?_, ⟨⟨⟨[1], [(2, 10)]⟩, 2, .unextended⟩, by decide⟩,
    ⟨⟨⟨[1], [(2, 10)]⟩, 2, .terminal .other⟩, by decide⟩⟩
  intro q
  rw [general, basicStem_iff]
  cases h : q.form <;> simp [asForm, denoting, h, ← exists_and_right]

def extended (q : Expression) : Bool :=
  match q.form with
  | .group c => c.isSome
  | .terminal k => [Kind.krt, .taddhita].contains k
  | _ => general q

def stem (q : Expression) : Prop :=
  (denoting q ∧ q.form ≠ .group none) ∨
  q.form = .terminal .krt ∨ q.form = .terminal .taddhita ∨
  ∃ c, q.form = .group (some c)

-- coverage: 1.2.46 | exactExtendedStem | Extend the general definition to kṛdantas, taddhitāntas and compounds and restrict word aggregates to compounds.
-- reading: 1.2.46 | exactExtendedStem | Kāśikā and Nyāsa take the affixes by tadanta and samāsa as niyama on word aggregates, preserving base-affix combinations | Outermost analysis including placement, affix class and compound status, with the lexical data for 1.2.45 | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.46.htm
theorem exactExtendedStem : RuleExact "1.2.46" extended stem := by
  refine ⟨?_, ⟨⟨⟨[], [(2, 10)]⟩, 2, .terminal .krt⟩, by decide⟩,
    ⟨⟨⟨[], [(2, 10)]⟩, 2, .group none⟩, by decide⟩⟩
  intro q
  cases h : q.form with
  | group c => cases c <;> simp [extended, stem, h]
  | terminal k => cases k <;> simp [extended, stem, denoting, h]
  | _ => simp [extended, stem, h, exactGeneralStem.iff_spec]

theorem sentence_exclusion :
    let sentence := Expression.mk ⟨[], [(2,10)]⟩ 2 (.group none)
    general sentence = true ∧ extended sentence = false ∧
    extended {sentence with form := .group (some .tatpurusa)} = true ∧
    extended {sentence with form := .isolated .taddhita} = false ∧
    extended {sentence with form := .internal .taddhita} = true := by decide

end Panini.Certified.Quantity
