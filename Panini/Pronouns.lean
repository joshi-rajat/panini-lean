import Std

/-!
# Sarvanāman in Aṣṭādhyāyī 1.1.27–36

The question is whether a *particular operation* may treat its base as
sarvanāman. We predict the available designations, before any inflection.
The Kāśikā distinguishes a task acting on jas (nominative plural) from
another task even when jas is present. See the counterexample with akac
at 1.1.32. At 1.1.28 it explicitly makes the earlier directional exception
to 1.1.29 optional. At 1.1.34–36 it presupposes the corresponding entries
in the sarvādi gaṇa, so those conditions matter even away from jas.

Sources and reading
* Kāśikāvṛtti on 1.1.27–36, including the gaṇa at 1.1.27 and examples
  https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/प्रथमः_पादः
  (the heading for the directional rule repeats 1.1.27 in this transcription).
* Mahābhāṣya and Bālamanoramā on 1.1.30, on the construction and paraphrase
  https://ashtadhyayi.github.io/sutra-details/?sutra=1.1.30
* Kāśikā and Bālamanoramā on the suffix tayap and the status of nema
  https://avg-sanskrit.org/sutras/1-1-33.html
* Nyāsa and Padamañjarī on 1.1.33 clarify where the Kāśikā's option
  applies. Ubhaya can count as a tayap derivative and still has obligatory
  designation, even for jas. Nyāsa restricts the option (vyavasthitavibhāṣā).
  Padamañjarī gives priority to the designation independent of case endings.
  We implement the first analysis by excluding ubhaya from the optional
  group. We do not derive its formation or the substitution in 5.2.44.
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.33.htm
  https://ashtadhyayi.com/padamanjari/2
  https://sanskritvidya.com/panini/1/1/33
* Numbering follows the sūtra text in
  https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

External inputs are an analysed lexeme and sense, the construction (including
its actual directional status), and the purpose of the designation query.
We assume a licit formation and reading. We do not infer these facts from
spelling. The lexical sample below is explicit. We consider the whole base
of a single, unnested compound ending in a qualified gaṇa member, plus the
1.1.30 paraphrase. We omit internal members, earlier compound histories,
analogical bahuvrīhis, names except the 1.1.34 control, and additional
vārttika cases such as purī and -tīya. This is a local ranking experiment.
Its numerical priorities are hypotheses about these cases alone.
-/

namespace Panini.Pronouns

/-- Unconditional entries of 1.1.27 in this sample. -/
inductive Core where
  | sarva | visva | anya | katara | katama | ubhaya
  deriving DecidableEq, Repr

/-- Optional readings of 1.1.33. Dvitaya is the tayap example.
Ubhaya is in Core for the reason explained above. -/
inductive First where
  | prathama | carama | dvitaya | alpa | ardha | katipaya | nema
  deriving DecidableEq, Repr

inductive Relative where
  | purva | para | avara | daksina | uttara | apara | adhara
  deriving DecidableEq, Repr

inductive SvaSense where
  | own | kinsman | wealth
  deriving DecidableEq, Repr

/-- The garment sense is paridhānīya, excluding a covering cast over one. -/
inductive AntaraSense where
  | external | lowerGarment | middle
  deriving DecidableEq, Repr

inductive Stem where
  | core (w : Core)
  | first (w : First)
  | relative (w : Relative) (vyavastha isName : Bool)
  | sva (sense : SvaSense)
  | antara (sense : AntaraSense)
  deriving DecidableEq, Repr

/-- 1.1.27 with the three gaṇasūtras. Vyavasthā means that the relation
is determined with reference to a limit. The lexeme alone does not decide it. -/
def Stem.sarvadi : Stem → Bool
  | .core _ => true
  | .first w => w == .nema
  | .relative _ ordered name => ordered && !name
  | .sva s => s == .own
  | .antara s => s == .external || s == .lowerGarment

inductive Construction where
  | bahuvrihi (directional : Bool)
  /-- The instrumental construction of 2.1.31 only, including its
  expanded phrase (māsena pūrva-). This excludes 2.1.32. -/
  | trtiya (expanded : Bool)
  | dvandva
  deriving DecidableEq, Repr

inductive Base where
  | single (stem : Stem)
  | withFinal (c : Construction) (stem : Stem) (listed : stem.sarvadi = true)
  deriving Repr

inductive Task where
  | jas | other
  deriving DecidableEq, Repr

inductive Rule where
  | r27 | r28 | r29 | r30 | r31 | r32 | r33 | r34 | r35 | r36
  deriving DecidableEq, Repr

open Rule

/-- 1.1.33 drops the dvandva condition of 1.1.32. It can activate even
without membership in the gaṇa. The last three rules require the sense
restrictions already built into that membership test. -/
def jasRules (s : Stem) : List Rule :=
  match s with
  | .core _ => []
  | .first _ => [r33]
  | .relative .. => if s.sarvadi then [r34] else []
  | .sva _ => if s.sarvadi then [r35] else []
  | .antara _ => if s.sarvadi then [r36] else []

/-- Keep the general rule, the prohibition and any exception together.
In particular, 1.1.29 is still a competitor in a directional bahuvrīhi.
The order in these lists confers no priority. -/
def candidates (b : Base) (t : Task) : List Rule :=
  match b with
  | .single s =>
    (if s.sarvadi then [r27] else []) ++ (if t == .jas then jasRules s else [])
  | .withFinal (.bahuvrihi directional) _ _ =>
    [r27, r29] ++ (if directional then [r28] else [])
  | .withFinal (.trtiya _) _ _ => [r27, r30]
  | .withFinal .dvandva _ _ => [r27, r31] ++ (if t == .jas then [r32] else [])

/-- `true` is designation and `false` is absence of designation. -/
def allows : Rule → Bool → Bool
  | r27, marked => marked
  | r29, marked | r30, marked | r31, marked => !marked
  | _, _ => true

abbrev Priority := Rule → Nat

/-- Keep every highest-scoring rule, including tied ones. -/
def winners (p : Priority) (rs : List Rule) : List Rule :=
  rs.filter fun r => rs.all fun s => p s ≤ p r

/-- Return the union of the winners' allowed answers, with no duplicates.
An empty candidate list leaves the base undesignated. -/
def alternatives (p : Priority) (rs : List Rule) : List Bool :=
  if rs.isEmpty then [false]
  else [true, false].filter fun marked => (winners p rs).any fun r => allows r marked

def outcomes (p : Priority) (b : Base) (t : Task) : List Bool :=
  alternatives p (candidates b t)

/-- Independent specification of the accepted readings, with no scores.
The option at 1.1.28 applies even away from jas. In contrast the option
at 1.1.32 is confined to work on jas. -/
def reading (b : Base) (t : Task) : List Bool :=
  match b with
  | .single s =>
    match s, t with
    | .core _, _ => [true]
    | .first _, .jas => [true, false]
    | _, .jas => if s.sarvadi then [true, false] else [false]
    | _, .other => [s.sarvadi]
  | .withFinal (.bahuvrihi directional) _ _ =>
    if directional then [true, false] else [false]
  | .withFinal (.trtiya _) _ _ => [false]
  | .withFinal .dvandva _ _ => if t == .jas then [true, false] else [false]

def Fits (p : Priority) : Prop := ∀ b t, outcomes p b t = reading b t

/-- A prohibition must strictly beat the default, whereas an optional
rule can tie because its answers already contain the competing answer. -/
structure Constraints (p : Priority) : Prop where
  bahuvrihi : p r27 < p r29
  directional : p r29 ≤ p r28
  trtiya : p r27 < p r30
  dvandva : p r27 < p r31
  dvandvaJas : p r31 ≤ p r32
  first : p r27 ≤ p r33
  relative : p r27 ≤ p r34
  sva : p r27 ≤ p r35
  antara : p r27 ≤ p r36

private theorem ban_iff (p : Priority) (r : Rule)
    (ban : ∀ b, allows r b = !b) :
    alternatives p [r27, r] = [false] ↔ p r27 < p r := by
  rcases Nat.lt_trichotomy (p r27) (p r) with h | h | h
  · simp [alternatives, winners, List.filter_cons, Nat.le_of_lt h, Nat.not_le_of_lt h, ban, h]
  · simp [alternatives, winners, List.filter_cons, h, allows]
  · simp [alternatives, winners, List.filter_cons, Nat.le_of_lt h, Nat.not_le_of_lt h,
      allows, Nat.not_lt_of_ge (Nat.le_of_lt h)]

private theorem option_iff (p : Priority) (r : Rule)
    (opt : ∀ b, allows r b = true) :
    alternatives p [r27, r] = [true, false] ↔ p r27 ≤ p r := by
  rcases Nat.lt_trichotomy (p r27) (p r) with h | h | h
  · simp [alternatives, winners, List.filter_cons, Nat.le_of_lt h, Nat.not_le_of_lt h, opt]
  · have base : ∀ b, allows r27 b = b := fun _ => rfl
    simp [alternatives, winners, List.filter_cons, h, opt, base]
  · simp [alternatives, winners, List.filter_cons, Nat.le_of_lt h, Nat.not_le_of_lt h, allows]

private theorem restore_iff (p : Priority) (r o : Rule)
    (ban : ∀ b, allows r b = !b) (opt : ∀ b, allows o b = true) (beats : p r27 < p r) :
    alternatives p [r27, r, o] = [true, false] ↔ p r ≤ p o := by
  rcases Nat.lt_trichotomy (p r) (p o) with h | h | h
  · simp [alternatives, winners, List.filter_cons, Nat.le_of_lt beats, Nat.not_le_of_lt beats,
      Nat.le_of_lt h, Nat.not_le_of_lt h, Nat.le_of_lt (Nat.lt_trans beats h), opt]
  · have h' := Nat.lt_of_lt_of_eq beats h
    simp [alternatives, winners, List.filter_cons, h, Nat.le_of_lt h', Nat.not_le_of_lt h',
      ban, opt]
  · simp [alternatives, winners, List.filter_cons, Nat.le_of_lt beats, Nat.not_le_of_lt beats,
      Nat.le_of_lt h, Nat.not_le_of_lt h, ban]

private def purva : Stem := .relative .purva true false

/-- Nine observations suffice to recover all the inequalities. The witness
for 1.1.33 is nema, since prathama would not compete with 1.1.27. -/
theorem constraints_of_fits {p : Priority} (h : Fits p) : Constraints p := by
  have hb := (ban_iff p r29 (fun _ => rfl)).mp
    (h (.withFinal (.bahuvrihi false) (.core .visva) rfl) .other)
  have hd := (ban_iff p r31 (fun _ => rfl)).mp
    (h (.withFinal .dvandva (.core .katama) rfl) .other)
  exact ⟨hb,
    (restore_iff p r29 r28 (fun _ => rfl) (fun _ => rfl) hb).mp
      (h (.withFinal (.bahuvrihi true) purva rfl) .other),
    (ban_iff p r30 (fun _ => rfl)).mp (h (.withFinal (.trtiya false) purva rfl) .other),
    hd,
    (restore_iff p r31 r32 (fun _ => rfl) (fun _ => rfl) hd).mp
      (h (.withFinal .dvandva (.core .katama) rfl) .jas),
    (option_iff p r33 (fun _ => rfl)).mp (h (.single (.first .nema)) .jas),
    (option_iff p r34 (fun _ => rfl)).mp (h (.single purva) .jas),
    (option_iff p r35 (fun _ => rfl)).mp (h (.single (.sva .own)) .jas),
    (option_iff p r36 (fun _ => rfl)).mp (h (.single (.antara .external)) .jas)⟩

private theorem qualified (p : Priority) (r : Rule) (member : Bool)
    (opt : ∀ b, allows r b = true) (le : p r27 ≤ p r) :
    alternatives p ((if member then [r27] else []) ++ (if member then [r] else [])) =
      (if member then [true, false] else [false]) := by
  cases member
  · rfl
  · exact (option_iff p r opt).mpr le

/-- Conversely the inequalities suffice on every represented input,
including senses that fail the gaṇa tests and the unlisted dvitaya. -/
theorem fits_of_constraints {p : Priority} (h : Constraints p) : Fits p := by
  intro b t
  cases b with
  | withFinal c s hs =>
    cases c with
    | bahuvrihi directional =>
      cases directional
      · exact (ban_iff p r29 (fun _ => rfl)).mpr h.bahuvrihi
      · exact (restore_iff p r29 r28 (fun _ => rfl) (fun _ => rfl) h.bahuvrihi).mpr h.directional
    | trtiya _ => exact (ban_iff p r30 (fun _ => rfl)).mpr h.trtiya
    | dvandva =>
      cases t
      · exact (restore_iff p r31 r32 (fun _ => rfl) (fun _ => rfl) h.dvandva).mpr h.dvandvaJas
      · exact (ban_iff p r31 (fun _ => rfl)).mpr h.dvandva
  | single s =>
    cases t with
    | other =>
      have eq : reading (.single s) .other = [s.sarvadi] := by cases s <;> rfl
      rw [eq]
      change alternatives p ((if s.sarvadi then [r27] else []) ++ []) = [s.sarvadi]
      cases s.sarvadi <;> simp [alternatives, winners, allows]
    | jas =>
      cases s with
      | core _ =>
        change alternatives p [r27] = [true]
        simp [alternatives, winners, allows]
      | first w =>
        change alternatives p ((if (Stem.first w).sarvadi then [r27] else []) ++ [r33]) =
          [true, false]
        cases (Stem.first w).sarvadi
        · simp [alternatives, winners, allows]
        · exact (option_iff p r33 (fun _ => rfl)).mpr h.first
      | relative w v n =>
        exact qualified p r34 (Stem.relative w v n).sarvadi (fun _ => rfl) h.relative
      | sva x => exact qualified p r35 (Stem.sva x).sarvadi (fun _ => rfl) h.sva
      | antara x => exact qualified p r36 (Stem.antara x).sarvadi (fun _ => rfl) h.antara

theorem priority_iff (p : Priority) : Fits p ↔ Constraints p :=
  ⟨constraints_of_fits, fits_of_constraints⟩

/-! ## Two extensions and a counterexample to raw textual order -/

def layered : Priority
  | r27 => 0
  | r29 | r30 | r31 => 1
  | _ => 2

def tied : Priority
  | r29 | r30 | r31 | r28 | r32 => 1
  | _ => 0

theorem layered_fits : Fits layered := by
  apply fits_of_constraints
  constructor <;> decide

theorem tied_fits : Fits tied := by
  apply fits_of_constraints
  constructor <;> decide

/-- In the directional case both rankings allow both readings, although
only one ranking retains the prohibition among its winners. No designation
query in the fragment can distinguish these rankings. -/
theorem hidden_tie :
    (∀ b t, outcomes layered b t = outcomes tied b t) ∧
    winners layered [r27, r29, r28] = [r28] ∧
    winners tied [r27, r29, r28] = [r29, r28] := by
  exact ⟨fun b t => (layered_fits b t).trans (tied_fits b t).symm, by decide⟩

/-- Any strict preference for the later rule in the 1.1.28–29 pair
loses the directional option, e.g. the pronominal treatment of uttarapūrvā. -/
theorem later_fails {p : Priority} (h : p r28 < p r29) : ¬ Fits p := by
  intro fit
  exact (Nat.not_le_of_lt h) (constraints_of_fits fit).directional

/-! ## Consequences for the executable ranking -/

-- coverage: 1.1.27 | single_other | Sampled sarvādi entries with sense conditions, outside work on jas.
theorem single_other (s : Stem) :
    outcomes layered (.single s) .other = [s.sarvadi] := by
  rw [layered_fits]
  cases s <;> rfl

-- coverage: 1.1.28 | bahuvrihi | Directional bahuvrīhis ending in a qualified member permit both choices.
-- coverage: 1.1.29 | bahuvrihi | The prohibition applies to ordinary unnested bahuvrīhis in the sample.
theorem bahuvrihi (s : Stem) (h : s.sarvadi = true) (directional : Bool) (t : Task) :
    outcomes layered (.withFinal (.bahuvrihi directional) s h) t =
      (if directional then [true, false] else [false]) :=
  layered_fits _ _

-- coverage: 1.1.30 | trtiya | Instrumental construction of 2.1.31 and its expanded phrase only.
theorem trtiya (s : Stem) (h : s.sarvadi = true) (expanded : Bool) (t : Task) :
    outcomes layered (.withFinal (.trtiya expanded) s h) t = [false] :=
  layered_fits _ _

-- coverage: 1.1.31 | dvandva | Qualified dvandva as a whole loses the designation outside work on jas.
-- coverage: 1.1.32 | dvandva | Both choices for a dvandva only for work on jas itself.
theorem dvandva (s : Stem) (h : s.sarvadi = true) (t : Task) :
    outcomes layered (.withFinal .dvandva s h) t =
      (if t == .jas then [true, false] else [false]) :=
  layered_fits _ _

-- coverage: 1.1.33 | first_jas | The six named stems and tayap example dvitaya, excluding ubhaya per Nyāsa.
theorem first_jas (w : First) :
    outcomes layered (.single (.first w)) .jas = [true, false] :=
  layered_fits _ _

theorem ubhaya_obligatory (t : Task) :
    outcomes layered (.single (.core .ubhaya)) t = [true] := by
  cases t <;> decide

/-- Letting 1.1.33 compete unconditionally on ubhaya cannot be repaired
by any fixed scores fitting nema. The two would have identical candidates. -/
theorem ubhaya_requires_distinction {p : Priority} (h : Fits p) :
    alternatives p [r27, r33] ≠ reading (.single (.core .ubhaya)) .jas := by
  have hn : alternatives p [r27, r33] = [true, false] := h (.single (.first .nema)) .jas
  rw [hn]
  decide

-- coverage: 1.1.34 | relative_jas_iff | The seven stems with supplied vyavasthā and name status.
theorem relative_jas_iff (w : Relative) (ordered name : Bool) :
    outcomes layered (.single (.relative w ordered name)) .jas = [true, false] ↔
      ordered = true ∧ name = false := by
  rw [layered_fits]
  cases ordered <;> cases name <;> simp [reading, Stem.sarvadi]

-- coverage: 1.1.35 | sva_jas_iff | Own versus kin and wealth readings of sva.
theorem sva_jas_iff (s : SvaSense) :
    outcomes layered (.single (.sva s)) .jas = [true, false] ↔
      s ≠ .kinsman ∧ s ≠ .wealth := by
  rw [layered_fits]
  cases s <;> decide

-- coverage: 1.1.36 | antara_jas_iff | External and lower garment senses versus the middle sense.
theorem antara_jas_iff (s : AntaraSense) :
    outcomes layered (.single (.antara s)) .jas = [true, false] ↔
      s = .external ∨ s = .lowerGarment := by
  rw [layered_fits]
  cases s <;> decide

/-- Nema and prathama agree at jas and have opposite defaults elsewhere.
The lexical difference is invisible to a test on jas alone. -/
theorem nema_prathama :
    outcomes layered (.single (.first .nema)) .jas =
      outcomes layered (.single (.first .prathama)) .jas ∧
    outcomes layered (.single (.first .nema)) .other = [true] ∧
    outcomes layered (.single (.first .prathama)) .other = [false] := by decide

/-- The Kāśikā's controls include dakṣiṇa in the sense 'skilled',
Uttara in the name Uttara Kurus and antara denoting a middle region. -/
theorem excluded_readings (t : Task) :
    outcomes layered (.single (.relative .daksina false false)) t = [false] ∧
    outcomes layered (.single (.relative .uttara true true)) t = [false] ∧
    outcomes layered (.single (.sva .kinsman)) t = [false] ∧
    outcomes layered (.single (.sva .wealth)) t = [false] ∧
    outcomes layered (.single (.antara .middle)) t = [false] := by
  cases t <;> decide

end Panini.Pronouns
