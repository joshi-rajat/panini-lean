import Panini.Table

/-!
# Local operations for Aṣṭādhyāyī 1.2.26–45

Primary reading: Jayāditya and Vāmana, Kāśikāvṛtti ad 1.2.26–45,
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/02/
Sūtrapāṭha: https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
The paths below operate on previously analysed material. They neither infer a
morphological analysis from spelling nor resolve the whole grammar's priorities.
-/

namespace Panini.Batch.B006

/-! ## 1.2.26

Inputs are a root in Śivasūtra representatives (vowel length abstracted away),
an affix identity and the actual presence of iṭ. The two results are effective
k-it status choices. An empty list means this rule makes no decision.
Compare https://sanskritdictionary.com/panini/1-2-26.
-/

inductive Following where
  | ktva | san | other
  deriving DecidableEq, Repr

def kitChoices (root : List Sound) (affix : Following) (withIt : Bool) : List Bool :=
  match root.head?, root.reverse with
  | some first, last :: penult :: _ =>
    if first ∈ decode .h 14 ∧ last ∈ decode .r 14 ∧
        penult ∈ [Sound.i, .u] ∧ affix ∈ [Following.ktva, .san] ∧ withIt
    then [true, false] else []
  | _, _ => []

-- coverage: 1.2.26 | optionalKit | Compute both k-it choices from the two edges and penultimate of a projected root of length at least three, the affix and iṭ.
theorem optionalKit (first penult last : Sound) (middle : List Sound)
    (affix : Following) (withIt : Bool) :
    kitChoices ((first :: middle) ++ [penult, last]) affix withIt = [true, false] ↔
    first ∈ decode .h 14 ∧ last ∈ decode .r 14 ∧
      (penult = .i ∨ penult = .u) ∧ (affix = .ktva ∨ affix = .san) ∧ withIt = true := by
  simp [kitChoices, List.reverse_append, List.reverse_cons]

/-- The Kāśikā contrasts dyut and likh with failed endings, initial vowels
and absence of iṭ. The verdict concerns the local licence alone. -/
theorem kitExamples :
    kitChoices [.d, .y, .u, .t] .san true = [true, false] ∧
    kitChoices [.l, .i, .kh] .ktva true = [true, false] ∧
    kitChoices [.d, .i, .v] .ktva true = [] ∧
    kitChoices [.i, .«ṣ»] .ktva true = [] ∧
    kitChoices [.bh, .u, .j] .san false = [] ∧
    kitChoices [.v, .«ṛ», .t] .ktva true = [] := by decide

/-! ## 1.2.27–32

Quantity is measured in whole mātrās. The contour is sampled in half-mātrās
on a single vowel. High and low are relative articulatory registers, independent
of loudness. We use the Kāśikā's low remainder for svarita, omitting the variant
with a level ending. The candidate site for a named quantity is supplied.
Realization concerns timing and accent only, leaving vowel quality unresolved.
-/

inductive Quantity where
  | hrasva | dirgha | pluta
  deriving DecidableEq, Repr

def matras : Quantity → Nat
  | .hrasva => 1
  | .dirgha => 2
  | .pluta => 3

def quantityAt (site : Sound) (n : Nat) : Option Quantity :=
  if site ∈ decode .a 4 then
    match n with
    | 1 => some .hrasva
    | 2 => some .dirgha
    | 3 => some .pluta
    | _ => none
  else none

-- coverage: 1.2.27 | quantityAt_iff | Classify integral durations on single sound representatives and reject consonants or durations outside one to three mātrās.
theorem quantityAt_iff (site : Sound) (n : Nat) (q : Quantity) :
    quantityAt site n = some q ↔ site ∈ decode .a 4 ∧ n = matras q := by
  by_cases h : site ∈ decode .a 4
  · match n with
    | 0 | 1 | 2 | 3 | _ + 4 => cases q <;> simp [quantityAt, h, matras]
  · simp [quantityAt, h]

inductive Accent where
  | udatta | anudatta | svarita
  deriving DecidableEq, Repr

inductive Register where
  | high | low
  deriving DecidableEq, Repr

def contour (q : Quantity) : Accent → List Register
  | .udatta => List.replicate (2 * matras q) .high
  | .anudatta => List.replicate (2 * matras q) .low
  | .svarita => .high :: List.replicate (2 * matras q - 1) .low

def retime (site : Sound) (q : Quantity) (a : Accent) : Option (List Register) :=
  if site ∈ decode .a 4 then some (contour q a) else none

-- coverage: 1.2.28 | namedQuantitySite | Applying a quantity request to a supplied site yields the requested duration exactly at a vowel site.
theorem namedQuantitySite (site : Sound) (q : Quantity) (a : Accent) :
    (retime site q a).map List.length = some (2 * matras q) ↔ site ∈ decode .a 4 := by
  have dur : (contour q a).length = 2 * matras q := by cases q <;> cases a <;> decide
  by_cases h : site ∈ decode .a 4 <;> simp [retime, h, dur]

/-- Parse the registers within one vowel. Quantity is checked independently. -/
def parseContour : List Register → Option Accent
  | [] => none
  | .low :: rest => if rest.all (· == .low) then some .anudatta else none
  | .high :: rest =>
    if rest.all (· == .high) then some .udatta
    else if rest.all (· == .low) then some .svarita else none

def readAccent (site : Sound) (xs : List Register) : Option Accent :=
  if site ∈ decode .a 4 then parseContour xs else none

-- coverage: 1.2.29 | highReading | For each allowed duration a uniformly high half-mātrā trace reads as udātta exactly on vowel representatives.
theorem highReading (site : Sound) (q : Quantity) :
    readAccent site (List.replicate (2 * matras q) .high) = some .udatta ↔ site ∈ decode .a 4 := by
  have h : parseContour (List.replicate (2 * matras q) .high) = some .udatta := by
    cases q <;> decide
  simp [readAccent, h]

-- coverage: 1.2.30 | lowReading | For each allowed duration a uniformly low half-mātrā trace reads as anudātta exactly on vowel representatives.
theorem lowReading (site : Sound) (q : Quantity) :
    readAccent site (List.replicate (2 * matras q) .low) = some .anudatta ↔ site ∈ decode .a 4 := by
  have h : parseContour (List.replicate (2 * matras q) .low) = some .anudatta := by
    cases q <;> decide
  simp [readAccent, h]

-- coverage: 1.2.31 | combinedReading | A single high sample followed by the low remainder is recognized as svarita on one vowel, for all three durations.
theorem combinedReading (site : Sound) (q : Quantity) :
    readAccent site (.high :: List.replicate (2 * matras q - 1) .low) = some .svarita ↔
    site ∈ decode .a 4 := by
  have h : parseContour (.high :: List.replicate (2 * matras q - 1) .low) = some .svarita := by
    cases q <;> decide
  simp [readAccent, h]

-- coverage: 1.2.32 | svaritaTiming | The first and only high half-mātrā is followed by one, three or five low samples and the full duration is preserved.
theorem svaritaTiming (q : Quantity) :
    (contour q .svarita).head? = some .high ∧
    (contour q .svarita).count .high = 1 ∧
    (contour q .svarita).count .low = 2 * matras q - 1 ∧
    (contour q .svarita).length = 2 * matras q := by
  cases q <;> decide

theorem accentRoundTrip (site : Sound) (q : Quantity) (a : Accent) :
    (retime site q a).bind (readAccent site) = some a ↔ site ∈ decode .a 4 := by
  by_cases h : site ∈ decode .a 4
  · simp only [retime, if_pos h, Option.bind_some, iff_true_intro h, iff_true]
    cases a
    · exact (highReading site q).mpr h
    · exact (lowReading site q).mpr h
    · exact (combinedReading site q).mpr h
  · simp [retime, h]

theorem contourBoundaries :
    quantityAt .t 1 = none ∧ quantityAt .i 4 = none ∧
    retime .t .pluta .udatta = none ∧
    readAccent .i [.low, .high] = none ∧
    readAccent .i [.high, .low, .high, .low] = none := by decide

/-! ## 1.2.33–38

One input is a whole utterance or the relevant recitation unit. A distant
address is identified pragmatically, with no singular-ending restriction.
The Kāśikā takes 1.2.35 to concern the ritual vauṣaṭ cry and allows the
1.2.36 alternative at Vedic study. Its note on school-specific conventions
is outside this model. Subrahmaṇyā has its own case, taking precedence in
both study and performance. Lexical tagging applies to each vocalic nucleus.
We record the elevated cry globally, without assigning each vowel a height.
-/

inductive Rite where
  | ordinary | japa | nyunkha | saman | vausat
  deriving DecidableEq, Repr

inductive Occasion where
  | speech (address distant : Bool)
  | sacrifice (part : Rite)
  | study
  | subrahmanya
  deriving DecidableEq, Repr

inductive WordTag where
  | deva | brahman | other
  deriving DecidableEq, Repr

abbrev Nucleus := WordTag × Accent

inductive Reading where
  | distinct (xs : List Accent)
  | level (count : Nat)
  | elevatedCry
  deriving DecidableEq, Repr

def formulaAccent : Nucleus → Accent
  | (.deva, .svarita) | (.brahman, .svarita) => .anudatta
  | (.other, .svarita) => .udatta
  | (_, a) => a

def readings (occasion : Occasion) (xs : List Nucleus) : List Reading :=
  let flat := Reading.level xs.length
  let original := Reading.distinct (xs.map Prod.snd)
  match occasion with
  | .speech address distant => if address && distant then [flat] else [original]
  | .sacrifice part =>
    if part ∈ [Rite.japa, .nyunkha, .saman] then [original]
    else if part = .vausat then [flat, .elevatedCry] else [flat]
  | .study => [original, flat]
  | .subrahmanya => [.distinct (xs.map formulaAccent)]

-- coverage: 1.2.33 | distantCall | In the ordinary speech branch a whole utterance is flattened exactly for distant address.
theorem distantCall (address distant : Bool) (xs : List Nucleus) :
    readings (.speech address distant) xs = [.level xs.length] ↔
    address = true ∧ distant = true := by
  cases address <;> cases distant <;> simp [readings]

-- coverage: 1.2.34 | ritualExceptions | Determine when the sacrifice branch admits a level reading and preserve the input accents in each excluded class.
theorem ritualExceptions (part : Rite) (xs : List Nucleus) :
    (.level xs.length ∈ readings (.sacrifice part) xs ↔
      part ≠ .japa ∧ part ≠ .nyunkha ∧ part ≠ .saman) ∧
    (readings (.sacrifice part) xs = [.distinct (xs.map Prod.snd)] ↔
      part = .japa ∨ part = .nyunkha ∨ part = .saman) := by
  cases part <;> simp [readings]

-- coverage: 1.2.35 | vausatChoice | The extra raised reading coexists with the level option only for the ritual vauṣaṭ in these contexts.
theorem vausatChoice (occasion : Occasion) (xs : List Nucleus) :
    (.elevatedCry ∈ readings occasion xs ∧ .level xs.length ∈ readings occasion xs) ↔
    occasion = .sacrifice .vausat := by
  cases occasion with
  | sacrifice part => cases part <;> simp [readings]
  | speech address distant => cases address <;> cases distant <;> simp [readings]
  | _ => simp [readings]

-- coverage: 1.2.36 | studyChoice | The choice between level and original accentuation is unique to ordinary Vedic study among the supplied occasions.
theorem studyChoice (occasion : Occasion) (xs : List Nucleus) :
    (.distinct (xs.map Prod.snd) ∈ readings occasion xs ∧
      .level xs.length ∈ readings occasion xs) ↔ occasion = .study := by
  cases occasion with
  | sacrifice part => cases part <;> simp [readings]
  | speech address distant => cases address <;> cases distant <;> simp [readings]
  | _ => simp [readings]

-- coverage: 1.2.37 | formulaOverride | The Subrahmaṇyā pass has no level alternative, removes every svarita and raises it outside the two exceptional words.
theorem formulaOverride (xs : List Nucleus) :
    (.level xs.length ∉ readings .subrahmanya xs) ∧
    (.svarita ∉ xs.map formulaAccent) ∧
    (formulaAccent (.other, .svarita) = .udatta) := by
  refine ⟨by simp [readings], ?_, rfl⟩
  intro h
  obtain ⟨⟨tag, a⟩, _, eq⟩ := List.mem_map.mp h
  cases tag <;> cases a <;> contradiction

-- coverage: 1.2.38 | formulaException | A new anudātta is created exactly at a svarita tagged deva or brahman in the Subrahmaṇyā pass.
theorem formulaException (tag : WordTag) (a : Accent) :
    (formulaAccent (tag, a) = .anudatta ∧ a ≠ .anudatta) ↔
    a = .svarita ∧ (tag = .deva ∨ tag = .brahman) := by
  cases tag <;> cases a <;> decide

theorem mixedFormula :
    readings .subrahmanya [(.other, .svarita), (.deva, .udatta),
      (.deva, .svarita), (.brahman, .svarita), (.other, .anudatta)] =
    [.distinct [.udatta, .udatta, .anudatta, .anudatta, .anudatta]] := by decide

/-! ## 1.2.39–40

A domain is one continuous line of already accented nuclei. Each break
resets the scan. Svarita formation itself (e.g. 8.4.66) is upstream. The
flag tracks a svarita followed so far only by anudāttas. The immediate
right context takes precedence on the last low before a new accent.
This local pass is separate from the whole-utterance choices above.
-/

inductive Surface where
  | keep (a : Accent)
  | level
  | sannatara
  deriving DecidableEq, Repr

def peakNext : List Accent → Bool
  | .udatta :: _ | .svarita :: _ => true
  | _ => false

def scan (afterSvarita : Bool) : List Accent → List Surface
  | [] => []
  | .udatta :: xs => .keep .udatta :: scan false xs
  | .svarita :: xs => .keep .svarita :: scan true xs
  | .anudatta :: xs =>
    (if peakNext xs then .sannatara
     else if afterSvarita then .level else .keep .anudatta) :: scan afterSvarita xs

def readDomains (domains : List (List Accent)) : List Surface :=
  domains.flatMap (scan false)

theorem scanPreservesSize (flag : Bool) (xs : List Accent) :
    (scan flag xs).length = xs.length := by
  induction xs generalizing flag with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [scan, ih]

-- coverage: 1.2.39 | levelRun | Every anudātta in a domain-final run of arbitrary length after a svarita becomes level.
theorem levelRun (flag : Bool) (n : Nat) :
    scan flag (.svarita :: List.replicate n .anudatta) =
      .keep .svarita :: List.replicate n .level := by
  rw [scan]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, scan, ih]
    cases n <;> rfl

theorem lowerImmediate (flag : Bool) (a : Accent) (rest : List Accent) :
    (scan flag (.anudatta :: a :: rest)).head? = some .sannatara ↔
      a = .udatta ∨ a = .svarita := by
  cases a <;> cases flag <;> simp [scan, peakNext]

-- coverage: 1.2.40 | lowerLastLow | When another udātta or svarita follows a nonempty post-svarita low run, only its last low is sannatara and the others are level.
theorem lowerLastLow (n : Nat) (peak : Accent) (rest : List Accent)
    (h : peak = .udatta ∨ peak = .svarita) :
    scan true (List.replicate (n + 1) .anudatta ++ peak :: rest) =
      List.replicate n .level ++ .sannatara :: scan true (peak :: rest) := by
  induction n with
  | zero => rcases h with rfl | rfl <;> rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, scan, ih]
    simp [List.replicate_succ, peakNext]

theorem domainBoundaries :
    readDomains [[.svarita, .anudatta, .anudatta, .udatta]] =
      [.keep .svarita, .level, .sannatara, .keep .udatta] ∧
    readDomains [[.svarita], [.anudatta, .anudatta], [.udatta]] =
      [.keep .svarita, .keep .anudatta, .keep .anudatta, .keep .udatta] := by decide

/-! ## 1.2.41 and 1.2.45

A lexeme key refers to one analysed base, so homonyms may have separate
keys. A sense relation supplies denotations. A root list is independent of
that relation. Affixes have already been marked for indicatory sounds.
Only the basic route to prātipadika is tested, excluding particles without
a sense and the additional routes in 1.2.46. The exclusion of suffix-final
forms follows the Laghu Siddhānta Kaumudī 115:
https://ashtadhyayi.com/sudha/5
-/

inductive Segment where
  | audible (sound : Sound)
  | indicator (sound : Sound)
  deriving DecidableEq, Repr

def residual (segments : List Segment) : List Sound :=
  segments.filterMap fun seg => match seg with
    | .audible sound => some sound
    | .indicator _ => none

inductive Form where
  | simple (lexeme : Nat)
  | affix (segments : List Segment)
  | suffixed (base : Form) (ending : List Segment)
  deriving DecidableEq, Repr

def aprkta : Form → Bool
  | .affix segments => (residual segments).length == 1
  | _ => false

-- coverage: 1.2.41 | aprkta_iff | After indicatory sounds are removed, exactly a standalone suffix with a single surviving phoneme receives apṛkta.
theorem aprkta_iff (form : Form) :
    aprkta form = true ↔
      ∃ segments sound, form = .affix segments ∧ residual segments = [sound] := by
  cases form <;> simp [aprkta, List.length_eq_one_iff]

theorem affixBoundaries :
    aprkta (.affix [.indicator .k, .audible .v, .indicator .i, .indicator .n]) = true ∧
    aprkta (.affix [.indicator .k]) = false ∧
    aprkta (.affix [.audible .v, .audible .i]) = false ∧
    aprkta (.suffixed (.simple 1) [.audible .v]) = false := by decide

structure Lexicon where
  rootKeys : List Nat
  senses : List (Nat × Nat)
  deriving Repr

def basicStem (lex : Lexicon) : Form → Bool
  | .simple key =>
    lex.senses.any (fun pair => pair.1 == key) && !(lex.rootKeys.contains key)
  | _ => false

-- coverage: 1.2.45 | basicStem_iff | The basic route accepts a simple lexeme with a denotation and no root entry, excluding suffixes and suffix-final forms.
theorem basicStem_iff (lex : Lexicon) (form : Form) :
    basicStem lex form = true ↔
    ∃ key denotation, form = .simple key ∧ (key, denotation) ∈ lex.senses ∧
      key ∉ lex.rootKeys := by
  cases form with
  | simple key =>
    simp only [basicStem, Bool.and_eq_true, List.any_eq_true, beq_iff_eq,
      Bool.not_eq_true', Form.simple.injEq]
    constructor
    · rintro ⟨⟨⟨k, d⟩, h, eq⟩, nr⟩
      change k = key at eq
      subst k
      exact ⟨key, d, rfl, h, by simpa using nr⟩
    · rintro ⟨k, d, eq, h, nr⟩
      subst k
      exact ⟨⟨(key, d), h, rfl⟩, by simpa using nr⟩
  | _ => simp [basicStem]

theorem aprktaExcludesBasicStem (lex : Lexicon) (form : Form)
    (h : aprkta form = true) : basicStem lex form = false := by
  obtain ⟨_, _, rfl, _⟩ := (aprkta_iff form).mp h
  rfl

theorem basicStemBoundaries :
    let lex : Lexicon := ⟨[2], [(1, 10), (2, 20)]⟩
    basicStem lex (.simple 1) = true ∧
    basicStem lex (.simple 2) = false ∧
    basicStem lex (.simple 3) = false ∧
    basicStem lex (.suffixed (.simple 1) [.audible .s]) = false := by decide

/-! ## 1.2.42–44

A binary compound has candidate referents for each member. The test for
karmadhāraya asks about possible compatible readings, without resolving
ambiguity. The citation case in the compound rule is separate from each
member's case in the expansion. These expansions are supplied for all
seven cases of the compound. Order eligibility refers only to upasarjana
status for this purpose. Other constraints on order are outside this pass.
-/

inductive Vibhakti where
  | nom | acc | instr | dat | abl | gen | loc
  deriving DecidableEq, Repr

structure Member where
  referents : List Nat
  citation : Vibhakti
  expansion : Vibhakti → Vibhakti

inductive Compound where
  | tatpurusa | bahuvrihi | dvandva | avyayibhava
  deriving DecidableEq, Repr

def possibleKarmadharaya (kind : Compound) (left right : Member) : Bool :=
  kind == .tatpurusa && left.referents.any (fun r => right.referents.contains r)

-- coverage: 1.2.42 | sharedReferent | A binary compound admits the karmadhāraya reading exactly for tatpuruṣa with a common referent in the two supplied lists.
theorem sharedReferent (kind : Compound) (left right : Member) :
    possibleKarmadharaya kind left right = true ↔
    kind = .tatpurusa ∧ ∃ r, r ∈ left.referents ∧ r ∈ right.referents := by
  simp [possibleKarmadharaya]

def casesOfCompound : List Vibhakti := [.nom, .acc, .instr, .dat, .abl, .gen, .loc]

def fixedCase (f : Vibhakti → Vibhakti) : Bool :=
  casesOfCompound.all (fun c => f c == f .nom)

theorem fixedCase_iff (f : Vibhakti → Vibhakti) :
    fixedCase f = true ↔ ∀ i j, f i = f j := by
  simp only [fixedCase, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h i j
    have mem : ∀ c : Vibhakti, c ∈ casesOfCompound := by intro c; cases c <;> decide
    exact (h i (mem i)).trans (h j (mem j)).symm
  · exact fun h i _ => h i .nom

inductive Purpose where
  | priorPlacement | other
  deriving DecidableEq, Repr

def upasarjana (purpose : Purpose) (part partner : Member) : Bool :=
  part.citation == .nom ||
    (purpose == .other && fixedCase part.expansion && !(fixedCase partner.expansion))

-- coverage: 1.2.43 | ruleNominative | Citation in the nominative licenses both uses of upasarjana and is necessary for the ordering use independently of expansion cases.
theorem ruleNominative (part partner : Member) :
    (upasarjana .priorPlacement part partner = true ↔ part.citation = .nom) ∧
    (part.citation = .nom → ∀ purpose, upasarjana purpose part partner = true) := by
  simp [upasarjana]
  intro h purpose
  exact Or.inl h

-- coverage: 1.2.44 | fixedButNotFirst | A non-nominatively cited member with invariant expansion case and varying partner gains upasarjana status only for non-ordering purposes.
theorem fixedButNotFirst (part partner : Member)
    (hn : part.citation ≠ .nom)
    (fixed : ∀ i j, part.expansion i = part.expansion j)
    (vary : ∃ i j, partner.expansion i ≠ partner.expansion j) :
    upasarjana .other part partner = true ∧
    upasarjana .priorPlacement part partner = false := by
  obtain ⟨i, j, h⟩ := vary
  have varies : fixedCase partner.expansion ≠ true :=
    fun hyp => h ((fixedCase_iff _).mp hyp i j)
  simp [upasarjana, hn, (fixedCase_iff _).mpr fixed, Bool.not_eq_true _ |>.mp varies]

/-- In the Kāśikā's niṣkauśāmbi example the Kauśāmbī member is cited
in the instrumental (pañcamyā), while its expansion remains ablative. -/
theorem kausambiExample :
    let town : Member := ⟨[1], .instr, fun _ => .abl⟩
    let departing : Member := ⟨[2], .nom, id⟩
    upasarjana .other town departing = true ∧
    upasarjana .priorPlacement town departing = false ∧
    upasarjana .priorPlacement departing town = true ∧
    possibleKarmadharaya .tatpurusa town departing = false := by decide

end Panini.Batch.B006
