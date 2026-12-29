import Std

/-!
# Pāṇini 2.3.40–59 — local choices of case and vocative designations

Text from the pinned sūtrapāṭha
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

The analyses and contrasts below follow the Kāśikāvṛtti ad 2.3.40–59
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/03/
and Haradatta's Padamañjarī ad 2.3.42, 48–49, 52 and 58
https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/द्वितीयोऽध्यायः/तृतीयः_पादः

The inputs are analysed constructions. Senses, intended roles and derivational
information are supplied. For case-bearing roles we assume anabhihita (2.3.1).
A list is a set of local alternatives, with no preference implied by order.
An empty result means no licence from the particular fragment tested. Outside
rules can still apply. None of these operations computes surface phonology.
-/

namespace Panini.Batch.B026

inductive Vibhakti where
  | nom | acc | ins | dat | abl | gen | loc
  deriving DecidableEq, Repr

inductive Role where
  | object | instrument | locus
  deriving DecidableEq, Repr

/-- Defaults for ordinary unexpressed roles, in the absence of other
special provisions (2.3.2, 2.3.18, 2.3.36). -/
def ordinary : Role → Vibhakti
  | .object => .acc
  | .instrument => .ins
  | .locus => .loc

/-! ## Adjectives, comparisons, and the asterism construction -/

inductive Adjective where
  | ayukta | kushala | sadhu | nipuna | prasita | utsuka | other
  deriving DecidableEq, Repr

inductive Reading where
  | engagement | praise | attachment | factual
  deriving DecidableEq, Repr

/-- Restrict the particle environment to no particle or prati. Attachment
includes prasita 'intent on' and utsuka 'eager for'. The two special
constructions other than praise are considered without a particle. -/
def adjectiveCases (a : Adjective) (s : Reading) (prati : Bool) : List Vibhakti :=
  if prati then [] else
  match a, s with
  | .ayukta, .engagement | .kushala, .engagement => [.gen, .loc]
  | .sadhu, .praise | .nipuna, .praise => [.loc]
  | .prasita, .attachment | .utsuka, .attachment => [.ins, .loc]
  | _, _ => []

-- coverage: 2.3.40 | engagedCases | Exact genitive and locative pair for the engagement reading of two adjectives without particles.
theorem engagedCases (a : Adjective) (s : Reading) :
    adjectiveCases a s false = [.gen, .loc] ↔
      (a = .ayukta ∨ a = .kushala) ∧ s = .engagement := by
  cases a <;> cases s <;> decide

/-- The standard of a comparison is the second list. Compare a proper
nonempty selection within a group with a comparison of two disjoint groups.
The lists name individuals at the granularity intended by the speaker.
Membership ignores multiplicity. Equal or partly overlapping groups are
outside this account, as is inferring a comparison from arbitrary lists. -/
def comparison {α : Type} [DecidableEq α] (picked standard : List α) : List Vibhakti :=
  if picked = [] ∨ standard = [] then []
  else if picked.all (fun x => decide (x ∉ standard)) then [.abl]
  else if picked.all (fun x => decide (x ∈ standard)) &&
          standard.any (fun x => decide (x ∉ picked)) then [.gen, .loc]
  else []

-- coverage: 2.3.41 | partOfWhole | The standard takes genitive or locative in a nonempty proper selection by membership.
theorem partOfWhole {α : Type} [DecidableEq α] {picked standard : List α}
    {x y : α} (hx : x ∈ picked) (hy : y ∈ standard)
    (inside : ∀ z ∈ picked, z ∈ standard) (outside : y ∉ picked) :
    comparison picked standard = [.gen, .loc] := by
  have nonempty := not_or_intro (List.ne_nil_of_mem hx) (List.ne_nil_of_mem hy)
  have overlap : ¬ (∀ z ∈ picked, z ∉ standard) :=
    fun h => h x hx (inside x hx)
  have rest : ∃ z ∈ standard, z ∉ picked := ⟨y, hy, outside⟩
  simp only [comparison, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    Bool.and_eq_true, if_neg nonempty, if_neg overlap, if_pos (And.intro inside rest)]

-- coverage: 2.3.42 | twoSeparateGroups | The ablative alone replaces the two partitive alternatives for disjoint nonempty groups.
theorem twoSeparateGroups {α : Type} [DecidableEq α] {picked standard : List α}
    {x y : α} (hx : x ∈ picked) (hy : y ∈ standard)
    (apart : ∀ z ∈ picked, z ∉ standard) :
    comparison picked standard = [.abl] := by
  have nonempty := not_or_intro (List.ne_nil_of_mem hx) (List.ne_nil_of_mem hy)
  simp only [comparison, List.all_eq_true, decide_eq_true_eq, if_neg nonempty, if_pos apart]

/-- Reordering or repeating individuals on either side preserves case choice.
This does not require a finite universe of possible comparison groups. -/
theorem comparisonByMembership {α : Type} [DecidableEq α]
    {p p' s s' : List α} (picked : ∀ x, x ∈ p ↔ x ∈ p')
    (standard : ∀ x, x ∈ s ↔ x ∈ s') :
    comparison p s = comparison p' s' := by
  simp only [comparison, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.eq_nil_iff_forall_not_mem, picked, standard]

theorem comparisonBoundaries :
    comparison [2, 2] [1, 2, 3] = [.gen, .loc] ∧
    comparison [1, 2] [3, 4] = [.abl] ∧
    comparison [1, 2] [2, 3] = [] ∧ comparison [1, 2] [2, 1] = [] ∧
    comparison [] [1] = [] := by decide

-- coverage: 2.3.43 | esteemCases | Praise with sādhu or nipuṇa singles out the locative when prati is absent, with other particles outside the model.
theorem esteemCases (a : Adjective) (s : Reading) (prati : Bool) :
    adjectiveCases a s prati = [.loc] ↔
      (a = .sadhu ∨ a = .nipuna) ∧ s = .praise ∧ prati = false := by
  cases a <;> cases s <;> cases prati <;> decide

-- coverage: 2.3.44 | eagerCases | Instrumental and locative alternate with prasita and utsuka in their attachment readings without particles.
theorem eagerCases (a : Adjective) (s : Reading) :
    adjectiveCases a s false = [.ins, .loc] ↔
      (a = .prasita ∨ a = .utsuka) ∧ s = .attachment := by
  cases a <;> cases s <;> decide

inductive Derivation where
  | simple | lup | luk | overt
  deriving DecidableEq, Repr

/-- The temporal use of a nakṣatra name after lup is supplied by the
derivation. A bare star as locus still has the ordinary locative. -/
def starCases (nakshatra : Bool) (formation : Derivation) (r : Role) : List Vibhakti :=
  if nakshatra ∧ formation = .lup ∧ r = .locus then [.ins, .loc]
  else [ordinary r]

-- coverage: 2.3.45 | starAlternation | The additional instrumental beside a locative requires a nakṣatra, lup and a locus role.
theorem starAlternation (b : Bool) (d : Derivation) (r : Role) :
    (.ins ∈ starCases b d r ∧ .loc ∈ starCases b d r) ↔
      b = true ∧ d = .lup ∧ r = .locus := by
  cases b <;> cases d <;> cases r <;> decide

/-! ## The first case, address and residual nominal relations

An existing stem may have arbitrary intrinsic contributions and at most one
additional link here. More than one is rejected as outside this fragment.
Owner, whole and parent describe the dependent noun of a possessive,
part–whole or kinship phrase. The unmarked head can be evaluated separately.
-/

inductive Link where
  | address | owner | whole | parent | argument (r : Role)
  deriving DecidableEq, Repr

inductive Content where
  | stem | gender | measure | number | extra (link : Link)
  deriving DecidableEq, Repr

def links : List Content → List Link :=
  List.filterMap (fun c => match c with
    | .extra l => some l
    | _ => none)

inductive Count where
  | singular | dual | plural
  deriving DecidableEq, Repr

/-- A sup ending is represented by its case row and number column.
Sambuddhi is a designation of the ending. -/
structure Ending where
  row : Vibhakti
  number : Count
  sambuddhi : Bool
  deriving DecidableEq, Repr

/-- Āmantrita is a designation of the whole word. -/
structure Word where
  ending : Ending
  amantrita : Bool
  deriving DecidableEq, Repr

def inflect (row : Vibhakti) (n : Count) (calling : Bool) : Word :=
  let addressed := calling && row == .nom
  ⟨⟨row, n, addressed && n == .singular⟩, addressed⟩

def nominal (parts : List Content) (n : Count) : Option Word :=
  match links parts with
  | [] => some (inflect .nom n false)
  | [.address] => some (inflect .nom n true)
  | [.owner] | [.whole] | [.parent] => some (inflect .gen n false)
  | [.argument r] => some (inflect (ordinary r) n false)
  | _ => none

/-- Implicit stem included even if the list of additional features is empty. -/
theorem intrinsicOnly (parts : List Content) :
    links parts = [] ↔ ∀ l, Content.extra l ∉ parts := by
  induction parts with
  | nil => simp [links]
  | cons c tail ih =>
    unfold links at ih ⊢
    cases c <;> simp only [List.filterMap_cons, List.mem_cons]
    all_goals simp [← ih]
    rename_i l
    exact ⟨l, fun h => False.elim (h rfl)⟩

-- coverage: 2.3.46 | bareFirst | Arbitrary purely nominal content yields the unmarked first-case ending for every number.
theorem bareFirst (parts : List Content) (n : Count)
    (purelyNominal : ∀ l, Content.extra l ∉ parts) :
    nominal parts n = some ⟨⟨.nom, n, false⟩, false⟩ := by
  simp [nominal, (intrinsicOnly parts).mpr purelyNominal, inflect]

-- coverage: 2.3.47 | firstInAddress | A single address link amid intrinsic content retains first case at every number.
theorem firstInAddress (left right : List Content) (n : Count)
    (hl : links left = []) (hr : links right = []) :
    (nominal (left ++ [.extra .address] ++ right) n).map
      (fun w => (w.ending.row, w.ending.number)) = some (.nom, n) := by
  have h : links (left ++ [.extra .address] ++ right) = [.address] := by
    unfold links at hl hr ⊢
    rw [List.filterMap_append, List.filterMap_append, hl, hr]
    rfl
  unfold nominal
  rw [h]
  rfl

-- coverage: 2.3.48 | calledWord | Exactly the singleton address link, apart from intrinsic content, designates the whole word as āmantrita.
theorem calledWord (parts : List Content) (n : Count) :
    (∃ w, nominal parts n = some w ∧ w.amantrita = true) ↔
    links parts = [.address] := by
  unfold nominal
  cases links parts with
  | nil => simp [inflect]
  | cons a tail =>
    cases tail with
    | nil => cases a <;> simp [inflect]
    | cons b bs => cases a <;> simp

-- coverage: 2.3.49 | addressedEnding | A generated ending is sambuddhi exactly for singular address, with no extension to ordinary singulars.
theorem addressedEnding (parts : List Content) (n : Count) :
    (∃ w, nominal parts n = some w ∧ w.ending.sambuddhi = true) ↔
    links parts = [.address] ∧ n = .singular := by
  unfold nominal
  cases links parts with
  | nil => simp [inflect]
  | cons a tail =>
    cases tail with
    | nil => cases a <;> simp [inflect]
    | cons b bs => cases a <;> simp

/-- On an actual output the two designations coincide in the singular.
In the dual and plural only the word can bear its designation. -/
theorem endingAndWord (parts : List Content) (n : Count) (w : Word)
    (generated : nominal parts n = some w) :
    w.ending.sambuddhi = true ↔ w.amantrita = true ∧ n = .singular := by
  have word := calledWord parts n
  have ending := addressedEnding parts n
  simp only [generated, Option.some.injEq, exists_eq_left'] at word ending
  rw [word]
  exact ending

-- coverage: 2.3.50 | dependentGenitive | Genitive is confined here to a possessor, a whole or a parent, excluding the supplied direct roles and address.
theorem dependentGenitive (parts : List Content) (n : Count) :
    (∃ w, nominal parts n = some w ∧ w.ending.row = .gen) ↔
    links parts = [.owner] ∨ links parts = [.whole] ∨ links parts = [.parent] := by
  unfold nominal
  cases links parts with
  | nil => simp [inflect]
  | cons a tail =>
    cases tail with
    | nil =>
      cases a with
      | argument r => cases r <;> simp [ordinary, inflect]
      | _ => simp [inflect]
    | cons b bs => cases a <;> simp

theorem nominalBoundaries :
    nominal [.gender, .extra .address] .dual = some ⟨⟨.nom, .dual, false⟩, true⟩ ∧
    nominal [.number, .extra .address] .singular = some ⟨⟨.nom, .singular, true⟩, true⟩ ∧
    nominal [.measure, .extra (.argument .object)] .singular =
      some ⟨⟨.acc, .singular, false⟩, false⟩ ∧
    nominal [.extra .whole, .extra .owner] .plural = none := by decide

/-! ## Specific verbal constructions

The Kāśikā contrasts a relation to an object (e.g. mātuḥ smarati) with its
direct construal (mātaraṃ smarati). In 2.3.51–57 the relational branch tests
the *specific* provision for a genitive. Failure of that test leaves open an
independent residual relation under 2.3.50. We do not infer any compounding
rule. For 2.3.58–59 the Padamañjarī drops the restriction to śeṣa. In this
fragment a transactional object of div therefore takes the special provision
even on a direct construal. We exclude Brāhmaṇa usage (2.3.60), kṛt governors
and other independent sources of case.

The small lexicon distinguishes selected homonymous roots and meanings.
Preverbs are in surface order before sandhi. The argument of addQuality
records whether the object already existed. An event agent includes a
condition such as sickness in the commentary on 2.3.54.
-/

inductive Root where
  | jna | ik | smr | day | ish | kr | ruj | amay | jvar | nath
  | jasCuradi | jasDivadi | han | natCuradi | krath | pish
  | hr | pan | div | other
  deriving DecidableEq, Repr

inductive Sense where
  | know | undertake | misapprehend | remember | give | rule
  | addQuality (preexisting : Bool) | causePain | wish | request
  | harm | grind | trade | wager | count | praise | other
  deriving DecidableEq, Repr

inductive Preverb where
  | adhi | ni | pra | ud | vi | ava | prati | upa
  deriving DecidableEq, Repr

inductive Agent where
  | event | entity
  deriving DecidableEq, Repr

structure Verb where
  root : Root
  sense : Sense
  preverbs : List Preverb
  agent : Agent
  deriving DecidableEq, Repr

inductive Construal where
  | direct | relational
  deriving DecidableEq, Repr

def transactional (s : Sense) : Bool :=
  s == .trade || s == .wager

/-- The Kāśikā reads ni and pra with han singly, jointly or reversed.
For jas and naṭ we identify the relevant curādi entries lexically. -/
def injuryVerb (v : Verb) : Bool :=
  match v.root with
  | .jasCuradi | .natCuradi | .krath | .pish => true
  | .han => decide (v.preverbs ∈ [[.ni], [.pra], [.ni, .pra], [.pra, .ni]])
  | _ => false

def specificRelation (v : Verb) : Role → Bool
  | .locus => false
  | .instrument => v.root == .jna && (v.sense == .undertake || v.sense == .misapprehend)
  | .object =>
    match v.root with
    | .ik => v.preverbs == [.adhi] && v.sense == .remember
    | .smr => v.sense == .remember
    | .day => v.sense == .give
    | .ish => v.sense == .rule
    | .kr => v.sense == .addQuality true
    | .ruj | .amay => v.sense == .causePain && v.agent == .event
    | .nath => v.sense == .wish
    | .hr => v.preverbs == [.vi, .ava] && transactional v.sense
    | .pan => transactional v.sense
    | _ => injuryVerb v && v.sense == .harm

def governed (v : Verb) (r : Role) (mode : Construal) : List Vibhakti :=
  if v.root = .div ∧ r = .object ∧ transactional v.sense = true then
    if v.preverbs = [] then [.gen] else [.gen, .acc]
  else
    match mode with
    | .direct => [ordinary r]
    | .relational => if specificRelation v r then [.gen] else []

theorem ordinaryUnlessDiv (v : Verb) (r : Role) (h : v.root ≠ .div) :
    governed v r .direct = [ordinary r] := by
  simp [governed, h]

theorem specificWhenRelational (v : Verb) (r : Role) (h : v.root ≠ .div) :
    governed v r .relational = [.gen] ↔ specificRelation v r = true := by
  cases h' : specificRelation v r <;> simp [governed, h, h']

-- coverage: 2.3.51 | nonCognitiveInstrument | Relational instruments of jñā for undertaking or misapprehension, excluding recognition, contrasted with direct instrumental.
theorem nonCognitiveInstrument (v : Verb) :
    (governed v .instrument .relational = [.gen] ↔
      v.root = .jna ∧ (v.sense = .undertake ∨ v.sense = .misapprehend)) ∧
    governed v .instrument .direct = [.ins] := by
  by_cases h : v.sense = .undertake <;> simp [governed, specificRelation, ordinary, h]

-- coverage: 2.3.52 | memoryAndOwnership | Relational object tests for adhi-ik and smṛ in remembrance, day in giving and īś in ruling.
theorem memoryAndOwnership (s : Sense) (p : List Preverb) (a : Agent) :
    (governed ⟨.ik, s, p, a⟩ .object .relational = [.gen] ↔
        p = [.adhi] ∧ s = .remember) ∧
    (governed ⟨.smr, s, p, a⟩ .object .relational = [.gen] ↔ s = .remember) ∧
    (governed ⟨.day, s, p, a⟩ .object .relational = [.gen] ↔ s = .give) ∧
    (governed ⟨.ish, s, p, a⟩ .object .relational = [.gen] ↔ s = .rule) := by
  simp [governed, specificRelation]

-- coverage: 2.3.53 | qualityOnExistingObject | With kṛ imparting a quality, only an already extant relational object gets this specific genitive.
theorem qualityOnExistingObject (old : Bool) (p : List Preverb) (a : Agent) :
    let v : Verb := ⟨.kr, .addQuality old, p, a⟩
    (governed v .object .relational = [.gen] ↔ old = true) ∧
    governed v .instrument .relational = [] ∧
    governed v .object .direct = [.acc] := by
  simp [governed, specificRelation, ordinary]

-- coverage: 2.3.54 | agentOfPain | Ruj and āmay in the pain sense require an event as agent, with the jvar exception tested over the same readings.
theorem agentOfPain (r : Root) (s : Sense) (p : List Preverb) (a : Agent)
    (lex : r = .ruj ∨ r = .amay ∨ r = .jvar) :
    governed ⟨r, s, p, a⟩ .object .relational = [.gen] ↔
      r ≠ .jvar ∧ s = .causePain ∧ a = .event := by
  rcases lex with h | h | h <;> subst r <;> simp [governed, specificRelation, injuryVerb]

-- coverage: 2.3.55 | wishingObject | The wish sense of nāth licenses the specific object genitive, separating the ordinary request reading.
theorem wishingObject (s : Sense) (p : List Preverb) (a : Agent) :
    governed ⟨.nath, s, p, a⟩ .object .relational = [.gen] ↔ s = .wish := by
  simp [governed, specificRelation]

-- coverage: 2.3.56 | injuriousHan | Harm with han specifically requires one of the four Kāśikā arrangements of ni and pra for this relational genitive.
theorem injuriousHan (s : Sense) (p : List Preverb) (a : Agent) :
    governed ⟨.han, s, p, a⟩ .object .relational = [.gen] ↔
      (p = [.ni] ∨ p = [.pra] ∨ p = [.ni, .pra] ∨ p = [.pra, .ni]) ∧ s = .harm := by
  simp [governed, specificRelation, injuryVerb]

theorem furtherInjuryRoots (r : Root) (s : Sense) (p : List Preverb) (a : Agent)
    (lex : r = .jasCuradi ∨ r = .natCuradi ∨ r = .krath ∨ r = .pish) :
    governed ⟨r, s, p, a⟩ .object .relational = [.gen] ↔ s = .harm := by
  rcases lex with h | h | h | h <;> subst r <;> simp [governed, specificRelation, injuryVerb]

-- coverage: 2.3.57 | commonTransaction | Compute the common trade or wager reading of vi-ava-hṛ and paṇ, requiring the preverbs on hṛ.
theorem commonTransaction (s : Sense) (p : List Preverb) (a : Agent) :
    (governed ⟨.hr, s, p, a⟩ .object .relational = [.gen] ↔
      p = [.vi, .ava] ∧ (s = .trade ∨ s = .wager)) ∧
    (governed ⟨.pan, s, [], a⟩ .object .relational = [.gen] ↔
      s = .trade ∨ s = .wager) := by
  by_cases h : s = .trade <;> simp [governed, specificRelation, transactional, h]

-- coverage: 2.3.58 | unprefixedDiv | Unprefixed div transfers the transactional reading to a direct object, using accusative for other readings in the fragment.
theorem unprefixedDiv (s : Sense) (a : Agent) :
    governed ⟨.div, s, [], a⟩ .object .direct =
      (if s = .trade ∨ s = .wager then [.gen] else [.acc]) ∧
    (governed ⟨.div, s, [], a⟩ .object .direct = [.gen] ↔
      governed ⟨.pan, s, [], a⟩ .object .relational = [.gen]) := by
  simp [governed, transactional, specificRelation, ordinary]

-- coverage: 2.3.59 | optionalWithPreverb | Genitive and accusative coexist exactly for a prefixed transactional div object in the modeled non-Vedic contexts.
theorem optionalWithPreverb (v : Verb) (r : Role) (mode : Construal) :
    governed v r mode = [.gen, .acc] ↔
      v.root = .div ∧ r = .object ∧
      (v.sense = .trade ∨ v.sense = .wager) ∧ v.preverbs ≠ [] := by
  have h : governed v r mode = [.gen, .acc] ↔
      (v.root = .div ∧ r = .object ∧ transactional v.sense = true) ∧
      v.preverbs ≠ [] := by
    unfold governed
    split
    · rename_i good
      by_cases p : v.preverbs = [] <;> simp [good, p]
    · rename_i bad
      cases mode <;> cases h' : specificRelation v r <;> simp [bad]
  simpa [transactional, and_assoc] using h

/-- Every output for these verbs is duplicate-free, including optional cases. -/
theorem distinctChoices (v : Verb) (r : Role) (mode : Construal) :
    (governed v r mode).Nodup := by
  unfold governed
  split
  · split <;> simp
  · cases mode <;> cases h : specificRelation v r <;> simp

/-- Contrast the special readings with a cognitive instrument, an ordinarily
construed object of remembering, grain grinding, counting and praising. -/
theorem verbalBoundaries :
    governed ⟨.jna, .know, [], .entity⟩ .instrument .direct = [.ins] ∧
    governed ⟨.smr, .remember, [], .entity⟩ .object .direct = [.acc] ∧
    governed ⟨.smr, .remember, [], .entity⟩ .object .relational = [.gen] ∧
    governed ⟨.jasDivadi, .harm, [.ud], .entity⟩ .object .relational = [] ∧
    governed ⟨.pish, .grind, [], .entity⟩ .object .relational = [] ∧
    governed ⟨.hr, .count, [.vi, .ava], .entity⟩ .object .relational = [] ∧
    governed ⟨.pan, .praise, [], .entity⟩ .object .relational = [] ∧
    governed ⟨.div, .praise, [.prati], .entity⟩ .object .direct = [.acc] ∧
    governed ⟨.div, .wager, [.prati], .entity⟩ .object .direct = [.gen, .acc] := by
  decide

end Panini.Batch.B026
