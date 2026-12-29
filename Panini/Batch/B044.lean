import Std

/-!
# Past action and its expressions, Aṣṭādhyāyī 3.2.92–111

Source text: https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

The shared scope is bhūte (3.2.84). The three interfaces below address
compound formation, primary affix candidates and finite/participial choices.
Each computes only the contribution of its indicated rules. A missing result
can therefore coexist with a derivation by a different rule. Roots, semantic
readings, case relations and the applicable pada are supplied by the caller.
There is no general stem formation, accent, inflection or sandhi engine here.

Readings and examples follow the Kāśikā ad 3.2.92–111:
https://ashtadhyayi.com/kashika/11?scroll=kashika-32092
https://ashtadhyayi.com/kashika/11?scroll=kashika-32109
-/

namespace Panini.Batch.B044

/-- Closed range of possible event times in integer ticks relative to speech at
zero. The beginning of today is a parameter. The range can express uncertainty
about whether something happened today or yesterday. -/
structure Window where
  first : Int
  last : Int
  today : Int
  ordered : first ≤ last
  begun : today ≤ 0

def before (t : Window) (cut : Int) : Prop :=
  ∀ x, t.first ≤ x → x ≤ t.last → x < cut

theorem before_iff (t : Window) (cut : Int) : before t cut ↔ t.last < cut := by
  constructor
  · exact fun h => h t.last t.ordered (Int.le_refl _)
  · exact fun h _ _ hx => Int.lt_of_le_of_lt hx h

private def pastOnly {α : Type} (t : Window) (out : Option α) : Option α :=
  if t.last < 0 then out else none

private theorem pastOnly_iff {α : Type} (t : Window) (out : Option α) (x : α) :
    pastOnly t out = some x ↔ before t 0 ∧ out = some x := by
  by_cases h : t.last < 0 <;> simp [pastOnly, before_iff, h]

private theorem guarded_iff {α : Type} (x : α) (P : Prop) [Decidable P] :
    (if P then some x else none) = some x ↔ P := by
  by_cases h : P <;> simp [h]

/-- Lexical roots. The two su entries distinguish pressing from motion, and
age denotes the jīryati root. The eating and going senses are aś and iṇ. -/
inductive Root where
  | ci | kriBuy | drs | yudh | kr | jan
  | suPress | suMove | yaj | age
  | sad | vas | sru | iGo | asEat | vac | other
  deriving DecidableEq

inductive Preverb where
  | vi | anu | pra | pari | abhi | upa | sam
  deriving DecidableEq

/-! ## Compounds, 3.2.92–101

The object as upapada and the role denoted by the result are separate.
In 3.2.92 the referent is the arranged brick altar. For 3.2.93 we use the
Kāśikā's two examples of blame attaching to a seller, with grain as control.
For 3.2.95 yudh with an object has the implied causative sense. Saha is
indeclinable. For 3.2.99 the name is a reading of the whole compound.

See also the Nyāsa ad 3.2.92 and 3.2.93:
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.92.htm
https://sanskritvidya.com/panini/3/2/93
-/

inductive Noun where
  | hawk | heron | soma | rasa | grain | king | meru | male | female | other
  deriving DecidableEq

/-- A small ablative lexicon taken from the examples at 3.2.98 and 101. -/
inductive Origin where
  | buddhi | samskara | duhkha | elephant | horse | brahmana | ksatriya
  deriving DecidableEq

def Origin.jati : Origin → Bool
  | .elephant | .horse | .brahmana | .ksatriya => true
  | _ => false

inductive Support where
  | bare | object (n : Noun) | saha | locative (stem : String)
  | ablative (n : Origin) | negation | twice
  deriving DecidableEq

inductive Reading where
  | ordinary | altar | name | dharma | battle | hair
  deriving DecidableEq

inductive Affix where
  | kvip | ini | kvanip | da | kta | ktavatu | ngvanip | atrn
  deriving DecidableEq

inductive Role where
  | agent | patient
  deriving DecidableEq

/-- The four regular contexts for jan + ḍa. In the preverb-only context a
name is required. A separate object can instead accompany anu. -/
def regularJan : Option Preverb → Support → Reading → Bool
  | none, .locative _, _ => true
  | none, .ablative n, _ => !n.jati
  | some _, .bare, .name => true
  | some .anu, .object _, _ => true
  | _, _, _ => false

/-- A closed sample for dṛśyate. In particular, the two attested class
origins have a specific head meaning. No arbitrary class is added. This
does not implement the extension to other roots mentioned in the Kāśikā. -/
def observedJan : Option Preverb → Support → Reading → Bool
  | none, .negation, .ordinary | none, .twice, .ordinary => true
  | none, .ablative .brahmana, .dharma | none, .ablative .ksatriya, .battle => true
  | some .abhi, .bare, .hair | some .pari, .bare, .hair => true
  | some .anu, .bare, .ordinary => true
  | _, _, _ => false

private def compoundCore (r : Root) (p : Option Preverb) (u : Support)
    (d : Reading) : Option (Affix × Role) :=
  match r, p, u with
  | .ci, none, .object n =>
      if d = .altar ∧ (n = .hawk ∨ n = .heron) then some (.kvip, .patient) else none
  | .kriBuy, some .vi, .object n =>
      if n = .soma ∨ n = .rasa then some (.ini, .agent) else none
  | .drs, none, .object _ => some (.kvanip, .agent)
  | .yudh, none, .object .king | .kr, none, .object .king
  | .yudh, none, .saha | .kr, none, .saha => some (.kvanip, .agent)
  | .jan, _, _ =>
      if regularJan p u d || observedJan p u d then some (.da, .agent) else none
  | _, _, _ => none

def compound (t : Window) (r : Root) (p : Option Preverb) (u : Support)
    (d : Reading) : Option (Affix × Role) :=
  pastOnly t (compoundCore r p u d)

-- coverage: 3.2.92 | altar_patient | Unprefixed ci with hawk or heron as object and the brick altar as patient.
theorem altar_patient (t : Window) (n : Noun) (d : Reading) :
    compound t .ci none (.object n) d = some (.kvip, .patient) ↔
      before t 0 ∧ d = .altar ∧ (n = .hawk ∨ n = .heron) := by
  simp only [compound, pastOnly_iff, compoundCore, guarded_iff]

-- coverage: 3.2.93 | seller_iff | vi plus kri in the blameworthy sale examples, excluding grain and unprefixed buying.
theorem seller_iff (t : Window) (p : Option Preverb) (n : Noun) :
    compound t .kriBuy p (.object n) .ordinary = some (.ini, .agent) ↔
      before t 0 ∧ p = some .vi ∧ (n = .soma ∨ n = .rasa) := by
  cases p with
  | none => simp [compound, pastOnly_iff, compoundCore]
  | some v =>
    cases v <;> simp only [compound, pastOnly_iff, compoundCore, guarded_iff] <;> simp

-- coverage: 3.2.94 | seeing_iff | Unprefixed drs takes kvanip exactly with an object in the modeled supports.
theorem seeing_iff (t : Window) (u : Support) :
    compound t .drs none u .ordinary = some (.kvanip, .agent) ↔
      before t 0 ∧ ∃ n, u = .object n := by
  cases u <;> simp [compound, pastOnly_iff, compoundCore]

-- coverage: 3.2.95 | royal_object | For yudh with implied causation and kr the object must be rajan.
theorem royal_object (t : Window) (n : Noun) :
    (compound t .yudh none (.object n) .ordinary = some (.kvanip, .agent) ↔
      before t 0 ∧ n = .king) ∧
    (compound t .kr none (.object n) .ordinary = some (.kvanip, .agent) ↔
      before t 0 ∧ n = .king) := by
  cases n <;> simp [compound, pastOnly_iff, compoundCore]

-- coverage: 3.2.96 | companion_iff | Indeclinable saha admits precisely unprefixed yudh and kr for kvanip here.
theorem companion_iff (t : Window) (r : Root) :
    compound t r none .saha .ordinary = some (.kvanip, .agent) ↔
      before t 0 ∧ (r = .yudh ∨ r = .kr) := by
  cases r <;> simp [compound, pastOnly_iff, compoundCore, regularJan, observedJan]

theorem jan_iff (t : Window) (p : Option Preverb) (u : Support) (d : Reading) :
    compound t .jan p u d = some (.da, .agent) ↔
      before t 0 ∧ (regularJan p u d = true ∨ observedJan p u d = true) := by
  simp only [compound, pastOnly_iff, compoundCore, guarded_iff, Bool.or_eq_true]

-- coverage: 3.2.97 | locative_birth | Any parsed locative licenses da with unprefixed jan in past time.
theorem locative_birth (t : Window) (stem : String) (d : Reading) :
    compound t .jan none (.locative stem) d = some (.da, .agent) ↔ before t 0 := by
  simp [jan_iff, regularJan]

-- coverage: 3.2.98 | ablative_birth | Ordinary ablative sources with jan exclude class terms within the sample lexicon.
theorem ablative_birth (t : Window) (n : Origin) :
    compound t .jan none (.ablative n) .ordinary = some (.da, .agent) ↔
      before t 0 ∧ n.jati = false := by
  cases n <;> simp [jan_iff, regularJan, observedJan, Origin.jati]

-- coverage: 3.2.99 | prefixed_name | With no further support every modeled preverb licenses a name, while ordinary pra fails.
theorem prefixed_name (t : Window) (v : Preverb) :
    (compound t .jan (some v) .bare .name = some (.da, .agent) ↔ before t 0) ∧
    compound t .jan (some .pra) .bare .ordinary = none := by
  constructor
  · simp [jan_iff, regularJan]
  · simp [compound, pastOnly, compoundCore, regularJan, observedJan]

-- coverage: 3.2.100 | birth_object | In the separate object construction for jan, anu is necessary and sufficient in past time.
theorem birth_object (t : Window) (p : Option Preverb) (n : Noun) :
    compound t .jan p (.object n) .ordinary = some (.da, .agent) ↔
      before t 0 ∧ p = some .anu := by
  cases p with
  | none => simp [jan_iff, regularJan, observedJan]
  | some v => cases v <;> simp [jan_iff, regularJan, observedJan]

-- coverage: 3.2.101 | class_exceptions | Two attested class-source and meaning pairs extend the regular ablative rule for jan.
theorem class_exceptions (t : Window) (n : Origin) (d : Reading) (k : n.jati = true) :
    compound t .jan none (.ablative n) d = some (.da, .agent) ↔
      before t 0 ∧ ((n = .brahmana ∧ d = .dharma) ∨
                    (n = .ksatriya ∧ d = .battle)) := by
  cases n <;> simp [Origin.jati] at k <;>
    cases d <;> simp [jan_iff, regularJan, observedJan, Origin.jati]

/-- The observed objectless anu form does not spread to every preverb. -/
theorem observed_without_object (t : Window) (v : Preverb) :
    compound t .jan (some v) .bare .ordinary = some (.da, .agent) ↔
      before t 0 ∧ v = .anu := by
  cases v <;> simp [jan_iff, regularJan, observedJan]

/-- Each observation supplied for 3.2.101 actually adds a new context to
the regular rules, including both indeclinables and the hair examples. -/
theorem observations_extend (p : Option Preverb) (u : Support) (d : Reading)
    (h : observedJan p u d = true) : regularJan p u d = false := by
  unfold observedJan at h
  split at h <;> simp_all [regularJan, Origin.jati]

/-! ## Primary affixes, 3.2.102–104

These are candidate affix types before voice and derivational restrictions.
Niṣṭhā expands via 1.1.26. The Kāśikā explicitly gives niṣṭhā alternatives
beside atṛn for jīryati. On the homonyms of su see the Tattvabodhinī at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.103.htm
-/

def primary (t : Window) (r : Root) : List Affix :=
  if t.last < 0 then
    [.kta, .ktavatu] ++
      match r with
      | .suPress | .yaj => [.ngvanip]
      | .age => [.atrn]
      | _ => []
  else []

-- coverage: 3.2.102 | nistha_pair | Both nistha affix types are offered for any modeled past root before voice filtering.
theorem nistha_pair (t : Window) (r : Root) :
    (.kta ∈ primary t r ↔ before t 0) ∧ (.ktavatu ∈ primary t r ↔ before t 0) := by
  by_cases h : t.last < 0 <;> simp [primary, before_iff, h]

-- coverage: 3.2.103 | pressing_or_sacrifice | Distinguishes pressing su and yaj from the motion homonym and other roots.
theorem pressing_or_sacrifice (t : Window) (r : Root) :
    .ngvanip ∈ primary t r ↔ before t 0 ∧ (r = .suPress ∨ r = .yaj) := by
  by_cases h : t.last < 0 <;> cases r <;> simp [primary, before_iff, h]

-- coverage: 3.2.104 | aging_alternatives | Past jiryati alone adds atrn, retaining both nistha candidates.
theorem aging_alternatives (t : Window) (r : Root) :
    (.atrn ∈ primary t r ↔ before t 0 ∧ r = .age) ∧
    (before t 0 → primary t .age = [.kta, .ktavatu, .atrn]) := by
  by_cases h : t.last < 0 <;> cases r <;> simp [primary, before_iff, h]

/-! ## The ordinary past default and its refinement, 3.2.110–111

This selector is limited to the contrast luṅ/laṅ before the later rules
for recollection, indirect knowledge and other special circumstances.
It omits the vārttika on an uninterrupted night awake. The mixed-time case
follows the Kāśikā on 3.2.111 and https://avg-sanskrit.org/sutras/3-2-111.html
-/

inductive Lakara where
  | lung | lang | lit
  deriving DecidableEq

private def pastTense (t : Window) : Lakara :=
  if t.last < t.today then .lang else .lung

def ordinary (t : Window) : Option Lakara := pastOnly t (some (pastTense t))

-- coverage: 3.2.110 | aorist_iff | In the two-tense selector the general past default survives if a time today is possible.
theorem aorist_iff (t : Window) :
    ordinary t = some .lung ↔ before t 0 ∧ ¬before t t.today := by
  by_cases h : t.last < t.today <;> simp [ordinary, pastOnly_iff, pastTense, before_iff, h]

-- coverage: 3.2.111 | imperfect_iff | Every possible event time must precede the start of today in the two-tense selector.
theorem imperfect_iff (t : Window) :
    ordinary t = some .lang ↔ before t t.today := by
  by_cases h : t.last < t.today
  · have past := Int.lt_of_lt_of_le h t.begun
    simp [ordinary, pastOnly_iff, pastTense, before_iff, h, past]
  · simp [ordinary, pastOnly_iff, pastTense, before_iff, h]

/-- Even one possible past tick today defeats a wholly pre-today reading. -/
theorem possible_today (t : Window) (hp : before t 0) (x : Int)
    (hx : t.first ≤ x) (hy : x ≤ t.last) (hz : t.today ≤ x) :
    ordinary t = some .lung ∧ ordinary t ≠ some .lang := by
  have h : ¬before t t.today := by
    intro hall
    have hearly := hall x hx hy
    omega
  exact ⟨(aorist_iff t).mpr ⟨hp, h⟩, fun hm => h ((imperfect_iff t).mp hm)⟩

/-! ## Finite and participial alternatives, 3.2.105–108

In Vedic usage we follow only the liṭ route licensed by 3.2.105. Pada
selection precedes this model. The split between kānac and kvasu follows
1.4.100 and the Prakriyāsarvasva ad 3.2.107. In ordinary usage the
alternative to the special participle is whichever finite form otherwise
applies. The two-tense selector above supplies it here. Independent uses
of liṭ under 3.2.115 are outside this fragment.

https://avg-sanskrit.org/sutras/3-2-106.html
https://akshara.ru/sutraani/3/2/107
https://ashtadhyayi.com/kashika/11?scroll=kashika-32108
-/

inductive Register where
  | vedic | spoken
  deriving DecidableEq

inductive Pada where
  | atmane | parasmai
  deriving DecidableEq

inductive Expression where
  | finite (l : Lakara) | kanac | kvasu
  deriving DecidableEq

def choices (t : Window) (style : Register) (p : Pada) (r : Root) : List Expression :=
  if t.last < 0 then
    match style with
    | .vedic => [.finite .lit, if p = .atmane then .kanac else .kvasu]
    | .spoken =>
        if p = .parasmai ∧ (r = .sad ∨ r = .vas ∨ r = .sru) then
          [.finite (pastTense t), .kvasu]
        else [.finite (pastTense t)]
  else []

-- coverage: 3.2.105 | vedic_perfect | The Vedic lit branch admits the finite perfect throughout past time in either pada.
theorem vedic_perfect (t : Window) (p : Pada) (r : Root) :
    .finite .lit ∈ choices t .vedic p r ↔ before t 0 := by
  by_cases h : t.last < 0 <;> simp [choices, before_iff, h]

-- coverage: 3.2.106 | optional_kanac | On the Vedic atmanepada branch kanac can replace lit while retention remains possible.
theorem optional_kanac (t : Window) (r : Root) (h : before t 0) :
    choices t .vedic .atmane r = [.finite .lit, .kanac] ∧
    .kanac ∉ choices t .vedic .parasmai r := by
  simp [choices, (before_iff t 0).mp h]

-- coverage: 3.2.107 | optional_kvasu | On the Vedic parasmaipada branch kvasu can replace lit while retention remains possible.
theorem optional_kvasu (t : Window) (r : Root) (h : before t 0) :
    choices t .vedic .parasmai r = [.finite .lit, .kvasu] ∧
    .kvasu ∉ choices t .vedic .atmane r := by
  simp [choices, (before_iff t 0).mp h]

-- coverage: 3.2.108 | spoken_kvasu | Regular spoken kvasu is restricted to past parasmaipada sad, vas and sru and excludes kanac.
theorem spoken_kvasu (t : Window) (p : Pada) (r : Root) :
    (.kvasu ∈ choices t .spoken p r ↔
      before t 0 ∧ p = .parasmai ∧ (r = .sad ∨ r = .vas ∨ r = .sru)) ∧
    .kanac ∉ choices t .spoken p r := by
  by_cases h : t.last < 0
  · by_cases q : p = .parasmai ∧ (r = .sad ∨ r = .vas ∨ r = .sru) <;>
      simp [choices, before_iff, h, q]
  · simp [choices, before_iff, h]

/-- Optional spoken replacement leaves the regular finite branch intact,
including on an uncertain timeline. -/
theorem finite_preserved (t : Window) (p : Pada) (r : Root) (l : Lakara) :
    .finite l ∈ choices t .spoken p r ↔ ordinary t = some l := by
  by_cases h : t.last < 0
  · by_cases q : p = .parasmai ∧ (r = .sad ∨ r = .vas ∨ r = .sru) <;>
      simp [choices, ordinary, pastOnly, h, q, eq_comm]
  · simp [choices, ordinary, pastOnly, h]

/-! ## Lexical supplements, 3.2.109

The Kāśikā and Nyāsa treat these as special formations. The stems below
already reflect reduplication, contraction or samprasāraṇa. The renderer
handles the contrast of iṭ before -vān with its absence before -uṣaḥ.
The scope is masculine nominative and genitive singular. The three iṇ
variants are examples, not a claim that these are its only preverbs.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.109.htm
https://avg-sanskrit.org/sutras/3-2-109.html
-/

inductive Lexical where
  | kvasu (base : String) (insertI : Bool)
  | kanac (base : String)
  deriving DecidableEq

def Lexical.nom : Lexical → String
  | .kvasu stem aug => stem ++ (if aug then "i" else "") ++ "vān"
  | .kanac stem => stem ++ "ānaḥ"

def Lexical.gen : Lexical → String
  | .kvasu stem _ => stem ++ "uṣaḥ"
  | .kanac stem => stem ++ "ānasya"

/-- Nañ is separate from the preverb slot. The special agentive kānac
for anu-vac is independent of the regular spoken kvasu test. -/
def lexical (t : Window) (r : Root) (p : Option Preverb) (negative : Bool)
    (role : Role) : Option Lexical :=
  pastOnly t <| match r, p, negative, role with
    | .iGo, some .upa, false, .agent => some (.kvasu "upey" true)
    | .iGo, some .sam, false, .agent => some (.kvasu "samīy" true)
    | .iGo, none, false, .agent => some (.kvasu "īy" true)
    | .asEat, none, true, .agent => some (.kvasu "anāś" false)
    | .vac, some .anu, false, .agent => some (.kanac "anūc")
    | _, _, _, _ => none

-- coverage: 3.2.109 | lexical_contrast | Special agent forms for upa-i, negative as and anu-vac with the strong and weak it contrast.
theorem lexical_contrast (t : Window) (h : before t 0) :
    (lexical t .iGo (some .upa) false .agent).map Lexical.nom = some "upeyivān" ∧
    (lexical t .iGo (some .upa) false .agent).map Lexical.gen = some "upeyuṣaḥ" ∧
    (lexical t .asEat none true .agent).map Lexical.nom = some "anāśvān" ∧
    lexical t .asEat none false .agent = none ∧
    (lexical t .vac (some .anu) false .agent).map Lexical.nom = some "anūcānaḥ" ∧
    lexical t .vac (some .anu) false .patient = none := by
  simp only [lexical, pastOnly, if_pos ((before_iff t 0).mp h)]
  decide

theorem weak_stem_loses_augment (s : String) :
    (Lexical.kvasu s true).gen = (Lexical.kvasu s false).gen := rfl

/-- The inherited time restriction survives every branch, including
attested exceptions and both kinds of optional replacement. -/
theorem outside_past (t : Window) (h : ¬before t 0) (r : Root) (p : Option Preverb)
    (u : Support) (d : Reading) (style : Register) (pada : Pada)
    (negative : Bool) (role : Role) :
    compound t r p u d = none ∧ primary t r = [] ∧ ordinary t = none ∧
    choices t style pada r = [] ∧ lexical t r p negative role = none := by
  have ht : ¬t.last < 0 := fun he => h ((before_iff t 0).mpr he)
  simp [compound, primary, ordinary, choices, lexical, pastOnly, ht]

/-! Boundary tests with today's beginning six ticks before speech. -/

example : ordinary ⟨-9, -7, -6, by decide, by decide⟩ = some .lang := by decide
example : ordinary ⟨-9, -6, -6, by decide, by decide⟩ = some .lung := by decide
example : choices ⟨-9, -1, -6, by decide, by decide⟩ .spoken .parasmai .sru =
    [.finite .lung, .kvasu] := by decide
example : choices ⟨-9, 0, -6, by decide, by decide⟩ .vedic .atmane .ci = [] := by decide
example : compound ⟨-9, -1, -6, by decide, by decide⟩ .kriBuy (some .vi)
    (.object .grain) .ordinary = none := by decide
example : compound ⟨-9, -1, -6, by decide, by decide⟩ .jan none
    (.ablative .horse) .ordinary = none := by decide

end Panini.Batch.B044
