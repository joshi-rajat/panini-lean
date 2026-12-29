import Std

/-!
# Aṣṭādhyāyī 4.3.88–107 · taddhita derivations

The inputs are normalized IAST stems, the case relations of their paraphrase
and semantic facts. We compute the affix on the derivational branch, including
the base transfer of 4.3.100 and the later elision of 4.3.107. `none` means
the requested construction fails its guards in this fragment. It says
nothing about other constructions. `prior` stands for an earlier independent
affix (e.g. aṇ under 4.1.83 or cha after a vṛddha base under 4.2.114).
The hypotheses of those earlier rules are outside the selector.

Readings and examples follow Kāśikāvṛtti and Nyāsa, ad 4.3.87–107, including
the restrictions on dvandvas, the two places of residence, the *plural*
comparison in 4.3.100, and direct pupils in 4.3.104. We follow Bālamanoramā
ad 4.3.102 for the extended Vedic domain including Kalpa.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.88.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.90.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.93.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.99.htm
* https://www.premabase.com/siddhanta-kaumudi/p29/index.html (SK 1479, pāṇina)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.100.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.102.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.104.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.107.htm

Lexical lists are samples of the cited gaṇas. An unlisted term must be
outside the corresponding full gaṇa for a fallback to be informative.
No inference of lexical senses, biography or historical chronology, no
later exceptions in 4.3.108ff., student affixes, accent or inflection.
-/

namespace Panini.Batch.B084

inductive Case where
  | nom | acc | instr | dat | abl | gen | loc
  deriving DecidableEq, Repr

/-- Separate markers matter even when the eventual sound is the same. -/
inductive Affix where
  | «aṇ» | «añ» | cha | «chaṇ» | «ñya» | «ḍhak» | «ḍhañ» | yak
  | «ṭhak» | «ṭhañ» | vun | «vuñ» | kan | «ṇini»
  deriving DecidableEq, Repr

structure Plan where
  stem : String
  suffix : Affix
  luk : Bool := false
  deriving DecidableEq, Repr

def attach (s : String) (a : Affix) : Plan := ⟨s, a, false⟩

def Plan.visible (p : Plan) : Option Affix := if p.luk then none else some p.suffix

/-! ## Topic of a work, 4.3.88 -/

/-- Only the named examples of the open class are included. In particular
we do not infer cha for an arbitrary coordinate compound. -/
def topicNames : List String :=
  ["śiśukranda", "yamasabha", "indrajanana", "pradyumnāgamana"]

def workOn (x : String) (c : Case) (book : Bool) : Option Plan :=
  if c == .acc && book then
    some (attach x (if topicNames.contains x then .cha else .«aṇ»))
  else none

-- coverage: 4.3.88 | topic_cha_iff | Accusative subject of a composed book with four named examples and ordinary aṇ elsewhere in the sample.
theorem topic_cha_iff (x : String) (c : Case) (book : Bool) :
    workOn x c book = some (attach x .cha) ↔
      c = .acc ∧ book = true ∧
      (x = "śiśukranda" ∨ x = "yamasabha" ∨ x = "indrajanana" ∨
        x = "pradyumnāgamana") := by
  have names : x ∈ topicNames ↔ (x = "śiśukranda" ∨ x = "yamasabha" ∨
      x = "indrajanana" ∨ x = "pradyumnāgamana") := by simp [topicNames]
  rw [← names]
  by_cases h : x ∈ topicNames <;> by_cases hc : c = .acc <;>
    cases book <;> simp [workOn, h, hc, attach]

theorem topic_contrasts :
    workOn "devāsura" .acc true = some (attach "devāsura" .«aṇ») ∧
    workOn "śiśukranda" .nom true = none ∧
    workOn "śiśukranda" .acc false = none := by decide

/-! ## Residence and ancestry, 4.3.89–94 -/

/-- A person can reside in a place distinct from all ancestral places
and can be devoted to yet other objects. These lists are independent. -/
structure Profile where
  current : List String := []
  ancestral : List String := []
  devotion : List String := []
  livesByArms : Bool := false
  deriving DecidableEq, Repr

/-- Shared *saḥ ... asya* frame. The stem tested for membership belongs
to the paraphrase, even when 4.3.100 changes the eventual base. -/
def asya (c r : Case) (x : String) (facts : List String) (p : Plan) : Option Plan :=
  if c == .nom && r == .gen && facts.contains x then some p else none

theorem asya_iff (c r : Case) (x : String) (facts : List String) (p y : Plan) :
    asya c r x facts p = some y ↔
      c = .nom ∧ r = .gen ∧ x ∈ facts ∧ p = y := by
  unfold asya
  split <;> simp_all [and_assoc]

def residence (u : Profile) (c r : Case) (x : String) (prior : Affix) : Option Plan :=
  asya c r x u.current (attach x prior)

-- coverage: 4.3.89 | residence_iff | Nominative current abode and genitive possessor license the prior affix regardless of ancestry.
theorem residence_iff (u : Profile) (c r : Case) (x : String) (a : Affix) (y : Plan) :
    residence u c r x a = some y ↔
      c = .nom ∧ r = .gen ∧ x ∈ u.current ∧ attach x a = y :=
  asya_iff ..

def «śaṇḍika» : List String := ["śaṇḍika", "sarvasena", "sarvakeśa", "śaka"]
def sindhu : List String := ["sindhu", "varṇu", "gandhāra", "kamboja", "kaśmīra"]
def «takṣaśilā» : List String := ["takṣaśilā", "vatsoddharaṇa", "grāmaṇī", "barbara"]

/-- The two ordered series in 4.3.94, read by yathāsaṅkhya. -/
def fourPairs : List (String × Affix) :=
  ["tūdī", "śalātura", "varmatī", "kūcavāra"].zip [.«ḍhak», .«chaṇ», .«ḍhañ», .yak]

def lexicalOrigin (x : String) : Option Affix :=
  if x ∈ «śaṇḍika» then some .«ñya»
  else if x ∈ sindhu then some .«aṇ»
  else if x ∈ «takṣaśilā» then some .«añ»
  else fourPairs.lookup x

/-- The lexical exceptions override even a mountain interpretation of
a Śaṇḍika name (Nyāsa on 4.3.92). The arms condition concerns the
person. The mountain condition concerns the place. -/
def originAffix (x : String) (mountain arms : Bool) (prior : Affix) : Affix :=
  (lexicalOrigin x).getD (if mountain && arms then .cha else prior)

def origin (u : Profile) (c r : Case) (x : String) (mountain : Bool)
    (prior : Affix) : Option Plan :=
  asya c r x u.ancestral (attach x (originAffix x mountain u.livesByArms prior))

-- coverage: 4.3.90 | origin_iff | The genitive relation uses the forebears' places, independent of current residence.
theorem origin_iff (u : Profile) (c r : Case) (x : String) (m : Bool)
    (a : Affix) (y : Plan) :
    origin u c r x m a = some y ↔
      c = .nom ∧ r = .gen ∧ x ∈ u.ancestral ∧
      attach x (originAffix x m u.livesByArms a) = y :=
  asya_iff ..

-- coverage: 4.3.91 | mountain_cha_iff | Outside the listed overrides and with a non-cha prior affix, cha requires both a mountain homeland and a livelihood by arms.
theorem mountain_cha_iff (u : Profile) (c r : Case) (x : String) (m : Bool)
    (a : Affix) (hx : lexicalOrigin x = none) (ha : a ≠ .cha) :
    origin u c r x m a = some (attach x .cha) ↔
      c = .nom ∧ r = .gen ∧ x ∈ u.ancestral ∧ m = true ∧ u.livesByArms = true := by
  rw [origin_iff]
  cases m <;> cases hb : u.livesByArms <;> simp [attach, originAffix, hx, ha, hb]

-- coverage: 4.3.92 | shandika_override | Sampled Śaṇḍika members select ñya in the ancestral sense even when 4.3.91 would otherwise give cha.
theorem shandika_override (x : String) (hx : x ∈ «śaṇḍika») (m b : Bool) (a : Affix) :
    originAffix x m b a = .«ñya» := by
  simp [originAffix, lexicalOrigin, hx]

private theorem sindhu_distinct : ∀ x ∈ sindhu, x ∉ «śaṇḍika» := by decide
private theorem taxila_distinct :
    ∀ x ∈ «takṣaśilā», x ∉ «śaṇḍika» ∧ x ∉ sindhu := by decide

-- coverage: 4.3.93 | distinct_ganas | The two disjoint sampled groups override any earlier choice with aṇ and añ respectively in the ancestral sense.
theorem distinct_ganas (x : String) (m b : Bool) (a : Affix) :
    (x ∈ sindhu → originAffix x m b a = .«aṇ») ∧
    (x ∈ «takṣaśilā» → originAffix x m b a = .«añ») := by
  constructor
  · intro h
    simp [originAffix, lexicalOrigin, sindhu_distinct x h, h]
  · intro h
    obtain ⟨hs, ht⟩ := taxila_distinct x h
    simp [originAffix, lexicalOrigin, hs, ht, h]

-- coverage: 4.3.94 | ordered_origins | All four ordered pairs determine the ancestral suffix irrespective of the earlier choice and mountain test.
theorem ordered_origins (m b : Bool) (a : Affix) :
    originAffix "tūdī" m b a = .«ḍhak» ∧
    originAffix "śalātura" m b a = .«chaṇ» ∧
    originAffix "varmatī" m b a = .«ḍhañ» ∧
    originAffix "kūcavāra" m b a = .yak := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem residence_origin_contrasts :
    let u : Profile :=
      { current := ["srughna", "śaṇḍika"]
        ancestral := ["hṛdgola", "śaṇḍika"]
        livesByArms := true }
    residence u .nom .gen "srughna" .«aṇ» = some (attach "srughna" .«aṇ») ∧
    origin u .nom .gen "srughna" false .«aṇ» = none ∧
    residence u .nom .gen "hṛdgola" .«aṇ» = none ∧
    origin u .nom .gen "hṛdgola" true .«aṇ» = some (attach "hṛdgola" .cha) ∧
    residence u .nom .gen "śaṇḍika" .«aṇ» = some (attach "śaṇḍika" .«aṇ») ∧
    origin u .nom .gen "śaṇḍika" true .«aṇ» = some (attach "śaṇḍika" .«ñya») := by
  decide

/-! ## Devotion or preference, 4.3.95–100 -/

/-- The singular or dual ruler term can differ from the territorial stem.
The comparison is between the two *plural* forms, supplied in the same case.
We use four territories exemplified by Kāśikā 4.3.100. -/
inductive Country where
  | «aṅga» | «vaṅga» | madra | «vṛji»
  deriving DecidableEq, Repr

def Country.stem : Country → String
  | .«aṅga» => "aṅga"
  | .«vaṅga» => "vaṅga"
  | .madra => "madra"
  | .«vṛji» => "vṛji"

def Country.plural : Country → String
  | .«aṅga» => "aṅgāḥ"
  | .«vaṅga» => "vaṅgāḥ"
  | .madra => "madrāḥ"
  | .«vṛji» => "vṛjayaḥ"

/-- Territorial derivations in this fragment, cf. 4.2.124–125 and
4.2.131. The kan cases make restoration of the base audible. -/
def Country.plan (land : Country) : Plan :=
  attach land.stem (match land with
    | .«aṅga» | .«vaṅga» => .«vuñ»
    | .madra | .«vṛji» => .kan)

inductive ObjectKind where
  | inanimate | place | period | person | gotra | «kṣatriyaName»
  | regional (land : Country) (ruler : Bool) (plural : String)
  deriving DecidableEq, Repr

/-- For the bahulam rule we take positive examples from usage. In the
gotra and kṣatriya branches the contrasts are pāṇina and paurava.
No inference of unrestricted optionality from bahulam. -/
def families : List String := ["aupagava", "kāpaṭava"]
def warriors : List String := ["nakula", "sahadeva", "sāmba"]

def preferred (x : String) (kind : ObjectKind) (prior : Affix) : Plan :=
  match kind with
  | .inanimate => attach x .«ṭhak»
  | .place | .period => attach x prior
  | .person =>
    if x == "mahārāja" then attach x .«ṭhañ»
    else if x == "vāsudeva" || x == "arjuna" then attach x .vun
    else attach x prior
  | .gotra => attach x (if families.contains x then .«vuñ» else prior)
  | .«kṣatriyaName» => attach x (if warriors.contains x then .«vuñ» else prior)
  | .regional land ruler pl =>
    if ruler && pl == land.plural then land.plan else attach x prior

def devotion (u : Profile) (c r : Case) (x : String) (k : ObjectKind)
    (a : Affix) : Option Plan :=
  asya c r x u.devotion (preferred x k a)

-- coverage: 4.3.95 | devotion_iff | The same case frame now tests devotion to the source referent, independently of either residence relation.
theorem devotion_iff (u : Profile) (c r : Case) (x : String) (k : ObjectKind)
    (a : Affix) (y : Plan) :
    devotion u c r x k a = some y ↔
      c = .nom ∧ r = .gen ∧ x ∈ u.devotion ∧ preferred x k a = y :=
  asya_iff ..

/-- Place and time are inanimate in this classification, and excluded
separately by the rule. -/
def insentient : ObjectKind → Bool
  | .inanimate | .place | .period => true
  | _ => false

-- coverage: 4.3.96 | thak_iff | For a non-ṭhak prior, only an insentient object other than a place or time takes ṭhak in this devotion fragment.
theorem thak_iff (x : String) (k : ObjectKind) (a : Affix) (ha : a ≠ .«ṭhak») :
    (preferred x k a).suffix = .«ṭhak» ↔
      insentient k = true ∧ k ≠ .place ∧ k ≠ .period := by
  cases k with
  | regional land ruler pl =>
    cases land <;> simp [preferred, Country.plan, insentient, attach, ha] <;>
      split <;> simp [ha]
  | _ =>
    simp [preferred, insentient, attach, ha] <;>
      repeat' first | split | simp [ha]

-- coverage: 4.3.97 | maharaja_iff | The personal-name branch picks ṭhañ exactly for mahārāja if the prior is different.
theorem maharaja_iff (x : String) (a : Affix) (ha : a ≠ .«ṭhañ») :
    (preferred x .person a).suffix = .«ṭhañ» ↔ x = "mahārāja" := by
  by_cases h : x = "mahārāja"
  · simp [preferred, attach, h]
  · simp [preferred, attach, h]
    split <;> simp [ha]

-- coverage: 4.3.98 | vun_iff | Vāsudeva and Arjuna as individuals select vun, distinguished from the patronymic vuñ.
theorem vun_iff (x : String) (a : Affix) (ha : a ≠ .vun) :
    (preferred x .person a).suffix = .vun ↔ x = "vāsudeva" ∨ x = "arjuna" := by
  by_cases h : x = "mahārāja"
  · subst x
    exact (show (preferred "mahārāja" .person .«aṇ»).suffix = .vun ↔
      "mahārāja" = "vāsudeva" ∨ "mahārāja" = "arjuna" by decide)
  · simp [preferred, attach, h]
    split <;> simp_all

-- coverage: 4.3.99 | bahulam_iff | Two sampled gotra and three established warrior names trigger vuñ in their own senses only, with the control cases left to an earlier affix.
theorem bahulam_iff (x : String) (a : Affix) (ha : a ≠ .«vuñ») :
    ((preferred x .gotra a).suffix = .«vuñ» ↔ x = "aupagava" ∨ x = "kāpaṭava") ∧
    ((preferred x .«kṣatriyaName» a).suffix = .«vuñ» ↔
      x = "nakula" ∨ x = "sahadeva" ∨ x = "sāmba") := by
  have hf : x ∈ families ↔ x = "aupagava" ∨ x = "kāpaṭava" := by simp [families]
  have hw : x ∈ warriors ↔ x = "nakula" ∨ x = "sahadeva" ∨ x = "sāmba" := by
    simp [warriors]
  rw [← hf, ← hw]
  constructor
  · by_cases h : x ∈ families <;> simp [preferred, attach, ha, h]
  · by_cases h : x ∈ warriors <;> simp [preferred, attach, ha, h]

-- coverage: 4.3.100 | ruler_transfer | Four territories transfer both stem and affix to a ruler exactly on plural agreement, independent of the actual input stem.
theorem ruler_transfer (x pl : String) (land : Country) (ruler : Bool) (a : Affix) :
    preferred x (.regional land ruler pl) a =
      if ruler = true ∧ pl = land.plural then land.plan else attach x a := by
  simp [preferred]

/-- Agreement is recoverable from a change of stem, even if the two
suffixes coincide. -/
theorem restored_stem_iff (x pl : String) (land : Country) (ruler : Bool)
    (a : Affix) (hx : x ≠ land.stem) :
    (preferred x (.regional land ruler pl) a).stem = land.stem ↔
      ruler = true ∧ pl = land.plural := by
  rw [ruler_transfer]
  split <;> simp_all [Country.plan, attach]

theorem devotion_contrasts :
    preferred "srughna" .place .«aṇ» = attach "srughna" .«aṇ» ∧
    preferred "grīṣma" .period .«aṇ» = attach "grīṣma" .«aṇ» ∧
    preferred "devadatta" .person .«aṇ» = attach "devadatta" .«aṇ» ∧
    preferred "pāṇina" .gotra .cha = attach "pāṇina" .cha ∧
    preferred "paurava" .«kṣatriyaName» .cha = attach "paurava" .cha ∧
    preferred "nakula" .person .«aṇ» = attach "nakula" .«aṇ» ∧
    preferred "nakula" .«kṣatriyaName» .«aṇ» = attach "nakula" .«vuñ» ∧
    preferred "mādra" (.regional .madra false "madrāḥ") .cha = attach "mādra" .cha ∧
    preferred "mādra" (.regional .madra true "mādrāḥ") .cha = attach "mādra" .cha ∧
    preferred "mādra" (.regional .madra true "madrāḥ") .cha = attach "madra" .kan := by
  decide

/-! ## Promulgation, 4.3.101–107

A `lineage` starts with the immediate teacher, followed by that teacher's
teacher and so on. The ordinary verse and the phonetic treatise are the
commentaries' non-Vedic controls. The ṇini conditions are a union. Here we
study 4.3.104 before the later overrides for Kalāpin and Chagalin. For
4.3.105 `ancient` is the traditional attribution, not a computed date. -/

inductive Activity where
  | promulgate | compose | recite
  deriving DecidableEq, Repr

inductive Genre where
  | mantra | brahmana | kalpa | verse | phonetics | other
  deriving DecidableEq, Repr

def Genre.vedic : Genre → Bool
  | .mantra | .brahmana | .kalpa => true
  | _ => false

structure Speaker where
  name : String
  sage : Bool := false
  ancient : Bool := false
  lineage : List String := []
  deriving DecidableEq, Repr

def tittiri : List String := ["tittiri", "varatantu", "khaṇḍika", "ukha"]
def saunaka : List String :=
  ["śaunaka", "vājasaneya", "khāṇḍāyana", "kaṭhaśāṭha", "talavakāra"]

def direct (s : Speaker) : Bool :=
  s.lineage.head? == some "kalāpin" || s.lineage.head? == some "vaiśampāyana"

def sagePair (s : Speaker) : Bool :=
  s.sage && (s.name == "kāśyapa" || s.name == "kauśika")

def earlyWork (s : Speaker) (g : Genre) : Bool :=
  s.ancient && s.sage && (g == .brahmana || g == .kalpa)

def spokenAffix (s : Speaker) (g : Genre) (prior : Affix) : Affix :=
  if g.vedic then
    if tittiri.contains s.name then .«chaṇ»
    else if sagePair s || direct s || earlyWork s g || saunaka.contains s.name then .«ṇini»
    else prior
  else prior

def transmission (s : Speaker) (g : Genre) (prior : Affix) : Plan :=
  ⟨s.name, spokenAffix s g prior,
    g.vedic && (s.name == "kaṭha" || s.name == "caraka")⟩

def prokta (s : Speaker) (c : Case) (action : Activity) (g : Genre)
    (a : Affix) : Option Plan :=
  if c == .instr && action == .promulgate then some (transmission s g a)
  else none

-- coverage: 4.3.101 | promulgation_iff | Instrumental expounder with promulgation, distinct from mere composition or recitation.
theorem promulgation_iff (s : Speaker) (c : Case) (act : Activity) (g : Genre)
    (a : Affix) (p : Plan) :
    prokta s c act g a = some p ↔
      c = .instr ∧ act = .promulgate ∧ transmission s g a = p := by
  unfold prokta
  split <;> simp_all [and_assoc]

-- coverage: 4.3.102 | chan_iff | With a non-chaṇ prior, the four named speakers license chaṇ exactly in an extended Vedic context.
theorem chan_iff (s : Speaker) (g : Genre) (a : Affix) (ha : a ≠ .«chaṇ») :
    spokenAffix s g a = .«chaṇ» ↔
      g.vedic = true ∧ (s.name = "tittiri" ∨ s.name = "varatantu" ∨
        s.name = "khaṇḍika" ∨ s.name = "ukha") := by
  have names : s.name ∈ tittiri ↔
      s.name = "tittiri" ∨ s.name = "varatantu" ∨
      s.name = "khaṇḍika" ∨ s.name = "ukha" := by simp [tittiri]
  rw [← names]
  by_cases hv : g.vedic = true <;> by_cases ht : s.name ∈ tittiri <;>
    simp [spokenAffix, hv, ht, ha] <;> split <;> simp [ha]

/-- Characterize all non-prior ṇini results in one statement, including
the fact that a remote ancestor of the teacher cannot trigger 4.3.104. -/
theorem nini_iff (s : Speaker) (g : Genre) (a : Affix) (ha : a ≠ .«ṇini») :
    spokenAffix s g a = .«ṇini» ↔
      g.vedic = true ∧ s.name ∉ tittiri ∧
        ((s.sage = true ∧ (s.name = "kāśyapa" ∨ s.name = "kauśika")) ∨
         (s.lineage.head? = some "kalāpin" ∨ s.lineage.head? = some "vaiśampāyana") ∨
         (s.ancient = true ∧ s.sage = true ∧ (g = .brahmana ∨ g = .kalpa)) ∨
         s.name ∈ saunaka) := by
  have step : spokenAffix s g a = .«ṇini» ↔
      g.vedic = true ∧ s.name ∉ tittiri ∧
      (sagePair s || direct s || earlyWork s g || saunaka.contains s.name) = true := by
    by_cases hv : g.vedic = true <;> by_cases ht : s.name ∈ tittiri <;>
      simp only [spokenAffix, hv, ht, List.contains_iff_mem, if_true,
        if_false, false_and, not_false_eq_true, not_true_eq_false, true_and, ha] <;>
      first | rfl | decide | split <;> simp_all
  rw [step]
  simp [sagePair, direct, earlyWork, and_assoc, or_assoc]

-- coverage: 4.3.103 | sage_pair_kalpa | For isolated Kāśyapa and Kauśika in Kalpa, ṇini overrides cha for the sage but leaves the modern namesake unchanged.
theorem sage_pair_kalpa (x : String) (h : x = "kāśyapa" ∨ x = "kauśika") (seer : Bool) :
    prokta {name := x, sage := seer} .instr .promulgate .kalpa .cha =
      some (attach x (if seer then .«ṇini» else .cha)) := by
  rcases h with rfl | rfl <;> cases seer <;> decide

-- coverage: 4.3.104 | pupil_iff | In the isolated mantra branch with an ordinary aṇ prior, only the immediately preceding teacher in the lineage counts.
theorem pupil_iff (x : String) (teachers : List String)
    (ht : x ∉ tittiri) (hs : x ∉ saunaka) :
    spokenAffix {name := x, lineage := teachers} .mantra .«aṇ» = .«ṇini» ↔
      (∃ tail, teachers = "kalāpin" :: tail) ∨
      (∃ tail, teachers = "vaiśampāyana" :: tail) := by
  rw [nini_iff _ _ _ (by decide)]
  cases teachers <;> simp [Genre.vedic, ht, hs]

-- coverage: 4.3.105 | early_sage_iff | Isolate the age, sage and Brāhmaṇa-or-Kalpa conditions using an expounder outside the other special lexical groups.
theorem early_sage_iff (x : String) (seer ancient : Bool) (g : Genre)
    (ht : x ∉ tittiri) (hs : x ∉ saunaka)
    (hka : x ≠ "kāśyapa") (hko : x ≠ "kauśika") :
    spokenAffix {name := x, sage := seer, ancient := ancient} g .«aṇ» = .«ṇini» ↔
      ancient = true ∧ seer = true ∧ (g = .brahmana ∨ g = .kalpa) := by
  rw [nini_iff _ _ _ (by decide)]
  cases g <;> simp [Genre.vedic, ht, hs, hka, hko]

private theorem saunaka_distinct : ∀ x ∈ saunaka, x ∉ tittiri := by decide

-- coverage: 4.3.106 | saunaka_vedic | Five Śaunaka members take ṇini in the Vedic domain and keep the earlier affix for ordinary verse or phonetics.
theorem saunaka_vedic (s : Speaker) (h : s.name ∈ saunaka) (g : Genre) (a : Affix) :
    spokenAffix s g a = if g.vedic then .«ṇini» else a := by
  simp [spokenAffix, saunaka_distinct _ h, h]

-- coverage: 4.3.107 | prokta_luk_iff | Exactly Kaṭha and Caraka undergo elision in a successful Vedic prokta construction, preserving the underlying selection.
theorem prokta_luk_iff (s : Speaker) (c : Case) (act : Activity) (g : Genre)
    (a : Affix) :
    (prokta s c act g a).map Plan.visible = some none ↔
      c = .instr ∧ act = .promulgate ∧ g.vedic = true ∧
        (s.name = "kaṭha" ∨ s.name = "caraka") := by
  unfold prokta
  split <;> simp_all [transmission, Plan.visible, and_assoc]
  intro _
  by_cases hk : s.name = "kaṭha" <;> simp [hk]

theorem katha_caraka_contrasts :
    let k : Speaker := {name := "kaṭha", lineage := ["vaiśampāyana"]}
    let c : Speaker := {name := "caraka"}
    let joint : Speaker := {name := "kaṭhaśāṭha"}
    prokta k .instr .promulgate .mantra .«aṇ» = some ⟨"kaṭha", .«ṇini», true⟩ ∧
    prokta c .instr .promulgate .mantra .«aṇ» = some ⟨"caraka", .«aṇ», true⟩ ∧
    prokta k .instr .promulgate .verse .«aṇ» = some (attach "kaṭha" .«aṇ») ∧
    prokta c .instr .promulgate .verse .«aṇ» = some (attach "caraka" .«aṇ») ∧
    prokta joint .instr .promulgate .mantra .«aṇ» = some (attach "kaṭhaśāṭha" .«ṇini») ∧
    prokta k .instr .compose .mantra .«aṇ» = none := by decide

theorem school_contrasts :
    direct {name := "khāṇḍāyana", lineage := ["kaṭha", "vaiśampāyana"]} = false ∧
    spokenAffix {name := "khāṇḍāyana", lineage := ["kaṭha", "vaiśampāyana"]}
      .mantra .cha = .«ṇini» ∧
    spokenAffix {name := "haridru", lineage := ["kalāpin", "vaiśampāyana"]}
      .mantra .«aṇ» = .«ṇini» ∧
    spokenAffix {name := "śaunaka"} .phonetics .cha = .cha ∧
    spokenAffix {name := "tittiri"} .verse .«aṇ» = .«aṇ» ∧
    spokenAffix {name := "bhāllava", sage := true, ancient := true}
      .brahmana .«aṇ» = .«ṇini» ∧
    spokenAffix {name := "yājñavalkya", sage := true}
      .brahmana .«aṇ» = .«aṇ» := by decide

/-! ## Testing the resulting stems

A small downstream realization for the examples below. It assumes ordinary
a/ā/i/ī-final bases (kan keeps the full stem), a surviving first vowel
written in IAST, and no additional morphophonemic changes. The outputs are
unaccented stems at this stage, including intermediate prokta stems before
the student derivation. No claim that an intermediate form occurs alone.

* For the vowel loss and initial vṛddhi compare 6.4.148, 7.2.117–118
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.118.htm
* For the affix shapes compare 7.1.1, 7.1.2 and 7.3.50
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
-/

private def initialGrade : List Char → List Char
  | [] => []
  | 'a' :: 'i' :: cs => 'a' :: 'i' :: cs
  | 'a' :: 'u' :: cs => 'a' :: 'u' :: cs
  | 'a' :: cs | 'ā' :: cs => 'ā' :: cs
  | 'i' :: cs | 'ī' :: cs | 'e' :: cs => 'a' :: 'i' :: cs
  | 'u' :: cs | 'ū' :: cs | 'o' :: cs => 'a' :: 'u' :: cs
  | 'ṛ' :: cs | 'ṝ' :: cs => 'ā' :: 'r' :: cs
  | c :: cs => c :: initialGrade cs

private def ending : Affix → String
  | .«aṇ» | .«añ» => "a"
  | .cha | .«chaṇ» => "īya"
  | .«ñya» | .yak => "ya"
  | .«ḍhak» | .«ḍhañ» => "eya"
  | .«ṭhak» | .«ṭhañ» => "ika"
  | .vun | .«vuñ» => "aka"
  | .kan => "ka"
  | .«ṇini» => "in"

private def gradeRequired : Affix → Bool
  | .cha | .vun | .kan => false
  | _ => true

def simpleStem (p : Plan) : Option String :=
  match p.visible with
  | none => some p.stem
  | some .kan => some (p.stem ++ "ka")
  | some a =>
    match p.stem.toList.reverse with
    | 'a' :: cs | 'ā' :: cs | 'i' :: cs | 'ī' :: cs =>
      let core := if gradeRequired a then initialGrade cs.reverse else cs.reverse
      some (String.mk core ++ ending a)
    | _ => none

/-- Elision suppresses the initial strengthening as well as the exponent. -/
theorem luk_keeps_base (p : Plan) (h : p.luk = true) :
    simpleStem p = some p.stem := by
  simp [simpleStem, Plan.visible, h]

/-- On these ordinary stems the absence of accent obscures the
distinction between ṭhak and ṭhañ (Nyāsa 4.3.97). -/
theorem thak_thanj_homographs (x : String) :
    simpleStem (attach x .«ṭhak») = simpleStem (attach x .«ṭhañ») := by
  simp [simpleStem, attach, Plan.visible]
  cases x.toList.reverse with
  | nil => rfl
  | cons c cs => split <;> rfl

theorem topic_and_home_stems :
    (workOn "śiśukranda" .acc true).bind simpleStem = some "śiśukrandīya" ∧
    (residence {current := ["srughna"]} .nom .gen "srughna" .«aṇ»).bind simpleStem =
      some "sraughna" ∧
    (origin {ancestral := ["hṛdgola"], livesByArms := true}
      .nom .gen "hṛdgola" true .«aṇ»).bind simpleStem = some "hṛdgolīya" ∧
    (origin {ancestral := ["śaṇḍika"], livesByArms := true}
      .nom .gen "śaṇḍika" true .«aṇ»).bind simpleStem = some "śāṇḍikya" ∧
    (origin {ancestral := ["takṣaśilā"]} .nom .gen "takṣaśilā" false .«aṇ»).bind
      simpleStem = some "tākṣaśila" := by decide

theorem four_origin_stems :
    let bases := ["tūdī", "śalātura", "varmatī", "kūcavāra"]
    bases.map (fun x =>
      (origin {ancestral := bases} .nom .gen x false .«aṇ»).bind simpleStem) =
      [some "taudeya", some "śālāturīya", some "vārmateya", some "kaucavārya"] := by
  decide

theorem devotion_stems :
    let u : Profile :=
      {devotion := ["apūpa", "mahārāja", "arjuna", "vāsudeva", "nakula", "pāṇina"]}
    (devotion u .nom .gen "apūpa" .inanimate .«aṇ»).bind simpleStem = some "āpūpika" ∧
    (devotion u .nom .gen "mahārāja" .person .«aṇ»).bind simpleStem = some "māhārājika" ∧
    (devotion u .nom .gen "arjuna" .person .«aṇ»).bind simpleStem = some "arjunaka" ∧
    (devotion u .nom .gen "vāsudeva" .person .cha).bind simpleStem = some "vāsudevaka" ∧
    (devotion u .nom .gen "nakula" .«kṣatriyaName» .«aṇ»).bind simpleStem = some "nākulaka" ∧
    (devotion u .nom .gen "pāṇina" .gotra .cha).bind simpleStem = some "pāṇinīya" := by
  decide

theorem restored_stems :
    let u : Profile := {devotion := ["mādra", "vārjya", "vāṅga"]}
    (devotion u .nom .gen "mādra" (.regional .madra true "madrāḥ") .cha).bind
      simpleStem = some "madraka" ∧
    (devotion u .nom .gen "vārjya" (.regional .«vṛji» true "vṛjayaḥ") .cha).bind
      simpleStem = some "vṛjika" ∧
    (devotion u .nom .gen "vāṅga" (.regional .«vaṅga» true "vaṅgāḥ") .cha).bind
      simpleStem = some "vāṅgaka" := by decide

theorem promulgation_stems :
    let k : Speaker := {name := "kaṭha", lineage := ["vaiśampāyana"]}
    (prokta {name := "pāṇini"} .instr .promulgate .other .cha).bind simpleStem =
      some "pāṇinīya" ∧
    (prokta {name := "tittiri"} .instr .promulgate .mantra .«aṇ»).bind simpleStem =
      some "taittirīya" ∧
    (prokta {name := "kāśyapa", sage := true} .instr .promulgate .kalpa .cha).bind
      simpleStem = some "kāśyapin" ∧
    (prokta {name := "śaunaka"} .instr .promulgate .mantra .cha).bind simpleStem =
      some "śaunakin" ∧
    (prokta k .instr .promulgate .mantra .«aṇ»).bind simpleStem = some "kaṭha" ∧
    (prokta k .instr .promulgate .verse .«aṇ»).bind simpleStem = some "kāṭha" := by
  decide

end Panini.Batch.B084
