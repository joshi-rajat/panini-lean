import Std

/-!
# Pāṇini 4.3.48–67 · Selecting taddhita affixes

The input supplies the sense, case relation, and a morphological analysis
of the base. The output lists alternative technical affixes before any
it-deletion, strengthening, stem changes or inflection. An empty list means
no licence in this fragment. In particular, it does not exclude derivation
under a different sūtra.

References

* [Kāśikāvṛtti](https://sa.wikisource.org/wiki/काशिकावृत्तिः/चतुर्थोध्यायः),
  on 4.3.14, 47–67. This supplies the case frames, optionality and exceptions,
  including the parimukhādi restriction, the owl and the two uses of asti.
* [Siddhāntakaumudī and Bālamanoramā on 4.3.49](https://ashtadhyayi.com/sutraani/4/3/49)
  for the analysis of avarasamā.
* [Sūtrapāṭha](https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt)
  for the numbered rules.

Scope is local. In particular 4.3.51–52 use the night terms of 4.3.14,
4.3.54 and 59 use selected gaṇa entries, and 4.3.66–67 assume ordinary
commentary subjects outside the special domains beginning at 4.3.68.
Two-vowel subjects are left to 4.3.72. Compounds are analysed
before sandhi, in two members. Lexical strings are normalized IAST stems.
-/

namespace Panini.Batch.B082

inductive Affix where
  | vun | «vuñ» | «ṭhañ» | «aṇ» | yat | «ḍhañ» | «ñya» | cha | kha | kan
  deriving DecidableEq, Repr

inductive Case where
  | nom | gen | loc | other
  deriving DecidableEq, Repr

inductive Payment where
  | debt | alms
  deriving DecidableEq, Repr

inductive Subject where
  | mrga | owl | other
  deriving DecidableEq, Repr

inductive Referent where
  | speechSound | ornament | other
  deriving DecidableEq, Repr

/-- The case of the possessor is distinct from the case of the base. -/
inductive Relation where
  | due (payment : Payment)
  | vyaharati (subject : Subject)
  | endured (possessor : Case)
  | present (referent : Referent)
  | birth
  | commentary
  deriving DecidableEq, Repr

inductive Sound where
  | consonant | vowel (udatta : Bool)
  deriving DecidableEq, Repr

inductive Compound where
  | avyayibhava | ordinary
  deriving DecidableEq, Repr

/-- Temporal readings include metonymic season names. The caller supplies
the body-part reading, the compound analysis and the status of a name as a
subject for exposition. The latter needs only a prosodic transcription. -/
inductive Base where
  | time (lemma : String)
  | nominal (lemma : String) (bodyPart : Bool)
  | finiteVerb (form : String)
  | compound (kind : Compound) (first last : String)
  | topic (sounds : List Sound)
  deriving DecidableEq, Repr

private def offer (condition : Prop) [Decidable condition] (xs : List Affix) : List Affix :=
  if condition then xs else []

private theorem mem_offer {p : Prop} [Decidable p] {xs : List Affix} {a : Affix} :
    a ∈ offer p xs ↔ p ∧ a ∈ xs := by
  by_cases h : p <;> simp [offer, h]

private def debts : Base → List Affix
  | .time s =>
    offer (s ∈ ["kalāpin", "aśvattha", "yavabusa"]) [.vun] ++
    offer (s ∈ ["grīṣma", "avarasamā"]) [.«vuñ»] ++
    offer (s ∈ ["saṃvatsara", "āgrahāyaṇī"]) [.«ṭhañ», .«vuñ»]
  | _ => []

private def night : Base → List Affix
  | .time s => offer (s = "niśā" ∨ s = "pradoṣa") [.«aṇ», .«ṭhañ»]
  | _ => []

def digadi : List String :=
  ["diś", "varga", "pūga", "gaṇa", "pakṣa", "mitra", "medhā",
   "antara", "pathin", "rahas", "alīka", "ukhā", "sākṣin", "ādi",
   "anta", "megha", "yūtha", "nyāya", "vaṃśa", "ākāśa"]

def drtiGroup : List String := ["dṛti", "kukṣi", "kalaśi", "vasti", "asti", "ahi"]

/-- 4.3.55 is the fallback for body parts. In particular, the two readings
of karṇa and lalāṭa differ in the referent of the derived word. -/
private def parts (s : String) (r : Referent) : List Affix :=
  if s ∈ drtiGroup then [.«ḍhañ»]
  else if s = "grīvā" then [.«aṇ», .«ḍhañ»]
  else if s = "jihvāmūla" ∨ s = "aṅguli" then [.cha]
  else if (s = "karṇa" ∨ s = "lalāṭa") ∧ r = .ornament then [.kan]
  else [.yat]

private def otherNouns (s : String) : List Affix :=
  offer (s = "srughna" ∨ s = "mathurā") [.«aṇ»] ++
  offer (s ∈ digadi) [.yat] ++
  offer (s ∈ drtiGroup) [.«ḍhañ»] ++
  offer (s = "gambhīra") [.«ñya»]

def parimukhadi : List (String × String) :=
  [("pari", "mukha"), ("pari", "hanu"), ("pari", "oṣṭha"), ("pari", "ulūkhala"),
   ("pari", "sīra"), ("anu", "sīra"), ("upa", "sīra"), ("upa", "sthala"),
   ("upa", "kalāpa"), ("anu", "patha"), ("anu", "khaḍga"), ("anu", "tila"),
   ("anu", "śīta"), ("anu", "māṣa"), ("anu", "yava"), ("anu", "yūpa"),
   ("anu", "vaṃśa")]

private def compounds (k : Compound) (p q : String) (r : Referent) : List Affix :=
  match k with
  | .avyayibhava =>
    offer ((p,q) ∈ parimukhadi) [.«ñya»] ++
    offer (p = "antar" ∨ (p = "pari" ∨ p = "anu") ∧ q = "grāma") [.«ṭhañ»] ++
    offer (p = "upa" ∧ q = "kūla") [.«aṇ»]
  | .ordinary => offer (q = "varga") ([.cha] ++ offer (r ≠ .speechSound) [.yat, .kha])

def vowelAccents (s : List Sound) : List Bool :=
  s.filterMap fun x => match x with
    | .vowel u => some u
    | .consonant => none

/-- In the restricted domain aṇ survives for monosyllables and for long
names without final udātta. Consonants never enter the vowel count. -/
private def topicOptions (s : List Sound) : List Affix :=
  let v := vowelAccents s
  if 3 ≤ v.length ∧ v.getLast? = some true then [.«ṭhañ»]
  else offer (v.length = 1 ∨ 3 ≤ v.length) [.«aṇ»]

private def location (b : Base) (r : Referent) : List Affix :=
  match b with
  | .nominal s true => parts s r
  | .nominal s false => otherNouns s
  | .compound k p q => compounds k p q r
  | .topic s => topicOptions s
  | _ => []

/-- The case is the relation of the source stem in the paraphrase.
The optional affixes are alternatives at a single derivational step. -/
def select (b : Base) (c : Case) : Relation → List Affix
  | .due pay => offer (c = .loc ∧ pay = .debt) (debts b)
  | .vyaharati who => offer (c = .loc ∧ who = .mrga) (night b)
  | .endured owner => offer (c = .nom ∧ owner = .gen) (night b)
  | .present r => offer (c = .loc) (location b r)
  | .birth => []
  | .commentary =>
    match b with
    | .topic s => offer (c = .gen) (topicOptions s)
    | _ => []

-- coverage: 4.3.48 | debtVun | Locative temporal readings of three season names for a debt due.
theorem debtVun (b : Base) (c : Case) (p : Payment) :
    .vun ∈ select b c (.due p) ↔
      c = .loc ∧ p = .debt ∧
      ∃ s, b = .time s ∧ s ∈ ["kalāpin", "aśvattha", "yavabusa"] := by
  cases b <;> simp [select, debts, mem_offer, and_assoc]

-- coverage: 4.3.49 | debtVunj | The vuñ licence on grīṣma and avarasamā extends to the two bases of 4.3.50.
theorem debtVunj (b : Base) (c : Case) (p : Payment) :
    .«vuñ» ∈ select b c (.due p) ↔
      c = .loc ∧ p = .debt ∧
      ∃ s, b = .time s ∧ s ∈ ["grīṣma", "avarasamā", "saṃvatsara", "āgrahāyaṇī"] := by
  cases b <;> simp [select, debts, mem_offer, and_assoc, or_assoc]

-- coverage: 4.3.50 | debtAlternatives | The complete pair of debt alternatives on saṃvatsara and āgrahāyaṇī.
theorem debtAlternatives (s : String) (h : s = "saṃvatsara" ∨ s = "āgrahāyaṇī")
    (c : Case) (p : Payment) :
    select (.time s) c (.due p) =
      if c = .loc ∧ p = .debt then [.«ṭhañ», .«vuñ»] else [] := by
  rcases h with rfl | rfl <;> rfl

-- coverage: 4.3.51 | mrgaAtNight | The locative and mṛga restrictions on niśā and pradoṣa, with both inherited affixes.
theorem mrgaAtNight (b : Base) (c : Case) (who : Subject) (a : Affix) :
    a ∈ select b c (.vyaharati who) ↔
      c = .loc ∧ who = .mrga ∧ (b = .time "niśā" ∨ b = .time "pradoṣa") ∧
      (a = .«aṇ» ∨ a = .«ṭhañ») := by
  cases b <;> simp [select, night, mem_offer, and_assoc]

-- coverage: 4.3.52 | enduredNight | Nominative time base and genitive possessor for the two night terms.
theorem enduredNight (b : Base) (c owner : Case) (a : Affix) :
    a ∈ select b c (.endured owner) ↔
      c = .nom ∧ owner = .gen ∧ (b = .time "niśā" ∨ b = .time "pradoṣa") ∧
      (a = .«aṇ» ∨ a = .«ṭhañ») := by
  cases b <;> simp [select, night, mem_offer, and_assoc]

-- coverage: 4.3.53 | cityPresence | Locative being in Srughna or Mathurā is separate from the birth relation.
theorem cityPresence (s : String) (h : s = "srughna" ∨ s = "mathurā")
    (c : Case) (r : Referent) :
    (.«aṇ» ∈ select (.nominal s false) c (.present r) ↔ c = .loc) ∧
      select (.nominal s false) c .birth = [] := by
  simp [select, mem_offer, location, otherNouns, h]

-- coverage: 4.3.54 | digadiYat | Simple non-anatomical nouns in the selected digādi list.
theorem digadiYat (s : String) (c : Case) (r : Referent) :
    .yat ∈ select (.nominal s false) c (.present r) ↔ c = .loc ∧ s ∈ digadi := by
  simp [select, mem_offer, location, otherNouns]

-- coverage: 4.3.55 | bodyPartYat | Body-part yat survives precisely outside the modelled lexical and ornament exceptions.
theorem bodyPartYat (s : String) (c : Case) (r : Referent) :
    .yat ∈ select (.nominal s true) c (.present r) ↔
      c = .loc ∧ s ∉ drtiGroup ∧ s ≠ "grīvā" ∧ ¬ (s = "jihvāmūla" ∨ s = "aṅguli") ∧
      ¬ ((s = "karṇa" ∨ s = "lalāṭa") ∧ r = .ornament) := by
  simp only [select, mem_offer, location, parts]
  split <;> simp_all
  split <;> simp_all
  split
  · rename_i h
    rcases h with h | h <;> simp [h]
  split <;> simp_all <;> grind

-- coverage: 4.3.56 | drtiDhanj | Six nominal bases take ḍhañ, with the finite verb asti excluded.
theorem drtiDhanj (s : String) (c : Case) (r : Referent) :
    (.«ḍhañ» ∈ select (.nominal s false) c (.present r) ↔ c = .loc ∧ s ∈ drtiGroup) ∧
    select (.finiteVerb s) c (.present r) = [] := by
  constructor
  · simp [select, mem_offer, location, otherNouns]
  · simp [select, offer, location]

-- coverage: 4.3.57 | grivaAlternatives | The grīvā reading has aṇ and ḍhañ in place of body-part yat.
theorem grivaAlternatives (c : Case) (r : Referent) :
    select (.nominal "grīvā" true) c (.present r) =
      if c = .loc then [.«aṇ», .«ḍhañ»] else [] := by
  rfl

-- coverage: 4.3.58 | gambhiraNya | The simple nominal route to ñya requires gambhīra and locative presence.
theorem gambhiraNya (s : String) (c : Case) (r : Referent) :
    .«ñya» ∈ select (.nominal s false) c (.present r) ↔ c = .loc ∧ s = "gambhīra" := by
  simp [select, mem_offer, location, otherNouns]

-- coverage: 4.3.59 | parimukhaNya | Both avyayībhāva analysis and the selected parimukhādi membership are necessary.
theorem parimukhaNya (k : Compound) (p q : String) (c : Case) (r : Referent) :
    .«ñya» ∈ select (.compound k p q) c (.present r) ↔
      c = .loc ∧ k = .avyayibhava ∧ (p,q) ∈ parimukhadi := by
  cases k <;> simp [select, mem_offer, location, compounds]

-- coverage: 4.3.60 | antarThanj | Initial antar in a two-member avyayībhāva, for every supplied final member.
theorem antarThanj (k : Compound) (q : String) (c : Case) (r : Referent) :
    .«ṭhañ» ∈ select (.compound k "antar" q) c (.present r) ↔
      c = .loc ∧ k = .avyayibhava := by
  cases k <;> simp [select, mem_offer, location, compounds]

-- coverage: 4.3.61 | gramaThanj | Outside antar, only pari or anu with final grāma receives the compound ṭhañ.
theorem gramaThanj (k : Compound) (p q : String) (h : p ≠ "antar")
    (c : Case) (r : Referent) :
    .«ṭhañ» ∈ select (.compound k p q) c (.present r) ↔
      c = .loc ∧ k = .avyayibhava ∧ (p = "pari" ∨ p = "anu") ∧ q = "grāma" := by
  cases k <;> simp [select, mem_offer, location, compounds, h]

-- coverage: 4.3.62 | tongueRootAndFinger | Two lexical exceptions replace body-part yat with cha.
theorem tongueRootAndFinger (s : String) (h : s = "jihvāmūla" ∨ s = "aṅguli")
    (c : Case) (r : Referent) :
    select (.nominal s true) c (.present r) = if c = .loc then [.cha] else [] := by
  rcases h with rfl | rfl <;> rfl

-- coverage: 4.3.63 | vargaCha | In ordinary binary compounds cha tracks the final member varga independently of referent.
theorem vargaCha (p q : String) (c : Case) (r : Referent) :
    .cha ∈ select (.compound .ordinary p q) c (.present r) ↔
      c = .loc ∧ q = "varga" := by
  simp [select, mem_offer, location, compounds]

-- coverage: 4.3.64 | vargaOptions | Non-sound referents gain yat and kha while retaining cha.
theorem vargaOptions (p : String) (r : Referent) :
    select (.compound .ordinary p "varga") .loc (.present r) =
      if r = .speechSound then [.cha] else [.cha, .yat, .kha] := by
  cases r <;> rfl

-- coverage: 4.3.65 | ornamentException | Only the ornament sense switches karṇa and lalāṭa from yat to kan.
theorem ornamentException (s : String) (h : s = "karṇa" ∨ s = "lalāṭa") (r : Referent) :
    select (.nominal s true) .loc (.present r) =
      if r = .ornament then [.kan] else [.yat] := by
  rcases h with rfl | rfl <;> cases r <;> rfl

-- coverage: 4.3.66 | commentaryAndPresence | Genitive commentary and locative presence share options only on designated subject names.
theorem commentaryAndPresence (b : Base) (c : Case) (r : Referent) (a : Affix) :
    a ∈ select b c .commentary ↔
      c = .gen ∧ (∃ s, b = .topic s) ∧ a ∈ select b .loc (.present r) := by
  cases b <;> simp [select, mem_offer, location]

-- coverage: 4.3.67 | finalUdatta | Both subject-name senses require a final high vowel and at least two preceding vowels for ṭhañ.
theorem finalUdatta (s : List Sound) (r : Referent) :
    (.«ṭhañ» ∈ select (.topic s) .gen .commentary ∧
     .«ṭhañ» ∈ select (.topic s) .loc (.present r)) ↔
      ∃ earlier, vowelAccents s = earlier ++ [true] ∧ 2 ≤ earlier.length := by
  have ht : .«ṭhañ» ∈ topicOptions s ↔
      3 ≤ (vowelAccents s).length ∧ (vowelAccents s).getLast? = some true := by
    simp only [topicOptions]
    split <;> simp_all [mem_offer]
  simp only [select, location, mem_offer, ht, List.getLast?_eq_some_iff,
    true_and, and_self, eq_self_iff_true]
  constructor
  · rintro ⟨hlen, earlier, he⟩
    refine ⟨earlier, he, ?_⟩
    rw [he, List.length_append, List.length_singleton] at hlen
    omega
  · rintro ⟨earlier, he, hlen⟩
    refine ⟨?_, earlier, he⟩
    rw [he, List.length_append, List.length_singleton]
    omega

/-! Contrastive examples at the interface of neighbouring rules. -/

example : select (.time "niśā") .loc (.vyaharati .owl) = [] ∧
    select (.time "niśā") .loc (.endured .gen) = [] ∧
    select (.time "niśā") .nom (.endured .gen) = [.«aṇ», .«ṭhañ»] := by decide

example : select (.nominal "aśvattha" false) .loc (.due .debt) = [] ∧
    select (.time "aśvattha") .loc (.due .alms) = [] ∧
    select (.time "aśvattha") .loc (.due .debt) = [.vun] := by decide

example : select (.nominal "asti" false) .loc (.present .other) = [.«ḍhañ»] ∧
    select (.finiteVerb "asti") .loc (.present .other) = [] ∧
    select (.nominal "kukṣi" true) .loc (.present .other) = [.«ḍhañ»] := by decide

example : select (.compound .avyayibhava "pari" "mukha") .loc (.present .other) = [.«ñya»] ∧
    select (.compound .avyayibhava "upa" "kūla") .loc (.present .other) = [.«aṇ»] ∧
    select (.compound .avyayibhava "anu" "grāma") .loc (.present .other) = [.«ṭhañ»] := by
  decide

example : select (.nominal "varga" false) .loc (.present .other) = [.yat] ∧
    select (.compound .ordinary "ka" "varga") .loc (.present .speechSound) = [.cha] ∧
    select (.compound .ordinary "vāsudeva" "varga") .loc (.present .other) =
      [.cha, .yat, .kha] := by decide

example :
    select (.topic [.consonant, .vowel true, .consonant]) .gen .commentary = [.«aṇ»] ∧
    select (.topic [.vowel true, .vowel false, .vowel false]) .gen .commentary = [.«aṇ»] ∧
    select (.topic [.vowel false, .vowel false, .vowel true, .consonant]) .gen .commentary =
      [.«ṭhañ»] := by decide

end Panini.Batch.B082
