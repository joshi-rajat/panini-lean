import Std

/-!
# Taddhita selection in Aṣṭādhyāyī 4.4.40–59

The input is an analysed construction with a canonical IAST stem. The
case is its *supporting* case in the paraphrase. A separate possessor
case in 4.4.51–59 models the shift from tasya to tad asya. The output
enumerates suffixes on the derivational branch of 4.1.82. An empty list
means no analysis here. The order of two alternatives has no force.

The lexical sample for collectives is finite. The meanings of the bases
and their fitness in the paraphrase are supplied, including whether a
thing is for sale, its playing is a skill, or it serves as a weapon.
No analysis of running text, accent, gender, or inflection is attempted.
The spelling function illustrates just the boundaries used in the tests.
The general results concern suffix selection. Vārttika extensions
(e.g. adharma, nara) and the disputed overlap at hotṛ are outside scope.

Sources
* Numbering and readings follow the pinned text
  https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
* Kāśikāvṛtti on each rule 4.4.40 through 4.4.59, and Nyāsa on 40–43
  and 55. The consecutive entries start at
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.40.htm
  The two designated referents follow the Kāśikā on
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.46.htm
  The lexical lists follow
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.48.htm
  and https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.53.htm
  For the differing treatments of hotṛ see https://www.natarajaguru.com/sutra/?id=44049
  For the two affixes distinguished by accent see
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.58.htm
* The sample spelling operations condense 7.2.117–118, 7.3.50–51,
  6.4.148 and 6.1.77 as illustrated in the same commentary collection.
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
-/

namespace Panini.Batch.B090

inductive Support where
  | nom | acc | gen | other
  deriving DecidableEq, Repr

inductive Referent where
  | inattentiveServant | downcastMendicant | literal
  deriving DecidableEq, Repr

/-- The lexical base may denote a played instrument by metonymy.
The `object` reading supplies only ordinary ownership. -/
inductive Role where
  | merchandise | playing | weapon | object
  deriving DecidableEq, Repr

inductive Reading where
  | takes (avyayibhava : Bool)
  | practices (habitual : Bool)
  | goes (avyayibhava : Bool)
  | joins (becomesMember : Bool)
  | sees (who : Referent)
  | customaryDue
  | levy (conformsToCustom : Bool)
  | possession (role : Role) (ownerCase : Support)
  deriving DecidableEq, Repr

def support : Reading → Support
  | .customaryDue | .levy _ => .gen
  | .possession .. => .nom
  | _ => .acc

def collectives : List String :=
  ["samavāya", "samāja", "samūha", "sanniveśa", "pariṣad", "senā"]

/-- Eligibility is checked before the exceptional suffixes are considered.
In particular, mere arrival and literal seeing fail even for a named base. -/
def eligible (w : String) : Reading → Bool
  | .takes av => (av && w == "pratikaṇṭha") || w == "artha" || w == "lalāma"
  | .practices habitual => habitual && w == "dharma"
  | .goes av => av && w == "pratipatha"
  | .joins member => member && decide (w ∈ collectives)
  | .sees .inattentiveServant => w == "lalāṭa"
  | .sees .downcastMendicant => w == "kukkuṭī"
  | .sees .literal => false
  | .customaryDue => w != "hotṛ"
  | .levy _ => true
  | .possession .object _ => false
  | .possession _ owner => decide (owner = .gen)

/-- The unambiguous entries from the mahiṣī list used here. -/
def mahisyadi : List String :=
  ["mahiṣī", "prajāvatī", "pralepikā", "vilepikā", "anulepikā", "purohita",
   "maṇipālī", "anucāraka", "yajamāna"]

def kisaradi : List String :=
  ["kiśara", "narada", "nalada", "sumaṅgala", "tagara", "guggulu",
   "uśīra", "haridrā", "haridrāyaṇī"]

/-- ṭhak, supplied by 4.4.1, cannot be proposed as its own alternative. -/
inductive Alternative where
  | «ṭhan» | «ṇya» | «aṇ» | «añ» | «ṭhañ» | «ṣṭhan» | «īkak»
  deriving DecidableEq, Repr

inductive Affix where
  | «ṭhak»
  | special (a : Alternative)
  deriving DecidableEq, Repr

inductive Policy where
  | inherited
  | instead (a : Alternative)
  | alongside (a : Alternative)
  deriving DecidableEq, Repr

def choices : Policy → List Affix
  | .inherited => [.«ṭhak»]
  | .instead a => [.special a]
  | .alongside a => [.special a, .«ṭhak»]

/-- Only the indicated interpretation licenses each change to the default. -/
def policy (w : String) : Reading → Policy
  | .goes _ => .alongside .«ṭhan»
  | .joins _ =>
    if w = "pariṣad" then .instead .«ṇya»
    else if w = "senā" then .alongside .«ṇya»
    else .inherited
  | .customaryDue =>
    if w.toList.getLast? = some 'ṛ' then .instead .«añ»
    else if w ∈ mahisyadi then .instead .«aṇ»
    else .inherited
  | .possession .merchandise _ =>
    if w = "lavaṇa" then .instead .«ṭhañ»
    else if w = "śalālu" then .alongside .«ṣṭhan»
    else if w ∈ kisaradi then .instead .«ṣṭhan»
    else .inherited
  | .possession .playing _ =>
    if w = "maḍḍuka" ∨ w = "jharjhara" then .alongside .«aṇ»
    else .inherited
  | .possession .weapon _ =>
    if w = "paraśvadha" then .alongside .«ṭhañ»
    else if w = "śakti" ∨ w = "yaṣṭi" then .instead .«īkak»
    else .inherited
  | _ => .inherited

def affixes (w : String) (c : Support) (s : Reading) : List Affix :=
  if c = support s ∧ eligible w s = true then choices (policy w s) else []

theorem has_analysis_iff (w : String) (c : Support) (s : Reading) :
    affixes w c s ≠ [] ↔ c = support s ∧ eligible w s = true := by
  unfold affixes
  split
  · rename_i h
    cases policy w s <;> simp [choices, h]
  · rename_i h
    simp [h]

theorem alternatives_distinct (w : String) (c : Support) (s : Reading) :
    (affixes w c s).Nodup ∧ (affixes w c s).length ≤ 2 := by
  unfold affixes
  split
  · cases policy w s <;> simp [choices]
  · simp

theorem two_choices_retain_default (w : String) (c : Support) (s : Reading)
    (h : (affixes w c s).length = 2) : Affix.«ṭhak» ∈ affixes w c s := by
  unfold affixes at *
  split at h
  · rename_i ha
    rw [if_pos ha]
    cases hp : policy w s <;> simp [hp, choices] at h ⊢
  · simp at h

theorem genitive_owner_required (w : String) (role : Role) (owner : Support)
    (h : owner ≠ .gen) : affixes w .nom (.possession role owner) = [] := by
  cases role <;> simp [affixes, eligible, h]

/-- The five sources of variation within their respective domains.
Eligibility already limits the eti construction to pratipatha. -/
def varies (w : String) : Reading → Prop
  | .goes _ => True
  | .joins _ => w = "senā"
  | .possession .merchandise _ => w = "śalālu"
  | .possession .playing _ => w = "maḍḍuka" ∨ w = "jharjhara"
  | .possession .weapon _ => w = "paraśvadha"
  | _ => False

private theorem variation_policy (w : String) (s : Reading) :
    (choices (policy w s)).length = 2 ↔ varies w s := by
  cases s
  case' possession role _ => cases role
  all_goals simp only [policy, varies]
  all_goals (repeat' split) <;> simp_all [choices] <;> decide

theorem two_analyses_iff (w : String) (c : Support) (s : Reading) :
    (affixes w c s).length = 2 ↔ (c = support s ∧ eligible w s = true) ∧ varies w s := by
  unfold affixes
  split
  · rename_i h
    rw [variation_policy, and_iff_right h]
  · rename_i h
    simp [h]

/-! ## Sample stem realization

The first vowel grade and the ending are computed independently of the
lexicon. The tests use simple initial vowel nuclei, deletion of a/ā/i/ī,
final ṛ before a, and the u-final ṭh allomorph. No general sandhi engine
or treatment of compound-internal operations is implied.
-/

private def strengthen : List Char → List Char
  | [] => []
  | 'a' :: t | 'ā' :: t => 'ā' :: t
  | 'i' :: t | 'ī' :: t | 'e' :: t => 'a' :: 'i' :: t
  | 'u' :: t | 'ū' :: t | 'o' :: t => 'a' :: 'u' :: t
  | 'ṛ' :: t => 'ā' :: 'r' :: t
  | c :: t => c :: strengthen t

private def boundary (xs : List Char) : List Char :=
  match xs.reverse with
  | 'a' :: t | 'ā' :: t | 'i' :: t | 'ī' :: t => t.reverse
  | 'ṛ' :: t => ('r' :: t).reverse
  | _ => xs

private def ending (w : String) : Affix → String
  | .special .«ṇya» => "ya"
  | .special .«aṇ» | .special .«añ» => "a"
  | .special .«īkak» => "īka"
  | _ => if w.toList.getLast? = some 'u' then "ka" else "ika"

def sampleStem (w : String) (a : Affix) : String :=
  let base := match a with
    | .special .«ṭhan» | .special .«ṣṭhan» => w.toList
    | _ => strengthen w.toList
  String.mk (boundary base) ++ ending w a

/-- Retain suffix identity even for homographic unaccented stems. -/
def derive (w : String) (c : Support) (s : Reading) : List (Affix × String) :=
  (affixes w c s).map fun a => (a, sampleStem w a)

theorem preserve_analyses (w : String) (c : Support) (s : Reading) :
    (derive w c s).map Prod.fst = affixes w c s := by
  simp [derive, Function.comp_def]

theorem accent_erasure (w : String) :
    sampleStem w (.special .«ṭhañ») = sampleStem w .«ṭhak» := by
  rfl

/-! ## Accusative constructions -/

-- coverage: 4.4.40 | taking_bases | Three bases under gṛhṇāti with the avyayībhāva restriction on pratikaṇṭha
theorem taking_bases :
    derive "pratikaṇṭha" .acc (.takes true) = [(.«ṭhak», "prātikaṇṭhika")] ∧
    derive "pratikaṇṭha" .acc (.takes false) = [] ∧
    derive "artha" .acc (.takes false) = [(.«ṭhak», "ārthika")] ∧
    derive "lalāma" .acc (.takes false) = [(.«ṭhak», "lālāmika")] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 4.4.41 | practice_frequency | Dharma with habitual practice contrasted with an isolated act
theorem practice_frequency (habitual : Bool) :
    derive "dharma" .acc (.practices habitual) =
      if habitual then [(.«ṭhak», "dhārmika")] else [] := by
  cases habitual <;> rfl

-- coverage: 4.4.42 | path_alternatives | Pratipatha as an avyayībhāva with eti gives ṭhan and ṭhak with distinct vowel grades
theorem path_alternatives :
    derive "pratipatha" .acc (.goes true) =
      [(.special .«ṭhan», "pratipathika"), (.«ṭhak», "prātipathika")] ∧
    derive "pratipatha" .acc (.goes false) = [] := by
  exact ⟨rfl, rfl⟩

-- coverage: 4.4.43 | joining_collectives | Default for joining the sampled collectives apart from pariṣad and senā, excluding mere arrival
theorem joining_collectives (w : String) (hc : w ∈ collectives)
    (hp : w ≠ "pariṣad") (hs : w ≠ "senā") :
    affixes w .acc (.joins true) = [.«ṭhak»] ∧
    affixes w .acc (.joins false) = [] := by
  simp [affixes, support, eligible, policy, choices, hc, hp, hs]

theorem collective_examples :
    derive "samāja" .acc (.joins true) = [(.«ṭhak», "sāmājika")] ∧
    derive "samūha" .acc (.joins true) = [(.«ṭhak», "sāmūhika")] ∧
    derive "samāja" .acc (.goes true) = [] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 4.4.44 | council_exception | Pariṣad takes only ṇya on becoming a member of the council
theorem council_exception (member : Bool) :
    derive "pariṣad" .acc (.joins member) =
      if member then [(.special .«ṇya», "pāriṣadya")] else [] := by
  cases member <;> rfl

-- coverage: 4.4.45 | army_alternatives | Joining the army retains ṭhak alongside ṇya
theorem army_alternatives (member : Bool) :
    derive "senā" .acc (.joins member) =
      if member then [(.special .«ṇya», "sainya"), (.«ṭhak», "sainika")] else [] := by
  cases member <;> rfl

-- coverage: 4.4.46 | seeing_designations | Two designated referents distinguished from literal seeing and from one another
theorem seeing_designations (who : Referent) :
    derive "lalāṭa" .acc (.sees who) =
      (if who = .inattentiveServant then [(.«ṭhak», "lālāṭika")] else []) ∧
    derive "kukkuṭī" .acc (.sees who) =
      (if who = .downcastMendicant then [(.«ṭhak», "kaukkuṭika")] else []) := by
  cases who <;> exact ⟨rfl, rfl⟩

/-! ## Genitive constructions -/

-- coverage: 4.4.47 | customary_default | Customary due outside the sampled mahiṣī group and ṛ-final bases
theorem customary_default (w : String) (h : w ≠ "hotṛ")
    (hr : w.toList.getLast? ≠ some 'ṛ') (hg : w ∉ mahisyadi) :
    affixes w .gen .customaryDue = [.«ṭhak»] := by
  change w.data.getLast? ≠ some 'ṛ' at hr
  simp [affixes, support, eligible, policy, choices, h, hr, hg]

-- coverage: 4.4.48 | mahisi_exception | All nine unambiguous listed bases select aṇ in the customary-due reading
theorem mahisi_exception (w : String) (h : w ∈ mahisyadi) :
    affixes w .gen .customaryDue = [.special .«aṇ»] := by
  simp [mahisyadi] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

-- coverage: 4.4.49 | final_r_exception | Final vocalic ṛ selects añ in the customary-due reading, excluding hotṛ
theorem final_r_exception (w : String) (h : w ≠ "hotṛ")
    (hr : w.toList.getLast? = some 'ṛ') :
    affixes w .gen .customaryDue = [.special .«añ»] := by
  change w.data.getLast? = some 'ṛ' at hr
  simp [affixes, support, eligible, policy, choices, h, hr]

theorem customary_stems :
    derive "śulkaśālā" .gen .customaryDue = [(.«ṭhak», "śaulkaśālika")] ∧
    derive "mahiṣī" .gen .customaryDue = [(.special .«aṇ», "māhiṣa")] ∧
    derive "yajamāna" .gen .customaryDue = [(.special .«aṇ», "yājamāna")] ∧
    derive "potṛ" .gen .customaryDue = [(.special .«añ», "pautra")] ∧
    derive "udgātṛ" .gen .customaryDue = [(.special .«añ», "audgātra")] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 4.4.50 | levy_independent | Avakraya inherits a genitive base with ṭhak whether customary or otherwise
theorem levy_independent (w : String) (c : Support) (custom : Bool) :
    affixes w c (.levy custom) = if c = .gen then [.«ṭhak»] else [] := by
  simp [affixes, support, eligible, policy, choices]

theorem levy_example :
    derive "āpaṇa" .gen (.levy false) = [(.«ṭhak», "āpaṇika")] ∧
    derive "āpaṇa" .nom (.levy true) = [] := by
  exact ⟨rfl, rfl⟩

/-! ## Nominative base with genitive possessor -/

-- coverage: 4.4.51 | ordinary_merchandise | Merchandise requires nominative base and genitive possessor, with ṭhak outside the three exceptions
theorem ordinary_merchandise (w : String) (c owner : Support)
    (hl : w ≠ "lavaṇa") (hs : w ≠ "śalālu") (hk : w ∉ kisaradi) :
    affixes w c (.possession .merchandise owner) =
      if c = .nom ∧ owner = .gen then [.«ṭhak»] else [] := by
  simp [affixes, support, eligible, policy, choices, hl, hs, hk]

theorem cakes_for_sale :
    derive "apūpa" .nom (.possession .merchandise .gen) = [(.«ṭhak», "āpūpika")] ∧
    derive "apūpa" .nom (.possession .object .gen) = [] := by
  exact ⟨rfl, rfl⟩

-- coverage: 4.4.52 | salt_for_sale | Lavaṇa as merchandise selects ṭhañ alone even though ṭhak would give the same unaccented form
theorem salt_for_sale :
    derive "lavaṇa" .nom (.possession .merchandise .gen) =
      [(.special .«ṭhañ», "lāvaṇika")] ∧
    Affix.«ṭhak» ∉ affixes "lavaṇa" .nom (.possession .merchandise .gen) := by
  exact ⟨rfl, by decide⟩

-- coverage: 4.4.53 | kisara_exception | Nine listed kiśarādi bases as merchandise take ṣṭhan alone
theorem kisara_exception (w : String) (h : w ∈ kisaradi) :
    affixes w .nom (.possession .merchandise .gen) = [.special .«ṣṭhan»] := by
  simp [kisaradi] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem kisara_grade :
    derive "kiśara" .nom (.possession .merchandise .gen) =
      [(.special .«ṣṭhan», "kiśarika")] := by
  rfl

-- coverage: 4.4.54 | salalu_alternatives | Śalālu as merchandise permits both ṣṭhan and ṭhak with distinct first vowels
theorem salalu_alternatives :
    derive "śalālu" .nom (.possession .merchandise .gen) =
      [(.special .«ṣṭhan», "śalāluka"), (.«ṭhak», "śālāluka")] := by
  rfl

-- coverage: 4.4.55 | instrument_playing | Skilled playing of an instrument outside the two optional bases contrasted with ordinary ownership
theorem instrument_playing (w : String) (hm : w ≠ "maḍḍuka") (hj : w ≠ "jharjhara") :
    affixes w .nom (.possession .playing .gen) = [.«ṭhak»] ∧
    affixes w .nom (.possession .object .gen) = [] := by
  simp [affixes, support, eligible, policy, choices, hm, hj]

theorem player_stems :
    derive "mṛdaṅga" .nom (.possession .playing .gen) = [(.«ṭhak», "mārdaṅgika")] ∧
    derive "vīṇā" .nom (.possession .playing .gen) = [(.«ṭhak», "vaiṇika")] := by
  exact ⟨rfl, rfl⟩

-- coverage: 4.4.56 | two_instruments | Maḍḍuka and jharjhara as performing skills permit aṇ and ṭhak
theorem two_instruments :
    derive "maḍḍuka" .nom (.possession .playing .gen) =
      [(.special .«aṇ», "māḍḍuka"), (.«ṭhak», "māḍḍukika")] ∧
    derive "jharjhara" .nom (.possession .playing .gen) =
      [(.special .«aṇ», "jhārjhara"), (.«ṭhak», "jhārjharika")] := by
  exact ⟨rfl, rfl⟩

-- coverage: 4.4.57 | ordinary_weapon | Ṭhak with nominative weapon and genitive possessor outside the named exceptions
theorem ordinary_weapon (w : String) (c owner : Support)
    (hp : w ≠ "paraśvadha") (hs : w ≠ "śakti") (hy : w ≠ "yaṣṭi") :
    affixes w c (.possession .weapon owner) =
      if c = .nom ∧ owner = .gen then [.«ṭhak»] else [] := by
  simp [affixes, support, eligible, policy, choices, hp, hs, hy]

theorem weapon_stems :
    derive "asi" .nom (.possession .weapon .gen) = [(.«ṭhak», "āsika")] ∧
    derive "cakra" .nom (.possession .weapon .gen) = [(.«ṭhak», "cākrika")] := by
  exact ⟨rfl, rfl⟩

-- coverage: 4.4.58 | axe_alternatives | Paraśvadha used as a weapon has two different suffixes sharing the unaccented stem
theorem axe_alternatives :
    derive "paraśvadha" .nom (.possession .weapon .gen) =
      [(.special .«ṭhañ», "pāraśvadhika"), (.«ṭhak», "pāraśvadhika")] := by
  rfl

-- coverage: 4.4.59 | long_i_weapons | Śakti and yaṣṭi used as weapons take īkak alone
theorem long_i_weapons :
    derive "śakti" .nom (.possession .weapon .gen) =
      [(.special .«īkak», "śāktīka")] ∧
    derive "yaṣṭi" .nom (.possession .weapon .gen) =
      [(.special .«īkak», "yāṣṭīka")] := by
  exact ⟨rfl, rfl⟩

/-- Changing the intended relation can suppress a lexical exception
without changing either supporting case or the lexical base. -/
theorem sale_of_instruments_and_weapons :
    affixes "maḍḍuka" .nom (.possession .merchandise .gen) = [.«ṭhak»] ∧
    affixes "paraśvadha" .nom (.possession .merchandise .gen) = [.«ṭhak»] ∧
    affixes "śakti" .nom (.possession .merchandise .gen) = [.«ṭhak»] := by
  exact ⟨rfl, rfl, rfl⟩

end Panini.Batch.B090
