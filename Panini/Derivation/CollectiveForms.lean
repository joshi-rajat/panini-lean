import Panini.Batch.B074
import Panini.Batch.B085
import Panini.Batch.B086
import Panini.Batch.B101
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B173
import Panini.Derivation.Feminine
import Panini.Grammar.Paradigm

/-!
# Collectives in relation to school designations, qualities and activities

Kāśikā on 4.2.37–51 (including rathakaṭyā with short a in this edition)
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
On the two classes of Vedic schools
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.126.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.129.htm
On the tal overlap and the double derivations of brāhmaṇya, māṇavya and āśva
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.119.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.120.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.124.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.129.htm
Supplement on sahāya (including the ṣyañ derivation in the gloss)
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.132.htm

The closed lexical sample carries B074's initial accent and animacy classes.
We compare selected genitive paraphrases. The other meanings are investigated
only on the explicit comparison sets below. Missing entries mean no proposal
in this comparison. A direct word is a citation spelling at pause, without
accent. Number counts groups, not members of a group. Productive declension
is tested independently of whether counting a particular abstract is usual.
-/

namespace Panini.Derivation.CollectiveForms

open Panini.Batch Panini.Grammar Panini.Integration
open B160 (Direct Count)
open B074 (SourceCase)

inductive Base where
  | kaka | baka | bhiksa | ksetra | yuvati | aupagava | kedara | kavacin
  | brahmana | manava | vadava | grama | jana | bandhu | sahaya
  | kapota | mayura | khandika | mare | katha | kalapa | chandoga | aukthika
  | apupa | hastin | dhenu | kesa | asva | pasa | trna | dhuma | khala | go | ratha
  deriving DecidableEq, Repr

def Base.slp : Base → String
  | .kaka => "kAka" | .baka => "baka" | .bhiksa => "BikzA" | .ksetra => "kzetra"
  | .yuvati => "yuvati" | .aupagava => "Opagava" | .kedara => "kedAra"
  | .kavacin => "kavacin" | .brahmana => "brAhmaRa" | .manava => "mARava"
  | .vadava => "vAqava" | .grama => "grAma" | .jana => "jana"
  | .bandhu => "banDu" | .sahaya => "sahAya" | .kapota => "kapota"
  | .mayura => "mayUra" | .khandika => "KaRqikA" | .mare => "vaqavA"
  | .katha => "kaWa" | .kalapa => "kalApa" | .chandoga => "Candoga"
  | .aukthika => "OkTika" | .apupa => "apUpa" | .hastin => "hastin"
  | .dhenu => "Denu" | .kesa => "keSa" | .asva => "aSva"
  | .pasa => "pASa" | .trna => "tfRa" | .dhuma => "DUma"
  | .khala => "Kala" | .go => "go" | .ratha => "raTa"

/-- Transliteration on the letters of this lexicon. -/
def render (xs : List Char) : String := String.join (xs.map fun c => match c with
  | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'E' => "ai" | 'O' => "au"
  | 'f' => "ṛ" | 'B' => "bh" | 'D' => "dh" | 'T' => "th" | 'K' => "kh"
  | 'C' => "ch" | 'w' => "ṭ" | 'W' => "ṭh" | 'q' => "ḍ" | 'R' => "ṇ"
  | 'S' => "ś" | 'z' => "ṣ" | _ => String.singleton c)

def Base.name (b : Base) := render b.slp.toList

inductive Meaning where
  | group | dharma | recitation | state | activity
  deriving DecidableEq, Repr

inductive Suffix where
  | an | anj | vun | yanj | thanj | yan | tal | thak | cha
  | ya | ini | tra | katyac | nya | tva | syanj
  deriving DecidableEq, Repr

def from74 : B074.Affix → Option Suffix
  | .aN => some .an | .aJ => some .anj | .vuJ => some .vun | .yaJ => some .yanj
  | .ThaJ => some .thanj | .yan => some .yan | .tal => some .tal | .Thak => some .thak
  | .cha => some .cha | .ya => some .ya | .ini => some .ini | .tra => some .tra
  | .kaTyac => some .katyac | .Jya => some .nya | _ => none

def from101 : B101.Affix → Option Suffix
  | .tva => some .tva | .tal => some .tal | .syan => some .syanj | .anj => some .anj
  | .vun => some .vun | _ => none

def schools : List Base := [.katha, .kalapa, .chandoga, .aukthika]
def talBases : List Base := [.grama, .jana, .bandhu, .sahaya]
def abstractBases : List Base := talBases ++ [.brahmana, .manava, .asva, .go]

/-- B085 identifies the default school rule. B086 overrides it for
the listed ñya schools, before the result is compared with B074. -/
def teaching (b : Base) (recite : Bool) : List Suffix :=
  if b ∉ schools then []
  else if b.slp ∈ B086.schools then
    (B086.belonging b.slp (if recite then .recitation else .dharma)).filterMap
      (fun a => if a = .nya then some .nya else none)
  else
    (B085.select .genitive (.belonging .«caraṇa»
      (if recite then .recitation else .dharma))).filterMap
      (fun a => if a = .«vuñ» then some .vun else none)

def abstracts (b : Base) (m : B101.Meaning) : List Suffix :=
  if b ∈ abstractBases then
    (B101.offers (B101.simple b.slp) .gen m).filterMap from101 ++
      (if b = .sahaya then [.syanj] else [])
  else []

def choose (b : Base) (c : SourceCase) (m : Meaning) : List Suffix :=
  if c = .gen then match m with
    | .group => (B074.license .gen .collection b.name).filterMap from74
    | .dharma => teaching b false
    | .recitation => teaching b true
    | .state => abstracts b .bhava
    | .activity => abstracts b .karman
  else []

-- coverage: 4.2.37 | genitive | Every collective proposal in the sample has a genitive source. The unlisted high-initial birds illustrate default aṇ.
theorem genitive (b : Base) (c : SourceCase) :
    (choose b c .group ≠ [] ↔ c = .gen) ∧
    choose .kaka .gen .group = [.an] ∧ choose .baka .gen .group = [.an] := by
  have h : choose b .gen .group ≠ [] := by cases b <;> decide
  refine ⟨?_, by decide, by decide⟩
  cases c <;> simp [h] <;> rfl

-- coverage: 4.2.46 | school_transfer | Both the default and the exceptional dharma affixes are transferred to the collective.
-- coverage: 4.3.126 | school_transfer | Kaṭha and Kalāpa receive vuñ for dharma and recitation.
-- coverage: 4.3.129 | school_transfer | Chandoga and Aukthika replace the school default with ñya for both meanings.
-- connects: Panini.Batch.B074 | Panini.Batch.B085 | school_transfer | The collection transfers the same vuñ as the independent school rule.
-- connects: Panini.Batch.B074 | Panini.Batch.B086 | school_transfer | The transfer preserves the two exceptional ñya outputs as well.
theorem school_transfer (b : Base) (h : b ∈ schools) (c : SourceCase) :
    choose b c .group = choose b c .dharma ∧
    choose b c .dharma = choose b c .recitation ∧
    choose b c .group = (if c = .gen then
      [if b ∈ [.katha, .kalapa] then .vun else .nya] else []) := by
  simp only [schools, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> cases c <;> decide


/-! ## Derive the body and the inflection class before attaching sup -/

def marker : Suffix → B170.Marker
  | .an => .nit
  | .anj | .vun | .yanj | .thanj | .nya | .syanj => .nyit
  | .thak => .kit
  | _ => .plain

def grade (b : Base) (a : Suffix) : List Char :=
  B170.strengthen (.taddhita (marker a) false) b.slp.toList

/-- Final ā or ī here includes the feminine formation of the cited
collective. The short a of neutral stems is still the stem vowel. -/
def tail (b : Base) : Suffix → List Char
  | .an | .anj => ['a']
  | .vun => B159.glideAffix true ['v','u']
  | .thak | .thanj => B173.thaSuffix b.slp "" ['W','a']
  | .yanj | .yan | .nya | .syanj => ['y','a']
  | .cha => B159.expandInitial ['C','a']
  | .tal => ['t','A']
  | .tva => ['t','v','a']
  | .ya => ['y','A']
  | .ini => ['i','n','I']
  | .tra => ['t','r','A']
  | .katyac => ['k','a','w','y','A']

/-- Only the go + ya contact needs this o operation. A distinct
consonantal onset such as tr in gotrā leaves the vowel intact. -/
def contact (xs : List Char) (initial : Option Char) : List Char :=
  match initial with
  | some 'y' =>
    if xs.getLast? = some 'o' ∧
        B126.beforeY ⟨.internal, .nominal, some 0⟩ (.p .o) = [.p .a, .p .v] then
      xs.dropLast ++ ['a','v']
    else xs
  | _ => xs

def front (b : Base) (a : Suffix) : List Char :=
  let first := (tail b a).head?
  let graded := grade b a
  let short := match first with
    | some 'a' | some 'i' | some 'I' | some 'y' =>
      B158.aiEdit (.tad .other) (B158.nEdit (.tad .other) graded)
    | _ => graded
  contact short first

inductive Noun where
  | neutral (body : String)
  | feminine (body : String) (s : B063.Stri)
  deriving DecidableEq, Repr

def Noun.stem : Noun → String
  | .neutral x => x ++ "a"
  | .feminine x s => x ++ Feminine.endingVowel s

def build (b : Base) (a : Suffix) : Noun :=
  let ending := tail b a
  let x := render (front b a ++ ending.dropLast)
  match ending.getLast? with
  | some 'A' => .feminine x .tap
  | some 'I' => .feminine x .ngip
  | _ => .neutral x

def derive (b : Base) (c : SourceCase) (m : Meaning) : List (Suffix × Noun) :=
  (choose b c m).map fun a => (a, build b a)

/-- The Option on each side makes losing a B074 route by partial
translation observable, even if another route gives the same stem. -/
-- coverage: 6.4.148 | collective_agreement | The selected vowel or y initial exponents remove the eligible stem vowel, while tal, tra and kaṭyac keep it.
-- coverage: 7.2.117 | collective_agreement | The nasal-marked collective affixes apply initial strengthening before the final edits.
-- coverage: 7.2.118 | collective_agreement | The kit ṭhak branch also strengthens the first vowel before its two realizations.
-- connects: Panini.Batch.B074 | Panini.Batch.B170 | collective_agreement | The class-sensitive grade and final repairs reproduce every collective stem in the sample.
-- connects: Panini.Batch.B074 | Panini.Batch.B158 | collective_agreement | The independently edited bases, including kavacin and hastin, agree with the cited collective forms.
theorem collective_agreement (b : Base) :
    (derive b .gen .group).map (fun p => (some p.1, p.2.stem)) =
      (B074.group b.name).map (fun p => (from74 p.1, p.2)) := by
  cases b <;> decide

-- coverage: 4.2.38 | overrides | Bhikṣā and kṣetra lose the regular inanimate ṭhak to aṇ, and yuvati gives yauvata.
-- coverage: 4.2.39 | overrides | The descent term Aupagava takes vuñ.
-- coverage: 4.2.40 | overrides | The collective of fields excludes the inanimate default, retaining yañ and vuñ.
-- coverage: 4.2.41 | overrides | Ṭhañ reaches both kedāra and kavacin, without extending the other two options.
-- coverage: 4.2.44 | overrides | Kapota and mayūra give añ on the low-initial sentient branch.
-- coverage: 4.2.45 | overrides | Khaṇḍikā and vaḍavā take añ, overriding the baseline on khaṇḍikā.
-- coverage: 7.1.1 | overrides | Vuñ in the descent and kedāra branches supplies aka.
-- connects: Panini.Batch.B074 | Panini.Batch.B159 | overrides | The vuñ exponent computed from nasal vu feeds both inherited and named alternatives.
theorem overrides :
    B074.baseline "bhikṣā" = [.Thak] ∧ B074.baseline "kṣetra" = [.Thak] ∧
    derive .bhiksa .gen .group = [(.an, .neutral "bhaikṣ")] ∧
    derive .ksetra .gen .group = [(.an, .neutral "kṣaitr")] ∧
    derive .yuvati .gen .group = [(.an, .neutral "yauvat")] ∧
    derive .aupagava .gen .group = [(.vun, .neutral "aupagavak")] ∧
    derive .kedara .gen .group = [(.yanj, .neutral "kaidāry"), (.vun, .neutral "kaidārak"),
      (.thanj, .neutral "kaidārik")] ∧
    derive .kavacin .gen .group = [(.thanj, .neutral "kāvacik")] ∧
    derive .kapota .gen .group = [(.anj, .neutral "kāpot")] ∧
    derive .mayura .gen .group = [(.anj, .neutral "māyūr")] ∧
    B074.baseline "khaṇḍikā" = [.Thak] ∧
    derive .khandika .gen .group = [(.anj, .neutral "khāṇḍik")] ∧
    derive .mare .gen .group = [(.anj, .neutral "vāḍav")] := by
  decide

-- coverage: 4.2.47 | alternatives | The inanimate and the two named animals select ṭhak, with the shorter exponent after u.
-- coverage: 4.2.48 | alternatives | Keśa adds yañ to ṭhak but aśva adds cha to aṇ, with different strengthening on the two aśva paths.
-- coverage: 7.1.2 | alternatives | Affix-initial ch in cha supplies īy before delivery of aśvīya.
-- coverage: 7.3.50 | alternatives | Ṭhak gives ika after apūpa, hastin and keśa.
-- coverage: 7.3.51 | alternatives | The u of dhenu leads to ka, preserving the vowel and blocking its deletion.
-- connects: Panini.Batch.B074 | Panini.Batch.B173 | alternatives | The two ṭhak exponents determine whether the visible vowel of the source survives.
-- connects: Panini.Batch.B159 | Panini.Batch.B170 | alternatives | The īya path of aśva preserves initial a, while the default aṇ strengthens it.
theorem alternatives :
    derive .apupa .gen .group = [(.thak, .neutral "āpūpik")] ∧
    derive .hastin .gen .group = [(.thak, .neutral "hāstik")] ∧
    derive .dhenu .gen .group = [(.thak, .neutral "dhainuk")] ∧
    derive .kesa .gen .group = [(.yanj, .neutral "kaiśy"), (.thak, .neutral "kaiśik")] ∧
    derive .asva .gen .group = [(.cha, .neutral "aśvīy"), (.an, .neutral "āśv")] := by
  decide


-- coverage: 4.2.49 | feminine_series | The ordinary pāśādi members take ya alone.
-- coverage: 4.2.50 | feminine_series | Khala, go and ratha retain the feminine ya option, including gav before y.
-- coverage: 4.2.51 | feminine_series | Ini, tra and kaṭyac respectively add khalinī, gotrā and rathakaṭyā to those three bases.
-- coverage: 6.1.79 | feminine_series | Nominal o before the y of ya gives av, while tra preserves the o of go.
-- connects: Panini.Batch.B074 | Panini.Batch.B126 | feminine_series | Only one of the two affixes on go triggers the v-final replacement.
theorem feminine_series :
    derive .pasa .gen .group = [(.ya, .feminine "pāśy" .tap)] ∧
    derive .trna .gen .group = [(.ya, .feminine "tṛṇy" .tap)] ∧
    derive .dhuma .gen .group = [(.ya, .feminine "dhūmy" .tap)] ∧
    derive .khala .gen .group = [(.ya, .feminine "khaly" .tap),
      (.ini, .feminine "khalin" .ngip)] ∧
    derive .go .gen .group = [(.ya, .feminine "gavy" .tap), (.tra, .feminine "gotr" .tap)] ∧
    derive .ratha .gen .group = [(.ya, .feminine "rathy" .tap),
      (.katyac, .feminine "rathakaṭy" .tap)] := by decide

/-! ## Exact overlap of competing paraphrases before inflection -/

def common (b : Base) (m : Meaning) : List (Suffix × Suffix) :=
  (choose b .gen m).flatMap fun a =>
    ((choose b .gen .group).filter fun g => decide (build b g = build b a)).map (·, a)

theorem common_iff (b : Base) (m : Meaning) (g a : Suffix) :
    (g,a) ∈ common b m ↔
    g ∈ choose b .gen .group ∧ a ∈ choose b .gen m ∧ build b g = build b a := by
  simp [common, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨s,hs,t,⟨ht,h⟩,rfl,rfl⟩
    exact ⟨ht,hs,h⟩
  · rintro ⟨hg,ha,h⟩
    exact ⟨a,ha,g,⟨hg,h⟩,rfl,rfl⟩

/-- A classification on the comparison inventory. The action reading of
sahāya retains tal alongside both special affixes. -/
def prediction (b : Base) (action : Bool) : List (Suffix × Suffix) :=
  if b ∈ [.brahmana,.manava] then [(.yan,.syanj)]
  else if b = .asva then [(.an,.anj)]
  else if b ∈ talBases ∧ (action = false ∨ b = .sahaya) then [(.tal,.tal)]
  else []

-- coverage: 4.2.42 | overlap | Collective yan and abstract ṣyañ produce the same stem for brāhmaṇa and māṇava.
-- coverage: 4.2.43 | overlap | The four collective tal bases share their tal derivative with the state reading.
-- coverage: 5.1.119 | overlap | The state reading is compared with the collective across all four tal bases.
-- coverage: 5.1.124 | overlap | The two selected brāhmaṇādi members share ṣyañ across state and activity.
-- coverage: 5.1.129 | overlap | The species term aśva has añ for either abstract reading, meeting collective aṇ in āśva.
-- connects: Panini.Batch.B074 | Panini.Batch.B101 | overlap | The complete intersection distinguishes common tal from the disjoint markers producing homographic neuters.
theorem overlap (b : Base) (action : Bool) :
    common b (if action then .activity else .state) = prediction b action := by
  by_cases h : b ∈ abstractBases
  · simp only [abstractBases, talBases, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> cases action <;> decide
  · have notIn : b ∉ talBases ∧ b ≠ .brahmana ∧ b ≠ .manava ∧ b ≠ .asva ∧ b ≠ .go := by
      simpa [abstractBases] using h
    obtain ⟨ht,hb,hm,ha,_⟩ := notIn
    cases action <;> simp [common, choose, abstracts, h, prediction, ht, hb, hm, ha]

-- coverage: 5.1.120 | helper | Both inherited abstract affixes persist next to the two specific options for sahāya.
-- coverage: 5.1.132 | helper | Heavy penultimate and y give vuñ in sāhāyaka. The supplement adds the ṣyañ alternative sāhāyya.
-- connects: Panini.Batch.B101 | Panini.Batch.B159 | helper | The computed heavy syllable and y before final a allow the aka outcome, absent from the collective.
theorem helper (action : Bool) :
    B101.guruY Base.sahaya.slp = true ∧
    derive .sahaya .gen .group = [(.tal, .feminine "sahāyat" .tap)] ∧
    derive .sahaya .gen (if action then .activity else .state) =
      [(.tva,.neutral "sahāyatv"), (.tal,.feminine "sahāyat" .tap),
       (.vun,.neutral "sāhāyak"), (.syanj,.neutral "sāhāyy")] := by
  cases action <;> decide


/-! ## Direct inflection and reverse lookup with competing readings -/

def number : Count → Fruit.Number
  | .sg => .singular | .du => .dual | .pl => .plural

def inflect (x : Noun) (d : Direct) (n : Count) : List String :=
  match x with
  | .neutral b => Paradigm.forms b .neuter (NumberCase.directCase d)
      (NumberCase.toCount (number n))
  | .feminine b s => Feminine.inflect b s d n

def word (x : Noun) (d : Direct) (n : Count) : String :=
  match x with
  | .neutral b => Retroflex.surface b (number n)
  | .feminine b s => b ++ Feminine.tail s d n

-- connects: Panini.Grammar.Paradigm | Panini.Derivation.Feminine | inflect_eq | The suffix determines which of the two direct-case engines realizes the noun, each producing exactly one form.
theorem inflect_eq (x : Noun) (d : Direct) (n : Count) :
    inflect x d n = [word x d n] := by
  cases x with
  | neutral b => exact (Paradigm.neuter_direct b d (number n)).2
  | feminine b s => exact Feminine.inflect_eq b s d n

def sharedCase (x : Noun) (n : Count) : Prop :=
  match x with
  | .neutral _ => True
  | .feminine _ s => n = .du ∨ (s = .tap ∧ n = .pl)

-- connects: Panini.Integration.Retroflex | Panini.Derivation.Feminine | cells | All three classes recover number. Neuters merge the two cases throughout, ā stems only in dual and plural, and ī stems only in dual.
theorem cells (x : Noun) (d e : Direct) (n k : Count) :
    word x d n = word x e k ↔ n = k ∧ (d = e ∨ sharedCase x n) := by
  cases x with
  | neutral b =>
    constructor
    · intro eq
      have h := congrArg Fruit.readNumber? eq
      simp only [word, Retroflex.read_number, Option.some.injEq] at h
      exact ⟨by cases n <;> cases k <;> first | rfl | contradiction, Or.inr trivial⟩
    · rintro ⟨rfl,_⟩
      rfl
  | feminine b s => simp [word, Feminine.cells_eq_iff, sharedCase]

def forms (b : Base) (c : SourceCase) (m : Meaning) (d : Direct) (n : Count) :=
  (derive b c m).flatMap fun p => inflect p.2 d n

theorem forms_iff (b : Base) (c : SourceCase) (m : Meaning) (d : Direct) (n : Count)
    (w : String) : w ∈ forms b c m d n ↔
      ∃ a ∈ choose b c m, w = word (build b a) d n := by
  simp [forms, derive, List.mem_flatMap, List.mem_map, inflect_eq]
  constructor
  · rintro ⟨a,x,⟨u,hu,rfl,rfl⟩,h⟩
    exact ⟨u,hu,h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨a,build b a,⟨a,ha,rfl,rfl⟩,h⟩

theorem school_words (b : Base) (h : b ∈ schools) (c : SourceCase) (d : Direct) (n : Count) :
    forms b c .group d n = forms b c .dharma d n ∧
    forms b c .group d n = forms b c .recitation d n := by
  obtain ⟨h₁,h₂,_⟩ := school_transfer b h c
  simp [forms, derive, h₁, h₂]

structure Parse where
  base : Base
  sense : Meaning
  suffix : Suffix
  row : Direct
  count : Count
  deriving DecidableEq, Repr

def meanings : List Meaning := [.group,.dharma,.recitation,.state,.activity]
def slots : List (Direct × Count) :=
  [(.nom,.sg),(.acc,.sg),(.nom,.du),(.acc,.du),(.nom,.pl),(.acc,.pl)]

def recover (pool : List Base) (c : SourceCase) (w : String) : List Parse :=
  pool.flatMap fun b => meanings.flatMap fun m =>
    (choose b c m).flatMap fun a =>
      (slots.filter fun z => decide (w = word (build b a) z.1 z.2)).map
        fun z => ⟨b,m,a,z.1,z.2⟩

theorem recover_iff (pool : List Base) (c : SourceCase) (w : String) (b : Base)
    (m : Meaning) (a : Suffix) (d : Direct) (n : Count) :
    Parse.mk b m a d n ∈ recover pool c w ↔
      b ∈ pool ∧ a ∈ choose b c m ∧ w = word (build b a) d n := by
  have hm : ∀ t, t ∈ meanings := by intro t; cases t <;> decide
  have hz : ∀ z, z ∈ slots := by rintro ⟨e,k⟩; cases e <;> cases k <;> decide
  simp [recover, List.mem_flatMap, List.mem_map, Prod.exists, hm, hz]
  constructor
  · rintro ⟨x,hx,t,u,hu,e,k,he,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨hx,hu,he⟩
  · rintro ⟨hb,ha,h⟩
    exact ⟨b,hb,m,a,ha,d,n,h,rfl,rfl,rfl,rfl,rfl⟩

theorem recovery (pool : List Base) (c : SourceCase) (w : String) (b : Base)
    (m : Meaning) (d : Direct) (n : Count) :
    (∃ a, Parse.mk b m a d n ∈ recover pool c w) ↔
      b ∈ pool ∧ w ∈ forms b c m d n := by
  simp [recover_iff, forms_iff]

/-- Given an intersecting pair of derivations, recovery on the very same
surface form now has a necessary and sufficient case-number condition. -/
theorem shared_recovery (pool : List Base) (b : Base) (m : Meaning) (g a : Suffix)
    (h : (g,a) ∈ common b m) (d e : Direct) (n k : Count) :
    let w := word (build b g) d n
    (Parse.mk b .group g d n ∈ recover pool .gen w ∧
      Parse.mk b m a e k ∈ recover pool .gen w) ↔
       b ∈ pool ∧ n = k ∧ (d = e ∨ sharedCase (build b g) n) := by
  obtain ⟨hg,ha,hx⟩ := (common_iff b m g a).mp h
  simp [recover_iff, hg, ha, ← hx, cells, and_assoc]


theorem forms_eq (b : Base) (c : SourceCase) (m : Meaning) (d : Direct) (n : Count) :
    forms b c m d n = (choose b c m).map (fun a => word (build b a) d n) := by
  simp only [forms, derive, List.flatMap_map, Function.comp_def, inflect_eq]
  induction choose b c m with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, List.map_cons, ih, List.singleton_append]

theorem school_examples :
    forms .katha .gen .group .nom .sg = ["kāṭhakam"] ∧
    forms .kalapa .gen .dharma .acc .sg = ["kālāpakam"] ∧
    forms .chandoga .gen .group .nom .sg = ["chāndogyam"] ∧
    forms .aukthika .gen .recitation .acc .sg = ["aukthikyam"] := by
  simp only [forms_eq]
  decide

-- coverage: 4.2.42 | direct_examples | All three yan stems reach the cited direct singular.
-- coverage: 4.2.51 | direct_examples | Both feminine forms remain available in the singular and dual, with distinct declension for khalinī.
-- connects: Panini.Batch.B074 | Panini.Derivation.Feminine | direct_examples | The additional suffix ini causes the ī dual, while the other alternatives give ā-stem duals.
theorem direct_examples :
    forms .brahmana .gen .group .nom .sg = ["brāhmaṇyam"] ∧
    forms .manava .gen .group .acc .sg = ["māṇavyam"] ∧
    forms .vadava .gen .group .nom .sg = ["vāḍavyam"] ∧
    forms .khala .gen .group .nom .du = ["khalye","khalinyau"] ∧
    forms .go .gen .group .acc .sg = ["gavyām","gotrām"] ∧
    forms .ratha .gen .group .nom .du = ["rathye","rathakaṭye"] ∧
    forms .kedara .gen .group .acc .pl = ["kaidāryāṇi","kaidārakāṇi","kaidārikāṇi"] := by
  simp only [forms_eq]
  decide

theorem horse_readings :
    recover [.asva] .gen "āśvam" =
      [⟨.asva,.group,.an,.nom,.sg⟩, ⟨.asva,.group,.an,.acc,.sg⟩,
       ⟨.asva,.state,.anj,.nom,.sg⟩, ⟨.asva,.state,.anj,.acc,.sg⟩,
       ⟨.asva,.activity,.anj,.nom,.sg⟩, ⟨.asva,.activity,.anj,.acc,.sg⟩] ∧
    recover [.asva] .gen "aśvīyam" =
      [⟨.asva,.group,.cha,.nom,.sg⟩, ⟨.asva,.group,.cha,.acc,.sg⟩] := by
  decide +kernel

theorem paired_controls :
    recover [.khala,.go,.ratha] .gen "khalinīm" = [⟨.khala,.group,.ini,.acc,.sg⟩] ∧
    recover [.khala,.go,.ratha] .gen "gotrā" = [⟨.go,.group,.tra,.nom,.sg⟩] ∧
    recover [.khala,.go,.ratha] .gen "goyā" = [] ∧
    recover [.khala,.go,.ratha] .loc "rathyā" = [] := by
  decide +kernel

end Panini.Derivation.CollectiveForms
