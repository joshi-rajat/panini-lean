import Std

/-!
# Local ṣatva decisions in 8.3.93–111

Numbering follows the pinned 3983-entry sūtrapāṭha. Consulted the Kāśikāvṛtti
on the individual headings and Vasu on 8.3.96, 101 and 109. Some transcriptions
number the later passages two lower, so the headings and examples matter.

* https://ashtadhyayi.com/kashika/32
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.98.htm
  (includes the material on 99 and 100)
* https://ashtadhyayi.com/sutraani/8/3/96
* https://ashtadhyayi.com/sutraani/8/3/101
* https://ashtadhyayi.com/sutraani/8/3/109

The caller supplies an already analysed saṃhitā junction and unaccented,
lowercase IAST pieces. These are separate environments for one focal s.
The outputs show s/ṣ and, for readability, the local subsequent ṣt → ṣṭ
(including ṣth → ṣṭh). They leave n, voicing and all other sites alone.
The lists pool alternative readings, without choosing a school. No parser,
stem derivation, or exhaustive interaction with other rules is intended.
-/

namespace Panini.Batch.B196

inductive Choice where
  | dental | retroflex | both
  deriving DecidableEq, Repr

def alternatives : Choice → List Bool
  | .dental => [false]
  | .retroflex => [true]
  | .both => [false, true]

/-- The extra dental stop adjustment only affects an immediately adjacent t. -/
def segment : Bool → List Char → List Char
  | false, cs => 's' :: cs
  | true, 't' :: cs => 'ṣ' :: 'ṭ' :: cs
  | true, cs => 'ṣ' :: cs

theorem segment_length (b : Bool) (cs : List Char) :
    (segment b cs).length = cs.length + 1 := by
  cases b
  · rfl
  · cases cs with
    | nil => rfl
    | cons c cs =>
      by_cases h : c = 't'
      · subst c; rfl
      · simp [segment, h]

theorem separated (cs : List Char) : segment false cs ≠ segment true cs := by
  cases cs with
  | nil => decide
  | cons c cs =>
    by_cases h : c = 't'
    · subst c; simp [segment]
    · simp [segment, h]

/-- The arguments flank a final s that has already been isolated. -/
def forms (d : Choice) (l : String) (cs : List Char) : List String :=
  (alternatives d).map fun b => String.mk (l.toList ++ segment b cs)

/-- An initial replacement checks the actual first character of the right member. -/
def initial (d : Choice) (l r : String) : List String :=
  match r.toList with
  | 's' :: cs => forms d l cs
  | _ => [l ++ r]

theorem alternatives_distinct (l : String) (cs : List Char) :
    (forms .both l cs).Nodup := by
  simp [forms, alternatives, separated]

/-- Character-level comparisons keep all examples reducible in the kernel. -/
def begins (word start : String) : Bool :=
  word.toList.take start.toList.length == start.toList

def endsIn (word : String) (c : Char) : Bool :=
  word.toList.getLast? == some c

/-- The short-vowel subset of iṇ, excluding the last letters of ai and au. -/
def shortIn (l : String) : Bool :=
  match l.toList.reverse with
  | 'i' :: 'a' :: _ | 'u' :: 'a' :: _ => false
  | c :: _ => ['i','u','ṛ','ḷ'].contains c
  | [] => false

/-- Recognized final vowels and single-letter velars in this fragment. -/
def trigger (l : String) : Bool :=
  match l.toList.getLast? with
  | some c => ['i','ī','u','ū','ṛ','ṝ','ḷ','e','o','k','g','ṅ'].contains c
  | none => false

/-! ## Lexical and semantic conditions

See also the Kāśikā at https://avg-sanskrit.org/sutras/8-3-94.html
and the note on kṛt-stha at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.97.htm .
We take the short and long stem vowels as inputs. For stha we use only
uncontroversial joins, omitting barhis and the disputed kuśe/śeku reading.
The suṣāmādi entries here are a sample of the gaṇa.
-/

inductive Sense where
  | tree | seat | metre | proper | ordinary
  deriving BEq, DecidableEq, Repr

def sthaLeft : List String :=
  ["amba", "āmba", "go", "bhūmi", "savye", "apa", "dvi", "tri",
   "ku", "śaṅku", "aṅgu", "mañji", "puñji", "parame", "divi", "agni"]

def listedJoin (l r : String) (sense : Sense) : Bool :=
  (l == "su" && ["sāmā", "sandhi", "sthu"].contains r) ||
  (l == "gauri" && r == "saktha" && sense == .proper) ||
  (l == "nau" && r == "secana") ||
  (l == "dundubhi" && r == "sevana")

def lexical (l r : String) (sense : Sense) : Bool :=
  (l == "vi" && r == "stara" && (sense == .tree || sense == .seat)) ||
  (l == "vi" && r == "stāra" && sense == .metre) ||
  (["gavi", "yudhi"].contains l && r == "sthira") ||
  (["vi", "ku", "śami", "pari"].contains l && r == "sthala") ||
  (sthaLeft.contains l && r == "stha") || listedJoin l r sense

/-- The input carries the final g of this stage, before later devoicing.
The small star-name lexicon has a g-final control as well as two vowel finals. -/
def naming (l r : String) (sense : Sense) : Choice :=
  if sense == .proper && begins r "se" && trigger l && !(endsIn l 'g') then
    if ["rohiṇī", "bharaṇī", "śatabhiṣag"].contains l then .both else .retroflex
  else .dental

def compound (l r : String) (sense : Sense) : List String :=
  initial (if lexical l r sense then .retroflex else naming l r sense) l r

-- coverage: 8.3.93 | shortStara | Tree and seat senses of vi plus stara versus ordinary expansion
theorem shortStara (s : Sense) :
    compound "vi" "stara" s = ["viṣṭara"] ↔ s = .tree ∨ s = .seat := by
  cases s <;> decide

-- coverage: 8.3.94 | metricStara | The long-vowel vi plus stāra compound has ṣ only for the metre reading
theorem metricStara (s : Sense) :
    compound "vi" "stāra" s = ["viṣṭāra"] ↔ s = .metre := by
  cases s <;> decide

theorem ordinarySpreading :
    compound "vi" "stara" .ordinary = ["vistara"] ∧
    compound "vi" "stāra" .ordinary = ["vistāra"] := by decide

-- coverage: 8.3.95 | retainedLocatives | Gavi and yudhi trigger ṣ in sthira with locative forms supplied
theorem retainedLocatives :
    compound "gavi" "sthira" .proper = ["gaviṣṭhira"] ∧
    compound "yudhi" "sthira" .proper = ["yudhiṣṭhira"] ∧
    compound "go" "sthira" .ordinary = ["gosthira"] := by decide

-- coverage: 8.3.96 | sthalaAlternants | Four listed joins with sthala and the contrasting unshortened śamī
theorem sthalaAlternants :
    (["vi", "ku", "śami", "pari", "śamī"].map fun l => compound l "sthala" .ordinary) =
    [["viṣṭhala"], ["kuṣṭhala"], ["śamiṣṭhala"], ["pariṣṭhala"], ["śamīsthala"]] := by
  decide

-- coverage: 8.3.97 | sthaStem | Listed first members with exact stha, excluding sthita and sthāna
theorem sthaStem :
    compound "go" "stha" .ordinary = ["goṣṭha"] ∧
    compound "bhūmi" "stha" .ordinary = ["bhūmiṣṭha"] ∧
    compound "aṅgu" "stha" .ordinary = ["aṅguṣṭha"] ∧
    compound "bhūmi" "sthita" .ordinary = ["bhūmisthita"] ∧
    compound "go" "sthāna" .ordinary = ["gosthāna"] := by decide

-- coverage: 8.3.98 | susamaMembers | A sample of suṣāmādi compounds including the proper-name condition on gauri
theorem susamaMembers :
    compound "su" "sāmā" .ordinary = ["suṣāmā"] ∧
    compound "su" "sthu" .ordinary = ["suṣṭhu"] ∧
    compound "nau" "secana" .ordinary = ["nauṣecana"] ∧
    compound "gauri" "saktha" .proper = ["gauriṣaktha"] ∧
    compound "gauri" "saktha" .ordinary = ["gaurisaktha"] := by decide

-- coverage: 8.3.99 | seName | Proper se-initial names require a recognized trigger other than g at this stage
theorem seName :
    compound "hari" "sena" .proper = ["hariṣena"] ∧
    compound "hari" "saktha" .proper = ["harisaktha"] ∧
    compound "pṛthu" "sena" .ordinary = ["pṛthusena"] ∧
    compound "sarva" "sena" .proper = ["sarvasena"] ∧
    compound "viṣvag" "sena" .proper = ["viṣvagsena"] := by decide

-- coverage: 8.3.100 | starOptions | Alternative se readings after two asterisms inherit the proper-name and non-g conditions
theorem starOptions :
    compound "rohiṇī" "sena" .proper = ["rohiṇīsena", "rohiṇīṣena"] ∧
    compound "bharaṇī" "sena" .proper = ["bharaṇīsena", "bharaṇīṣena"] ∧
    compound "śatabhiṣag" "sena" .proper = ["śatabhiṣagsena"] ∧
    compound "rohiṇī" "sena" .ordinary = ["rohiṇīsena"] := by decide

theorem nameExcludesG (l r : String) (s : Sense) (h : endsIn l 'g' = true) :
    naming l r s = .dental := by
  simp [naming, h]

/-! ## Final s

The input l ends immediately before s. For 101 the finite-verb exclusion
follows the Kāśikā's qualification on tiṅantas. For 102 repetition is
the intended sense of the heating. For 103 the two numbers identify
the pādas of the two words in one text. Yajus prose uses its own branch.
See the Kāśikā examples at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.102.htm ,
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.103.htm
and https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.104.htm .
-/

inductive Junction where
  | taddhita (finiteBase : Bool)
  | heating (repeated : Bool)
  | verse (leftPada rightPada : Nat)
  | yajus
  | ordinary
  deriving Repr

def verseTarget (l r : String) : Bool :=
  trigger l && ["tvam", "tvām", "tvā", "te", "tava", "tat", "tatakṣuḥ"].contains r

def finalChoice (l r : String) : Junction → Choice
  | .taddhita finite =>
      if !finite && shortIn l && begins r "t" && !(begins r "th") then
        .retroflex else .dental
  | .heating repeated =>
      if !repeated && l == "ni" && r == "tapati" then .retroflex else .dental
  | .verse i j => if i == j && verseTarget l r then .retroflex else .dental
  | .yajus => if verseTarget l r then .both else .dental
  | .ordinary => .dental

def finalForms (l r : String) (j : Junction) : List String :=
  forms (finalChoice l r j) l r.toList

-- coverage: 8.3.101 | suffixJunction | Short i or u before final s, t-initial taddhita, long vowel and finite-base controls
theorem suffixJunction :
    finalForms "sarpi" "taram" (.taddhita false) = ["sarpiṣṭaram"] ∧
    finalForms "yaju" "tvam" (.taddhita false) = ["yajuṣṭvam"] ∧
    finalForms "gī" "tarā" (.taddhita false) = ["gīstarā"] ∧
    finalForms "bhindyu" "tarām" (.taddhita true) = ["bhindyustarām"] ∧
    finalForms "sarpi" "tarati" .ordinary = ["sarpistarati"] ∧
    finalChoice "sarpi" "sāt" (.taddhita false) = .dental := by decide

theorem noFiniteBase (l r : String) : finalChoice l r (.taddhita true) = .dental := by
  simp [finalChoice]

-- coverage: 8.3.102 | singleHeating | Nis plus tapati distinguishes intended repeated heating from a single application
theorem singleHeating (repeated : Bool) :
    finalForms "ni" "tapati" (.heating repeated) =
      if repeated then ["nistapati"] else ["niṣṭapati"] := by
  cases repeated <;> decide

-- coverage: 8.3.103 | verseBoundary | Agnis before tat changes within one verse quarter and stays dental across quarters
theorem verseBoundary (i j : Nat) :
    finalForms "agni" "tat" (.verse i j) =
      if i = j then ["agniṣṭat"] else ["agnistat"] := by
  by_cases h : i = j
  · subst j
    simp only [finalForms, finalChoice, beq_self_eq_true, Bool.true_and, if_pos rfl]
    decide
  · have h' : (i == j) = false := by simp [h]
    simp only [finalForms, finalChoice, h', Bool.false_and, Bool.false_eq_true,
      if_neg h, if_false]
    decide

theorem verseExamples :
    finalForms "agni" "tvam" (.verse 1 1) = ["agniṣṭvam"] ∧
    finalForms "ni" "tatakṣuḥ" (.verse 1 1) = ["niṣṭatakṣuḥ"] ∧
    finalForms "agni" "tarati" (.verse 1 1) = ["agnistarati"] := by decide

-- coverage: 8.3.104 | yajusAgreement | Across schools Yajus admits both options exactly at recognized same-pāda verse targets
theorem yajusAgreement (l r : String) (i : Nat) :
    finalChoice l r .yajus = .both ↔ finalChoice l r (.verse i i) = .retroflex := by
  cases h : verseTarget l r <;> simp [finalChoice, h]

theorem yajusExamples :
    finalForms "arcirbhi" "tvam" .yajus = ["arcirbhistvam", "arcirbhiṣṭvam"] ∧
    finalForms "agni" "te" .yajus = ["agniste", "agniṣṭe"] ∧
    finalForms "agni" "tarati" .yajus = ["agnistarati"] := by decide

/-! ## Vedic preceding words and the prohibitions

The Kāśikā treats 105 as illustrating the scope of 106, including separate
words. We therefore derive both examples from the same operation. Its
ekeṣām option ceases for the particle su in 107. For 108 we distinguish
the n-less sā(ḥ) from sani(m) of √san. For 109 the already lengthened
ṛtā is supplied. No decision on extending the rule to ṛti is needed here.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.105.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.106.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.107.htm
* https://sanskritvidya.com/hi/panini/8/3/108
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.110.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.111.htm

Use the affix and substitute branches for the ordinary 8.3.59 environment
with no more specific license. The word branch concerns otherwise eligible
Vedic junctions. The root forms of 110 are recognized only in the attested
spellings below. The savanādi list is sampled, not reconstructed.
-/

inductive Origin where
  | word | particle | san | sah
  | affix
  | substitute (padaInitial : Bool)
  deriving Repr

/-- One intervening visarga may be transparent to the trigger (8.3.58). -/
def preceding (l : String) : Bool :=
  trigger (if endsIn l 'ḥ' then String.mk l.toList.reverse.tail.reverse else l)

def excluded (l r : String) : Bool :=
  begins r "sr" ||
  ["sṛpaḥ", "sarjanāt", "spṛśam", "spṛham"].contains r ||
  (l == "savane" && r == "savane") || (l == "go" && r == "sanim")

def atWord (vedic : Bool) (l r : String) (origin : Origin) : Choice :=
  if excluded l r || !(begins r "s") then .dental else
  match origin with
  | .affix => if r != "sāt" && trigger l then .retroflex else .dental
  | .substitute onset => if !onset && trigger l then .retroflex else .dental
  | .word => if vedic && preceding l then .both else .dental
  | .particle =>
      if vedic && preceding l && r == "su" then .retroflex else .dental
  | .san =>
      if vedic && preceding l && ["sā", "sāḥ", "sani", "sanim"].contains r &&
          !r.toList.contains 'n' then .retroflex else .dental
  | .sah =>
      if vedic && ["pṛtanā", "ṛtā"].contains l && r == "sāham" then
        .retroflex else .dental

def joinWord (vedic : Bool) (l r : String) (origin : Origin) : List String :=
  initial (atWord vedic l r origin) l r

-- coverage: 8.3.105 | praisePairs | Vedic optional ṣ for stuta after tribhiḥ and stoma after go, with ordinary-language control
theorem praisePairs :
    atWord true "tribhiḥ" "stuta" .word = .both ∧
    joinWord true "go" "stoma" .word = ["gostoma", "goṣṭoma"] ∧
    joinWord false "go" "stoma" .word = ["gostoma"] := by decide

-- coverage: 8.3.106 | precedingWord | Optional Vedic ṣ after a recognized previous-word trigger outside sampled prohibitions
theorem precedingWord (v : Bool) (l r : String) :
    atWord v l r .word = .both ↔
      excluded l r = false ∧ begins r "s" = true ∧ v = true ∧ preceding l = true := by
  cases he : excluded l r <;> cases hs : begins r "s" <;>
    cases v <;> cases hp : preceding l <;> simp [atWord, he, hs, hp]

theorem previousExamples :
    joinWord true "dvi" "sandhi" .word = ["dvisandhi", "dviṣandhi"] ∧
    joinWord true "madhu" "sthāna" .word = ["madhusthāna", "madhuṣṭhāna"] ∧
    joinWord true "dvi" "indriya" .word = ["dviindriya"] := by decide

-- coverage: 8.3.107 | suParticle | Vedic particle su after abhī or ū requires ṣ rather than the general preceding-word option
theorem suParticle :
    joinWord true "abhī" "su" .particle = ["abhīṣu"] ∧
    joinWord true "ū" "su" .particle = ["ūṣu"] ∧
    joinWord false "abhī" "su" .particle = ["abhīsu"] ∧
    atWord true "a" "su" .particle = .dental := by decide

-- coverage: 8.3.108 | sanWithoutN | Vedic san derivatives sāḥ after go or nṛ versus n-bearing sani and sanim
theorem sanWithoutN :
    joinWord true "go" "sāḥ" .san = ["goṣāḥ"] ∧
    joinWord true "nṛ" "sāḥ" .san = ["nṛṣāḥ"] ∧
    joinWord true "go" "sani" .san = ["gosani"] ∧
    joinWord true "go" "sanim" .san = ["gosanim"] := by decide

-- coverage: 8.3.109 | sahAfterLongA | Vedic sāham after pṛtanā and lengthened ṛtā despite their non-trigger vowels
theorem sahAfterLongA :
    preceding "pṛtanā" = false ∧ preceding "ṛtā" = false ∧
    joinWord true "pṛtanā" "sāham" .sah = ["pṛtanāṣāham"] ∧
    joinWord true "ṛtā" "sāham" .sah = ["ṛtāṣāham"] ∧
    joinWord false "pṛtanā" "sāham" .sah = ["pṛtanāsāham"] := by decide

theorem blockedBeforeR (v : Bool) (l r : String) (o : Origin)
    (h : begins r "sr" = true) : atWord v l r o = .dental := by
  simp [atWord, excluded, h]

-- coverage: 8.3.110 | blockedExamples | Initial sr, one form each of sṛp, sṛj, spṛś and spṛh, and repeated savane resist Vedic ṣ
theorem blockedExamples :
    joinWord true "vi" "srabdha" .word = ["visrabdha"] ∧
    joinWord true "vi" "sṛpaḥ" .word = ["visṛpaḥ"] ∧
    joinWord true "vi" "sarjanāt" .word = ["visarjanāt"] ∧
    joinWord true "divi" "spṛśam" .word = ["divispṛśam"] ∧
    joinWord true "ni" "spṛham" .word = ["nispṛham"] ∧
    joinWord true "savane" "savane" .word = ["savanesavane"] := by decide

-- coverage: 8.3.111 | satAndOnset | Sāt and pada-initial substitute s stay dental in the default affix or substitute environment
theorem satAndOnset (l r : String) :
    atWord false l "sāt" .affix = .dental ∧
    atWord false l r (.substitute true) = .dental := by
  constructor <;> simp [atWord]

theorem affixControl :
    joinWord false "agni" "su" .affix = ["agniṣu"] ∧
    joinWord false "agni" "sāt" .affix = ["agnisāt"] ∧
    joinWord false "dadhi" "siñcati" (.substitute true) = ["dadhisiñcati"] ∧
    joinWord false "madhu" "siñcati" (.substitute true) = ["madhusiñcati"] := by decide

end Panini.Batch.B196
