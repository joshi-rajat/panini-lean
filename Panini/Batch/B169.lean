import Std

/-!
# Local substitutions in Aṣṭādhyāyī 7.2.82–101

Inputs are transliterated in precomposed IAST, with markers already removed.
The verbal and nominal operations stop at the indicated boundary. For the
two personal pronouns a small additional renderer checks the strong forms
at pause. There is no accent model or general derivation scheduler.

Text: https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
Rule contexts: https://nithinpalal.com/granthalaya/vyakarana/ashtadhyayi/7
-/

namespace Panini.Batch.B169

abbrev Letters := List Char

/-! ## Verbal boundary

Kāśikā and examples at https://avg-sanskrit.org/sutras/7-2-82.html
and Siddhāntakaumudī 3104 at
https://www.premabase.com/siddhanta-kaumudi/p67/index.html
Here āna denotes the participial suffix and ās denotes the unprefixed root
'sit'. Keep stem and suffix separate to show which side changes.
-/

def participial (stem affix : Letters) : Letters × Letters :=
  if affix = ['ā', 'n', 'a'] then
    if stem.getLast? = some 'a' then (stem ++ ['m'], affix)
    else if stem = ['ā', 's'] then (stem, ['ī', 'n', 'a'])
    else (stem, affix)
  else (stem, affix)

-- coverage: 7.2.82 | muk_at_boundary | Thematic short a gains m before participial āna, leaving the suffix intact.
theorem muk_at_boundary (xs : Letters) :
    participial (xs ++ ['a']) ['ā', 'n', 'a'] =
      (xs ++ ['a', 'm'], ['ā', 'n', 'a']) := by
  simp [participial]

-- coverage: 7.2.83 | sit_changes_suffix | Bare root ās changes initial ā of āna to ī only in this suffix context.
theorem sit_changes_suffix (other : Letters) (h : other ≠ ['ā', 'n', 'a']) :
    participial ['ā', 's'] ['ā', 'n', 'a'] = (['ā', 's'], ['ī', 'n', 'a']) ∧
    participial ['ā', 's'] other = (['ā', 's'], other) := by
  exact ⟨by decide, by simp [participial, h]⟩

example : participial "pacā".toList "āna".toList =
    ("pacā".toList, "āna".toList) := by decide

/-! ## Local nominal stem choices

The right context is a nonempty case ending described by its *current*
initial, or a non-case context. For a valid Sanskrit initial in IAST the
initial character suffices to recognize vowels, including ai and au.
The number words are simple stems. Gender applies to the numeral itself.
For aṣṭan we cover only consonant-initial endings, omitting the separate
jas/śas issue and later n-loss on the unchanged branch. The long-vowel
branch includes contraction of a + ā. Other outputs also precede later
declensional operations.

Kāśikā and Laghu at https://avg-sanskrit.org/sutras/7-2-84.html
and https://avg-sanskrit.org/sutras/7-2-85.html
Kāśikā at https://avg-sanskrit.org/sutras/7-2-99.html and
https://avg-sanskrit.org/sutras/7-2-100.html
For jarā see https://vedicreader.com/v/s/7.2.101 .
-/

def vowel (ch : Char) : Bool := "aāiīuūṛṝḷḹeo".toList.contains ch

inductive Following
  | ending (initial : Char)
  | other

def feminineNumeral (stem : String) (fem : Bool) : String :=
  if fem then
    if stem = "tri" then "tisṛ"
    else if stem = "catur" then "catasṛ"
    else stem
  else stem

def beforeVowel (stem : String) : List String :=
  if stem = "tisṛ" ∨ stem = "catasṛ" then [stem.dropRight 1 ++ "r"]
  else if stem = "jarā" then [stem, "jaras"]
  else [stem]

def beforeConsonant (stem : String) : List String :=
  if stem = "aṣṭan" then [stem, stem.dropRight 2 ++ "ā"]
  else if stem = "rai" then [stem.dropRight 2 ++ "ā"]
  else [stem]

def choices (stem : String) (fem : Bool) : Following → List String
  | .other => [stem]
  | .ending ch =>
    let base := feminineNumeral stem fem
    if vowel ch then beforeVowel base else beforeConsonant base

-- coverage: 7.2.84 | eight_alternates | Simple aṣṭan has two stem branches before consonant-initial case endings.
theorem eight_alternates (ch : Char) (h : vowel ch = false) :
    choices "aṣṭan" false (.ending ch) = ["aṣṭan", "aṣṭā"] ∧
    choices "aṣṭan" false .other = ["aṣṭan"] := by
  simp only [choices, h]
  decide

-- coverage: 7.2.85 | wealth_onset | Simple rai takes rā only in front of a consonant-initial case ending.
theorem wealth_onset (ch : Char) :
    choices "rai" false (.ending ch) = [if vowel ch then "rai" else "rā"] ∧
    choices "rai" false .other = ["rai"] := by
  cases h : vowel ch <;> simp only [choices, h] <;> decide

-- coverage: 7.2.99 | feminine_before_bhis | Feminine tri and catur change together before bhis, with gender and context controls.
theorem feminine_before_bhis :
    choices "tri" true (.ending 'b') = ["tisṛ"] ∧
    choices "catur" true (.ending 'b') = ["catasṛ"] ∧
    choices "tri" false (.ending 'b') = ["tri"] ∧
    choices "catur" false (.ending 'b') = ["catur"] ∧
    choices "tri" true .other = ["tri"] := by decide

-- coverage: 7.2.100 | numeral_r_onset | Final ṛ of both generated feminine numeral stems becomes r exactly before vowel onsets.
theorem numeral_r_onset (ch : Char) :
    choices "tri" true (.ending ch) = [if vowel ch then "tisr" else "tisṛ"] ∧
    choices "catur" true (.ending ch) = [if vowel ch then "catasr" else "catasṛ"] ∧
    choices "pitṛ" false (.ending ch) = ["pitṛ"] := by
  cases h : vowel ch <;> simp only [choices, h] <;> decide

-- coverage: 7.2.101 | old_age_options | Simple jarā permits jaras only before vowel-initial case endings, preserving jarā as an option.
theorem old_age_options (ch : Char) :
    choices "jarā" true (.ending ch) =
      (if vowel ch then ["jarā", "jaras"] else ["jarā"]) ∧
    choices "jarā" true .other = ["jarā"] := by
  cases h : vowel ch <;> simp only [choices, h] <;> decide

/-! ## Case endings and the personal pronouns

For uncompounded yuṣmad and asmad the number of the ending is also the
number of referents. The original case and number remain available even
after an ending replacement. The distinction between replaced and
unreplaced endings matters for 7.2.86 and 7.2.89.

References for 7.1.27–33 and 7.2.86–97 include M. Kulkarni, table 3
https://www.austriaca.at/0xc1aa5572_0x003df515.pdf#page=159
and https://avg-sanskrit.org/sutras/7-2-86.html .
For 7.2.90 we select the ṭi-lopa reading, deleting ad and using abhyam
in the dative plural. See the discussion of both analyses in Uśatī 20,
tables 5.3–5.5, https://www.csu-prayagraj.res.in/pdf/ushati%20vol%2020.pdf#page=141 .
The register parameter only switches the bhāṣā provision of 7.2.88.
For the Vedic nominative dual see the Kāśikā example at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.88.htm .
-/

inductive Person
  | hearer | speaker
  deriving DecidableEq

inductive Vibhakti
  | nom | acc | ins | dat | abl | gen | loc
  deriving DecidableEq

inductive Count
  | sg | du | pl
  deriving DecidableEq

inductive Register
  | ordinary | vedic
  deriving DecidableEq

def original : Person → Letters
  | .hearer => "yuṣmad".toList
  | .speaker => "asmad".toList

/-- Unmarked exponents of the original sup grid. -/
def regular : Vibhakti → Count → String
  | .nom, .sg => "s"
  | .acc, .sg => "am"
  | .ins, .sg => "ā"
  | .dat, .sg => "e"
  | .abl, .sg | .gen, .sg => "as"
  | .loc, .sg => "i"
  | .nom, .du | .acc, .du => "au"
  | .ins, .du | .dat, .du | .abl, .du => "bhyām"
  | .gen, .du | .loc, .du => "os"
  | .nom, .pl | .acc, .pl => "as"
  | .ins, .pl => "bhis"
  | .dat, .pl | .abl, .pl => "bhyas"
  | .gen, .pl => "ām"
  | .loc, .pl => "su"

/-- The inputs from 7.1 are fixed in this model. None means anādeśa. -/
def endingReplacement : Vibhakti → Count → Option String
  | .gen, .sg => some "a"
  | .acc, .pl => some "n"
  | .nom, _ | .acc, _ | .dat, .sg => some "am"
  | .dat, .pl => some "abhyam"
  | .abl, .sg | .abl, .pl => some "at"
  | .gen, .pl => some "ākam"
  | _, _ => none

def exponent (c : Vibhakti) (n : Count) : String :=
  (endingReplacement c n).getD (regular c n)

def vowelInitial (s : String) : Bool := s.toList.head?.any vowel

/-- Output for the original ad portion. The long vowel includes contraction
of the preceding a with the substituted ā. -/
def rear (r : Register) (c : Vibhakti) (n : Count) : Letters :=
  if c = .acc ∨ (c = .nom ∧ n = .du ∧ r = .ordinary) then ['ā']
  else if (endingReplacement c n).isSome then []
  else if vowelInitial (exponent c n) then ['a', 'y']
  else ['ā']

-- coverage: 7.2.86 | unreplaced_consonant | Every unreplaced consonant-initial ending in the grid gives contracted ā for ad.
theorem unreplaced_consonant (r : Register) (c : Vibhakti) (n : Count)
    (h : endingReplacement c n = none) (hc : vowelInitial (exponent c n) = false) :
    rear r c n = ['ā'] := by
  simp [rear, h, hc]

-- coverage: 7.2.87 | accusative_overrides | All three accusatives have replaced endings but still take ā.
theorem accusative_overrides (r : Register) (n : Count) :
    (endingReplacement .acc n).isSome = true ∧ rear r .acc n = ['ā'] := by
  constructor
  · cases n <;> decide
  · simp [rear]

-- coverage: 7.2.88 | dual_register | Only the ordinary-language nominative dual receives ā at a common am ending.
theorem dual_register :
    exponent .nom .du = "am" ∧ rear .ordinary .nom .du = ['ā'] ∧
    rear .vedic .nom .du = [] ∧ rear .ordinary .nom .pl = [] := by decide

-- coverage: 7.2.89 | unreplaced_vowel | The y substitution applies precisely at unreplaced vowel-initial endings in this grid.
theorem unreplaced_vowel (r : Register) (c : Vibhakti) (n : Count) :
    rear r c n = ['a', 'y'] ↔
      endingReplacement c n = none ∧ vowelInitial (exponent c n) = true := by
  cases r <;> cases c <;> cases n <;> decide

-- coverage: 7.2.90 | residual_deletion | Deletion of ad is exactly the residue of replaced endings outside the two ā extensions.
theorem residual_deletion (r : Register) (c : Vibhakti) (n : Count) :
    rear r c n = [] ↔
      (endingReplacement c n).isSome = true ∧ c ≠ .acc ∧
        ¬ (c = .nom ∧ n = .du ∧ r = .ordinary) := by
  cases r <;> cases c <;> cases n <;> decide

/-! ## Substitution through m

The cut is computed on the original stem and retained even when the new
left part contains another m. The right part is handled independently.
See https://akshara.ru/sutraani/7/2/91 and
https://sanskritdictionary.com/panini/7-2-97 for scope and priority.
-/

abbrev Parts := Letters × Letters

def splitM : Letters → Parts
  | [] => ([], [])
  | x :: xs =>
    if x = 'm' then ([x], xs)
    else let parts := splitM xs
         (x :: parts.1, parts.2)

def editFront (p : Parts) (toLeft : Option String) : Parts :=
  ((toLeft.map String.toList).getD p.1, p.2)

def editRear (p : Parts) (newRear : Letters) : Parts := (p.1, newRear)

theorem split_first_m (xs rest : Letters) (h : 'm' ∉ xs) :
    splitM (xs ++ 'm' :: rest) = (xs ++ ['m'], rest) := by
  induction xs with
  | nil => simp [splitM]
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    simp [splitM, Ne.symm h.1, ih h.2]

-- coverage: 7.2.91 | through_m | Front substitution removes exactly the initial segment through m and preserves any remaining tail.
theorem through_m (xs rest : Letters) (h : 'm' ∉ xs) (out : String) :
    editFront (splitM (xs ++ 'm' :: rest)) (some out) = (out.toList, rest) := by
  rw [split_first_m xs rest h]
  rfl

theorem pronoun_cut (p : Person) :
    splitM (original p) =
      ((if p = .hearer then "yuṣm" else "asm").toList, ['a', 'd']) := by
  cases p <;> decide

theorem disjoint_edits (p : Parts) (l : Option String) (r : Letters) :
    editRear (editFront p l) r = editFront (editRear p r) l := rfl

def paired : Person → String → String → String
  | .hearer, you, _ => you
  | .speaker, _, me => me

def headReplacement (p : Person) : Vibhakti → Count → Option String
  | _, .du => some (paired p "yuva" "āva")
  | .nom, .pl => some (paired p "yūya" "vaya")
  | .nom, .sg => some (paired p "tva" "aha")
  | .dat, .sg => some (paired p "tubhya" "mahya")
  | .gen, .sg => some (paired p "tava" "mama")
  | _, .sg => some (paired p "tva" "ma")
  | _, .pl => none

def baseParts (p : Person) (c : Vibhakti) (n : Count) : Parts :=
  editFront (splitM (original p)) (headReplacement p c n)

def inflectedParts (r : Register) (p : Person) (c : Vibhakti) (n : Count) : Parts :=
  editRear (baseParts p c n) (rear r c n)

-- coverage: 7.2.92 | dual_front | Both dual front replacements leave ad available in every case.
theorem dual_front (c : Vibhakti) :
    baseParts .hearer c .du = ("yuva".toList, "ad".toList) ∧
    baseParts .speaker c .du = ("āva".toList, "ad".toList) := by
  cases c <;> decide

/-! ## Restricted realization

Coalesce the boundary a in a+a, a+ā and ā+a at the two joins occurring
in these paradigms. This combines distinct rules locally. It is not a
general account of vowel sandhi. Final s of os and bhis is printed as ḥ
at pause. Only full, non-enclitic forms are included.
-/

def joinParts (xs ys : Letters) : Letters :=
  match xs.reverse, ys with
  | 'a' :: rs, 'a' :: zs => rs.reverse ++ 'a' :: zs
  | 'a' :: rs, 'ā' :: zs | 'ā' :: rs, 'a' :: zs => rs.reverse ++ 'ā' :: zs
  | _, _ => xs ++ ys

def atPause (xs : Letters) : String :=
  match xs.reverse with
  | 's' :: rs => String.mk (rs.reverse ++ ['ḥ'])
  | _ => String.mk xs

def decline (r : Register) (p : Person) (c : Vibhakti) (n : Count) : String :=
  let stem := inflectedParts r p c n
  atPause (joinParts (joinParts stem.1 stem.2) (exponent c n).toList)

def both (c : Vibhakti) (n : Count) : String × String :=
  (decline .ordinary .hearer c n, decline .ordinary .speaker c n)

-- coverage: 7.2.93 | jas_replacement | Original jas triggers new fronts despite replacement by am, contrasting oblique plurals.
theorem jas_replacement :
    both .nom .pl = ("yūyam", "vayam") ∧
    both .acc .pl = ("yuṣmān", "asmān") ∧
    headReplacement .hearer .acc .pl = none := by decide

-- coverage: 7.2.94 | su_replacement | Original nominative singular yields tvam and aham despite shared am with the accusative.
theorem su_replacement :
    exponent .nom .sg = exponent .acc .sg ∧ both .nom .sg = ("tvam", "aham") ∧
    both .acc .sg = ("tvām", "mām") := by decide

-- coverage: 7.2.95 | dative_replacement | Special dative singular fronts take precedence over the singular default.
theorem dative_replacement :
    exponent .dat .sg = exponent .nom .sg ∧
    both .dat .sg = ("tubhyam", "mahyam") ∧
    both .dat .pl = ("yuṣmabhyam", "asmabhyam") := by decide

-- coverage: 7.2.96 | genitive_replacement | Genitive singular has tava and mama in contrast to ablative singular with the same unmarked exponent.
theorem genitive_replacement :
    regular .gen .sg = regular .abl .sg ∧
    both .gen .sg = ("tava", "mama") ∧ both .abl .sg = ("tvat", "mat") := by decide

-- coverage: 7.2.97 | singular_default | Singular front substitution in the four remaining simple cases, with ad preserved before rear editing.
theorem singular_default (c : Vibhakti) (hn : c ≠ .nom) (hd : c ≠ .dat) (hg : c ≠ .gen) :
    baseParts .hearer c .sg = ("tva".toList, "ad".toList) ∧
    baseParts .speaker c .sg = ("ma".toList, "ad".toList) := by
  cases c <;> first | contradiction | decide

/-! In 7.2.98 number is that of the referent. Stop before applying any
further rules to a suffix or compound. For examples see
https://arshavidyacenter.org/wp-content/uploads/Sanskrit/SanskritGrammar3Derivatives.pdf#page=30 .
-/

inductive Outside
  | suffix | nextMember | isolated

def outsideBase (p : Person) (referents : Count) (ctx : Outside) : String :=
  let change := match referents, ctx with
    | .sg, .suffix | .sg, .nextMember => some (paired p "tva" "ma")
    | _, _ => none
  let pieces := editFront (splitM (original p)) change
  String.mk (joinParts pieces.1 pieces.2)

-- coverage: 7.2.98 | outside_singular | Non-case suffix and following compound member yield tvad or mad for a single referent only.
theorem outside_singular (p : Person) (n : Count) :
    let target := if n = .sg then paired p "tvad" "mad" else String.mk (original p)
    outsideBase p n .suffix = target ∧ outsideBase p n .nextMember = target ∧
      outsideBase p n .isolated = String.mk (original p) := by
  cases p <;> cases n <;> decide

/-! Independent paradigm check against the full forms at
https://www.learnsanskrit.org/guide/nominals/pronouns/ .
Each row is ordered singular, dual, plural, with second person first
inside each pair. No short enclitic forms are tested.
-/

def row (c : Vibhakti) : List (String × String) :=
  [both c .sg, both c .du, both c .pl]

theorem complete_rows :
    row .nom = [("tvam", "aham"), ("yuvām", "āvām"), ("yūyam", "vayam")] ∧
    row .acc = [("tvām", "mām"), ("yuvām", "āvām"), ("yuṣmān", "asmān")] ∧
    row .ins = [("tvayā", "mayā"), ("yuvābhyām", "āvābhyām"), ("yuṣmābhiḥ", "asmābhiḥ")] ∧
    row .dat = [("tubhyam", "mahyam"), ("yuvābhyām", "āvābhyām"), ("yuṣmabhyam", "asmabhyam")] ∧
    row .abl = [("tvat", "mat"), ("yuvābhyām", "āvābhyām"), ("yuṣmat", "asmat")] ∧
    row .gen = [("tava", "mama"), ("yuvayoḥ", "āvayoḥ"), ("yuṣmākam", "asmākam")] ∧
    row .loc = [("tvayi", "mayi"), ("yuvayoḥ", "āvayoḥ"), ("yuṣmāsu", "asmāsu")] := by
  repeat' first | apply And.intro | decide

theorem dual_syncretism (p : Person) :
    decline .ordinary p .nom .du = decline .ordinary p .acc .du ∧
    decline .ordinary p .nom .du ≠ decline .vedic p .nom .du ∧
    decline .vedic p .nom .du = paired p "yuvam" "āvam" ∧
    decline .ordinary p .gen .du = decline .ordinary p .loc .du ∧
    decline .ordinary p .ins .du = decline .ordinary p .dat .du ∧
    decline .ordinary p .dat .du = decline .ordinary p .abl .du := by
  cases p <;> decide

end Panini.Batch.B169
