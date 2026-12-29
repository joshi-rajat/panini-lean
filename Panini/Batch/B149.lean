import Std

/-!
# First-member substitutions and vowel length in 6.3.99–118

The numbered text is from rows 2961–2980 of
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt .
The commentary used throughout is the Kāśikā with Nyāsa on the corresponding
sūtra, at https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/
(files 6.3.99.htm through 6.3.118.htm). More specific links accompany the models.

Inputs are already segmented and analysed, with normalized IAST spellings.
The rules here neither license the underlying compounds and affixes nor infer
semantic roles from text. A list gives the alternatives at one derivational
step. The order is immaterial. Only the small sound changes explicitly used
in the examples are implemented, without accents or general inflection.
-/

namespace Panini.Batch.B149

def isVowel (c : Char) : Bool :=
  "aāiīuūṛṝḷeo".toList.contains c

def startsVowel (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: _ => isVowel c

/-- A small join for the examples. Handles a/ā before a/u, i before a
and the voicing of final t before a vowel, r or v. Other edges concatenate.
Only used where there is no other required change at the boundary. -/
def joinEdge (left right : String) : String :=
  match left.toList.reverse, right.toList with
  | c :: cs, v :: vs =>
    let pre := String.mk cs.reverse
    let post := String.mk vs
    if c ∈ ['a', 'ā'] ∧ v = 'a' then pre ++ "ā" ++ post
    else if c ∈ ['a', 'ā'] ∧ v = 'u' then pre ++ "o" ++ post
    else if c = 'i' ∧ v = 'a' then pre ++ "y" ++ right
    else if c = 't' ∧ (isVowel v ∨ v ∈ ['r', 'v']) then pre ++ "d" ++ right
    else left ++ right
  | _, _ => left ++ right

/-!
## Anya and the augment duk

Following the qualification in the Kāśikā on 6.3.99, kāraka and the affix
cha escape the case exclusion. The other seven members use the commentary's
lexical forms. For artha we retain the case restriction in the pinned
anuvṛtti, with the dative compound as the positive example.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.99.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.100.htm
-/

inductive Role where
  | genitive | instrumental | dative | other
  deriving DecidableEq

def ordinaryDuk : List String :=
  ["āśis", "āśā", "āsthā", "āsthita", "utsuka", "ūti", "rāga"]

/-- The remaining segment of duk is d, attached to the first member.
"cha" represents the affix alone. No subsequent devoicing is applied here. -/
def duk (left : String) (role : Role) (right : String) : List String :=
  if left ≠ "anya" then [left]
  else if right ∈ ["kāraka", "cha"] then [left ++ "d"]
  else if role ∈ [.genitive, .instrumental] then [left]
  else if right = "artha" then [left ++ "d", left]
  else if right ∈ ordinaryDuk then [left ++ "d"]
  else [left]

-- coverage: 6.3.99 | dukCaseBarrier | With anya in genitive or instrumental only kāraka and cha receive duk under the commentary qualification
theorem dukCaseBarrier (r : Role) (y : String)
    (h : r = .genitive ∨ r = .instrumental) :
    "anyad" ∈ duk "anya" r y ↔ y = "kāraka" ∨ y = "cha" := by
  have hne : "anyad" ≠ "anya" := by decide
  have happ : "anya" ++ "d" = "anyad" := rfl
  simp [duk, h, hne, happ]
  split <;> simp_all

theorem sevenFollowers :
    ordinaryDuk.map (duk "anya" .other) = List.replicate 7 ["anyad"] ∧
    duk "anya" .instrumental "āsthita" = ["anya"] ∧
    duk "anya" .genitive "āśis" = ["anya"] ∧
    duk "anya" .other "pada" = ["anya"] ∧
    duk "eka" .other "āśā" = ["eka"] := by decide

-- coverage: 6.3.100 | arthaAlternatives | Dative anya before artha gives two stems after the a plus a join
theorem arthaAlternatives :
    (duk "anya" .dative "artha").map (fun x => joinEdge x "artha") =
      ["anyadartha", "anyārtha"] ∧
    duk "anya" .dative "āśā" = ["anyad"] := by decide

/-!
## The interlocking ku rules

The default 6.3.101 is tested independently for compound type. The combined
function is restricted to tatpuruṣas, omitting the vārttika on tri and the
alternative bahuvrīhi analysis of akṣa. As in the Vṛtti on 6.3.106, īṣad
retains obligatory kā before puruṣa. For uṣṇa and Vedic pathin we use the
three alternatives in the Vṛtti. No mixed semantic readings are modelled.

https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.101.htm
https://www.premabase.com/siddhanta-kaumudi/p25/textbook/index.html (SK 1027–1033)
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.106.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.107.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.108.htm
-/

inductive Sense where
  | disparaging | slight | grassSpecies
  deriving DecidableEq

def defaultKu (tatpurusa : Bool) (y : String) : String :=
  if tatpurusa && startsVowel y then "kat" else "ku"

/-- Input ku in a tatpuruṣa. The last alternative for uṣṇa comes
from the ordinary vowel rule, whereas that for Vedic pathin is ku. -/
def ku (vedic : Bool) (sense : Sense) (y : String) : List String :=
  if y = "uṣṇa" ∨ (vedic ∧ y = "pathin") then ["kava", "kā", defaultKu true y]
  else if sense = .slight ∨ y ∈ ["pathin", "akṣa"] then ["kā"]
  else if y = "puruṣa" then ["kā", "ku"]
  else if y ∈ ["ratha", "vada"] ∨ (y = "tṛṇa" ∧ sense = .grassSpecies) then ["kat"]
  else [defaultKu true y]

def kuStems (s : Sense) (y : String) : List String :=
  (ku false s y).map (fun x => joinEdge x y)

-- coverage: 6.3.101 | defaultKat | The basic ku substitution requires both a tatpuruṣa and a vowel onset before later exceptions
theorem defaultKat (t : Bool) (y : String) :
    defaultKu t y = "kat" ↔ t = true ∧ startsVowel y = true := by
  have ne : "ku" ≠ "kat" := by decide
  unfold defaultKu
  split <;> simp_all

theorem ordinaryKu (v : Bool) (y : String)
    (h : y ∉ ["uṣṇa", "pathin", "akṣa", "puruṣa", "ratha", "vada"]) :
    ku v .disparaging y = [defaultKu true y] := by
  simp at h
  obtain ⟨hu, hp, ha, hpu, hr, hv⟩ := h
  simp [ku, hu, hp, ha, hpu, hr, hv]

theorem katVowelExamples :
    kuStems .disparaging "anna" = ["kadanna"] ∧
    defaultKu false "uṣṭra" = "ku" ∧ ku false .disparaging "jala" = ["ku"] := by decide

-- coverage: 6.3.102 | voicedKat | Ratha and vada trigger kat despite consonantal onset with voicing at the junction
theorem voicedKat :
    defaultKu true "ratha" = "ku" ∧ defaultKu true "vada" = "ku" ∧
    kuStems .disparaging "ratha" = ["kadratha"] ∧
    kuStems .disparaging "vada" = ["kadvada"] := by decide

-- coverage: 6.3.103 | speciesContrast | Tṛṇa distinguishes the grass species from a disparaging description
theorem speciesContrast :
    kuStems .grassSpecies "tṛṇa" = ["kattṛṇa"] ∧
    kuStems .disparaging "tṛṇa" = ["kutṛṇa"] := by decide

-- coverage: 6.3.104 | pathinAndAksa | In ordinary disparaging compounds kā applies to pathin and overrides vowel-triggered kat before akṣa
theorem pathinAndAksa :
    ku false .disparaging "pathin" = ["kā"] ∧
    defaultKu true "akṣa" = "kat" ∧ kuStems .disparaging "akṣa" = ["kākṣa"] := by decide

-- coverage: 6.3.105 | slightWins | In ordinary tatpuruṣas with the slight sense kā wins even at vowel onset except for the special uṣṇa branch
theorem slightWins (y : String) (h : y ≠ "uṣṇa") :
    ku false .slight y = ["kā"] := by simp [ku, h]

theorem slightWitness :
    kuStems .slight "amla" = ["kāmla"] ∧
    kuStems .slight "jala" = ["kājala"] := by decide

-- coverage: 6.3.106 | purusaReading | Puruṣa permits retention of ku in the disparaging sense only among the two tested senses
theorem purusaReading :
    kuStems .disparaging "puruṣa" = ["kāpuruṣa", "kupuruṣa"] ∧
    kuStems .slight "puruṣa" = ["kāpuruṣa"] := by decide

-- coverage: 6.3.107 | threeWarmStems | The three uṣṇa stems combine kava and kā options with kat from the vowel default
theorem threeWarmStems :
    kuStems .slight "uṣṇa" = ["kavoṣṇa", "koṣṇa", "kaduṣṇa"] := by decide

-- coverage: 6.3.108 | vedicRoad | Vedic pathin with ku permits kava and retention in addition to the ordinary kā before compound-final morphology
theorem vedicRoad :
    ku true .disparaging "pathin" = ["kava", "kā", "ku"] ∧
    ku false .disparaging "pathin" = ["kā"] := by decide

/-- No combination of the standard kat, kā and retention rules can
produce the third allomorph outside the pair of special environments. -/
theorem kavaDomain (v : Bool) (sense : Sense) (y : String) :
    "kava" ∈ ku v sense y ↔ y = "uṣṇa" ∨ (v ∧ y = "pathin") := by
  have hku : "kava" ≠ "ku" := by decide
  have hka : "kava" ≠ "kā" := by decide
  have hkat : "kava" ≠ "kat" := by decide
  have hd : "kava" ≠ defaultKu true y := by
    unfold defaultKu
    split <;> decide
  unfold ku
  split
  · simp_all
  · split
    · simp_all
    · split
      · simp_all
      · split <;> simp_all

/-!
## Two special compound patterns

6.3.109 sanctions received forms. The local lexicon licenses deletion
of the final t in just the two pṛṣat examples in the Kāśikā. Failure
means no special derivation here, without judging the full compound.

For 6.3.110 the input is the ahna compound stem immediately before the
ending. The numeral sample is dvi and tri. For the locative display only,
the ahan branch also allows a-loss before i (6.4.136, as in the Nyāsa)
and the usual ahna branch has e. Later ṇatva is outside this step.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.109.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.110.htm
-/

def receivedCompound (x y : String) : Option String :=
  if x = "pṛṣat" ∧ y ∈ ["udara", "udvāna"] then
    some (joinEdge (String.mk x.toList.dropLast) y)
  else none

-- coverage: 6.3.109 | receivedDeletion | Lexically restricted t loss and a plus u coalescence for two pṛṣat compounds
theorem receivedDeletion :
    receivedCompound "pṛṣat" "udara" = some "pṛṣodara" ∧
    receivedCompound "pṛṣat" "udvāna" = some "pṛṣodvāna" ∧
    receivedCompound "pṛṣat" "udaka" = none ∧
    receivedCompound "sat" "udara" = none := by decide

theorem receivedDomain (x y : String) :
    (receivedCompound x y).isSome ↔ x = "pṛṣat" ∧ (y = "udara" ∨ y = "udvāna") := by
  unfold receivedCompound
  split <;> simp_all

def dayStems (x ending : String) : List String :=
  if ending = "ṅi" ∧ x ∈ ["dvi", "tri", "vi", "sāya"] then ["ahan", "ahna"]
  else ["ahna"]

/-- Sandhi and locative realization in the two branches of dayStems. -/
def dayLocative (x : String) : List String :=
  (dayStems x "ṅi").flatMap fun stem =>
    match stem.toList.reverse with
    | 'n' :: 'a' :: cs => [joinEdge x (String.mk cs.reverse ++ "ni"), joinEdge x (stem ++ "i")]
    | 'a' :: cs => [joinEdge x (String.mk cs.reverse ++ "e")]
    | _ => []

-- coverage: 6.3.110 | dayAlternation | In the sample dvi tri vi sāya the ahan option beside ahna requires the locative singular ending
theorem dayAlternation (x e : String) :
    dayStems x e = ["ahan", "ahna"] ↔ e = "ṅi" ∧ x ∈ ["dvi", "tri", "vi", "sāya"] := by
  unfold dayStems
  split <;> simp_all

theorem dayForms :
    dayLocative "dvi" = ["dvyahni", "dvyahani", "dvyahne"] ∧
    dayLocative "tri" = ["tryahni", "tryahani", "tryahne"] ∧
    dayLocative "vi" = ["vyahni", "vyahani", "vyahne"] ∧
    dayLocative "sāya" = ["sāyāhni", "sāyāhani", "sāyāhne"] ∧
    dayStems "pūrva" "ṅi" = ["ahna"] ∧ dayStems "dvi" "su" = ["ahna"] := by decide

/-!
## Following the loss of ḍh or r

The input is a local window after any earlier changes to the consonants.
The two central strings are single sounds (so ḍh is one sound). We model
the doubled consonant cases of 8.3.13–14 cited by the Nyāsa, preserving
the second consonant. 6.3.112 takes precedence for a/ā of sah and vah
before surviving ḍh. 6.3.113 suppresses that o for the three cited Vedic
sah forms, so the ordinary lengthening applies again. The endings are
given in their post-consonantal shapes, without deriving their morphology.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.111.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.112.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.113.htm
-/

def onFinal (f : Char → Char) (x : String) : String :=
  match x.toList.reverse with
  | [] => x
  | c :: cs => String.mk (f c :: cs).reverse

def longAn : Char → Char
  | 'a' => 'ā'
  | 'i' => 'ī'
  | 'u' => 'ū'
  | c => c

def oGrade (v : Char) : Char :=
  if v ∈ ['a', 'ā'] then 'o' else longAn v

def lossGrade (vedic : Bool) (root survivor tail : String) : Char → Char :=
  if survivor = "ḍh" ∧ root ∈ ["sah", "vah"] ∧
      ¬ (vedic ∧ root = "sah" ∧ tail ∈ ["yai", "vā", "ā"]) then oGrade
  else longAn

def resolvePair (vedic : Bool) (root left x y tail : String) : String :=
  if x = y ∧ x ∈ ["ḍh", "r"] then
    onFinal (lossGrade vedic root y tail) left ++ y ++ tail
  else left ++ x ++ y ++ tail

theorem distinctSounds (v : Bool) (rt l x y t : String) (h : x ≠ y) :
    resolvePair v rt l x y t = l ++ x ++ y ++ t := by simp [resolvePair, h]

-- coverage: 6.3.111 | compensatoryLength | Matching r or ḍh gives a single survivor with preceding a i u lengthened outside sah and vah
theorem compensatoryLength (v : Bool) (rt l x t : String)
    (hr : rt ∉ ["sah", "vah"]) (hx : x ∈ ["ḍh", "r"]) :
    resolvePair v rt l x x t = onFinal longAn l ++ x ++ t := by
  simp only [resolvePair, lossGrade, hx, hr, and_true, and_false, false_and, if_false, if_true]

theorem lengthExamples :
    resolvePair false "lih" "li" "ḍh" "ḍh" "am" = "līḍham" ∧
    resolvePair false "muh" "mu" "ḍh" "ḍh" "aḥ" = "mūḍhaḥ" ∧
    resolvePair false "tṛh" "ātṛ" "ḍh" "ḍh" "am" = "ātṛḍham" ∧
    resolvePair false "agni" "agni" "r" "r" "athaḥ" = "agnīrathaḥ" ∧
    resolvePair false "punar" "puna" "r" "r" "aktaṃ" = "punāraktaṃ" := by decide

-- coverage: 6.3.112 | ordinaryO | In non-Vedic sah and vah after loss of ḍh the o grade selects a or ā while u retains ordinary lengthening
theorem ordinaryO (rt l t : String) (h : rt = "sah" ∨ rt = "vah") :
    resolvePair false rt l "ḍh" "ḍh" t = onFinal oGrade l ++ "ḍh" ++ t := by
  rcases h with rfl | rfl <;> simp [resolvePair, lossGrade]

theorem oExamples :
    resolvePair false "sah" "sa" "ḍh" "ḍh" "um" = "soḍhum" ∧
    resolvePair false "vah" "va" "ḍh" "ḍh" "um" = "voḍhum" ∧
    resolvePair false "vah" "udavā" "ḍh" "ḍh" "ām" = "udavoḍhām" ∧
    resolvePair false "vah" "u" "ḍh" "ḍh" "aḥ" = "ūḍhaḥ" := by decide

-- coverage: 6.3.113 | vedicSah | Three Vedic sah forms have ā while ordinary soḍhvā and soḍhā keep o
theorem vedicSah :
    ["yai", "vā", "ā"].map (resolvePair true "sah" "sa" "ḍh" "ḍh") =
      ["sāḍhyai", "sāḍhvā", "sāḍhā"] ∧
    ["vā", "ā"].map (resolvePair false "sah" "sa" "ḍh" "ḍh") = ["soḍhvā", "soḍhā"] ∧
    resolvePair true "vah" "va" "ḍh" "ḍh" "ā" = "voḍhā" := by decide

/-!
## Final-vowel lengthening under saṃhitā

This is a shared operation on the left member only, for a/i/u in this
fragment. The right member or derivative is supplied in lexical form.
The Kāśikā gives the Vedic vidma hi example of 6.3.134 to illustrate
the domain of 6.3.114. We include that phrase alone, since the Nyāsa
notes that compound-internal contact is already obligatory.

For 6.3.115 the mark denotes an ownership mark on an animal's ear.
The exceptions are written as compound first members. For 6.3.116
the root identities precede subsequent root and suffix phonology.
6.3.117 uses two representatives per class, avoiding variant readings
of the second class name. For 6.3.118 we restrict attention to
designations, following the inherited saṃjñā in the pinned data. The
valac distinction and the three exclusions follow the Kāśikā.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.114.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.115.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.116.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.117.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.118.htm
-/

inductive Relation where
  | ownershipMark | properName | description

inductive Boundary where
  | compound (y : String) (meaning : Relation)
  | derivative (root affix : String)
  | designationSuffix (affix : String)
  | vedicWords (nextWord : String)

def markExceptions : List String :=
  ["viṣṭa", "aṣṭa", "pañca", "maṇi", "bhinna", "chinna", "chidra", "sruva", "svastika"]

def kvipRoots : List String := ["nah", "vṛt", "vṛṣ", "vyadh", "ruc", "sah", "tan"]

def lengthContext (x : String) : Boundary → Bool
  | .compound y .ownershipMark => decide (y = "karṇa" ∧ x ∉ markExceptions)
  | .compound y .properName =>
    decide ((y = "vana" ∧ x ∈ ["koṭara", "miśraka"]) ∨
            (y = "giri" ∧ x ∈ ["añjana", "lohita"]))
  | .compound _ .description => false
  | .derivative root affix => decide (affix = "kvip" ∧ root ∈ kvipRoots)
  | .designationSuffix affix => decide (affix = "valac" ∧ x ∉ ["utsāha", "bhrātṛ", "pitṛ"])
  | .vedicWords y => decide (x = "vidma" ∧ y = "hi")

def stretch (connected : Bool) (x : String) (b : Boundary) : String :=
  if connected && lengthContext x b then onFinal longAn x else x

/-- In every branch the full prefix is preserved, even when it
contains another short vowel. The change is confined to the final. -/
theorem stretchLocal (cs : List Char) (v : Char) (connected : Bool) (b : Boundary) :
    stretch connected (String.mk (cs ++ [v])) b =
      String.mk (cs ++ [if connected && lengthContext (String.mk (cs ++ [v])) b
                       then longAn v else v]) := by
  unfold stretch
  split <;> simp_all [onFinal]

-- coverage: 6.3.114 | contactRequired | A pause blocks the shared operation for all represented contexts including the Vṛtti's vidma hi contrast
theorem contactRequired :
    (∀ x b, stretch false x b = x) ∧
    stretch true "vidma" (.vedicWords "hi") = "vidmā" ∧
    stretch false "vidma" (.vedicWords "hi") = "vidma" := by
  exact ⟨fun _ _ => rfl, by decide⟩

-- coverage: 6.3.115 | earMarkContrast | Ownership marks before karṇa lengthen with the nine listed exceptions and a descriptive control
theorem earMarkContrast :
    stretch true "dātra" (.compound "karṇa" .ownershipMark) = "dātrā" ∧
    stretch true "aṅgula" (.compound "karṇa" .ownershipMark) = "aṅgulā" ∧
    stretch true "śobhana" (.compound "karṇa" .description) = "śobhana" ∧
    markExceptions.map (fun x => stretch true x (.compound "karṇa" .ownershipMark)) =
      markExceptions := by decide

theorem earMarkOnly (x y : String) (h : y ≠ "karṇa") :
    stretch true x (.compound y .ownershipMark) = x := by
  simp [stretch, lengthContext, h]

-- coverage: 6.3.116 | kvipContrast | For each of the seven roots only kvip triggers the shared a i u lengthening in this derivative branch
theorem kvipContrast (x root affix : String) (h : root ∈ kvipRoots) :
    stretch true x (.derivative root affix) =
      if affix = "kvip" then onFinal longAn x else x := by
  simp [stretch, lengthContext, h]

theorem kvipExamples :
    stretch true "upa" (.derivative "nah" "kvip") = "upā" ∧
    stretch true "ni" (.derivative "vṛt" "kvip") = "nī" ∧
    stretch true "pari" (.derivative "nah" "lyuṭ") = "pari" ∧
    stretch true "upa" (.derivative "gam" "kvip") = "upa" := by decide

-- coverage: 6.3.117 | namePairs | Two sampled stems per name class pair with vana or giri and fail on crossed membership or a descriptive reading
theorem namePairs :
    stretch true "koṭara" (.compound "vana" .properName) = "koṭarā" ∧
    stretch true "miśraka" (.compound "vana" .properName) = "miśrakā" ∧
    stretch true "añjana" (.compound "giri" .properName) = "añjanā" ∧
    stretch true "lohita" (.compound "giri" .properName) = "lohitā" ∧
    stretch true "añjana" (.compound "vana" .properName) = "añjana" ∧
    stretch true "koṭara" (.compound "giri" .properName) = "koṭara" ∧
    stretch true "koṭara" (.compound "vana" .description) = "koṭara" := by decide

-- coverage: 6.3.118 | valaAffix | In designations lengthening before valac distinguishes lexical vala and observes the three commentary exclusions
theorem valaAffix :
    stretch true "āsuti" (.designationSuffix "valac") = "āsutī" ∧
    stretch true "kṛṣi" (.designationSuffix "valac") = "kṛṣī" ∧
    stretch true "danta" (.designationSuffix "valac") = "dantā" ∧
    stretch true "kṛṣi" (.compound "vala" .properName) = "kṛṣi" ∧
    ["utsāha", "bhrātṛ", "pitṛ"].map (fun x => lengthContext x (.designationSuffix "valac")) =
      [false, false, false] := by decide

end Panini.Batch.B149
