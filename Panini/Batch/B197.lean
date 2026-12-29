import Std

/-!
# Two local retroflexion operations, 8.3.112–119 and 8.4.1–11

The input is already segmented. Each operation returns the possible replacements
at **one** nonfinal dental consonant in connected speech. Lists of length two
express optionality. The other sounds, root identity, affix analysis and senses
are inputs. There is no inference from a raw text, generation of the surrounding
forms, or iteration through the remaining Tripādī.

The notation is SLP1, with z for ṣ, R for ṇ, S for ś, f/F for ṛ/ṝ, M for
anusvāra, and uppercase stop letters for aspirates within each series.

Numbering and readings follow the project's pinned text
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
The main commentary is the Kāśikāvṛtti, chapter 8
https://sa.wikisource.org/wiki/काशिकावृत्तिः/अष्टमोध्यायः
Its sico yaṅi through nivyabhibhyo ... are numbered 8.3.110–117 in that
edition. The code follows the project reading sad **alone** for 8.3.118.
See also https://ashtadhyayi.com/sutraani/8/3/118 and S. C. Vasu on soḍha
https://brijs.github.io/ashtadhyayi-explorer/sutra/8.3.115/
-/

namespace Panini.Batch.B197

/-- Fill the selected slot without changing the surrounding strings. -/
def fill (left right : String) (choices : List Char) : List String :=
  choices.map fun c => left ++ String.singleton c ++ right

/-!
### Prefix-conditioned ṣ and its exceptions

The five prefixes end in i. These are the upasarga environments of the
Kāśikā under sunoti..., sadir aprateḥ, stambheḥ and parinivibhyaḥ...
We restrict the nonaugmented ordinary cases to the relevant root-initial s.
In a reduplicated form the two positions can be queried separately.
For caṅ the Kāśikā limits the prohibition to the prefix source. The s after
the ī of the abhyāsa in the siv and sah examples has an independent source.
The only imperfect (laṅ) modeled here is augmented sad. It supplies the
aṭ of 8.3.119. No application to unaugmented injunctives is assumed.
-/

inductive Preverb where
  | pari | prati | ni | vi | abhi
  deriving DecidableEq, Repr

inductive Root where
  | sic | sedh | stambh | siv | sah | su | sad
  deriving DecidableEq, Repr

inductive Form where
  | ordinary | yaN | kta | tumun | tavya | caN | sya | san | liT | laN
  deriving DecidableEq, Repr

/-- The post-reduplication position records the final sound of the abhyāsa. -/
inductive Position where
  | initial
  | afterCopy (last : Char)
  deriving DecidableEq, Repr

def fromPreverb (p : Preverb) : Root → Bool
  | .sad => p != .prati
  | .siv | .sah => [Preverb.pari, .ni, .vi].contains p
  | _ => true

/-- The selected kta, tumun and tavya realizations of sah have the soḍh allomorph.
The two lexicalized stabdha cases are specified at the kta stage. -/
def barsPreverb (p : Preverb) (pos : Position) (motion : Bool) : Root → Form → Bool
  | .sic, .yaN => true
  | .sedh, _ => motion
  | .stambh, .kta => p == .prati || p == .ni
  | .sah, .kta | .sah, .tumun | .sah, .tavya => true
  | .stambh, .caN | .siv, .caN | .sah, .caN => true
  | .su, .sya | .su, .san => true
  | .sad, .liT => pos != .initial
  | _, _ => false

def sChoices (p : Preverb) (root : Root) (form : Form)
    (pos : Position := .initial) (motion : Bool := false)
    (vedic : Bool := false) : List Char :=
  let independent := form == .caN && (root == .siv || root == .sah) &&
    pos == .afterCopy 'I'
  let byPrefix := fromPreverb p root && !barsPreverb p pos motion root form
  if independent then ['z']
  else if !byPrefix then ['s']
  else if vedic && form == .laN && [Preverb.ni, .vi, .abhi].contains p
    then ['s', 'z']
  else ['z']

-- coverage: 8.3.112 | intensiveSic | Prefix-triggered sic contrasts in yaṅ and san at the root after reduplication
theorem intensiveSic (p : Preverb) :
    sChoices p .sic .yaN (.afterCopy 'e') = ['s'] ∧
    sChoices p .sic .san (.afterCopy 'i') = ['z'] := by
  cases p <;> decide

-- coverage: 8.3.113 | sedhContrast | Ordinary prefixed sedh with motion and non-motion readings
theorem sedhContrast (p : Preverb) :
    sChoices p .sedh .ordinary .initial true = ['s'] ∧
    sChoices p .sedh .ordinary .initial false = ['z'] := by
  cases p <;> decide

-- coverage: 8.3.114 | stabdhaRestriction | Only prati and ni among five preverbs block stambh in kta
theorem stabdhaRestriction (p : Preverb) :
    (sChoices p .stambh .kta = ['s'] ↔ p = .prati ∨ p = .ni) ∧
    sChoices p .stambh .ordinary = ['z'] := by
  cases p <;> decide

-- coverage: 8.3.115 | sodhaContrast | Three soḍh formations of sah with pari contrasted with ordinary pari-sah
theorem sodhaContrast :
    fill "pari" "oQaH" (sChoices .pari .sah .kta) = ["parisoQaH"] ∧
    fill "pari" "oQum" (sChoices .pari .sah .tumun) = ["parisoQum"] ∧
    fill "pari" "oQavyam" (sChoices .pari .sah .tavya) = ["parisoQavyam"] ∧
    fill "pari" "ahate" (sChoices .pari .sah .ordinary) = ["parizahate"] := by decide

-- coverage: 8.3.116 | cangSources | In caṅ the prefix is blocked for stambh, siv and sah but ī of the copy can still trigger ṣ
theorem cangSources (p : Preverb) :
    sChoices p .stambh .caN (.afterCopy 'a') = ['s'] ∧
    sChoices p .siv .caN .initial = ['s'] ∧
    sChoices p .sah .caN .initial = ['s'] ∧
    sChoices p .siv .caN (.afterCopy 'I') = ['z'] ∧
    sChoices p .sah .caN (.afterCopy 'I') = ['z'] := by
  cases p <;> decide

-- coverage: 8.3.117 | sunotiContrast | Root s of sunoti under sya and san compared with ordinary prefix licensing
theorem sunotiContrast (p : Preverb) :
    sChoices p .su .sya = ['s'] ∧
    sChoices p .su .san (.afterCopy 'u') = ['s'] ∧
    sChoices p .su .ordinary = ['z'] := by
  cases p <;> decide

/-- Build the perfect example by filling the two s slots separately. -/
def perfectSad (p : Preverb) (before : String) : List String :=
  (sChoices p .sad .liT).flatMap fun c =>
    fill (before ++ String.singleton c ++ "a") "Ada" (sChoices p .sad .liT (.afterCopy 'a'))

-- coverage: 8.3.118 | perfectSadContrast | Both s positions in prefixed perfect sad with the prefix restriction on prati
theorem perfectSadContrast :
    perfectSad .abhi "aBi" = ["aBizasAda"] ∧
    perfectSad .pari "pari" = ["parizasAda"] ∧
    perfectSad .ni "ni" = ["nizasAda"] ∧
    perfectSad .vi "vi" = ["vizasAda"] ∧
    perfectSad .prati "prati" = ["pratisasAda"] := by decide

-- coverage: 8.3.119 | vedicAugment | Exactly three preverbs allow both s and ṣ in augmented Vedic laṅ of sad
theorem vedicAugment (p : Preverb) (v : Bool) :
    (sChoices p .sad .laN .initial false v = ['s', 'z'] ↔
      v = true ∧ (p = .ni ∨ p = .vi ∨ p = .abhi)) ∧
    sChoices p .sad .ordinary .initial false v ≠ ['s', 'z'] := by
  cases p <;> cases v <;> decide

theorem imperfectWitness :
    fill "nya" "Idat" (sChoices .ni .sad .laN .initial false true) =
      ["nyasIdat", "nyazIdat"] ∧
    fill "nya" "Idat" (sChoices .ni .sad .laN) = ["nyazIdat"] := by decide

/-!
### The left context of n

The target is inside the selected pada. For separate padas the left input
begins anew. A space in an example is also an opaque boundary. We include
the Kāśikā extension to ṛ and ṝ and its treatment of num by the actually
audible anusvāra. Long ā includes āṅ by its sound only. We do not settle
its interaction with later restrictions on intervening padas. For the aṭ,
ku and pu classes see also
https://www.learnsanskrit.org/vyakarana/sounds/satva-and-natva/

The Boolean parameter on scan can additionally exclude g in the intervening
sequence for one reading of agaḥ. See https://ashtadhyayi.com/sutraani/rp1502
-/

def vowel (c : Char) : Bool := "aAiIuUfFxXeEoO".toList.contains c

def trigger (c : Char) : Bool := "rzfF".toList.contains c

def transparent (excludeG : Bool) (c : Char) : Bool :=
  (vowel c || "hyvrkKgGNpPbBmM".toList.contains c) && !(excludeG && c == 'g')

/-- Read the sounds before n nearest first. -/
def scan (excludeG : Bool) : List Char → Bool
  | [] => false
  | x :: xs => trigger x || (transparent excludeG x && scan excludeG xs)

/-- Every success supplies an actual trigger. Conversely, any such witness
suffices, with no length bound on the mixed intervening classes. -/
theorem scan_iff (cross : Bool) (xs : List Char) :
    scan cross xs = true ↔ ∃ gap c more, xs = gap ++ c :: more ∧
      gap.all (transparent cross) = true ∧ trigger c = true := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    simp only [scan, Bool.or_eq_true, Bool.and_eq_true, ih]
    constructor
    · rintro (h | ⟨hx, gap, c, more, he, hg, ht⟩)
      · exact ⟨[], x, xs, rfl, rfl, h⟩
      · exact ⟨x :: gap, c, more, congrArg (List.cons x) he, by simp [hx, hg], ht⟩
    · rintro ⟨gap, c, more, he, hg, ht⟩
      cases gap with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at he
        exact Or.inl (he.1.symm ▸ ht)
      | cons b rest =>
        simp only [List.cons_append, List.cons.injEq] at he
        simp only [List.all_cons, Bool.and_eq_true] at hg
        exact Or.inr ⟨he.1.symm ▸ hg.1, rest, c, more, he.2, hg.2, ht⟩

/-- A dental n at the selected position inside a single pada. -/
def inPada (left : List Char) : Char :=
  if scan false left.reverse then 'R' else 'n'

-- coverage: 8.4.1 | adjacent | Immediate r or ṣ yields ṇ in a single pada and a word boundary resets this test
theorem adjacent (left : List Char) :
    inPada (left ++ ['r']) = 'R' ∧ inPada (left ++ ['z']) = 'R' ∧
    inPada (left ++ [' ']) = 'n' := by
  have hr : trigger 'r' = true := by decide
  have hz : trigger 'z' = true := by decide
  have hb : trigger ' ' = false := by decide
  have ho : transparent false ' ' = false := by decide
  simp [inPada, scan, hr, hz, hb, ho]

-- coverage: 8.4.2 | interveners | An arbitrary mixture of the transparent sounds preserves a preceding trigger inside one pada
theorem interveners (left gap : List Char) (c : Char)
    (ht : trigger c = true) (hg : gap.all (transparent false) = true) :
    inPada (left ++ c :: gap) = 'R' := by
  have h : scan false (left ++ c :: gap).reverse = true := by
    apply (scan_iff false _).mpr
    exact ⟨gap.reverse, c, left.reverse, by simp, by simpa using hg, ht⟩
  exact if_pos h

/-- An opaque non-trigger discards all earlier context, even if the suffix
contains a fresh trigger of its own. -/
theorem resetAt (left right : List Char) (b : Char)
    (ht : trigger b = false) (ho : transparent false b = false) :
    inPada (left ++ b :: right) = inPada right := by
  have discard (xs : List Char) : scan false (xs ++ b :: left.reverse) = scan false xs := by
    induction xs with
    | nil => simp [scan, ht, ho]
    | cons a ys ih => simp only [List.cons_append, scan, ih]
  simp [inPada, discard]

theorem internalExamples :
    inPada "kuz".toList = 'R' ∧ inPada "rAme".toList = 'R' ∧
    inPada "garge".toList = 'R' ∧ inPada "darpe".toList = 'R' ∧
    inPada "bfMha".toList = 'R' ∧ inPada "prenva".toList = 'n' ∧
    inPada "rala".toList = 'n' ∧ inPada "agnir ".toList = 'n' := by decide

/-!
### Compounds

We distinguish the trigger inside a first member from the sounds in the
second before the target. For agaḥ we use the final-g interpretation in
the Bālamanoramā on 8.4.4, so puragā is available. The alternative
intervening-g test can be compared at the ordinary name rule.
https://www.sanskritdictionary.com/panini/8-4-4
https://ashtadhyayi.com/vasu_english/33

The six lexical spellings in 8.4.4 follow Vasu, including agre under the
name construction. No alternate use of agre is classified. The plant
option is limited to non-names. We count syllables by vowels and exclude
only the two cited irikādi examples. See the Nyāsa on 8.4.6
https://sanskritdocuments.org/~sanskrit/learning_tools/sarvanisutrani/8.4.6.htm

For 8.4.7 the first member is supplied before vowel coalescence, with
ahna as the selected second stem. For 8.4.11 the caller supplies the
source of the n and, for stem n, the part of the stem still to its right.
This last branch is restricted to inputs free of the yuvādi exceptions
and to second members outside 8.4.12–13. Examples use vāpin and vāpa.
-/

inductive GScope where
  | finalG | interveningG
  deriving DecidableEq, Repr

/-- Link a trigger in the first member to the selected n in the second.
The second member cannot supply the cross-boundary trigger itself. -/
def link (first beforeN : String) (g : GScope := .finalG) : Bool :=
  let exclude := g == .interveningG
  first.toList.getLast? != some 'g' &&
    scan exclude first.toList.reverse && beforeN.toList.all (transparent exclude)

inductive Plant where
  | herb | tree | other
  deriving DecidableEq, Repr

inductive VehicleRole where
  | cargo | owner
  deriving DecidableEq, Repr

inductive PanaReading where
  | region | action | instrument | other
  deriving DecidableEq, Repr

inductive Origin where
  | stem (remaining : String)
  | num | caseEnding
  deriving DecidableEq, Repr

inductive Head where
  | general (beforeN : String) (name : Bool)
  | vana (name : Bool) (plant : Plant)
  | ahna
  | vahana (role : VehicleRole)
  | pana (reading : PanaReading)
  | nominal (beforeN : String) (origin : Origin)
  deriving DecidableEq, Repr

def Head.before : Head → String
  | .general b _ | .nominal b _ => b
  | .vana .. => "va"
  | .ahna => "ah"
  | .vahana _ => "vAha"
  | .pana _ => "pA"

def vanaOptions (first : String) (name : Bool) (plant : Plant) : List Char :=
  let named := ["puragA", "miSrakA", "siDrakA", "SArikA", "kowarA", "agre"]
  let unrestricted := ["pra", "nir", "antar", "Sara", "ikzu", "plakza",
    "Amra", "kArzya", "Kadira", "pIyUkzA"]
  let syllables := (first.toList.filter vowel).length
  if unrestricted.contains first || (name && named.contains first) then ['R']
  else if !name && plant != .other && (syllables == 2 || syllables == 3) &&
    !["irikA", "mirikA"].contains first then ['n', 'R']
  else ['n']

def localOptions (first : String) : Head → List Char
  | .general _ name => if name then ['R'] else ['n']
  | .vana name plant => vanaOptions first name plant
  | .ahna => if first.toList.getLast? == some 'a' then ['R'] else ['n']
  | .vahana role => if role == .cargo then ['R'] else ['n']
  | .pana .region => ['R']
  | .pana .action | .pana .instrument => ['n', 'R']
  | .pana .other => ['n']
  | .nominal _ (.stem rest) => if rest.isEmpty then ['n', 'R'] else ['n']
  | .nominal _ .num | .nominal _ .caseEnding => ['n', 'R']

/-- All nine cross-member tests share the phonological filter. -/
def compound (first : String) (second : Head) (g : GScope := .finalG) : List Char :=
  if link first second.before g then localOptions first second else ['n']

theorem compoundNeedsTrigger (first : String) (second : Head) (g : GScope)
    (h : scan (g == .interveningG) first.toList.reverse = false) :
    compound first second g = ['n'] := by
  simp only [compound, link, h, Bool.and_false, Bool.false_and]
  rfl

-- coverage: 8.4.3 | ordinaryNames | Both readings of agaḥ distinguish śūrpaṇakhā and ṛgayanam with name and non-name controls
theorem ordinaryNames (g : GScope) :
    fill "SUrpa" "aKA" (compound "SUrpa" (.general "" true) g) = ["SUrpaRaKA"] ∧
    compound "SUrpa" (.general "" false) g = ['n'] ∧
    compound "carma" (.general "" false) g = ['n'] ∧
    compound "fg" (.general "aya" true) g = ['n'] ∧
    compound "rAma" (.general "ya" true) g = ['R'] := by
  cases g <;> decide

theorem twoReadings :
    link "puragA" "va" .finalG = true ∧ link "puragA" "va" .interveningG = false ∧
    link "ku" "ra" .finalG = false := by decide

-- coverage: 8.4.4 | namedVana | The six named vana compounds and the restrictive force against kubera and asipatra
theorem namedVana :
    (["puragA", "miSrakA", "siDrakA", "SArikA", "kowarA", "agre"].all
      fun x => compound x (.vana true .other) == ['R']) = true ∧
    compound "kubera" (.vana true .other) = ['n'] ∧
    compound "asipatra" (.vana true .other) = ['n'] ∧
    compound "puragA" (.vana false .other) = ['n'] := by decide

-- coverage: 8.4.5 | unrestrictedVana | Ten first members require ṇ in vana across the name distinction
theorem unrestrictedVana (name : Bool) :
    (["pra", "nir", "antar", "Sara", "ikzu", "plakza", "Amra", "kArzya",
        "Kadira", "pIyUkzA"].all fun x => compound x (.vana name .other) == ['R']) = true ∧
    compound "Amra" (.vana name .tree) = ['R'] := by
  cases name <;> decide

-- coverage: 8.4.6 | botanicalVana | Restricted herb and tree option with syllable, proper-name and irikā controls
theorem botanicalVana :
    fill "dUrvAva" "am" (compound "dUrvA" (.vana false .herb)) =
      ["dUrvAvanam", "dUrvAvaRam"] ∧
    compound "SirIza" (.vana false .tree) = ['n', 'R'] ∧
    compound "badarI" (.vana false .tree) = ['n', 'R'] ∧
    compound "dUrvA" (.vana true .herb) = ['n'] ∧
    compound "devadAru" (.vana false .tree) = ['n'] ∧
    compound "irikA" (.vana false .herb) = ['n'] := by decide

-- coverage: 8.4.7 | dayContrast | Ahna after a short-a stem with an accessible trigger versus nir and dur
theorem dayContrast :
    fill "pUrvAh" "aH" (compound "pUrva" .ahna) = ["pUrvAhRaH"] ∧
    compound "apara" .ahna = ['R'] ∧ compound "nir" .ahna = ['n'] ∧
    compound "dur" .ahna = ['n'] ∧ compound "tata" .ahna = ['n'] := by decide

-- coverage: 8.4.8 | vehicleContrast | Vāhana with the carried good contrasted with its owner under the same phonological filter
theorem vehicleContrast (first : String) :
    (compound first (.vahana .cargo) = ['R'] ↔ link first "vAha" = true) ∧
    compound first (.vahana .owner) = ['n'] := by
  simp only [compound, Head.before]
  by_cases h : link first "vAha" = true <;> simp [h, localOptions]

theorem vehicleExamples :
    compound "ikzu" (.vahana .cargo) = ['R'] ∧
    compound "darBa" (.vahana .cargo) = ['R'] ∧
    compound "dAkzi" (.vahana .owner) = ['n'] := by decide

-- coverage: 8.4.9 | regionalDrink | Regional pāna requires ṇ under a live link while a simple nonregional object does not
theorem regionalDrink (first : String) :
    (compound first (.pana .region) = ['R'] ↔ link first "pA" = true) ∧
    compound first (.pana .other) = ['n'] := by
  simp only [compound, Head.before]
  by_cases h : link first "pA" = true <;> simp [h, localOptions]

-- coverage: 8.4.10 | optionalDrink | Under a live link pāna admits both nasals exactly on the action and instrument readings
theorem optionalDrink (first : String) (reading : PanaReading) :
    compound first (.pana reading) = ['n', 'R'] ↔
      link first "pA" = true ∧ (reading = .action ∨ reading = .instrument) := by
  simp only [compound, Head.before]
  by_cases h : link first "pA" = true <;> cases reading <;> simp [h, localOptions]

theorem drinkExamples :
    fill "kzIrapA" "am" (compound "kzIra" (.pana .action)) =
      ["kzIrapAnam", "kzIrapARam"] ∧
    compound "kzIra" (.pana .region) = ['R'] ∧
    compound "surA" (.pana .instrument) = ['n', 'R'] ∧
    compound "dAkzi" (.pana .other) = ['n'] := by decide

-- coverage: 8.4.11 | nominalN | Three n origins in vāpin and vāpa after māṣa with a stem-internal negative control
theorem nominalN :
    fill "mAzavApi" "O" (compound "mAza" (.nominal "vApi" (.stem ""))) =
      ["mAzavApinO", "mAzavApiRO"] ∧
    fill "mAzavApA" "i" (compound "mAza" (.nominal "vApA" .num)) =
      ["mAzavApAni", "mAzavApARi"] ∧
    fill "mAzavApe" "a" (compound "mAza" (.nominal "vApe" .caseEnding)) =
      ["mAzavApena", "mAzavApeRa"] ∧
    compound "mAza" (.nominal "vApi" (.stem "a")) = ['n'] := by decide

end Panini.Batch.B197
