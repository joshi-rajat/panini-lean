import Panini.RuleExact
import Panini.Batch.B130
import Panini.Batch.B131
import Panini.Batch.B132
import Panini.Batch.B133

/-!
# Suṭ in named bases, then word accent

Readings follow the Kāśikāvṛtti in the Puṣpā edition on 6.1
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
The lexical rules work on stems, retaining no accidental restrictions
from the gender, number or case of a quotation. Accent rules work on
analyzed vowel positions. This is local licensing before general conflict
resolution or dependent svarita. A rejection denies this particular rule's
contribution. It does not prohibit an expression under a different rule.
-/

namespace Panini.Certified.AccentBases
open Panini.Batch

inductive Register where
  | ordinary | mantra | otherVedic
  deriving DecidableEq

/-! ## Lexical suṭ

Here the orthography is normalized, unaccented IAST. The two pieces
give the supplied boundary inside an uninflected lexical item. For
instance the negative element in agoṣpada belongs to the left piece.
The prescribed spellings include ś or ṣ where appropriate. The separate
mantra rule below concerns any short-vowel-final preceding member.
We test the derivational analysis when it distinguishes a preverb
and dhātu from an otherwise identical nominal junction. -/

inductive Denotation where
  | herbSpecies | fruitsOfSpecies | disparagement
  | continuousAction | singleOccasion
  | cattleFrequent | cattleAbsent | cattleImpossible | measure | footprint
  | subsistence | wonder | transient | waste | wasteSite | chariotPart
  | bird | sage | bamboo | mendicant | city | tree | other
  deriving DecidableEq

inductive History where
  | dvandva | carYat | kirAp | kirKa | kashAc | makeTa | other
  deriving DecidableEq

structure Lex where
  left : String
  right : String
  meaning : Denotation
  result : String
  history : History := .other

def junction (q : Lex) (l r : String) :=
  q.left == l && q.right == r

def insert (q : Lex) (l r : String) (ok : Bool) :=
  junction q l r && ok && q.result == B130.augmented q.left q.right

def At (q : Lex) (l r : String) : Prop := q.left = l ∧ q.right = r

theorem insert_iff (q : Lex) (l r : String) (ok : Bool) :
    insert q l r ok = true ↔ At q l r ∧ ok = true ∧ q.result = B130.augmented l r := by
  simp only [insert, junction, Bool.and_eq_true, beq_iff_eq, At, and_assoc]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,c, by rwa [← a, ← b]⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,c, by rwa [a,b]⟩

def herb (q : Lex) :=
  insert q "ku" "tumburu" ([Denotation.herbSpecies,.fruitsOfSpecies].contains q.meaning)

def Herb (q : Lex) : Prop :=
  At q "ku" "tumburu" ∧
    (q.meaning = .herbSpecies ∨ q.meaning = .fruitsOfSpecies) ∧ q.result = "kustumburu"

-- coverage: 6.1.143 | exactHerb | Insert s in kustumburu for the plant species and its fruits without fixing gender or number.
-- reading: 6.1.143 | exactHerb | Kāśikā and Nyāsa treat the neuter plural as illustrative, excluding disparagement of tumburu fruits. | Normalized lexical pieces and the botanical versus depreciative sense. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.143.htm
theorem exactHerb : RuleExact "6.1.143" herb Herb := by
  refine ⟨?_, ⟨{left := "ku", right := "tumburu", meaning := .fruitsOfSpecies, result := "kustumburu"}, rfl⟩,
    ⟨{left := "ku", right := "tumburu", meaning := .disparagement, result := "kustumburu"}, rfl⟩⟩
  intro q
  simp [herb, insert_iff, Herb, show B130.augmented "ku" "tumburu" = "kustumburu" by rfl]

def sequence (q : Lex) :=
  insert q "apara" "para" (q.history == .dvandva && q.meaning == .continuousAction)

def Sequence (q : Lex) : Prop :=
  At q "apara" "para" ∧ q.history = .dvandva ∧
    q.meaning = .continuousAction ∧ q.result = "aparaspara"

-- coverage: 6.1.144 | exactSequence | Derive aparaspara for a dvandva of apara and para expressing uninterrupted action.
-- reading: 6.1.144 | exactSequence | Kāśikā and Nyāsa distinguish continuous succession from acting together once. | The coordinate construction, normalized members and temporal interpretation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.144.htm
theorem exactSequence : RuleExact "6.1.144" sequence Sequence := by
  refine ⟨?_, ⟨⟨"apara","para",.continuousAction,"aparaspara",.dvandva⟩, rfl⟩,
    ⟨⟨"apara","para",.singleOccasion,"aparaspara",.dvandva⟩, rfl⟩⟩
  intro q
  simp [sequence, insert_iff, Sequence, and_assoc,
    show B130.augmented "apara" "para" = "aparaspara" by rfl]

def cattle (q : Lex) :=
  insert q "go" "pada" ([Denotation.cattleFrequent,.measure].contains q.meaning) ||
  insert q "ago" "pada" ([Denotation.cattleAbsent,.cattleImpossible].contains q.meaning)

def Cattle (q : Lex) : Prop :=
  (At q "go" "pada" ∧ (q.meaning = .cattleFrequent ∨ q.meaning = .measure) ∧
    q.result = "goṣpada") ∨
  (At q "ago" "pada" ∧ (q.meaning = .cattleAbsent ∨ q.meaning = .cattleImpossible) ∧
    q.result = "agoṣpada")

-- coverage: 6.1.145 | exactCattle | Supply suṭ and retroflexion in goṣpada for cattle-frequented land or measure and agoṣpada for unvisited land.
-- reading: 6.1.145 | exactCattle | Kāśikā assigns asevita to the negative expression, including places cattle cannot visit, and excludes the literal footprint. | Segments including any negative a and the use of the expression. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactCattle : RuleExact "6.1.145" cattle Cattle := by
  refine ⟨?_, ⟨{left := "ago", right := "pada", meaning := .cattleImpossible, result := "agoṣpada"}, rfl⟩,
    ⟨{left := "go", right := "pada", meaning := .footprint, result := "goṣpada"}, rfl⟩⟩
  intro q
  simp [cattle, insert_iff, Cattle, show B130.augmented "go" "pada" = "goṣpada" by rfl,
    show B130.augmented "ago" "pada" = "agoṣpada" by rfl]

def support (q : Lex) := insert q "ā" "pada" (q.meaning == .subsistence)

def Support (q : Lex) : Prop :=
  At q "ā" "pada" ∧ q.meaning = .subsistence ∧ q.result = "āspada"

-- coverage: 6.1.146 | exactSupport | Produce āspada for the place serving as a basis of subsistence.
-- reading: 6.1.146 | exactSupport | Kāśikā takes pratiṣṭhā as the place of self-maintenance, excluding the limit expression ā padāt. | Normalized ā and pada junction and the intended relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSupport : RuleExact "6.1.146" support Support := by
  refine ⟨?_, ⟨{left := "ā", right := "pada", meaning := .subsistence, result := "āspada"}, rfl⟩,
    ⟨{left := "ā", right := "pada", meaning := .other, result := "āspada"}, rfl⟩⟩
  intro q
  simp [support, insert_iff, Support, show B130.augmented "ā" "pada" = "āspada" by rfl]

def wonder (q : Lex) :=
  insert q "ā" "carya" (q.history == .carYat && q.meaning == .wonder)

def Wonder (q : Lex) : Prop :=
  At q "ā" "carya" ∧ q.history = .carYat ∧ q.meaning = .wonder ∧ q.result = "āścarya"

-- coverage: 6.1.147 | exactWonder | Form āścarya with palatalized suṭ for wonder in the ā plus car with yat derivation.
-- reading: 6.1.147 | exactWonder | Kāśikā interprets anitya as indicating the extraordinary, excluding simple impermanence and ordinary ācarya. | Underlying derivation, boundary and intended sense. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactWonder : RuleExact "6.1.147" wonder Wonder := by
  refine ⟨?_, ⟨⟨"ā","carya",.wonder,"āścarya",.carYat⟩, rfl⟩,
    ⟨⟨"ā","carya",.transient,"āścarya",.carYat⟩, rfl⟩⟩
  intro q
  simp [wonder, insert_iff, Wonder, and_assoc,
    show B130.augmented "ā" "carya" = "āścarya" by rfl]

def waste (q : Lex) :=
  insert q "ava" "kara" (q.history == .kirAp &&
    [Denotation.waste,.wasteSite].contains q.meaning)

def Waste (q : Lex) : Prop :=
  At q "ava" "kara" ∧ q.history = .kirAp ∧
   (q.meaning = .waste ∨ q.meaning = .wasteSite) ∧ q.result = "avaskara"

-- coverage: 6.1.148 | exactWaste | Form avaskara for excrement and the associated place.
-- reading: 6.1.148 | exactWaste | Kāśikā takes the object of ava plus kirati with ap and allows associated reference to its location. | The lexical split and formation, with waste understood as excrement. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactWaste : RuleExact "6.1.148" waste Waste := by
  refine ⟨?_, ⟨⟨"ava","kara",.wasteSite,"avaskara",.kirAp⟩, rfl⟩,
    ⟨⟨"ava","kara",.waste,"avakara",.kirAp⟩, rfl⟩⟩
  intro q
  simp [waste, insert_iff, Waste, and_assoc,
    show B130.augmented "ava" "kara" = "avaskara" by rfl]

def chariot (q : Lex) :=
  insert q "apa" "kara" (q.history == .kirAp && q.meaning == .chariotPart)

def Chariot (q : Lex) : Prop :=
  At q "apa" "kara" ∧ q.history = .kirAp ∧
    q.meaning = .chariotPart ∧ q.result = "apaskara"

-- coverage: 6.1.149 | exactChariot | Insert s in apaskara denoting a part of a chariot.
-- reading: 6.1.149 | exactChariot | Kāśikā derives this item from apa and kirati with ap in the specified sense. | Boundary, verbal derivation and denotation of the resulting noun. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactChariot : RuleExact "6.1.149" chariot Chariot := by
  refine ⟨?_, ⟨⟨"apa","kara",.chariotPart,"apaskara",.kirAp⟩, rfl⟩,
    ⟨⟨"apa","kara",.waste,"apaskara",.kirAp⟩, rfl⟩⟩
  intro q
  simp [chariot, insert_iff, Chariot, and_assoc,
    show B130.augmented "apa" "kara" = "apaskara" by rfl]

def birds (q : Lex) :=
  junction q "vi" "kira" && q.history == .kirKa && q.meaning == .bird &&
    [B130.augmented q.left q.right, q.left ++ q.right].contains q.result

def Birds (q : Lex) : Prop :=
  At q "vi" "kira" ∧ q.history = .kirKa ∧ q.meaning = .bird ∧
    (q.result = "viṣkira" ∨ q.result = "vikira")

-- coverage: 6.1.150 | exactBirds | Allow both viṣkira and vikira for the bird in the vi plus kirati with ka derivation.
-- reading: 6.1.150 | exactBirds | Pinned vā with the two spellings explicitly discussed under the longer Kāśikā text. Neither is licensed by this rule outside the bird use. | Preverb, derivation and the denoted creature. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactBirds : RuleExact "6.1.150" birds Birds := by
  refine ⟨?_, ⟨⟨"vi","kira",.bird,"vikira",.kirKa⟩, rfl⟩,
    ⟨⟨"vi","kira",.other,"viṣkira",.kirKa⟩, rfl⟩⟩
  intro q
  by_cases l : q.left = "vi" <;> by_cases r : q.right = "kira" <;>
    simp [birds, junction, At, Birds, l, r, and_assoc,
      show B130.augmented "vi" "kira" = "viṣkira" by rfl]


/-- Closed-form IAST junctions above do not require vowel analysis.
For this open class use SLP1, one character per sound including ai
and au. S denotes the palatal ś before c. -/
structure Candra where
  left : List Char
  right : String
  compound : Bool
  register : Register
  out : List Char

def moon (q : Candra) :=
  q.compound && q.register == .mantra && q.right == "candra" &&
    q.left.getLast?.any B131.isShort &&
    q.out == q.left ++ ('S' :: q.right.toList)

def Moon (q : Candra) : Prop :=
  q.compound = true ∧ q.register = .mantra ∧ q.right = "candra" ∧
    (∃ pre v, q.left = pre ++ [v] ∧ v ∈ "aiufx".toList) ∧
    q.out = q.left ++ "Scandra".toList

theorem endsShort (xs : List Char) :
    xs.getLast?.any B131.isShort = true ↔
      ∃ pre v, xs = pre ++ [v] ∧ v ∈ "aiufx".toList := by
  have h : xs.getLast?.any B131.isShort = true ↔
      ∃ v, xs.getLast? = some v ∧ v ∈ "aiufx".toList := by
    cases xs.getLast? <;> simp [B131.isShort]
  rw [h]
  simp only [List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨v,⟨pre,h⟩,hm⟩
    exact ⟨pre,v,h,hm⟩
  · rintro ⟨pre,v,h,hm⟩
    exact ⟨v,⟨pre,h⟩,hm⟩

-- coverage: 6.1.151 | exactMoon | Insert the palatalized suṭ before final member candra after a short vowel in a mantra compound.
-- reading: 6.1.151 | exactMoon | Kāśikā requires compound membership, a mantra and the immediately preceding short vowel. | SLP1 member sounds, compound analysis and register. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactMoon : RuleExact "6.1.151" moon Moon := by
  refine ⟨?_, ⟨⟨"su".toList,"candra",true,.mantra,"suScandra".toList⟩, rfl⟩,
    ⟨⟨"su".toList,"candra",false,.mantra,"suScandra".toList⟩, rfl⟩⟩
  intro q
  by_cases h : q.right = "candra" <;>
    simp [moon, Moon, h, endsShort, and_assoc,
      show 'S' :: "candra".toList = "Scandra".toList by rfl]

def attendant (q : Lex) := insert q "prati" "kaśa" (q.history == .kashAc)

def Attendant (q : Lex) : Prop :=
  At q "prati" "kaśa" ∧ q.history = .kashAc ∧ q.result = "pratiṣkaśa"

-- coverage: 6.1.152 | exactAttendant | Derive pratiṣkaśa with retroflex suṭ for prati construing the root kaś directly.
-- reading: 6.1.152 | exactAttendant | Kāśikā specifies prati as kaś's own preverb with pacādi ac, excluding a construction through the noun kaśā. | Lexical pieces and grammatical history of this preverb-root boundary. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactAttendant : RuleExact "6.1.152" attendant Attendant := by
  refine ⟨?_, ⟨⟨"prati","kaśa",.other,"pratiṣkaśa",.kashAc⟩, rfl⟩,
    ⟨⟨"prati","kaśa",.other,"pratiṣkaśa",.other⟩, rfl⟩⟩
  intro q
  simp [attendant, insert_iff, Attendant,
    show B130.augmented "prati" "kaśa" = "pratiṣkaśa" by rfl]

def sages (q : Lex) :=
  insert q "pra" "kaṇva" (q.meaning == .sage) ||
  insert q "hari" "candra" (q.meaning == .sage)

def Sages (q : Lex) : Prop :=
  (At q "pra" "kaṇva" ∧ q.meaning = .sage ∧ q.result = "praskaṇva") ∨
  (At q "hari" "candra" ∧ q.meaning = .sage ∧ q.result = "hariścandra")

-- coverage: 6.1.153 | exactSages | Give praskaṇva and hariścandra as names of seers without a mantra condition.
-- reading: 6.1.153 | exactSages | Kāśikā distinguishes the seers from the place and boy readings, extending hariścandra outside mantras. | Lexical pieces and identification of the referent as a seer. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSages : RuleExact "6.1.153" sages Sages := by
  refine ⟨?_, ⟨⟨"hari","candra",.sage,"hariścandra",.other⟩, rfl⟩,
    ⟨⟨"pra","kaṇva",.other,"praskaṇva",.other⟩, rfl⟩⟩
  intro q
  simp [sages, insert_iff, Sages,
    show B130.augmented "pra" "kaṇva" = "praskaṇva" by rfl,
    show B130.augmented "hari" "candra" = "hariścandra" by rfl]

def bamboo (q : Lex) :=
  junction q "ma" "kara" &&
    ((q.meaning == .bamboo && q.result == B130.augmented q.left q.right) ||
     (q.meaning == .mendicant && q.result == (B130.augmented q.left q.right).dropRight 1 ++ "in"))

def Bamboo (q : Lex) : Prop :=
  At q "ma" "kara" ∧ ((q.meaning = .bamboo ∧ q.result = "maskara") ∨
    (q.meaning = .mendicant ∧ q.result = "maskarin"))

-- coverage: 6.1.154 | exactBamboo | Derive maskara for bamboo and maskarin with additional in for an itinerant ascetic.
-- reading: 6.1.154 | exactBamboo | Kāśikā's first account starts with the simple base makara, prescribing suṭ and additionally ini in the second meaning. | Boundary inside the simple lexical base and intended meaning, without any requirement to own bamboo. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactBamboo : RuleExact "6.1.154" bamboo Bamboo := by
  refine ⟨?_, ⟨⟨"ma","kara",.mendicant,"maskarin",.other⟩, rfl⟩,
    ⟨⟨"ma","kara",.bamboo,"maskarin",.other⟩, rfl⟩⟩
  intro q
  by_cases l : q.left = "ma" <;> by_cases r : q.right = "kara" <;>
    simp [bamboo, junction, Bamboo, At, l, r,
      show B130.augmented "ma" "kara" = "maskara" by rfl,
      show ("maskara".dropRight 1 ++ "in") = "maskarin" by rfl]

def cities (q : Lex) :=
  insert q "kā" "tīra" (q.meaning == .city) || insert q "aja" "tunda" (q.meaning == .city)

def Cities (q : Lex) : Prop :=
  (At q "kā" "tīra" ∧ q.meaning = .city ∧ q.result = "kāstīra") ∨
  (At q "aja" "tunda" ∧ q.meaning = .city ∧ q.result = "ajastunda")

-- coverage: 6.1.155 | exactCities | Insert s in kāstīra and ajastunda when denoting cities.
-- reading: 6.1.155 | exactCities | Kāśikā gives the same city restriction to both names, excluding purely descriptive uses. | Normalized stems at their lexical splits and geographic denotation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactCities : RuleExact "6.1.155" cities Cities := by
  refine ⟨?_, ⟨⟨"kā","tīra",.city,"kāstīra",.other⟩, rfl⟩,
    ⟨⟨"aja","tunda",.other,"ajastunda",.other⟩, rfl⟩⟩
  intro q
  simp [cities, insert_iff, Cities, show B130.augmented "kā" "tīra" = "kāstīra" by rfl,
    show B130.augmented "aja" "tunda" = "ajastunda" by rfl]

def tree (q : Lex) :=
  insert q "kāra" "kara" (q.history == .makeTa && q.meaning == .tree)

def Tree (q : Lex) : Prop :=
  At q "kāra" "kara" ∧ q.history = .makeTa ∧ q.meaning = .tree ∧ q.result = "kāraskara"

-- coverage: 6.1.156 | exactTree | Insert s in kāraskara for a tree.
-- reading: 6.1.156 | exactTree | Kāśikā's separate sūtra reading analyzes kāra with kṛ and ṭa, independently of the pāraskara list. | Lexical pieces, verbal formation and tree denotation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactTree : RuleExact "6.1.156" tree Tree := by
  refine ⟨?_, ⟨⟨"kāra","kara",.tree,"kāraskara",.makeTa⟩, rfl⟩,
    ⟨⟨"kāra","kara",.other,"kāraskara",.makeTa⟩, rfl⟩⟩
  intro q
  simp [tree, insert_iff, Tree, and_assoc,
    show B130.augmented "kāra" "kara" = "kāraskara" by rfl]


/-! ## The general single-accent operation

A seat is a vowel with its previous lexical tone. The conflict between
candidate accents is upstream. Once a prescription wins, it supplies
the location and kind of the independent accent. We apply the clearing
operation at that very step, not just on fully inflected forms. -/

open B130 (Seat)
open B132 (Pattern)

structure Winner where
  unit : List Seat
  index : Nat
  mark : B130.Mark
  answer : List Seat

def clear (q : Winner) :=
  decide (q.index < q.unit.length) &&
    q.answer == B130.place q.mark q.index q.unit

def Single (q : Winner) : Prop :=
  ∃ before v after, q.unit = before ++ v :: after ∧ q.index = before.length ∧
    q.answer = before.map B130.lower ++ (v.1,q.mark.tone) :: after.map B130.lower

theorem decompose {α : Type} (xs : List α) (i : Nat) (h : i < xs.length) :
    ∃ pre v post, xs = pre ++ v :: post ∧ i = pre.length := by
  refine ⟨xs.take i, xs[i], xs.drop (i+1), ?_, ?_⟩
  · rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
  · simp [Nat.min_eq_left (Nat.le_of_lt h)]

-- coverage: 6.1.158 | exactSingle | Keep the winning udātta or svarita at exactly one vowel and lower all others without changing vowel identity.
-- reading: 6.1.158 | exactSingle | Kāśikā treats the pada as the extent of the operation, before special simultaneous-accent prescriptions. | Vowel tier of one unit and the index and type of the prescribed accent after competition. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSingle : RuleExact "6.1.158" clear Single := by
  refine ⟨?_, ⟨⟨[('a',.udatta),('i',.anudatta)],1,.falling,[('a',.anudatta),('i',.svarita)]⟩, rfl⟩,
    ⟨⟨[('a',.udatta),('i',.anudatta)],1,.acute,[('a',.udatta),('i',.udatta)]⟩, rfl⟩⟩
  intro q
  simp only [clear, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Single]
  constructor
  · rintro ⟨h,e⟩
    obtain ⟨p,v,r,u,i⟩ := decompose q.unit q.index h
    exact ⟨p,v,r,u,i, by rw [e,u,i,B130.placeAt]⟩
  · rintro ⟨p,v,r,u,i,e⟩
    rw [u,i,B130.placeAt]
    exact ⟨by simp,e⟩

/-! All accent examples below use SLP1. Each query carries the
unaccented sound sequence at the relevant step, with the target domain
on the left and any following material on the right. The complete
output is a pattern of tones, one per vowel, with no independent mark
represented by low. Thus combinations such as ai have a single seat.
Morphological keys refer to the analysis before surface alternations.
Consonants after a vowel do not count as separate accent positions.

We implement placement by traversing seats, then project out the tones.
The reference predicate independently prescribes the number of low
vowels on either side, using the lengths of the analyzed strings. -/

def seats (s : String) : List Seat :=
  (B131.nuclei s).map fun c => (c, B130.Tone.anudatta)

def readTone (v : Seat) : B132.Tone :=
  match v.2 with
  | .anudatta => .low
  | .udatta => .udatta
  | .svarita => .svarita

theorem lowered (xs : List Seat) :
    (xs.map B130.lower).map readTone = B132.lows xs.length := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, ih, List.length_cons, B132.lows, List.replicate_succ]
    rfl

theorem acutePattern (xs : List Seat) (i : Nat) (h : i < xs.length) :
    (B130.place .acute i xs).map readTone = B132.acute i (xs.length - i - 1) := by
  obtain ⟨pre,v,post,rfl,rfl⟩ := decompose xs i h
  rw [B130.placeAt, List.map_append, List.map_cons, lowered, lowered]
  simp [B132.acute, readTone, B130.Mark.tone]
  congr 1
  omega

inductive Suffix where
  | ghan | jas | shas | matup | namul | yak | thal | tavai | ngas | other
  deriving DecidableEq

inductive Use where
  | dwelling | instrument | agent | object | act | comparisonStandard | other
  deriving DecidableEq

/-- The effective lexical key is `key`, e.g. tisṛ rather than tri
when that substitution has already taken place. In derivational rules
`key` can identify the source root. The two surface fields `base`
and `ending` determine the accent tier. `markers` are it letters,
not surface segments. `caseNo` is 1–7 for an actual sup and 0 otherwise.
An underlying sup can be present in the analysis even if elided. -/
structure Form where
  base : String
  ending : String := ""
  key : String := ""
  gana : Nat := 0
  suffix : Suffix := .other
  markers : List Char := []
  taddhita : Bool := false
  root : Bool := false
  caseNo : Nat := 0
  locativeStem : String := ""
  strong : Bool := false
  shat : Bool := false
  elided : Bool := false
  akac : Bool := false
  address : Bool := false
  register : Register := .ordinary
  name : Bool := false
  meaning : Use := .other
  nistha : Bool := false
  fromL : Bool := false
  sarva : Bool := false
  itAug : Bool := false
  doubled : Bool := false
  priorEnding : Pattern := []
  citation : String := ""

structure Ask where
  f : Form
  out : Pattern

def word (f : Form) := seats f.base ++ seats f.ending
def size (f : Form) := B132.nuclei f.base + B132.nuclei f.ending

theorem size_iff (f : Form) : (word f).length = size f := by
  simp [word, seats, size, B132.nuclei, B131.nuclei]
  rfl

def put (q : Ask) (i : Nat) :=
  decide (i < (word q.f).length) && q.out == (B130.place .acute i (word q.f)).map readTone

def Peak (q : Ask) (i : Nat) : Prop :=
  i < size q.f ∧ q.out = B132.acute i (size q.f - i - 1)

theorem put_iff (q : Ask) (i : Nat) : put q i = true ↔ Peak q i := by
  by_cases h : i < (word q.f).length
  · simp [put, h, acutePattern _ _ h, Peak, ← size_iff]
  · simp [put, h, Peak, ← size_iff]

def choose (q : Ask) (b : Bool) (idx : List Nat) :=
  b && idx.any (put q)

theorem one (q : Ask) (b : Bool) (i : Nat) :
    choose q b [i] = true ↔ b = true ∧ Peak q i := by
  simp [choose, put_iff]

theorem pair (q : Ask) (b : Bool) (i j : Nat) :
    choose q b [i,j] = true ↔ b = true ∧ (Peak q i ∨ Peak q j) := by
  simp [choose, put_iff]

def initial (q : Ask) (b : Bool) := choose q b [0]
def ult (q : Ask) (b : Bool) := choose q b [(word q.f).length - 1]
def beforeSuffix (q : Ask) (b : Bool) :=
  choose q (b && !(seats q.f.base).isEmpty) [(seats q.f.base).length - 1]
def endingHigh (q : Ask) (b : Bool) := ult q (b && !(seats q.f.ending).isEmpty)

def Initial (q : Ask) := Peak q 0
def Ult (q : Ask) := Peak q (size q.f - 1)
def BeforeSuffix (q : Ask) :=
  B132.nuclei q.f.base ≠ 0 ∧ Peak q (B132.nuclei q.f.base - 1)
def EndingHigh (q : Ask) := B132.nuclei q.f.ending ≠ 0 ∧ Ult q

theorem lengthSeats (s : String) : (seats s).length = B132.nuclei s := by
  simp [seats, B131.nuclei, B132.nuclei]
  rfl

theorem initial_iff (q : Ask) (b : Bool) : initial q b = true ↔ b = true ∧ Initial q :=
  one q b _

theorem ult_iff (q : Ask) (b : Bool) : ult q b = true ↔ b = true ∧ Ult q := by
  simp [ult, one, size_iff, Ult]

theorem before_iff (q : Ask) (b : Bool) :
    beforeSuffix q b = true ↔ b = true ∧ BeforeSuffix q := by
  simp [beforeSuffix, one, BeforeSuffix, ← lengthSeats, and_assoc]

theorem ending_iff (q : Ask) (b : Bool) :
    endingHigh q b = true ↔ b = true ∧ EndingHigh q := by
  simp [endingHigh, ult_iff, EndingHigh, ← lengthSeats, and_assoc]


/-! ## Lexical, root and marker conditions -/

def ghan (q : Ask) :=
  ult q (q.f.suffix == .ghan &&
    ((q.f.key == "kfz" && q.f.gana == 1) || q.f.base.toList.contains 'A'))

def Ghan (q : Ask) : Prop :=
  q.f.suffix = .ghan ∧ ((q.f.key = "kfz" ∧ q.f.gana = 1) ∨ 'A' ∈ q.f.base.toList) ∧ Ult q

-- coverage: 6.1.159 | exactGhan | Give final udātta to a ghañ formation from karṣati or with ā in the realized base.
-- reading: 6.1.159 | exactGhan | Kāśikā distinguishes bhvādi kṛṣ from tudādi kṛṣ and includes derived ā as in pāka. | Underlying root and class, realized immediate base and ghañ suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactGhan : RuleExact "6.1.159" ghan Ghan := by
  refine ⟨?_, ⟨⟨{base := "karz", ending := "a", key := "kfz", gana := 1, suffix := .ghan}, [.low,.udatta]⟩, rfl⟩,
    ⟨⟨{base := "karz", ending := "a", key := "kfz", gana := 6, suffix := .ghan}, [.low,.udatta]⟩, rfl⟩⟩
  intro q
  simp [ghan, ult_iff, Ghan, and_assoc]

def rootMark (q : Ask) := beforeSuffix q q.f.root

def RootMark (q : Ask) : Prop := q.f.root = true ∧ BeforeSuffix q

-- coverage: 6.1.162 | exactRoot | Place udātta on the last vowel of a dhātu, allowing arbitrary following material.
-- reading: 6.1.162 | exactRoot | Kāśikā restores anta for the whole root domain, including a derived root such as gopāya. | Dhātu status and actual root boundary before any following material. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactRoot : RuleExact "6.1.162" rootMark RootMark := by
  refine ⟨?_, ⟨⟨{base := "gopAya", ending := "ti", root := true}, [.low,.low,.udatta,.low]⟩, rfl⟩,
    ⟨⟨{base := "gopAya", ending := "ti", root := true}, [.low,.low,.low,.udatta]⟩, rfl⟩⟩
  intro q
  exact before_iff q _

/-- For a c-marked substitute the input is the substitute. For a
c-marked affix the input is the entire base-affix combination in surface
order. Hence even a preposed or internal affix can accent the last
vowel of that combination. -/
def cit (q : Ask) := ult q (q.f.markers.contains 'c' && !q.f.elided)

def Cit (q : Ask) : Prop := 'c' ∈ q.f.markers ∧ q.f.elided = false ∧ Ult q

-- coverage: 6.1.163 | exactCit | Give final udātta to a c-marked item, taking the whole base-affix complex for a c-marked affix.
-- reading: 6.1.163 | exactCit | Kāśikā includes substitutes and takes the combined domain in the affix case, including bahu and akac. | Marker analysis of the overt item and complete ordered domain at this step. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactCit : RuleExact "6.1.163" cit Cit := by
  refine ⟨?_, ⟨⟨{base := "bahupawu", markers := ['c']}, [.low,.low,.low,.udatta]⟩, rfl⟩,
    ⟨⟨{base := "bahupawu", markers := ['c']}, [.low,.udatta,.low,.low]⟩, rfl⟩⟩
  intro q
  simp [cit, ult_iff, Cit, and_assoc]

def markedSecondary (q : Ask) (c : Char) :=
  ult q (q.f.taddhita && !q.f.elided && q.f.markers.contains c)

def CitSecondary (q : Ask) : Prop := q.f.taddhita = true ∧ Cit q

-- coverage: 6.1.164 | exactCitSecondary | Reinstate the final accent on a c-marked taddhita complex even in the presence of ñ.
-- reading: 6.1.164 | exactCitSecondary | Kāśikā treats this as an express override of the later ñ-it rule, with cphañ as the example. | Taddhita status, overt complex in surface order and all markers. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactCitSecondary : RuleExact "6.1.164" (fun q => markedSecondary q 'c') CitSecondary := by
  refine ⟨?_, ⟨⟨{base := "kOYj", ending := "Ayana", markers := ['c','Y'], taddhita := true}, [.low,.low,.low,.udatta]⟩, rfl⟩,
    ⟨⟨{base := "kOYj", ending := "Ayana", markers := ['c','Y'], taddhita := true}, [.udatta,.low,.low,.low]⟩, rfl⟩⟩
  intro q
  simp [markedSecondary, ult_iff, CitSecondary, Cit, and_assoc, and_left_comm, and_comm]

def KitSecondary (q : Ask) : Prop :=
  q.f.taddhita = true ∧ 'k' ∈ q.f.markers ∧ q.f.elided = false ∧ Ult q

-- coverage: 6.1.165 | exactKitSecondary | Place udātta on the final vowel for a k-marked taddhita.
-- reading: 6.1.165 | exactKitSecondary | Kāśikā retains the taddhita restriction while changing the marker to k. | Marker set and overt secondary formation, before dependent pitch effects. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactKitSecondary : RuleExact "6.1.165" (fun q => markedSecondary q 'k') KitSecondary := by
  refine ⟨?_, ⟨⟨{base := "Akz", ending := "ika", markers := ['k'], taddhita := true}, [.low,.low,.udatta]⟩, rfl⟩,
    ⟨⟨{base := "Akz", ending := "ika", markers := ['k']}, [.low,.low,.udatta]⟩, rfl⟩⟩
  intro q
  simp [markedSecondary, ult_iff, KitSecondary, and_assoc, and_left_comm, and_comm]

/-! ## Inflected forms -/

def threeJas (q : Ask) :=
  endingHigh q (q.f.key == "tisf" && q.f.suffix == .jas)

def ThreeJas (q : Ask) : Prop :=
  q.f.key = "tisf" ∧ q.f.suffix = .jas ∧ EndingHigh q

-- coverage: 6.1.166 | exactTisr | Accent the final vowel of jas after tisṛ.
-- reading: 6.1.166 | exactTisr | Kāśikā specifies jas, keeping śas and other endings separate from this special prescription. | Effective preceding stem after numeral substitution and the ending identity with actual sounds. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactTisr : RuleExact "6.1.166" threeJas ThreeJas := by
  refine ⟨?_, ⟨⟨{base := "tisr", key := "tisf", ending := "as", suffix := .jas}, [.low,.udatta]⟩, rfl⟩,
    ⟨⟨{base := "tisr", key := "tisf", ending := "as", suffix := .shas}, [.low,.udatta]⟩, rfl⟩⟩
  intro q
  simp [threeJas, ending_iff, ThreeJas, and_assoc]

def fourShas (q : Ask) :=
  beforeSuffix q (q.f.key == "catur" && q.f.suffix == .shas)

def FourShas (q : Ask) : Prop :=
  q.f.key = "catur" ∧ q.f.suffix = .shas ∧ BeforeSuffix q

-- coverage: 6.1.167 | exactCatur | In the environment of śas place udātta on the last vowel of catur itself.
-- reading: 6.1.167 | exactCatur | Kāśikā distinguishes the stem accent from the preceding ending accent and excludes the catasṛ replacement. | Actual stem including effective identity after substitution and the accusative plural ending. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactCatur : RuleExact "6.1.167" fourShas FourShas := by
  refine ⟨?_, ⟨⟨{base := "catur", key := "catur", ending := "as", suffix := .shas}, [.low,.udatta,.low]⟩, rfl⟩,
    ⟨⟨{base := "catasr", key := "catasf", ending := "as", suffix := .shas}, [.low,.udatta,.low]⟩, rfl⟩⟩
  intro q
  simp [fourShas, before_iff, FourShas, and_assoc]

def oblique (n : Nat) := decide (3 ≤ n && n ≤ 7)
def Oblique (n : Nat) : Prop := n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7

theorem oblique_iff (n : Nat) : oblique n = true ↔ Oblique n := by
  simp [oblique, Oblique]
  omega

def oneVowel (q : Ask) :=
  endingHigh q (oblique q.f.caseNo && (B131.nuclei q.f.locativeStem).length == 1)

def OneVowel (q : Ask) : Prop :=
  Oblique q.f.caseNo ∧ (∃ v, B131.nuclei q.f.locativeStem = [v]) ∧ EndingHigh q

-- coverage: 6.1.168 | exactOblique | Accent the ending in cases three through seven for a stem monosyllabic before locative plural su.
-- reading: 6.1.168 | exactOblique | Kāśikā tests the form before seventh-case plural su rather than nominative singular or the current oblique stem. | Complete stem in the comparison form, actual case and segments of the present derivation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactOblique : RuleExact "6.1.168" oneVowel OneVowel := by
  refine ⟨?_, ⟨⟨{base := "vAc", ending := "A", caseNo := 3, locativeStem := "vAk"}, [.low,.udatta]⟩, rfl⟩,
    ⟨⟨{base := "rAjY", ending := "A", caseNo := 3, locativeStem := "rAja"}, [.low,.udatta]⟩, rfl⟩⟩
  intro q
  simp [oneVowel, ending_iff, oblique_iff, List.length_eq_one_iff, OneVowel, and_assoc]


def inflection (f : Form) := decide (1 ≤ f.caseNo ∧ f.caseNo ≤ 7)

def Sup (f : Form) := 0 < f.caseNo ∧ f.caseNo < 8

theorem inflection_iff (f : Form) : inflection f = true ↔ Sup f := by
  simp [inflection, Sup]
  omega

def longEight (f : Form) :=
  f.key == "azwan" && f.base.toList.getLast? == some 'A'

def LongEight (f : Form) :=
  f.key = "azwan" ∧ ∃ pre, f.base.toList = pre ++ ['A']

theorem eight_iff (f : Form) : longEight f = true ↔ LongEight f := by
  simp [longEight, LongEight, List.getLast?_eq_some_iff]

def eighth (q : Ask) :=
  endingHigh q (inflection q.f && !q.f.strong && longEight q.f)

def Eighth (q : Ask) : Prop :=
  Sup q.f ∧ q.f.strong = false ∧ LongEight q.f ∧ EndingHigh q

-- coverage: 6.1.172 | exactEight | Give udātta to a non-sarvanāmasthāna ending after aṣṭan realized with long final ā.
-- reading: 6.1.172 | exactEight | Kāśikā contrasts aṣṭā and aṣṭa, assigning the former an exception to the numeral penult. | Numeral key, actual stem after the ā alternation, case and sarvanāmasthāna status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactEight : RuleExact "6.1.172" eighth Eighth := by
  refine ⟨?_, ⟨⟨{base := "azwA", key := "azwan", ending := "Bis", caseNo := 3}, [.low,.low,.udatta]⟩, rfl⟩,
    ⟨⟨{base := "azwa", key := "azwan", ending := "su", caseNo := 7}, [.low,.low,.udatta]⟩, rfl⟩⟩
  intro q
  simp [eighth, ending_iff, inflection_iff, eight_iff, Eighth, and_assoc]

/-- For this series `citation` identifies the numeral even after
replacement, e.g. tri for tisṛ. `shat` is the independent ṣaṭ
designation, not a test for the literal numeral six. -/
def numeral (f : Form) := f.shat || ["tri","catur"].contains f.citation

def Numeral (f : Form) : Prop :=
  f.shat = true ∨ f.citation = "tri" ∨ f.citation = "catur"

theorem numeral_iff (f : Form) : numeral f = true ↔ Numeral f := by
  simp [numeral, Numeral]

def jhal (c : Char) := "JBGQDjbgqdKPCWTcwtkpSzsh".toList.contains c
def consonant (c : Char) := jhal c || "yvrlYmNRn".toList.contains c

theorem consonant_iff (c : Char) :
    consonant c = true ↔ c ∈ "JBGQDjbgqdKPCWTcwtkpSzshyvrlYmNRn".toList := by
  change consonant c = true ↔
    c ∈ ("JBGQDjbgqdKPCWTcwtkpSzsh".toList ++ "yvrlYmNRn".toList)
  simp only [consonant, jhal, Bool.or_eq_true, List.mem_append, List.contains_iff_mem]

def onset (f : Form) (test : Char → Bool) := f.ending.toList.head?.any test

theorem onset_iff (f : Form) (test : Char → Bool) : onset f test = true ↔
    ∃ c rest, f.ending.toList = c :: rest ∧ test c = true := by
  unfold onset
  cases f.ending.toList <;> simp

def afterNumber (q : Ask) :=
  endingHigh q (inflection q.f && numeral q.f && onset q.f consonant)

def AfterNumber (q : Ask) : Prop :=
  Sup q.f ∧ Numeral q.f ∧
    (∃ c rest, q.f.ending.toList = c :: rest ∧
      c ∈ "JBGQDjbgqdKPCWTcwtkpSzshyvrlYmNRn".toList) ∧
    EndingHigh q

-- coverage: 6.1.179 | exactNumbers | Accent consonant-initial inflections after every ṣaṭ numeral and after tri and catur.
-- reading: 6.1.179 | exactNumbers | Kāśikā ends the requirement of final udātta on the stem and includes nasal-augmented nām. | Numeral identity or technical ṣaṭ class and the actual case ending after augment insertion. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactNumbers : RuleExact "6.1.179" afterNumber AfterNumber := by
  refine ⟨?_, ⟨⟨{base := "paYcA", shat := true, ending := "nAm", caseNo := 6}, [.low,.low,.udatta]⟩, rfl⟩,
    ⟨⟨{base := "catasr", citation := "catur", ending := "as", caseNo := 2}, [.low,.low,.udatta]⟩, rfl⟩⟩
  intro q
  simp [afterNumber, ending_iff, inflection_iff, numeral_iff, onset_iff,
    consonant_iff, AfterNumber, and_assoc]

def longNumber (f : Form) :=
  inflection f && numeral f && onset f jhal && decide (3 ≤ (word f).length)

def LongNumber (f : Form) : Prop :=
  Sup f ∧ Numeral f ∧
    (∃ c rest, f.ending.toList = c :: rest ∧ c ∈ "JBGQDjbgqdKPCWTcwtkpSzsh".toList) ∧
    3 ≤ size f

theorem longNumber_iff (f : Form) : longNumber f = true ↔ LongNumber f := by
  simp [longNumber, inflection_iff, numeral_iff, onset_iff, jhal, size_iff,
    LongNumber, and_assoc]

def penult (q : Ask) :=
  choose q (longNumber q.f) [(word q.f).length - 2]

def Penult (q : Ask) : Prop := LongNumber q.f ∧ Peak q (size q.f - 2)

-- coverage: 6.1.180 | exactPenult | For the numeral class with a jhal-initial case ending shift udātta to the penultimate vowel of words with at least three vowels.
-- reading: 6.1.180 | exactPenult | Kāśikā and Nyāsa take upottama only in a series of three or more, before the separate ordinary-speech option and special long aṣṭā override. | Numeral status, actual inflected word and ending onset. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactPenult : RuleExact "6.1.180" penult Penult := by
  refine ⟨?_, ⟨⟨{base := "paYca", shat := true, ending := "Bis", caseNo := 3}, [.low,.udatta,.low]⟩, rfl⟩,
    ⟨⟨{base := "zaq", shat := true, ending := "Bis", caseNo := 3}, [.udatta,.low]⟩, rfl⟩⟩
  intro q
  simp [penult, one, longNumber_iff, Penult, size_iff]

def ordinaryNumber (q : Ask) :=
  choose q (longNumber q.f && q.f.register == .ordinary)
    [(word q.f).length - 2, (word q.f).length - 1]

def OrdinaryNumber (q : Ask) : Prop :=
  LongNumber q.f ∧ q.f.register = .ordinary ∧ (Peak q (size q.f - 2) ∨ Ult q)

-- coverage: 6.1.181 | exactSpeech | In ordinary speech allow both the numeral penult and the inherited final accent with a jhal-initial ending.
-- reading: 6.1.181 | exactSpeech | Kāśikā retains the long-word and jhal conditions of 6.1.180 and restores the 6.1.179 choice by vibhāṣā. | Analyzed numeral and ending plus the Vedic or ordinary register. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSpeech : RuleExact "6.1.181" ordinaryNumber OrdinaryNumber := by
  refine ⟨?_, ⟨⟨{base := "tisf", citation := "tri", ending := "Bis", caseNo := 3}, [.low,.low,.udatta]⟩, rfl⟩,
    ⟨⟨{base := "tisf", citation := "tri", ending := "Bis", caseNo := 3, register := .mantra}, [.low,.low,.udatta]⟩, rfl⟩⟩
  intro q
  simp [ordinaryNumber, pair, longNumber_iff, OrdinaryNumber, size_iff, Ult, and_assoc]

def numberPriority (q : Ask) :=
  if longEight q.f then eighth q
  else if longNumber q.f then
    if q.f.register == .ordinary then ordinaryNumber q else penult q
  else afterNumber q

theorem eightExcludesPenult (q : Ask) (h : LongEight q.f) (p : numberPriority q = true) :
    ¬ Penult q := by
  rw [numberPriority, if_pos ((eight_iff q.f).mpr h), exactEight.iff_spec] at p
  obtain ⟨_,_,_,_,_,e⟩ := p
  rintro ⟨⟨_,_,_,hs⟩,_,hpen⟩
  exact B132.different_sites (by omega : size q.f - 1 ≠ size q.f - 2) (e.symm.trans hpen)


/-! ## Finite endings and abhyasta bases -/

/-- `body` of the preceding item is its marker-free upadeśa,
with tAsi the lexical key for the future formative. A ṅ marker
counts here only in its capacity to condition a following element,
so the special ṅit treatment of śnu with respect to a preceding
element does not trigger this rule. `old` and `out` cover the
ending alone at this deaccentuation step. -/
structure Lowering where
  lead : B132.Lead
  ending : B132.Ending
  old : Pattern
  out : Pattern

def triggers (l : B132.Lead) :=
  (l.body == "tAsi" || l.lowIt || l.ngIt || l.body.toList.getLast? == some 'a') &&
  !(l.ngIt && ["hnu","i"].contains l.body)

def Triggers (l : B132.Lead) : Prop :=
  (l.body = "tAsi" ∨ l.lowIt = true ∨ l.ngIt = true ∨
    ∃ pre, l.body.toList = pre ++ ['a']) ∧
  ¬(l.ngIt = true ∧ (l.body = "hnu" ∨ l.body = "i"))

theorem triggers_iff (l : B132.Lead) : triggers l = true ↔ Triggers l := by
  cases h : l.ngIt <;> simp [triggers, Triggers, h, List.getLast?_eq_some_iff, or_assoc]

def lowerEnding (q : Lowering) :=
  q.ending.core && triggers q.lead && q.old.length == B132.nuclei q.ending.sound &&
    q.out == B132.lower q.lead q.ending q.old

def LowerEnding (q : Lowering) : Prop :=
  q.ending.fromL = true ∧ q.ending.sarva = true ∧ Triggers q.lead ∧
    q.old.length = B132.nuclei q.ending.sound ∧ q.out.length = q.old.length ∧
    ∀ t ∈ q.out, t = .low

-- coverage: 6.1.186 | exactLower | Lower the l-sārvadhātuka after tās, an anudātta-it item, a ṅit item or short-a-final upadeśa, excluding hnuṅ and iṅ.
-- reading: 6.1.186 | exactLower | Kāśikā takes original short a after marker removal and requires a marker effective for the following ending. | Predecessor citation, marker analysis, lakāra source, suffix class, actual ending and earlier tones. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactLower : RuleExact "6.1.186" lowerEnding LowerEnding := by
  refine ⟨?_, ⟨⟨{body := "SI", ngIt := true},{sound := "te"},[.udatta],[.low]⟩, rfl⟩,
    ⟨⟨{body := "hnu", ngIt := true},{sound := "te"},[.udatta],[.low]⟩, rfl⟩⟩
  intro q
  have eq : B132.lower q.lead q.ending q.old =
      if q.ending.core && triggers q.lead then B132.lows q.old.length else q.old := by
    simp [B132.lower, triggers, and_assoc, Bool.and_assoc]
  by_cases h : q.ending.core = true ∧ triggers q.lead = true
  · rw [if_pos (Bool.and_eq_true _ _ |>.mpr h)] at eq
    simp [lowerEnding, LowerEnding, eq, B132.lows, List.eq_replicate_iff, B132.Ending.core,
      triggers_iff, and_assoc]
  · simp only [B132.Ending.core, Bool.and_eq_true, triggers_iff] at h
    simp [lowerEnding, LowerEnding, B132.Ending.core, triggers_iff, and_assoc]
    intro hf hs ht
    exact (h ⟨⟨hf,hs⟩,ht⟩).elim

/-- Besides doubling under 6.1.5 the Kāśikā on 6.1.6 explicitly
counts jakṣ *and* the next six entries, through vevīṅ.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.6.htm
`key` for these rules is the lexical root. -/
def repeated (f : Form) :=
  B132.Lead.abhyasta {body := f.key, doubled := f.doubled}

def Repeated (f : Form) : Prop :=
  f.doubled = true ∨ f.key = "jakz" ∨ f.key = "jAgf" ∨ f.key = "daridrA" ∨
    f.key = "cakAs" ∨ f.key = "SAs" ∨ f.key = "dIDI" ∨ f.key = "vevI"

theorem repeated_iff (f : Form) : repeated f = true ↔ Repeated f := by
  simp [repeated, B132.Lead.abhyasta, Repeated]

def finite (f : Form) :=
  f.fromL && f.sarva && repeated f

def FiniteBase (f : Form) := f.fromL = true ∧ f.sarva = true ∧ Repeated f

theorem finite_iff (f : Form) : finite f = true ↔ FiniteBase f := by
  simp [finite, FiniteBase, repeated_iff, and_assoc]

def beforeVowel (q : Ask) :=
  initial q (finite q.f && !q.f.itAug && onset q.f B131.isVowel)

def BeforeVowel (q : Ask) : Prop :=
  FiniteBase q.f ∧ q.f.itAug = false ∧
    (∃ c rest, q.f.ending.toList = c :: rest ∧ c ∈ "aAiIuUfFxXeEoO".toList) ∧ Initial q

-- coverage: 6.1.189 | exactRepeated | Give initial udātta to an abhyasta before vowel-initial aniṭ l-sārvadhātuka.
-- reading: 6.1.189 | exactRepeated | Kāśikā continues aci and aniṭ, with the repeated ādi removing optionality. Both productive and lexical abhyastas qualify. | Root key or doubling history, ending class and origin, overt initial and iṭ history. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactRepeated : RuleExact "6.1.189" beforeVowel BeforeVowel := by
  refine ⟨?_, ⟨⟨{base := "jakz", key := "jakz", ending := "ati", fromL := true, sarva := true}, [.udatta,.low,.low]⟩, rfl⟩,
    ⟨⟨{base := "jakz", key := "jakz", ending := "itas", itAug := true, fromL := true, sarva := true}, [.udatta,.low,.low]⟩, rfl⟩⟩
  intro q
  simp [beforeVowel, initial_iff, finite_iff, onset_iff, B131.isVowel, BeforeVowel, and_assoc]

def withoutAcute (q : Ask) :=
  initial q (finite q.f && q.f.priorEnding.length == (seats q.f.ending).length &&
    !q.f.priorEnding.contains .udatta)

def WithoutAcute (q : Ask) : Prop :=
  FiniteBase q.f ∧ q.f.priorEnding.length = B132.nuclei q.f.ending ∧
    (∀ t ∈ q.f.priorEnding, t ≠ .udatta) ∧ Initial q

-- coverage: 6.1.190 | exactUnaccented | Give an abhyasta initial udātta before an l-sārvadhātuka lacking any udātta, even after vowel loss.
-- reading: 6.1.190 | exactUnaccented | Kāśikā interprets anudātte as absence of udātta, including lopa and glide substitution, without a vowel-onset restriction. | Abhyasta analysis and actual ending with all prior tones, possibly empty. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactUnaccented : RuleExact "6.1.190" withoutAcute WithoutAcute := by
  refine ⟨?_, ⟨⟨{base := "daDA", ending := "t", doubled := true, fromL := true, sarva := true}, [.udatta,.low]⟩, rfl⟩,
    ⟨⟨{base := "daDA", ending := "ti", doubled := true, fromL := true, sarva := true, priorEnding := [.udatta]}, [.udatta,.low,.low]⟩, rfl⟩⟩
  intro q
  have e : (∀ t ∈ q.f.priorEnding, t ≠ .udatta) ↔ B132.Tone.udatta ∉ q.f.priorEnding := by
    constructor
    · exact fun h hmem => h _ hmem rfl
    · rintro h _ hmem rfl
      exact h hmem
  simp [withoutAcute, initial_iff, finite_iff, WithoutAcute, lengthSeats, e, and_assoc]

def allWord (q : Ask) :=
  initial q (q.f.key == "sarva" && inflection q.f && !q.f.akac)

def AllWord (q : Ask) : Prop :=
  q.f.key = "sarva" ∧ Sup q.f ∧ q.f.akac = false ∧ Initial q

-- coverage: 6.1.191 | exactSarva | Give unextended sarva initial udātta before sup, even when that ending is elided.
-- reading: 6.1.191 | exactSarva | Kāśikā retains pratyayalakṣaṇa and applies its explicit exclusion of the akac form. | Immediate lexical stem, akac history and case identity including elided sup. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSarva : RuleExact "6.1.191" allWord AllWord := by
  refine ⟨?_, ⟨⟨{base := "sarva", key := "sarva", caseNo := 1, elided := true}, [.udatta,.low]⟩, rfl⟩,
    ⟨⟨{base := "sarvaka", key := "sarva", caseNo := 1, akac := true}, [.udatta,.low,.low]⟩, rfl⟩⟩
  intro q
  simp [allWord, initial_iff, inflection_iff, AllWord, and_assoc]

def nine : List String :=
  ["BI","hrI","Bf","hu","mad","jan","Dan","daridrA","jAgf"]

def listedPit (q : Ask) :=
  beforeSuffix q (finite q.f && q.f.markers.contains 'p' && nine.contains q.f.key)

def ListedPit (q : Ask) : Prop :=
  FiniteBase q.f ∧ 'p' ∈ q.f.markers ∧ q.f.key ∈ nine ∧ BeforeSuffix q

-- coverage: 6.1.192 | exactPit | For all nine specified abhyastas before a p-marked l-sārvadhātuka accent the last vowel before the suffix.
-- reading: 6.1.192 | exactPit | Kāśikā includes lexical daridrā and jāgṛ and treats forms such as Vedic mad after vikaraṇa loss as abhyastas. | Immediate root key, actual reduplication history, suffix source, class and its markers. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactPit : RuleExact "6.1.192" listedPit ListedPit := by
  refine ⟨?_, ⟨⟨{base := "jAgar", key := "jAgf", ending := "ti", fromL := true, sarva := true, markers := ['p']}, [.low,.udatta,.low]⟩, rfl⟩,
    ⟨⟨{base := "dadA", key := "dA", ending := "ti", doubled := true, fromL := true, sarva := true, markers := ['p']}, [.low,.udatta,.low]⟩, rfl⟩⟩
  intro q
  simp [listedPit, before_iff, finite_iff, ListedPit, and_assoc]


/-! ## Pre-affix and initial accents

For the pre-affix location the last vowel of the preceding material
is meant, even across a final consonant. The ending in a seṭ thal
query begins with the augment, which belongs to the affix. -/

def litAccent (q : Ask) :=
  beforeSuffix q (q.f.markers.contains 'l' && !q.f.elided)

def LitAccent (q : Ask) : Prop :=
  'l' ∈ q.f.markers ∧ q.f.elided = false ∧ BeforeSuffix q

-- coverage: 6.1.193 | exactLit | Place udātta on the final preceding vowel before an overt l-marked affix.
-- reading: 6.1.193 | exactLit | Kāśikā carries pratyayāt pūrvam beyond the preceding root list, covering primary and secondary formations. | Immediate affix and its actual it markers, with a split before any iṭ. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactLit : RuleExact "6.1.193" litAccent LitAccent := by
  refine ⟨?_, ⟨⟨{base := "cikIrz", ending := "aka", markers := ['R','l']}, [.low,.udatta,.low,.low]⟩, rfl⟩,
    ⟨⟨{base := "cikIrz", ending := "aka", markers := ['R','l']}, [.low,.low,.udatta,.low]⟩, rfl⟩⟩
  intro q
  simp [litAccent, before_iff, LitAccent, and_assoc]

def namul (q : Ask) :=
  let present := q.f.suffix == .namul && !q.f.elided
  initial q present || beforeSuffix q present

def Namul (q : Ask) : Prop :=
  q.f.suffix = .namul ∧ q.f.elided = false ∧
    (Initial q ∨ BeforeSuffix q)

-- coverage: 6.1.194 | exactNamul | Before ṇamul offer initial udātta alongside the inherited pre-suffix accent.
-- reading: 6.1.194 | exactNamul | Kāśikā's alternative is the l-marker accent on the last vowel of the preceding base. | The identity of ṇamul itself entails l-it, with the vowel tier supplied before repetition. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactNamul : RuleExact "6.1.194" namul Namul := by
  refine ⟨?_, ⟨⟨{base := "lolUy", ending := "am", suffix := .namul, markers := ['R','l']}, [.low,.udatta,.low]⟩, rfl⟩,
    ⟨⟨{base := "lolUy", ending := "am", suffix := .namul, markers := ['R','l']}, [.low,.low,.udatta]⟩, rfl⟩⟩
  intro q
  simp [namul, initial_iff, before_iff, Namul, and_or_left, and_assoc]

theorem namulInheritsLit (q : Ask) (h : q.f.suffix = .namul) (l : 'l' ∈ q.f.markers) :
    namul q = true ↔ initial q (!q.f.elided) = true ∨ litAccent q = true := by
  simp [exactNamul.iff_spec, Namul, exactLit.iff_spec, LitAccent, h, l, initial_iff, and_or_left]

/-- `citation` is the effective upadeśa, including janādi ā
when attributed to upadeśa on the Kāśikā reading. The right portion
starts with yak, followed by the l-sārvadhātuka material. -/
def vowelFinal (s : String) := s.toList.getLast?.any B131.isVowel

def VowelFinal (s : String) :=
  ∃ pre c, s.toList = pre ++ [c] ∧ c ∈ "aAiIuUfFxXeEoO".toList

theorem vowelFinal_iff (s : String) : vowelFinal s = true ↔ VowelFinal s := by
  have aux : vowelFinal s = true ↔
      ∃ c, s.toList.getLast? = some c ∧ c ∈ "aAiIuUfFxXeEoO".toList := by
    unfold vowelFinal
    cases s.toList.getLast? <;> simp [B131.isVowel]
  rw [aux]
  simp only [List.getLast?_eq_some_iff, VowelFinal]
  constructor
  · rintro ⟨c,⟨pre,h⟩,hc⟩
    exact ⟨pre,c,h,hc⟩
  · rintro ⟨pre,c,h,hc⟩
    exact ⟨c,⟨pre,h⟩,hc⟩

def agentYak (q : Ask) :=
  choose q (q.f.suffix == .yak && q.f.meaning == .agent && vowelFinal q.f.citation)
    [0,(seats q.f.base).length]

def AgentYak (q : Ask) : Prop :=
  q.f.suffix = .yak ∧ q.f.meaning = .agent ∧ VowelFinal q.f.citation ∧
    (Initial q ∨ Peak q (B132.nuclei q.f.base))

-- coverage: 6.1.195 | exactYak | Give the initial or yak vowel udātta when the effective root citation ends in a vowel and yak is agentive.
-- reading: 6.1.195 | exactYak | Kāśikā includes janādi ā at upadeśa and keeps yak's own accent as the alternative after lowering of the following ending. | Effective upadeśa of the root, agentive versus passive yak, and actual boundary before yak. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactYak : RuleExact "6.1.195" agentYak AgentYak := by
  refine ⟨?_, ⟨⟨{base := "lU", citation := "lU", ending := "yate", suffix := .yak, meaning := .agent}, [.udatta,.low,.low]⟩, rfl⟩,
    ⟨⟨{base := "Bid", citation := "Bid", ending := "yate", suffix := .yak, meaning := .agent}, [.udatta,.low,.low]⟩, rfl⟩⟩
  intro q
  simp [agentYak, pair, vowelFinal_iff, lengthSeats, AgentYak, Initial, and_assoc]

def thal (q : Ask) :=
  let n := (seats q.f.base).length
  choose q (q.f.suffix == .thal && q.f.itAug && q.f.ending == "iTa" && decide (0 < n))
    [n, n+1, 0, n-1]

def Thal (q : Ask) : Prop :=
  q.f.suffix = .thal ∧ q.f.itAug = true ∧ q.f.ending = "iTa" ∧
    0 < B132.nuclei q.f.base ∧
    (Peak q (B132.nuclei q.f.base) ∨ Ult q ∨ Initial q ∨ BeforeSuffix q)

-- coverage: 6.1.196 | exactThal | Give all four accent placements with seṭ thal including the preceding vowel by l-it.
-- reading: 6.1.196 | exactThal | Kāśikā counts iṭ, the ending's final vowel, the initial vowel and the inherited pre-affix position as alternatives. | Overt perfect thal at the iṭ plus tha stage and any nonempty stem vowel tier. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactThal : RuleExact "6.1.196" thal Thal := by
  refine ⟨?_, ⟨⟨{base := "lulav", ending := "iTa", suffix := .thal, itAug := true}, [.low,.low,.udatta,.low]⟩, rfl⟩,
    ⟨⟨{base := "lulav", ending := "iTa", suffix := .thal, itAug := true}, [.low,.udatta,.udatta,.low]⟩, rfl⟩⟩
  intro q
  by_cases he : q.f.ending = "iTa"
  · have hs : size q.f - 1 = B132.nuclei q.f.base + 1 := by
      rw [size, he, show B132.nuclei "iTa" = 2 by rfl]
      omega
    by_cases h : 0 < B132.nuclei q.f.base
    · simp [thal, choose, put_iff, lengthSeats, Thal, Ult, Initial, BeforeSuffix,
        he, hs, h, Nat.ne_of_gt h, and_assoc]
    · simp [thal, choose, lengthSeats, Thal, h]
  · simp [thal, choose, Thal, he]

def nasal (q : Ask) :=
  initial q (!q.f.elided && (q.f.markers.contains 'Y' || q.f.markers.contains 'n'))

def Nasal (q : Ask) : Prop :=
  q.f.elided = false ∧ ('Y' ∈ q.f.markers ∨ 'n' ∈ q.f.markers) ∧ Initial q

-- coverage: 6.1.197 | exactNasals | Assign obligatory initial accent on the affixal formation for either ñ-it or n-it before exceptions.
-- reading: 6.1.197 | exactNasals | Kāśikā denies pratyayalakṣaṇa for a deleted marker-bearing affix, including yañ and kan. | Affix marker list, elision history and complete formation at the accent step. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactNasals : RuleExact "6.1.197" nasal Nasal := by
  refine ⟨?_, ⟨⟨{base := "gArg", ending := "ya", markers := ['Y']}, [.udatta,.low]⟩, rfl⟩,
    ⟨⟨{base := "garga", markers := ['Y'], elided := true}, [.udatta,.low]⟩, rfl⟩⟩
  intro q
  simp [nasal, initial_iff, Nasal, and_assoc]

def vocative (q : Ask) :=
  initial q (q.f.address && q.f.caseNo == 1)

def Vocative (q : Ask) : Prop :=
  q.f.address = true ∧ q.f.caseNo = 1 ∧ Initial q

-- coverage: 6.1.198 | exactVocative | Place initial udātta on an āmantrita of any number including one with elided ending.
-- reading: 6.1.198 | exactVocative | Kāśikā retains the address status by pratyayalakṣaṇa even under luk, prior to sentence deaccentuation. | Address relation and underlying first-case designation under 2.3.47–48. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactVocative : RuleExact "6.1.198" vocative Vocative := by
  refine ⟨?_, ⟨⟨{base := "sapta", address := true, caseNo := 1, elided := true}, [.udatta,.low]⟩, rfl⟩,
    ⟨⟨{base := "sapta", caseNo := 1, elided := true}, [.udatta,.low]⟩, rfl⟩⟩
  intro q
  simp [vocative, initial_iff, Vocative, and_assoc]

def paths (q : Ask) :=
  initial q (["paTin","maTin"].contains q.f.key && q.f.strong && !q.f.elided)

def Paths (q : Ask) : Prop :=
  (q.f.key = "paTin" ∨ q.f.key = "maTin") ∧ q.f.strong = true ∧ q.f.elided = false ∧ Initial q

-- coverage: 6.1.199 | exactPaths | Give initial accent to pathin and mathin with overt sarvanāmasthāna.
-- reading: 6.1.199 | exactPaths | Kāśikā excludes śas and the compound case where the triggering ending has disappeared. | Underlying lexemes, technical sarvanāmasthāna status, elision history and actual vowel tier. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactPaths : RuleExact "6.1.199" paths Paths := by
  refine ⟨?_, ⟨⟨{base := "panTA", key := "paTin", ending := "s", strong := true}, [.udatta,.low]⟩, rfl⟩,
    ⟨⟨{base := "paTi", key := "paTin", elided := true, strong := true}, [.udatta,.low]⟩, rfl⟩⟩
  intro q
  simp [paths, initial_iff, Paths, and_assoc]


/-- The base has at least one vowel. B132 indexes its length as
k+1. The two-vowel ending contributes the last low and the final
udātta, so exactly as many lows intervene as there are base vowels. -/
def bothEdges (q : Ask) :=
  let n := (seats q.f.base).length
  q.f.suffix == .tavai && q.f.ending == "tavE" && decide (0 < n) &&
    (B132.derive (n - 1) .tavai).contains q.out

def BothEdges (q : Ask) : Prop :=
  q.f.suffix = .tavai ∧ q.f.ending = "tavE" ∧ 0 < B132.nuclei q.f.base ∧
    ∃ mid : Pattern, q.out = .udatta :: (mid ++ [.udatta]) ∧
      mid.length = B132.nuclei q.f.base ∧ ∀ t ∈ mid, t = .low

-- coverage: 6.1.200 | exactBoth | Require simultaneous first and last udātta on a tavai formation with all intervening vowels low.
-- reading: 6.1.200 | exactBoth | Kāśikā takes yugapat to exclude alternation and to override the single-accent rule. | A licensed affix on a vocalic base, split just before the two-vowel ending. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactBoth : RuleExact "6.1.200" bothEdges BothEdges := by
  refine ⟨?_, ⟨⟨{base := "kar", ending := "tavE", suffix := .tavai, register := .otherVedic}, [.udatta,.low,.udatta]⟩, rfl⟩,
    ⟨⟨{base := "kar", ending := "tavE", suffix := .tavai, register := .otherVedic}, [.low,.low,.udatta]⟩, rfl⟩⟩
  intro q
  by_cases h : 0 < B132.nuclei q.f.base
  · have e := (B132.tavai_simultaneous (B132.nuclei q.f.base - 1)).1
    rw [Nat.sub_add_cancel h] at e
    simp [bothEdges, lengthSeats, e, h, BothEdges, B132.lows, ← List.eq_replicate_iff, and_assoc]
  · simp [bothEdges, lengthSeats, h, BothEdges]

/-! ## Lexical and semantic restrictions

Evaluate on the uninflected stem, before any subsequent change of
vowel quality or count. A following suffix can have its own vowels,
which do not contribute to the two-vowel test in 6.1.205. -/

def withUse (s : String) (u : Use) (q : Ask) :=
  initial q (q.f.base == s && q.f.meaning == u)

def Dwelling (q : Ask) : Prop :=
  q.f.base = "kzaya" ∧ q.f.meaning = .dwelling ∧ Initial q

-- coverage: 6.1.201 | exactDwelling | Assign initial udātta to kṣaya denoting a dwelling.
-- reading: 6.1.201 | exactDwelling | Kāśikā contrasts the place of residence with kṣaya denoting a process of destruction. | Stem spelling and sense before inflection. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactDwelling : RuleExact "6.1.201" (withUse "kzaya" .dwelling) Dwelling := by
  refine ⟨?_, ⟨⟨{base := "kzaya", meaning := .dwelling}, [.udatta,.low]⟩, rfl⟩,
    ⟨⟨{base := "kzaya", meaning := .act}, [.udatta,.low]⟩, rfl⟩⟩
  intro q
  simp [withUse, initial_iff, Dwelling, and_assoc]

def Instrument (q : Ask) : Prop :=
  q.f.base = "jaya" ∧ q.f.meaning = .instrument ∧ Initial q

-- coverage: 6.1.202 | exactInstrument | Assign initial udātta to jaya as the means by which one wins.
-- reading: 6.1.202 | exactInstrument | Kāśikā distinguishes instrumental reference such as a horse from the act of victory. | Stem spelling and referential role before inflection. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactInstrument : RuleExact "6.1.202" (withUse "jaya" .instrument) Instrument := by
  refine ⟨?_, ⟨⟨{base := "jaya", meaning := .instrument}, [.udatta,.low]⟩, rfl⟩,
    ⟨⟨{base := "jaya", meaning := .act}, [.udatta,.low]⟩, rfl⟩⟩
  intro q
  simp [withUse, initial_iff, Instrument, and_assoc]

def standard (q : Ask) :=
  initial q (q.f.name && q.f.meaning == .comparisonStandard)

def Standard (q : Ask) : Prop :=
  q.f.name = true ∧ q.f.meaning = .comparisonStandard ∧ Initial q

-- coverage: 6.1.204 | exactStandard | Give the standard of comparison initial udātta when it serves as the name of the thing compared.
-- reading: 6.1.204 | exactStandard | Kāśikā includes forms after lup of kan independently of the n-it accent. | Semantic role as upamāna, naming use and the vowel tier remaining after any loss. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactStandard : RuleExact "6.1.204" standard Standard := by
  refine ⟨?_, ⟨⟨{base := "caYcA", name := true, meaning := .comparisonStandard, elided := true}, [.udatta,.low]⟩, rfl⟩,
    ⟨⟨{base := "agni", meaning := .comparisonStandard}, [.udatta,.low]⟩, rfl⟩⟩
  intro q
  simp [standard, initial_iff, Standard, and_assoc]

def twoNonA (xs : List Char) := xs.length == 2 && xs.head? != some 'A'

theorem twoNonA_iff (xs : List Char) :
    twoNonA xs = true ↔ ∃ v w, xs = [v,w] ∧ v ≠ 'A' := by
  match xs with
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ => simp [twoNonA]

def namedParticiple (q : Ask) :=
  initial q (q.f.name && q.f.nistha && twoNonA (B131.nuclei q.f.base))

def NamedParticiple (q : Ask) : Prop :=
  q.f.name = true ∧ q.f.nistha = true ∧
    (∃ v w, B131.nuclei q.f.base = [v,w] ∧ v ≠ 'A') ∧ Initial q

-- coverage: 6.1.205 | exactNamed | Give initial udātta to a disyllabic niṣṭhā derivative used as a name if its first vowel differs from ā.
-- reading: 6.1.205 | exactNamed | Kāśikā carries saṃjñā but does not require upamāna and excludes trāta as well as āpta. | Name use, technical niṣṭhā status by 1.1.26 and pre-inflectional stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactNamed : RuleExact "6.1.205" namedParticiple NamedParticiple := by
  refine ⟨?_, ⟨⟨{base := "datta", name := true, nistha := true}, [.udatta,.low]⟩, rfl⟩,
    ⟨⟨{base := "trAta", name := true, nistha := true}, [.udatta,.low]⟩, rfl⟩⟩
  intro q
  simp [namedParticiple, initial_iff, NamedParticiple, twoNonA_iff, and_assoc]

example : namedParticiple ⟨{base := "Apta", name := true, nistha := true}, [.udatta,.low]⟩ = false := rfl

def exceptions (q : Ask) :=
  initial q (["Suzka","Dfzwa"].contains q.f.base)

def Exceptions (q : Ask) : Prop :=
  (q.f.base = "Suzka" ∨ q.f.base = "Dfzwa") ∧ Initial q

-- coverage: 6.1.206 | exactDryBold | Assign initial udātta to śuṣka and dhṛṣṭa even in common use.
-- reading: 6.1.206 | exactDryBold | Kāśikā removes the name condition for both items. | Uninflected stem spelling. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactDryBold : RuleExact "6.1.206" exceptions Exceptions := by
  refine ⟨?_, ⟨⟨{base := "Dfzwa"}, [.udatta,.low]⟩, rfl⟩,
    ⟨⟨{base := "Suzka"}, [.low,.udatta]⟩, rfl⟩⟩
  intro q
  simp [exceptions, initial_iff, Exceptions]

def Eater (q : Ask) : Prop :=
  q.f.base = "ASita" ∧ q.f.meaning = .agent ∧ Initial q

-- coverage: 6.1.207 | exactEater | Accent the first vowel of āśita when it refers to the agent.
-- reading: 6.1.207 | exactEater | Kāśikā excludes both the object eaten and the act of eating. | Stem spelling and the denotation of the participle. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactEater : RuleExact "6.1.207" (withUse "ASita" .agent) Eater := by
  refine ⟨?_, ⟨⟨{base := "ASita", meaning := .agent}, [.udatta,.low,.low]⟩, rfl⟩,
    ⟨⟨{base := "ASita", meaning := .object}, [.udatta,.low,.low]⟩, rfl⟩⟩
  intro q
  simp [withUse, initial_iff, Eater, and_assoc]


/-- The noninitial options in this group place the acute on the last
vowel of the participle. Additional inflection is outside that domain.
Rikta itself supplies the two eligible niṣṭhā vowels of 6.1.205. -/
def emptyParticiple (q : Ask) :=
  initial q (q.f.base == "rikta") ||
  beforeSuffix q (q.f.base == "rikta" && !q.f.name)

def EmptyParticiple (q : Ask) : Prop :=
  q.f.base = "rikta" ∧ (Initial q ∨ (q.f.name = false ∧ BeforeSuffix q))

-- coverage: 6.1.208 | exactEmpty | Allow initial or stem-final udātta on rikta, retaining only initial accent in a name.
-- reading: 6.1.208 | exactEmpty | Kāśikā gives the earlier obligatory 6.1.205 priority by pūrvavipratiṣedha in name use. | Lexical participle and its use as a name or a common word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactEmpty : RuleExact "6.1.208" emptyParticiple EmptyParticiple := by
  refine ⟨?_, ⟨⟨{base := "rikta", nistha := true}, [.low,.udatta]⟩, rfl⟩,
    ⟨⟨{base := "rikta", nistha := true, name := true}, [.low,.udatta]⟩, rfl⟩⟩
  intro q
  simp [emptyParticiple, initial_iff, before_iff, EmptyParticiple, and_assoc, and_or_left]

theorem riktaName (q : Ask) (s : q.f.base = "rikta")
    (h : q.f.name = true) (n : q.f.nistha = true) :
    emptyParticiple q = true ↔ namedParticiple q = true := by
  have vowels : B131.nuclei "rikta" = ['i','a'] := rfl
  simp [exactEmpty.iff_spec, exactNamed.iff_spec, EmptyParticiple, NamedParticiple, s,h,n,vowels]

def vedicPair (s : String) := ["juzwa","arpita"].contains s

def vedicOptions (q : Ask) :=
  let licensed := vedicPair q.f.base && q.f.register != .ordinary
  initial q licensed || beforeSuffix q licensed

def VedicOptions (q : Ask) : Prop :=
  (q.f.base = "juzwa" ∨ q.f.base = "arpita") ∧
    (q.f.register = .mantra ∨ q.f.register = .otherVedic) ∧
    (Initial q ∨ BeforeSuffix q)

-- coverage: 6.1.209 | exactVedic | Give juṣṭa and arpita the choice of initial or stem-final accent in Vedic usage prior to the mantra override.
-- reading: 6.1.209 | exactVedic | Kāśikā retains the affix accent as alternative in chandas and as the ordinary default outside this rule. | Lexical stem and register at the local step before any competing mandatory accent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactVedic : RuleExact "6.1.209" vedicOptions VedicOptions := by
  refine ⟨?_, ⟨⟨{base := "arpita", register := .otherVedic}, [.low,.low,.udatta]⟩, rfl⟩,
    ⟨⟨{base := "juzwa"}, [.udatta,.low]⟩, rfl⟩⟩
  intro q
  cases h : q.f.register <;>
    simp [vedicOptions, vedicPair, initial_iff, before_iff, VedicOptions, h, and_or_left]

/-- The Kāśikā also records a narrower interpretation allowing arpita
both accents even in a mantra, citing Ṛgveda 1.164.48. Here we follow
its first analysis carrying both lexical items into the mandatory rule. -/
def mantra (q : Ask) :=
  initial q (vedicPair q.f.base && q.f.register == .mantra)

def Mantra (q : Ask) : Prop :=
  (q.f.base = "juzwa" ∨ q.f.base = "arpita") ∧
    q.f.register = .mantra ∧ Initial q

-- coverage: 6.1.210 | exactMantra | Require initial udātta on both juṣṭa and arpita in a mantra.
-- reading: 6.1.210 | exactMantra | Kāśikā's first interpretation carries both stems into the obligatory override. | Lexical stem and distinction between mantra and other Vedic uses. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactMantra : RuleExact "6.1.210" mantra Mantra := by
  refine ⟨?_, ⟨⟨{base := "juzwa", register := .mantra}, [.udatta,.low]⟩, rfl⟩,
    ⟨⟨{base := "arpita", register := .mantra}, [.low,.low,.udatta]⟩, rfl⟩⟩
  intro q
  simp [mantra, vedicPair, initial_iff, Mantra, and_assoc]

def combinedVedic (q : Ask) :=
  if q.f.register = .mantra then mantra q else vedicOptions q

theorem vedicContrast (q : Ask) :
    combinedVedic q = true ↔ (q.f.base = "juzwa" ∨ q.f.base = "arpita") ∧
      ((q.f.register ≠ .ordinary ∧ Initial q) ∨
       (q.f.register = .otherVedic ∧ BeforeSuffix q)) := by
  cases h : q.f.register <;>
    simp [combinedVedic, exactVedic.iff_spec, exactMantra.iff_spec, VedicOptions, Mantra, h]

/-- Source lexemes in this query use the IAST of B133. The answer
carries the entire genitive form and the accented vowel tier. We work
on the full forms, before separate operations introducing clitics. -/
structure Pronoun where
  stem : String
  suffix : Suffix
  form : String
  tier : B133.Tier

def genitive (p : Pronoun) :=
  p.suffix == .ngas &&
  B133.pronounForm p.stem .genitiveSg == some p.form &&
  B133.pronoun p.stem .genitiveSg == some p.tier

def Genitive (p : Pronoun) : Prop :=
  p.suffix = .ngas ∧
  ((p.stem = "yuṣmad" ∧ p.form = "tava") ∨ (p.stem = "asmad" ∧ p.form = "mama")) ∧
  p.tier = [('a', true),('a', false)]

-- coverage: 6.1.211 | exactGenitive | Select the full forms tava and mama respectively and put udātta on their initial vowel before ṅas.
-- reading: 6.1.211 | exactGenitive | Kāśikā takes yuṣmad and asmad in the genitive singular before clitic replacements. | IAST underlying stem and affix identity with the segmental allomorphs supplied by B133. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactGenitive : RuleExact "6.1.211" genitive Genitive := by
  refine ⟨?_, ⟨⟨"yuṣmad",.ngas,"tava",[('a',true),('a',false)]⟩, rfl⟩,
    ⟨⟨"asmad",.ngas,"tava",[('a',true),('a',false)]⟩, rfl⟩⟩
  intro p
  have ht : B133.accent 0 (B133.nuclei ['t','a','v','a']) = [('a', true), ('a', false)] := rfl
  have hm : B133.accent 0 (B133.nuclei ['m','a','m','a']) = [('a', true), ('a', false)] := rfl
  by_cases hy : p.stem = "yuṣmad"
  · simp [genitive, Genitive, B133.pronoun, B133.pronounForm, hy, ht, and_assoc]
    intro _
    simp only [eq_comm]
  by_cases ha : p.stem = "asmad"
  · simp [genitive, Genitive, B133.pronoun, B133.pronounForm, ha, hm, and_assoc]
    intro _
    simp only [eq_comm]
  · simp [genitive, Genitive, B133.pronounForm, hy, ha]

end Panini.Certified.AccentBases
