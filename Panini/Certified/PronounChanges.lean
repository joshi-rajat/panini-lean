import Panini.RuleExact
import Panini.Table
import Panini.Batch.B063
import Panini.Batch.B169

/-!
# Verbal and nominal replacements in 7.2

After the preceding verbal junctions, the nominal operations apply to
analysed members of an aṅga in the vibhakti domain of 7.2.84–113. The left part is arbitrary. It includes earlier
members of a compound, and is deliberately kept separate until these
operations have taken place. Compare the observation about earlier
sandhi at 7.2.107. The spelling is precomposed IAST. Consonant groups
and diphthongs outside an edit are copied unchanged.

Each query checks the whole resulting aṅga immediately after one
operation. An unchanged branch is included when the operation is
optional. Purely subsequent vowel contraction, accent, tripādī changes,
and unconnected substitutions are outside the step. An affix is
unchanged unless an explicit instruction to delete it is given.

The right neighbour is supplied after upstream licensing and any
intervening luk. A sup still bears its original identity under a
substitute, but phonological tests use its current pronounced onset.
The sequence of segments uses the Śivasūtra representatives, since
only membership in aC or haL or identity of a dental or h matters here.
An empty sequence gives no phonological trigger. A sup barred by
1.1.63 is not a neighbour. We distinguish the other affixes designated
vibhakti (including 5.3.12 at) from ordinary suffixes.

All references to the Kāśikā below are to the numbered sūtras in
https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः .
-/

namespace Panini.Certified.PronounChanges

open Panini.Batch
open B063 (Case Count)
open B169 (Person Register Letters)

/-! ## The preceding verbal junctions

These tests use the analysed affix, including its augment material,
after indicator removal. The input to 7.2.80 is after the nonfinal s
deletion of 7.2.79. For 7.2.81 the marker inventory includes effective
ṅit as supplied for the affix itself by 1.2.4. A preceding muk under
7.2.82 is visible at that junction and removes direct contact with
short a. We return the two constituents separately, before contraction
or any y deletion. Āna means the affix in that form. It is distinct
from an incidental sequence of three letters in a longer suffix.
-/

inductive Origin where
  | sit | other
  deriving DecidableEq

structure Verbal where
  stem : Letters
  root : Origin
  suffix : Letters
  classes : List B063.Class
  it : List Sound
  ling : Bool
  result : Letters × Letters

def shortEnd (q : Verbal) := q.stem.getLast? == some 'a'

def ShortEnd (q : Verbal) := ∃ p, q.stem = p ++ ['a']

private theorem shortEnd_iff (q : Verbal) : shortEnd q = true ↔ ShortEnd q := by
  simp [shortEnd,ShortEnd,List.getLast?_eq_some_iff]

def iy (q : Verbal) (target : Letters) (ok : Bool) :=
  let tail := q.suffix.drop target.length
  shortEnd q && q.classes.contains .sarvadhatuka && ok &&
    q.suffix.take target.length == target &&
    q.result == (q.stem,['i','y'] ++ tail)

def Iy (q : Verbal) (target : Letters) :=
  ShortEnd q ∧ B063.Class.sarvadhatuka ∈ q.classes ∧
    ∃ t, q.suffix = target ++ t ∧ q.result = (q.stem, 'i' :: 'y' :: t)

private theorem iy_iff (q : Verbal) (target : Letters) (ok : Bool) :
    iy q target ok = true ↔ ok = true ∧ Iy q target := by
  have cut : (q.suffix.take target.length = target ∧
      q.result = (q.stem,['i','y'] ++ q.suffix.drop target.length)) ↔
      ∃ t, q.suffix = target ++ t ∧ q.result = (q.stem, 'i' :: 'y' :: t) := by
    constructor
    · rintro ⟨a,b⟩
      exact ⟨_,by simpa only [a] using (List.take_append_drop target.length q.suffix).symm,b⟩
    · rintro ⟨t,h,e⟩
      simp [h,e]
  simp only [iy, Bool.and_eq_true, shortEnd_iff, List.contains_iff_mem,
    beq_iff_eq, and_assoc, cut, Iy]
  exact ⟨fun h => ⟨h.2.2.1,h.1,h.2.1,h.2.2.2⟩,
         fun h => ⟨h.2.1,h.2.2.1,h.1,h.2.2.2⟩⟩

def optative (q : Verbal) := iy q ['y','ā'] q.ling

def optativeSpec (q : Verbal) := q.ling = true ∧ Iy q ['y','ā']

private def sampleYa : Verbal := ⟨"paca".toList,.other,"yāt".toList,
  [.sarvadhatuka],[],true,("paca".toList,"iyt".toList)⟩

-- coverage: 7.2.80 | exactOptative | After short a replace the yā of sārvadhātuka liṅ with iy, preserving all subsequent material.
-- reading: 7.2.80 | exactOptative | Kāśikā's yā reading after s deletion, before vowel contraction and possible loss of y. | Current aṅga and affix, liṅ identity and actual grammatical classifications. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.80.htm
theorem exactOptative : RuleExact "7.2.80" optative optativeSpec := by
  constructor
  · intro q
    rw [optative,iy_iff,optativeSpec]
  · exact ⟨sampleYa,by decide⟩
  · exact ⟨{sampleYa with classes := [.ardhadhatuka]},by decide⟩

def ngit (q : Verbal) := iy q ['ā'] (q.it.contains .«ṅ»)

def ngitSpec (q : Verbal) := Sound.«ṅ» ∈ q.it ∧ Iy q ['ā']

private def sampleNg : Verbal := ⟨"paca".toList,.other,"āte".toList,
  [.sarvadhatuka],[.«ṅ»],false,("paca".toList,"iyte".toList)⟩

-- coverage: 7.2.81 | exactNgit | Change initial ā of a ṅit sārvadhātuka affix to iy immediately after short a.
-- reading: 7.2.81 | exactNgit | Kāśikā and Nyāsa on effective ṅit of the affix and the inherited short vowel before it. | Current constituents including prior augments, effective marker and affix class. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.81.htm
theorem exactNgit : RuleExact "7.2.81" ngit ngitSpec := by
  constructor
  · intro q
    simp [ngit,ngitSpec,iy_iff]
  · exact ⟨sampleNg,by decide⟩
  · exact ⟨{sampleNg with it := []},by decide⟩

def muk (q : Verbal) :=
  shortEnd q && q.suffix == "āna".toList &&
    q.result == (q.stem ++ ['m'], q.suffix)

def mukSpec (q : Verbal) :=
  ∃ p, q.stem = p ++ ['a'] ∧ q.suffix = ['ā','n','a'] ∧
    q.result = (p ++ ['a','m'], ['ā','n','a'])

-- coverage: 7.2.82 | exactMuk | Insert m at the close of short-a aṅgas before āna without changing the affix.
-- reading: 7.2.82 | exactMuk | Kāśikā and Nyāsa assign muk to the final a without importing the preceding sārvadhātuka condition. | The effective aṅga and the entire following affix after marker removal. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.82.htm
theorem exactMuk : RuleExact "7.2.82" muk mukSpec := by
  constructor
  · intro q
    simp only [muk,Bool.and_eq_true,shortEnd_iff,beq_iff_eq,ShortEnd,mukSpec]
    constructor
    · rintro ⟨⟨⟨p,h⟩,a⟩,r⟩
      exact ⟨p,h,a,by simp [r,h,a]⟩
    · rintro ⟨p,h,a,r⟩
      exact ⟨⟨⟨p,h⟩,a⟩,by simp [r,h,a]⟩
  · exact ⟨{sampleNg with suffix := "āna".toList, result := ("pacam".toList,"āna".toList)},by decide⟩
  · exact ⟨{sampleNg with suffix := "āna".toList},by decide⟩

def seat (q : Verbal) :=
  q.root == .sit && q.suffix == "āna".toList &&
    q.result == (q.stem, 'ī' :: q.suffix.drop 1)

def seatSpec (q : Verbal) :=
  q.root = .sit ∧ q.suffix = ['ā','n','a'] ∧
    q.result = (q.stem, ['ī','n','a'])

private def sampleAs : Verbal := ⟨"ās".toList,.sit,"āna".toList,
  [.sarvadhatuka],[.«ṅ»],false,("ās".toList,"īna".toList)⟩

-- coverage: 7.2.83 | exactSeat | After ās in sitting, replace only the initial vowel of the suffix āna by long ī.
-- reading: 7.2.83 | exactSeat | Nyāsa on ās upaveśane and the initial locus by 1.1.54. | Identity of the immediately preceding root and the two effective constituents. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.83.htm
theorem exactSeat : RuleExact "7.2.83" seat seatSpec := by
  constructor
  · intro q
    by_cases h : q.suffix = ['ā','n','a'] <;> simp [seat,seatSpec,h,and_assoc]
  · exact ⟨sampleAs,by decide⟩
  · exact ⟨{sampleAs with root := .other},by decide⟩

inductive Next where
  | sup (row : Case) (number : Count)
  | atAffix | otherVibhakti
  | suffix | member | endOfWord
  deriving DecidableEq

structure Boundary where
  kind : Next
  sounds : List Sound
  substituted : Bool := false

def vibhakti : Next → Bool
  | .sup .. | .atAffix | .otherVibhakti => true
  | _ => false

def Vibhakti (n : Next) : Prop :=
  (∃ c k, n = .sup c k) ∨ n = .atAffix ∨ n = .otherVibhakti

private theorem vibhakti_iff (n : Next) : vibhakti n = true ↔ Vibhakti n := by
  cases n <;> simp [vibhakti, Vibhakti]

def vowel (b : Boundary) :=
  b.sounds.head?.any (decode .a 4).contains

def consonant (b : Boundary) :=
  b.sounds.head?.any (decode .h 14).contains

def vowels : List Sound := [.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au]

def Vowel (b : Boundary) : Prop :=
  ∃ first rest, b.sounds = first :: rest ∧ first ∈ vowels

def Consonant (b : Boundary) : Prop :=
  ∃ first rest, b.sounds = first :: rest ∧ first ∉ vowels

private theorem vowel_iff (b : Boundary) : vowel b = true ↔ Vowel b := by
  have eq : decode .a 4 = vowels := by decide
  cases h : b.sounds <;> simp [vowel, Vowel, h, eq, Option.any]

private theorem consonant_iff (b : Boundary) : consonant b = true ↔ Consonant b := by
  have eq (unit : Sound) : unit ∈ decode .h 14 ↔ unit ∉ vowels := by cases unit <;> decide
  cases h : b.sounds <;> simp [consonant, Consonant, h, Option.any, eq]

structure Query (α : Type) where
  left : Letters
  member : α
  right : Boundary
  result : Letters

variable {α : Type}

def emit (q : Query α) (outputs : List Letters) :=
  (outputs.map (q.left ++ ·)).contains q.result

def Result (q : Query α) (s : Letters) : Prop := q.result = q.left ++ s

private theorem emit_iff (q : Query α) (outputs : List Letters) :
    emit q outputs = true ↔ ∃ s ∈ outputs, Result q s := by
  simp [emit, List.mem_map, Result, eq_comm]

private def insPl : Boundary := ⟨.sup .instr .pl,[.bh,.i,.s],false⟩
private def insSg : Boundary := ⟨.sup .instr .sg,[.a],false⟩
private def nomSg : Boundary := ⟨.sup .nom .sg,[.s],false⟩
private def nomPl : Boundary := ⟨.sup .nom .pl,[.a,.s],false⟩

/-! ## Eight and wealth

We follow the Kāśikā's general vibhakti condition on aṣṭan including
tadanta, before other restrictions on particular sup cells. Its
optional replacement is the oral ā for final n. We give the immediate
a + ā, before their subsequent coalescence. This differs from the
reading which brings hal forward from the next sūtra. For rai the
last sound is the single diphthong ai.
-/

inductive Nominal where
  | eight | wealth | tri | catur | tisr | catasr | jara | shortenedJara | other
  deriving DecidableEq

inductive Gender where
  | masculine | feminine | neuter
  deriving DecidableEq

structure Noun where
  lexeme : Nominal
  gender : Gender
  whole : Gender

private def simple (l : Nominal) : Noun := ⟨l,.feminine,.feminine⟩

def eight (q : Query Noun) :=
  let src := "aṣṭan".toList
  emit q (if q.member.lexeme == .eight && vibhakti q.right.kind then
    [src, src.dropLast ++ ['ā']] else [])

def eightSpec (q : Query Noun) :=
  q.member.lexeme = .eight ∧ Vibhakti q.right.kind ∧
    (Result q "aṣṭan".toList ∨ Result q "aṣṭaā".toList)

-- coverage: 7.2.84 | exactEight | Aṣṭan before vibhakti permits retention or replacement of final n by oral ā, including compound-final use.
-- reading: 7.2.84 | exactEight | Kāśikā reads the optionality from the reference to length and takes vibhakti without importing hal. | Final lexical member, preceding members and current vibhakti context, before contraction. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactEight : RuleExact "7.2.84" eight eightSpec := by
  constructor
  · intro q
    have h : "aṣṭan".toList.dropLast ++ ['ā'] = "aṣṭaā".toList := by decide
    unfold eight
    simp only [h, emit_iff]
    split <;> simp_all [eightSpec, vibhakti_iff, and_assoc]
  · exact ⟨⟨[],simple .eight,insPl,"aṣṭaā".toList⟩, by decide⟩
  · exact ⟨⟨[],simple .eight,⟨.suffix,[.t],false⟩,"aṣṭaā".toList⟩, by decide⟩

def wealth (q : Query Noun) :=
  emit q (if q.member.lexeme == .wealth && vibhakti q.right.kind && consonant q.right then
    [("rai".toList.dropLast.dropLast ++ ['ā'])] else [])

def wealthSpec (q : Query Noun) :=
  q.member.lexeme = .wealth ∧ Vibhakti q.right.kind ∧ Consonant q.right ∧ Result q "rā".toList

-- coverage: 7.2.85 | exactWealth | Rai has its final ai replaced by ā before a consonant-initial vibhakti.
-- reading: 7.2.85 | exactWealth | Kāśikā carries the case domain and adds the hal onset test, excluding ordinary tva. | Lexical member, compound context and effective right neighbour with actual onset. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactWealth : RuleExact "7.2.85" wealth wealthSpec := by
  constructor
  · intro q
    have h : "rai".toList.dropLast.dropLast ++ ['ā'] = "rā".toList := by decide
    unfold wealth
    simp only [h, emit_iff]
    split <;> simp_all [wealthSpec, vibhakti_iff, consonant_iff, and_assoc]
  · exact ⟨⟨[],simple .wealth,insPl,"rā".toList⟩, by decide⟩
  · exact ⟨⟨[],simple .wealth,insSg,"rā".toList⟩, by decide⟩

/-! ## Two independent loci on yuṣmad and asmad

'Person' denotes lexical identity. Its absence includes other stems,
even secondary formations ending in m. The medial material is the
part inserted after the original m and before ad. For example akac
contributes ak. We do not infer any licence for such insertions here.
The referential number concerns this pronoun, independently of the
number of the compound. The register is used in 7.2.88 only.

First consider the final d in isolation. The other changes to the
beginning of the same member can be computed separately. We take
the Kāśikā's first analysis in 7.2.90, deleting only d, rather than
the alternate ṭi analysis used in the B169 paradigm.
-/

structure Personal where
  person : Option Person
  middle : Letters
  reference : Count
  register : Register

abbrev PersonalQuery := Query Personal

private def you (n : Count) : Personal := ⟨some .hearer,[],n,.ordinary⟩
private def we (n : Count) : Personal := ⟨some .speaker,[],n,.ordinary⟩

def beginning : Person → Letters
  | .hearer => "yuṣm".toList
  | .speaker => "asm".toList

def actual (p : Person) (xs : Letters) :=
  (B169.original p).dropLast.dropLast ++ xs ++ ['a','d']

private theorem actual_eq (p : Person) (xs : Letters) :
    actual p xs = beginning p ++ (xs ++ ['a','d']) := by
  have h : (B169.original p).dropLast.dropLast = beginning p := by cases p <;> decide
  simp [actual,h]

def rear (out : Letters) (b : Bool) (q : PersonalQuery) :=
  emit q (if b then q.member.person.toList.map fun p =>
    (actual p q.member.middle).dropLast ++ out else [])

def Tail (q : PersonalQuery) (replacement : Letters) : Prop :=
  ∃ p, q.member.person = some p ∧
    Result q (beginning p ++ q.member.middle ++ ['a'] ++ replacement)

private theorem rear_iff (out : Letters) (b : Bool) (q : PersonalQuery) :
    rear out b q = true ↔ b = true ∧ Tail q out := by
  cases b <;> cases h : q.member.person <;>
    simp [rear, emit_iff, Tail, h, actual_eq, List.append_assoc]

def untouched (q : PersonalQuery) :=
  vibhakti q.right.kind && !q.right.substituted

def noSub (q : PersonalQuery) := Vibhakti q.right.kind ∧ q.right.substituted = false

def second (q : PersonalQuery) :=
  match q.right.kind with
  | .sup .acc _ => true
  | _ => false

def Second (q : PersonalQuery) := ∃ n, q.right.kind = .sup .acc n

private theorem second_iff (q : PersonalQuery) : second q = true ↔ Second q := by
  cases h : q.right.kind with
  | sup c _ => cases c <;> simp [second, Second, h]
  | _ => simp [second, Second, h]

def firstTwo (q : PersonalQuery) :=
  q.right.kind == .sup .nom .du && q.member.register == .ordinary

def FirstTwo (q : PersonalQuery) :=
  q.right.kind = .sup .nom .du ∧ q.member.register = .ordinary

def finalA (q : PersonalQuery) :=
  rear ['ā'] (untouched q && consonant q.right) q

def finalASpec (q : PersonalQuery) := noSub q ∧ Consonant q.right ∧ Tail q ['ā']

-- coverage: 7.2.86 | exactFinalA | Replace final d of either personal pronoun by ā before an unsubstituted consonant-initial vibhakti.
-- reading: 7.2.86 | exactFinalA | Kāśikā with hal retained from 7.2.85. Vowel onsets have their own rule. | Lexical member including medial inserts, actual onset, vibhakti identity and substitution history. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactFinalA : RuleExact "7.2.86" finalA finalASpec := by
  constructor
  · intro q
    simp [finalA, rear_iff, untouched, finalASpec, noSub, vibhakti_iff, consonant_iff, and_assoc]
  · exact ⟨⟨[],you .pl,insPl,"yuṣmaā".toList⟩, by decide⟩
  · exact ⟨⟨[],you .sg,insSg,"yuṣmaā".toList⟩, by decide⟩

def accusative (q : PersonalQuery) := rear ['ā'] (second q) q

def accusativeSpec (q : PersonalQuery) := Second q ∧ Tail q ['ā']

-- coverage: 7.2.87 | exactAccusative | All accusatives license final d to ā on both pronouns, including substituted endings.
-- reading: 7.2.87 | exactAccusative | Kāśikā extends ā to the second case without the onset or nonreplacement restrictions. | Pronoun occurrence and the original grammatical case of the effective ending. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactAccusative : RuleExact "7.2.87" accusative accusativeSpec := by
  constructor
  · intro q
    rw [accusative,rear_iff,second_iff,accusativeSpec]
  · exact ⟨⟨[],we .pl,⟨.sup .acc .pl,[.n],true⟩,"asmaā".toList⟩, by decide⟩
  · exact ⟨⟨[],we .pl,nomPl,"asmaā".toList⟩, by decide⟩

def dualA (q : PersonalQuery) := rear ['ā'] (firstTwo q) q

def dualASpec (q : PersonalQuery) := FirstTwo q ∧ Tail q ['ā']

private def dualAm : Boundary := ⟨.sup .nom .du,[.a,.m],true⟩

-- coverage: 7.2.88 | exactDualA | Nominative dual also gives final ā on either pronoun in bhāṣā alone.
-- reading: 7.2.88 | exactDualA | Kāśikā on the grammatical dual of the first case, excluding the Vedic form. | Effective ending with its original identity and register of the utterance. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactDualA : RuleExact "7.2.88" dualA dualASpec := by
  constructor
  · intro q
    simp [dualA,rear_iff,firstTwo,dualASpec,FirstTwo]
  · exact ⟨⟨[],you .du,dualAm,"yuṣmaā".toList⟩, by decide⟩
  · exact ⟨⟨[],{you .du with register := .vedic},dualAm,"yuṣmaā".toList⟩, by decide⟩

def finalY (q : PersonalQuery) := rear ['y'] (untouched q && vowel q.right) q

def finalYSpec (q : PersonalQuery) := noSub q ∧ Vowel q.right ∧ Tail q ['y']

-- coverage: 7.2.89 | exactFinalY | Replace final d with y before an unsubstituted vowel-initial vibhakti.
-- reading: 7.2.89 | exactFinalY | Kāśikā retains anādeśa from 7.2.86, excluding vowel-initial substitutes. | Lexical pronoun, current onset and substitution history. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactFinalY : RuleExact "7.2.89" finalY finalYSpec := by
  constructor
  · intro q
    simp [finalY,rear_iff,untouched,finalYSpec,noSub,vibhakti_iff,vowel_iff,and_assoc]
  · exact ⟨⟨[],we .sg,insSg,"asmay".toList⟩, by decide⟩
  · exact ⟨⟨[],we .du,dualAm,"asmay".toList⟩, by decide⟩

def residue (q : PersonalQuery) :=
  rear [] (vibhakti q.right.kind && !(second q || firstTwo q ||
    (untouched q && (consonant q.right || vowel q.right)))) q

def residueSpec (q : PersonalQuery) :=
  Vibhakti q.right.kind ∧ ¬ Second q ∧ ¬ FirstTwo q ∧
  (noSub q → ¬ Consonant q.right ∧ ¬ Vowel q.right) ∧ Tail q []

-- coverage: 7.2.90 | exactResidue | Delete only final d at every vibhakti left after excluding the ā and y prescriptions.
-- reading: 7.2.90 | exactResidue | Kāśikā's first analysis and Nyāsa on antyalopa, without the alternative ṭi deletion. | Pronoun, register and effective ending with case, number, actual onset and substitution status. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactResidue : RuleExact "7.2.90" residue residueSpec := by
  constructor
  · intro q
    have imp (A B : Prop) : (A → B) ↔ ¬A ∨ B := by by_cases h : A <;> simp [h]
    simp [residue, rear_iff, residueSpec, vibhakti_iff, second_iff, firstTwo, FirstTwo,
      untouched, noSub, consonant_iff, vowel_iff, and_assoc, ← Bool.not_eq_true, imp]
  · exact ⟨⟨[],{you .du with register := .vedic},dualAm,"yuṣma".toList⟩, by decide⟩
  · exact ⟨⟨[],you .du,dualAm,"yuṣma".toList⟩, by decide⟩

/-! ## The scope of maparyantasya

7.2.91 supplies the locus of the next seven substitutions, not a
substitution of its own. At this step we are passed the directive being
interpreted. The execution scans the original member, not the whole
compound, to avoid cutting at an m in a preceding member. It also
keeps any internal akac. A derivative reduced to just an m-final form
without a remaining tail is outside this scope.

7.2.92 and 97 test semantic number. In both, we resolve priority in
favour of the four explicitly named sup endings, even when changed to
homophonous exponents by 7.1. A changed case number of the surrounding
compound does not itself change the referent.
-/

def divide (p : Person) (x : Personal) :=
  B169.splitM (actual p x.middle)

private theorem divide_eq (p : Person) (x : Personal) :
    divide p x = (beginning p, x.middle ++ ['a','d']) := by
  rw [divide,actual_eq]
  cases p
  · exact B169.split_first_m ['y','u','ṣ'] _ (by decide)
  · exact B169.split_first_m ['a','s'] _ (by decide)

structure Locus where
  number : Nat
  source : Personal
  pieces : Letters × Letters

def locate (q : Locus) :=
  ([92,93,94,95,96,97,98].contains q.number) &&
    (q.source.person.toList.map fun p => divide p q.source).contains q.pieces

def locusSpec (q : Locus) :=
  92 ≤ q.number ∧ q.number ≤ 98 ∧
    ∃ p, q.source.person = some p ∧ q.pieces.1 = beginning p ∧
      q.pieces.2 = q.source.middle ++ "ad".toList

-- coverage: 7.2.91 | exactLocus | The seven following operations target just yuṣm or asm through m and preserve the whole rest of the member.
-- reading: 7.2.91 | exactLocus | Kāśikā on the adhikāra, including internal akac and excluding independent m-final derivatives. | Number of the directive, resolved pronoun member, inserted material and candidate partition. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactLocus : RuleExact "7.2.91" locate locusSpec := by
  constructor
  · intro q
    have range : q.number ∈ [92,93,94,95,96,97,98] ↔ 92 ≤ q.number ∧ q.number ≤ 98 := by
      simp
      omega
    simp only [locate, Bool.and_eq_true, List.contains_iff_mem, range, locusSpec]
    cases h : q.source.person <;> simp [divide_eq, Prod.ext_iff, and_assoc, eq_comm]
  · exact ⟨⟨92,{you .du with middle := "ak".toList},("yuṣm".toList,"akad".toList)⟩,by decide⟩
  · exact ⟨⟨92,you .du,("yuṣmad".toList,[])⟩,by decide⟩

def front (q : PersonalQuery) (ok : Bool) (u a : String) :=
  emit q (if ok then q.member.person.toList.map fun p =>
    let x := B169.editFront (divide p q.member) (some (B169.paired p u a))
    x.1 ++ x.2 else [])

def Front (q : PersonalQuery) (u a : String) :=
  (q.member.person = some .hearer ∧ Result q (u.toList ++ q.member.middle ++ ['a','d'])) ∨
  (q.member.person = some .speaker ∧ Result q (a.toList ++ q.member.middle ++ ['a','d']))

private theorem front_iff (q : PersonalQuery) (ok : Bool) (u a : String) :
    front q ok u a = true ↔ ok = true ∧ Front q u a := by
  cases ok <;> cases h : q.member.person with
  | none => simp [front, emit_iff, Front,h]
  | some p =>
    cases p <;> simp [front, emit_iff, Front,h,divide_eq,B169.editFront,
      B169.paired,List.append_assoc]

def citation : Next → Option String
  | .sup c n => some (B063.sup c n)
  | _ => none

def reserved (k : Next) := (citation k).any ["jas","su","ṅe","ṅas"].contains

def Special (k : Next) :=
  k = .sup .nom .pl ∨ k = .sup .nom .sg ∨ k = .sup .dat .sg ∨ k = .sup .gen .sg

private theorem reserved_iff (k : Next) : reserved k = true ↔ Special k := by
  unfold Special
  cases k with
  | sup c n => cases c <;> cases n <;> decide
  | _ => decide

def byMeaning (q : PersonalQuery) (n : Count) :=
  vibhakti q.right.kind && !reserved q.right.kind && q.member.reference == n

def ByMeaning (q : PersonalQuery) (n : Count) :=
  Vibhakti q.right.kind ∧ ¬ Special q.right.kind ∧ q.member.reference = n

private theorem byMeaning_iff (q : PersonalQuery) (n : Count) :
    byMeaning q n = true ↔ ByMeaning q n := by
  simp [byMeaning, ByMeaning, vibhakti_iff, ← Bool.not_eq_true, reserved_iff, and_assoc]

def two (q : PersonalQuery) := front q (byMeaning q .du) "yuva" "āva"

def twoSpec (q : PersonalQuery) := ByMeaning q .du ∧ Front q "yuva" "āva"

-- coverage: 7.2.92 | exactTwo | For two referents replace the through-m portion with yuva or āva before vibhakti, subject to the four special endings.
-- reading: 7.2.92 | exactTwo | Kāśikā takes the dual semantically, even with a singular or plural compound, and gives 7.2.93–96 precedence. | Member and its referential number, left context, inserts and identity of the effective ending. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactTwo : RuleExact "7.2.92" two twoSpec := by
  constructor
  · intro q
    rw [two,front_iff,byMeaning_iff,twoSpec]
  · exact ⟨⟨"ati".toList,we .du,insPl,"atiāvaad".toList⟩,by decide⟩
  · exact ⟨⟨"ati".toList,we .du,nomPl,"atiāvaad".toList⟩,by decide⟩

def explicit (key u a : String) (q : PersonalQuery) :=
  front q (citation q.right.kind == some key) u a

def Explicit (c : Case) (n : Count) (u a : String) (q : PersonalQuery) :=
  q.right.kind = .sup c n ∧ Front q u a

private theorem cited (key : String) (c : Case) (n : Count)
    (id : ∀ k, citation k = some key ↔ k = .sup c n) (u a : String) (q : PersonalQuery) :
    explicit key u a q = true ↔ Explicit c n u a q := by
  rw [explicit, front_iff, beq_iff_eq, id, Explicit]

private def changed (c : Case) (n : Count) : Boundary := ⟨.sup c n,[.a,.m],true⟩

-- coverage: 7.2.93 | exactJas | The nominative plural selects yūya for yuṣmad and vaya for asmad through the original m.
-- reading: 7.2.93 | exactJas | Kāśikā on jas with the locus from 7.2.91. Preserve the lexical identity of jas even where am replaces it. | Original sup row and number, effective pronoun, compound context and internal insertions. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactJas : RuleExact "7.2.93" (explicit "jas" "yūya" "vaya")
    (Explicit .nom .pl "yūya" "vaya") := by
  constructor
  · apply cited
    intro k
    cases k with
    | sup c n => cases c <;> cases n <;> decide
    | _ => decide
  · exact ⟨⟨[],we .pl,changed .nom .pl,"vayaad".toList⟩,by decide⟩
  · exact ⟨⟨[],we .sg,changed .acc .sg,"vayaad".toList⟩,by decide⟩

-- coverage: 7.2.94 | exactSu | The nominative singular selects tva for yuṣmad and aha for asmad through the original m.
-- reading: 7.2.94 | exactSu | Kāśikā on su with the locus from 7.2.91. Distinguish su from the homophonous replacement of an accusative. | Original sup row and number, effective pronoun, compound context and internal insertions. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactSu : RuleExact "7.2.94" (explicit "su" "tva" "aha")
    (Explicit .nom .sg "tva" "aha") := by
  constructor
  · apply cited
    intro k
    cases k with
    | sup c n => cases c <;> cases n <;> decide
    | _ => decide
  · exact ⟨⟨[],we .sg,changed .nom .sg,"ahaad".toList⟩,by decide⟩
  · exact ⟨⟨[],we .sg,changed .acc .sg,"ahaad".toList⟩,by decide⟩

-- coverage: 7.2.95 | exactDative | The dative singular selects tubhya for yuṣmad and mahya for asmad through the original m.
-- reading: 7.2.95 | exactDative | Kāśikā on ṅe with the locus from 7.2.91. The dative ending takes priority over the semantic number rules. | Original sup row and number, effective pronoun, compound context and internal insertions. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactDative : RuleExact "7.2.95" (explicit "ṅe" "tubhya" "mahya")
    (Explicit .dat .sg "tubhya" "mahya") := by
  constructor
  · apply cited
    intro k
    cases k with
    | sup c n => cases c <;> cases n <;> decide
    | _ => decide
  · exact ⟨⟨[],we .sg,changed .dat .sg,"mahyaad".toList⟩,by decide⟩
  · exact ⟨⟨[],we .sg,changed .acc .sg,"mahyaad".toList⟩,by decide⟩

-- coverage: 7.2.96 | exactGenitive | The genitive singular selects tava for yuṣmad and mama for asmad through the original m.
-- reading: 7.2.96 | exactGenitive | Kāśikā on ṅas with the locus from 7.2.91. The genitive ending is distinct from ablative ṅasi and takes priority over semantic number. | Original sup row and number, effective pronoun, compound context and internal insertions. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactGenitive : RuleExact "7.2.96" (explicit "ṅas" "tava" "mama")
    (Explicit .gen .sg "tava" "mama") := by
  constructor
  · apply cited
    intro k
    cases k with
    | sup c n => cases c <;> cases n <;> decide
    | _ => decide
  · exact ⟨⟨[],we .sg,⟨.sup .gen .sg,[.a],true⟩,"mamaad".toList⟩,by decide⟩
  · exact ⟨⟨[],we .sg,changed .acc .sg,"mamaad".toList⟩,by decide⟩

def one (q : PersonalQuery) := front q (byMeaning q .sg) "tva" "ma"

def oneSpec (q : PersonalQuery) := ByMeaning q .sg ∧ Front q "tva" "ma"

-- coverage: 7.2.97 | exactOne | For one referent use tva or ma through m before vibhakti, except at the four special endings.
-- reading: 7.2.97 | exactOne | Kāśikā gives the preceding special rules priority even with a singular pronoun inside a nonsingular compound. | Referential number of the pronoun, member boundary and original affix identity. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactOne : RuleExact "7.2.97" one oneSpec := by
  constructor
  · intro q
    rw [one,front_iff,byMeaning_iff,oneSpec]
  · exact ⟨⟨"ati".toList,you .sg,insPl,"atitvaad".toList⟩,by decide⟩
  · exact ⟨⟨"ati".toList,you .sg,nomPl,"atitvaad".toList⟩,by decide⟩

def outside (q : PersonalQuery) :=
  front q (q.member.reference == .sg &&
    [Next.suffix,.member].contains q.right.kind) "tva" "ma"

def outsideSpec (q : PersonalQuery) :=
  q.member.reference = .sg ∧ (q.right.kind = .suffix ∨ q.right.kind = .member) ∧
  Front q "tva" "ma"

-- coverage: 7.2.98 | exactOutside | The single-referent tva and ma replacements extend to non-vibhakti affixes and following compound members.
-- reading: 7.2.98 | exactOutside | Kāśikā reads this as the additional domain outside 7.2.97 after the intervening sup undergoes luk. | Analysed next constituent after luk, pronoun identity and number of referents. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactOutside : RuleExact "7.2.98" outside outsideSpec := by
  constructor
  · intro q
    simp [outside,front_iff,outsideSpec,and_assoc]
  · exact ⟨⟨[],you .sg,⟨.member,[.p,.u,.t,.r,.a],false⟩,"tvaad".toList⟩,by decide⟩
  · exact ⟨⟨[],you .pl,⟨.suffix,[.i,.y,.a],false⟩,"tvaad".toList⟩,by decide⟩

/-- A member with one referent in a nominal dual compound uses the
singular front and the grammatical dual's ā independently. -/
theorem distinctNumbers :
    let q := Query.mk "ati".toList (you .sg) dualAm "atitvaad".toList
    one q = true ∧ two q = false ∧
    dualA {q with result := "atiyuṣmaā".toList} = true := by decide

/-! ## Feminine numeral members and old age

7.2.99 consults the denotation of the numeral itself, even inside a
compound of another gender. The separately proposed kan in a proper
name is outside the sūtra. The next operation takes the *derived*
member and can therefore see the new ṛ. In 7.2.101 shortenedJara
represents the same lexical member after shortening in a compound,
as in the Kāśikā's atijara + am. We test the actual onset at the
operation, without predicting any later change to it.
-/

def feminine (q : Query Noun) :=
  let result := match q.member.lexeme with
    | .tri => ["tisṛ".toList]
    | .catur => ["catasṛ".toList]
    | _ => []
  emit q (if vibhakti q.right.kind && q.member.gender == .feminine then result else [])

def feminineSpec (q : Query Noun) :=
  Vibhakti q.right.kind ∧ q.member.gender = .feminine ∧
    ((q.member.lexeme = .tri ∧ Result q "tisṛ".toList) ∨
     (q.member.lexeme = .catur ∧ Result q "catasṛ".toList))

-- coverage: 7.2.99 | exactFeminine | Feminine tri and catur become tisṛ and catasṛ before vibhakti independently of the whole compound's gender.
-- reading: 7.2.99 | exactFeminine | Kāśikā makes the feminine condition internal to the numeral, excluding the separate kan proposal. | Original numeral identity, gender of its referent, surrounding members and right neighbour. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactFeminine : RuleExact "7.2.99" feminine feminineSpec := by
  constructor
  · intro q
    cases h : q.member.lexeme <;> cases g : q.member.gender <;>
      simp [feminine,emit_iff,h,g,feminineSpec,vibhakti_iff,apply_ite (List.Mem _), and_assoc]
  · exact ⟨⟨"priya".toList,⟨.tri,.feminine,.masculine⟩,nomPl,"priyatisṛ".toList⟩,by decide⟩
  · exact ⟨⟨"priya".toList,⟨.tri,.masculine,.feminine⟩,nomPl,"priyatisṛ".toList⟩,by decide⟩

def vowelChoice (q : Query Noun) (outputs : List Letters) :=
  emit q (if vibhakti q.right.kind && vowel q.right then outputs else [])

private theorem vowelChoice_iff (q : Query Noun) (xs : List Letters) :
    vowelChoice q xs = true ↔ Vibhakti q.right.kind ∧ Vowel q.right ∧
      ∃ x ∈ xs, Result q x := by
  unfold vowelChoice
  split <;> simp_all [emit_iff,vibhakti_iff,vowel_iff,and_assoc]

def numeralR (q : Query Noun) :=
  let src := match q.member.lexeme with
    | .tisr => ["tisṛ".toList]
    | .catasr => ["catasṛ".toList]
    | _ => []
  vowelChoice q (src.map fun x => x.dropLast ++ ['r'])

def numeralRSpec (q : Query Noun) :=
  Vibhakti q.right.kind ∧ Vowel q.right ∧
    ((q.member.lexeme = .tisr ∧ Result q "tisr".toList) ∨
     (q.member.lexeme = .catasr ∧ Result q "catasr".toList))

-- coverage: 7.2.100 | exactNumeralR | Replace final ṛ of tisṛ and catasṛ with r before vowel-initial vibhakti, preserving preceding members.
-- reading: 7.2.100 | exactNumeralR | Kāśikā takes ṛtaḥ as selecting the outputs of 7.2.99, including compound-final ones. | Effective lexical member and actual post-augmentation onset of vibhakti. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactNumeralR : RuleExact "7.2.100" numeralR numeralRSpec := by
  constructor
  · intro q
    have h₁ : "tisṛ".toList.dropLast ++ ['r'] = "tisr".toList := by decide
    have h₂ : "catasṛ".toList.dropLast ++ ['r'] = "catasr".toList := by decide
    cases h : q.member.lexeme <;>
      simp [numeralR,vowelChoice_iff,numeralRSpec,h,h₁,h₂]
  · exact ⟨⟨[],simple .catasr,nomPl,"catasr".toList⟩,by decide⟩
  · exact ⟨⟨[],simple .catasr,insPl,"catasr".toList⟩,by decide⟩

def age (q : Query Noun) :=
  let src := match q.member.lexeme with
    | .jara => ["jarā".toList]
    | .shortenedJara => ["jara".toList]
    | _ => []
  vowelChoice q (src.flatMap fun x => [x,"jaras".toList])

def ageSpec (q : Query Noun) :=
  Vibhakti q.right.kind ∧ Vowel q.right ∧
  ((q.member.lexeme = .jara ∧ (Result q "jarā".toList ∨ Result q "jaras".toList)) ∨
   (q.member.lexeme = .shortenedJara ∧ (Result q "jara".toList ∨ Result q "jaras".toList)))

-- coverage: 7.2.101 | exactAge | Jarā can remain unchanged or become jaras before a vowel-initial vibhakti, including the shortened compound member.
-- reading: 7.2.101 | exactAge | Kāśikā including atijara before am, testing the actual affix at this step before later competition. | Identity and current length of the member, compound context and effective affix onset. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactAge : RuleExact "7.2.101" age ageSpec := by
  constructor
  · intro q
    cases h : q.member.lexeme <;> simp [age,vowelChoice_iff,ageSpec,h]
  · exact ⟨⟨"ati".toList,simple .shortenedJara,changed .acc .sg,"atijaras".toList⟩,by decide⟩
  · exact ⟨⟨[],simple .jara,insPl,"jaras".toList⟩,by decide⟩

/-! ## Tyad through dvi and interrogative kim

In the tyad series the lexical key of the member is supplied before
allomorphy. The upstream analysis distinguishes a proper name or an
upasarjana from a principal member. Segmental input is taken before
word-internal contraction and excludes it markers. The final segment
of every applicable citation here has a one-letter IAST spelling.

7.2.102 is the general proposal before special prescriptions such as
7.2.107 and 108. The cited stretch of the sarvādi list ends at dvi.
It includes eka, for which the proposal to put a for a is inert.
For 7.2.103–105 we take the Bālamanoramā's inherited list context
at kim. The substitution covers the whole effective member including
an internal akac (kakim). Ka is the default after resolving the two
exceptions, including the technical vibhaktis outside sup.
-/

inductive Use where
  | principal | name | subordinate
  deriving DecidableEq

structure Member where
  lexeme : String
  use : Use
  body : Letters
  last : Char

def Member.tokens (x : Member) := x.body ++ [x.last]

abbrev MemberQuery := Query Member

def tyadSeries : List String :=
  ["tyad","tad","yad","etad","idam","adas","eka","dvi"]

def InSeries (s : String) :=
  s = "tyad" ∨ s = "tad" ∨ s = "yad" ∨ s = "etad" ∨
  s = "idam" ∨ s = "adas" ∨ s = "eka" ∨ s = "dvi"

def generalA (q : MemberQuery) :=
  emit q (if vibhakti q.right.kind && q.member.use == .principal &&
      tyadSeries.contains q.member.lexeme then [q.member.tokens.dropLast ++ ['a']] else [])

def generalASpec (q : MemberQuery) :=
  Vibhakti q.right.kind ∧ q.member.use = .principal ∧ InSeries q.member.lexeme ∧
    Result q (q.member.body ++ ['a'])

-- coverage: 7.2.102 | exactGeneralA | The principal tyad series through dvi receives final a before vibhakti, excluding proper names and subordinate uses.
-- reading: 7.2.102 | exactGeneralA | Kāśikā with the dviparyanta restriction, before the later special substitutions. | Resolved lexical key of the final member, use in context, current segments and effective affix. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactGeneralA : RuleExact "7.2.102" generalA generalASpec := by
  constructor
  · intro q
    have test (s : String) : tyadSeries.contains s = true ↔ InSeries s := by
      simp [tyadSeries,InSeries]
    unfold generalA
    split <;> simp_all [emit_iff,generalASpec,vibhakti_iff,test,Member.tokens,and_assoc]
  · exact ⟨⟨"parama".toList,⟨"tad",.principal,"ta".toList,'d'⟩,nomPl,
      "paramataa".toList⟩,by decide⟩
  · exact ⟨⟨"ati".toList,⟨"tad",.subordinate,"ta".toList,'d'⟩,nomPl,
      "atitaa".toList⟩,by decide⟩

def startsTH (b : Boundary) :=
  b.sounds.head?.any [Sound.t,.h].contains

def StartsTH (b : Boundary) :=
  ∃ rest, b.sounds = .t :: rest ∨ b.sounds = .h :: rest

private theorem th_iff (b : Boundary) : startsTH b = true ↔ StartsTH b := by
  cases h : b.sounds <;> simp [startsTH,StartsTH,h,Option.any,exists_or]

def interrogative (q : MemberQuery) : Option String :=
  if q.member.lexeme != "kim" || q.member.use != .principal || !vibhakti q.right.kind then none
  else if q.right.kind == .atAffix then some "kva"
  else if startsTH q.right then some "ku"
  else some "ka"

def kimRule (form : String) (q : MemberQuery) :=
  emit q ((interrogative q).toList.filterMap fun x => if x = form then some x.toList else none)

def Kim (q : MemberQuery) :=
  q.member.lexeme = "kim" ∧ q.member.use = .principal ∧ Vibhakti q.right.kind

private theorem kim_iff (form : String) (q : MemberQuery) :
    kimRule form q = true ↔ interrogative q = some form ∧ Result q form.toList := by
  cases h : interrogative q with
  | none => simp [kimRule, h, emit_iff]
  | some s => by_cases e : s = form <;> simp [kimRule, h, emit_iff, e]

private theorem interrogative_iff (q : MemberQuery) (s : String) :
    interrogative q = some s ↔ Kim q ∧
      (if q.right.kind = .atAffix then "kva" else
       if startsTH q.right then "ku" else "ka") = s := by
  unfold interrogative
  by_cases h : q.member.lexeme = "kim"
  · by_cases u : q.member.use = .principal
    · cases k : q.right.kind <;> cases t : startsTH q.right <;>
        simp [Kim,h,u,← vibhakti_iff,t,k,vibhakti]
    · simp [Kim,u]
  · simp [Kim,h]

private def kim : Member := ⟨"kim",.principal,"ki".toList,'m'⟩
private def kakim : Member := ⟨"kim",.principal,"kaki".toList,'m'⟩
private def tas : Boundary := ⟨.otherVibhakti,[.t,.a,.s],false⟩
private def atWord : Boundary := ⟨.atAffix,[.a],false⟩

def kaSpec (q : MemberQuery) :=
  Kim q ∧ q.right.kind ≠ .atAffix ∧ ¬ StartsTH q.right ∧ Result q "ka".toList

def kuSpec (q : MemberQuery) :=
  Kim q ∧ q.right.kind ≠ .atAffix ∧ StartsTH q.right ∧ Result q "ku".toList

def kvaSpec (q : MemberQuery) :=
  Kim q ∧ q.right.kind = .atAffix ∧ Result q "kva".toList

-- coverage: 7.2.103 | exactKa | Replace kim, including internal akac, by ka at vibhakti outside the ku and kva environments.
-- reading: 7.2.103 | exactKa | Kāśikā and Bālamanoramā on the whole member in pronominal use, with 7.2.104–105 resolved. | Lexical identity and use, compound boundary, current affix identity and onset. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.103.htm
theorem exactKa : RuleExact "7.2.103" (kimRule "ka") kaSpec := by
  constructor
  · intro q
    by_cases h : q.right.kind = .atAffix <;> cases t : startsTH q.right <;>
      simp [kim_iff,interrogative_iff,kaSpec,h,t,← th_iff]
  · exact ⟨⟨[],kakim,nomSg,"ka".toList⟩,by decide⟩
  · exact ⟨⟨[],kakim,nomSg,"kaka".toList⟩,by decide⟩

-- coverage: 7.2.104 | exactKu | Use ku in place of the kim member before t- or h-initial vibhakti.
-- reading: 7.2.104 | exactKu | Kāśikā takes the i of ti as pronunciation aid. The condition concerns the first phoneme, subject to 7.2.105. | Pronominal lexical identity, actual beginning of the vibhakti and its affix identity. | https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
theorem exactKu : RuleExact "7.2.104" (kimRule "ku") kuSpec := by
  constructor
  · intro q
    by_cases h : q.right.kind = .atAffix <;> cases t : startsTH q.right <;>
      simp [kim_iff,interrogative_iff,kuSpec,h,t,← th_iff]
  · exact ⟨⟨[],kim,tas,"ku".toList⟩,by decide⟩
  · exact ⟨⟨[],kim,⟨.suffix,[.t],false⟩,"ku".toList⟩,by decide⟩

-- coverage: 7.2.105 | exactKva | Replace the entire kim member by kva before the technical affix at.
-- reading: 7.2.105 | exactKva | Kāśikā and Nyāsa take kva as a direct substitution also covering a member containing akac. | Pronominal lexeme and technical identity of the affix apart from surface onset. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.105.htm
theorem exactKva : RuleExact "7.2.105" (kimRule "kva") kvaSpec := by
  constructor
  · intro q
    by_cases h : q.right.kind = .atAffix <;> cases t : startsTH q.right <;>
      simp [kim_iff,interrogative_iff,kvaSpec,h,t]
  · exact ⟨⟨[],kakim,atWord,"kva".toList⟩,by decide⟩
  · exact ⟨⟨[],kim,insSg,"kva".toList⟩,by decide⟩

end Panini.Certified.PronounChanges
