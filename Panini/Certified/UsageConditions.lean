import Panini.RuleExact

/-!
# Usage-conditioned local analyses

The Kāśikā distinguishes what occurs from what does not occur even
within the same grammatical environment. For 2.4.39 it explicitly
rejects replacing bahulam with anyatarasyām. We use the evidence
convention of Certified.NominalBases. A query is about possible
analyses **of transmitted readings**, relative to the independent
citations supplied. A key identifies a construction including lexical
senses, syntactic context, locus and textual tradition. Readings of
other loci cannot supply a missing variant. Absence of a witness means
lack of evidence in that collection, never a universal claim about
Sanskrit. Completeness for a tradition presupposes its complete evidence.

The witnesses are sound strings in SLP1 at a stated comparison stage,
with phonological alternations outside the comparison independently
undone. They contain no rule decisions. Frames give the surrounding
material at that stage. The same search accepts any number of readings
and returns all compatible analyses, including phonologically
indistinguishable ones. No reconstruction of a unique history from
a surface form is intended.
-/

namespace Panini.Certified.UsageConditions

abbrev Sounds := List Char
def w (s : String) := s.toList

structure Record where
  key : String
  left : Sounds
  right : Sounds
  texts : List (String × Sounds)

def seen (r : Record) (s : Sounds) :=
  r.texts.contains (r.key, r.left ++ s ++ r.right)

def Cited (r : Record) (s : Sounds) :=
  ∃ p ∈ r.texts, p.1 = r.key ∧ p.2 = r.left ++ (s ++ r.right)

theorem seen_iff (r : Record) (s : Sounds) : seen r s ↔ Cited r s := by
  simp only [seen,Cited,List.contains_iff,List.append_assoc]
  constructor
  · intro h
    exact ⟨_,h,rfl,rfl⟩
  · rintro ⟨⟨k,t⟩,h,rfl,rfl⟩
    exact h

/-! ## Case selection in the Veda

The supplied paradigm gives ordinary inflected padas before external
sandhi for the same lexeme, number, gender and register. These three
rows suffice for both comparisons. The sense is the independently
given role in the construction, not an observed case. A dative
paraphrase in a commentary does not add that reading to a particular
recension. We take 62 in the forward direction of the Kāśikā's main
sentence. Its converse is the separate *vaktavyā* supplement. We do
not adopt the Nyāsa's additional locative construction. For 63 we
follow the Nyāsa's devapūjā identification of yaj.
-/

inductive Meaning where | dative | means | other
  deriving DecidableEq
inductive Row where | third | fourth | sixth | other
  deriving DecidableEq

structure Nominal where
  vedic : Bool
  expressed : Bool
  meaning : Meaning
  verb : String
  instrumental : Sounds
  dative : Sounds
  genitive : Sounds
  record : Record
  proposed : Row

def casesFor (r : Record) (row : Row) (ordinary gen : Sounds) (out : Row) :=
  [(row,ordinary),(.sixth,gen)].any fun p => p.1 == out && seen r p.2

theorem casesFor_iff (r : Record) (row : Row) (a b : Sounds) (out : Row) :
    casesFor r row a b out ↔
    (out = row ∧ Cited r a) ∨ (out = .sixth ∧ Cited r b) := by
  simp [casesFor,seen_iff,eq_comm (a := out)]

def recipient (q : Nominal) :=
  q.vedic && !q.expressed && q.meaning == .dative &&
    casesFor q.record .fourth q.dative q.genitive q.proposed

def RecipientSpec (q : Nominal) :=
  q.vedic ∧ q.expressed = false ∧ q.meaning = .dative ∧
    ((q.proposed = .fourth ∧ Cited q.record q.dative) ∨
     (q.proposed = .sixth ∧ Cited q.record q.genitive))

private def moon : Nominal :=
  ⟨true,false,.dative,"",w "candramasA",w "candramase",w "candramasaH",
   ⟨"moon",w "puruzamfgaH ",[],[("moon",w "puruzamfgaH candramasaH")]⟩,.sixth⟩

-- coverage: 2.3.62 | exactRecipient | For a Vedic dative sense admit the cited genitive or dative reading without freely interchanging them.
-- reading: 2.3.62 | exactRecipient | Kāśikā main rule before the converse vārttika, with bahulam constrained by actual usage. | Unexpressed meaning, Vedic register, independent nominal paradigm at the given number and citations for the construction. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.62.htm
theorem exactRecipient : RuleExact "2.3.62" recipient RecipientSpec := by
  refine ⟨?_,⟨moon,by decide⟩,⟨{moon with proposed := .fourth},by decide⟩⟩
  intro q
  simp [recipient,RecipientSpec,casesFor_iff,and_assoc]

def offering (q : Nominal) :=
  q.vedic && !q.expressed && q.verb == "yaj-devapūjā" && q.meaning == .means &&
    casesFor q.record .third q.instrumental q.genitive q.proposed

def OfferingSpec (q : Nominal) :=
  q.vedic ∧ q.expressed = false ∧ q.verb = "yaj-devapūjā" ∧ q.meaning = .means ∧
    ((q.proposed = .third ∧ Cited q.record q.instrumental) ∨
     (q.proposed = .sixth ∧ Cited q.record q.genitive))

private def ghee : Nominal :=
  ⟨true,false,.means,"yaj-devapūjā",w "Gftena",w "GftAya",w "Gftasya",
   ⟨"Kāśikā",[],w " yajate",[("Kāśikā",w "Gftasya yajate"),("Kāśikā",w "Gftena yajate")]⟩,.sixth⟩

-- coverage: 2.3.63 | exactOffering | Select the attested genitive or instrumental for the unexpressed means of Vedic sacrificial yaj.
-- reading: 2.3.63 | exactOffering | Kāśikā on both outcomes with inherited bahulam, Nyāsa on the worship sense. | Verb sense, role and expression, register, corresponding inflectional rows and independent citations for this construction. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.63.htm
theorem exactOffering : RuleExact "2.3.63" offering OfferingSpec := by
  refine ⟨?_,⟨ghee,by decide⟩,⟨{ghee with vedic := false},by decide⟩⟩
  intro q
  simp [offering,OfferingSpec,casesFor_iff,and_assoc]

example : offering {ghee with proposed := .third} ∧
    ¬offering {ghee with proposed := .fourth} := by decide

/-! ## The Vedic substitution for ad

Compare the lexical radical after reversing independent grade and
consonant sandhi, leaving any actual loss of the penultimate visible.
Thus attested sagdhi has the reduced radical ghs before voicing and
loss of s. The normal applicability of 6.4.100 is a separately
determined property of the following material. Bahulam also accounts
for the exceptional survival of a in ghastām. Retain the distinction
between supplying ghasḷ itself and protecting its penultimate.
-/

inductive Edit where | keepAd | substitute | protectPenultimate
  deriving DecidableEq

structure Eating where
  vedic : Bool
  root : String
  ardha : Bool
  deletionContext : Bool
  record : Record
  action : Edit

def replaceAd (q : Eating) :=
  q.vedic && q.ardha && q.root == "ad" &&
  (if q.deletionContext then
     [(Edit.keepAd,"ad"),(.substitute,"Gs"),(.protectPenultimate,"Gas")]
   else [(.keepAd,"ad"),(.substitute,"Gas")]).any
     fun p => p.1 == q.action && seen q.record (w p.2)

def EatingSpec (q : Eating) :=
  q.vedic ∧ q.ardha ∧ q.root = "ad" ∧
  ((q.action = .keepAd ∧ Cited q.record (w "ad")) ∨
   (q.action = .substitute ∧
     Cited q.record (if q.deletionContext then w "Gs" else w "Gas")) ∨
   (q.action = .protectPenultimate ∧ q.deletionContext ∧ Cited q.record (w "Gas")))

private def ghastam : Eating :=
  ⟨true,"ad",true,true,⟨"VS 21.43",[],w "tAm",[("VS 21.43",w "GastAm")]⟩,.protectPenultimate⟩

-- coverage: 2.4.39 | exactEating | In the Vedic ārdhadhātuka domain check ad or its replacement ghasḷ and distinguish exceptional retention of the penultimate.
-- reading: 2.4.39 | exactEating | Kāśikā on ghastām, sagdhi and nonreplacement, retaining the additional effect of bahulam. | Root, affix domain, ordinary deletion environment and independently normalized Vedic sound evidence. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactEating : RuleExact "2.4.39" replaceAd EatingSpec := by
  refine ⟨?_,⟨ghastam,by decide⟩,⟨{ghastam with action := .substitute},by decide⟩⟩
  intro q
  cases h : q.deletionContext <;> cases e : q.action <;>
    simp [replaceAd,EatingSpec,h,e,seen_iff,and_assoc]

/-!
## Śap and its two zero substitutes

The Kāśikā gives the two *reversals* at each rule, leaving the
ordinary distributions to 72 and 75. Compare the stem just after
reduplication and marker removal, before inflectional sandhi.
The base is the stem without the target śap, and copy is its
independently predicted reduplicative syllable (6.1.10 and chapter
7), not a claim that the citation actually has it. Undo independent
grade and sandhi in comparing these pieces. A zero with the copy
diagnoses ślu, one without it luk. Thus in dāti of the Nyāsa a
single dā, not dadā, remains. Denial of one zero operation does
not by itself imply retention of a.
-/

inductive Mode where | keep | luk | slu
  deriving DecidableEq
inductive Class where | adadi | juhotyadi | other
  deriving DecidableEq

structure Theme where
  vedic : Bool
  affix : String
  group : Class
  base : Sounds
  copy : Sounds
  record : Record
  result : Mode

def realization (q : Theme) : Mode → Sounds
  | .keep => q.base ++ ['a']
  | .luk => q.base
  | .slu => q.copy ++ q.base

def reverseTheme (group : Class) (mode : Mode) (q : Theme) :=
  q.vedic && q.affix == "śap" && !q.copy.isEmpty &&
    ((q.group == group) != (q.result == mode)) && seen q.record (realization q q.result)

def Supported (q : Theme) :=
  (q.result = .keep ∧ Cited q.record (q.base ++ ['a'])) ∨
  (q.result = .luk ∧ Cited q.record q.base) ∨
  (q.result = .slu ∧ Cited q.record (q.copy ++ q.base))

def Reversal (group : Class) (mode : Mode) (q : Theme) :=
  q.vedic ∧ q.affix = "śap" ∧ q.copy ≠ [] ∧
    ((q.group = group ∧ q.result ≠ mode) ∨
     (q.group ≠ group ∧ q.result = mode)) ∧ Supported q

theorem reverse_iff (g : Class) (m : Mode) (q : Theme) :
    reverseTheme g m q ↔ Reversal g m q := by
  have e : seen q.record (realization q q.result) ↔ Supported q := by
    cases h : q.result <;> simp [Supported,realization,seen_iff,h]
  by_cases a : q.group = g <;> by_cases b : q.result = m <;>
    simp only [reverseTheme,Reversal,Bool.and_eq_true,e] <;> simp [a,b,and_assoc]
  have u : (q.group == g) = false := by simp [a]
  have v : (q.result == m) = false := by simp [b]
  simp [u,v]

private def hanati : Theme :=
  ⟨true,"śap",.adadi,w "han",w "ja",⟨"RV 8.89.3",[],w "ti",[("RV 8.89.3",w "hanati")]⟩,.keep⟩
private def dati : Theme :=
  ⟨true,"śap",.juhotyadi,w "dA",w "da",⟨"dāti",[],w "ti",[("dāti",w "dAti")]⟩,.luk⟩

-- coverage: 2.4.73 | exactLuk | Admit attested Vedic failure of śap luk in adādi or its presence elsewhere.
-- reading: 2.4.73 | exactLuk | Kāśikā on reversals of 72, identifying ślu separately by its reduplicative effect. | Register, actual class and affix, stem and predicted syllable, normalized citations at the locus and proposed outcome. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactLuk : RuleExact "2.4.73" (reverseTheme .adadi .luk) (Reversal .adadi .luk) := by
  exact ⟨reverse_iff _ _,⟨hanati,by decide⟩,⟨{hanati with result := .slu},by decide⟩⟩

-- coverage: 2.4.76 | exactSlu | Admit cited failure of ślu in juhotyādi or actual ślu elsewhere in the Veda.
-- reading: 2.4.76 | exactSlu | Kāśikā on reversals of 75, Nyāsa on the contrasting effects of luk and ślu. | Class and śap analysis, register, stem and independent reduplicative phonology, normalized text readings and proposed mode. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.76.htm
theorem exactSlu : RuleExact "2.4.76" (reverseTheme .juhotyadi .slu) (Reversal .juhotyadi .slu) := by
  exact ⟨reverse_iff _ _,⟨dati,by decide⟩,⟨{dati with result := .keep},by decide⟩⟩

/-- For yaṅ the trigger is the actual ac suffix of pacādi, never a
generic vowel. The second kind of luk is independent of any following
suffix and is witnessed at the intensive stem before later endings.
The supplied radical includes its independently predicted reduplication
in either reading. Neither route has a register restriction. -/
inductive Route where | dependent | independent | retain
  deriving DecidableEq

structure Intensive where
  target : String
  following : Option String
  radical : Sounds
  record : Record
  result : Route

def intensive (q : Intensive) :=
  q.target == "yaṅ" &&
  if q.following == some "ac" then q.result == .dependent
  else [(Route.independent,[]),(.retain,['y','a'])].any fun p =>
    q.result == p.1 && seen q.record (q.radical ++ p.2)

def IntensiveSpec (q : Intensive) :=
  q.target = "yaṅ" ∧
  ((q.following = some "ac" ∧ q.result = .dependent) ∨
   (q.following ≠ some "ac" ∧
    ((q.result = .independent ∧ Cited q.record q.radical) ∨
     (q.result = .retain ∧ Cited q.record (q.radical ++ ['y','a'])))))

private def lap : Intensive :=
  ⟨"yaṅ",none,w "lAlap",⟨"bird",[],w "Iti",[("bird",w "lAlapIti")]⟩,.independent⟩

-- coverage: 2.4.74 | exactIntensive | Assign ac-conditioned yaṅ luk and separately recognize usage-governed independent luk or retention in both registers.
-- reading: 2.4.74 | exactIntensive | Kāśikā with Nyāsa on ac as the suffix and Tattvabodhinī on spontaneous elision. | Actual yaṅ and pending suffix analysis, normalized intensive radical, context-specific attestations and proposed derivational route. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.74.htm
theorem exactIntensive : RuleExact "2.4.74" intensive IntensiveSpec := by
  refine ⟨?_,⟨lap,by decide⟩,⟨{lap with result := .retain},by decide⟩⟩
  intro q
  by_cases h : q.following = some "ac" <;> simp [intensive,IntensiveSpec,h,seen_iff]

end Panini.Certified.UsageConditions
