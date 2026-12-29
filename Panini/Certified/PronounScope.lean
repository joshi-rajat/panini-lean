import Panini.RuleExact
import Panini.Labels
import Panini.Indeclinables
import Panini.Substitution

/-!
# Local designations and scope in the first pāda

A positive answer means that the particular sūtra contributes the specified
designation, permission or prohibition. A negative answer leaves other rules
free to act. In particular absence of a license is distinct from prohibition.
Inputs are grammatical analyses before the operation in question. We use
lexical identity with its markers throughout.
Numbering follows the 3983-entry text. The commentary for each reading is
the Kāśikāvṛtti in the Puṣpā transcription linked at the theorem.
-/
namespace Panini.Certified.PronounScope

open Labels

/-! ## Identity and edge conditions

Root and Affix are exhaustive partitions for these tests. Their residual
classes include all other roots and affixes, including any homophones.
The four dā and two dhā identities are those accepted even when a dictionary
citation does not literally end in ā. The program instead tests membership
in the two families and removes the two exclusions.
-/

def ghuRoots (r : Root) : Prop :=
  r = .«ḍudāñ» ∨ r = .«dāṇ» ∨ r = .«do» ∨ r = .«deṅ» ∨
  r = .«ḍudhāñ» ∨ r = .«dheṭ»

-- coverage: 1.1.20 | exactGhu | Ghu includes the four dā and two dhā roots and excludes both dāp and daip.
-- reading: 1.1.20 | exactGhu | Kāśikā on the six lexical identities, including do and deṅ. | The caller supplies Dhātupāṭha identity in the exhaustive Root partition. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactGhu : RuleExact "1.1.20" ghu ghuRoots := by
  constructor
  · intro r
    rw [ghu_iff]
    simp [ghuRoots]
  · exact ⟨.«deṅ», rfl⟩
  · exact ⟨.daip, rfl⟩

/-- The caller has an instruction referring to an initial or final unit.
The unit identifiers can denote sounds, syllables or larger units, with
any necessary features. The action can replace a unit by any sequence,
including the empty sequence. Its other conditions are external. We ask
for the *transfer* of this instruction. Ordinary use on longer domains
lies outside the inquiry. The two edge instructions can fail to commute. -/
inductive Edge where
  | initial | final
  deriving DecidableEq

structure Transfer where
  side : Edge
  domain : List Nat
  action : Nat → List Nat
  result : List Nat

def transferRun (q : Transfer) : Bool :=
  let i := match q.side with
    | .initial => 0
    | .final => q.domain.length - 1
  q.domain.length == 1 &&
    match q.domain[i]? with
    | none => false
    | some x => q.result == q.domain.take i ++ q.action x ++ q.domain.drop (i+1)

def transferred (q : Transfer) : Prop :=
  ∃ x, q.domain = [x] ∧ q.result = q.action x

-- coverage: 1.1.21 | exactTransfer | Either edge instruction transfers to the sole unit with precisely its prescribed result.
-- reading: 1.1.21 | exactTransfer | Kāśikā on ādyantavad, separately for each edge. Ordinary longer inputs receive no singleton transfer. | An applicable edge instruction with its action and an ordered domain of units are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactTransfer : RuleExact "1.1.21" transferRun transferred := by
  constructor
  · rintro ⟨e, xs, f, ys⟩
    match xs with
    | [] => simp [transferRun, transferred]
    | [x] => cases e <;> simp [transferRun, transferred]
    | x :: y :: zs => simp [transferRun, transferred]
  · exact ⟨⟨.final, [2], fun x => [x, x], [2, 2]⟩, rfl⟩
  · exact ⟨⟨.initial, [1, 2], fun x => [x], [1, 2]⟩, rfl⟩

def tagged (tag : AffixLabel) (a : Affix) : Bool := affixLabel a == some tag

def ghaPair (a : Affix) : Prop := a = .tarap ∨ a = .tamap

-- coverage: 1.1.22 | exactGha | Gha designates exactly tarap and tamap.
-- reading: 1.1.22 | exactGha | Kāśikā on affix identity with indicatory letters. | The Affix partition includes every other suffix in its residual class. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactGha : RuleExact "1.1.22" (tagged .gha) ghaPair := by
  constructor
  · intro a
    simp only [tagged, beq_iff_eq, gha_iff, ghaPair]
  · exact ⟨.tarap, rfl⟩
  · exact ⟨.kta, rfl⟩

/-! ## Numeral labels

Stem distinguishes ordinary lexical numerals (already available) from
the extension by 1.1.23. No supplementary vārttika about ardha compounds
is included in that extension. A derived stem carries the actual suffix
identity along with its sound. The homonymous nonnumeral kṛt ḍati thus
does not enter the class. Compare the Nyāsa on pati and kati at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.25.htm .
-/

def additional (s : Stem) : Prop :=
  s = .bahu .number ∨ s = .gana .number ∨
  (∃ xs, s = .vatup xs) ∨ (∃ xs, s = .dati .taddhita xs)

def numeral (s : Stem) : Prop :=
  (∃ x xs, s = .ordinaryNumeral x xs) ∨ additional s

theorem numeral_iff (s : Stem) : samkhya s = true ↔ numeral s := by
  rw [samkhya_iff, from23_iff]
  rfl

-- coverage: 1.1.23 | exactAdditional | Saṃkhyā is extended to numeral bahu and gaṇa and derivatives ending in vatup or taddhita ḍati.
-- reading: 1.1.23 | exactAdditional | Kāśikā on the sūtra proper, excluding size and group senses. | Stem identifies the lexical item, sense and suffix origin. Ordinary numerals are independent of this extension. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactAdditional : RuleExact "1.1.23" from23 additional := by
  constructor
  · exact from23_iff
  · exact ⟨.gana .number, rfl⟩
  · exact ⟨.gana .other, rfl⟩

def finalSat (s : Stem) : Prop :=
  numeral s ∧ ∃ xs last, original s = xs ++ [last] ∧ (last = .«ṣ» ∨ last = .n)

-- coverage: 1.1.24 | exactFinalSat | Ṣaṭ by original final ṣ or dental n requires a numeral, with the extension of 1.1.23 included.
-- reading: 1.1.24 | exactFinalSat | Kāśikā on the aupadeśika final, excluding later acquired n. | Stem identifies ordinary numeral status and underlying segments before inflection. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactFinalSat : RuleExact "1.1.24" from24 finalSat := by
  constructor
  · intro s
    rw [from24_iff, numeral_iff]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro (⟨xs,h⟩ | ⟨xs,h⟩)
      · exact ⟨xs, .«ṣ», h, .inl rfl⟩
      · exact ⟨xs, .n, h, .inr rfl⟩
    · rintro ⟨xs, _, h, rfl | rfl⟩
      · exact .inl ⟨xs,h⟩
      · exact .inr ⟨xs,h⟩
  · exact ⟨.ordinaryNumeral .p [.a,.«ñ»,.c,.a,.n], rfl⟩
  · exact ⟨.ordinaryNumeral .«ś» [.a,.t,.a], rfl⟩

def datiSat (s : Stem) : Prop :=
  numeral s ∧ ∃ kind body, s = .dati kind body

-- coverage: 1.1.25 | exactDatiSat | A numeral ending in ḍati also receives ṣaṭ, excluding the homonymous kṛt analysis.
-- reading: 1.1.25 | exactDatiSat | Kāśikā with the inherited saṃkhyā condition and Nyāsa distinction of suffixes. | Stem records the suffix identity and the underlying formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactDatiSat : RuleExact "1.1.25" from25 datiSat := by
  constructor
  · intro s
    rw [from25_iff]
    constructor
    · rintro ⟨xs,rfl⟩
      exact ⟨.inr (.inr (.inr (.inr ⟨xs,rfl⟩))), .taddhita, xs, rfl⟩
    · rintro ⟨h, k, xs, rfl⟩
      cases k with
      | taddhita => exact ⟨xs, rfl⟩
      | krt => simp [numeral, additional] at h
  · exact ⟨.dati .taddhita [.k], rfl⟩
  · exact ⟨.dati .krt [.p], rfl⟩

def nisthaPair (a : Affix) : Prop := a = .kta ∨ a = .ktavatu

-- coverage: 1.1.26 | exactNistha | Niṣṭhā designates precisely kta and ktavatu.
-- reading: 1.1.26 | exactNistha | Kāśikā on the two affixes with their markers. | The Affix partition includes every other suffix in its residual class. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactNistha : RuleExact "1.1.26" (tagged .nistha) nisthaPair := by
  constructor
  · intro a
    simp only [tagged, beq_iff_eq, nistha_iff, nisthaPair]
  · exact ⟨.ktavatu, rfl⟩
  · exact ⟨.tamap, rfl⟩

/-! ## The sarvādi rule and the compound restrictions

A `Carrier` is the object of the particular designation inquiry. It may
be a member (e.g. for akac) or a whole formation (e.g. for inflection).
The list runs through its analysed constituents to the last one. The
tadanta reading allows any length, including a single constituent. The
empty list is treated as no candidate. Each lexical key identifies
a particular sense and accent. Derivatives
with the defining ḍatarac and ḍatamac suffixes are keyed by those suffixes,
including katara and katama respectively. We follow the two accentual
readings of tva meaning “other”. This excludes the variant tvad. The pūrva group
is entered for vyavasthā, sva outside the kin and property denotations,
antara in its exterior and garment readings (the gaṇa excludes puri).
The final u of the citation bhavatu is retained in the key. Other senses
have their own distinct keys. Explicit naming and subordinate uses such
as a man named Sarva or the sarva in atisarva are excluded, following
the Nyāsa at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.27.htm .
The role belongs to the lexical analysis before application of the
separate rules on containing constructions.
-/

def sarvadi : List String :=
  ["sarva", "viśva", "ubha", "ubhaya", "ḍatarac", "ḍatamac", "itara",
   "anya", "anyatara", "tva/udātta", "tva/anudātta", "nema", "sama/all",
   "sima", "pūrva/relative", "para/relative", "avara/relative",
   "dakṣiṇa/relative", "uttara/relative", "apara/relative", "adhara/relative",
   "sva/own", "antara/exterior", "antara/lowerGarment", "tyad", "tad",
   "yad", "etad", "idam", "adas", "eka", "dvi", "yuṣmad", "asmad",
   "bhavatu", "kim"]

inductive Role where
  | direct | name | subordinate
  deriving DecidableEq

structure Carrier where
  parts : List String
  role : Role

def byGana (w : Carrier) : Bool :=
  w.role == .direct && match w.parts.getLast? with
  | some key => sarvadi.contains key
  | none => false

def memberEnd (w : Carrier) : Prop :=
  w.role ≠ .name ∧ w.role ≠ .subordinate ∧
  ∃ key ∈ sarvadi, ∃ earlier, w.parts = earlier ++ [key]

-- coverage: 1.1.27 | exactSarvadi | Sarvādi designation covers gaṇa members and tadanta formations, excluding names and subordinate uses.
-- reading: 1.1.27 | exactSarvadi | Kāśikā on the gaṇa with two tva accents, the tadanta explanation under 1.1.29 and the Nyāsa role restrictions. | Upstream lexical keys include sense, accent and any defining suffix. The constituent analysis and semantic role are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactSarvadi : RuleExact "1.1.27" byGana memberEnd := by
  constructor
  · intro w
    have h : w.role = .direct ↔ w.role ≠ .name ∧ w.role ≠ .subordinate := by
      cases w.role <;> decide
    simp only [byGana, Bool.and_eq_true, beq_iff_eq, h, memberEnd,
      ← List.getLast?_eq_some_iff, and_assoc]
    cases w.parts.getLast? <;> simp [List.contains_iff]
  · exact ⟨⟨["parama", "sarva"], .direct⟩, rfl⟩
  · exact ⟨⟨["ati", "sarva"], .subordinate⟩, rfl⟩

inductive Expression where
  | compounded | expanded
  deriving DecidableEq

/-- Each construction records its actual source. In particular the direction
words of 2.2.26 must form the bahuvrīhi *under that rule*. A privative
or possessive formation with direction words, and a repetition treated
analogously to a bahuvrīhi, are different. The instrumental analysis retains
the source of a possible compound even in its expanded paraphrase. -/
inductive Construction where
  | directions226 | otherBahu | byAnalogy
  | instrumental (source : Nat) (expression : Expression)
  | dvandva | other
  deriving DecidableEq

inductive Task where
  | changeJas | akac | other
  deriving DecidableEq

/-- For instrumental analyses the source number is the sūtra within
2.1, so 31 and 32 designate distinct constructions. The history records
earlier constructions of this very candidate. It does not list unrelated
members. For an internal designation inquiry, the governing construction
is the relevant containing formation. -/
structure Site where
  word : Carrier
  current : Construction
  history : List Construction
  task : Task

/-- The proposed answer is the *complete* local set of options, in canonical
order. [true] grants, [false] prohibits, [false,true] offers both.
A rule outside its scope issues no event, even a prohibitive one. -/
structure Claim (α : Type) where
  site : α
  answer : List Bool

def responds {α : Type} (guard : α → Bool) (choices : List Bool) (q : Claim α) :=
  guard q.site && q.answer == choices

theorem responds_iff {α : Type} (guard : α → Bool) (xs : List Bool) (q : Claim α) :
    responds guard xs q = true ↔ guard q.site = true ∧ q.answer = xs := by
  simp [responds]

def directional (s : Site) := byGana s.word && s.current == .directions226

def directionSpec (q : Claim Site) : Prop :=
  memberEnd q.site.word ∧ q.site.current = .directions226 ∧ q.answer = [false,true]

private def compass (k : Construction) : Site :=
  ⟨⟨["uttara/relative","pūrva/relative"], .direct⟩, k, [], .other⟩

-- coverage: 1.1.28 | exactDirections | Exactly a directional bahuvrīhi prescribed by 2.2.26 permits both statuses for a sarvādi candidate.
-- reading: 1.1.28 | exactDirections | Kāśikā on diksamāsa, excluding a dvandva, merely analogous repetition, and other bahuvrīhis. | The qualified lexicon, candidate and governing construction are supplied. No restriction to jas. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactDirections : RuleExact "1.1.28" (responds directional (Indeclinables.vibhasa true false)) directionSpec := by
  constructor
  · intro q
    simp only [responds_iff, directional, Bool.and_eq_true, exactSarvadi.iff_spec,
      beq_iff_eq, Indeclinables.vibhasa_in_scope, directionSpec, and_assoc]
  · exact ⟨⟨compass .directions226, [false,true]⟩, rfl⟩
  · exact ⟨⟨compass .byAnalogy, [false,true]⟩, rfl⟩

/-- The special directional option supersedes the general prohibition on
the current compound. The repeated bahuvrīhi in 1.1.29 retains a prior
bahuvrīhi, even inside a later dvandva. Compare the Nyāsa on
vastrāntaravasanāntarāḥ in
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.29.htm .
Here otherBahu denotes the *entire* residual class of actual bahuvrīhis,
including those with readings other than possession. -/
def priorBahu : Construction → Bool
  | .directions226 | .otherBahu => true
  | _ => false

def bahuBlock (s : Site) : Bool :=
  byGana s.word && (s.current == .otherBahu || s.history.any priorBahu)

def bahuSpec (q : Claim Site) : Prop :=
  memberEnd q.site.word ∧
  (q.site.current = .otherBahu ∨ .directions226 ∈ q.site.history ∨
    .otherBahu ∈ q.site.history) ∧ q.answer = [false]

theorem prior_iff (cs : List Construction) :
    cs.any priorBahu = true ↔ .directions226 ∈ cs ∨ .otherBahu ∈ cs := by
  have hb (k : Construction) :
      priorBahu k = true ↔ k = .directions226 ∨ k = .otherBahu := by
    cases k <;> simp [priorBahu]
  simp only [List.any_eq_true, hb, and_or_left, exists_or]
  simp

-- coverage: 1.1.29 | exactBahuBlock | Sarvādi designation is prohibited in a nonexceptional bahuvrīhi and retained as prohibited from a previous bahuvrīhi.
-- reading: 1.1.29 | exactBahuBlock | Kāśikā on the repeated bahuvrīhi including bhūtapūrva, with 1.1.28 governing current direction compounds. | The candidate, construction and prior history are supplied. Analogy alone is outside both rules. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactBahuBlock : RuleExact "1.1.29" (responds bahuBlock [false]) bahuSpec := by
  constructor
  · intro q
    simp only [responds_iff, bahuBlock, Bool.and_eq_true, exactSarvadi.iff_spec,
      beq_iff_eq, Bool.or_eq_true, prior_iff, bahuSpec, and_assoc]
  · exact ⟨⟨{ compass .dvandva with history := [.otherBahu] }, [false]⟩, rfl⟩
  · exact ⟨⟨compass .directions226, [false]⟩, rfl⟩

def thirdBlock (s : Site) : Bool :=
  byGana s.word && match s.current with
  | .instrumental origin _ => origin == 31
  | _ => false

def thirdSpec (q : Claim Site) : Prop :=
  memberEnd q.site.word ∧
  (q.site.current = .instrumental 31 .compounded ∨
    q.site.current = .instrumental 31 .expanded) ∧ q.answer = [false]

-- coverage: 1.1.30 | exactThirdBlock | The prohibition covers the 2.1.31 third-case compound and its uncontracted paraphrase, excluding other instrumental constructions.
-- reading: 1.1.30 | exactThirdBlock | Kāśikā on repeated samāsa and the precise reference to 2.1.31, excluding 2.1.32. | The instrumental source and expression, grammatical analysis and qualified lexicon are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactThirdBlock : RuleExact "1.1.30" (responds thirdBlock [false]) thirdSpec := by
  constructor
  · rintro ⟨⟨w, k, past, task⟩, xs⟩
    cases k with
    | instrumental origin style =>
      cases style <;> simp [responds, thirdBlock, thirdSpec, exactSarvadi.iff_spec, and_assoc]
    | _ => simp [responds, thirdBlock, thirdSpec]
  · exact ⟨⟨⟨⟨["pūrva/relative"], .direct⟩, .instrumental 31 .expanded, [], .other⟩,
      [false]⟩, rfl⟩
  · exact ⟨⟨⟨⟨["yuṣmad"], .direct⟩, .instrumental 32 .expanded, [], .akac⟩,
      [false]⟩, rfl⟩

/-- Applied after the jas exception, 1.1.31 still prohibits e.g. akac
in a dvandva even when jas follows. The exception in 1.1.32 can vary
the dvandva prohibition alone. An independent earlier bahuvrīhi
prohibition is not lifted by it. -/
def coordinate (s : Site) : Bool := byGana s.word && s.current == .dvandva

def coordBlock (s : Site) := coordinate s && s.task != .changeJas

def coordSpec (q : Claim Site) : Prop :=
  memberEnd q.site.word ∧ q.site.current = .dvandva ∧
  q.site.task ≠ .changeJas ∧ q.answer = [false]

private def pairSite (t : Task) : Site :=
  ⟨⟨["ḍatarac","ḍatamac"], .direct⟩, .dvandva, [], t⟩

-- coverage: 1.1.31 | exactDvandva | The dvandva prohibition on sarvādi designation remains for every task other than the jas operation.
-- reading: 1.1.31 | exactDvandva | Kāśikā with the 1.1.32 exception understood, including the akac counterexample. | Supplied candidate and lexicon, compound type and operation seeking designation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactDvandva : RuleExact "1.1.31" (responds coordBlock [false]) coordSpec := by
  constructor
  · intro q
    simp [responds, coordBlock, coordinate, exactSarvadi.iff_spec, coordSpec, and_assoc]
  · exact ⟨⟨pairSite .akac, [false]⟩, rfl⟩
  · exact ⟨⟨pairSite .changeJas, [false]⟩, rfl⟩

def coordOption (s : Site) :=
  coordinate s && s.task == .changeJas && !s.history.any priorBahu

def coordOptionSpec (q : Claim Site) : Prop :=
  memberEnd q.site.word ∧ q.site.current = .dvandva ∧ q.site.task = .changeJas ∧
  .directions226 ∉ q.site.history ∧ .otherBahu ∉ q.site.history ∧
  q.answer = [false,true]

-- coverage: 1.1.32 | exactJasDvandva | A sarvādi dvandva permits both statuses for work on jas unless an earlier bahuvrīhi prohibition survives.
-- reading: 1.1.32 | exactJasDvandva | Kāśikā on jas as the object of the operation with bhūtapūrva from 1.1.29 as explained in the Nyāsa. | The candidate and lexicon, operation, governing construction and its history are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactJasDvandva : RuleExact "1.1.32" (responds coordOption (Indeclinables.vibhasa true false)) coordOptionSpec := by
  constructor
  · intro q
    simp only [responds_iff, coordOption, coordinate, Bool.and_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true,
      exactSarvadi.iff_spec, beq_iff_eq, prior_iff, not_or, coordOptionSpec,
      Indeclinables.vibhasa_in_scope, and_assoc]
  · exact ⟨⟨pairSite .changeJas, [false,true]⟩, rfl⟩
  · exact ⟨⟨{pairSite .changeJas with history := [.otherBahu]}, [false,true]⟩, rfl⟩

/-! ## Independent lexical options for work on jas

The dvandva condition has ceased to be inherited. These events report
the lexical option itself, before combination with restrictions from
a containing construction. A supplied analysis identifies the queried
prātipadika, with gender-specific inflection abstracted away. The two
constructors distinguish the actual tayap analysis (including an ādeśa
treated as its original) from all remaining analyses by citation key.
`tayap "ubha"` identifies ubhaya. Its gaṇa entry is obligatory, so a
claim of this particular option is false. Compare the Nyāsa at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.33.htm .
-/

inductive Base where
  | stem (key : String)
  | tayap (origin : String)
  deriving DecidableEq

inductive Meaning where
  | relative (reference : Nat)
  | denotesKin | denotesProperty
  | exterior | lowerGarment | outerCover
  | other
  deriving DecidableEq

inductive FunctionInUse where
  | common | proper
  deriving DecidableEq

structure Reading where
  base : Base
  sense : Meaning
  naming : FunctionInUse
  task : Task

def vary (lex : Reading → Bool) (prior : Reading → Bool) (q : Claim Reading) : Bool :=
  q.site.task == .changeJas && lex q.site &&
    q.answer == Indeclinables.vibhasa true (prior q.site)

theorem vary_iff (lex prior : Reading → Bool) (q : Claim Reading) :
    vary lex prior q = true ↔ q.site.task = .changeJas ∧ lex q.site = true ∧
      q.answer = [false,true] := by
  simp [vary, Indeclinables.vibhasa_in_scope, and_assoc]

def firstGroup (r : Reading) : Bool :=
  match r.base with
  | .stem key => ["prathama","carama","alpa","ardha","katipaya","nema"].contains key
  | .tayap origin => origin != "ubha"

def firstSpec (q : Claim Reading) : Prop :=
  q.site.task = .changeJas ∧
    (q.site.base = .stem "prathama" ∨ q.site.base = .stem "carama" ∨
     q.site.base = .stem "alpa" ∨ q.site.base = .stem "ardha" ∨
     q.site.base = .stem "katipaya" ∨ q.site.base = .stem "nema" ∨
     ∃ source, q.site.base = .tayap source ∧ source ≠ "ubha") ∧
    q.answer = [false,true]

private def jas (b : Base) (sense : Meaning)
    (status : FunctionInUse := .common) : Claim Reading :=
  ⟨⟨b, sense, status, .changeJas⟩, [false,true]⟩

-- coverage: 1.1.33 | exactFirstGroup | Both statuses for work on jas are offered for prathama, carama, alpa, ardha, katipaya, nema and tayap derivatives other than ubhaya.
-- reading: 1.1.33 | exactFirstGroup | Kāśikā with the Nyāsa restriction on ubhaya. Nema already has the designation, the other optional cases gain it. | Supplied stem identity or tayap history and the operation under consideration. The dvandva condition has lapsed. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactFirstGroup : RuleExact "1.1.33" (vary firstGroup (fun r => r.base == .stem "nema")) firstSpec := by
  constructor
  · intro q
    rw [vary_iff, firstSpec]
    cases h : q.site.base <;> simp [firstGroup, h]
  · exact ⟨jas (.tayap "dvi") .other, rfl⟩
  · exact ⟨jas (.tayap "ubha") .other, rfl⟩

def ordered (r : Reading) : Bool :=
  match r.base, r.sense with
  | .stem key, .relative _ =>
    r.naming == .common &&
      ["pūrva","para","avara","dakṣiṇa","uttara","apara","adhara"].contains key
  | _, _ => false

def orderedSpec (q : Claim Reading) : Prop :=
  q.site.task = .changeJas ∧
    (q.site.naming ≠ .proper ∧ (∃ point, q.site.sense = .relative point) ∧
      (q.site.base = .stem "pūrva" ∨ q.site.base = .stem "para" ∨
       q.site.base = .stem "avara" ∨ q.site.base = .stem "dakṣiṇa" ∨
       q.site.base = .stem "uttara" ∨ q.site.base = .stem "apara" ∨
       q.site.base = .stem "adhara")) ∧ q.answer = [false,true]

-- coverage: 1.1.34 | exactRelative | Jas work offers both statuses on precisely the seven pūrva words in a relative ordering and outside proper names.
-- reading: 1.1.34 | exactRelative | Kāśikā on vyavasthā as delimitation by reference to a standard and asaṃjñā as excluding conventional names. | Stem key, semantic reading with reference identifier, naming use and requested operation are provided. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactRelative : RuleExact "1.1.34" (vary ordered (fun _ => true)) orderedSpec := by
  constructor
  · intro q
    rw [vary_iff, orderedSpec]
    cases h : q.site.sense <;> cases k : q.site.base <;> simp [ordered, h, k]
    cases q.site.naming <;> simp
  · exact ⟨jas (.stem "uttara") (.relative 2), rfl⟩
  · exact ⟨jas (.stem "uttara") (.relative 2) .proper, rfl⟩

/-- In sve putrāḥ it is the head noun that names the sons. The adjective
sva does not itself denote the kinsmen in this example. The same applies
to the possessive reading with cattle. -/
def ownUse (r : Reading) : Bool :=
  r.base == .stem "sva" &&
    ![Meaning.denotesKin, .denotesProperty].contains r.sense

def ownSpec (q : Claim Reading) : Prop :=
  q.site.task = .changeJas ∧ q.site.base = .stem "sva" ∧
    q.site.sense ≠ .denotesKin ∧ q.site.sense ≠ .denotesProperty ∧
    q.answer = [false,true]

-- coverage: 1.1.35 | exactSva | Jas work offers both statuses for sva except when sva itself denotes kin or property.
-- reading: 1.1.35 | exactSva | Kāśikā on the distinction between naming kin or wealth and expressing possession. | The caller identifies the stem, what the word itself denotes and the operation seeking designation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactSva : RuleExact "1.1.35" (vary ownUse (fun _ => true)) ownSpec := by
  constructor
  · intro q
    simp [vary_iff, ownUse, ownSpec, not_or, and_assoc]
  · exact ⟨jas (.stem "sva") .other, rfl⟩
  · exact ⟨jas (.stem "sva") .denotesKin, rfl⟩

/-- This concerns the jas option in the sūtra. We follow the Nyāsa in
attaching the supplementary apuri qualification (antarāyāṃ puri, locative)
to the gaṇasūtra. We do not make the extended -tīya option part of 1.1.36.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.36.htm -/
def antaraUse (r : Reading) : Bool :=
  r.base == .stem "antara" && [Meaning.exterior, .lowerGarment].contains r.sense

def antaraSpec (q : Claim Reading) : Prop :=
  q.site.task = .changeJas ∧ q.site.base = .stem "antara" ∧
  (q.site.sense = .exterior ∨ q.site.sense = .lowerGarment) ∧
    q.answer = [false,true]

-- coverage: 1.1.36 | exactAntara | Jas work offers both statuses for antara only in the exterior or lower-garment reading.
-- reading: 1.1.36 | exactAntara | Kāśikā on bahiryoga and paridhānīya, excluding an intervening space and a covering garment. | The caller supplies stem, word sense and operation. The Nyāsa attaches apuri to the gaṇasūtra. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactAntara : RuleExact "1.1.36" (vary antaraUse (fun _ => true)) antaraSpec := by
  constructor
  · intro q
    simp [vary_iff, antaraUse, antaraSpec, and_assoc]
  · exact ⟨jas (.stem "antara") .lowerGarment, rfl⟩
  · exact ⟨jas (.stem "antara") .outerCover, rfl⟩

/-! ## Independent licenses for avyaya

The svarādi corpus is an upstream gaṇa including accent and special
entries. The second collection is made of actual contextual nipāta
analyses, allowing homophony with nonparticles. Keys identify
the complete lexical analysis. Either collection can supply a license
also obtainable by a separate rule. Downstream restrictions on particular
avyaya operations do not withdraw the designation.
-/

open Indeclinables

structure Occurrence where
  external : Lexicon
  key : String

def lexical (q : Occurrence) := lexicalAvyaya q.external q.key

def lexicalSpec (q : Occurrence) : Prop :=
  ∃ source ∈ [q.external.svaradi, q.external.nipata], q.key ∈ source

-- coverage: 1.1.37 | exactLexical | Avyaya is assigned on lexical grounds exactly by svarādi membership or contextual nipāta analysis.
-- reading: 1.1.37 | exactLexical | Kāśikā on two independent sources of designation. | The complete external gaṇa and contextual nipāta collection use keys distinguishing homophones, senses and accents. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactLexical : RuleExact "1.1.37" lexical lexicalSpec := by
  constructor
  · intro q
    simp [lexical, lexicalAvyaya_iff, lexicalSpec, or_and_right, exists_or]
  · exact ⟨⟨⟨["svar"], ["ca"]⟩, "ca"⟩, rfl⟩
  · exact ⟨⟨⟨["svar"], ["ca"]⟩, "vṛkṣa"⟩, rfl⟩

/-- A history is ordered from the innermost to the outermost analysis
at the stage of designation. A kṛt analysis records the instructed affix
after marker removal. Krt.other includes *all* suffixes other than the
three in 1.1.40. A later inflected final or external sandhi cannot turn
an affix into an m- or eC-final affix. -/
inductive Layer where
  | primary (affix : Krt)
  | compound (kind : Compound)
  | other

inductive Basis where
  | byFinal | byIdentity | byCompound
  deriving DecidableEq

def basis : Layer → Option Basis
  | .compound .avyayibhava => some .byCompound
  | .primary (.other xs) => if mej xs then some .byFinal else none
  | .primary _ => some .byIdentity
  | _ => none

def via (b : Basis) (steps : List Layer) : Bool :=
  (steps.getLast?.bind basis) == some b

theorem via_iff (b : Basis) (steps : List Layer) :
    via b steps = true ↔ ∃ last, (∃ rest, steps = rest ++ [last]) ∧ basis last = some b := by
  simp only [via, beq_iff_eq, ← List.getLast?_eq_some_iff]
  cases steps.getLast? <;> simp

/-- Only the class of the final matters. Thus ā in ktvā projects to a.
Tosun and kasun end in s once the markers have gone. -/
def affixEnd : Krt → Option Sound
  | .ktva => some .a
  | .tosun | .kasun => some .s
  | .other xs => xs.getLast?

def finalSpec (steps : List Layer) : Prop :=
  ∃ rest k, steps = rest ++ [.primary k] ∧
    ∃ last ∈ [Sound.m, .e, .o, .ai, .au], affixEnd k = some last

theorem basis_final (x : Layer) :
    basis x = some .byFinal ↔ ∃ k, x = .primary k ∧
      ∃ last ∈ [Sound.m, .e, .o, .ai, .au], affixEnd k = some last := by
  cases x with
  | other => simp [basis]
  | compound kind => cases kind <;> simp [basis]
  | primary k =>
    cases k with
    | other xs =>
      simp only [Layer.primary.injEq, exists_eq_left, basis, affixEnd]
      have hm := mej_iff xs
      simp [and_comm, or_and_right, and_or_left, exists_or] at hm
      cases h : mej xs <;> simp [h, and_comm, or_and_right, and_or_left, exists_or] at hm ⊢ <;>
        exact hm
    | _ => simp [basis, affixEnd, or_and_right, exists_or]

-- coverage: 1.1.39 | exactKrtFinal | By its ending a kṛt derivative is avyaya exactly when the instructed suffix ends in m, e, o, ai or au.
-- reading: 1.1.39 | exactKrtFinal | Kāśikā on the original final of the suffix itself, including the Vedic e examples and excluding later inflectional finals. | The formation history identifies the outer kṛt and supplies the affix after it deletion. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactKrtFinal : RuleExact "1.1.39" (via .byFinal) finalSpec := by
  constructor
  · intro steps
    simp only [via_iff, basis_final, finalSpec]
    constructor
    · rintro ⟨_, ⟨rest, h⟩, k, rfl, last⟩
      exact ⟨rest,k,h,last⟩
    · rintro ⟨rest,k,h,last⟩
      exact ⟨.primary k, ⟨rest,h⟩, k, rfl, last⟩
  · exact ⟨[.primary (.other [.s,.e])], rfl⟩
  · exact ⟨[.primary .ktva], rfl⟩

def identitySpec (steps : List Layer) : Prop :=
  ∃ rest, steps = rest ++ [.primary .ktva] ∨ steps = rest ++ [.primary .tosun] ∨
    steps = rest ++ [.primary .kasun]

theorem basis_named (x : Layer) :
    basis x = some .byIdentity ↔
    x = .primary .ktva ∨ x = .primary .tosun ∨ x = .primary .kasun := by
  cases x with
  | other => simp [basis]
  | compound kind => cases kind <;> simp [basis]
  | primary k => cases k <;> simp [basis] <;> split <;> simp

-- coverage: 1.1.40 | exactKrtIdentity | The named-suffix license for avyaya covers exactly formations ending in ktvā, tosun or kasun.
-- reading: 1.1.40 | exactKrtIdentity | Kāśikā on the three affix identities, independently of final sound. | The outermost affix is supplied by a licensed history, including the required Vedic context for tosun and kasun. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactKrtIdentity : RuleExact "1.1.40" (via .byIdentity) identitySpec := by
  constructor
  · intro steps
    simp only [via_iff, basis_named, identitySpec, and_or_left, exists_or]
    simp
  · exact ⟨[.primary .tosun], rfl⟩
  · exact ⟨[.primary .ktva, .other], rfl⟩

def compoundSpec (steps : List Layer) : Prop :=
  ∃ rest, steps = rest ++ [.compound .avyayibhava]

theorem basis_compound (x : Layer) :
    basis x = some .byCompound ↔ x = .compound .avyayibhava := by
  cases x with
  | other => simp [basis]
  | compound kind => cases kind <;> simp [basis]
  | primary k => cases k <;> simp [basis] <;> split <;> simp

-- coverage: 1.1.41 | exactAvyayibhava | A compound receives the avyaya designation by this rule exactly when it is itself an avyayībhāva.
-- reading: 1.1.41 | exactAvyayibhava | Kāśikā on the compound as the bearer of designation, independent of restrictions on later operations. | The history records compound classifications at each layer. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactAvyayibhava : RuleExact "1.1.41" (via .byCompound) compoundSpec := by
  constructor
  · intro steps
    simp [via_iff, basis_compound, compoundSpec]
  · exact ⟨[.compound .avyayibhava], rfl⟩
  · exact ⟨[.compound .avyayibhava, .compound .tatpurusa], rfl⟩

/-! ## Sarvanāmasthāna

Ending.shi is the short-i substitute of 7.1.20, and Ending.sup is a
sup identity identified by the upstream analysis. Thus śī
or a similar verbal form is outside the special class. The restriction
on the five suṬ members in 1.1.43 does not negate 1.1.42 in the neuter.
-/

structure Nominal where
  gender : Gender
  ending : Ending

inductive Source where
  | substitute | ordinary
  deriving DecidableEq

def endingRule (s : Source) (q : Nominal) : Bool :=
  sarvanamasthana q.gender q.ending &&
    match q.ending with
    | .shi => s == .substitute
    | .sup _ => s == .ordinary
    | .other => false

def shiSpec (q : Nominal) : Prop := q.ending = .shi

-- coverage: 1.1.42 | exactShi | The special sarvanāmasthāna designation singles out the short-i substitute śi.
-- reading: 1.1.42 | exactShi | Kāśikā identifying śi as the 7.1.20 substitute for jas and śas, independently of the next rule. | The current ending identity is supplied after any substitution. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactShi : RuleExact "1.1.42" (endingRule .substitute) shiSpec := by
  constructor
  · rintro ⟨g, ending⟩
    cases ending <;> simp [endingRule, shiSpec, sarvanamasthana]
  · exact ⟨⟨.neuter, shiStage .neuter ⟨.accusative, .plural⟩⟩, rfl⟩
  · exact ⟨⟨.masculine, .sup ⟨.nominative, .plural⟩⟩, rfl⟩

def sutSpec (q : Nominal) : Prop :=
  q.gender ≠ .neuter ∧
    ∃ slot, q.ending = .sup slot ∧
      (slot.caseName = .nominative ∨
        (slot.caseName = .accusative ∧ slot.number ≠ .plural))

-- coverage: 1.1.43 | exactSut | The ordinary license covers all nominatives and the singular and dual accusatives only outside the neuter.
-- reading: 1.1.43 | exactSut | Kāśikā on the five suṬ endings and the positive non-neuter restriction, without prohibition of śi. | Gender and the current nominal ending with its sup identity are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactSut : RuleExact "1.1.43" (endingRule .ordinary) sutSpec := by
  constructor
  · rintro ⟨g, ending⟩
    cases ending <;> simp [endingRule, sutSpec, sup_iff]
  · exact ⟨⟨.feminine, .sup ⟨.accusative, .dual⟩⟩, rfl⟩
  · exact ⟨⟨.neuter, .sup ⟨.accusative, .dual⟩⟩, rfl⟩

theorem jointNominal (q : Nominal) :
    sarvanamasthana q.gender q.ending = true ↔ shiSpec q ∨ sutSpec q := by
  rw [← exactShi.iff_spec, ← exactSut.iff_spec]
  rcases q with ⟨g,e⟩
  cases e <;> simp [endingRule, sarvanamasthana]

/-! ## Vibhāṣā as cancellation and choice

At one occurrence of an optional instruction, the operation can already
be prescribed, already absent, or differently prescribed elsewhere in the
same domain. A state lists the sites where it is active. The operation
can itself be a prohibition. We first suppress it for the relevant site
and then branch. The independent specification allows exactly arbitrary
choice there, with every other site unchanged. Lists represent finite
sets, so order and multiplicity have no effect.
-/

structure Variation where
  prior : List Nat
  target : Nat
  proposed : List Nat

def sameSites (xs ys : List Nat) : Bool :=
  xs.all ys.contains && ys.all xs.contains

theorem sameSites_iff (xs ys : List Nat) :
    sameSites xs ys = true ↔ ∀ i, i ∈ xs ↔ i ∈ ys := by
  simp only [sameSites, Bool.and_eq_true, List.all_eq_true, List.contains_iff]
  exact ⟨fun h i => ⟨h.1 i,h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

def varyOne (q : Variation) : Bool :=
  let cancelled := q.prior.filter (· != q.target)
  sameSites q.proposed cancelled || sameSites q.proposed (q.target :: cancelled)

def unchangedElsewhere (q : Variation) : Prop :=
  ∀ i, i ≠ q.target → (i ∈ q.proposed ↔ i ∈ q.prior)

-- coverage: 1.1.44 | exactVibhasa | Cancelling the previous prescription and offering both branches yields every state differing at most at the selected site.
-- reading: 1.1.44 | exactVibhasa | Kāśikā on na before vā for optionality, including previously prescribed and previously unavailable cases. | One occurrence of the optional instruction, a target site and the prior distribution of the operation are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactVibhasa : RuleExact "1.1.44" varyOne unchangedElsewhere := by
  constructor
  · intro q
    simp only [varyOne, Bool.or_eq_true, sameSites_iff, List.mem_filter,
      bne_iff_ne, List.mem_cons, unchangedElsewhere]
    constructor
    · rintro (off | on) i hi
      · simpa [hi] using off i
      · simpa [hi] using on i
    · intro keep
      by_cases hx : q.target ∈ q.proposed
      · right
        intro i
        by_cases h : i = q.target
        · simp [h,hx]
        · simpa [h] using keep i h
      · left
        intro i
        by_cases h : i = q.target
        · simp [h,hx]
        · simpa [h] using keep i h
  · exact ⟨⟨[1,2], 1, [2]⟩, rfl⟩
  · exact ⟨⟨[1,2], 1, [1]⟩, rfl⟩

theorem both_choices (old : List Nat) (target : Nat) :
    varyOne ⟨old, target, old.filter (· != target)⟩ = true ∧
    varyOne ⟨old, target, target :: old⟩ = true := by
  rw [exactVibhasa.iff_spec, exactVibhasa.iff_spec]
  constructor <;> intro i h <;> simp [h]

/-! ## Samprasāraṇa and the placement of augments

The Kāśikā allows the ik in place of yaṆ to be either prospective or
already obtained. These are two stages of the same correspondence.
Mere adjacency is not a record of substitution. We label the vowel
according to the ordered correspondence, without issuing a new order
to substitute. Sound values here are classes from the Śivasūtra table.
-/

inductive Evidence where
  | prescribed | effected | adjacent
  deriving DecidableEq

structure Correspondence where
  observed : Evidence
  source : Sound
  candidate : Sound

def samRun (q : Correspondence) :=
  q.observed != .adjacent &&
    samprasarana? q.source == some q.candidate

def samSpec (q : Correspondence) : Prop :=
  (q.observed = .prescribed ∨ q.observed = .effected) ∧
    ((q.source = .y ∧ q.candidate = .i) ∨ (q.source = .v ∧ q.candidate = .u) ∨
     (q.source = .r ∧ q.candidate = .«ṛ») ∨ (q.source = .l ∧ q.candidate = .«ḷ»))

-- coverage: 1.1.45 | exactSamprasarana | Prospective and accomplished replacements count only for y to i, v to u, r to ṛ and l to ḷ in that order.
-- reading: 1.1.45 | exactSamprasarana | Kāśikā on bhūta or bhāvin ik in place of yaṆ, respecting the order and excluding mere adjacency. | The source and candidate sound classes and the status of their relationship come from a separate analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactSamprasarana : RuleExact "1.1.45" samRun samSpec := by
  constructor
  · rintro ⟨ev, src, dst⟩
    cases ev <;> simp [samRun, samSpec, samprasarana_iff]
  · exact ⟨⟨.prescribed, .y, .i⟩, rfl⟩
  · exact ⟨⟨.effected, .r, .u⟩, rfl⟩

open Substitution

/-- The genitive host and the licensed augment are given. A separate
instruction may instead introduce an affix, for which the same marker
does not license insertion by 1.1.46. Compare the commentary on
ādyantau ṭakitau (other recensions number it 1.1.45) at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.46.htm .
A marker here is the placement marker, abstracting from unrelated
markers. The residual class records any other or absent marker. -/
inductive Instruction where
  | augmentOf (marker : AugmentMark)
  | otherAugment
  | affix (marker : AugmentMark)
  | other
  deriving DecidableEq

/-- The gap is the number of segments left of the inserted material.
Recording it distinguishes two insertions even where the output strings
are equal. Hosts and inserts consist of arbitrary segment identifiers
after it deletion, so distinctions like vowel length can be retained. -/
structure Insertion where
  instruction : Instruction
  host : List Nat
  extra : List Nat
  gap : Nat
  result : List Nat

def edgeInsert (q : Insertion) : Bool :=
  match q.instruction with
  | .augmentOf m =>
    let gap := match m with
      | .«ṭit» => some 0
      | .kit => some q.host.length
      | .mit => none
    gap == some q.gap &&
      augment (fun _ => false) m q.extra q.host == some q.result
  | _ => false

def edgeSpec (q : Insertion) : Prop :=
  ∃ left right, q.host = left ++ right ∧ q.gap = left.length ∧
    q.result = left ++ q.extra ++ right ∧
    ((q.instruction = .augmentOf .«ṭit» ∧ left = []) ∨
     (q.instruction = .augmentOf .kit ∧ right = []))

-- coverage: 1.1.46 | exactEdgeAugment | A ṭ-marked augment becomes the initial part and a k-marked augment the final part of the designated host, with exact gap and output.
-- reading: 1.1.46 | exactEdgeAugment | Kāśikā on ordered placement in the genitive host, restricted to augments and excluding the m-marked rule. | An upstream instruction identifies the host, operation type, placement marker and surviving material. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
theorem exactEdgeAugment : RuleExact "1.1.46" edgeInsert edgeSpec := by
  constructor
  · intro q
    constructor
    · intro h
      cases hi : q.instruction with
      | augmentOf m =>
        cases m with
        | «ṭit» =>
          simp [edgeInsert, hi, augment] at h
          exact ⟨[], q.host, rfl, h.1.symm, h.2.symm, .inl ⟨hi,rfl⟩⟩
        | kit =>
          simp [edgeInsert, hi, augment] at h
          exact ⟨q.host, [], (List.append_nil _).symm, h.1.symm, by simpa using h.2.symm,
            .inr ⟨hi,rfl⟩⟩
        | mit => simp [edgeInsert, hi] at h
      | _ => simp [edgeInsert, hi] at h
    · rintro ⟨left, right, hh, hg, hr, (⟨hi, rfl⟩ | ⟨hi, rfl⟩)⟩ <;>
        simp [edgeInsert, hi, augment, hh, hg, hr]
  · exact ⟨⟨.augmentOf .kit, [1,2], [2], 2, [1,2,2]⟩, rfl⟩
  · exact ⟨⟨.augmentOf .kit, [1,2], [2], 1, [1,2,2]⟩, rfl⟩

end Panini.Certified.PronounScope
