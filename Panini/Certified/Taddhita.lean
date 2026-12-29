import Panini.RuleExact
import Panini.Batch.B088
import Panini.Batch.B089

/-!
# Taddhita prescriptions in the opening ṭhak section

We decide the step that introduces an actual marked suffix, together
with the base and position it is attached to. Distinct suffix identities
are preserved even when their exponents will coincide. An explicitly
prescribed base change or luk is recorded. Ordinary it deletion,
vṛddhi, accent, feminine suffixes and inflection are later operations.

Numbering follows the pinned text. The Kāśikā reading throughout uses
the Puṣpā transcription linked at the theorems. A stem is in normalized
SLP1 with one code per sound, including diphthongs and aspirates. These
are lexical identities in a particular sense. Inflected and pausal
spellings are not used as extra entries.

4.1.82 contributes the first member of the *grammatical analysis*
and the option of leaving the expression unexpanded. The list is
ordered as in the supporting paraphrase of the prescription, independently
of the word order of an actual utterance. The annotation supplies the
relation between that member and the predicate, in particular the
difference between instrumental means and an instrumental agent.
See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.82.htm
-/

namespace Panini.Certified.Taddhita

open Batch
open B088 (Affix Sense)
open B089 (Source)

inductive Role where
  | means | agent | object | manner | other
  deriving DecidableEq

inductive Use where
  | improveExisting | floatAcross | eat | go | earnLiving | carryElsewhere
  | resultOf | fused | dressed | vartate | glean | protect | strike | stand
  | runTo | take | practice | isolatedAct | other
  deriving DecidableEq

inductive Reading where
  | ordinary | touchstone | substance | taste | condiment
  | path | shoulderYoke | cargo | crookedMotion | poker
  | placeOfCrying | refuge
  deriving DecidableEq

inductive Formation where
  | ordinary | lyap | ktri | compound (left right : String) | bahuc
  deriving DecidableEq

structure Phrase where
  stem : String
  relation : Use
  source : Source := .instr
  role : Role := .means
  sense : Reading := .ordinary
  form : Formation := .ordinary
  occurrence : Nat := 1
  predicate : Nat := 2
  analysis : List Nat := [1,2]
  edges : List (Nat × Nat) := [(1,2)]

inductive Suffix where
  | marked (a : Affix)
  | ini | kak | kan | map
  | other (citation : String)
  deriving DecidableEq

inductive Proposal where
  | paraphrase (analysis : List Nat)
  | attach (atId : Nat) (base : String) (suffix : Suffix)
  | erase (atId : Nat) (base : String) (introduced : Suffix)
  deriving DecidableEq

structure Query where
  phrase : Phrase
  answer : Proposal

def checkSource (p : Phrase) (c : Source) (r : Role) : Bool :=
  p.analysis.head? == some p.occurrence && p.analysis.tail.contains p.predicate &&
    p.edges.contains (p.occurrence,p.predicate) && p.source == c && p.role == r

def Support (p : Phrase) (c : Source) (r : Role) : Prop :=
  (∃ rest, p.analysis = p.occurrence :: rest ∧ p.predicate ∈ rest) ∧
    (p.occurrence,p.predicate) ∈ p.edges ∧ p.source = c ∧ p.role = r

theorem checkSource_iff (p : Phrase) (c : Source) (r : Role) :
    checkSource p c r = true ↔ Support p c r := by
  simp only [checkSource, Support, Bool.and_eq_true, beq_iff_eq, List.contains_iff]
  cases p.analysis with
  | nil => simp
  | cons x xs => simp [and_assoc]

def optional (q : Query) (steps : List Proposal) : Bool :=
  (.paraphrase q.phrase.analysis :: steps).contains q.answer

def Permit (q : Query) (step : Proposal) : Prop :=
  q.answer = .paraphrase q.phrase.analysis ∨ q.answer = step

def PermitTwo (q : Query) (x y : Proposal) : Prop :=
  q.answer = .paraphrase q.phrase.analysis ∨ q.answer = x ∨ q.answer = y

def addition (q : Query) (a : Affix) : Proposal :=
  .attach q.phrase.occurrence q.phrase.stem (.marked a)

private def word (x : String) (relation : Use) : Phrase := {stem := x, relation := relation}
private def add (x : String) (a : Affix) : Proposal := .attach 1 x (.marked a)
private def free : Proposal := .paraphrase [1,2]

/-! ## Instrumental prescriptions

The shared classifier of B088 computes the competing affixes for each
meaning, including the default of 4.4.1. Each rule here recognizes a
particular branch of that classifier. Its independent condition below
identifies the branch by the lexical and semantic facts. For example
a two-vowel crossing means cannot request the default even if the
proposed outcome is the unexpanded paraphrase under that rule.

Two elements absent from the B088 vetanādi selection are restored.
The pausal upaniṣat and srak in the commentary are keyed by their
prātipadikas upaniṣad and sraj. Ākarṣa in the exceptional sense is
the assaying stone. A homophone lacks the exception. The special pad
substitution of the parpādi gaṇasūtra belongs only to carati.
-/

def heading : Use → Option Sense
  | .improveExisting => some .prepared
  | .floatAcross => some .crosses
  | .eat | .go => some .carati
  | .earnLiving => some .livelihood
  | .carryElsewhere => some .transports
  | .resultOf => some .broughtAbout
  | _ => none

def extraWage (x : String) := ["upanizad","sraj"].contains x

def lookup (h : Sense) (p : Phrase) : List Affix :=
  if h == .livelihood && extraWage p.stem then [.Wak]
  else if h == .carati && p.stem == "Akarza" && p.sense != .touchstone then [.Wak]
  else B088.select h p.stem

def realize (h : Sense) (p : Phrase) (a : Affix) : Proposal :=
  let adjusted := if h == .carati && a == .zWan && p.stem == "pAda" then "pad" else p.stem
  .attach p.occurrence adjusted (.marked a)

def early (h : Sense) (branch : List Affix) (q : Query) :=
  let p := q.phrase
  let options := lookup h p
  checkSource p .instr .means && heading p.relation == some h &&
    options == branch && !options.isEmpty && optional q (options.map (realize h p))

theorem branch_iff (h : Sense) (a : Affix) (rest : List Affix) (q : Query) :
    early h (a :: rest) q = true ↔
    Support q.phrase .instr .means ∧ heading q.phrase.relation = some h ∧
    lookup h q.phrase = a :: rest ∧
    (q.answer = .paraphrase q.phrase.analysis ∨
     ∃ aff ∈ a :: rest, q.answer = realize h q.phrase aff) := by
  simp only [early, Bool.and_eq_true, beq_iff_eq, checkSource_iff, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun he => ?_
  rw [he]
  simp only [List.isEmpty_cons, Bool.not_false, true_and, optional, List.contains_iff,
    List.mem_cons, List.mem_map]
  apply or_congr Iff.rfl
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem single_iff (h : Sense) (a : Affix) (q : Query) :
    early h [a] q = true ↔ Support q.phrase .instr .means ∧
      heading q.phrase.relation = some h ∧ lookup h q.phrase = [a] ∧
      Permit q (realize h q.phrase a) := by
  rw [branch_iff]
  simp [Permit]

theorem double_iff (h : Sense) (a b : Affix) (q : Query) :
    early h [a,b] q = true ↔ Support q.phrase .instr .means ∧
      heading q.phrase.relation = some h ∧ lookup h q.phrase = [a,b] ∧
      PermitTwo q (realize h q.phrase a) (realize h q.phrase b) := by
  rw [branch_iff]
  simp [PermitTwo, or_and_right, exists_or]

def Means (q : Query) (r : Use) := Support q.phrase .instr .means ∧ q.phrase.relation = r

theorem prepared_iff (u : Use) : heading u = some .prepared ↔ u = .improveExisting := by
  cases u <;> decide

def KPenult (x : String) : Prop := ∃ pre last, x.data = pre ++ ['k',last]

theorem k_iff (x : String) : B088.penult x = some 'k' ↔ KPenult x := by
  constructor
  · intro h
    unfold B088.penult at h
    match he : x.data.reverse with
    | [] | [_] => simp [he] at h
    | last :: k :: rest =>
      simp [he] at h
      subst k
      exact ⟨rest.reverse,last,by simpa using congrArg List.reverse he⟩
  · rintro ⟨pre,last,hw⟩
    simp [B088.penult, hw]

def prepareSpec (q : Query) : Prop :=
  Means q .improveExisting ∧ q.phrase.stem ≠ "kulatTa" ∧ ¬ KPenult q.phrase.stem ∧
  Permit q (addition q .Wak)

-- coverage: 4.4.3 | exactPrepared | Improving an existing thing with the instrumental basis optionally introduces ṭhak outside kulattha and k-penultimate bases.
-- reading: 4.4.3 | exactPrepared | Kāśikā on saṃskṛta as imparting excellence, with 4.4.4 taking priority. | The source prātipadika, semantic case analysis, first occurrence and dependency are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactPrepared : RuleExact "4.4.3" (early .prepared [.Wak]) prepareSpec := by
  constructor
  · intro q
    rw [single_iff, prepared_iff, show lookup .prepared q.phrase = B088.select .prepared q.phrase.stem from rfl,
      B088.seasoningDefault]
    simp only [prepareSpec, Means, ne_eq, k_iff, and_assoc]
    rfl
  · exact ⟨⟨word "daDi" .improveExisting, add "daDi" .Wak⟩, rfl⟩
  · exact ⟨⟨word "kulatTa" .improveExisting, add "kulatTa" .Wak⟩, rfl⟩

def seasonSpec (q : Query) : Prop :=
  Means q .improveExisting ∧ (q.phrase.stem = "kulatTa" ∨ KPenult q.phrase.stem) ∧
  Permit q (addition q .aR)

-- coverage: 4.4.4 | exactSeasoning | Kulattha and every base with penultimate k receive aṇ in place of ṭhak when used in improving an existing thing.
-- reading: 4.4.4 | exactSeasoning | Kāśikā on the disjunction of a lexical exception and an upadhā class. The paraphrase remains available. | Supplied instrumental analysis and normalized segment sequence of the stem with one character per sound. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactSeasoning : RuleExact "4.4.4" (early .prepared [.aR]) seasonSpec := by
  constructor
  · intro q
    rw [single_iff, prepared_iff, show lookup .prepared q.phrase = B088.select .prepared q.phrase.stem from rfl,
      B088.seasoningException, k_iff]
    simp only [seasonSpec, Means, and_assoc]
    rfl
  · exact ⟨⟨word "kulatTa" .improveExisting, add "kulatTa" .aR⟩, rfl⟩
  · exact ⟨⟨word "daDi" .improveExisting, add "daDi" .aR⟩, rfl⟩

/-! ## Crossing and carati -/

def TwoVowels (x : String) : Prop :=
  ∃ a b, x.data.filter B088.vocalic = [a,b]

theorem twoVowels_iff (x : String) : B088.nuclei x = 2 ↔ TwoVowels x := by
  change (x.data.filter B088.vocalic).length = 2 ↔ _
  unfold TwoVowels
  match x.data.filter B088.vocalic with
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ => simp

theorem crossing_iff (a : Affix) (q : Query) :
    early .crosses [a] q = true ↔ Means q .floatAcross ∧
    B088.select .crosses q.phrase.stem = [a] ∧ Permit q (addition q a) := by
  have hm (u : Use) : heading u = some .crosses ↔ u = .floatAcross := by
    cases u <;> decide
  rw [single_iff, hm]
  simp only [Means, and_assoc]
  rfl

def crossingSpec (q : Query) : Prop :=
  Means q .floatAcross ∧ q.phrase.stem ≠ "gopucCa" ∧ q.phrase.stem ≠ "nO" ∧
    ¬ TwoVowels q.phrase.stem ∧ Permit q (addition q .Wak)

-- coverage: 4.4.5 | exactCrossing | The crossing or floating means optionally takes ṭhak outside gopuccha, nau and stems with two vowels.
-- reading: 4.4.5 | exactCrossing | Kāśikā on tarati in the sense of plavate, before the two special affixes of 4.4.6–7 are requested separately. | Stem with diphthongs as single sounds, case and semantic role, occurrence order and dependency are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactCrossing : RuleExact "4.4.5" (early .crosses [.Wak]) crossingSpec := by
  constructor
  · intro q
    rw [crossing_iff, B088.crossingDefault]
    simp only [crossingSpec, ne_eq, twoVowels_iff, and_assoc]
  · exact ⟨⟨word "uqupa" .floatAcross,add "uqupa" .Wak⟩,rfl⟩
  · exact ⟨⟨word "Gawa" .floatAcross,add "Gawa" .Wak⟩,rfl⟩

def tailSpec (q : Query) : Prop :=
  Means q .floatAcross ∧ q.phrase.stem = "gopucCa" ∧ Permit q (addition q .WaY)

-- coverage: 4.4.6 | exactCowTail | Gopuccha as the means of crossing receives ṭhañ instead of ṭhak, retaining the option of the phrase.
-- reading: 4.4.6 | exactCowTail | Kāśikā on the specific suffix distinguished by accent. | A semantically linked first instrumental means, its lexical citation and the crossing sense are given. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactCowTail : RuleExact "4.4.6" (early .crosses [.WaY]) tailSpec := by
  constructor
  · intro q
    rw [crossing_iff, B088.cowTailOnly, tailSpec]
  · exact ⟨⟨word "gopucCa" .floatAcross,add "gopucCa" .WaY⟩,rfl⟩
  · exact ⟨⟨word "gopucCa" .floatAcross,add "gopucCa" .Wak⟩,rfl⟩

def boatSpec (q : Query) : Prop :=
  Means q .floatAcross ∧ (q.phrase.stem = "nO" ∨ TwoVowels q.phrase.stem) ∧
  Permit q (addition q .Wan)

-- coverage: 4.4.7 | exactBoat | Nau or any stem containing exactly two vowels takes ṭhan as a means of crossing, or retains the paraphrase.
-- reading: 4.4.7 | exactBoat | Kāśikā on the apparent ṣ as external sandhi, hence no ṣ marker. | First instrumental means and its full normalized stem, including a single segment for au, are given. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactBoat : RuleExact "4.4.7" (early .crosses [.Wan]) boatSpec := by
  constructor
  · intro q
    rw [crossing_iff, B088.boatOrTwoVowels, twoVowels_iff, boatSpec]
  · exact ⟨⟨word "nO" .floatAcross,add "nO" .Wan⟩,rfl⟩
  · exact ⟨⟨word "nO" .floatAcross,add "nO" .zWan⟩,rfl⟩

def Carati (q : Query) : Prop :=
  Support q.phrase .instr .means ∧ (q.phrase.relation = .eat ∨ q.phrase.relation = .go)

theorem carati_iff (u : Use) : heading u = some .carati ↔ u = .eat ∨ u = .go := by
  cases u <;> decide

def Stone (p : Phrase) : Prop := p.stem = "Akarza" ∧ p.sense = .touchstone

def ordinaryMotion (q : Query) : Prop :=
  Carati q ∧ ¬ Stone q.phrase ∧ q.phrase.stem ∉ B088.parpadi ∧
  q.phrase.stem ≠ "SvagaRa" ∧ Permit q (addition q .Wak)

theorem motion_default (p : Phrase) :
    lookup .carati p = [.Wak] ↔ ¬ Stone p ∧ p.stem ∉ B088.parpadi ∧ p.stem ≠ "SvagaRa" := by
  by_cases hx : p.stem = "Akarza"
  · have ha : "Akarza" ∉ B088.parpadi := by decide
    have hb : "Akarza" ≠ "SvagaRa" := by decide
    by_cases hs : p.sense = .touchstone
    · simp [lookup, Stone, hx, hs, B088.caratiDefault]
    · simp [lookup, Stone, hx, hs, ha, hb]
  · simp [lookup, Stone, hx, B088.caratiDefault, and_comm]

-- coverage: 4.4.8 | exactCarati | The ordinary carati ṭhak branch covers eating and going outside the touchstone, parpādi and dog-pack exceptions.
-- reading: 4.4.8 | exactCarati | Kāśikā on bhakṣaṇa and gati with 4.4.9–11 overriding the default. | Meaning of the verb and lexical sense of the first instrumental means, nominal analysis and dependency are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactCarati : RuleExact "4.4.8" (early .carati [.Wak]) ordinaryMotion := by
  constructor
  · intro q
    rw [single_iff, carati_iff, motion_default]
    simp only [ordinaryMotion, Carati, and_assoc]
    rfl
  · exact ⟨⟨word "daDi" .eat,add "daDi" .Wak⟩,rfl⟩
  · exact ⟨⟨word "SvagaRa" .go,add "SvagaRa" .Wak⟩,rfl⟩

def stoneSpec (q : Query) : Prop := Carati q ∧ Stone q.phrase ∧ Permit q (addition q .zWal)

theorem stone_iff (p : Phrase) : lookup .carati p = [.zWal] ↔ Stone p := by
  by_cases hs : p.sense = .touchstone
  · simp [lookup, Stone, hs, B088.touchstone]
  · by_cases hx : p.stem = "Akarza" <;> simp [lookup, Stone, hs, hx, B088.touchstone]

-- coverage: 4.4.9 | exactTouchstone | The ākarṣa assaying stone selects ṣṭhal in the carati domain with the separate phrase also available.
-- reading: 4.4.9 | exactTouchstone | Kāśikā on the gold-testing stone and the distinct ṣ and l markers. | Lexeme and sense of the first instrumental basis, semantic link and carati reading are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactTouchstone : RuleExact "4.4.9" (early .carati [.zWal]) stoneSpec := by
  constructor
  · intro q
    rw [single_iff, carati_iff, stone_iff]
    simp only [stoneSpec, Carati, and_assoc]
    rfl
  · exact ⟨⟨{word "Akarza" .go with sense := .touchstone},add "Akarza" .zWal⟩,rfl⟩
  · exact ⟨⟨word "Akarza" .go,add "Akarza" .zWal⟩,rfl⟩

/-- The complete Puṣpā gaṇa has parpa, aśva, aśvattha, ratha, jāla,
nyāsa, vyāla and pāda. On the mandatory simultaneous pāda to pad
substitution see the Nyāsa at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.10.htm . -/
def parpaSpec (q : Query) : Prop :=
  Carati q ∧ q.phrase.stem ∈ B088.parpadi ∧
  Permit q (.attach q.phrase.occurrence
    (if q.phrase.stem = "pAda" then "pad" else q.phrase.stem) (.marked .zWan))

theorem parpa_iff (p : Phrase) : lookup .carati p = [.zWan] ↔ p.stem ∈ B088.parpadi := by
  by_cases hx : p.stem = "Akarza"
  · have ha : "Akarza" ∉ B088.parpadi := by decide
    by_cases hs : p.sense = .touchstone <;> simp [lookup, hx, hs, ha, B088.parpaGroup]
  · simp [lookup, hx, B088.parpaGroup]

-- coverage: 4.4.10 | exactParpa | All eight parpādi bases optionally take ṣṭhan under carati, with the obligatory pad replacement of pāda on the derived branch.
-- reading: 4.4.10 | exactParpa | Kāśikā Puṣpā gaṇa including pādaḥ pac ca as explained in the Nyāsa. | A lexical citation, the first instrumental means and dependency and an eating or going interpretation are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactParpa : RuleExact "4.4.10" (early .carati [.zWan]) parpaSpec := by
  constructor
  · intro q
    rw [single_iff, carati_iff, parpa_iff]
    simp [parpaSpec, Carati, realize, and_assoc]
  · exact ⟨⟨word "pAda" .go,add "pad" .zWan⟩,rfl⟩
  · exact ⟨⟨word "pAda" .go,add "pAda" .zWan⟩,rfl⟩

def packSpec (q : Query) : Prop :=
  Carati q ∧ q.phrase.stem = "SvagaRa" ∧
  PermitTwo q (addition q .WaY) (addition q .zWan)

theorem pack_iff (p : Phrase) :
    lookup .carati p = [.WaY,.zWan] ↔ p.stem = "SvagaRa" := by
  by_cases hx : p.stem = "Akarza"
  · by_cases hs : p.sense = .touchstone <;> simp [lookup, hx, hs, B088.dogPack]
  · simp [lookup, hx, B088.dogPack]

-- coverage: 4.4.11 | exactPack | Śvagaṇa in the carati relation permits ṭhañ and ṣṭhan alongside the paraphrase, excluding ṭhak.
-- reading: 4.4.11 | exactPack | Kāśikā Puṣpā text on ca carrying over ṣṭhan with its ṣ marker. | The source has its normalized lexical identity, first instrumental means relation and carati sense. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactPack : RuleExact "4.4.11" (early .carati [.WaY,.zWan]) packSpec := by
  constructor
  · intro q
    rw [double_iff, carati_iff, pack_iff]
    simp only [packSpec, Carati, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h => ?_
    simp [realize, addition, h]
  · exact ⟨⟨word "SvagaRa" .go,add "SvagaRa" .zWan⟩,rfl⟩
  · exact ⟨⟨word "SvagaRa" .go,add "SvagaRa" .Wan⟩,rfl⟩


/-! ## Livelihood, transport and result -/

def vetanaKeys := B088.vetanadi ++ ["upanizad","sraj"]

theorem wage_iff (p : Phrase) :
    lookup .livelihood p = [.Wak] ↔ p.stem ∈ vetanaKeys := by
  by_cases hx : extraWage p.stem = true
  · have hm : p.stem ∈ ["upanizad","sraj"] := List.contains_iff.mp hx
    rw [vetanaKeys, List.mem_append]
    simp only [lookup, hx, beq_self_eq_true, Bool.and_self, if_true, hm, or_true]
  · have hm : p.stem ∉ ["upanizad","sraj"] := mt List.contains_iff.mpr hx
    rw [vetanaKeys, List.mem_append]
    simp only [lookup, beq_self_eq_true, Bool.true_and, if_neg hx, hm,
      or_false, show (Sense.livelihood == .carati) = false from rfl, Bool.false_and,
      Bool.false_eq_true, if_false, B088.livingBy]

theorem wageKind (u : Use) : heading u = some .livelihood ↔ u = .earnLiving := by
  cases u <;> decide

def wageSpec (q : Query) : Prop :=
  Means q .earnLiving ∧ q.phrase.stem ∈ vetanaKeys ∧ Permit q (addition q .Wak)

-- coverage: 4.4.12 | exactWage | Livelihood ṭhak is optional exactly for the complete vetanādi inventory, including dhanurdaṇḍa together and its two parts.
-- reading: 4.4.12 | exactWage | Kāśikā Puṣpā list with upaniṣad and sraj restored in addition to B088, in normalized pre-pausal spelling. | The first instrumental means and its livelihood use are supplied with semantic attachment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactWage : RuleExact "4.4.12" (early .livelihood [.Wak]) wageSpec := by
  constructor
  · intro q
    rw [single_iff, wageKind, wage_iff]
    simp only [wageSpec, Means, and_assoc]
    rfl
  · exact ⟨⟨word "sraj" .earnLiving,add "sraj" .Wak⟩,rfl⟩
  · exact ⟨⟨word "kraya" .earnLiving,add "kraya" .Wak⟩,rfl⟩

theorem wage_others (p : Phrase) (a : Affix) (rest : List Affix) (ha : a ≠ .Wak) :
    lookup .livelihood p = a :: rest ↔ B088.select .livelihood p.stem = a :: rest := by
  by_cases h : extraWage p.stem = true
  · have hm : p.stem ∉ B088.trade ∧ p.stem ≠ "AyuDa" ∧ p.stem ∉ B088.vetanadi := by
      simp [extraWage] at h
      rcases h with h | h <;> rw [h] <;> decide
    simp [lookup, h, B088.select, B088.proposals, hm.1, hm.2.1, hm.2.2, Ne.symm ha]
  · simp [lookup, h]

def tradeSpec (q : Query) : Prop :=
  Means q .earnLiving ∧
    (q.phrase.stem = "vasna" ∨ q.phrase.stem = "krayavikraya" ∨
     q.phrase.stem = "kraya" ∨ q.phrase.stem = "vikraya") ∧ Permit q (addition q .Wan)

-- coverage: 4.4.13 | exactTrade | Vasna and krayavikraya taken together or separately license ṭhan as livelihood means, with the unexpanded phrase also available.
-- reading: 4.4.13 | exactTrade | Kāśikā on saṃghātavigṛhīta, covering kraya and vikraya individually. | Supplied case, means role, supporting expression and livelihood relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactTrade : RuleExact "4.4.13" (early .livelihood [.Wan]) tradeSpec := by
  constructor
  · intro q
    rw [single_iff, wageKind, wage_others _ _ _ (by decide), B088.trading]
    simp [B088.trade, tradeSpec, Means, and_assoc, realize, addition]
  · exact ⟨⟨word "kraya" .earnLiving,add "kraya" .Wan⟩,rfl⟩
  · exact ⟨⟨word "vasna" .earnLiving,add "vasna" .Wak⟩,rfl⟩

def armsSpec (q : Query) : Prop :=
  Means q .earnLiving ∧ q.phrase.stem = "AyuDa" ∧
    PermitTwo q (addition q .Ca) (addition q .Wan)

-- coverage: 4.4.14 | exactArms | Āyudha as livelihood means allows cha or ṭhan as well as the paraphrase.
-- reading: 4.4.14 | exactArms | Kāśikā on ca retaining ṭhan from 4.4.13. The default ṭhak is displaced. | Supplied first instrumental expression, dependency, lexical identity and livelihood use. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactArms : RuleExact "4.4.14" (early .livelihood [.Ca,.Wan]) armsSpec := by
  constructor
  · intro q
    rw [double_iff, wageKind, wage_others _ _ _ (by decide), B088.livingByArms]
    simp only [armsSpec, Means, and_assoc]
    rfl
  · exact ⟨⟨word "AyuDa" .earnLiving,add "AyuDa" .Ca⟩,rfl⟩
  · exact ⟨⟨word "AyuDa" .earnLiving,add "AyuDa" .Wak⟩,rfl⟩

theorem transport_iff (a : Affix) (q : Query) :
    early .transports [a] q = true ↔ Means q .carryElsewhere ∧
    B088.select .transports q.phrase.stem = [a] ∧ Permit q (addition q a) := by
  have hm (u : Use) : heading u = some .transports ↔ u = .carryElsewhere := by
    cases u <;> decide
  rw [single_iff, hm]
  simp only [Means, and_assoc]
  rfl

theorem lap_iff (x : String) :
    B088.select .transports x = [.Wak] ↔ x ∈ B088.utsangadi := by
  refine ⟨?_, B088.transportGroup _⟩
  rw [B088.renewDefault, B088.proposals]
  split
  · simp
  split
  · simp
  split
  · simp
  split <;> simp_all

theorem bag_iff (x : String) :
    B088.select .transports x = [.zWan] ↔ x ∈ B088.bhastradi := by
  refine ⟨?_, B088.bagGroup _⟩
  rw [B088.renewDefault, B088.proposals]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

def lapSpec (q : Query) : Prop :=
  Means q .carryElsewhere ∧ q.phrase.stem ∈ B088.utsangadi ∧ Permit q (addition q .Wak)

-- coverage: 4.4.15 | exactUtsanga | Transport to another place optionally licenses ṭhak for utsaṅga, uḍupa, utpata and piṭaka.
-- reading: 4.4.15 | exactUtsanga | Kāśikā on haraṇa as transporting elsewhere and the four-member utsaṅgādi. | The means, its first instrumental position, semantic dependency and action are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactUtsanga : RuleExact "4.4.15" (early .transports [.Wak]) lapSpec := by
  constructor
  · intro q
    rw [transport_iff, lap_iff, lapSpec]
  · exact ⟨⟨word "utsaNga" .carryElsewhere,add "utsaNga" .Wak⟩,rfl⟩
  · exact ⟨⟨word "BastrA" .carryElsewhere,add "BastrA" .Wak⟩,rfl⟩

def bagSpec (q : Query) : Prop :=
  Means q .carryElsewhere ∧ q.phrase.stem ∈ B088.bhastradi ∧ Permit q (addition q .zWan)

-- coverage: 4.4.16 | exactBhastra | All seven bhastrādi transport means license ṣṭhan, including both recorded variants each of head-load and shoulder-load compounds.
-- reading: 4.4.16 | exactBhastra | Kāśikā on the inherited transport sense with the ṣ marker. | Supplied first instrumental support, lexical citation and semantic analysis of carrying elsewhere. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactBhastra : RuleExact "4.4.16" (early .transports [.zWan]) bagSpec := by
  constructor
  · intro q
    rw [transport_iff, bag_iff, bagSpec]
  · exact ⟨⟨word "BastrA" .carryElsewhere,add "BastrA" .zWan⟩,rfl⟩
  · exact ⟨⟨word "BastrA" .carryElsewhere,add "BastrA" .Wan⟩,rfl⟩

/-!
Kāśikā lists pathi and paryāhāre for both stem lengths. For the latter
we follow Haradatta's Padamañjarī under 4.4.17. He describes a wooden
shoulder yoke with slings at both ends. Rice and similar provisions are
examples of what the device carries. The separate cargo sense below
allows us to test that distinction even with identical case marking.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/padamanjarI/06/

The Nyāsa transcription below has maṇḍalādikam. We leave that
different gloss uninterpreted and make no claim of equivalence.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.17.htm
-/
def carriers (q : Query) :=
  [Reading.path, .shoulderYoke].contains q.phrase.sense &&
    early .transports [.zWan,.Wak] q

def carrierSpec (q : Query) : Prop :=
  (q.phrase.sense = .path ∨ q.phrase.sense = .shoulderYoke) ∧
  Means q .carryElsewhere ∧ (q.phrase.stem = "vivaDa" ∨ q.phrase.stem = "vIvaDa") ∧
  PermitTwo q (addition q .zWan) (addition q .Wak)

-- coverage: 4.4.17 | exactVivadha | Both vivadha and vīvadha as path or shoulder yoke in transport permit ṣṭhan or the restored ṭhak in addition to the phrase.
-- reading: 4.4.17 | exactVivadha | Kāśikā on the two vowel lengths, path and paryāhāra with Padamañjarī interpreting the latter as the shoulder yoke. Vibhāṣā retains the default. | Lexical sense, instrumental analysis, occurrence links and carrying relation are given. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/padamanjarI/06/
theorem exactVivadha : RuleExact "4.4.17" carriers carrierSpec := by
  constructor
  · intro q
    have hm (u : Use) : heading u = some .transports ↔ u = .carryElsewhere := by
      cases u <;> decide
    rw [carriers, Bool.and_eq_true, double_iff, hm,
      show lookup .transports q.phrase = B088.select .transports q.phrase.stem from rfl,
      B088.optionalTransport]
    simp [carrierSpec, Means, and_assoc, realize, addition]
  · exact ⟨⟨{word "vIvaDa" .carryElsewhere with sense := .shoulderYoke},add "vIvaDa" .Wak⟩,rfl⟩
  · exact ⟨⟨{word "vivaDa" .carryElsewhere with sense := .path},add "vivaDa" .Wan⟩,rfl⟩

theorem yokeAndLoad :
    carriers ⟨{word "vivaDa" .carryElsewhere with sense := .shoulderYoke},
      add "vivaDa" .zWan⟩ = true ∧
    carriers ⟨{word "vivaDa" .carryElsewhere with sense := .cargo},
      add "vivaDa" .zWan⟩ = false ∧
    carriers ⟨{word "vIvaDa" .carryElsewhere with sense := .path},
      add "vIvaDa" .Wak⟩ = true := by
  decide

def crooked (q : Query) :=
  [Reading.crookedMotion, .poker].contains q.phrase.sense && early .transports [.aR] q

def crookedSpec (q : Query) : Prop :=
  (q.phrase.sense = .crookedMotion ∨ q.phrase.sense = .poker) ∧
  Means q .carryElsewhere ∧ q.phrase.stem = "kuwilikA" ∧ Permit q (addition q .aR)

-- coverage: 4.4.18 | exactKutilika | Transport with kuṭilikā optionally takes aṇ in either the crooked-motion or the smith’s iron-rod sense.
-- reading: 4.4.18 | exactKutilika | Kāśikā on the two instrumental readings, to the exclusion of ṭhak. | The lexical sense and transporting use of the first instrumental basis are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactKutilika : RuleExact "4.4.18" crooked crookedSpec := by
  constructor
  · intro q
    simp [crooked, transport_iff, B088.crookedInstrument, crookedSpec]
  · exact ⟨⟨{word "kuwilikA" .carryElsewhere with sense := .poker},add "kuwilikA" .aR⟩,rfl⟩
  · exact ⟨⟨{word "kuwilikA" .carryElsewhere with sense := .crookedMotion},add "kuwilikA" .Wak⟩,rfl⟩

def resultSpec (q : Query) : Prop :=
  Means q .resultOf ∧ q.phrase.stem ∈ B088.aksadyutadi ∧ Permit q (addition q .Wak)

-- coverage: 4.4.19 | exactAksadyuta | The eight akṣadyūtādi bases optionally take ṭhak for something brought about through them.
-- reading: 4.4.19 | exactAksadyuta | Kāśikā Puṣpā inventory from akṣadyūta through anugata in the nirvṛtta relation. | A first instrumental causal means, its underlying citation and the result interpretation are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactAksadyuta : RuleExact "4.4.19" (early .broughtAbout [.Wak]) resultSpec := by
  constructor
  · intro q
    have hm (u : Use) : heading u = some .broughtAbout ↔ u = .resultOf := by
      cases u <;> decide
    rw [single_iff, hm,
      show lookup .broughtAbout q.phrase = B088.select .broughtAbout q.phrase.stem from rfl,
      B088.causedBy]
    simp only [resultSpec, Means, and_assoc]
    rfl
  · exact ⟨⟨word "akzadyUta" .resultOf,add "akzadyUta" .Wak⟩,rfl⟩
  · exact ⟨⟨word "akzadyUta" .earnLiving,add "akzadyUta" .Wak⟩,rfl⟩


/-! ## The other result formations

The pinned text of 4.4.20 and the shorter heading trer mam differ
in citation. Both are read with the commentary's explicit ktri of
3.3.88 and map. Nityam prevents an independent use of the ktri base.
The instrumental here is its role in the grammatical analysis. The
ordinary paraphrase may resort to a different action noun. We do not
add the separate imap supplement. Compare the Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.20.htm .

An indeclinable apamitya has no overt instrumental. We retain its
means relation and distinguish its lyap origin. See the Nyāsa at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.21.htm .
-/

def resultBase (q : Query) (c : Source) :=
  checkSource q.phrase c .means && q.phrase.relation == .resultOf

theorem resultBase_iff (q : Query) (c : Source) :
    resultBase q c = true ↔ Support q.phrase c .means ∧ q.phrase.relation = .resultOf := by
  simp [resultBase, checkSource_iff]

def compulsory (q : Query) :=
  let p := q.phrase
  resultBase q .instr &&
  match p.form with
  | .ktri => q.answer == .attach p.occurrence p.stem .map
  | _ => false

def compulsorySpec (q : Query) : Prop :=
  Means q .resultOf ∧ q.phrase.form = .ktri ∧
  q.answer = .attach q.phrase.occurrence q.phrase.stem .map

-- coverage: 4.4.20 | exactKtri | The ktri formation in the result relation requires map and never permits the same ktri base as a free alternative.
-- reading: 4.4.20 | exactKtri | Kāśikā on ktri of 3.3.88, excluding numeral tri and treating nityam as barring independent use. | The grammatical instrumental, case relation, derivational history and actual base are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactKtri : RuleExact "4.4.20" compulsory compulsorySpec := by
  constructor
  · intro q
    cases h : q.phrase.form <;>
      simp [compulsory, resultBase_iff, h, compulsorySpec, Means]
  · exact ⟨⟨{word "kftri" .resultOf with form := .ktri},.attach 1 "kftri" .map⟩,rfl⟩
  · exact ⟨⟨{word "kftri" .resultOf with form := .ktri},free⟩,rfl⟩

theorem neverFreeKtri (p : Phrase) : compulsory ⟨p,.paraphrase p.analysis⟩ = false := by
  cases h : p.form <;> simp [compulsory,h]

def resultPair (q : Query) :=
  let p := q.phrase
  if p.form == .lyap then
    resultBase q .bare && p.stem == "apamitya" &&
      optional q [.attach p.occurrence p.stem .kak]
  else
    p.form == .ordinary && resultBase q .instr && p.stem == "yAcita" &&
      optional q [.attach p.occurrence p.stem .kan]

def resultPairSpec (q : Query) : Prop :=
  (q.phrase.form = .lyap ∧ Support q.phrase .bare .means ∧ q.phrase.relation = .resultOf ∧
    q.phrase.stem = "apamitya" ∧ Permit q (.attach q.phrase.occurrence "apamitya" .kak)) ∨
  (q.phrase.form = .ordinary ∧ Means q .resultOf ∧ q.phrase.stem = "yAcita" ∧
    Permit q (.attach q.phrase.occurrence "yAcita" .kan))

theorem optional_iff (q : Query) (a : Proposal) :
    optional q [a] = true ↔ Permit q a := by
  simp [optional, Permit]

-- coverage: 4.4.21 | exactResultPair | Apamitya and yācita optionally take kak and kan respectively in the result relation.
-- reading: 4.4.21 | exactResultPair | Kāśikā and Nyāsa on the ordered pairing, distinguishing bare lyap apamitya from instrumental yācita. | Stem, final derivational class, supporting expression and semantic relation are supplied. Ordinary includes the nominal yācita. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactResultPair : RuleExact "4.4.21" resultPair resultPairSpec := by
  constructor
  · intro q
    cases h : q.phrase.form <;>
      simp [resultPair, h, resultPairSpec, resultBase_iff, optional_iff, Means, and_assoc] <;>
      intro _ _ he <;> rw [he]
  · exact ⟨⟨{word "apamitya" .resultOf with form := .lyap, source := .bare},
      .attach 1 "apamitya" .kak⟩,rfl⟩
  · exact ⟨⟨word "yAcita" .resultOf,.attach 1 "yAcita" .kak⟩,rfl⟩

/-! ## Mixture and dressing

The analysis of saṃsṛṣṭa is fusion into one material, as distinguished
from a dressing poured onto something. 4.4.22 installs ṭhak even in
the salt case. 4.4.24 acts on that very suffix. Losing the affix is
a change within the derived branch and the paraphrase is independent.

On the substance and quality readings of lavaṇa see the Nyāsa at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.24.htm .
-/

def blend (s : String) : Suffix :=
  if s == "mudga" then .marked .aR else if s == "cUrRa" then .ini else .marked .Wak

def mixed (s : Suffix) (q : Query) :=
  let p := q.phrase
  let selected := blend p.stem
  checkSource p .instr .means && p.relation == .fused &&
    p.sense == .substance && selected == s &&
    optional q [.attach p.occurrence p.stem selected]

def Material (q : Query) : Prop :=
  Means q .fused ∧ q.phrase.sense = .substance

theorem mixed_iff (s : Suffix) (q : Query) :
    mixed s q = true ↔ Material q ∧ blend q.phrase.stem = s ∧
      Permit q (.attach q.phrase.occurrence q.phrase.stem s) := by
  simp only [mixed, Bool.and_eq_true, checkSource_iff, beq_iff_eq, optional_iff,
    Material, Means, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun h => ?_
  rw [h]

theorem blend_default (x : String) :
    blend x = .marked .Wak ↔ x ≠ "cUrRa" ∧ x ≠ "mudga" := by
  by_cases h : x = "mudga" <;> by_cases k : x = "cUrRa" <;> simp_all [blend]

def mixSpec (q : Query) : Prop :=
  Material q ∧ (q.phrase.stem ≠ "cUrRa" ∧ q.phrase.stem ≠ "mudga") ∧
  Permit q (addition q .Wak)

-- coverage: 4.4.22 | exactMixture | A substance fused into a mixture optionally introduces ṭhak outside cūrṇa and mudga, including before salt elision.
-- reading: 4.4.22 | exactMixture | Kāśikā on ekībhūta in contrast with dressing. This is the introduction stage before 4.4.24. | A material reading, first instrumental means, case analysis and the mixture relation are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactMixture : RuleExact "4.4.22" (mixed (.marked .Wak)) mixSpec := by
  constructor
  · intro q
    rw [mixed_iff, blend_default]
    rfl
  · exact ⟨⟨{word "lavaRa" .fused with sense := .substance},add "lavaRa" .Wak⟩,rfl⟩
  · exact ⟨⟨{word "cUrRa" .fused with sense := .substance},add "cUrRa" .Wak⟩,rfl⟩

def powderSpec (q : Query) : Prop :=
  Material q ∧ q.phrase.stem = "cUrRa" ∧
  Permit q (.attach q.phrase.occurrence q.phrase.stem .ini)

-- coverage: 4.4.23 | exactPowder | Cūrṇa as a material ingredient optionally receives ini in place of ṭhak.
-- reading: 4.4.23 | exactPowder | Kāśikā on the inherited saṃsṛṣṭa relation and the specific replacement for cūrṇa. | A nominal key, first instrumental support and a material mixture reading are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactPowder : RuleExact "4.4.23" (mixed .ini) powderSpec := by
  constructor
  · intro q
    have h (x : String) : blend x = .ini ↔ x = "cUrRa" := by
      by_cases hm : x = "mudga"
      · subst x
        decide
      · simp [blend,hm]
    rw [mixed_iff, h, powderSpec]
  · exact ⟨⟨{word "cUrRa" .fused with sense := .substance},.attach 1 "cUrRa" .ini⟩,rfl⟩
  · exact ⟨⟨{word "mudga" .fused with sense := .substance},.attach 1 "mudga" .ini⟩,rfl⟩

structure Elision where
  input : Query
  after : Proposal

def saltRun (e : Elision) :=
  let p := e.input.phrase
  mixed (.marked .Wak) e.input && p.stem == "lavaRa" &&
    match e.input.answer with
    | .attach i x a => e.after == .erase i x a
    | _ => false

def saltSpec (e : Elision) : Prop :=
  Material e.input ∧ e.input.phrase.stem = "lavaRa" ∧
    e.input.answer = addition e.input .Wak ∧
    e.after = .erase e.input.phrase.occurrence e.input.phrase.stem (.marked .Wak)

-- coverage: 4.4.24 | exactSalt | Only ṭhak introduced by the mixture rule for substance-denoting lavaṇa undergoes luk. A paraphrase or taste reading fails.
-- reading: 4.4.24 | exactSalt | Kāśikā on actual loss of the affix already introduced under 4.4.22. | The stem, lexical sense, role and complete proposed introduction and erasure are supplied. The introduction is rechecked. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactSalt : RuleExact "4.4.24" saltRun saltSpec := by
  constructor
  · intro e
    rw [saltRun]
    simp only [Bool.and_eq_true, exactMixture.iff_spec, mixSpec, beq_iff_eq, saltSpec]
    by_cases hx : e.input.phrase.stem = "lavaRa"
    · cases h : e.input.answer <;> simp [h, hx, Permit, addition, and_assoc]
      intro _ hi hb ha
      rw [hi,hb,ha]
    · simp [hx]
  · exact ⟨⟨⟨{word "lavaRa" .fused with sense := .substance},add "lavaRa" .Wak⟩,
      .erase 1 "lavaRa" (.marked .Wak)⟩,rfl⟩
  · exact ⟨⟨⟨{word "lavaRa" .fused with sense := .taste},add "lavaRa" .Wak⟩,
      .erase 1 "lavaRa" (.marked .Wak)⟩,rfl⟩

def beanSpec (q : Query) : Prop :=
  Material q ∧ q.phrase.stem = "mudga" ∧ Permit q (addition q .aR)

-- coverage: 4.4.25 | exactMudga | Mudga as a material ingredient optionally receives aṇ in place of the mixture default.
-- reading: 4.4.25 | exactMudga | Kāśikā on the mudga exception with instrumental saṃsṛṣṭa inherited. | A nominal key, first instrumental support and a material mixture reading are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactMudga : RuleExact "4.4.25" (mixed (.marked .aR)) beanSpec := by
  constructor
  · intro q
    have h (x : String) : blend x = .marked .aR ↔ x = "mudga" := by
      unfold blend
      split <;> simp_all
      split <;> simp_all
    rw [mixed_iff, h]
    rfl
  · exact ⟨⟨{word "mudga" .fused with sense := .substance},add "mudga" .aR⟩,rfl⟩
  · exact ⟨⟨{word "mudga" .fused with sense := .substance},add "mudga" .Wak⟩,rfl⟩


/-! ## The default with a change in case

The common engine checks an optional ṭhak instruction with the candidate
basis identified by occurrence. No suffix-only answer can substitute the
right affix on the wrong word. For the direction compounds the analysis
includes both components prior to their boundary changes. The stem field
is the complete prātipadika supplied for affixation, e.g. pratīpa. The
components are lexical analyses, so they need not literally concatenate
to that form. See the Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.28.htm .
-/

def defaultRun (c : Source) (r : Role) (u : Use) (test : Phrase → Bool) (q : Query) :=
  let p := q.phrase
  checkSource p c r && p.relation == u && test p &&
    optional q [addition q .Wak]

def Default (c : Source) (r : Role) (u : Use) (q : Query) : Prop :=
  Support q.phrase c r ∧ q.phrase.relation = u ∧ Permit q (addition q .Wak)

theorem default_iff (c : Source) (r : Role) (u : Use) (test : Phrase → Bool) (q : Query) :
    defaultRun c r u test q = true ↔ Default c r u q ∧ test q.phrase = true := by
  simp [defaultRun, Default, checkSource_iff, optional_iff, and_assoc, and_left_comm, and_comm]

def dressing (p : Phrase) := p.sense == .condiment

def dressingSpec (q : Query) : Prop :=
  Means q .dressed ∧ q.phrase.sense = .condiment ∧ Permit q (addition q .Wak)

-- coverage: 4.4.26 | exactDressing | Ṭhak is available for the instrumental condiment poured onto something, with the unexpanded construction also available.
-- reading: 4.4.26 | exactDressing | Kāśikā on vyañjana in the upasikta sense. A mere liquid such as plain water is insufficient. | Lexical analysis identifies condiment use and a dressing relation, as well as first instrumental means and semantic support. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactDressing : RuleExact "4.4.26" (defaultRun .instr .means .dressed dressing) dressingSpec := by
  constructor
  · intro q
    rw [default_iff]
    simp [Default, dressing, dressingSpec, Means, and_assoc, and_left_comm, and_comm]
  · exact ⟨⟨{word "daDi" .dressed with sense := .condiment},add "daDi" .Wak⟩,rfl⟩
  · exact ⟨⟨word "udaka" .dressed,add "udaka" .Wak⟩,rfl⟩

def supports (p : Phrase) := ["ojas","sahas","amBas"].contains p.stem

def instrumentalSpec (q : Query) : Prop :=
  Means q .vartate ∧ (q.phrase.stem = "ojas" ∨ q.phrase.stem = "sahas" ∨
    q.phrase.stem = "amBas") ∧ Permit q (addition q .Wak)

-- coverage: 4.4.27 | exactVartate | The instrumental vartate rule offers ṭhak or the phrase from ojas, sahas and ambhas.
-- reading: 4.4.27 | exactVartate | Kāśikā on the three specified bases in the continuing tena construction. | A lexical key, instrumental means, action reading, grammatical order and dependency are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactVartate : RuleExact "4.4.27" (defaultRun .instr .means .vartate supports) instrumentalSpec := by
  constructor
  · intro q
    rw [default_iff]
    simp [Default, supports, instrumentalSpec, Means, and_assoc, and_left_comm, and_comm]
  · exact ⟨⟨word "amBas" .vartate,add "amBas" .Wak⟩,rfl⟩
  · exact ⟨⟨{word "sahas" .vartate with source := .acc},add "sahas" .Wak⟩,rfl⟩

def direction (p : Phrase) :=
  match p.form with
  | .compound l r => ["prati","anu"].contains l && ["Ipa","loma","kUla"].contains r
  | _ => false

def directionSpec (q : Query) : Prop :=
  Default .acc .manner .vartate q ∧
  ∃ l r, q.phrase.form = .compound l r ∧
    (l = "prati" ∨ l = "anu") ∧ (r = "Ipa" ∨ r = "loma" ∨ r = "kUla")

private def accusative (x : String) (u : Use) : Phrase :=
  {word x u with source := .acc, role := .object}

private def against : Phrase :=
  {accusative "pratIpa" .vartate with role := .manner, form := .compound "prati" "Ipa"}

-- coverage: 4.4.28 | exactDirection | For vartate the six combinations of prati or anu with īpa, loma or kūla take optional ṭhak under the adverbial accusative.
-- reading: 4.4.28 | exactDirection | Kāśikā on tat as the new accusative support, specifically an adverbial modifier of intransitive vartate. | The analysed compound and its complete base, semantic role, first case slot and attachment are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactDirection : RuleExact "4.4.28" (defaultRun .acc .manner .vartate direction) directionSpec := by
  constructor
  · intro q
    rw [default_iff]
    cases h : q.phrase.form <;> simp [direction, directionSpec, h]
    intro _
    constructor
    · exact fun h => ⟨_,_,⟨rfl,rfl⟩,h⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩
      exact h
  · exact ⟨⟨against,add "pratIpa" .Wak⟩,rfl⟩
  · exact ⟨⟨{against with role := .object},add "pratIpa" .Wak⟩,rfl⟩

/-! ## Accusative objects

The analysis of gleaning specifies where the objects came to rest and
the size of a single pickup. The guarding rule has no such restriction.
For pada, final *member* status is essential. In particular bahuc is
an affix, not a first member, as noted by the Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.39.htm .
-/

inductive Position where
  | fallenToGround | onPlant | other
  deriving DecidableEq

structure Gathering where
  request : Query
  origin : Position
  batch : Nat

def gleanRun (g : Gathering) : Bool :=
  g.origin == .fallenToGround && g.batch == 1 &&
    defaultRun .acc .object .glean (fun _ => true) g.request

def gleanSpec (g : Gathering) : Prop :=
  Default .acc .object .glean g.request ∧ g.origin = .fallenToGround ∧
  0 < g.batch ∧ g.batch < 2

-- coverage: 4.4.32 | exactGleaning | Ṭhak is optional for the accusative object of picking up fallen items from the ground one by one.
-- reading: 4.4.32 | exactGleaning | Kāśikā on uñcha as gathering individual fallen items, without a list of crops. | The collection event, origin of the items, batch size and linked first accusative object are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactGleaning : RuleExact "4.4.32" gleanRun gleanSpec := by
  constructor
  · intro g
    have h : g.batch = 1 ↔ 0 < g.batch ∧ g.batch < 2 := by omega
    simp only [gleanRun, Bool.and_eq_true, beq_iff_eq, default_iff, and_true, true_and, h, gleanSpec,
      and_assoc, and_left_comm, and_comm]
  · exact ⟨⟨⟨accusative "badara" .glean,add "badara" .Wak⟩,.fallenToGround,1⟩,rfl⟩
  · exact ⟨⟨⟨accusative "badara" .glean,add "badara" .Wak⟩,.fallenToGround,2⟩,rfl⟩

def guardSpec (q : Query) : Prop :=
  Support q.phrase .acc .object ∧ q.phrase.relation = .protect ∧
    (q.answer = .attach q.phrase.occurrence q.phrase.stem (.marked .Wak) ∨
     q.answer = .paraphrase q.phrase.analysis)

-- coverage: 4.4.33 | exactProtection | Any linked accusative object of guarding may take ṭhak or retain the corresponding paraphrase.
-- reading: 4.4.33 | exactProtection | Kāśikā on rakṣati under the inherited accusative with no lexical restriction. | The action, case, semantic role, source occurrence and attachment are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactProtection : RuleExact "4.4.33" (defaultRun .acc .object .protect (fun _ => true)) guardSpec := by
  constructor
  · intro q
    simp [default_iff, Default, Permit, addition, guardSpec, or_comm]
  · exact ⟨⟨accusative "samAja" .protect,add "samAja" .Wak⟩,rfl⟩
  · exact ⟨⟨{accusative "samAja" .protect with edges := []},add "samAja" .Wak⟩,rfl⟩

def padaEnding (p : Phrase) :=
  match p.form with
  | .compound _ last => last == "pada"
  | _ => false

def padaSpec (q : Query) : Prop :=
  Default .acc .object .take q ∧ ∃ left, q.phrase.form = .compound left "pada"

-- coverage: 4.4.39 | exactPada | Ṭhak is optional for a gṛhṇāti object whose final compound member is lexical pada. Mere final sounds and bahuc formations fail.
-- reading: 4.4.39 | exactPada | Kāśikā and Nyāsa on uttarapada as an actual compound member and pada as the cited word. | The source base, immediate compound analysis with an unrestricted left constituent, predicate and accusative object are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactPada : RuleExact "4.4.39" (defaultRun .acc .object .take padaEnding) padaSpec := by
  constructor
  · intro q
    rw [default_iff]
    cases h : q.phrase.form <;> simp [padaEnding, padaSpec, h]
  · exact ⟨⟨{accusative "pUrvapada" .take with form := .compound "pUrva" "pada"},
      add "pUrvapada" .Wak⟩,rfl⟩
  · exact ⟨⟨{accusative "bahupada" .take with form := .bahuc},add "bahupada" .Wak⟩,rfl⟩

/-- Āsevana is habitual engagement. An isolated occurrence of such
conduct does not qualify. The Nyāsa carries ca to include adharma.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.41.htm -/
def ethicalTerm (p : Phrase) := ["Darma","aDarma"].contains p.stem

def practiceSpec (q : Query) : Prop :=
  Default .acc .object .practice q ∧ (q.phrase.stem = "Darma" ∨ q.phrase.stem = "aDarma")

-- coverage: 4.4.41 | exactPractice | Habitual practice with dharma or adharma as the accusative object optionally gives ṭhak. A single performance is excluded.
-- reading: 4.4.41 | exactPractice | Kāśikā including the adharma supplement as explained by the Nyāsa and reading carati as āsevana. | The analysis distinguishes habitual conduct from a single act and supplies the first accusative object and its lexical identity. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactPractice : RuleExact "4.4.41" (defaultRun .acc .object .practice ethicalTerm) practiceSpec := by
  constructor
  · intro q
    simp [default_iff, ethicalTerm, practiceSpec]
  · exact ⟨⟨accusative "aDarma" .practice,add "aDarma" .Wak⟩,rfl⟩
  · exact ⟨⟨accusative "Darma" .isolatedAct,add "Darma" .Wak⟩,rfl⟩


end Panini.Certified.Taddhita
