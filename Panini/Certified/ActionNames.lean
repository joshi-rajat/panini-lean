import Panini.Certified.ActionNouns
import Panini.Certified.ActionRelations
import Panini.Certified.InstrumentNames

/-!
# Naming and measurement in the third pāda of the third chapter

Inputs carry lexical and semantic analyses at the point of kṛt selection.
A name can be a common noun. It denotes a conventionally designated
entity or activity. The suffixes include their markers. Only a stipulation
of a specific word includes that word's realization. Other changes,
including feminine endings and the phonology of the full word, are later.
-/
namespace Panini.Certified.ActionNames

/-! ## Nonagent names

The AVG Sūtrasūcī specifies rūḍhārtha, the conventional reading, and
quotes the Siddhāntakaumudī on the extent of the heading. We test
both the initial ghañ grant and passage of this semantic alternative
to the ensuing rules. Inheriting it is distinct from issuing ghañ at
each recipient. A recipient can introduce its own restriction or
stipulation. The separate action heading comes from 18.

The Kāśikā has a different use of ca, allowing occasional derivatives
outside names. Its illustrations dāya and lābha are not an exhaustive
classification of such uses. Here we use the strict AVG formulation.
-/
section Participants
open ActionNouns

inductive Question where
  | grant (q : Query)
  | transmit (n : Nat) (meaning : Meaning)

def participant : Meaning → Bool
  | .participant r name => name && r != .agent
  | _ => false

def Nonagent (m : Meaning) :=
  m = .participant .object true ∨ m = .participant .instrument true ∨
  m = .participant .recipient true ∨ m = .participant .source true ∨
  m = .participant .locus true

theorem participant_iff (m : Meaning) : participant m = true ↔ Nonagent m := by
  cases m with
  | participant r b => cases r <;> cases b <;> simp [participant,Nonagent]
  | _ => simp [participant,Nonagent]

def nonagentGrant : Question → Bool
  | .grant q => applyTo (fun x => participant x.meaning) Input.sounds [.ghan] q
  | .transmit n m => (List.range' 20 93).contains n && participant m

def NonagentReading : Question → Prop
  | .grant q => Nonagent q.x.meaning ∧ Gives q .ghan
  | .transmit n m => 20 ≤ n ∧ n < 113 ∧ Nonagent m

private def bag (name : Bool) : Query :=
  ⟨{key := "siv",sounds := "siv",preverbs := [.pra],meaning := .participant .object name},
    [.pra],"siv",.ghan⟩

-- coverage: 3.3.19 | exactNonagent | Grant ghañ for each of the five nonagent kārakas in naming use and convey this semantic heading through 112.
-- reading: 3.3.19 | exactNonagent | AVG Sūtrasūcī on conventional meaning and Siddhāntakaumudī on inheriting the heading before 113. This strict reading differs from Kāśikā on occasional non-names. | Dhātu with its preverbs and denotation and proposed attachment, or recipient rule number in 3.3 with proposed semantic alternative. | https://avg-sanskrit.org/documents/सूत्र-सूचिः-part-iii/
theorem exactNonagent : RuleExact "3.3.19" nonagentGrant NonagentReading := by
  refine ⟨?_,⟨.grant (bag true),by decide⟩,⟨.grant (bag false),by decide⟩⟩
  intro q
  cases q with
  | grant a => simp [nonagentGrant,NonagentReading,apply_iff,participant_iff,Gives]
  | transmit n m =>
    simp [nonagentGrant,NonagentReading,participant_iff,List.mem_range',and_assoc]
    rw [← and_assoc]
    apply and_congr_left
    intro _
    constructor
    · rintro ⟨i,hi,he⟩
      omega
    · exact fun h => ⟨n - 20,by omega,by omega⟩

end Participants

/-! ## Quantification

Kāśikā and Nyāsa on 20 take ākhyā to include counting, even where
there is no fixed unit like a prastha. The two facts below concern
the interpretation of the derivative, not the mere nearby occurrence
of a numeral. Sarvebhyaḥ covers both the ac and ap domains. On the
reading in which these are the two defaults displaced, we implement
the intervention on each derivation separately. A feminine formation
such as tilocchriti keeps its independent affix. Other prescriptions
and the separate dāra and jāra supplement do not enter this replacement.
-/
section Quantity
open ActionNouns

inductive Default where
  | ordinary (a : Affix)
  | feminine (a : String)
  deriving DecidableEq

structure Assessment where
  request : Query
  prior : Default

def quantify (q : Assessment) :=
  let a := q.prior
  [Default.ordinary .ac,.ordinary .ap].contains a &&
    select (fun x => has x .measure || has x .count) [.ghan] q.request

def Measure (q : Assessment) :=
  (q.prior = .ordinary .ac ∨ q.prior = .ordinary .ap) ∧
  Ordinary q.request.x ∧
  (.measure ∈ q.request.x.facts ∨ .count ∈ q.request.x.facts) ∧
  Gives q.request .ghan

private def heap (a : Default) : Assessment :=
  ⟨⟨{key := "ci", sounds := "ci", preverbs := [.nis], facts := [.count]},
      [.nis],"ci",.ghan⟩,a⟩

-- coverage: 3.3.20 | exactMeasure | Override both ac and ap with ghañ on all verbal bases expressing a measure or count, preserving separate feminine prescriptions.
-- reading: 3.3.20 | exactMeasure | Kāśikā and Nyāsa on the reach of sarvebhyaḥ and ākhyā. This is the local replacement in the ac and ap domains under the ordinary action and nonagent naming headings. | Current dhātu, preverbs, denotation, quantity or counting sense, competing prescription and proposed result. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.20.htm
theorem exactMeasure : RuleExact "3.3.20" quantify Measure := by
  refine ⟨?_,⟨heap (.ordinary .ap),by decide⟩,⟨heap (.feminine "ktin"),by decide⟩⟩
  intro q
  simp [quantify,Measure,one,has]

theorem inheritedAtTwenty (x : Input) :
    Ordinary x ↔ x.meaning = .action ∨
      nonagentGrant (.transmit 20 x.meaning) = true := by
  rw [exactNonagent.iff_spec]
  cases h : x.meaning with
  | participant r b =>
    cases r <;> cases b <;> simp [Ordinary,NonagentReading,Nonagent,h]
  | _ => simp [Ordinary,NonagentReading,Nonagent,h]

theorem feminineProtected (q : Query) (a : String) :
    quantify ⟨q,.feminine a⟩ = false := by
  simp [quantify]

end Quantity

/-! ## Feminine names

The Kāśikā states the condition generally, independently of the
preceding disease prescription. The examples are games. The
[Padamañjarī](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः)
expands them with yasyām. The game is the locus in which the breaking,
gathering or eating occurs. An object of the breaking can itself
be the accompanying noun. It need not be the role of the derivative.
-/
section Names
open ActionRelations

def namedFeminine (x : Input) := feminine x && x.name

def NamedReading (q : Query) :=
  q.x.gender = .fem ∧ q.x.name = true ∧
    (q.x.sense = .action ∨ q.x.sense = .object ∨ q.x.sense = .means ∨
     q.x.sense = .recipient ∨ q.x.sense = .source ∨ q.x.sense = .locus) ∧
    Gives q .nvul

private def play (tree : String) (n : Bool) : Query :=
  let x : Input :=
    {key := "bhañj",sounds := "bhañj", left.companion := .noun tree .object,
     gender := .fem, sense := .locus, name := n}
  ⟨x,x.left,x.sounds,add .nvul⟩

-- coverage: 3.3.109 | exactFeminineName | Attach ṇvul to a dhātu for a feminine conventional name in the action or nonagent kāraka headings.
-- reading: 3.3.109 | exactFeminineName | Kāśikā on the new general naming condition, with Padamañjarī on the locus denoted by the examples. This grant precedes competition with special formations. | Analyzed dhātu and context, gender, conventional naming, denotation of the derivative and proposed product. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactFeminineName :
    RuleExact "3.3.109" (applyOne namedFeminine .nvul) NamedReading := by
  refine ⟨?_,⟨play "śāla" true,by decide⟩,⟨play "śāla" false,by decide⟩⟩
  intro q
  cases h : q.x.sense <;>
    simp [one,namedFeminine,feminine,actionOrName,NamedReading,h,and_assoc]

end Names

/-! ## Stipulated ghañ stems

The Bhāṣāvṛtti counts six, ṣaḍ ime, and derives nyāya from ni
and iṇ. We adopt its count and root analysis. This is different from
the Kāśikā's supplementary avahāra via ca. For the six specific
instrument and locus paraphrases see also the
[Kāśikā](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/).
Root keys iṅ and iṇ distinguish studying and going. The ā plus vi
analysis of āvāya follows [S. C. Vasu](https://www.ashtadhyayi.com/vasu_english/12?scroll=vasu_english-33122).
The listed stems are stipulated before nominal endings.
-/
section Chapter
open InstrumentNames CompoundGender

def chapters : List Item :=
  [⟨⟨"adhi","iṅ",.locus⟩,"adhyāya"⟩, ⟨⟨"ni","iṇ",.instrument⟩,"nyāya"⟩,
   ⟨⟨"ud","yu",.locus⟩,"udyāva"⟩, ⟨⟨"sam","hṛ",.instrument⟩,"saṃhāra"⟩,
   ⟨⟨"ā","dhṛ",.locus⟩,"ādhāra"⟩, ⟨⟨"ā","vi",.locus⟩,"āvāya"⟩]

def Six (q : NameTest) :=
  IL q.site ∧ q.site.naming = true ∧ q.out.1 = .ghan ∧
  (At q ⟨"adhi","iṅ",.locus⟩ "adhyāya" ∨ At q ⟨"ni","iṇ",.instrument⟩ "nyāya" ∨
   At q ⟨"ud","yu",.locus⟩ "udyāva" ∨ At q ⟨"sam","hṛ",.instrument⟩ "saṃhāra" ∨
   At q ⟨"ā","dhṛ",.locus⟩ "ādhāra" ∨ At q ⟨"ā","vi",.locus⟩ "āvāya")

-- coverage: 3.3.122 | exactSix | Stipulate the six masculine ghañ names with the instrument and locus paraphrases, including nyāya from ni and iṇ.
-- reading: 3.3.122 | exactSix | Bhāṣāvṛtti counts six and specifies ni with iṇ. It does not include the additional avahāra of the Kāśikā in this enumeration. | Preceding element, lexical root, role, gender, naming use and proposed affix and stem. | https://sa.wikisource.org/wiki/भाषावृत्तिः/तृतीयोऽध्यायः/तृतीयः_पादः
theorem exactSix : RuleExact "3.3.122" (check (prescribed chapters .ghan)) Six := by
  refine ⟨?_,⟨⟨exampleFrame "ni" "iṇ" .instrument,(.ghan,"nyāya")⟩,rfl⟩,
    ⟨⟨exampleFrame "adhi" "iṅ" .locus,(.gha,"adhyāya")⟩,rfl⟩⟩
  intro q
  simp [prescribed_iff,chapters,Six]

end Chapter

end Panini.Certified.ActionNames
