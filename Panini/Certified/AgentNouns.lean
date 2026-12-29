import Panini.RuleExact

/-!
# Upapada-conditioned kṛt affixes in 3.2

* [Kāśikā on III.2](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/)
* [Padamañjarī on III.2](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः)
* [Nyāsa on the compound ending in bhaya](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.43.htm)
* [Nyāsa on the scope of supi](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.61.htm)

This is the step which attaches a particular **marked** kṛt to an
analyzed dhātu with its upapada. Inputs are lexical entries, not raw
strings to parse. No time restriction is assumed. We test the individual
instruction before competition among affixes. A prohibition identifies
the particular formation it vetoes. We also test interactions among the
rules for karoti. General usage judgements, independent vārttikas adding
new lexical items and subsequent rules such as it deletion, mum, feminine
formation or retention of a case ending are separate. In particular
the two fixed m insertions with vāc and pur occur under 6.3.69.

Following Kāśikā 4 and 61, we distinguish karmopapada from a general
subanta. The nominal is syntactically related to this very root. Its
key is the grammatical head under tadantavidhi (43, e.g. a-bhaya),
after identification of gender derivatives where applicable. Nonfinal
constituents of a compound are carried along independently. Lexical
identity always includes the sense and conjugation where specified, e.g.
kṛ is karoti, not the root of injuring. A key may cover homonyms where
the rule does not distinguish them. The separate field for the final
sound concerns the **current** dhātu, e.g. after ā substitution.

We carry anupasarge in the unprefixed series, as in the pinned
anuvṛtti data and the explicit discussion in Padamañjarī 13.
The preverb list records actual governing preverbs, nearest first.
In the preverb-specific branches we follow Padamañjarī 6. The
anupasarge restriction survives except for the named preverb itself.
Thus even a chain ending in pra fails at 6 if sam precedes it, as in
gosampradāya. From 61 a preverb itself can fill the upapada slot.
-/
namespace Panini.Certified.AgentNouns

inductive Base where
  | root (id : String)
  | derived (inner affix : String)
  deriving DecidableEq

inductive Link where
  | object | locus | agent | means | otherSup | absent
  deriving DecidableEq

inductive Meaning where | agent | instrument | action | other
  deriving DecidableEq

/-- These are properties of the predication, its arguments or its
conventional use. They may overlap, e.g. habitual conduct and a name.
A lift may be actual or potential. A life stage is precisely the
age revealed by this activity. The mark foretells death of the object.
Unaided power is the agent's own exceptional capacity. -/
inductive Feature where
  | lazy | givesJoy | lift | lifeStage | habitual | elephant | informer
  | name | invariableCause | compliance | wages | rice | calf | animal
  | measuredQuantity | negatedVerb | seclusion | prescribedVow
  | blessing | deathMark | unaidedPower | artisan
  | opaqueName | human
  | expressedSource | cvi | perception
  deriving DecidableEq

structure Frame where
  base : Base
  last : String := ""
  prep : List String := []
  word : String
  headFinal : String := ""
  preceding : List String := []
  link : Link := .object
  meaning : Meaning := .agent
  traits : List Feature := []
  intransitive : Bool := false
  heldBefore : Bool := false
  holdsAfter : Bool := false
  vedic : Bool := false
  deriving DecidableEq

inductive Part where
  | nominal (key : String)
  | cvi
  | preverb (key : String)
  | verb (base : Base)
  | krt (affix : String)
  deriving DecidableEq

inductive Decision where
  | grant (parts : List Part)
  | veto (parts : List Part)
  deriving DecidableEq

structure Query where
  f : Frame
  out : Decision

def members (f : Frame) : List Part :=
  if f.link == .absent then [] else
    (f.preceding ++ [f.word]).map Part.nominal ++
      (if f.traits.contains .cvi then [.cvi] else [])

def build (f : Frame) (a : String) : List Part :=
  members f ++ (f.prep.map Part.preverb).reverse ++ [.verb f.base, .krt a]

def attach (f : Frame) (a : String) : Query := ⟨f, .grant (build f a)⟩
def forbid (f : Frame) (a : String) : Query := ⟨f, .veto (build f a)⟩

def offer (q : Query) (guard : Bool) (affixes : List String) :=
  guard && affixes.any (fun a => q.out == Decision.grant (build q.f a))

/-- The relational specification strips the proposed suffix and verb
from the right, then matches the preverbs and the nominal in reverse. -/
def Formation (f : Frame) (a : String) (xs : List Part) :=
  xs.reverse = .krt a :: .verb f.base :: (f.prep.map Part.preverb ++
    (if f.link = .absent then [] else
      (if Feature.cvi ∈ f.traits then [Part.cvi] else []) ++
         (.nominal f.word :: f.preceding.reverse.map Part.nominal)))

def Takes (q : Query) (a : String) :=
  ∃ xs, q.out = .grant xs ∧ Formation q.f a xs

def Bars (q : Query) (a : String) :=
  ∃ xs, q.out = .veto xs ∧ Formation q.f a xs

theorem formation_iff (f : Frame) (a : String) (xs : List Part) :
    Formation f a xs ↔ xs = build f a := by
  constructor
  · intro h
    unfold Formation at h
    by_cases ha : f.link = .absent <;> by_cases hc : Feature.cvi ∈ f.traits <;>
      simpa [build,members,ha,hc] using congrArg List.reverse h
  · rintro rfl
    by_cases ha : f.link = .absent <;> by_cases hc : Feature.cvi ∈ f.traits <;>
      simp [Formation,build,members,ha,hc]

theorem offer_iff (q : Query) (b : Bool) (asuf : List String) :
    offer q b asuf = true ↔ b = true ∧ ∃ a ∈ asuf, Takes q a := by
  simp [offer,List.any_eq_true,Takes,formation_iff]

def has (f : Frame) (m : Feature) := f.traits.contains m
def plain (f : Frame) := f.meaning == .agent && f.prep.isEmpty
def object (f : Frame) := plain f && f.link == .object
def nominal (f : Frame) := plain f && !(f.link == .absent)
def prefixed (f : Frame) (p : String) :=
  f.meaning == .agent && f.link == .object && f.prep == [p]

def Plain (f : Frame) := f.meaning = .agent ∧ f.prep = []
def Object (f : Frame) := Plain f ∧ f.link = .object
def Nominal (f : Frame) := Plain f ∧ f.link ≠ .absent
def Prefixed (f : Frame) (p : String) :=
  f.meaning = .agent ∧ f.link = .object ∧ f.prep.head? = some p ∧ f.prep.tail = []

theorem prefixed_iff (f : Frame) (p : String) : prefixed f p = true ↔ Prefixed f p := by
  cases hp : f.prep <;> simp [prefixed,Prefixed,hp,and_assoc]

theorem plain_iff (f : Frame) : plain f = true ↔ Plain f := by simp [plain,Plain]
theorem object_iff (f : Frame) : object f = true ↔ Object f := by simp [object,Object,plain_iff]
theorem nominal_iff (f : Frame) : nominal f = true ↔ Nominal f := by simp [nominal,Nominal,plain_iff]

/-! ## The ā condition and the specially prefixed roots -/

def longA (q : Query) := offer q (object q.f && q.f.last == "ā") ["ka"]
def LongASpec (q : Query) := Object q.f ∧ q.f.last = "ā" ∧ Takes q "ka"

private def cow : Frame := {base := .root "dā", last := "ā", word := "go"}

-- coverage: 3.2.3 | exactLongA | Attach ka to an unprefixed ā-final dhātu with an object upapada.
-- reading: 3.2.3 | exactLongA | Kāśikā and Nyāsa qualify the dhātu with anupasarge. This is the general ka proposal subject to more specific prescriptions. | Current final sound, governing preverbs, nominal link, derivative meaning and proposed marked formation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.3.htm
theorem exactLongA : RuleExact "3.2.3" longA LongASpec := by
  refine ⟨?_, ⟨attach cow "ka",by decide⟩, ⟨attach {cow with prep := ["sam"]} "ka",by decide⟩⟩
  intro q
  simp [longA,LongASpec,offer_iff,object_iff,and_assoc]


private def joy : Frame :=
  {base := .root "nud", prep := ["apa"], word := "śoka", traits := [.givesJoy]}

def idle (q : Query) := offer q (
  (prefixed q.f "pari" && q.f.base == .root "mṛj" && q.f.word == "tunda" && has q.f .lazy) ||
  (prefixed q.f "apa" && q.f.base == .root "nud" && q.f.word == "śoka" && has q.f .givesJoy)) ["ka"]

def IdleSpec (q : Query) :=
  ((Prefixed q.f "pari" ∧ q.f.base = .root "mṛj" ∧ q.f.word = "tunda" ∧ .lazy ∈ q.f.traits) ∨
   (Prefixed q.f "apa" ∧ q.f.base = .root "nud" ∧ q.f.word = "śoka" ∧ .givesJoy ∈ q.f.traits)) ∧ Takes q "ka"

-- coverage: 3.2.5 | exactIdle | Attach ka for the two ordered pairings tunda with pari-mṛj and śoka with apa-nud in their respective senses.
-- reading: 3.2.5 | exactIdle | Kāśikā with the restriction explained by Padamañjarī, idleness in the first case and bringing happiness in the second. | Lexical object, root, actual preverb, idleness or production of happiness and agent output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactIdle : RuleExact "3.2.5" idle IdleSpec := by
  refine ⟨?_, ⟨attach joy "ka", by decide⟩,
    ⟨attach {joy with traits := []} "ka", by decide⟩⟩
  intro q
  simp [idle,IdleSpec,offer_iff,prefixed_iff,has,and_assoc,or_assoc]

def pra (q : Query) := offer q (
  prefixed q.f "pra" && [Base.root "dā",.root "jñā"].contains q.f.base) ["ka"]

def PraSpec (q : Query) :=
  Prefixed q.f "pra" ∧ (q.f.base = .root "dā" ∨ q.f.base = .root "jñā") ∧ Takes q "ka"

-- coverage: 3.2.6 | exactPra | Add ka with an object and pra before dā or jñā.
-- reading: 3.2.6 | exactPra | Padamañjarī takes dadāti as illustrative of the dā family and jānāti literally. The inherited restriction permits pra alone. | Root key dā for all dā forms, jñā for jānāti, preverb chain, object and agent analysis. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactPra : RuleExact "3.2.6" pra PraSpec := by
  refine ⟨?_, ⟨attach {cow with prep := ["pra"]} "ka", by decide⟩,
    ⟨attach {cow with prep := ["pari"]} "ka", by decide⟩⟩
  intro q
  simp [pra,PraSpec,offer_iff,prefixed_iff,List.contains_iff_mem,and_assoc,or_assoc]

def count (q : Query) := offer q (
  prefixed q.f "sam" && q.f.base == .root "khyā") ["ka"]

def CountSpec (q : Query) :=
  Prefixed q.f "sam" ∧ q.f.base = .root "khyā" ∧ Takes q "ka"

-- coverage: 3.2.7 | exactCount | Attach ka after sam-khyā with an object upapada.
-- reading: 3.2.7 | exactCount | Kāśikā licenses this particular prefixed formation, as in gosaṃkhya. | Analyzed khyā including the appropriate root substitute, governor list and object relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactCount : RuleExact "3.2.7" count CountSpec := by
  refine ⟨?_, ⟨attach {cow with base := .root "khyā", prep := ["sam"]} "ka", by decide⟩,
    ⟨attach {cow with base := .root "khyā", prep := ["pra"]} "ka", by decide⟩⟩
  intro q
  simp [count,CountSpec,offer_iff,prefixed_iff,and_assoc,or_assoc]

/-! ## The ac series -/

private def burden : Frame := {base := .root "hṛ", word := "bhāra", traits := [.lift]}

def carry (q : Query) := offer q (
  object q.f && q.f.base == .root "hṛ" && !has q.f .lift) ["ac"]

def CarrySpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "hṛ" ∧ .lift ∉ q.f.traits ∧ Takes q "ac"

-- coverage: 3.2.9 | exactCarry | Attach ac with object and unprefixed hṛ outside the lifting sense.
-- reading: 3.2.9 | exactCarry | Kāśikā understands udyamana as raising up. A lifting context is treated separately in 10. | Harati, object upapada, preverbs, sense of the act and agent formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactCarry : RuleExact "3.2.9" carry CarrySpec := by
  refine ⟨?_, ⟨attach {burden with word := "aṃśa", traits := []} "ac", by decide⟩,
    ⟨attach burden "ac", by decide⟩⟩
  intro q
  simp [carry,CarrySpec,offer_iff,object_iff,has,and_assoc,or_assoc]

def age (q : Query) := offer q (
  object q.f && q.f.base == .root "hṛ" && has q.f .lift && has q.f .lifeStage) ["ac"]

def AgeSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "hṛ" ∧ .lift ∈ q.f.traits ∧ .lifeStage ∈ q.f.traits ∧ Takes q "ac"

-- coverage: 3.2.10 | exactAge | Extend ac to age-indicating lifting by hṛ, whether actual or potential.
-- reading: 3.2.10 | exactAge | Kāśikā specifies the additional udyamana case where the activity reveals a bodily stage of life. | Lifting sense including capacity, age indicated by it, preverb status, nominal relation and agent. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.10.htm
theorem exactAge : RuleExact "3.2.10" age AgeSpec := by
  refine ⟨?_, ⟨attach {burden with word := "kavaca", traits := [.lift,.lifeStage]} "ac", by decide⟩,
    ⟨attach burden "ac", by decide⟩⟩
  intro q
  simp [age,AgeSpec,offer_iff,object_iff,has,and_assoc,or_assoc]

def gather (q : Query) := offer q (
  prefixed q.f "ā" && q.f.base == .root "hṛ" && has q.f .habitual) ["ac"]

def GatherSpec (q : Query) :=
  Prefixed q.f "ā" ∧ q.f.base = .root "hṛ" ∧ .habitual ∈ q.f.traits ∧ Takes q "ac"

-- coverage: 3.2.11 | exactGather | Attach ac when bringing the object with ā-hṛ is characteristic of the agent.
-- reading: 3.2.11 | exactGather | Kāśikā takes tācchīlya as natural inclination. The special āṅ branch uses neither an age nor a lifting test. | Root, full preverb list, object and habitual disposition. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactGather : RuleExact "3.2.11" gather GatherSpec := by
  refine ⟨?_, ⟨attach {burden with prep := ["ā"], word := "phala", traits := [.habitual]} "ac", by decide⟩,
    ⟨attach {burden with prep := ["ā"]} "ac", by decide⟩⟩
  intro q
  simp [gather,GatherSpec,offer_iff,prefixed_iff,has,and_assoc,or_assoc]

def worthy (q : Query) := offer q (
  object q.f && q.f.base == .root "arh") ["ac"]

def WorthySpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "arh" ∧ Takes q "ac"

-- coverage: 3.2.12 | exactWorthy | Attach ac to unprefixed arh with an object.
-- reading: 3.2.12 | exactWorthy | Kāśikā takes arh pūjāyām, retaining karmopapada and dropping the habitual sense. Later feminine formation is distinct. | Dhātu, object relation, preverb status and agent formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactWorthy : RuleExact "3.2.12" worthy WorthySpec := by
  refine ⟨?_, ⟨attach {base := .root "arh", word := "pūjā"} "ac", by decide⟩,
    ⟨attach {base := .root "arh", word := "pūjā", link := .means} "ac", by decide⟩⟩
  intro q
  simp [worthy,WorthySpec,offer_iff,object_iff,and_assoc,or_assoc]

private def ear : Frame :=
  {base := .root "jap", word := "karṇa", link := .locus, traits := [.informer]}

def whisper (q : Query) := offer q (
  nominal q.f &&
  ((q.f.word == "stamba" && q.f.base == .root "ram" && has q.f .elephant) ||
   (q.f.word == "karṇa" && q.f.base == .root "jap" && has q.f .informer))) ["ac"]

def WhisperSpec (q : Query) :=
  Nominal q.f ∧
  ((q.f.word = "stamba" ∧ q.f.base = .root "ram" ∧ .elephant ∈ q.f.traits) ∨
   (q.f.word = "karṇa" ∧ q.f.base = .root "jap" ∧ .informer ∈ q.f.traits)) ∧ Takes q "ac"

-- coverage: 3.2.13 | exactWhisper | Select ac for stamba with ram of an elephant and karṇa with jap of an informer.
-- reading: 3.2.13 | exactWhisper | Kāśikā and Nyāsa pair the subantas in order and restrict the respective agents. Later locative aluk is separate. | Unprefixed dhātu, accompanying subanta and referent of the agent. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.13.htm
theorem exactWhisper : RuleExact "3.2.13" whisper WhisperSpec := by
  refine ⟨?_, ⟨attach ear "ac", by decide⟩,
    ⟨attach {ear with traits := []} "ac", by decide⟩⟩
  intro q
  simp [whisper,WhisperSpec,offer_iff,nominal_iff,has,and_assoc,or_assoc]


private def shankara : Frame :=
  {base := .root "kṛ", word := "śam", traits := [.name,.habitual]}

def auspicious (q : Query) := offer q (
  nominal q.f && (q.f.intransitive || q.f.link == .object) &&
  q.f.word == "śam" && has q.f .name) ["ac"]

def AuspiciousSpec (q : Query) :=
  Nominal q.f ∧ (q.f.intransitive = true ∨ q.f.link = .object) ∧
  q.f.word = "śam" ∧ .name ∈ q.f.traits ∧ Takes q "ac"

-- coverage: 3.2.14 | exactAuspicious | Select ac with śam in a name across dhātus, including the overlap with habitual kṛ.
-- reading: 3.2.14 | exactAuspicious | Kāśikā on 4 and 14, with Nyāsa on priority over 20. A transitive reading relates śam as object, otherwise supi applies. | The analyzed dhātu, valency, śam link and naming use. Priority is also applied in the joint decision below. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.14.htm
theorem exactAuspicious : RuleExact "3.2.14" auspicious AuspiciousSpec := by
  refine ⟨?_, ⟨attach shankara "ac", by decide⟩,
    ⟨attach {shankara with traits := [.habitual]} "ac", by decide⟩⟩
  intro q
  simp [auspicious,AuspiciousSpec,offer_iff,nominal_iff,has,and_assoc,or_assoc]

def lie (q : Query) := offer q (
  plain q.f && q.f.link == .locus && q.f.base == .root "śī") ["ac"]

def LieSpec (q : Query) :=
  Plain q.f ∧ q.f.link = .locus ∧ q.f.base = .root "śī" ∧ Takes q "ac"

-- coverage: 3.2.15 | exactLie | Attach ac to śete with a locative support.
-- reading: 3.2.15 | exactLie | Kāśikā takes the subanta as adhikaraṇa. Supplemental prescriptions for instrumental and other relations are distinct. | Root śī, nominal and locus analysis, governing preverbs and proposed agent formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactLie : RuleExact "3.2.15" lie LieSpec := by
  refine ⟨?_, ⟨attach {base := .root "śī", word := "garta", link := .locus} "ac", by decide⟩,
    ⟨attach {base := .root "śī", word := "pārśva", link := .means} "ac", by decide⟩⟩
  intro q
  simp [lie,LieSpec,offer_iff,plain_iff,and_assoc,or_assoc]

private def roaming : Frame := {base := .root "car", word := "kuru", link := .locus}

def wander (q : Query) := offer q (
  plain q.f && q.f.link == .locus && q.f.base == .root "car") ["ṭa"]

def WanderSpec (q : Query) :=
  Plain q.f ∧ q.f.link = .locus ∧ q.f.base = .root "car" ∧ Takes q "ṭa"

-- coverage: 3.2.16 | exactWander | Attach marked ṭa to car in the inherited locus construction.
-- reading: 3.2.16 | exactWander | Kāśikā retains adhikaraṇa and changes the affix. Its marker matters to subsequent feminine derivation. | Dhātu car, nominal locus, absence of preverbs and proposed marked form. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactWander : RuleExact "3.2.16" wander WanderSpec := by
  refine ⟨?_, ⟨attach roaming "ṭa", by decide⟩,
    ⟨attach roaming "ac", by decide⟩⟩
  intro q
  simp [wander,WanderSpec,offer_iff,plain_iff,and_assoc,or_assoc]

def alms (q : Query) := offer q (
  plain q.f && q.f.base == .root "car" &&
  ((q.f.link == .object && ["bhikṣā","senā"].contains q.f.word) ||
    (q.f.link == .otherSup && q.f.word == "ādāya"))) ["ṭa"]

def AlmsSpec (q : Query) :=
  Plain q.f ∧ q.f.base = .root "car" ∧
  ((q.f.link = .object ∧ (q.f.word = "bhikṣā" ∨ q.f.word = "senā")) ∨
    (q.f.link = .otherSup ∧ q.f.word = "ādāya")) ∧ Takes q "ṭa"

-- coverage: 3.2.17 | exactAlms | Add the non-locus cases for ṭa with car, including the absolutive ādāya.
-- reading: 3.2.17 | exactAlms | Nyāsa takes bhikṣā and senā as objects and ādāya as lyabanta in the anterior-action sense. Loci are already covered by 16. | Root, actual upapada and link. The key ādāya denotes that absolutive with its indeclinable sup analysis. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.17.htm
theorem exactAlms : RuleExact "3.2.17" alms AlmsSpec := by
  refine ⟨?_, ⟨attach {roaming with word := "ādāya", link := .otherSup} "ṭa", by decide⟩,
    ⟨attach {roaming with word := "ādāya", link := .object} "ṭa", by decide⟩⟩
  intro q
  simp [alms,AlmsSpec,offer_iff,plain_iff,List.contains_iff_mem,and_assoc,or_assoc]

/-- In 18 and 51 the rule itself fixes an upapada shape. Only the
head, never the earlier members or the preverbs, is normalized. -/
def replaceHead (q : Query) (key : String) : Query :=
  {q with f := {q.f with word := key}}

def WithHead (q : Query) (key a : String) :=
  ∃ xs, q.out = .grant xs ∧ Formation {q.f with word := key} a xs

theorem replacement_iff (q : Query) (key a : String) :
    Takes (replaceHead q key) a ↔ WithHead q key a := by
  simp [Takes,replaceHead,WithHead]

private def first : Frame := {base := .root "sṛ", word := "agra", link := .agent}

def advance (q : Query) :=
  let h := if q.f.word == "agra" then "agre" else q.f.word
  offer (replaceHead q h) (nominal q.f && q.f.base == .root "sṛ" &&
    ["puras","agratas","agra"].contains q.f.word) ["ṭa"]

def AdvanceSpec (q : Query) :=
  Nominal q.f ∧ q.f.base = .root "sṛ" ∧ 
  ((q.f.word = "puras" ∧ WithHead q "puras" "ṭa") ∨
   (q.f.word = "agratas" ∧ WithHead q "agratas" "ṭa") ∨
   (q.f.word = "agra" ∧ WithHead q "agre" "ṭa"))

-- coverage: 3.2.18 | exactAdvance | Attach ṭa after sṛ with puras, agratas or agra and realize agra as agre.
-- reading: 3.2.18 | exactAdvance | Nyāsa fixes the e-final upapada even when the underlying relation is not locative. | Lexical keys before case realization, agra as bare lexical entry, sṛ and general subanta link. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.18.htm
theorem exactAdvance : RuleExact "3.2.18" advance AdvanceSpec := by
  refine ⟨?_, ⟨⟨first,.grant [.nominal "agre",.verb (.root "sṛ"),.krt "ṭa"]⟩, by decide⟩,
    ⟨attach first "ṭa", by decide⟩⟩
  intro q
  by_cases hp : q.f.word = "puras" <;> by_cases ht : q.f.word = "agratas" <;>
    by_cases ha : q.f.word = "agra" <;>
    simp_all [advance,AdvanceSpec,offer_iff,replacement_iff,nominal_iff,List.contains_iff_mem,and_assoc]

def prior (q : Query) := offer q (
  plain q.f && q.f.link == .agent && q.f.base == .root "sṛ" && q.f.word == "pūrva") ["ṭa"]

def PriorSpec (q : Query) :=
  Plain q.f ∧ q.f.link = .agent ∧ q.f.base = .root "sṛ" ∧ q.f.word = "pūrva" ∧ Takes q "ṭa"

-- coverage: 3.2.19 | exactPrior | Require pūrva to identify the agent for ṭa after sṛ.
-- reading: 3.2.19 | exactPrior | Kāśikā excludes the object reading where the agent moves to a previous place. | Nominal head, its role, agent denotation and lexical root. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactPrior : RuleExact "3.2.19" prior PriorSpec := by
  refine ⟨?_, ⟨attach {first with word := "pūrva"} "ṭa", by decide⟩,
    ⟨attach {first with word := "pūrva", link := .object} "ṭa", by decide⟩⟩
  intro q
  simp [prior,PriorSpec,offer_iff,plain_iff,and_assoc,or_assoc]

/-! ## Karoti, its three readings and an explicit veto -/

def motive (f : Frame) :=
  [Feature.invariableCause,.habitual,.compliance].any (fun m => has f m)

def Motive (f : Frame) :=
  .invariableCause ∈ f.traits ∨ .habitual ∈ f.traits ∨ .compliance ∈ f.traits

theorem motive_iff (f : Frame) : motive f = true ↔ Motive f := by
  simp [motive,Motive,has,List.contains_iff_mem]

def making (f : Frame) := object f && f.base == .root "kṛ" && motive f
def Making (f : Frame) := Object f ∧ f.base = .root "kṛ" ∧ Motive f

theorem making_iff (f : Frame) : making f = true ↔ Making f := by
  simp [making,Making,object_iff,motive_iff,and_assoc]

private def dutiful : Frame :=
  {base := .root "kṛ", word := "vacana", traits := [.compliance]}

def maker (q : Query) := offer q (
  making q.f) ["ṭa"]

def MakerSpec (q : Query) :=
  Making q.f ∧ Takes q "ṭa"

-- coverage: 3.2.20 | exactMaker | Propose ṭa for making the object under any of three semantic conditions.
-- reading: 3.2.20 | exactMaker | Padamañjarī on Kāśikā takes hetu as unfailing causation, tācchīlya as propensity and ānulomya as complying with another’s wishes. This precedes specific overrides. | Karoti, absence of preverbs, object, agent and semantic features of this use. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactMaker : RuleExact "3.2.20" maker MakerSpec := by
  refine ⟨?_, ⟨attach dutiful "ṭa", by decide⟩,
    ⟨attach {dutiful with traits := []} "ṭa", by decide⟩⟩
  intro q
  simp [maker,MakerSpec,offer_iff,making_iff,and_assoc,or_assoc]

def paid (q : Query) := offer q (
  object q.f && q.f.base == .root "kṛ" && q.f.word == "karman" && has q.f .wages) ["ṭa"]

def PaidSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "kṛ" ∧ q.f.word = "karman" ∧ .wages ∈ q.f.traits ∧ Takes q "ṭa"

-- coverage: 3.2.22 | exactPaid | Select ṭa for paid work with karman as object of karoti.
-- reading: 3.2.22 | exactPaid | Kāśikā takes karman lexically in addition to the inherited object condition and bhṛti as remuneration. | Object relation, head, remuneration sense, root and agent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactPaid : RuleExact "3.2.22" paid PaidSpec := by
  refine ⟨?_, ⟨attach {dutiful with word := "karman", traits := [.wages]} "ṭa", by decide⟩,
    ⟨attach {dutiful with traits := [.wages]} "ṭa", by decide⟩⟩
  intro q
  simp [paid,PaidSpec,offer_iff,object_iff,has,and_assoc,or_assoc]

def barredWords := ["śabda","śloka","kalaha","gāthā","vaira","cāṭu","sūtra","mantra","pada"]

private def verse : Frame := {dutiful with word := "śloka", traits := [.habitual]}

def vetoMaker (q : Query) :=
  maker {q with out := .grant (build q.f "ṭa")} && barredWords.contains q.f.word &&
    q.out == Decision.veto (build q.f "ṭa")

def VetoMakerSpec (q : Query) :=
  Making q.f ∧
  (q.f.word = "śabda" ∨ q.f.word = "śloka" ∨ q.f.word = "kalaha" ∨
   q.f.word = "gāthā" ∨ q.f.word = "vaira" ∨ q.f.word = "cāṭu" ∨
   q.f.word = "sūtra" ∨ q.f.word = "mantra" ∨ q.f.word = "pada") ∧ Bars q "ṭa"

-- coverage: 3.2.23 | exactVetoMaker | Veto exactly the ṭa formation of 20 with one of the nine specified objects.
-- reading: 3.2.23 | exactVetoMaker | Kāśikā and Nyāsa treat this as a prohibition of the otherwise available hetu and related proposal. It does not independently add aṇ. | Root and semantic context as in 20, object identity and complete proposed veto. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.23.htm
theorem exactVetoMaker : RuleExact "3.2.23" vetoMaker VetoMakerSpec := by
  refine ⟨?_, ⟨forbid verse "ṭa", by decide⟩,
    ⟨forbid {verse with traits := []} "ṭa", by decide⟩⟩
  intro q
  simp [vetoMaker,VetoMakerSpec,maker,offer_iff,making_iff,barredWords,
    List.contains_iff_mem,Takes,Bars,formation_iff,and_assoc]

def clump (q : Query) := offer q (
  object q.f && q.f.base == .root "kṛ" &&
  ((q.f.word == "stamba" && has q.f .rice) || (q.f.word == "śakṛt" && has q.f .calf))) ["in"]

def ClumpSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "kṛ" ∧
  ((q.f.word = "stamba" ∧ .rice ∈ q.f.traits) ∨
   (q.f.word = "śakṛt" ∧ .calf ∈ q.f.traits)) ∧ Takes q "in"

-- coverage: 3.2.24 | exactClump | Attach in for stamba with a rice plant and śakṛt with a calf.
-- reading: 3.2.24 | exactClump | Kāśikā with the vrīhi and vatsa restriction on the respective agents of karoti. | Root, object, preverb status and agent identity. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactClump : RuleExact "3.2.24" clump ClumpSpec := by
  refine ⟨?_, ⟨attach {base := .root "kṛ", word := "stamba", traits := [.rice]} "in", by decide⟩,
    ⟨attach {base := .root "kṛ", word := "stamba", traits := [.calf]} "in", by decide⟩⟩
  intro q
  simp [clump,ClumpSpec,offer_iff,object_iff,has,and_assoc,or_assoc]

def animal (q : Query) := offer q (
  object q.f && q.f.base == .root "hṛ" &&
  ["dṛti","nātha"].contains q.f.word && has q.f .animal) ["in"]

def AnimalSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "hṛ" ∧
  (q.f.word = "dṛti" ∨ q.f.word = "nātha") ∧ .animal ∈ q.f.traits ∧ Takes q "in"

-- coverage: 3.2.25 | exactAnimal | Attach in to hṛ with dṛti or nātha as object and a beast as the agent.
-- reading: 3.2.25 | exactAnimal | Kāśikā treats paśu as a restriction on the agent denoted by the suffix. | Root harati, preverbs, object upapada and paśu classification. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactAnimal : RuleExact "3.2.25" animal AnimalSpec := by
  refine ⟨?_, ⟨attach {base := .root "hṛ", word := "dṛti", traits := [.animal]} "in", by decide⟩,
    ⟨attach {base := .root "hṛ", word := "nātha"} "in", by decide⟩⟩
  intro q
  simp [animal,AnimalSpec,offer_iff,object_iff,has,List.contains_iff_mem,and_assoc,or_assoc]


def vedicIn (q : Query) := offer q (
  object q.f && q.f.vedic &&
  [Base.root "van I", .root "san I", .root "rakṣ", .root "math"].contains q.f.base) ["in"]

def VedicInSpec (q : Query) :=
  Object q.f ∧ q.f.vedic = true ∧
  (q.f.base = .root "van I" ∨ q.f.base = .root "san I" ∨ q.f.base = .root "rakṣ" ∨
    q.f.base = .root "math") ∧ Takes q "in"

-- coverage: 3.2.27 | exactVedicIn | Attach in to the four specified roots with an object in Vedic use.
-- reading: 3.2.27 | exactVedicIn | Padamañjarī identifies van and san as the paired bhvādi entries, excluding the tanādi homonyms. The others are rakṣ in protection and math in stirring. | Dhātupāṭha root identity, Vedic register, object link, preverb status and agent output. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactVedicIn : RuleExact "3.2.27" vedicIn VedicInSpec := by
  refine ⟨?_, ⟨attach {base := .root "san I", word := "go", vedic := true} "in", by decide⟩,
    ⟨attach {base := .root "san I", word := "go"} "in", by decide⟩⟩
  intro q
  simp [vedicIn,VedicInSpec,offer_iff,object_iff,List.contains_iff_mem,and_assoc,or_assoc]

/-! ## Khaś, with productive and lexical object conditions -/

def shake (q : Query) := offer q (
  object q.f && q.f.base == .derived "ej" "ṇic") ["khaś"]

def ShakeSpec (q : Query) :=
  Object q.f ∧ q.f.base = .derived "ej" "ṇic" ∧ Takes q "khaś"

-- coverage: 3.2.28 | exactShake | Attach marked khaś to causative ej with an object upapada.
-- reading: 3.2.28 | exactShake | Kāśikā takes eji as the ṇic formation from ejṛ kampane. The ordinary root alone does not qualify. | Full base with derivational suffix, object relation, preverb status and proposed agent formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactShake : RuleExact "3.2.28" shake ShakeSpec := by
  refine ⟨?_, ⟨attach {base := .derived "ej" "ṇic", word := "jana"} "khaś", by decide⟩,
    ⟨attach {base := .root "ej", word := "jana"} "khaś", by decide⟩⟩
  intro q
  simp [shake,ShakeSpec,offer_iff,object_iff,and_assoc,or_assoc]

def nose (q : Query) := offer q (
  object q.f &&
  ((q.f.word == "nāsikā" && [Base.root "dhmā",.root "dheṭ"].contains q.f.base) ||
    (q.f.word == "stana" && q.f.base == .root "dheṭ"))) ["khaś"]

def NoseSpec (q : Query) :=
  Object q.f ∧
  ((q.f.word = "nāsikā" ∧ (q.f.base = .root "dhmā" ∨ q.f.base = .root "dheṭ")) ∨
   (q.f.word = "stana" ∧ q.f.base = .root "dheṭ")) ∧ Takes q "khaś"

-- coverage: 3.2.29 | exactNose | Select khaś in exactly three pairings of nāsikā and stana with dhmā and dheṭ.
-- reading: 3.2.29 | exactNose | Kāśikā explicitly rejects simple ordered pairing. Nāsikā works with both roots, stana with dheṭ alone. | Lexical root, object head and link, preverbs and agent output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.29.htm
theorem exactNose : RuleExact "3.2.29" nose NoseSpec := by
  refine ⟨?_, ⟨attach {base := .root "dheṭ", word := "nāsikā"} "khaś", by decide⟩,
    ⟨attach {base := .root "dhmā", word := "stana"} "khaś", by decide⟩⟩
  intro q
  simp [nose,NoseSpec,offer_iff,object_iff,List.contains_iff_mem,and_assoc,or_assoc]

def bank (q : Query) := offer q (
  prefixed q.f "ud" && q.f.word == "kūla" &&
  [Base.root "ruj",.root "vah"].contains q.f.base) ["khaś"]

def BankSpec (q : Query) :=
  Prefixed q.f "ud" ∧ q.f.word = "kūla" ∧
  (q.f.base = .root "ruj" ∨ q.f.base = .root "vah") ∧ Takes q "khaś"

-- coverage: 3.2.31 | exactBank | Require both ud and the object kūla to attach khaś to ruj or vah.
-- reading: 3.2.31 | exactBank | Padamañjarī distinguishes the governing prefix ud from the upapada kūla. Both roots allow that combination. | Rujo bhaṅge or vah prāpaṇe, actual preverb chain, lexical object and agent. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactBank : RuleExact "3.2.31" bank BankSpec := by
  refine ⟨?_, ⟨attach {base := .root "vah", word := "kūla", prep := ["ud"]} "khaś", by decide⟩,
    ⟨attach {base := .root "vah", word := "kūla"} "khaś", by decide⟩⟩
  intro q
  simp [bank,BankSpec,offer_iff,prefixed_iff,List.contains_iff_mem,and_assoc,or_assoc]

def lick (q : Query) := offer q (
  object q.f && q.f.base == .root "lih" && ["vaha","abhra"].contains q.f.word) ["khaś"]

def LickSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "lih" ∧ (q.f.word = "vaha" ∨ q.f.word = "abhra") ∧ Takes q "khaś"

-- coverage: 3.2.32 | exactLick | Attach khaś to lih with the object vaha or abhra.
-- reading: 3.2.32 | exactLick | Kāśikā takes the two words as alternative objects. Ud from 31 does not carry over. | Root identity, object head and role, preverbs and agent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactLick : RuleExact "3.2.32" lick LickSpec := by
  refine ⟨?_, ⟨attach {base := .root "lih", word := "abhra"} "khaś", by decide⟩,
    ⟨attach {base := .root "lih", word := "kūla"} "khaś", by decide⟩⟩
  intro q
  simp [lick,LickSpec,offer_iff,object_iff,List.contains_iff_mem,and_assoc,or_assoc]

private def cooking : Frame :=
  {base := .root "pac", word := "prastha", traits := [.measuredQuantity]}

def measure (q : Query) := offer q (
  object q.f && q.f.base == .root "pac" && has q.f .measuredQuantity) ["khaś"]

def MeasureSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "pac" ∧ .measuredQuantity ∈ q.f.traits ∧ Takes q "khaś"

-- coverage: 3.2.33 | exactMeasure | Attach khaś to pac with a measure expression as object.
-- reading: 3.2.33 | exactMeasure | Padamañjarī understands a measure name used for the quantity cooked, excluding a literal vessel. The class is open. | Object, its measure-denoting use for a measured quantity, root and agent. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactMeasure : RuleExact "3.2.33" measure MeasureSpec := by
  refine ⟨?_, ⟨attach cooking "khaś", by decide⟩,
    ⟨attach {cooking with traits := []} "khaś", by decide⟩⟩
  intro q
  simp [measure,MeasureSpec,offer_iff,object_iff,has,and_assoc,or_assoc]

def nail (q : Query) := offer q (
  object q.f && q.f.base == .root "pac" && ["mita","nakha"].contains q.f.word) ["khaś"]

def NailSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "pac" ∧ (q.f.word = "mita" ∨ q.f.word = "nakha") ∧ Takes q "khaś"

-- coverage: 3.2.34 | exactNail | Allow khaś with pac for the objects mita and nakha without a measure condition.
-- reading: 3.2.34 | exactNail | Kāśikā gives this lexical extension outside the need for parimāṇa. The productive measure rule is separate. | Root pac, nominal object, preverb status and agent output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactNail : RuleExact "3.2.34" nail NailSpec := by
  refine ⟨?_, ⟨attach {cooking with word := "nakha", traits := []} "khaś", by decide⟩,
    ⟨attach cooking "khaś", by decide⟩⟩
  intro q
  simp [nail,NailSpec,offer_iff,object_iff,List.contains_iff_mem,and_assoc,or_assoc]

def pierce (q : Query) := offer q (
  object q.f && q.f.base == .root "tud" && ["vidhu","arus"].contains q.f.word) ["khaś"]

def PierceSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "tud" ∧ (q.f.word = "vidhu" ∨ q.f.word = "arus") ∧ Takes q "khaś"

-- coverage: 3.2.35 | exactPierce | Select khaś after tud with vidhu or arus as object.
-- reading: 3.2.35 | exactPierce | Kāśikā specifies vidhu and s-final arus. Subsequent mum and cluster reduction are independent. | Lexical root, object head before changes, nominal link and proposed agent formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactPierce : RuleExact "3.2.35" pierce PierceSpec := by
  refine ⟨?_, ⟨attach {base := .root "tud", word := "arus"} "khaś", by decide⟩,
    ⟨attach {base := .root "tud", word := "arus", link := .means} "khaś", by decide⟩⟩
  intro q
  simp [pierce,PierceSpec,offer_iff,object_iff,List.contains_iff_mem,and_assoc,or_assoc]

/-- In this exceptional combination the nominal key records the grouped
nañ and sūrya. The link is the object role of sūrya. The nañ may have
scope over the verb or over the nominal itself. Only the first scope
conveys the intended seclusion, without a factual test for seeing. -/
private def sheltered : Frame :=
  {base := .root "dṛś", word := "asūrya", traits := [.negatedVerb,.seclusion]}

def sun (q : Query) := offer q (
  object q.f &&
  ((q.f.word == "asūrya" && q.f.base == .root "dṛś" && has q.f .negatedVerb &&
    has q.f .seclusion) || (q.f.word == "lalāṭa" && q.f.base == .root "tap I"))) ["khaś"]

def SunSpec (q : Query) :=
  Object q.f ∧
  ((q.f.word = "asūrya" ∧ q.f.base = .root "dṛś" ∧ .negatedVerb ∈ q.f.traits ∧
    .seclusion ∈ q.f.traits) ∨ (q.f.word = "lalāṭa" ∧ q.f.base = .root "tap I")) ∧ Takes q "khaś"

-- coverage: 3.2.36 | exactSun | Attach khaś for the two respective pairings of asūrya with dṛś and lalāṭa with tap.
-- reading: 3.2.36 | exactSun | Kāśikā and Nyāsa take nañ to negate seeing the sun as an expression of seclusion. Negating the sun itself fails. | Analyzed nañ scope and seclusion meaning in the first pair, root, object relation and head in both. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.36.htm
theorem exactSun : RuleExact "3.2.36" sun SunSpec := by
  refine ⟨?_, ⟨attach sheltered "khaś", by decide⟩,
    ⟨attach {sheltered with traits := [.seclusion]} "khaś", by decide⟩⟩
  intro q
  simp [sun,SunSpec,offer_iff,object_iff,has,and_assoc,or_assoc]

/-! ## Khac and its competitors -/

def speech (q : Query) := offer q (
  object q.f && q.f.base == .root "vad" && ["priya","vaśa"].contains q.f.word) ["khac"]

def SpeechSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "vad" ∧ (q.f.word = "priya" ∨ q.f.word = "vaśa") ∧ Takes q "khac"

-- coverage: 3.2.38 | exactSpeech | Switch to marked khac for vad with priya or vaśa as object.
-- reading: 3.2.38 | exactSpeech | Kāśikā distinguishes khac from khaś by the final marker, relevant to later shortening. | Lexical object, root, preverb status and proposed agent formation with markers. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactSpeech : RuleExact "3.2.38" speech SpeechSpec := by
  refine ⟨?_, ⟨attach {base := .root "vad", word := "priya"} "khac", by decide⟩,
    ⟨attach {base := .root "vad", word := "priya"} "khaś", by decide⟩⟩
  intro q
  simp [speech,SpeechSpec,offer_iff,object_iff,List.contains_iff_mem,and_assoc,or_assoc]

private def enemy : Frame :=
  {base := .derived "tap I" "ṇic", word := "dviṣat", headFinal := "t"}

def torment (q : Query) := offer q (
  object q.f && [Base.derived "tap I" "ṇic", .derived "tap X" "ṇic"].contains q.f.base &&
  ((q.f.word == "dviṣat" && q.f.headFinal == "t") || q.f.word == "para")) ["khac"]

def TormentSpec (q : Query) :=
  Object q.f ∧
  (q.f.base = .derived "tap I" "ṇic" ∨ q.f.base = .derived "tap X" "ṇic") ∧
  ((q.f.word = "dviṣat" ∧ q.f.headFinal = "t") ∨ q.f.word = "para") ∧ Takes q "khac"

-- coverage: 3.2.39 | exactTorment | Attach khac to tāpi from either tap with para or t-final dviṣat.
-- reading: 3.2.39 | exactTorment | Nyāsa reads both ṇic formations, bhvādi tap in heating and curādi tap in burning. The second t restricts dviṣat, excluding dviṣatī. | Underlying root class, derivative, object head and its actual stem final after any feminine suffix, agent and preverbs. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.39.htm
theorem exactTorment : RuleExact "3.2.39" torment TormentSpec := by
  refine ⟨?_, ⟨attach enemy "khac", by decide⟩,
    ⟨attach {enemy with headFinal := "ī"} "khac", by decide⟩⟩
  intro q
  simp [torment,TormentSpec,offer_iff,object_iff,List.contains_iff_mem,and_assoc,or_assoc]

def silence (q : Query) := offer q (
  object q.f && q.f.base == .root "yam" && q.f.word == "vāc" && has q.f .prescribedVow) ["khac"]

def SilenceSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "yam" ∧ q.f.word = "vāc" ∧ .prescribedVow ∈ q.f.traits ∧ Takes q "khac"

-- coverage: 3.2.40 | exactSilence | Select khac with yam and object vāc when restraint is a prescribed vow.
-- reading: 3.2.40 | exactSilence | Kāśikā takes vrata as a rule prescribed by śāstra. Mere silence does not suffice. | Object, root, preverb status, vow status of the act and agent output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactSilence : RuleExact "3.2.40" silence SilenceSpec := by
  refine ⟨?_, ⟨attach {base := .root "yam", word := "vāc", traits := [.prescribedVow]} "khac", by decide⟩,
    ⟨attach {base := .root "yam", word := "vāc"} "khac", by decide⟩⟩
  intro q
  simp [silence,SilenceSpec,offer_iff,object_iff,has,and_assoc,or_assoc]

def fort (q : Query) := offer q (
  object q.f &&
  ((q.f.word == "pur" && q.f.base == .derived "dṝ" "ṇic") ||
   (q.f.word == "sarva" && q.f.base == .root "sah"))) ["khac"]

def FortSpec (q : Query) :=
  Object q.f ∧
  ((q.f.word = "pur" ∧ q.f.base = .derived "dṝ" "ṇic") ∨
   (q.f.word = "sarva" ∧ q.f.base = .root "sah")) ∧ Takes q "khac"

-- coverage: 3.2.41 | exactFort | Attach khac to dāri with pur or sah with sarva by ordered pairing.
-- reading: 3.2.41 | exactFort | Kāśikā applies yathāsaṃkhya. Padamañjarī identifies the dāri base by the sense of splitting, excluding fear and regard. | Dārayati derived from the splitting root or sah, object head and role, agency and preverbs. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactFort : RuleExact "3.2.41" fort FortSpec := by
  refine ⟨?_, ⟨attach {base := .derived "dṝ" "ṇic", word := "pur"} "khac", by decide⟩,
    ⟨attach {base := .root "sah", word := "pur"} "khac", by decide⟩⟩
  intro q
  simp [fort,FortSpec,offer_iff,object_iff,and_assoc,or_assoc]

def scrape (q : Query) := offer q (
  object q.f && q.f.base == .root "kaṣ" &&
  ["sarva","kūla","abhra","karīṣa"].contains q.f.word) ["khac"]

def ScrapeSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "kaṣ" ∧
  (q.f.word = "sarva" ∨ q.f.word = "kūla" ∨ q.f.word = "abhra" ∨ q.f.word = "karīṣa") ∧ Takes q "khac"

-- coverage: 3.2.42 | exactScrape | Attach khac to kaṣ with any of four specified objects.
-- reading: 3.2.42 | exactScrape | Kāśikā takes sarva, kūla, abhra and karīṣa as the alternative karmopapadas. | Root, lexical head of object, governing preverbs and agent output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactScrape : RuleExact "3.2.42" scrape ScrapeSpec := by
  refine ⟨?_, ⟨attach {base := .root "kaṣ", word := "karīṣa"} "khac", by decide⟩,
    ⟨attach {base := .root "kaṣ", word := "vaha"} "khac", by decide⟩⟩
  intro q
  simp [scrape,ScrapeSpec,offer_iff,object_iff,List.contains_iff_mem,and_assoc,or_assoc]

private def safety : Frame :=
  {base := .root "kṛ", word := "bhaya", preceding := ["a"], traits := [.invariableCause]}

def fear (q : Query) := offer q (
  object q.f && q.f.base == .root "kṛ" && ["megha","ṛti","bhaya"].contains q.f.word) ["khac"]

def FearSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "kṛ" ∧
  (q.f.word = "megha" ∨ q.f.word = "ṛti" ∨ q.f.word = "bhaya") ∧ Takes q "khac"

-- coverage: 3.2.43 | exactFear | Attach khac to karoti with an object ending in megha, ṛti or bhaya, retaining earlier members.
-- reading: 3.2.43 | exactFear | Kāśikā and Nyāsa extend to tadanta, including abhaya as the object of making. Khac prevails over ṭa in the shared domain. | Nominal constituents including final lexical head, role, root and preverbs. Joint choice below. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.43.htm
theorem exactFear : RuleExact "3.2.43" fear FearSpec := by
  refine ⟨?_, ⟨attach safety "khac", by decide⟩,
    ⟨attach {safety with preceding := ["bhaya"], word := "artha"} "khac", by decide⟩⟩
  intro q
  simp [fear,FearSpec,offer_iff,object_iff,List.contains_iff_mem,and_assoc,or_assoc]

private def good : Frame :=
  {base := .root "kṛ", word := "kṣema", traits := [.invariableCause]}

def welfare (q : Query) := offer q (
  object q.f && q.f.base == .root "kṛ" && ["kṣema","priya","madra"].contains q.f.word) ["aṇ","khac"]

def WelfareSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "kṛ" ∧
  (q.f.word = "kṣema" ∨ q.f.word = "priya" ∨ q.f.word = "madra") ∧ (Takes q "aṇ" ∨ Takes q "khac")

-- coverage: 3.2.44 | exactWelfare | Authorize aṇ and khac with karoti and any one of kṣema, priya or madra, excluding ṭa.
-- reading: 3.2.44 | exactWelfare | Kāśikā and Nyāsa take ca to retain khac and explicit aṇ to displace even the ṭa of 20. | Lexical head of object, root, preverbs and marked agent formation. Priority is exercised below. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.44.htm
theorem exactWelfare : RuleExact "3.2.44" welfare WelfareSpec := by
  refine ⟨?_, ⟨attach good "aṇ", by decide⟩,
    ⟨attach good "ṭa", by decide⟩⟩
  intro q
  simp [welfare,WelfareSpec,offer_iff,object_iff,List.contains_iff_mem,and_assoc,or_assoc]


/-!
The following resolves the specific conflicts with 20 discussed at
14, 23, 43 and 44. We probe the executable special prescriptions for
an actual proposal on this same frame. A veto is checked against the
formation being considered. Other competing kṛt rules are separate.
-/

def overrides (q : Query) := auspicious q || fear q || welfare q

def displaces (f : Frame) :=
  ["ac","khac","aṇ"].any (fun a => overrides (attach f a))

def resolve (q : Query) :=
  if displaces q.f then overrides q else maker q && !vetoMaker (forbid q.f "ṭa")

theorem displaces_iff (f : Frame) :
    displaces f = true ↔ ∃ out, overrides ⟨f,out⟩ = true := by
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
    exact ⟨.grant (build f a),ha⟩
  · rintro ⟨out,h⟩
    simp only [overrides, Bool.or_eq_true] at h
    apply List.any_eq_true.mpr
    rcases h with (ha|hb)|hc
    · refine ⟨"ac",by decide,?_⟩
      simp [auspicious,offer] at ha
      simp [attach,overrides,auspicious,offer,ha]
    · refine ⟨"khac",by decide,?_⟩
      simp [fear,offer] at hb
      simp [attach,overrides,fear,offer,hb]
    · refine ⟨"aṇ",by decide,?_⟩
      simp [welfare,offer] at hc
      simp [attach,overrides,welfare,offer,hc]

theorem matchingSpecialExcludesTa (f : Frame) (h : ∃ out, overrides ⟨f,out⟩ = true) :
    resolve (attach f "ṭa") = false := by
  have hh := (displaces_iff f).mpr h
  simp [resolve,attach,hh,overrides,auspicious,fear,welfare,offer,build]

theorem contrasts :
    maker (attach verse "ṭa") = true ∧ resolve (attach verse "ṭa") = false ∧
    resolve (attach dutiful "ṭa") = true ∧ resolve (attach shankara "ac") = true ∧
    resolve (attach safety "khac") = true ∧ resolve (attach safety "ṭa") = false ∧
    resolve (attach good "khac") = true ∧ resolve (attach good "aṇ") = true ∧
    resolve (attach good "ṭa") = false := by decide


/-! ## Nonagentive bhū and the name condition -/

private def fedBy : Frame :=
  {base := .root "bhū", word := "āśita", link := .agent, meaning := .instrument}

def fed (q : Query) := offer q (
  q.f.prep.isEmpty && q.f.link != .absent && q.f.base == .root "bhū" &&
  q.f.word == "āśita" && [Meaning.instrument,.action].contains q.f.meaning) ["khac"]

def FedSpec (q : Query) :=
  q.f.prep = [] ∧ q.f.link ≠ .absent ∧ q.f.base = .root "bhū" ∧
  q.f.word = "āśita" ∧ (q.f.meaning = .instrument ∨ q.f.meaning = .action) ∧ Takes q "khac"

-- coverage: 3.2.45 | exactFed | Attach khac with āśita and bhū to denote the instrument or the action.
-- reading: 3.2.45 | exactFed | Padamañjarī first reading of āśita as the fed agent of āś in the eating sense. The suffix itself denotes the means or event. | The appropriate lexical entry āśita, unprefixed bhavati, general nominal link and intended derivative meaning. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactFed : RuleExact "3.2.45" fed FedSpec := by
  refine ⟨?_, ⟨attach fedBy "khac", by decide⟩,
    ⟨attach {fedBy with meaning := .agent} "khac", by decide⟩⟩
  intro q
  simp [fed,FedSpec,offer_iff,List.contains_iff_mem,and_assoc,or_assoc]

/-- Opacity means that the name's current denotation does not
preserve the meanings of the constituents. In such names the subanta
can be related merely for purposes of the derivation. The two readings
of vṛ share one sūtra slot. Dam is the simple base, capable of a
transitive sense by implication of causation. -/
private def chariot : Frame :=
  {base := .root "tṝ", word := "ratha", link := .means, traits := [.name,.opaqueName]}

def named (q : Query) := offer q (
  nominal q.f && has q.f .name && (has q.f .opaqueName || q.f.link == .object) &&
  [Base.root "bhṛ",.root "tṝ",.root "vṛñ",.root "vṛṅ",.root "ji",.derived "dhṛñ" "ṇic",
   .root "sah",.root "tap I",.root "dam"].contains q.f.base) ["khac"]

def NamedSpec (q : Query) :=
  Nominal q.f ∧ .name ∈ q.f.traits ∧
  (.opaqueName ∈ q.f.traits ∨ q.f.link = .object) ∧
  (q.f.base = .root "bhṛ" ∨ q.f.base = .root "tṝ" ∨ q.f.base = .root "vṛñ" ∨
   q.f.base = .root "vṛṅ" ∨ q.f.base = .root "ji" ∨ q.f.base = .derived "dhṛñ" "ṇic" ∨
   q.f.base = .root "sah" ∨ q.f.base = .root "tap I" ∨ q.f.base = .root "dam") ∧ Takes q "khac"

-- coverage: 3.2.46 | exactNamed | Attach khac in names with the eight root slots, distinguishing transparent and opaque interpretations.
-- reading: 3.2.46 | exactNamed | Nyāsa requires the object in semantically transparent names and permits other subantas in opaque ones such as rathantara. Vṛ covers two roots and dhāri is ṇic-derived. | Root entry and derivation, naming and semantic transparency, nominal relation and proposed agent formation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.46.htm
theorem exactNamed : RuleExact "3.2.46" named NamedSpec := by
  refine ⟨?_, ⟨attach chariot "khac", by decide⟩,
    ⟨attach {chariot with traits := [.name]} "khac", by decide⟩⟩
  intro q
  simp [named,NamedSpec,offer_iff,nominal_iff,has,List.contains_iff_mem,and_assoc,or_assoc]

def goingName (q : Query) := offer q (
  nominal q.f && q.f.base == .root "gam" && has q.f .name) ["khac"]

def GoingNameSpec (q : Query) :=
  Nominal q.f ∧ q.f.base = .root "gam" ∧ .name ∈ q.f.traits ∧ Takes q "khac"

-- coverage: 3.2.47 | exactGoingName | Extend khac to gam with a subanta in a name.
-- reading: 3.2.47 | exactGoingName | Kāśikā states supy upapade and retains saṃjñā. Only gam continues into 48. | The nominal relation, meaning as a name, root gam and preverb status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactGoingName : RuleExact "3.2.47" goingName GoingNameSpec := by
  refine ⟨?_, ⟨attach {base := .root "gam", word := "suta", traits := [.name]} "khac", by decide⟩,
    ⟨attach {base := .root "gam", word := "suta"} "khac", by decide⟩⟩
  intro q
  simp [goingName,GoingNameSpec,offer_iff,nominal_iff,has,and_assoc,or_assoc]

def endpoint (q : Query) := offer q (
  object q.f && q.f.base == .root "gam" &&
  ["anta","atyanta","adhvan","dūra","pāra","sarva","ananta"].contains q.f.word) ["ḍa"]

def EndpointSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "gam" ∧
  (q.f.word = "anta" ∨ q.f.word = "atyanta" ∨ q.f.word = "adhvan" ∨
   q.f.word = "dūra" ∨ q.f.word = "pāra" ∨ q.f.word = "sarva" ∨ q.f.word = "ananta") ∧ Takes q "ḍa"

-- coverage: 3.2.48 | exactEndpoint | Attach ḍa to gam for any of the seven stated objects without requiring a name.
-- reading: 3.2.48 | exactEndpoint | Kāśikā concludes the name condition. The marked suffix precedes ṭi deletion, and separate lexical supplements are outside this prescription. | Root, object link and lexical head before any deletion, proposed agent formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactEndpoint : RuleExact "3.2.48" endpoint EndpointSpec := by
  refine ⟨?_, ⟨attach {base := .root "gam", word := "adhvan"} "ḍa", by decide⟩,
    ⟨attach {base := .root "gam", word := "adhvan", link := .means} "ḍa", by decide⟩⟩
  intro q
  simp [endpoint,EndpointSpec,offer_iff,object_iff,List.contains_iff_mem,and_assoc,or_assoc]

/-! ## Han and its several derivatives -/

private def wishEnemy : Frame :=
  {base := .root "han", word := "śatru", traits := [.blessing]}

def wish (q : Query) := offer q (
  object q.f && q.f.base == .root "han" && has q.f .blessing) ["ḍa"]

def WishSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "han" ∧ .blessing ∈ q.f.traits ∧ Takes q "ḍa"

-- coverage: 3.2.49 | exactWish | Attach ḍa to han with an object in an expression of blessing.
-- reading: 3.2.49 | exactWish | Kāśikā retains ḍa, with āśis understood as the wished-for action, as in śatruha. | Object, root han, governing prefixes, benedictive reading and agent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactWish : RuleExact "3.2.49" wish WishSpec := by
  refine ⟨?_, ⟨attach wishEnemy "ḍa", by decide⟩,
    ⟨attach {wishEnemy with traits := []} "ḍa", by decide⟩⟩
  intro q
  simp [wish,WishSpec,offer_iff,object_iff,has,and_assoc,or_assoc]

def dispel (q : Query) := offer q (
  prefixed q.f "apa" && q.f.base == .root "han" && ["kleśa","tamas"].contains q.f.word) ["ḍa"]

def DispelSpec (q : Query) :=
  Prefixed q.f "apa" ∧ q.f.base = .root "han" ∧
  (q.f.word = "kleśa" ∨ q.f.word = "tamas") ∧ Takes q "ḍa"

-- coverage: 3.2.50 | exactDispel | Attach ḍa to apa-han for the objects kleśa or tamas without requiring a blessing.
-- reading: 3.2.50 | exactDispel | Kāśikā introduces this for the nonbenedictive domain, prescribing apa with a particular pair of objects. | Governing preverb, dhātu, lexical object and agent relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactDispel : RuleExact "3.2.50" dispel DispelSpec := by
  refine ⟨?_, ⟨attach {base := .root "han", prep := ["apa"], word := "tamas"} "ḍa", by decide⟩,
    ⟨attach {base := .root "han", prep := ["apa"], word := "śatru"} "ḍa", by decide⟩⟩
  intro q
  simp [dispel,DispelSpec,offer_iff,prefixed_iff,List.contains_iff_mem,and_assoc,or_assoc]

private def head : Frame := {base := .root "han", word := "śiras"}

def behead (q : Query) :=
  let h := if q.f.word == "śiras" then "śīrṣa" else q.f.word
  offer (replaceHead q h) (object q.f && q.f.base == .root "han" &&
    ["kumāra","śiras"].contains q.f.word) ["ṇini"]

def BeheadSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "han" ∧ 
  ((q.f.word = "kumāra" ∧ WithHead q "kumāra" "ṇini") ∨
   (q.f.word = "śiras" ∧ WithHead q "śīrṣa" "ṇini"))

-- coverage: 3.2.51 | exactBehead | Attach ṇini to han with kumāra or śiras, fixing the latter head as śīrṣa.
-- reading: 3.2.51 | exactBehead | Nyāsa explicitly derives a-final śīrṣa by this stipulation, distinct from the Vedic n-final word. No habitual meaning is required. | The source object before the fixed change, han, preverbs and agent output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.51.htm
theorem exactBehead : RuleExact "3.2.51" behead BeheadSpec := by
  refine ⟨?_, ⟨⟨head,.grant [.nominal "śīrṣa",.verb (.root "han"),.krt "ṇini"]⟩, by decide⟩,
    ⟨attach head "ṇini", by decide⟩⟩
  intro q
  by_cases hk : q.f.word = "kumāra" <;> by_cases hs : q.f.word = "śiras" <;>
    simp_all [behead,BeheadSpec,offer_iff,replacement_iff,object_iff,List.contains_iff_mem,and_assoc]

def omen (q : Query) := offer q (
  object q.f && q.f.base == .root "han" &&
  ["jāyā","pati"].contains q.f.word && has q.f .deathMark) ["ṭak"]

def OmenSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "han" ∧ (q.f.word = "jāyā" ∨ q.f.word = "pati") ∧
  .deathMark ∈ q.f.traits ∧ Takes q "ṭak"

-- coverage: 3.2.52 | exactOmen | Attach ṭak for a bearer of a sign portending the death of the spouse named as object.
-- reading: 3.2.52 | exactOmen | Kāśikā’s first interpretation explained by Padamañjarī takes the marked person as agent. The sign itself as agent is a separate reading. | Object jāyā or pati, sign borne by this agent concerning that object, root and agent analysis. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactOmen : RuleExact "3.2.52" omen OmenSpec := by
  refine ⟨?_, ⟨attach {base := .root "han", word := "pati", traits := [.deathMark]} "ṭak", by decide⟩,
    ⟨attach {base := .root "han", word := "pati"} "ṭak", by decide⟩⟩
  intro q
  simp [omen,OmenSpec,offer_iff,object_iff,has,List.contains_iff_mem,and_assoc,or_assoc]

private def strength : Frame :=
  {base := .root "han", word := "hastin", traits := [.human,.unaidedPower]}

def power (q : Query) := offer q (
  object q.f && q.f.base == .root "han" && ["hastin","kapāṭa"].contains q.f.word &&
  has q.f .human && has q.f .unaidedPower) ["ṭak"]

def PowerSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "han" ∧
  (q.f.word = "hastin" ∨ q.f.word = "kapāṭa") ∧
  .human ∈ q.f.traits ∧ .unaidedPower ∈ q.f.traits ∧ Takes q "ṭak"

-- coverage: 3.2.54 | exactPower | Extend ṭak to a human able by personal strength to strike down an elephant or a door.
-- reading: 3.2.54 | exactPower | Nyāsa treats this as the additional human case beyond 53. Padamañjarī distinguishes unaided power from killing with poison and allows unused capacity. | Agent type, unaided capacity for this act, object head and link, root and preverbs. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.54.htm
theorem exactPower : RuleExact "3.2.54" power PowerSpec := by
  refine ⟨?_, ⟨attach strength "ṭak", by decide⟩,
    ⟨attach {strength with traits := [.human]} "ṭak", by decide⟩⟩
  intro q
  simp [power,PowerSpec,offer_iff,object_iff,has,List.contains_iff_mem,and_assoc,or_assoc]

/-- For 55 the last vowel and its following sound in han are
deleted. The remaining h becomes gh. The adjusted stem is recorded
before marker deletion, together with its ṭak suffix. -/
def reduceHan (s : String) : String :=
  if (s.dropRight 2) == "h" then "gh" else s.dropRight 2

def shortened : Base → Base
  | .root name => .root (reduceHan name)
  | other => other

def shorten (q : Query) : Query :=
  {q with f := {q.f with base := shortened q.f.base}}

private def hand : Frame := {base := .root "han", word := "pāṇi", traits := [.artisan]}

def craft (q : Query) :=
  offer (shorten q) (object q.f && q.f.base == .root "han" &&
    ["pāṇi","tāḍa"].contains q.f.word && has q.f .artisan) ["ṭak"]

def CraftSpec (q : Query) :=
  Object q.f ∧ q.f.base = .root "han" ∧
  (q.f.word = "pāṇi" ∨ q.f.word = "tāḍa") ∧ .artisan ∈ q.f.traits ∧ 
  ∃ xs, q.out = .grant xs ∧ Formation {q.f with base := .root "gh"} "ṭak" xs

-- coverage: 3.2.55 | exactCraft | Realize the two stipulated artisan derivatives with ṭak, deleting the ṭi of han and replacing h by gh.
-- reading: 3.2.55 | exactCraft | Kāśikā’s pāṇigha and tāḍagha require the artisan agent. The supplemental rājagha is separate. | Dhātu han, object and occupational sense of the agent, proposed adjusted base with marked suffix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.55.htm
theorem exactCraft : RuleExact "3.2.55" craft CraftSpec := by
  refine ⟨?_, ⟨⟨hand,.grant [.nominal "pāṇi",.verb (.root "gh"),.krt "ṭak"]⟩, by decide⟩,
    ⟨attach hand "ṭak", by decide⟩⟩
  intro q
  have h : reduceHan "han" = "gh" := by decide
  by_cases hh : q.f.base = .root "han" <;>
    simp [craft,CraftSpec,offer_iff,object_iff,List.contains_iff_mem,
      has,shorten,shortened,Takes,h,hh,and_assoc]


/-!
## A new property with and without cvi

The two truth values concern the *same* participant and the property
named by the nominal, as presented in this reading. The source state
must enter into the intended meaning. It need not be pronounced as an
extra word. Membership of cvi in the analysis reports actual prior
suffixation, not the possibility of adding it. The nominal key and link
refer to its lexical input (the object complement in the kṛ frame).
We test the implied lyuṭ veto in 56 as well as the positive khyun.
-/

def change (f : Frame) :=
  !f.heldBefore && f.holdsAfter && has f .expressedSource &&
  ["āḍhya","subhaga","sthūla","palita","nagna","andha","priya"].contains f.word

def Change (f : Frame) :=
  f.heldBefore = false ∧ f.holdsAfter = true ∧ .expressedSource ∈ f.traits ∧
  (f.word = "āḍhya" ∨ f.word = "subhaga" ∨ f.word = "sthūla" ∨
   f.word = "palita" ∨ f.word = "nagna" ∨ f.word = "andha" ∨ f.word = "priya")

theorem change_iff (f : Frame) : change f = true ↔ Change f := by
  simp [change,Change,has,List.contains_iff_mem,and_assoc]

private def rich : Frame :=
  {base := .root "kṛ", word := "āḍhya", meaning := .instrument,
   holdsAfter := true, traits := [.expressedSource]}

def transform (q : Query) :=
  q.f.prep.isEmpty && q.f.link == .object && q.f.meaning == .instrument &&
  q.f.base == .root "kṛ" && change q.f &&
    (if has q.f .cvi then q.out == Decision.veto (build q.f "lyuṭ")
     else q.out == Decision.grant (build q.f "khyun"))

def TransformSpec (q : Query) :=
  q.f.prep = [] ∧ q.f.link = .object ∧ q.f.meaning = .instrument ∧
  q.f.base = .root "kṛ" ∧ Change q.f ∧ 
  ((.cvi ∉ q.f.traits ∧ Takes q "khyun") ∨ (.cvi ∈ q.f.traits ∧ Bars q "lyuṭ"))

-- coverage: 3.2.56 | exactTransform | Grant instrumental khyun for kṛ with any of seven changes of state without cvi, and veto the lyuṭ fallback with cvi.
-- reading: 3.2.56 | exactTransform | Kāśikā with Nyāsa requires an intended earlier condition and a newly acquired property. The cvi exclusion implies a bar to equivalent lyuṭ. | Lexical object of making, prior and final state, attention to the source, actual cvi history, preverbs and instrument denotation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.56.htm
theorem exactTransform : RuleExact "3.2.56" transform TransformSpec := by
  refine ⟨?_, ⟨attach rich "khyun", by decide⟩,
    ⟨attach {rich with traits := []} "khyun", by decide⟩⟩
  intro q
  by_cases hc : Feature.cvi ∈ q.f.traits <;>
    simp [transform,TransformSpec,has,List.contains_iff_mem,hc,change_iff,
      Takes,Bars,formation_iff,and_assoc]

private def newlyRich : Frame :=
  {rich with base := .root "bhū", meaning := .agent, link := .agent}

def become (q : Query) := offer q (
  nominal q.f && q.f.base == .root "bhū" && change q.f && !has q.f .cvi) ["khiṣṇuc","khukañ"]

def BecomeSpec (q : Query) :=
  Nominal q.f ∧ q.f.base = .root "bhū" ∧ Change q.f ∧ .cvi ∉ q.f.traits ∧ (Takes q "khiṣṇuc" ∨ Takes q "khukañ")

-- coverage: 3.2.57 | exactBecome | Attach either khiṣṇuc or khukañ to bhū in the agent reading of the same seven transformations without cvi.
-- reading: 3.2.57 | exactBecome | Kāśikā carries the seven lexical conditions and cvi contrast from 56 but uses a subanta and restores agency. | Property and state analysis, actual cvi suffixation, general nominal link, unprefixed bhavati and agent denotation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactBecome : RuleExact "3.2.57" become BecomeSpec := by
  refine ⟨?_, ⟨attach newlyRich "khiṣṇuc", by decide⟩,
    ⟨attach {newlyRich with traits := [.expressedSource,.cvi]} "khiṣṇuc", by decide⟩⟩
  intro q
  simp [become,BecomeSpec,offer_iff,nominal_iff,has,change_iff,and_assoc,or_assoc]

theorem abhutabhava :
    transform (forbid {rich with traits := [.expressedSource,.cvi]} "lyuṭ") = true ∧
    transform (attach {rich with traits := [.expressedSource,.cvi]} "khyun") = false ∧
    become (attach newlyRich "khukañ") = true ∧
    become (attach {newlyRich with heldBefore := true} "khukañ") = false := by decide

/-! ## General subantas and the extension to preverbs -/

def touch (q : Query) := offer q (
  nominal q.f && q.f.base == .root "spṛś" && q.f.word != "udaka") ["kvin"]

def TouchSpec (q : Query) :=
  Nominal q.f ∧ q.f.base = .root "spṛś" ∧ q.f.word ≠ "udaka" ∧ Takes q "kvin"

-- coverage: 3.2.58 | exactTouch | Attach kvin to spṛś with a nominal other than udaka, including non-objects.
-- reading: 3.2.58 | exactTouch | Kāśikā excludes the lexical item udaka, admitting the synonym jala. General supi now replaces the object requirement. | Dhātu, preverb status, subanta link, lexical head and intended agent output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.58.htm
theorem exactTouch : RuleExact "3.2.58" touch TouchSpec := by
  refine ⟨?_, ⟨attach {base := .root "spṛś", word := "jala", link := .means} "kvin", by decide⟩,
    ⟨attach {base := .root "spṛś", word := "udaka", link := .means} "kvin", by decide⟩⟩
  intro q
  simp [touch,TouchSpec,offer_iff,nominal_iff,and_assoc,or_assoc]

/-- The tyadādi portion of sarvādi is read as in
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.74.htm .
Its lexical keys distinguish the marked honorific from the participle.
As elsewhere, identity in this class is determined in the upstream parse.
The negative feature test concerns perception in the derivative's meaning,
not a merely etymological paraphrase. -/
def tyadadi := ["tyad","tad","yad","etad","idam","adas","eka","dvi","yuṣmad","asmad",
                "bhavatu̐","kim"]

def Tyadadi (s : String) :=
  s = "tyad" ∨ s = "tad" ∨ s = "yad" ∨ s = "etad" ∨ s = "idam" ∨
  s = "adas" ∨ s = "eka" ∨ s = "dvi" ∨ s = "yuṣmad" ∨ s = "asmad" ∨
  s = "bhavatu̐" ∨ s = "kim"

theorem tyadadi_iff (s : String) : tyadadi.contains s = true ↔ Tyadadi s := by
  simp [tyadadi,Tyadadi,List.contains_iff_mem]

def likeness (q : Query) := offer q (
  nominal q.f && q.f.base == .root "dṛś" && tyadadi.contains q.f.word && !has q.f .perception) ["kañ","kvin"]

def LikenessSpec (q : Query) :=
  Nominal q.f ∧ q.f.base = .root "dṛś" ∧ Tyadadi q.f.word ∧ .perception ∉ q.f.traits ∧ (Takes q "kañ" ∨ Takes q "kvin")

-- coverage: 3.2.60 | exactLikeness | Grant kañ and kvin for nonperceptual dṛś with a tyadādi upapada.
-- reading: 3.2.60 | exactLikeness | Kāśikā gives both marked suffixes in conventional forms such as tādṛśa and tādṛk. The additional words and ksa of the vārttikas are separate. | The twelve normalized lexical entries, including the honorific, subanta status, root and perception sense. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.60.htm
theorem exactLikeness : RuleExact "3.2.60" likeness LikenessSpec := by
  refine ⟨?_, ⟨attach {base := .root "dṛś", word := "tad"} "kañ", by decide⟩,
    ⟨attach {base := .root "dṛś", word := "tad", traits := [.perception]} "kañ", by decide⟩⟩
  intro q
  simp [likeness,LikenessSpec,offer_iff,nominal_iff,tyadadi,Tyadadi,has,and_assoc]

/-- From 61 the required related element can itself be a governing
preverb. If both types are present we keep both in the output. A
bare verb with neither belongs to a distinct question under 76.
See Kāśikā on 61, 74 and 78 for the extension and its end. -/
def supported (f : Frame) :=
  f.meaning == .agent && !(f.link == .absent && f.prep.isEmpty)

def Supported (f : Frame) :=
  f.meaning = .agent ∧ (f.link ≠ .absent ∨ ∃ p earlier, f.prep = p :: earlier)

theorem supported_iff (f : Frame) : supported f = true ↔ Supported f := by
  cases h : f.prep <;> simp [supported,Supported,h]

def kvipRoots := ["sad","sū II","dviṣ","druh","duh","yuj yoga","yuj samādhi",
  "vid jñāna","vid sattā","vid vicāra","bhid","chid","ji","nī","rāj"]

def KvipRoot (b : Base) :=
  b = .root "sad" ∨ b = .root "sū II" ∨ b = .root "dviṣ" ∨
  b = .root "druh" ∨ b = .root "duh" ∨ b = .root "yuj yoga" ∨
  b = .root "yuj samādhi" ∨ b = .root "vid jñāna" ∨ b = .root "vid sattā" ∨
  b = .root "vid vicāra" ∨ b = .root "bhid" ∨ b = .root "chid" ∨
  b = .root "ji" ∨ b = .root "nī" ∨ b = .root "rāj"

theorem kvip_iff (b : Base) : (kvipRoots.map Base.root).contains b = true ↔ KvipRoot b := by
  simp [kvipRoots,KvipRoot,List.contains_iff_mem]

private def prefixOnly : Frame :=
  {base := .root "vid sattā", word := "", prep := ["pra"], link := .absent}

def kvip (q : Query) := offer q (
  supported q.f && (kvipRoots.map Base.root).contains q.f.base) ["kvip"]

def KvipSpec (q : Query) :=
  Supported q.f ∧ KvipRoot q.f.base ∧ Takes q "kvip"

-- coverage: 3.2.61 | exactKvip | Attach kvip with a subanta or preverb to the full sad series, distinguishing homonyms.
-- reading: 3.2.61 | exactKvip | Kāśikā and Nyāsa include adādi sū alone, both yuj entries and the three vid entries excluding acquisition. Bare rāṭ falls under the more general 76. | Lexical root identity including class or sense where relevant, nominal link or governing preverb and agent reading. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.61.htm
theorem exactKvip : RuleExact "3.2.61" kvip KvipSpec := by
  refine ⟨?_, ⟨attach prefixOnly "kvip", by decide⟩,
    ⟨attach {prefixOnly with base := .root "vid lābha"} "kvip", by decide⟩⟩
  intro q
  simp [kvip,KvipSpec,offer_iff,kvipRoots,KvipRoot,supported_iff,and_assoc]

def share (q : Query) := offer q (
  supported q.f && q.f.base == .root "bhaj") ["ṇvi"]

def ShareSpec (q : Query) :=
  Supported q.f ∧ q.f.base = .root "bhaj" ∧ Takes q "ṇvi"

-- coverage: 3.2.62 | exactShare | Attach ṇvi to bhaj with a nominal or a governing preverb.
-- reading: 3.2.62 | exactShare | Kāśikā explicitly keeps both environments, illustrating ardhabhāk and prabhāk. | Dhātu, nominal relation or preverb chain and proposed marked agent formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactShare : RuleExact "3.2.62" share ShareSpec := by
  refine ⟨?_, ⟨attach {prefixOnly with base := .root "bhaj"} "ṇvi", by decide⟩,
    ⟨attach {prefixOnly with base := .root "bhaj", prep := []} "ṇvi", by decide⟩⟩
  intro q
  simp [share,ShareSpec,offer_iff,supported_iff,and_assoc,or_assoc]

def endure (q : Query) := offer q (
  supported q.f && q.f.vedic && q.f.base == .root "sah") ["ṇvi"]

def EndureSpec (q : Query) :=
  Supported q.f ∧ q.f.vedic = true ∧ q.f.base = .root "sah" ∧ Takes q "ṇvi"

-- coverage: 3.2.63 | exactEndure | Attach ṇvi to sah with the same upapada alternatives in Vedic usage.
-- reading: 3.2.63 | exactEndure | Kāśikā retains upasarge and supi. Subsequent vowel lengthening and ṣatva of turāṣāṭ are distinct. | Vedic register, lexical root, nominal relation or governing preverb and agent output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.63.htm
theorem exactEndure : RuleExact "3.2.63" endure EndureSpec := by
  refine ⟨?_, ⟨attach {base := .root "sah", word := "tura", vedic := true} "ṇvi", by decide⟩,
    ⟨attach {base := .root "sah", word := "tura"} "ṇvi", by decide⟩⟩
  intro q
  simp [endure,EndureSpec,offer_iff,supported_iff,and_assoc,or_assoc]

/-- The lexical and semantic frame is unchanged across each pair. -/
private def oneOnly (run : Query → Bool) (f : Frame) (p earlier a : String) :=
  run (attach {f with prep := [p]} a) = true ∧
  run (attach {f with prep := [p,earlier]} a) = false

theorem extraPrefixControls :
    oneOnly idle joy "apa" "sam" "ka" ∧
    oneOnly idle {base := .root "mṛj", word := "tunda", traits := [.lazy]} "pari" "sam" "ka" ∧
    oneOnly pra cow "pra" "sam" "ka" ∧
    oneOnly count {cow with base := .root "khyā"} "sam" "pari" "ka" ∧
    oneOnly gather {burden with word := "phala", traits := [.habitual]} "ā" "sam" "ac" ∧
    oneOnly bank {base := .root "ruj", word := "kūla"} "ud" "sam" "khaś" ∧
    oneOnly dispel {base := .root "han", word := "kleśa"} "apa" "sam" "ḍa" := by
  unfold oneOnly
  decide

end Panini.Certified.AgentNouns
