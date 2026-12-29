import Panini.RuleExact

/-!
# Nominal derivation in the third pāda of adhyāya 3

The local question is what the named prescription grants on an
analyzed input, before general competition between prescriptions.
The actual suffix with markers is attached to the actual current
dhātu, unless that very prescription also changes the host. Explicit
accent, suppression, and compounding instructions are carried in the
result. They bind a later realization but we do not automatically
apply unrelated rules of grading, marker deletion, sandhi or accent.
Thus an affirmative answer does not guarantee an independent word.
In particular ktri in 88 still requires 4.4.20.

* [Kāśikā III.3, Puṣpā edition](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/)
* [Padamañjarī III.3](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः)

We follow the pinned numbering. Additional proposals introduced with
vaktavya or upasaṃkhyāna are separate unless specifically included.
The inherited productive domain before 113 is action or a nonagent
kāraka in naming use, as stated explicitly under 56. Ca of 19 licenses
some independent exceptions, it does not make naming irrelevant in
general. A name is a conventional designation and can be a common
noun, e.g. a tool. The special lexical stipulations have their own
stated denotations, including the adjectival uses of 85–87. We separate the role of an upapada from what the derivative
denotes. The inputs are grammatical analyses, including valency, lexical
identity with any relevant homonyms distinguished, and sense. A fact
means that the stated property holds of this particular analysis.
-/
namespace Panini.Certified.ActionRelations

inductive Sense where
  | action | agent | object | means | locus | source | recipient | quality | other
  deriving DecidableEq

inductive Gender where | masc | fem | neut
  deriving DecidableEq

/-- A preverb chain is in word order. Antar and śrad are separately
identified words with restricted upasarga-like behavior. -/
inductive Left where
  | pra | paraAway | apa | sam | anu | ava | nis | dus | vi | aa | ni
  | adhi | api | ati | su | ud | abhi | prati | pari | upa
  | antar | shrad
  deriving DecidableEq

inductive Support where
  | none | noun (key : String) (relation : Sense) | negation
  deriving DecidableEq

inductive Particle where | none | isat | dur | su | other
  deriving DecidableEq

structure Context where
  chain : List Left := []
  companion : Support := .none
  adverb : Particle := .none
  deriving DecidableEq

inductive Fact where
  | battle | waterTrough | hardness | vahikaDistrict | outerVestibule
  | choppingBlock | hand | foot | proximity | aggregate | praised
  | ghu | heavy | mantra | curse | question | reply | turn | deserving
  | debt | arising | contact | pleasure | bodily | experiencerAgent
  | net | ease | difficulty | newProperty | motion | vedic
  deriving DecidableEq

/-- Keys identify the current dhātu. A derived base has its own
key, such as cikīrṣ. A key for a curādi lexical entry abbreviates
the corresponding derivative in 97 and 105, where the presence of
ṇi is also tested directly. Word shapes use precomposed IAST
without accent. Marks come from the dhātu's upadeśa. History records
the derivational affixes on the base, innermost first. The facts
list is exhaustive for the relevant contextual properties. -/
structure Input where
  key : String
  sounds : String
  left : Context := {}
  sense : Sense := .action
  name : Bool := false
  gender : Gender := .masc
  facts : List Fact := []
  marks : List String := []
  history : List String := []
  height : Nat := 0
  breadth : Nat := 0
  transitive : Bool := false

inductive Suffix where
  | ap | ghan | ka | ktri | athuc | nang | nan | ki | ktin | kyap | sha | shortA
  | ang | yuc | nvul | inj | nvuc | ani | kta | lyut | gha | khal
  deriving DecidableEq

inductive Instruction where
  | ordinary | finalHighOnHost | highOnSuffix | suppressYak | compound
  deriving DecidableEq

/-- Pass leaves the ordinary derivation available. It never picks an
arbitrary replacement suffix on behalf of some other rule. -/
inductive Tail where
  | add (suffix : Suffix) (instruction : Instruction)
  | pass
  deriving DecidableEq

def add (a : Suffix) := Tail.add a .ordinary

structure Product where
  context : Context
  host : String
  tail : Tail
  deriving DecidableEq

structure Query where
  x : Input
  y : Product

def has (x : Input) (f : Fact) := x.facts.contains f
def near (x : Input) (p : Left) := x.left.chain.getLast? == some p
def With (x : Input) (p : Left) := ∃ ps, x.left.chain = ps ++ [p]

theorem near_iff (x : Input) (p : Left) : near x p = true ↔ With x p := by
  simp [near,With,List.getLast?_eq_some_iff]

def actionOrName (x : Input) :=
  x.sense == .action || (x.name && [Sense.object,.means,.locus,.source,.recipient].contains x.sense)

def Ordinary (x : Input) :=
  x.sense = .action ∨ (x.name = true ∧ x.sense ≠ .agent ∧ x.sense ≠ .action ∧
    x.sense ≠ .quality ∧ x.sense ≠ .other)

theorem ordinary_iff (x : Input) : actionOrName x = true ↔ Ordinary x := by
  cases h : x.sense <;> simp [actionOrName,Ordinary,h]

/-- Assemble every licensed outcome, including altered hosts and
unchanged alternatives. The relation below checks each field in a
proposed result, including exact conservation of the environment. -/
def assemble (condition : Input → Bool) (choices : Input → List (String × Tail))
    (q : Query) : Bool :=
  condition q.x && ((choices q.x).map fun z => Product.mk q.x.left z.1 z.2).contains q.y

def Result (q : Query) (w : String) (t : Tail) :=
  q.y.context = q.x.left ∧ q.y.host = w ∧ q.y.tail = t

def Gives (q : Query) (a : Suffix) (i : Instruction := .ordinary) :=
  Result q q.x.sounds (.add a i)

def Passes (q : Query) := Result q q.x.sounds .pass

theorem assemble_iff (guard : Input → Bool) (cs : Input → List (String × Tail)) (q : Query) :
    assemble guard cs q = true ↔
      guard q.x = true ∧ ∃ z ∈ cs q.x, Result q z.1 z.2 := by
  rcases q with ⟨x,⟨c,h,t⟩⟩
  simp [assemble,Result,eq_comm (a := c),eq_comm (a := h),eq_comm (a := t)]

def applyOne (guard : Input → Bool) (a : Suffix) (i : Instruction := .ordinary) :=
  assemble guard (fun x => [(x.sounds,.add a i)])

def applyTwo (guard : Input → Bool) (a b : Suffix) :=
  assemble guard (fun x => [(x.sounds,add a),(x.sounds,add b)])

theorem one (g : Input → Bool) (a : Suffix) (i : Instruction) (q : Query) :
    applyOne g a i q = true ↔ g q.x = true ∧ Gives q a i := by
  simp [applyOne,assemble_iff,Gives]

theorem two (g : Input → Bool) (a b : Suffix) (q : Query) :
    applyTwo g a b q = true ↔ g q.x = true ∧ (Gives q a ∨ Gives q b) := by
  simp [applyTwo,assemble_iff,Gives,add,or_and_right,exists_or]

private def ask (x : Input) (a : Suffix) (i : Instruction := .ordinary) : Query :=
  ⟨x,x.left,x.sounds,.add a i⟩

private def onHost (x : Input) (w : String) (a : Suffix) (i : Instruction := .ordinary) : Query :=
  ⟨x,x.left,w,.add a i⟩

private def root (key : String) (ps : List Left := []) (facts : List Fact := []) : Input :=
  {key, sounds := key, left.chain := ps, facts}

private def named (x : Input) (s : Sense) : Input := {x with name := true, sense := s}

/-! ## Calling and killing

For hvayati the two permitted transcriptions reflect the preparation of
the root. Samprasāraṇa and immediate resolution of the adjacent vowels
give hu. In 74 the further stipulated vṛddhi gives hau before the
regular vowel contact of 6.1.78. Both ā forms express the locus of the
calling. The fixed watering place in 74 has exactly the stated preverb.
-/

def callRoot (x : Input) := x.key == "hveñ" && ["hve","hvā"].contains x.sounds

def CallRoot (x : Input) := x.key = "hveñ" ∧ (x.sounds = "hve" ∨ x.sounds = "hvā")

def callStem (x : Input) (strengthen : Bool) :=
  let xs := (x.sounds.data.map fun c => if c = 'v' then 'u' else c).dropLast
  String.mk (if strengthen then xs.flatMap fun c => if c = 'u' then ['a','u'] else [c] else xs)

def callStep (test : Input → Bool) (long : Bool) :=
  assemble (fun x => callRoot x && test x) (fun x => [(callStem x long,add .ap)])

theorem call_iff (test : Input → Bool) (long : Bool) (q : Query) :
    callStep test long q = true ↔ CallRoot q.x ∧ test q.x = true ∧
      Result q (if long then "hau" else "hu") (add .ap) := by
  have h (hh : q.x.sounds = "hve" ∨ q.x.sounds = "hvā") :
      callStem q.x long = if long then "hau" else "hu" := by
    unfold callStem
    rcases hh with hh|hh <;> rw [hh] <;> cases long <;> rfl
  simp +contextual [callStep,assemble_iff,callRoot,CallRoot,h,and_assoc]

private def cry (f : Fact) :=
  named {root "hveñ" [.aa] [f] with sounds := "hvā"} .locus

def battleTest (x : Input) :=
  near x .aa && x.name && x.sense == .locus && has x .battle

def BattleReading (q : Query) :=
  CallRoot q.x ∧ With q.x .aa ∧ q.x.name = true ∧ q.x.sense = .locus ∧
    .battle ∈ q.x.facts ∧ Result q "hu" (add .ap)

-- coverage: 3.3.73 | exactBattle | Attach ap to vocalized hvayati with ā for battle.
-- reading: 3.3.73 | exactBattle | Kāśikā takes āhava in the locative sense of the encounter in which people are summoned. | Root identity and sounds, preverb, naming use, locus of calling and battle sense. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactBattle : RuleExact "3.3.73" (callStep battleTest false) BattleReading := by
  refine ⟨?_, ⟨onHost (cry .battle) "hu" .ap, by decide⟩,
    ⟨onHost (cry .battle) "hau" .ap, by decide⟩⟩
  intro q
  simp [call_iff,battleTest,BattleReading,near_iff,has,and_assoc]

def troughTest (x : Input) :=
  x.left.chain == [.aa] && x.name && x.sense == .locus && has x .waterTrough

def TroughReading (q : Query) :=
  CallRoot q.x ∧ q.x.left.chain = [.aa] ∧ q.x.name = true ∧ q.x.sense = .locus ∧
    .waterTrough ∈ q.x.facts ∧ Result q "hau" (add .ap)

-- coverage: 3.3.74 | exactTrough | Give the fixed ā form of hvayati for a drinking trough with ap and stipulated strengthening.
-- reading: 3.3.74 | exactTrough | Kāśikā with Padamañjarī, āhāva as the water receptacle at which animals are called to drink. | Naming use, locus and specific kind of receptacle, full preverb list and calling root. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactTrough : RuleExact "3.3.74" (callStep troughTest true) TroughReading := by
  refine ⟨?_, ⟨onHost (cry .waterTrough) "hau" .ap, by decide⟩,
    ⟨onHost (cry .waterTrough) "hu" .ap, by decide⟩⟩
  intro q
  simp [call_iff,troughTest,TroughReading,has,and_assoc]

private def invocation : Input := {root "hveñ" with sounds := "hve"}

def callActionTest (x : Input) :=
  x.left.chain.isEmpty && x.sense == .action

def CallActionReading (q : Query) :=
  CallRoot q.x ∧ q.x.left.chain = [] ∧ q.x.sense = .action ∧ Result q "hu" (add .ap)

-- coverage: 3.3.75 | exactCallAction | Give ap with hu for the action of unprefixed calling.
-- reading: 3.3.75 | exactCallAction | Kāśikā excludes the nominal kāraka heading by explicit bhāve. | Root, sounds, absence of prefixes and derivative denotation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactCallAction : RuleExact "3.3.75" (callStep callActionTest false) CallActionReading := by
  refine ⟨?_, ⟨onHost invocation "hu" .ap, by decide⟩,
    ⟨onHost (named invocation .locus) "hu" .ap, by decide⟩⟩
  intro q
  simp [call_iff,callActionTest,CallActionReading,and_assoc]

theorem callContrast :
    callStep battleTest false (onHost (cry .waterTrough) "hu" .ap) = false ∧
    callStep troughTest true (onHost (cry .battle) "hau" .ap) = false ∧
    callStep callActionTest false (onHost {invocation with left.chain := [.aa]} "hu" .ap) = false := by
  decide

/-! ## Stipulations involving han

The change in 76 is to the a-final, finally accented vadha. The
final a is still present before the independent operation of 6.4.48.
Ca leaves ghañ on unchanged han available, as Nyāsa explicitly says.
In 77–87 the features describe the denotation in the individual
construction, including which participant it is where appropriate.
For the fixed preverb formations we test the exact prefix. A compound
containing one of these words can have other independent members.
-/

def simpleHan (x : Input) := x.key == "han" && x.sounds == "han"
def Han (x : Input) := x.key = "han" ∧ x.sounds = "han"

theorem han_iff (x : Input) : simpleHan x = true ↔ Han x := by
  simp [simpleHan,Han]

def killing :=
  assemble (fun x => simpleHan x && x.left.chain.isEmpty && x.sense == .action)
    (fun x => [("vadha",.add .ap .finalHighOnHost),(x.sounds,add .ghan)])

def KillingReading (q : Query) :=
  Han q.x ∧ q.x.left.chain = [] ∧ q.x.sense = .action ∧
    (Result q "vadha" (.add .ap .finalHighOnHost) ∨ Gives q .ghan)

-- coverage: 3.3.76 | exactKilling | Pair finally accented vadha and ap, keeping han with ghañ as the other possibility.
-- reading: 3.3.76 | exactKilling | Nyāsa on ca, inheriting unprefixed status and bhāva from 75. | The killing root, preverb environment, action reading and proposed host, accent and affix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.76.htm
theorem exactKilling : RuleExact "3.3.76" killing KillingReading := by
  refine ⟨?_, ⟨onHost (root "han") "vadha" .ap .finalHighOnHost, by decide⟩,
    ⟨onHost (root "han") "vadha" .ghan, by decide⟩⟩
  intro q
  simp [killing,assemble_iff,KillingReading,han_iff,Gives,add,or_and_right,exists_or,and_assoc]

def hanForms (g : Input → Bool) (alts : List (String × Tail)) :=
  assemble (fun x => simpleHan x && g x) (fun _ => alts)

private def hit (p : Left) (s : Sense) (f : Fact) :=
  named (root "han" [p] [f]) s

/-- Sense.quality is the property itself. Applying a word for
hardness to its bearer, as in ghanaṃ dadhi, is subsequent usage. -/
private def hard : Input := {root "han" [] [.hardness] with sense := .quality}

def hardnessTest (x : Input) :=
  x.sense == .quality && has x .hardness

def HardnessReading (q : Query) :=
  Han q.x ∧ q.x.sense = .quality ∧ .hardness ∈ q.x.facts ∧
    Result q "ghan" (add .ap)

-- coverage: 3.3.77 | exactHardness | Substitute ghan for han and attach ap to express hardness.
-- reading: 3.3.77 | exactHardness | Kāśikā reads mūrti as solidity. Nyāsa treats designation of its bearer as secondary. | Dhātu, property reading and nature of the property. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactHardness : RuleExact "3.3.77" (hanForms hardnessTest [("ghan",add .ap)]) HardnessReading := by
  refine ⟨?_, ⟨onHost hard "ghan" .ap, by decide⟩,
    ⟨ask hard .ap, by decide⟩⟩
  intro q
  simp [assemble_iff,han_iff,hanForms,hardnessTest,HardnessReading,has,and_assoc,or_assoc,or_and_right,exists_or]

def districtTest (x : Input) :=
  x.left.chain == [.antar] && x.name && actionOrName x && x.sense != .action &&
    has x .vahikaDistrict

def DistrictReading (q : Query) :=
  Han q.x ∧ q.x.left.chain = [.antar] ∧ q.x.name = true ∧ Ordinary q.x ∧
    q.x.sense ≠ .action ∧ .vahikaDistrict ∈ q.x.facts ∧
    (Result q "ghan" (add .ap) ∨ Result q "ghaṇ" (add .ap))

-- coverage: 3.3.78 | exactDistrict | Form the Vāhīka place name with antar and either dental or retroflex nasal.
-- reading: 3.3.78 | exactDistrict | Padamañjarī and Kāśikā accept both transmissions, including the pinned dental reading. The country is the particular named district. | Word preceding han, nonagent naming use, regional referent and proposed spelling. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः
theorem exactDistrict : RuleExact "3.3.78" (hanForms districtTest [("ghan",add .ap),("ghaṇ",add .ap)]) DistrictReading := by
  refine ⟨?_, ⟨onHost (hit .antar .locus .vahikaDistrict) "ghan" .ap, by decide⟩,
    ⟨onHost (hit .antar .locus .outerVestibule) "ghan" .ap, by decide⟩⟩
  intro q
  simp [assemble_iff,han_iff,hanForms,districtTest,DistrictReading,ordinary_iff,has,and_assoc,or_assoc,or_and_right,exists_or]

def vestibuleTest (x : Input) :=
  x.left.chain == [.pra] && x.name && x.sense == .object && has x .outerVestibule

def VestibuleReading (q : Query) :=
  Han q.x ∧ q.x.left.chain = [.pra] ∧ q.x.name = true ∧ q.x.sense = .object ∧ .outerVestibule ∈ q.x.facts ∧
    (Result q "ghaṇ" (add .ap) ∨ Result q "ghāṇ" (add .ap))

-- coverage: 3.3.79 | exactVestibule | Attach ap with both ghaṇ and ghāṇ to pra plus han for the outer entrance chamber.
-- reading: 3.3.79 | exactVestibule | Padamañjarī treats the outer vestibule as the object trodden by entrants, allowing the lengthened form too. | Preverb, object name and outer chamber identification. An arbitrary part of a house is insufficient. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः
theorem exactVestibule : RuleExact "3.3.79" (hanForms vestibuleTest [("ghaṇ",add .ap),("ghāṇ",add .ap)]) VestibuleReading := by
  refine ⟨?_, ⟨onHost (hit .pra .object .outerVestibule) "ghāṇ" .ap, by decide⟩,
    ⟨onHost (hit .pra .object .outerVestibule) "ghan" .ap, by decide⟩⟩
  intro q
  simp [assemble_iff,han_iff,hanForms,vestibuleTest,VestibuleReading,has,and_assoc,or_assoc,or_and_right,exists_or]

def blockTest (x : Input) :=
  x.left.chain == [.ud] && x.name && x.sense == .locus && has x .choppingBlock

def BlockReading (q : Query) :=
  Han q.x ∧ q.x.left.chain = [.ud] ∧ q.x.name = true ∧ q.x.sense = .locus ∧ .choppingBlock ∈ q.x.facts ∧
    Result q "ghan" (add .ap)

-- coverage: 3.3.80 | exactBlock | Give ud plus ghan and ap for the support used when hewing wood.
-- reading: 3.3.80 | exactBlock | Padamañjarī locative reading, with the specific wood support described in Kāśikā. | Preverb, locus name, use of this block to support wood being hewn, proposed host. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः
theorem exactBlock : RuleExact "3.3.80" (hanForms blockTest [("ghan",add .ap)]) BlockReading := by
  refine ⟨?_, ⟨onHost (hit .ud .locus .choppingBlock) "ghan" .ap, by decide⟩,
    ⟨onHost (hit .ud .means .choppingBlock) "ghan" .ap, by decide⟩⟩
  intro q
  simp [assemble_iff,han_iff,hanForms,blockTest,BlockReading,has,and_assoc,or_assoc,or_and_right,exists_or]

def limbTest (x : Input) :=
  x.left.chain == [.apa] && x.name && x.sense == .means && (has x .hand || has x .foot)

def LimbReading (q : Query) :=
  Han q.x ∧ q.x.left.chain = [.apa] ∧ q.x.name = true ∧ q.x.sense = .means ∧
    (.hand ∈ q.x.facts ∨ .foot ∈ q.x.facts) ∧
    Result q "ghan" (add .ap)

-- coverage: 3.3.81 | exactLimb | Give apa plus ghan and ap for a hand or foot.
-- reading: 3.3.81 | exactLimb | Padamañjarī instrumental ap, with Kāśikā limiting the limb to a hand or a foot. | Preverb, instrument name and anatomical identity. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः
theorem exactLimb : RuleExact "3.3.81" (hanForms limbTest [("ghan",add .ap)]) LimbReading := by
  refine ⟨?_, ⟨onHost (hit .apa .means .foot) "ghan" .ap, by decide⟩,
    ⟨onHost (hit .apa .means .choppingBlock) "ghan" .ap, by decide⟩⟩
  intro q
  simp [assemble_iff,han_iff,hanForms,limbTest,LimbReading,has,and_assoc,or_assoc,or_and_right,exists_or]

/-- A nominal upapada directly precedes the dhātu here. The stated
instrument is the referent of the derivative, distinct from the
accompanying nominal. The lexical key dru refers to a tree. -/
def asNoun (x : Input) (w : String) :=
  x.left.chain.isEmpty && match x.left.companion with
    | .noun k _ => k == w
    | _ => false

def Noun (x : Input) (w : String) :=
  x.left.chain = [] ∧ ∃ r, x.left.companion = .noun w r

theorem noun_iff (x : Input) (w : String) : asNoun x w = true ↔ Noun x w := by
  cases h : x.left.companion <;> simp [asNoun,Noun,h]

private def hammer (w : String) :=
  named {root "han" with left.companion := .noun w .object} .means

def hammerTest (x : Input) :=
  x.name && x.sense == .means && (asNoun x "ayas" || near x .vi || asNoun x "dru")

def HammerReading (q : Query) :=
  Han q.x ∧ q.x.name = true ∧ q.x.sense = .means ∧
    (Noun q.x "ayas" ∨ With q.x .vi ∨ Noun q.x "dru") ∧
    Result q "ghan" (add .ap)

-- coverage: 3.3.82 | exactHammer | Give instrumental ghan with ap when han is preceded by ayas, vi or dru.
-- reading: 3.3.82 | exactHammer | Kāśikā reads ayas and dru as lexical words and vi as a preverb. The alternative retroflexion in drughaṇa is subsequent. | Word in composition, preverb chain, instrument name and root. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactHammer : RuleExact "3.3.82" (hanForms hammerTest [("ghan",add .ap)]) HammerReading := by
  refine ⟨?_, ⟨onHost (hammer "dru") "ghan" .ap, by decide⟩,
    ⟨onHost (hammer "dru") "ghaṇ" .ap, by decide⟩⟩
  intro q
  simp [assemble_iff,han_iff,hanForms,hammerTest,HammerReading,has,and_assoc,or_assoc,or_and_right,exists_or,noun_iff,near_iff]

def clumpTest (x : Input) :=
  x.name && x.sense == .means && asNoun x "stamba"

def ClumpReading (q : Query) :=
  Han q.x ∧ q.x.name = true ∧ q.x.sense = .means ∧ Noun q.x "stamba" ∧
    (Result q "han" (add .ka) ∨ Result q "ghan" (add .ap))

-- coverage: 3.3.83 | exactClump | With stamba and an instrument denotation, allow han with ka or ghan with ap.
-- reading: 3.3.83 | exactClump | Padamañjarī explicitly ties the replacement to ap alone. Ka retains han until the independent kit operation. | Subanta, lexical head, instrument name, preverb status, proposed base and suffix. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः
theorem exactClump : RuleExact "3.3.83" (hanForms clumpTest [("han",add .ka),("ghan",add .ap)]) ClumpReading := by
  refine ⟨?_, ⟨ask (hammer "stamba") .ka, by decide⟩,
    ⟨onHost (hammer "stamba") "ghan" .ka, by decide⟩⟩
  intro q
  simp [assemble_iff,han_iff,hanForms,clumpTest,ClumpReading,has,and_assoc,or_assoc,or_and_right,exists_or,noun_iff]

def barTest (x : Input) :=
  x.name && x.sense == .means && near x .pari

def BarReading (q : Query) :=
  Han q.x ∧ q.x.name = true ∧ q.x.sense = .means ∧ With q.x .pari ∧
    Result q "gh" (add .ap)

-- coverage: 3.3.84 | exactBar | Replace han by gh and append ap with pari in instrumental use.
-- reading: 3.3.84 | exactBar | Kāśikā on parigha, retaining karaṇa. The optional l in paligha belongs to a separate rule. | Governing pari, root and use as an instrument name. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactBar : RuleExact "3.3.84" (hanForms barTest [("gh",add .ap)]) BarReading := by
  refine ⟨?_, ⟨onHost (named (root "han" [.pari]) .means) "gh" .ap, by decide⟩,
    ⟨onHost (root "han" [.pari]) "gh" .ap, by decide⟩⟩
  intro q
  simp [assemble_iff,han_iff,hanForms,barTest,BarReading,has,and_assoc,or_assoc,or_and_right,exists_or,near_iff]

/-- Remove the penultimate short a in 85. The independent replacement
of h by gh next to n under 7.3.54 is posterior to this local output. -/
def loseA (s : String) := String.mk (s.data.take 1 ++ s.data.drop 2)
def vicinity :=
  assemble (fun x => simpleHan x && x.left.chain == [.upa] && x.sense == .object &&
    has x .proximity) (fun x => [(loseA x.sounds,add .ap)])

def VicinityReading (q : Query) :=
  Han q.x ∧ q.x.left.chain = [.upa] ∧ q.x.sense = .object ∧ .proximity ∈ q.x.facts ∧
    Result q "hn" (add .ap)

-- coverage: 3.3.85 | exactVicinity | Delete the medial vowel of han and attach ap for upa in the sense of proximity.
-- reading: 3.3.85 | exactVicinity | Kāśikā reads āśraya as nearness, with the object analysis of Padamañjarī. 7.3.54 is separate. | Preverb, object sense, proximity, actual sounds and proposed pre-velarization host. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः
theorem exactVicinity : RuleExact "3.3.85" vicinity VicinityReading := by
  refine ⟨?_, ⟨onHost (hit .upa .object .proximity) "hn" .ap, by decide⟩,
    ⟨ask (hit .upa .object .proximity) .ap, by decide⟩⟩
  intro q
  have h : loseA "han" = "hn" := by decide
  simp +contextual [vicinity,VicinityReading,assemble_iff,simpleHan,Han,has,h,and_assoc]

/-- In 86 and 87 the stipulated operations go further. Remove the
ṭi of han, and replace surviving h by gh. -/
def cut (s : String) :=
  String.mk ((s.data.take 1).flatMap fun c => if c = 'h' then ['g','h'] else [c])

def reducedHan (g : Input → Bool) :=
  assemble (fun x => simpleHan x && g x) (fun x => [(cut x.sounds,add .ap)])

theorem reduce_iff (g : Input → Bool) (q : Query) :
    reducedHan g q = true ↔ Han q.x ∧ g q.x = true ∧ Result q "gh" (add .ap) := by
  have h : cut "han" = "gh" := by decide
  simp +contextual [reducedHan,assemble_iff,simpleHan,Han,h,and_assoc]

def aggregateTest (x : Input) :=
  (x.left.chain == [.sam] && x.sense == .action && has x .aggregate) ||
    (x.left.chain == [.ud] && x.sense == .object && has x .praised)

def AggregateReading (q : Query) :=
  Han q.x ∧
    ((q.x.left.chain = [.sam] ∧ q.x.sense = .action ∧ .aggregate ∈ q.x.facts) ∨
     (q.x.left.chain = [.ud] ∧ q.x.sense = .object ∧ .praised ∈ q.x.facts)) ∧
    Result q "gh" (add .ap)

-- coverage: 3.3.86 | exactAggregate | Reduce han to gh before ap, pairing sam with a group and ud with excellence.
-- reading: 3.3.86 | exactAggregate | Padamañjarī treats saṅgha as an action nominal denoting an aggregate and udgha as the object distinguished by praise. | Actual prefix and phonemes, action or object and aggregate or commendatory sense. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः
theorem exactAggregate : RuleExact "3.3.86" (reducedHan aggregateTest) AggregateReading := by
  refine ⟨?_, ⟨onHost (root "han" [.sam] [.aggregate]) "gh" .ap, by decide⟩,
    ⟨onHost (root "han" [.ud] [.aggregate]) "gh" .ap, by decide⟩⟩
  intro q
  simp [reduce_iff,aggregateTest,AggregateReading,has,and_assoc]

/-- The height and breadth are given in the same arbitrary unit.
Zero means the corresponding dimension is missing. No fixed upper
bound or particular unit of measure is required. -/
private def tree : Input :=
  {root "han" [.ni] with sense := .object, height := 6, breadth := 6}

def equalExtentTest (x : Input) :=
  x.left.chain == [.ni] && x.sense == .object && x.height != 0 && x.height == x.breadth

def EqualExtentReading (q : Query) :=
  Han q.x ∧ q.x.left.chain = [.ni] ∧ q.x.sense = .object ∧
    (∃ n, q.x.height = n + 1 ∧ q.x.breadth = n + 1) ∧ Result q "gh" (add .ap)

-- coverage: 3.3.87 | exactEqualExtent | Reduce han after ni and add ap for an object of equal height and breadth.
-- reading: 3.3.87 | exactEqualExtent | Padamañjarī reads nimita as equality of āroha and pariṇāha in the object denoted. | Object, preverb, root sounds and dimensions measured in a common unit. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः
theorem exactEqualExtent : RuleExact "3.3.87" (reducedHan equalExtentTest) EqualExtentReading := by
  refine ⟨?_, ⟨onHost tree "gh" .ap, by decide⟩,
    ⟨onHost {tree with breadth := 5} "gh" .ap, by decide⟩⟩
  intro q
  have h : (∃ n, q.x.height = n + 1 ∧ q.x.breadth = n + 1) ↔
      q.x.height ≠ 0 ∧ q.x.height = q.x.breadth := by
    constructor
    · rintro ⟨n,h,k⟩
      omega
    · intro h
      exact ⟨q.x.height - 1,by omega,by omega⟩
  simp [reduce_iff,equalExtentTest,EqualExtentReading,h,and_assoc]

/-! ## Markers, roots and roles

Marks are the it designations on this dhātu itself. They do not
include ones on a former inner root. We use Padamañjarī 88–89's
restriction to bhāva by the nature of these suffixes. The availability
of another suffix under 3.1.94 is a distinct question.
-/
private def sown : Input := {root "vap" with marks := ["ḍu"]}
private def shake : Input := {root "vep" with marks := ["ṭu","ṛ"]}

def ktriTest (x : Input) :=
  x.sense == .action && x.marks.contains "ḍu"

def KtriReading (q : Query) :=
  q.x.sense = .action ∧ "ḍu" ∈ q.x.marks ∧
    Gives q .ktri

-- coverage: 3.3.88 | exactKtri | Attach marked ktri to a ḍvit root in bhāva.
-- reading: 3.3.88 | exactKtri | Padamañjarī distinguishes the standing headings from the action actually denoted by ktri. The obligatory mam is a subsequent suffix. | Upadeśa markers on the current dhātu, denotation and full proposed attachment. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः
theorem exactKtri : RuleExact "3.3.88" (applyOne ktriTest .ktri) KtriReading := by
  refine ⟨?_, ⟨ask sown .ktri, by decide⟩,
    ⟨ask (named sown .object) .ktri, by decide⟩⟩
  intro q
  simp [one,ktriTest,KtriReading,has,near_iff,ordinary_iff,and_assoc,or_assoc]

def athucTest (x : Input) :=
  x.sense == .action && x.marks.contains "ṭu"

def AthucReading (q : Query) :=
  q.x.sense = .action ∧ "ṭu" ∈ q.x.marks ∧
    Gives q .athuc

-- coverage: 3.3.89 | exactAthuc | Attach athuc to a ṭvit root in bhāva.
-- reading: 3.3.89 | exactAthuc | Padamañjarī restricts athuc itself to action, allowing other suffixes independently. | Current lexical markers and sense of derivative. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः
theorem exactAthuc : RuleExact "3.3.89" (applyOne athucTest .athuc) AthucReading := by
  refine ⟨?_, ⟨ask shake .athuc, by decide⟩,
    ⟨ask sown .athuc, by decide⟩⟩
  intro q
  simp [one,athucTest,AthucReading,has,near_iff,ordinary_iff,and_assoc,or_assoc]

private def request : Input := {root "yāc" with gender := .fem}

def sacrificeTest (x : Input) :=
  actionOrName x && ((x.gender == .masc &&
    ["yaj","yat","vicch","pracch","rakṣ"].contains x.key) ||
    (x.gender == .fem && x.key == "yāc"))

def SacrificeReading (q : Query) :=
  Ordinary q.x ∧
    ((q.x.gender = .masc ∧ (q.x.key = "yaj" ∨ q.x.key = "yat" ∨
      q.x.key = "vicch" ∨ q.x.key = "pracch" ∨ q.x.key = "rakṣ")) ∨
      (q.x.gender = .fem ∧ q.x.key = "yāc")) ∧
    Gives q .nang

-- coverage: 3.3.90 | exactSacrifice | Attach naṅ to the six yaj-series roots with the yāc gender exception.
-- reading: 3.3.90 | exactSacrifice | Nyāsa identifies the lexical entries and reads yāc in the feminine and the rest masculine. Later suppression of saṃprasāraṇa in praśna is independent. | The lexical keys are yaj in worship, yāc in asking, yat in effort, vicch in motion, pracch in inquiry and rakṣ in protection. Gender and denotation are supplied. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.90.htm
theorem exactSacrifice : RuleExact "3.3.90" (applyOne sacrificeTest .nang) SacrificeReading := by
  refine ⟨?_, ⟨ask request .nang, by decide⟩,
    ⟨ask {request with gender := .masc} .nang, by decide⟩⟩
  intro q
  simp [one,sacrificeTest,SacrificeReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,List.contains_iff_mem]

def sleepTest (x : Input) :=
  actionOrName x && x.key == "svap"

def SleepReading (q : Query) :=
  Ordinary q.x ∧ q.x.key = "svap" ∧
    Gives q .nan

-- coverage: 3.3.91 | exactSleep | Attach nan to svap under the action and naming headings.
-- reading: 3.3.91 | exactSleep | Kāśikā preserves the n mark for subsequent accent. The adjacent naṅ prescription has ended. | Dhātu identity, denotation of derivative, naming status and marked affix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactSleep : RuleExact "3.3.91" (applyOne sleepTest .nan) SleepReading := by
  refine ⟨?_, ⟨ask (root "svap") .nan, by decide⟩,
    ⟨ask (root "svap") .nang, by decide⟩⟩
  intro q
  simp [one,sleepTest,SleepReading,has,near_iff,ordinary_iff,and_assoc,or_assoc]

/-- Antar is counted here as in antardhi. Śrad is reserved for
the extended list in 106. The designation ghu is a separate fact
from 1.1.20 and is not inferred from a mere final ā. -/
def isGovernor (x : Input) :=
  x.left.chain.getLast?.any (· != .shrad)

def Governor (x : Input) := ∃ p, With x p ∧ p ≠ .shrad

theorem governor_iff (x : Input) : isGovernor x = true ↔ Governor x := by
  have eq : ∀ p, With x p ↔ x.left.chain.getLast? = some p := by
    intro p
    simp [With,List.getLast?_eq_some_iff]
  simp only [isGovernor,Governor,eq]
  cases h : x.left.chain.getLast? <;> simp

def objectWord (x : Input) :=
  match x.left.companion with
  | .noun _ .object => true
  | _ => false

def ObjectWord (x : Input) := ∃ w, x.left.companion = .noun w .object

theorem object_iff (x : Input) : objectWord x = true ↔ ObjectWord x := by
  cases h : x.left.companion with
  | noun k r => cases r <;> simp [objectWord,ObjectWord,h]
  | _ => simp [objectWord,ObjectWord,h]

private def storeWater :=
  named {root "dhā" [] [.ghu] with left.companion := .noun "jala" .object} .locus

def prefixedKiTest (x : Input) :=
  actionOrName x && has x .ghu && isGovernor x

def PrefixedKiReading (q : Query) :=
  Ordinary q.x ∧ .ghu ∈ q.x.facts ∧ Governor q.x ∧
    Gives q .ki

-- coverage: 3.3.92 | exactPrefixedKi | Give ki to a ghu root with an upasarga, including antar.
-- reading: 3.3.92 | exactPrefixedKi | Kāśikā includes antardhi. Bālamanoramā explains the special status of antar and preserves the nonagent condition. | Upstream ghu designation, governing element, derivative meaning and naming status. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.92.htm
theorem exactPrefixedKi : RuleExact "3.3.92" (applyOne prefixedKiTest .ki) PrefixedKiReading := by
  refine ⟨?_, ⟨ask (root "dhā" [.antar] [.ghu]) .ki, by decide⟩,
    ⟨ask storeWater .ki, by decide⟩⟩
  intro q
  simp [one,prefixedKiTest,PrefixedKiReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,governor_iff]

def vesselTest (x : Input) :=
  has x .ghu && objectWord x && x.name && x.sense == .locus

def VesselReading (q : Query) :=
  .ghu ∈ q.x.facts ∧ ObjectWord q.x ∧ q.x.name = true ∧ q.x.sense = .locus ∧
    Gives q .ki

-- coverage: 3.3.93 | exactVessel | Give ki to a ghu root with an object upapada for the locus.
-- reading: 3.3.93 | exactVessel | Kāśikā and Nyāsa distinguish the object's relation to the root from the locus denoted by the derivative. They do not continue the upasarga requirement. | Ghu classification, nominal object, conventional locus use and proposed attachment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.93.htm
theorem exactVessel : RuleExact "3.3.93" (applyOne vesselTest .ki) VesselReading := by
  refine ⟨?_, ⟨ask storeWater .ki, by decide⟩,
    ⟨ask {storeWater with sense := .means} .ki, by decide⟩⟩
  intro q
  simp [one,vesselTest,VesselReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,object_iff]

/-! ## Feminine derivation

The general ktin grant in 94 and any competing grant are tested on
the same input. Exceptional ktin in 95 displaces aṅ in its principal
domain, without an assertion of universal conflict resolution for
avasthā and similar independent formations.
-/

def feminine (x : Input) := x.gender == .fem && actionOrName x
def Feminine (x : Input) := x.gender = .fem ∧ Ordinary x
def act (x : Input) := x.gender == .fem && x.sense == .action
def Act (x : Input) := x.gender = .fem ∧ x.sense = .action

theorem fem_iff (x : Input) : feminine x = true ↔ Feminine x := by
  simp [feminine,Feminine,ordinary_iff]

theorem act_iff (x : Input) : act x = true ↔ Act x := by simp [act,Act]

private def fem (k : String) (ps : List Left := []) (facts : List Fact := []) : Input :=
  {root k ps facts with gender := .fem}

private def song : Input := {fem "gai" [.sam] with sounds := "gā"}
private def wish : Input := {fem "iṣu" with sounds := "iṣ"}

def generalKtinTest (x : Input) :=
  feminine x

def GeneralKtinReading (q : Query) :=
  Feminine q.x ∧
    Gives q .ktin

-- coverage: 3.3.94 | exactGeneralKtin | Attach ktin as the feminine default for actions and nonagent kāraka names.
-- reading: 3.3.94 | exactGeneralKtin | Kāśikā retains both ordinary headings. This is the general grant before specific feminine exceptions and later supplements. | Arbitrary dhātu, intended nominal sense, naming use and gender. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactGeneralKtin : RuleExact "3.3.94" (applyOne generalKtinTest .ktin) GeneralKtinReading := by
  refine ⟨?_, ⟨ask (fem "ci") .ktin, by decide⟩,
    ⟨ask (named (fem "ci") .agent) .ktin, by decide⟩⟩
  intro q
  simp [one,generalKtinTest,GeneralKtinReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,fem_iff]

def standingTest (x : Input) :=
  act x && ["sthā","gai","gāṅ","pā drink","pac"].contains x.key

def StandingReading (q : Query) :=
  Act q.x ∧ (q.x.key = "sthā" ∨ q.x.key = "gai" ∨ q.x.key = "gāṅ" ∨
      q.x.key = "pā drink" ∨ q.x.key = "pac") ∧
    Gives q .ktin

-- coverage: 3.3.95 | exactStanding | Reinstate ktin in feminine bhāva from sthā, both gā entries, drinking pā or pac.
-- reading: 3.3.95 | exactStanding | Nyāsa includes gai in sound and gāṅ in motion and excludes protecting pā. This specific grant competes with aṅ. | Lexical identity before sound substitutions, action denotation and gender. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.95.htm
theorem exactStanding : RuleExact "3.3.95" (applyOne standingTest .ktin) StandingReading := by
  refine ⟨?_, ⟨ask song .ktin, by decide⟩,
    ⟨ask {song with key := "pā protect", sounds := "pā"} .ktin, by decide⟩⟩
  intro q
  simp [one,standingTest,StandingReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,act_iff,List.contains_iff_mem]

def mantraTest (x : Input) :=
  act x && has x .mantra &&
    ["vṛṣu","iṣu","pac","man knowledge","vid knowledge","bhū","vī","rā"].contains x.key

def MantraReading (q : Query) :=
  Act q.x ∧ .mantra ∈ q.x.facts ∧
    (q.x.key = "vṛṣu" ∨ q.x.key = "iṣu" ∨ q.x.key = "pac" ∨
      q.x.key = "man knowledge" ∨ q.x.key = "vid knowledge" ∨
      q.x.key = "bhū" ∨ q.x.key = "vī" ∨ q.x.key = "rā") ∧
    Gives q .ktin .highOnSuffix

-- coverage: 3.3.96 | exactMantra | Give suffix-accented ktin in mantras to the eight vṛṣ-series roots for feminine actions.
-- reading: 3.3.96 | exactMantra | Nyāsa identifies the marked lexical entries, including iṣu in desire, man in knowledge and vid in knowledge. The explicit udātta falls on ktin. | Mantra register, gender, action, lexical root and accent instruction. Vṛṣu is in sprinkling, vī in motion and related senses, rā in taking. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.96.htm
theorem exactMantra : RuleExact "3.3.96" (applyOne mantraTest .ktin .highOnSuffix) MantraReading := by
  refine ⟨?_, ⟨ask {wish with facts := [.mantra]} .ktin .highOnSuffix, by decide⟩,
    ⟨ask {wish with facts := [.mantra]} .ktin, by decide⟩⟩
  intro q
  simp [one,mantraTest,MantraReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,act_iff,List.contains_iff_mem]

/-- At 97 the *words* are stipulated. We give their effective hosts
before the t of accented ktin. This includes changes that would also
follow regularly, e.g. ū from av. The two analyses of sāti and of heti
are retained as distinct inputs. The last item is the curādi ṇic
formation kīrtayati. History uses the normalized suffix key ṇi. -/
def fixedKtin (x : Input) : List (String × Tail) :=
  let spellings := [("av","ū"),("yu mix","yū"),("ju","jū"),("ṣo","sā"),
                    ("ṣaṇu","sā"),("han","he"),("hi","he")]
  let extra : List (String × String) :=
    if x.history == ["ṇi"] then [("kṝt sound","kīr")] else []
  ((spellings ++ extra).filter (fun z => x.key == z.1)).map
    (fun z => (z.2,.add .ktin .highOnSuffix))

def fixedHigh := assemble (fun x => feminine x && x.left.chain.isEmpty) fixedKtin

def KtinHost (q : Query) (w : String) := Result q w (.add .ktin .highOnSuffix)

def FixedHighReading (q : Query) :=
  Feminine q.x ∧ q.x.left.chain = [] ∧
    ((q.x.key = "av" ∧ KtinHost q "ū") ∨
     (q.x.key = "yu mix" ∧ KtinHost q "yū") ∨
     (q.x.key = "ju" ∧ KtinHost q "jū") ∨
     (q.x.key = "ṣo" ∧ KtinHost q "sā") ∨
     (q.x.key = "ṣaṇu" ∧ KtinHost q "sā") ∨
     (q.x.key = "han" ∧ KtinHost q "he") ∨
     (q.x.key = "hi" ∧ KtinHost q "he") ∨
     (q.x.key = "kṝt sound" ∧ q.x.history = ["ṇi"] ∧ KtinHost q "kīr"))

private def fame : Input :=
  {fem "kṝt sound" with sounds := "kīrti", history := ["ṇi"]}

-- coverage: 3.3.97 | exactFixedHigh | Realize the six fixed feminine ktin words with high suffix accent, including the paired origins of sāti and heti.
-- reading: 3.3.97 | exactFixedHigh | Kāśikā and Nyāsa remove the mantra restriction. Yu denotes mixing, ju is the sūtra root, ṣo denotes ending, ṣaṇu giving, hi motion or cognition, and kīrtayati requires ṇic. | Lexical entries, formation history, lack of a governing preverb in the stipulated words, ordinary feminine context and proposed host and accent. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.97.htm
theorem exactFixedHigh : RuleExact "3.3.97" fixedHigh FixedHighReading := by
  refine ⟨?_, ⟨onHost fame "kīr" .ktin .highOnSuffix, by decide⟩,
    ⟨onHost fame "kīr" .ktin, by decide⟩⟩
  intro q
  by_cases h : q.x.history = ["ṇi"] <;>
    simp [fixedHigh,assemble_iff,fixedKtin,FixedHighReading,KtinHost,fem_iff,h,
      List.mem_filter,or_and_right,exists_or,and_assoc,or_assoc]

def goAndSacrificeTest (x : Input) :=
  act x && ["vraj","yaj"].contains x.key

def GoAndSacrificeReading (q : Query) :=
  Act q.x ∧ (q.x.key = "vraj" ∨ q.x.key = "yaj") ∧
    Gives q .kyap .highOnSuffix

-- coverage: 3.3.98 | exactGoAndSacrifice | Attach suffix-accented kyap to vraj and yaj for feminine actions.
-- reading: 3.3.98 | exactGoAndSacrifice | Kāśikā carries udātta and states bhāva expressly. No mantra qualification survives. | Dhātu, gender, sense and explicit accent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactGoAndSacrifice : RuleExact "3.3.98" (applyOne goAndSacrificeTest .kyap .highOnSuffix) GoAndSacrificeReading := by
  refine ⟨?_, ⟨ask (fem "vraj") .kyap .highOnSuffix, by decide⟩,
    ⟨ask (named (fem "yaj") .locus) .kyap .highOnSuffix, by decide⟩⟩
  intro q
  simp [one,goAndSacrificeTest,GoAndSacrificeReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,act_iff]

/-- The conventional names under 99 license the particular roles
described in Padamañjarī. Bhṛ appears only in the action interpretation
here. The putative patient "one to be supported" would wrongly block
bhāryā. The designation as a name is still independently required. -/
def nameEntries : List (String × List Left × Sense) :=
  [("aj",[.sam],.locus),("sad",[.ni],.locus),("pat",[.ni],.locus),
   ("man knowledge",[],.means),("vid knowledge",[],.means),("ṣuñ",[],.locus),
   ("śīṅ",[],.locus),("bhṛñ",[],.action),("iṇ",[],.means)]

def convention (x : Input) :=
  x.gender == .fem && x.name && nameEntries.contains (x.key,x.left.chain,x.sense)

def ConventionReading (q : Query) :=
  q.x.gender = .fem ∧ q.x.name = true ∧
    ((q.x.key = "aj" ∧ q.x.left.chain = [.sam] ∧ q.x.sense = .locus) ∨
     (q.x.key = "sad" ∧ q.x.left.chain = [.ni] ∧ q.x.sense = .locus) ∨
     (q.x.key = "pat" ∧ q.x.left.chain = [.ni] ∧ q.x.sense = .locus) ∨
     (q.x.key = "man knowledge" ∧ q.x.left.chain = [] ∧ q.x.sense = .means) ∨
     (q.x.key = "vid knowledge" ∧ q.x.left.chain = [] ∧ q.x.sense = .means) ∨
     (q.x.key = "ṣuñ" ∧ q.x.left.chain = [] ∧ q.x.sense = .locus) ∨
     (q.x.key = "śīṅ" ∧ q.x.left.chain = [] ∧ q.x.sense = .locus) ∨
     (q.x.key = "bhṛñ" ∧ q.x.left.chain = [] ∧ q.x.sense = .action) ∨
     (q.x.key = "iṇ" ∧ q.x.left.chain = [] ∧ q.x.sense = .means)) ∧
    Gives q .kyap .highOnSuffix

private def maintain : Input := {fem "bhṛñ" with sounds := "bhṛ", name := true}

-- coverage: 3.3.99 | exactConvention | Attach accented kyap in the nine feminine name constructions with their individual roles.
-- reading: 3.3.99 | exactConvention | Padamañjarī on the conventional readings of samajyā through ityā, preserving the bhāva analysis of bhṛtyā. Nyāsa confirms that 98's action restriction does not carry. | Actual lexical root, governing preverbs, conventional naming use, gender and denotation of the derivative. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः
theorem exactConvention : RuleExact "3.3.99" (applyOne convention .kyap .highOnSuffix) ConventionReading := by
  refine ⟨?_, ⟨ask maintain .kyap .highOnSuffix, by decide⟩,
    ⟨ask {maintain with sense := .object} .kyap .highOnSuffix, by decide⟩⟩
  intro q
  simp [one,convention,ConventionReading,nameEntries,List.contains_iff_mem,and_assoc]

/-- Yogavibhāga retains the marked kyap of 99. The second clause
allows śa and the normally applicable ktin. Ordinary here leaves the
general accent rules intact. The separate naming condition of 99 is
not repeated for the action of doing. -/
def doing :=
  assemble (fun x => feminine x && x.key == "kṛ")
    (fun x => [(x.sounds,.add .kyap .highOnSuffix),(x.sounds,add .sha),(x.sounds,add .ktin)])

def DoingReading (q : Query) :=
  Feminine q.x ∧ q.x.key = "kṛ" ∧
    (Gives q .kyap .highOnSuffix ∨ Gives q .sha ∨ Gives q .ktin)

-- coverage: 3.3.100 | exactDoing | Allow kyap, śa and ktin for feminine derivation from karoti.
-- reading: 3.3.100 | exactDoing | Kāśikā and Nyāsa split the rule so ca also preserves the default ktin. Kyap carries its high accent. | Lexical root kṛ in doing, feminine action or nonagent name and marked proposal. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.100.htm
theorem exactDoing : RuleExact "3.3.100" doing DoingReading := by
  refine ⟨?_, ⟨ask (fem "kṛ") .sha, by decide⟩,
    ⟨ask (fem "kṛ") .ang, by decide⟩⟩
  intro q
  simp [doing,DoingReading,assemble_iff,Gives,fem_iff,add,or_and_right,exists_or,and_assoc]

def desireTest (x : Input) :=
  act x && x.key == "iṣu"

def DesireReading (q : Query) :=
  Act q.x ∧ q.x.key = "iṣu" ∧
    Gives q .sha .suppressYak

-- coverage: 3.3.101 | exactDesire | Give śa and suppress yak for the feminine action of desiring.
-- reading: 3.3.101 | exactDesire | Nyāsa on icchā, excluding a kāraka denotation. The following phonological operation of 7.3.77 is distinct. | Lexical iṣu in desire, feminine action and proposed special instruction. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.101.htm
theorem exactDesire : RuleExact "3.3.101" (applyOne desireTest .sha .suppressYak) DesireReading := by
  refine ⟨?_, ⟨ask wish .sha .suppressYak, by decide⟩,
    ⟨ask wish .sha, by decide⟩⟩
  intro q
  simp [one,desireTest,DesireReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,act_iff]

/-- Nonempty derivational history means that the actual dhātu at
issue is suffix-final. It excludes a mere homophone. All nominal
and verbal bases already designated dhātu are in scope. -/
def Derived (x : Input) := ∃ hs a, x.history = hs ++ [a]

theorem derived_iff (x : Input) : (!x.history.isEmpty) = true ↔ Derived x := by
  unfold Derived
  rw [show (∃ hs a, x.history = hs ++ [a]) ↔
      (∃ a, x.history.getLast? = some a) from by
        simp only [List.getLast?_eq_some_iff]
        exact ⟨fun ⟨hs,a,h⟩ => ⟨a,hs,h⟩,fun ⟨a,hs,h⟩ => ⟨hs,a,h⟩⟩]
  cases h : x.history.getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp h]
  | some a =>
    obtain ⟨hs,e⟩ := List.getLast?_eq_some_iff.mp h
    simp [e]

private def desireToDo : Input := {fem "cikīrṣ" with history := ["san"]}

def suffixFinalTest (x : Input) :=
  feminine x && !x.history.isEmpty

def SuffixFinalReading (q : Query) :=
  Feminine q.x ∧ Derived q.x ∧
    Gives q .shortA

-- coverage: 3.3.102 | exactSuffixFinal | Append a to an affix-final dhātu for an ordinary feminine derivative.
-- reading: 3.3.102 | exactSuffixFinal | Kāśikā and Nyāsa take pratyayāt as qualifying the dhātu, including san, kyac, kāmyac and yaṅ bases before further exceptions. | Analyzed dhātu with its sequence of forming affixes, intended feminine meaning and proposed suffix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.102.htm
theorem exactSuffixFinal : RuleExact "3.3.102" (applyOne suffixFinalTest .shortA) SuffixFinalReading := by
  refine ⟨?_, ⟨ask desireToDo .shortA, by decide⟩,
    ⟨ask (fem "kṛ") .shortA, by decide⟩⟩
  intro q
  simp only [one,suffixFinalTest,SuffixFinalReading,Bool.and_eq_true,fem_iff,derived_iff,and_assoc]

/-- For a consonant-final IAST root, the last character of an
aspirated stop is h and the final character of either written
diphthong ai or au is a vowel. Only the final category is needed.
Heavy reports at least one guru vowel *in the root itself* by
1.4.11–12, independent of this affix. -/
def consonantFinal (x : Input) :=
  x.sounds.data.getLast?.any (fun c => !"aāiīuūṛṝḷḹeo".data.contains c)

def Hal (x : Input) :=
  ∃ ys c, x.sounds.data = ys ++ [c] ∧ c ∉ "aāiīuūṛṝḷḹeo".data

theorem hal_iff (x : Input) : consonantFinal x = true ↔ Hal x := by
  have h : Hal x ↔ ∃ c, x.sounds.data.getLast? = some c ∧ c ∉ "aāiīuūṛṝḷḹeo".data := by
    simp only [Hal,List.getLast?_eq_some_iff]
    exact ⟨fun ⟨ys,c,e,n⟩ => ⟨c,⟨ys,e⟩,n⟩, fun ⟨c,⟨ys,e⟩,n⟩ => ⟨ys,c,e,n⟩⟩
  rw [h]
  unfold consonantFinal
  cases x.sounds.data.getLast? <;> simp

def heavyRootTest (x : Input) :=
  feminine x && consonantFinal x && has x .heavy

def HeavyRootReading (q : Query) :=
  Feminine q.x ∧ Hal q.x ∧ .heavy ∈ q.x.facts ∧
    Gives q .shortA

-- coverage: 3.3.103 | exactHeavyRoot | Append a in the feminine after a consonant-final dhātu containing a heavy vowel.
-- reading: 3.3.103 | exactHeavyRoot | Kāśikā and Nyāsa read halanta and gurumat together. The heavy vowel need not be the final sound. | Feminine context, normalized phonemes and presence of a guru in this dhātu. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.103.htm
theorem exactHeavyRoot : RuleExact "3.3.103" (applyOne heavyRootTest .shortA) HeavyRootReading := by
  refine ⟨?_, ⟨ask (fem "īh" [] [.heavy]) .shortA, by decide⟩,
    ⟨ask (fem "nī" [] [.heavy]) .shortA, by decide⟩⟩
  intro q
  simp [one,heavyRootTest,HeavyRootReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,fem_iff,hal_iff]

/-- The normalized key ṇi records a final ṇi affix, including ṇic
in the curādi derivations. The lexical entry for a curādi verb is
given independently of this morphological history. -/
def niFinal (x : Input) := x.history.getLast? == some "ṇi"
def NiFinal (x : Input) := ∃ hs, x.history = hs ++ ["ṇi"]

theorem ni_iff (x : Input) : niFinal x = true ↔ NiFinal x := by
  simp [niFinal,NiFinal,List.getLast?_eq_some_iff]

private def thinking : Input :=
  {fem "citi" with sounds := "cinti", history := ["ṇi"]}

def thinkingTest (x : Input) :=
  feminine x && niFinal x && ["citi","pūj","kath","kubi","carc"].contains x.key

def ThinkingReading (q : Query) :=
  Feminine q.x ∧ NiFinal q.x ∧
    (q.x.key = "citi" ∨ q.x.key = "pūj" ∨ q.x.key = "kath" ∨
      q.x.key = "kubi" ∨ q.x.key = "carc") ∧
    (Gives q .ang ∨ Gives q .yuc)

-- coverage: 3.3.105 | exactThinking | Allow aṅ and yuc with each of five curādi stems in the feminine.
-- reading: 3.3.105 | exactThinking | Kāśikā reads ca as preserving yuc alongside aṅ. Citi denotes remembering, pūj honoring, kath composing speech, kubi covering, and carc studying. | Curādi identity, ṇi-final history of the actual stem and feminine nominal sense. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.105.htm
theorem exactThinking : RuleExact "3.3.105" (applyTwo thinkingTest .ang .yuc) ThinkingReading := by
  refine ⟨?_, ⟨ask thinking .ang, by decide⟩,
    ⟨ask {thinking with history := []} .ang, by decide⟩⟩
  intro q
  simp [two,thinkingTest,ThinkingReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,fem_iff,ni_iff,List.contains_iff_mem]

def longA (x : Input) := x.sounds.data.getLast? == some 'ā'
def LongA (x : Input) := ∃ ys, x.sounds.data = ys ++ ['ā']

theorem long_iff (x : Input) : longA x = true ↔ LongA x := by
  simp [longA,LongA,List.getLast?_eq_some_iff]

def preceded (x : Input) := !x.left.chain.isEmpty
def Preceded (x : Input) := ∃ p ps, x.left.chain = p :: ps

theorem preceded_iff (x : Input) : preceded x = true ↔ Preceded x := by
  cases h : x.left.chain <;> simp [preceded,Preceded,h]

def prefixedLongATest (x : Input) :=
  feminine x && preceded x && longA x

def PrefixedLongAReading (q : Query) :=
  Feminine q.x ∧ Preceded q.x ∧ LongA q.x ∧
    Gives q .ang

-- coverage: 3.3.106 | exactPrefixedLongA | Attach aṅ in the feminine when an ā-final dhātu has a preverb or the equivalent śrad or antar.
-- reading: 3.3.106 | exactPrefixedLongA | Kāśikā and Nyāsa give śrad and antar the same effect as an upasarga in this prescription. More specific ktin in 95 is a separate proposal. | Actual final sound, chain of relevant preceding elements and feminine context. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.106.htm
theorem exactPrefixedLongA : RuleExact "3.3.106" (applyOne prefixedLongATest .ang) PrefixedLongAReading := by
  refine ⟨?_, ⟨ask (fem "dhā" [.shrad]) .ang, by decide⟩,
    ⟨ask (fem "dhā") .ang, by decide⟩⟩
  intro q
  simp [one,prefixedLongATest,PrefixedLongAReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,fem_iff,preceded_iff,long_iff]

def yucTest (x : Input) :=
  feminine x && (niFinal x || ["ās","śranth IX"].contains x.key)

def YucReading (q : Query) :=
  Feminine q.x ∧ (NiFinal q.x ∨ q.x.key = "ās" ∨ q.x.key = "śranth IX") ∧
    Gives q .yuc

-- coverage: 3.3.107 | exactYuc | Attach yuc to a ṇi-final base or to ās or kryādi śranth in the feminine.
-- reading: 3.3.107 | exactYuc | Kāśikā includes curādi śranth only through the ṇi-final branch. The separately added roots of the supplements are outside the sūtra. | Current root or derived dhātu, actual affix history and feminine action or nonagent name. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.107.htm
theorem exactYuc : RuleExact "3.3.107" (applyOne yucTest .yuc) YucReading := by
  refine ⟨?_, ⟨ask (fem "ās") .yuc, by decide⟩,
    ⟨ask desireToDo .yuc, by decide⟩⟩
  intro q
  simp [one,yucTest,YucReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,fem_iff,ni_iff,List.contains_iff_mem]

/-! ## Questions, replies, turns and curses

An optional step has a precise no-change branch. It keeps the original
host and context with no new suffix, allowing independent derivation.
Here question is the inquiry after what action was performed and
reply its report, in that dialogue order. The order of the compound
in the sūtra does not reverse that relation.
-/
private def askAboutDoing := fem "kṛ" [] [.question]
private def unchanged (x : Input) : Query := ⟨x,x.left,x.sounds,.pass⟩

def dialogue (x : Input) := feminine x && (has x .question || has x .reply)

def inquire :=
  assemble dialogue (fun x => [(x.sounds,add .inj),(x.sounds,add .nvul),(x.sounds,.pass)])

def InquiryReading (q : Query) :=
  Feminine q.x ∧ (.question ∈ q.x.facts ∨ .reply ∈ q.x.facts) ∧
    (Gives q .inj ∨ Gives q .nvul ∨ Passes q)

-- coverage: 3.3.110 | exactInquiry | Offer iñ, ṇvul and the unchanged path in a question about the action or its answer.
-- reading: 3.3.110 | exactInquiry | Kāśikā takes ca to retain ṇvul and vibhāṣā to preserve the otherwise available formation. | Dialogic role of this derivative, feminine context and proposed grant or unchanged input. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.110.htm
theorem exactInquiry : RuleExact "3.3.110" inquire InquiryReading := by
  refine ⟨?_, ⟨ask askAboutDoing .inj, by decide⟩,
    ⟨ask (fem "kṛ") .nvul, by decide⟩⟩
  intro q
  simp [inquire,dialogue,InquiryReading,assemble_iff,Gives,Passes,add,fem_iff,has,
    or_and_right,exists_or,and_assoc]

def owing :=
  assemble (fun x => feminine x &&
      [Fact.turn,.deserving,.debt,.arising].any (has x))
    (fun x => [(x.sounds,add .nvuc),(x.sounds,.pass)])

def OwingReading (q : Query) :=
  Feminine q.x ∧
    (.turn ∈ q.x.facts ∨ .deserving ∈ q.x.facts ∨
     .debt ∈ q.x.facts ∨ .arising ∈ q.x.facts) ∧
    (Gives q .nvuc ∨ Passes q)

private def due := fem "bhakṣ" [] [.debt]

-- coverage: 3.3.111 | exactOwing | Offer ṇvuc or the unchanged path in any of four specified contexts.
-- reading: 3.3.111 | exactOwing | Kāśikā retains vibhāṣā for a turn, entitlement, debt owed to another, or arising. It distinguishes ṇvuc from ṇvul by accent. | Sense of this occurrence including any sequence, entitlement, debt or origination, feminine nominal meaning and marked choice. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.111.htm
theorem exactOwing : RuleExact "3.3.111" owing OwingReading := by
  refine ⟨?_, ⟨ask due .nvuc, by decide⟩,
    ⟨ask due .nvul, by decide⟩⟩
  intro q
  simp [owing,OwingReading,assemble_iff,Gives,Passes,add,fem_iff,has,
    or_and_right,exists_or,and_assoc]

private def imprecation : Input :=
  {fem "kṛ" [] [.curse] with left.companion := .negation}

def curseTest (x : Input) :=
  feminine x && x.left.companion == .negation && has x .curse

def CurseReading (q : Query) :=
  Feminine q.x ∧ q.x.left.companion = .negation ∧ .curse ∈ q.x.facts ∧
    Gives q .ani

-- coverage: 3.3.112 | exactCurse | Require both nañ and a curse to attach ani, with no inherited choice to decline.
-- reading: 3.3.112 | exactCurse | Kāśikā ends vibhāṣā here. Padamañjarī takes ākrośa as cursing, excluding mere abuse. | The nañ upapada in the analysis, imprecatory use, gender and nominal sense. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.112.htm
theorem exactCurse : RuleExact "3.3.112" (applyOne curseTest .ani) CurseReading := by
  refine ⟨?_, ⟨ask imprecation .ani, by decide⟩,
    ⟨ask {imprecation with facts := []} .ani, by decide⟩⟩
  intro q
  simp [one,curseTest,CurseReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,fem_iff]

/-- In a question involving karoti, 110 itself does not introduce
the three ordinary forms of 100. They arrive through its pass branch.
The test for pass uses the same input as the next prescription. -/
def dialogueWithDoing (q : Query) :=
  if inquire (unchanged q.x) then
    (inquire q && q.y.tail != .pass) || doing q
  else false

theorem dialogueChoices (q : Query) (f : Feminine q.x) (k : q.x.key = "kṛ")
    (d : .question ∈ q.x.facts ∨ .reply ∈ q.x.facts) :
    dialogueWithDoing q = true ↔
      Gives q .inj ∨ Gives q .nvul ∨ Gives q .kyap .highOnSuffix ∨
      Gives q .sha ∨ Gives q .ktin := by
  have h : inquire (unchanged q.x) = true := by
    simp [exactInquiry.iff_spec,InquiryReading,unchanged,f,d,Passes,Result]
  simp only [dialogueWithDoing,h,if_true,Bool.or_eq_true,Bool.and_eq_true,
    exactInquiry.iff_spec,InquiryReading,exactDoing.iff_spec,DoingReading]
  cases ht : q.y.tail <;> simp [Gives,Passes,Result,ht,f,k,d,or_assoc]

theorem optionalControls :
    dialogueWithDoing (ask askAboutDoing .nvul) = true ∧
    dialogueWithDoing (ask askAboutDoing .ktin) = true ∧
    dialogueWithDoing (unchanged askAboutDoing) = false ∧
    owing (unchanged due) = true ∧
    applyOne curseTest .ani .ordinary (unchanged imprecation) = false := by decide

/-! ## Neuter actions and the role of the object

The ordinary heading expires at 113. The first reading recorded
in Padamañjarī 114 allows both transitive and intransitive roots,
without the past restriction of niṣṭhā. The other reading would
limit the rule to intransitives. We implement the former.
-/

def neuterAction (x : Input) := x.gender == .neut && x.sense == .action
def NeuterAction (x : Input) := x.gender = .neut ∧ x.sense = .action
theorem neuter_iff (x : Input) : neuterAction x = true ↔ NeuterAction x := by
  simp [neuterAction,NeuterAction]

private def eating : Input := {root "bhuj" with gender := .neut, transitive := true}

def neuterKtaTest (x : Input) :=
  neuterAction x

def NeuterKtaReading (q : Query) :=
  NeuterAction q.x ∧
    Gives q .kta

-- coverage: 3.3.114 | exactNeuterKta | Attach kta to form a neuter action noun without imposing past time.
-- reading: 3.3.114 | exactNeuterKta | Padamañjarī first interpretation includes transitive roots, for example the action of eating rice. | Dhātu, intended gender and action denotation. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः
theorem exactNeuterKta : RuleExact "3.3.114" (applyOne neuterKtaTest .kta) NeuterKtaReading := by
  refine ⟨?_, ⟨ask eating .kta, by decide⟩,
    ⟨ask {eating with sense := .object} .kta, by decide⟩⟩
  intro q
  simp [one,neuterKtaTest,NeuterKtaReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,neuter_iff]

def neuterLyutTest (x : Input) :=
  neuterAction x

def NeuterLyutReading (q : Query) :=
  NeuterAction q.x ∧
    Gives q .lyut

-- coverage: 3.3.115 | exactNeuterLyut | Add lyuṭ to the choices for neuter action nouns.
-- reading: 3.3.115 | exactNeuterLyut | Kāśikā separates this additional suffix so only lyuṭ continues to the next rule. The kta grant remains under 114. | Dhātu, intended gender and action denotation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactNeuterLyut : RuleExact "3.3.115" (applyOne neuterLyutTest .lyut) NeuterLyutReading := by
  refine ⟨?_, ⟨ask eating .lyut, by decide⟩,
    ⟨ask {eating with gender := .masc} .lyut, by decide⟩⟩
  intro q
  simp [one,neuterLyutTest,NeuterLyutReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,neuter_iff]

/-- Contact refers to this object. Pleasure is the experience caused
by that contact, bodily qualifies that very experience, and the person
experiencing it must be the agent of the given root. In the product
the compound instruction binds the retained companion as an obligatory
upapada member. Independent later rules determine its case realization. -/
private def rice : Input :=
  {eating with
    left.companion := .noun "odana" .object
    facts := [.contact,.pleasure,.bodily,.experiencerAgent]}

def bodilyPleasureTest (x : Input) :=
  neuterAction x && objectWord x &&
    [Fact.contact,.pleasure,.bodily,.experiencerAgent].all (has x)

def BodilyPleasureReading (q : Query) :=
  NeuterAction q.x ∧ ObjectWord q.x ∧
    .contact ∈ q.x.facts ∧ .pleasure ∈ q.x.facts ∧
    .bodily ∈ q.x.facts ∧ .experiencerAgent ∈ q.x.facts ∧
    Gives q .lyut .compound

-- coverage: 3.3.116 | exactBodilyPleasure | Form a compulsory object compound with lyuṭ for a neuter action when contact with the object gives the agent bodily pleasure.
-- reading: 3.3.116 | exactBodilyPleasure | Kāśikā treats this as the obligatory compound provision. Mental joy or the patient's comfort does not suffice. | Nominal argument and role, its causal contact, the resulting experience and its bearer, neuter action and proposed compound result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactBodilyPleasure : RuleExact "3.3.116" (applyOne bodilyPleasureTest .lyut .compound) BodilyPleasureReading := by
  refine ⟨?_, ⟨ask rice .lyut .compound, by decide⟩,
    ⟨ask rice .lyut, by decide⟩⟩
  intro q
  simp [one,bodilyPleasureTest,BodilyPleasureReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,neuter_iff,object_iff]

def instrumentOrLocusTest (x : Input) :=
  [Sense.means,.locus].contains x.sense

def InstrumentOrLocusReading (q : Query) :=
  (q.x.sense = .means ∨ q.x.sense = .locus) ∧
    Gives q .lyut

-- coverage: 3.3.117 | exactInstrumentOrLocus | Attach lyuṭ for an instrument or locus without a neuter restriction.
-- reading: 3.3.117 | exactInstrumentOrLocus | Kāśikā and Nyāsa distinguish what the affix denotes from a relation borne by an accompanying word. | Intended role of the derivative and proposed marked suffix. No object upapada or naming status is required. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.117.htm
theorem exactInstrumentOrLocus : RuleExact "3.3.117" (applyOne instrumentOrLocusTest .lyut) InstrumentOrLocusReading := by
  refine ⟨?_, ⟨ask {fem "duh" with sense := .locus} .lyut, by decide⟩,
    ⟨ask rice .lyut, by decide⟩⟩
  intro q
  simp [one,instrumentOrLocusTest,InstrumentOrLocusReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,List.contains_iff_mem]

theorem comfortControls :
    applyOne bodilyPleasureTest .lyut .compound (ask rice .lyut .compound) = true ∧
    applyOne bodilyPleasureTest .lyut .compound
      (ask {rice with facts := [.contact,.pleasure,.bodily]} .lyut .compound) = false ∧
    applyOne bodilyPleasureTest .lyut .compound
      (ask {rice with facts := [.contact,.pleasure,.experiencerAgent]} .lyut .compound) = false ∧
    applyOne bodilyPleasureTest .lyut .compound
      (ask {rice with left.companion := .noun "odana" .locus} .lyut .compound) = false := by
  decide

/-! ## An instrument name and expressions of difficulty

At 124 the net name ānāya uses ā followed by nī and marked ghañ, which triggers the independent
vowel strengthening. The name can designate a net for any prey.
-/
private def fishing : Input := named (root "nī" [.aa] [.net]) .means

def netTest (x : Input) :=
  x.key == "nī" && x.left.chain == [.aa] && x.gender == .masc &&
    x.sense == .means && x.name && has x .net

def NetReading (q : Query) :=
  q.x.key = "nī" ∧ q.x.left.chain = [.aa] ∧ q.x.gender = .masc ∧
    q.x.sense = .means ∧ q.x.name = true ∧ .net ∈ q.x.facts ∧
    Gives q .ghan

-- coverage: 3.3.124 | exactNet | Attach ghañ with ā and nī for the masculine instrument name denoting a net.
-- reading: 3.3.124 | exactNet | Kāśikā specifies karaṇa in the inherited masculine series. Padamañjarī describes the net as what brings in the catch. | Root nī, prefix, masculine instrument denotation, naming status and net sense. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactNet : RuleExact "3.3.124" (applyOne netTest .ghan) NetReading := by
  refine ⟨?_, ⟨ask fishing .ghan, by decide⟩,
    ⟨ask {fishing with facts := []} .ghan, by decide⟩⟩
  intro q
  simp [one,netTest,NetReading,has,near_iff,ordinary_iff,and_assoc,or_assoc]

/-!
For 126–129 we apply [Kāśikā 3.4.70](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/)
on khal and suffixes in its sense. The derivative denotes the object
in transitive use and the action with an intransitive. Role here is
distinct from a nominal linked as an upapada. The circumscribed Vedic
extensions of 130 and the independent bahulam licenses of 113 are
outside these local grants.

The Context describes the members internal to the construction.
An external subject, agent expressed in the instrumental, etc. does
not fill the companion slot. In the simple construction only the
adverb is required. In 127 an extra upapada intervenes between the
adverb and the root. Its order in the context is adverb, companion,
preverb chain, root. The change of state must be predicated of that
very participant, which did not have the specified property before.
-/

def easyOrHard (x : Input) :=
  match x.left.adverb with
  | .dur => has x .difficulty
  | .isat | .su => has x .ease
  | _ => false

def Manner (x : Input) :=
  (x.left.adverb = .dur ∧ .difficulty ∈ x.facts) ∨
  ((x.left.adverb = .isat ∨ x.left.adverb = .su) ∧ .ease ∈ x.facts)

theorem manner_iff (x : Input) : easyOrHard x = true ↔ Manner x := by
  cases h : x.left.adverb <;> simp [easyOrHard,Manner,h,has]

def denotation (x : Input) :=
  x.sense == (if x.transitive then Sense.object else .action)

def KhalSense (x : Input) :=
  (x.transitive = true ∧ x.sense = .object) ∨
  (x.transitive = false ∧ x.sense = .action)

theorem sense_iff (x : Input) : denotation x = true ↔ KhalSense x := by
  cases h : x.transitive <;> simp [denotation,KhalSense,h]

def direct (x : Input) :=
  denotation x && easyOrHard x && x.left.companion == .none

def Direct (x : Input) :=
  KhalSense x ∧ Manner x ∧ x.left.companion = .none

theorem direct_iff (x : Input) : direct x = true ↔ Direct x := by
  simp [direct,Direct,sense_iff,manner_iff,and_assoc]

private def easy (k : String) : Input :=
  {root k [] [.ease] with left.adverb := .su, transitive := true, sense := .object}

def easeTest (x : Input) :=
  direct x

def EaseReading (q : Query) :=
  Direct q.x ∧
    Gives q .khal

-- coverage: 3.3.126 | exactEase | Attach khal with dur for difficulty and īṣat or su for ease in a direct construction.
-- reading: 3.3.126 | exactEase | Kāśikā and Nyāsa require the adverb to have the specified force. The reading of 3.4.70 distinguishes intransitive action and transitive object. | Dhātu, valency, denotation, governing adverb and its meaning. Additional upapada in 127 and yuc exceptions are separate. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.126.htm
theorem exactEase : RuleExact "3.3.126" (applyOne easeTest .khal) EaseReading := by
  refine ⟨?_, ⟨ask (easy "kṛ") .khal, by decide⟩,
    ⟨ask {easy "kṛ" with left.adverb := .dur} .khal, by decide⟩⟩
  intro q
  simp [one,easeTest,EaseReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,direct_iff]

def accompanies (x : Input) (r : Sense) :=
  match x.left.companion with
  | .noun _ s => s == r
  | _ => false

def Linked (x : Input) (r : Sense) := ∃ w, x.left.companion = .noun w r

theorem accompanies_iff (x : Input) (r : Sense) :
    accompanies x r = true ↔ Linked x r := by
  cases h : x.left.companion <;> simp [accompanies,Linked,h]

private def enrich : Input :=
  {easy "kṛ" with left.companion := .noun "āḍhya" .object, facts := [.ease,.newProperty]}

private def getRich : Input :=
  {root "bhū" [] [.difficulty,.newProperty] with
    left.adverb := .dur
    left.companion := .noun "āḍhya" .agent
    gender := .neut}

def newPropertyTest (x : Input) :=
  denotation x && easyOrHard x && x.left.chain.isEmpty && has x .newProperty &&
    ((x.key == "bhū" && accompanies x .agent) || (x.key == "kṛ" && accompanies x .object))

def NewPropertyReading (q : Query) :=
  KhalSense q.x ∧ Manner q.x ∧ q.x.left.chain = [] ∧ .newProperty ∈ q.x.facts ∧
    ((q.x.key = "bhū" ∧ Linked q.x .agent) ∨ (q.x.key = "kṛ" ∧ Linked q.x .object)) ∧
    Gives q .khal

-- coverage: 3.3.127 | exactNewProperty | Add the paired upapadas for khal with bhū or karoti in the ease or difficulty construction.
-- reading: 3.3.127 | exactNewProperty | Nyāsa treats ca as requiring both supports and includes the cvi sense. The extra agent goes with bhū and the object with kṛ, immediately before the root. | Lexical root, argument role and newly acquired property of this participant, adverb and meaning, valency and denotation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.127.htm
theorem exactNewProperty : RuleExact "3.3.127" (applyOne newPropertyTest .khal) NewPropertyReading := by
  refine ⟨?_, ⟨ask enrich .khal, by decide⟩,
    ⟨ask {enrich with facts := [.ease]} .khal, by decide⟩⟩
  intro q
  simp [one,newPropertyTest,NewPropertyReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,sense_iff,manner_iff,accompanies_iff]

def longYucTest (x : Input) :=
  direct x && longA x

def LongYucReading (q : Query) :=
  Direct q.x ∧ LongA q.x ∧
    Gives q .yuc

-- coverage: 3.3.128 | exactLongYuc | Give yuc instead of khal in the direct construction with an ā-final dhātu.
-- reading: 3.3.128 | exactLongYuc | Kāśikā drops the second upapada condition of 127 and preserves the specified meanings of all three adverbs. | Phonemes at this step, valency, derivative role, adverb and ease or difficulty sense. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.128.htm
theorem exactLongYuc : RuleExact "3.3.128" (applyOne longYucTest .yuc) LongYucReading := by
  refine ⟨?_, ⟨ask (easy "dā") .yuc, by decide⟩,
    ⟨ask (easy "dā") .khal, by decide⟩⟩
  intro q
  simp [one,longYucTest,LongYucReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,direct_iff,long_iff]

private def approached : Input :=
  {easy "sad" with left.chain := [.upa], facts := [.ease,.vedic,.motion]}

def motionTest (x : Input) :=
  direct x && has x .vedic && has x .motion

def MotionReading (q : Query) :=
  Direct q.x ∧ .vedic ∈ q.x.facts ∧ .motion ∈ q.x.facts ∧
    Gives q .yuc

-- coverage: 3.3.129 | exactMotion | Give yuc to motion roots in Vedic ease or difficulty constructions, independently of final ā.
-- reading: 3.3.129 | exactMotion | Kāśikā illustrates the non-ā case with upa-sad and su. The semantic class is that of motion in this occurrence. | Dhātu including preverbs, register, meaning as motion, adverb and its force, valency and derivative role. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.129.htm
theorem exactMotion : RuleExact "3.3.129" (applyOne motionTest .yuc) MotionReading := by
  refine ⟨?_, ⟨ask approached .yuc, by decide⟩,
    ⟨ask {approached with facts := [.ease,.motion]} .yuc, by decide⟩⟩
  intro q
  simp [one,motionTest,MotionReading,has,near_iff,ordinary_iff,and_assoc,or_assoc,direct_iff]

/-- Compare the four local proposals. Testing whether the same
input admits a yuc proposal comes before matching the user's output,
so an incorrect suffix cannot silently fall through to khal. -/
def strength (q : Query) :=
  applyOne longYucTest .yuc .ordinary q || applyOne motionTest .yuc .ordinary q

def resolve (q : Query) :=
  if strength (ask q.x .yuc) then strength q
  else applyOne easeTest .khal .ordinary q || applyOne newPropertyTest .khal .ordinary q

theorem yucBlocksKhal (x : Input) (d : Direct x)
    (h : LongA x ∨ (.vedic ∈ x.facts ∧ .motion ∈ x.facts)) :
    resolve (ask x .yuc) = true ∧ resolve (ask x .khal) = false := by
  have s : strength (ask x .yuc) = true := by
    simp [strength,exactLongYuc.iff_spec,exactMotion.iff_spec,LongYucReading,
      MotionReading,ask,Gives,Result,d,h]
  have no : strength (ask x .khal) = false := by
    simp [strength,ask,applyOne,assemble]
  have fst : (ask x .khal).x = x := rfl
  have snd : (ask x .yuc).x = x := rfl
  simp only [resolve,fst,snd,s,no,if_true,and_self]

theorem contrast :
    resolve (ask enrich .khal) = true ∧ resolve (ask getRich .khal) = true ∧
    resolve (ask {getRich with left.companion := .noun "āḍhya" .object} .khal) = false ∧
    resolve (ask {getRich with facts := [.difficulty]} .khal) = false ∧
    resolve (ask (easy "dā") .yuc) = true ∧ resolve (ask (easy "dā") .khal) = false ∧
    resolve (ask approached .yuc) = true ∧
    resolve (ask {approached with facts := [.ease,.motion]} .khal) = true := by decide

end Panini.Certified.ActionRelations
