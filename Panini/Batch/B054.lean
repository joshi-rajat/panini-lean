import Std

/-!
# Choosing kṛt affixes in Aṣṭādhyāyī 3.3.104–123

These are local decisions on analysed inputs. Lists describe alternatives in
this fragment. Their order has no significance. We distinguish the affixes
even when marker deletion would make their exponents identical. No phonology,
accent derivation, inflection, or global priority procedure is assumed.

* Text and numbering from the pinned data
  https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
* Kāśikāvṛtti, especially the controls at 104, 108, 112, 116, 118 and 123
  https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/तृतीयः_पादः
* Padamañjarī on 108–118, for indirect reference to illness, optionality,
  nonstandard roles, the debate on transitive kta and obligatory compounding
  https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः
* S. C. Vasu on 105, for retaining yuc with all five curādi bases
  https://www.ashtadhyayi.com/vasu_english/12?scroll=vasu_english-33105
* Nyāsa on 120, for the river example. The root spelling stṝ follows AVG
  https://www.ashtadhyayi.com/sutraani/3.3.120
  https://avg-sanskrit.org/sutras/3-3-120.html
-/

namespace Panini.Batch.B054

inductive Affix where
  | ktin | sha | kyap | ang | yuc | nvul | inj | nvuc | ani
  | aniyar | kta | lyut | gha | ghan
  deriving DecidableEq, Repr

/-! ## Feminines under 3.3.94, in the senses admitted by 3.3.18–19

The sample excludes earlier exceptions such as prefixed sthā of 3.3.95.
The two ṣit entries represent jṝṣ and trapūṣ. The two bhidādi entries
distinguish tearing (vidāraṇa) and cutting in two (dvaidhīkaraṇa).
The śranth entry is the kryādi verb of loosening. The first five ṇi bases
have their curādi readings, including carc in the study sense.
-/

inductive NiRoot where
  | cint | puj | kath | kumb | carc | kr | hr | gan
  deriving DecidableEq, Repr

inductive Preverb where
  | pra | upa
  deriving DecidableEq, Repr

inductive Base where
  | jr | trap | bhid (tearing : Bool) | chid (inTwo : Bool)
  | da (upasarga : Option Preverb) | dha (upasarga : Option Preverb)
  | aas | sranth | kr | mr | ni (root : NiRoot)
  deriving DecidableEq, Repr

/-- Alternatives before considering aṅ. For kṛ use the three-way
analysis at 3.3.100 in the Kāśikā. Omitted are the vārttika additions. -/
def beforeAng : Base → List Affix
  | .ni _ | .aas | .sranth => [.yuc]
  | .kr => [.sha, .kyap, .ktin]
  | _ => [.ktin]

def cintiGroup : NiRoot → Bool
  | .cint | .puj | .kath | .kumb | .carc => true
  | _ => false

def feminine (b : Base) : List Affix :=
  match b with
  | .jr | .trap | .bhid true | .chid true => [.ang]
  | .da (some _) | .dha (some _) => [.ang]
  | .ni root => (if cintiGroup root then [.ang] else []) ++ beforeAng b
  | _ => beforeAng b

-- coverage: 3.3.104 | senseCondition | Two ṣit entries and the sense restrictions on bhid and chid in the sampled bhidādi list.
theorem senseCondition (tearing inTwo : Bool) :
    feminine .jr = [.ang] ∧ feminine .trap = [.ang] ∧
    feminine (.bhid tearing) = (if tearing then [.ang] else [.ktin]) ∧
    feminine (.chid inTwo) = (if inTwo then [.ang] else [.ktin]) := by
  cases tearing <;> cases inTwo <;> decide

-- coverage: 3.3.105 | niChoices | Five curādi roots add aṅ without losing yuc under the Kāśikā reading of ca.
-- coverage: 3.3.107 | niChoices | All eight sampled ṇi bases as well as ās and kryādi śranth retain yuc.
theorem niChoices (r : NiRoot) :
    feminine .aas = [.yuc] ∧ feminine .sranth = [.yuc] ∧
    feminine (.ni r) =
      (if r = .kr ∨ r = .hr ∨ r = .gan then [.yuc] else [.ang, .yuc]) := by
  cases r <;> decide

-- coverage: 3.3.106 | prefixedLongA | Pra and upa with dā and dhā replace ktin by aṅ, unlike the unprefixed inputs.
theorem prefixedLongA (p : Option Preverb) :
    feminine (.da p) = feminine (.dha p) ∧
    feminine (.da p) = (if p.isSome then [.ang] else [.ktin]) := by
  cases p <;> constructor <;> rfl

/-! ### Context as an operation on prior choices

The contexts here are mutually exclusive. A prior list can be computed
above or supplied for a lexeme outside the sample. In particular, 108
and 109 have separate lexical domains. We model four disease references
and two of the games named by breaking something. A disease can be
suggested by another word without the derivative naming it. A negative
upapada is recorded separately, including for non-imprecatory speech.
-/

inductive Illness where
  | pracchardi | pravaha | vicarca | headPain
  deriving DecidableEq, Repr

inductive Tree where
  | sala | tala
  deriving DecidableEq, Repr

inductive Use where
  | illness (i : Illness) (namedByDerivative : Bool)
  | breaking (tree : Tree) (isGameName : Bool)
  | inquiry | reply | turn | entitlement | debt | origin
  | curse | insult | ordinary
  deriving DecidableEq, Repr

def contextual (u : Use) (nanj : Bool) (prior : List Affix) : List Affix :=
  match u with
  | .illness i direct => if direct && i != .headPain then [.nvul] else prior
  | .breaking _ name => if name then [.nvul] else prior
  | .inquiry | .reply => .inj :: .nvul :: prior
  | .turn | .entitlement | .debt | .origin => .nvuc :: prior
  | .curse => if nanj then [.ani] else prior
  | _ => prior

-- coverage: 3.3.108 | illnessUses | Three direct disease names, indirect references and the śiro'rti exception to ṇvul.
theorem illnessUses (i : Illness) (direct : Bool) :
    contextual (.illness i direct) false [.ktin] = [.nvul] ↔
    direct = true ∧ i ≠ .headPain := by
  cases i <;> cases direct <;> decide

-- coverage: 3.3.109 | gameName | The two bhañj games śālabhañjikā and tālabhañjikā versus descriptive uses.
theorem gameName (t : Tree) (prior : List Affix) :
    contextual (.breaking t true) false prior = [.nvul] ∧
    contextual (.breaking t false) false prior = prior :=
  ⟨rfl, rfl⟩

-- coverage: 3.3.110 | questionAndAnswer | Inquiry and reply both add iñ and ṇvul, preserving every prior option.
theorem questionAndAnswer (a : Affix) (prior : List Affix) (n : Bool) :
    contextual .inquiry n prior = contextual .reply n prior ∧
    (a ∈ contextual .inquiry n prior ↔ a = .inj ∨ a = .nvul ∨ a ∈ prior) := by
  simp [contextual]

/-- The examples with kṛ and gaṇ keep different earlier analyses. -/
theorem twoDialogues :
    contextual .inquiry false (feminine .kr) = [.inj, .nvul, .sha, .kyap, .ktin] ∧
    contextual .reply false (feminine (.ni .gan)) = [.inj, .nvul, .yuc] := by decide

-- coverage: 3.3.111 | optionalNvuc | Optional ṇvuc in the four senses, distinct from the dialogue alternatives.
theorem optionalNvuc (prior : List Affix) (a : Affix) (u : Use)
    (hu : u = .turn ∨ u = .entitlement ∨ u = .debt ∨ u = .origin) :
    a ∈ contextual u false prior ↔ a = .nvuc ∨ a ∈ prior := by
  rcases hu with rfl | rfl | rfl | rfl <;> simp [contextual]

-- coverage: 3.3.112 | imprecation | With nañ an imprecation displaces previous affixes, unlike mere insult or negation.
theorem imprecation (prior : List Affix) (n : Bool) :
    contextual .curse true prior = [.ani] ∧
    contextual .curse false prior = prior ∧
    contextual .insult n prior = prior ∧
    contextual .ordinary n prior = prior :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem curseControls :
    contextual .curse true (feminine .kr) = [.ani] ∧
    .ktin ∈ contextual .ordinary true (feminine .kr) ∧
    contextual .curse false (feminine .mr) = [.ktin] := by decide

/-! ## Denotation and compounding from 3.3.113

The role expressed by the derivative differs from the role of the word
accompanying it. At 116 the derivative still denotes an action. The object
is the upapada. At 117 the instrument or locus is itself denoted.
-/

inductive Role where
  | action | agent | object | instrument | locus | recipient | source
  deriving DecidableEq, Repr

inductive Gender where
  | masculine | feminine | neuter
  deriving DecidableEq, Repr

inductive Verb where
  | bathe | give | eat
  deriving DecidableEq, Repr

inductive Referent where
  | powder | brahmin | kingsRice | other
  deriving DecidableEq, Repr

/-- Three readings of bahulam attested in the Kāśikā and explained
by the Padamañjarī. The result concerns these exceptional uses only.
In particular, rājabhojana describes the rice the king eats. -/
def extension : Verb → Referent → Option (Affix × Role)
  | .bathe, .powder => some (.aniyar, .instrument)
  | .give, .brahmin => some (.aniyar, .recipient)
  | .eat, .kingsRice => some (.lyut, .object)
  | _, _ => none

def usualRole : Affix → Role → Bool
  | .aniyar, .action | .aniyar, .object => true
  | .lyut, .action | .lyut, .instrument | .lyut, .locus => true
  | _, _ => false

-- coverage: 3.3.113 | unusualRole | Three attested exceptional denotations of anīyar and lyuṭ lie outside their usual roles.
theorem unusualRole (v : Verb) (x : Referent) :
    (extension v x).any (fun ar => usualRole ar.1 ar.2) = false ∧
    ((extension v x).isSome = true ↔
      (v = .bathe ∧ x = .powder) ∨ (v = .give ∧ x = .brahmin) ∨
      (v = .eat ∧ x = .kingsRice)) := by
  cases v <;> cases x <;> decide

/-- For kta restrict to the intransitive reading discussed by the
Padamañjarī. Other views also admit transitive kta. No general ban on
such kta is claimed. This is the stage before the exceptions from 118. -/
def regular (g : Gender) (r : Role) (transitive : Bool) : List Affix :=
  if g == .neuter && r == .action then
    (if transitive then [] else [.kta]) ++ [.lyut]
  else if r == .instrument || r == .locus then [.lyut]
  else []

-- coverage: 3.3.114 | ktaDomain | Neuter action nouns under the intransitive interpretation of kta.
theorem ktaDomain (g : Gender) (r : Role) (t : Bool) :
    .kta ∈ regular g r t ↔ g = .neuter ∧ r = .action ∧ t = false := by
  cases g <;> cases r <;> cases t <;> decide

-- coverage: 3.3.115 | lyutDomain | Neuter action nouns allow lyuṭ with or without transitivity and retain kta where licensed.
-- coverage: 3.3.117 | lyutDomain | Instrument and locus admit lyuṭ in all three genders before lexical exceptions.
theorem lyutDomain (g : Gender) (r : Role) (t : Bool) :
    .lyut ∈ regular g r t ↔
      (g = .neuter ∧ r = .action) ∨ r = .instrument ∨ r = .locus := by
  cases g <;> cases r <;> cases t <;> decide

theorem jointNeuterChoices :
    regular .neuter .action false = [.kta, .lyut] ∧
    regular .masculine .instrument false = [.lyut] ∧
    regular .feminine .locus true = [.lyut] := by decide

inductive Pleasure where
  | bodily | mental | pain
  deriving DecidableEq, Repr

/-- The agent is that of the base verb. The experiencer need not be the
agent, e.g. the teacher bathed by a pupil. Contact includes a prerequisite
of the pleasurable act, as in drinking milk. Numbers identify participants. -/
structure Encounter where
  dependent : Role
  contact : Bool
  agent : Nat
  experiencer : Nat
  result : Pleasure
  deriving DecidableEq, Repr

/-- True demands the compound under 116 and the upapada construction of
2.2.19. False leaves the matter open to other rules. -/
def mustJoin (a : Affix) (g : Gender) (r : Role) (e : Encounter) : Bool :=
  a == .lyut && g == .neuter && r == .action && e.dependent == .object &&
  e.contact && e.experiencer == e.agent && e.result == .bodily

def permitted (g : Gender) (r : Role) (t : Bool) (e : Encounter)
    (compound : Bool) : List Affix :=
  (regular g r t).filter fun a => compound || !(mustJoin a g r e)

-- coverage: 3.3.116 | freeConstruction | Only the object whose contact gives the agent bodily pleasure blocks uncompounded neuter action lyuṭ.
theorem freeConstruction (e : Encounter) (t : Bool) :
    .lyut ∈ permitted .neuter .action t e true ∧
    (.lyut ∉ permitted .neuter .action t e false ↔
      e.dependent = .object ∧ e.contact = true ∧ e.experiencer = e.agent ∧
        e.result = .bodily) := by
  simp [permitted, lyutDomain, mustJoin, and_assoc]

/-- No transfer of the compounding restriction to kta or the lyuṭ
denoting a locus or instrument. -/
theorem otherReadingsUnchanged (e : Encounter) (g : Gender) (r : Role) (t : Bool)
    (h : r ≠ .action) (joined : Bool) :
    permitted g r t e joined = regular g r t ∧
    .kta ∈ permitted .neuter .action false e joined := by
  simp [permitted, mustJoin, h, ktaDomain]

/-- In order, milk, rising from a cushion, the nearby fire, bathing
the teacher, embracing a son, and crushing thorns. Each negative example
removes a different condition. All still have action lyuṭ. -/
theorem fiveControls :
    let milk : Encounter := ⟨.object, true, 1, 1, .bodily⟩
    let samples := [milk, {milk with dependent := .source}, {milk with contact := false},
      {milk with experiencer := 2}, {milk with result := .mental}, {milk with result := .pain}]
    samples.map (mustJoin .lyut .neuter .action) = [true, false, false, false, false, false] ∧
    samples.all (fun e => (permitted .neuter .action true e true).contains .lyut) = true := by
  decide

/-! ## Refining instrument and locus choices, 3.3.118–123

Use marker-free, pre-sandhi IAST with precomposed characters. The left
member can be a nominal like go, a preverb like sam, or absent ("").
The lexical lists assume the conventional senses in the Kāśikā. Only
meaningful root and member combinations are intended. The program does
not establish their lexical existence. The river example implements one
extension of prāyeṇa beyond appellatives. Other extensions and later
exceptions such as 3.3.125 are outside the sample.
-/

structure Site where
  left : String
  root : String
  role : Role
  deriving DecidableEq, Repr

inductive Topic where
  | water | oil | riverFord | other
  deriving DecidableEq, Repr

/-- The last character suffices here, including h in aspirate digraphs. -/
def Site.hal (s : Site) : Bool :=
  match s.root.toList.getLast? with
  | none => false
  | some c => "kgṅcjñṭḍṇtdnpbmyrlvśṣsh".toList.contains c

def Site.ava (s : Site) : Bool :=
  s.left == "ava" && (s.root == "tṝ" || s.root == "stṝ")

/-- The denoted role is part of each lexical key. For example, go + car
is the locus where cattle move, sam + car the means of passage. -/
def gocara : List Site :=
  [⟨"go", "car", .locus⟩, ⟨"sam", "car", .instrument⟩,
   ⟨"", "vah", .instrument⟩, ⟨"", "vraj", .instrument⟩,
   ⟨"vi", "aj", .instrument⟩, ⟨"ā", "paṇ", .locus⟩, ⟨"ni", "gam", .locus⟩]

def adhyaya : List Site :=
  [⟨"adhi", "i", .locus⟩, ⟨"", "nī", .instrument⟩, ⟨"ud", "yu", .locus⟩,
   ⟨"sam", "hṛ", .instrument⟩, ⟨"ā", "dhṛ", .locus⟩, ⟨"ā", "vi", .locus⟩]

def blocked (s : Site) (topic : Topic) : Bool :=
  s.left == "ud" && s.root == "añc" && topic == .water

def riverUse (s : Site) (topic : Topic) : Bool :=
  s.left == "ava" && s.root == "tṝ" && s.role == .locus && topic == .riverFord

def inScope (s : Site) (g : Gender) (name : Bool) (topic : Topic) : Bool :=
  g == .masculine && (s.role == .instrument || s.role == .locus) &&
    (name || riverUse s topic)

/-- At ud + añc with water, keep the attested lyuṭ alternative. We
only aim to model the exclusion of ghañ there. The commentary also
discusses the formally indistinguishable result of gha. -/
def choose (s : Site) (topic : Topic) : Affix :=
  if blocked s topic then .lyut
  else if gocara.contains s then .gha
  else if s.hal || s.ava || adhyaya.contains s then .ghan
  else .gha

def resolve (s : Site) (g : Gender) (name : Bool) (topic : Topic)
    (transitive : Bool) : List Affix :=
  if inScope s g name topic then [choose s topic] else regular g s.role transitive

private theorem basicChoices (g : Gender) (r : Role) (t : Bool) :
    .gha ∉ regular g r t ∧ .ghan ∉ regular g r t := by
  cases g <;> cases r <;> cases t <;> decide

private theorem ghChoice (s : Site) (k : Topic) :
    (.gha = choose s k ∨ .ghan = choose s k) ↔ blocked s k = false := by
  unfold choose
  cases blocked s k <;> cases gocara.contains s <;>
    cases (s.hal || s.ava || adhyaya.contains s) <;> decide

-- coverage: 3.3.118 | masculineScope | Gha or its ghañ replacements only for masculine instruments or loci, with one river extension and one water exclusion.
theorem masculineScope (s : Site) (g : Gender) (name : Bool) (k : Topic) (t : Bool) :
    (.gha ∈ resolve s g name k t ∨ .ghan ∈ resolve s g name k t) ↔
    g = .masculine ∧ (s.role = .instrument ∨ s.role = .locus) ∧
      (name = true ∨ riverUse s k = true) ∧ blocked s k = false := by
  have h : (.gha ∈ resolve s g name k t ∨ .ghan ∈ resolve s g name k t) ↔
      inScope s g name k = true ∧ blocked s k = false := by
    unfold resolve
    cases inScope s g name k
    · simp [(basicChoices g s.role t).1, (basicChoices g s.role t).2]
    · simp [ghChoice]
  simpa [inScope, and_assoc] using h

theorem akaraControls :
    let s : Site := ⟨"ā", "kṛ", .locus⟩
    resolve s .masculine true .other true = [.gha] ∧
    resolve s .neuter true .other true = [.lyut] ∧
    resolve s .masculine false .other true = [.lyut] := by decide

-- coverage: 3.3.121 | consonantFinal | In scope, consonant-final roots get ghañ except for the gocara entries and ud + añc with water.
theorem consonantFinal (s : Site) (k : Topic) (g : Gender) (name t : Bool)
    (scope : inScope s g name k = true) (final : s.hal = true) :
    .ghan ∈ resolve s g name k t ↔ s ∉ gocara ∧ blocked s k = false := by
  by_cases h : s ∈ gocara <;> cases hb : blocked s k <;>
    simp [resolve, scope, choose, hb, h, final]

theorem consonantControls :
    resolve ⟨"", "likh", .instrument⟩ .masculine true .other true = [.ghan] ∧
    resolve ⟨"", "vid", .instrument⟩ .masculine true .other true = [.ghan] ∧
    resolve ⟨"", "bandh", .instrument⟩ .masculine true .other true = [.ghan] := by decide

-- coverage: 3.3.119 | gocaraOverrides | The seven listed root, left member and role combinations preserve gha against 3.3.121.
theorem gocaraOverrides (s : Site) (hs : s ∈ gocara) (t : Bool) :
    s.hal = true ∧ resolve s .masculine true .other t = [.gha] := by
  simp [gocara] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> rfl

-- coverage: 3.3.120 | avaContrasts | Ava plus tṝ or stṝ selects ghañ on vowel-final bases, including the non-name ford example.
theorem avaContrasts :
    resolve ⟨"ava", "tṝ", .locus⟩ .masculine true .other false = [.ghan] ∧
    resolve ⟨"ava", "stṝ", .instrument⟩ .masculine true .other true = [.ghan] ∧
    resolve ⟨"ava", "tṝ", .locus⟩ .masculine false .riverFord false = [.ghan] ∧
    resolve ⟨"ava", "tṝ", .locus⟩ .masculine false .other false = [.lyut] ∧
    resolve ⟨"", "tṝ", .locus⟩ .masculine true .other false = [.gha] := by decide

-- coverage: 3.3.122 | adhyayaOverrides | Six named combinations select ghañ despite failing both the consonant and ava tests.
theorem adhyayaOverrides (s : Site) (hs : s ∈ adhyaya) (t : Bool) :
    s.hal = false ∧ s.ava = false ∧ resolve s .masculine true .other t = [.ghan] := by
  simp [adhyaya] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

-- coverage: 3.3.123 | waterRestriction | Ud + añc as a vessel locus blocks ghañ for water and gives it for oil.
theorem waterRestriction :
    let s : Site := ⟨"ud", "añc", .locus⟩
    s.hal = true ∧ s ∉ gocara ∧
    resolve s .masculine true .oil true = [.ghan] ∧
    resolve s .masculine true .water true = [.lyut] := by decide

end Panini.Batch.B054
