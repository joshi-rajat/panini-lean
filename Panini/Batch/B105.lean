import Std

/-!
# Aṣṭādhyāyī 5.2.60–79. Selected taddhita stems in context

Source text from the project's pinned sūtra list. Interpretations and example
stems follow the Kāśikāvṛtti, especially the glosses on 5.2.60, 66–68, 72–79.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
* https://www.premabase.com/siddhanta-kaumudi/p39/textbook/index.html (SK 1860–1879)
* https://sanskritvidya.com/hi/panini/5/2/67
* https://ashtadhyayi.com/sutraani/5/2/77

Inputs are segmented IAST stems, the case of the supporting expression and
semantic observations supplied by the caller. Lists contain the derived
alternatives within each construction. An empty list makes no claim about
derivability elsewhere. No analysis of running Sanskrit, accent, unrestricted
gaṇas, inflection or general phonology is intended.
-/

namespace Panini.Batch.B105

inductive Vibhakti where
  | nom | acc | instr | dat | abl | gen | loc
  deriving DecidableEq, Repr

/-- The output records ch(a) after optional luk separately. The label ika
groups the homophonous ṭhak and ṭhañ outcomes of 5.2.76. -/
inductive Ending where
  | cha | deletedCha | aN | vun | kan | ika
  deriving DecidableEq, Repr

structure Form where
  ending : Ending
  stem : String
  deriving DecidableEq, Repr

def kan (s : String) : Form := ⟨.kan, s ++ "ka"⟩

private def clip (s : String) : String := String.mk s.toList.dropLast

/-- Only the first vowels encountered in the inputs for aṇ and -ika occur
here. In particular e in devāsura is replaced as a single vowel. -/
private def strengthen : List Char → List Char
  | [] => []
  | 'a' :: cs => 'ā' :: cs
  | 'i' :: cs | 'e' :: cs => 'a' :: 'i' :: cs
  | 'u' :: cs => 'a' :: 'u' :: cs
  | c :: cs => c :: strengthen cs

private def strong (s : String) : String := String.mk (strengthen (clip s).toList)

private def ika (s : String) : Form := ⟨.ika, strong s ++ "ika"⟩

private def offer (P : Prop) [Decidable P] (xs : List Form) : List Form :=
  if P then xs else []

private theorem offer_iff {P : Prop} [Decidable P] {xs ys : List Form}
    (h : xs = ys) (hne : [] ≠ ys) : offer P xs = ys ↔ P := by
  by_cases hp : P <;> simp [offer, hp, h, hne]

/-! ## Containment in a text

These are seven example quotations. A list of actual occurrences represents
the matvartha condition. A chapter and a lesson are treated alike. The
special lists take precedence over the ordinary cha alternatives.
-/

inductive TextKind where
  | adhyaya | anuvaka | other
  deriving DecidableEq, Repr

def passage (k : TextKind) (words : List String) (s : String) : List Form :=
  offer ((k = .adhyaya ∨ k = .anuvaka) ∧ s ∈ words) (
    if s ∈ ["vimukta", "devāsura"] then [⟨.aN, strong s ++ "a"⟩]
    else if s ∈ ["goṣada", "iṣetvā"] then [⟨.vun, clip s ++ "aka"⟩]
    else if s ∈ ["gardabhāṇḍa", "dīrghajīvita", "palitastambha"] then
      [⟨.cha, clip s ++ "īya"⟩, ⟨.deletedCha, s⟩]
    else [])

-- coverage: 5.2.60 | optionalCha | Both overt and elided cha for a chapter or lesson containing gardabhāṇḍa.
theorem optionalCha (k : TextKind) (words : List String) :
    passage k words "gardabhāṇḍa" =
      [⟨.cha, "gardabhāṇḍīya"⟩, ⟨.deletedCha, "gardabhāṇḍa"⟩] ↔
      (k = .adhyaya ∨ k = .anuvaka) ∧ "gardabhāṇḍa" ∈ words := by
  apply offer_iff <;> decide

-- coverage: 5.2.61 | vimuktaForms | Two vimuktādi quotations select aṇ with initial strengthening under the containment condition.
theorem vimuktaForms (k : TextKind) (words : List String) :
    (passage k words "vimukta" = [⟨.aN, "vaimukta"⟩] ↔
      (k = .adhyaya ∨ k = .anuvaka) ∧ "vimukta" ∈ words) ∧
    (passage k words "devāsura" = [⟨.aN, "daivāsura"⟩] ↔
      (k = .adhyaya ∨ k = .anuvaka) ∧ "devāsura" ∈ words) := by
  constructor <;> apply offer_iff <;> decide

-- coverage: 5.2.62 | gosadaForms | Two goṣadādi quotations select vun with the same text and occurrence restrictions.
theorem gosadaForms (k : TextKind) (words : List String) :
    (passage k words "goṣada" = [⟨.vun, "goṣadaka"⟩] ↔
      (k = .adhyaya ∨ k = .anuvaka) ∧ "goṣada" ∈ words) ∧
    (passage k words "iṣetvā" = [⟨.vun, "iṣetvaka"⟩] ↔
      (k = .adhyaya ∨ k = .anuvaka) ∧ "iṣetvā" ∈ words) := by
  constructor <;> apply offer_iff <;> decide

/-! ## The inherited locative and the competing endings

The skill and devotion lists use examples from the commentary. For udara,
the hungry reading of ādyūna selects ṭhak, realized as -ika. Ordinary
attention to the belly retains kan. The two paired body parts are supplied
as compounds after their internal sandhi.
-/

inductive Reading where
  | skill | desire | devotion (ravenous : Bool)
  deriving DecidableEq, Repr

def locative (c : Vibhakti) (r : Reading) (s : String) : List Form :=
  offer (c = .loc) (match r with
    | .skill =>
      if s = "pathin" then [⟨.vun, clip (clip s) ++ "aka"⟩]
      else if s ∈ ["ākarṣa", "tsaru"] then [kan s] else []
    | .desire => if s ∈ ["dhana", "hiraṇya"] then [kan s] else []
    | .devotion ravenous =>
      if s = "udara" ∧ ravenous = true then [ika s]
      else if s ∈ ["keśa", "dantauṣṭha", "keśanakha", "udara"] then [kan s]
      else [])

-- coverage: 5.2.63 | pathExpert | Locative pathin in the skill reading loses final in before vun.
theorem pathExpert (c : Vibhakti) :
    locative c .skill "pathin" = [⟨.vun, "pathaka"⟩] ↔ c = .loc := by
  apply offer_iff <;> decide

-- coverage: 5.2.64 | skillWithKan | Locative skill uses kan on ākarṣa and tsaru.
theorem skillWithKan (c : Vibhakti) :
    (locative c .skill "ākarṣa" = [⟨.kan, "ākarṣaka"⟩] ↔ c = .loc) ∧
    (locative c .skill "tsaru" = [⟨.kan, "tsaruka"⟩] ↔ c = .loc) := by
  constructor <;> apply offer_iff <;> decide

-- coverage: 5.2.65 | desireForWealth | Locative desire produces dhanaka and hiraṇyaka.
theorem desireForWealth (c : Vibhakti) :
    (locative c .desire "dhana" = [⟨.kan, "dhanaka"⟩] ↔ c = .loc) ∧
    (locative c .desire "hiraṇya" = [⟨.kan, "hiraṇyaka"⟩] ↔ c = .loc) := by
  constructor <;> apply offer_iff <;> decide

-- coverage: 5.2.66 | careOfBody | Locative devotion to hair or either of two body part compounds selects kan.
theorem careOfBody (c : Vibhakti) :
    (locative c (.devotion false) "keśa" = [⟨.kan, "keśaka"⟩] ↔ c = .loc) ∧
    (locative c (.devotion false) "dantauṣṭha" = [⟨.kan, "dantauṣṭhaka"⟩] ↔ c = .loc) ∧
    (locative c (.devotion false) "keśanakha" = [⟨.kan, "keśanakhaka"⟩] ↔ c = .loc) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply offer_iff <;> decide

-- coverage: 5.2.67 | bellyException | Only the ravenous reading of devotion to udara changes udaraka to audarika.
theorem bellyException (c : Vibhakti) (hungry : Bool) :
    locative c (.devotion hungry) "udara" =
      (if hungry then [⟨.ika, "audarika"⟩] else [⟨.kan, "udaraka"⟩]) ↔ c = .loc := by
  cases hungry <;> apply offer_iff <;> decide

theorem wrongLocativeReading :
    locative .loc .desire "pathin" = [] ∧
    locative .loc .skill "dhana" = [] ∧
    locative .loc (.devotion false) "ākarṣa" = [] ∧
    locative .loc .skill "udara" = [] := by decide

/-! ## Renewed kan and the case specified by each paraphrase

In 5.2.68 sasya denotes quality. A count of deficiencies tests the
commentary's requirement of completeness. The taking in 5.2.69 is obligatory.
In 5.2.70 the caller supplies the contextual upper bound on what counts as
recent, in the same units as the elapsed time since removal from the loom.
-/

private theorem one_iff {P : Prop} [Decidable P] {x y : Form}
    (derive : P → x = y) : offer P [x] = [y] ↔ P := by
  by_cases h : P
  · simp [offer, h, derive h]
  · simp [offer, h]

inductive Predicate where
  | qualities (defects : Nat)
  | taking (obligatory : Bool)
  | removal (elapsed cutoff : Nat)
  deriving Repr

def characterize (c : Vibhakti) (s : String) : Predicate → List Form
  | .qualities d => offer (c = .instr ∧ s = "sasya" ∧ d = 0) [kan s]
  | .taking due => offer (c = .acc ∧ s = "aṃśa" ∧ due = true) [kan s]
  | .removal t limit => offer (c = .abl ∧ s = "tantra" ∧ t < limit) [kan s]

-- coverage: 5.2.68 | completeQuality | Instrumental sasya in the quality reading yields sasyaka exactly at zero defects.
theorem completeQuality (c : Vibhakti) (s : String) (d : Nat) :
    characterize c s (.qualities d) = [⟨.kan, "sasyaka"⟩] ↔
      c = .instr ∧ s = "sasya" ∧ d = 0 := by
  apply one_iff
  rintro ⟨_, rfl, _⟩
  decide

-- coverage: 5.2.69 | obligatoryShare | Accusative aṃśa and obligatory taking jointly license aṃśaka.
theorem obligatoryShare (c : Vibhakti) (s : String) (due : Bool) :
    characterize c s (.taking due) = [⟨.kan, "aṃśaka"⟩] ↔
      c = .acc ∧ s = "aṃśa" ∧ due = true := by
  apply one_iff
  rintro ⟨_, rfl, _⟩
  decide

-- coverage: 5.2.70 | newlyRemoved | Ablative tantra yields tantraka within a contextually supplied recency interval.
theorem newlyRemoved (c : Vibhakti) (s : String) (t limit : Nat) :
    characterize c s (.removal t limit) = [⟨.kan, "tantraka"⟩] ↔
      c = .abl ∧ s = "tantra" ∧ t < limit := by
  apply one_iff
  rintro ⟨_, rfl, _⟩
  decide

theorem staleStaysBlocked (c : Vibhakti) (s : String) (t limit delay : Nat)
    (h : limit ≤ t) : characterize c s (.removal (t + delay) limit) = [] := by
  have late : ¬ t + delay < limit := by omega
  simp [characterize, offer, late]

/-! ## Stipulated names, manner of action, excess and desire

For the two names of 5.2.71, brāhmaṇa refers to those living by arms
and anna to the small amount of grain in the gruel. In the latter name
the stipulated uṣṇa base and the feminine realization are local to it.
-/

inductive Referent where
  | region (brahminsLiveByArms : Bool)
  | gruel (littleGrain : Bool)
  deriving Repr

def designation (asName : Bool) (s : String) : Referent → List Form
  | .region arms => offer (asName = true ∧ s = "brāhmaṇa" ∧ arms = true) [kan s]
  | .gruel sparse => offer (asName = true ∧ s = "anna" ∧ sparse = true)
      [⟨.kan, clip "uṣṇa" ++ "ikā"⟩]

-- coverage: 5.2.71 | specialNames | Brāhmaṇaka and feminine uṣṇikā as names for the two specific referents.
theorem specialNames (asName : Bool) (s : String) (arms sparse : Bool) :
    (designation asName s (.region arms) = [⟨.kan, "brāhmaṇaka"⟩] ↔
      asName = true ∧ s = "brāhmaṇa" ∧ arms = true) ∧
    (designation asName s (.gruel sparse) = [⟨.kan, "uṣṇikā"⟩] ↔
      asName = true ∧ s = "anna" ∧ sparse = true) := by
  constructor
  · apply one_iff
    rintro ⟨_, rfl, _⟩
    decide
  · apply offer_iff <;> decide

inductive Manner where
  | slow | quick | literalTemperature
  deriving DecidableEq, Repr

def doer (c : Vibhakti) (s : String) : Manner → List Form
  | .slow => offer (c = .acc ∧ s = "śīta") [kan s]
  | .quick => offer (c = .acc ∧ s = "uṣṇa") [kan s]
  | .literalTemperature => []

-- coverage: 5.2.72 | paceOfWork | Adverbial accusative śīta and uṣṇa for slow and quick workers exclude physical temperature.
theorem paceOfWork (c : Vibhakti) (s : String) :
    (doer c s .slow = [⟨.kan, "śītaka"⟩] ↔ c = .acc ∧ s = "śīta") ∧
    (doer c s .quick = [⟨.kan, "uṣṇaka"⟩] ↔ c = .acc ∧ s = "uṣṇa") ∧
    doer c s .literalTemperature = [] := by
  refine ⟨?_, ?_, rfl⟩ <;> apply one_iff <;> rintro ⟨_, rfl⟩ <;> decide

/-- Only the example of a positive quantity added to a measure. The
compound is supplied before sandhi, so dropping ārūḍha recovers adhi. -/
def addition (parts : List String) (extra : Nat) : List Form :=
  offer (parts = ["adhi", "ārūḍha"] ∧ 0 < extra) [kan (parts.headD "")]

-- coverage: 5.2.73 | excessStem | For a positive increment, recover adhika by dropping the second member of adhi plus ārūḍha.
theorem excessStem (parts : List String) (extra : Nat) :
    addition parts extra = [⟨.kan, "adhika"⟩] ↔
      parts = ["adhi", "ārūḍha"] ∧ 0 < extra := by
  apply one_iff
  rintro ⟨rfl, _⟩
  decide

def desirer (agent : Bool) (s : String) : List Form :=
  offer (agent = true)
    (if s = "anu" then [kan s]
     else if s = "abhi" then [kan s, kan (clip s ++ "ī")]
     else [])

-- coverage: 5.2.74 | agentOfDesire | Agent of desire takes anuka or the two abhi variants with optional lengthening.
theorem agentOfDesire (agent : Bool) :
    (desirer agent "anu" = [⟨.kan, "anuka"⟩] ↔ agent = true) ∧
    (desirer agent "abhi" = [⟨.kan, "abhika"⟩, ⟨.kan, "abhīka"⟩] ↔
      agent = true) := by
  constructor <;> apply offer_iff <;> decide

/-! ## Instrumental expressions for the means used to seek something

The terms have the figurative senses in the Kāśikā. The last two share
surface -ika. No decision between the markers of ṭhak and ṭhañ is needed
for this unaccented representation.
-/

inductive Means where
  | crooked | harsh | pretence | literal
  deriving DecidableEq, Repr

def byMeans (c : Vibhakti) (s : String) (seeking : Bool) : Means → List Form
  | .crooked => offer (c = .instr ∧ seeking = true ∧ s = "pārśva") [kan s]
  | .harsh => offer (c = .instr ∧ seeking = true ∧ s = "ayaḥśūla") [ika s]
  | .pretence => offer (c = .instr ∧ seeking = true ∧ s = "daṇḍājina") [ika s]
  | .literal => []

-- coverage: 5.2.75 | crookedMeans | Instrumental pārśva licenses pārśvaka for seeking by crooked means.
theorem crookedMeans (c : Vibhakti) (s : String) (seeking : Bool) :
    byMeans c s seeking .crooked = [⟨.kan, "pārśvaka"⟩] ↔
      c = .instr ∧ seeking = true ∧ s = "pārśva" := by
  apply one_iff
  rintro ⟨_, _, rfl⟩
  decide

-- coverage: 5.2.76 | specialMeans | Two figurative instrumental bases yield strengthened -ika stems, with ṭhak and ṭhañ conflated.
theorem specialMeans (c : Vibhakti) (s : String) (seeking : Bool) :
    (byMeans c s seeking .harsh = [⟨.ika, "āyaḥśūlika"⟩] ↔
      c = .instr ∧ seeking = true ∧ s = "ayaḥśūla") ∧
    (byMeans c s seeking .pretence = [⟨.ika, "dāṇḍājinika"⟩] ↔
      c = .instr ∧ seeking = true ∧ s = "daṇḍājina") ∧
    byMeans c s seeking .literal = [] := by
  refine ⟨?_, ?_, rfl⟩ <;> apply one_iff <;> rintro ⟨_, _, rfl⟩ <;> decide

/-! ## Optional deletion inside the derivative

In the text-learning construction of 5.2.77, the two ordinal examples
are built from dvi and tri. When tīya is lost, the conditioned tṛ alternant
also disappears. The vārttika for naming the learner is outside this model.
-/

inductive Grasping where
  | text | physicalObject
  deriving DecidableEq, Repr

def acquisition (g : Grasping) (n : String) : List Form :=
  offer (g = .text ∧ n ∈ ["dvi", "tri"])
    [kan ((if n = "tri" then "tṛ" else n) ++ "tīya"), kan n]

-- coverage: 5.2.77 | optionalOrdinal | Text acquisition on the second or third reading optionally loses the ordinal while retaining kan.
theorem optionalOrdinal (g : Grasping) :
    (acquisition g "dvi" = [⟨.kan, "dvitīyaka"⟩, ⟨.kan, "dvika"⟩] ↔ g = .text) ∧
    (acquisition g "tri" = [⟨.kan, "tṛtīyaka"⟩, ⟨.kan, "trika"⟩] ↔ g = .text) := by
  cases g <;> decide

theorem kanSurvives (g : Grasping) (n : String) :
    (acquisition g n).map Form.ending = [.kan, .kan] ↔
      g = .text ∧ n ∈ ["dvi", "tri"] := by
  unfold acquisition offer
  by_cases h : g = .text ∧ n ∈ ["dvi", "tri"]
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    constructor
    · intro he
      cases he
    · intro hp
      exact (h hp).elim

/-! ## Nominative support with a genitive relation

The group or animal is the possessor. The caller supplies the identity
of the chief or of the actual restraint separately from the proposed base.
-/

inductive Species where
  | camel | horse
  deriving DecidableEq, Repr

inductive Possessor where
  | group (chief : String)
  | animal (species : Species) (young : Bool) (restraint : String)
  deriving Repr

def possessed (c : Vibhakti) (s : String) : Possessor → List Form
  | .group chief =>
    offer (c = .nom ∧ s = chief ∧ s ∈ ["devadatta", "yajñadatta"]) [kan s]
  | .animal species young restraint =>
    offer (c = .nom ∧ s = "śṛṅkhala" ∧ restraint = s ∧
      species = .camel ∧ young = true) [kan s]

-- coverage: 5.2.78 | chiefOfGroup | Kan on either of two nominative names requires that person to be chief of the group.
theorem chiefOfGroup (c : Vibhakti) (s chief : String) :
    possessed c s (.group chief) = [⟨.kan, s ++ "ka"⟩] ↔
      c = .nom ∧ s = chief ∧ s ∈ ["devadatta", "yajñadatta"] := by
  apply offer_iff
  · rfl
  · simp

-- coverage: 5.2.79 | camelRestraint | The actual restraint must be nominative śṛṅkhala and the animal a young camel.
theorem camelRestraint (c : Vibhakti) (s restraint : String) (species : Species)
    (young : Bool) :
    possessed c s (.animal species young restraint) = [⟨.kan, "śṛṅkhalaka"⟩] ↔
      c = .nom ∧ s = "śṛṅkhala" ∧ restraint = s ∧ species = .camel ∧ young = true := by
  apply one_iff
  rintro ⟨_, rfl, _⟩
  decide

theorem possessorContrasts :
    possessed .nom "devadatta" (.group "devadatta") = [⟨.kan, "devadattaka"⟩] ∧
    possessed .nom "devadatta" (.group "yajñadatta") = [] ∧
    possessed .nom "śṛṅkhala" (.animal .camel true "rajju") = [] ∧
    possessed .nom "śṛṅkhala" (.animal .horse true "śṛṅkhala") = [] ∧
    possessed .nom "śṛṅkhala" (.animal .camel false "śṛṅkhala") = [] := by decide

end Panini.Batch.B105
