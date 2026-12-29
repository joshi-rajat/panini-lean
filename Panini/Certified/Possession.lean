import Panini.RuleExact
import Panini.Batch.B106
import Panini.Batch.B107
import Panini.Batch.B108
import Panini.Batch.B112

/-!
# Taddhitas from utka through the possessive section

Numbers follow the pinned text, with the Kāśikā checked by wording.
We take the branch making a derivative under 4.1.82. Each question
asks for a particular local contribution. Independent rules may provide
other routes from the same input. A rejection by one question makes
no assertion about those routes. Affix identity includes the traditional
markers even when the visible portion of two affixes is identical.

Lexical inputs are canonical IAST stems with their contextual meanings.
Compound members are identified in the analysis before sandhi. The
cases are those in the paraphrase. The common type Vibhakti groups
cases other than nominative, accusative, instrumental, genitive and
locative together. All distinctions required here survive this grouping.
-/

namespace Panini.Certified.Possession

open Batch
open B106 (Vibhakti Register)

variable {X Y : Type}

structure Query (X Y : Type) where
  input : X
  proposed : Y

def test [DecidableEq Y] (run : X → List Y) (q : Query X Y) : Bool :=
  (run q.input).contains q.proposed

@[simp] theorem test_iff [DecidableEq Y] (run : X → List Y) (q : Query X Y) :
    test run q = true ↔ q.proposed ∈ run q.input := by
  simp [test]

def gate (b : Bool) (xs : List Y) := if b then xs else []

@[simp] theorem gate_iff (b : Bool) (xs : List Y) (x : Y) :
    x ∈ gate b xs ↔ b = true ∧ x ∈ xs := by
  cases b <;> simp [gate]


/-! ### Mental state, illness, food and study -/

open B106 (Affix)

structure Longing where
  particle : String
  person : Nat
  departures : List (Nat × String)

def eager (x : Longing) : List (Affix × String) :=
  match B106.eager x.particle x.departures x.person with
  | some w => [(.kan,w)]
  | none => []

-- coverage: 5.2.80 | exactEager | The stipulated kan stem utka from ud denotes the person whose mind has gone out
-- reading: 5.2.80 | exactEager | Kāśikā on unmanas in the sense of eager, ud expressing the action with its participant | Particle and semantic pairs of possessor and theme of outward movement, manas in the idiomatic reading | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactEager : RuleExact "5.2.80" (test eager)
    (fun q => q.input.particle = "ud" ∧ (q.input.person,"manas") ∈ q.input.departures ∧
      q.proposed = (.kan,"utka")) := by
  refine ⟨?_,⟨⟨⟨"ud",1,[(1,"manas")]⟩,.kan,"utka"⟩,rfl⟩,
    ⟨⟨⟨"ud",1,[(2,"manas")]⟩,.kan,"utka"⟩,rfl⟩⟩
  intro q
  by_cases h : q.input.particle = "ud" ∧ (q.input.person,"manas") ∈ q.input.departures <;>
    simp [eager, B106.eager, h, ← and_assoc]

inductive Connection where
  | ordinalTime | durationNoun | cause | effect | other
  deriving DecidableEq

structure Illness where
  source : Vibhakti
  connection : Connection
  disease : Bool
  designation : Bool

def diseaseName (d : Illness) : List Affix :=
  let c := match d.connection with
    | .ordinalTime => some Vibhakti.loc
    | .cause => some .instr
    | .effect => some .nom
    | .durationNoun | .other => none
  gate (d.disease && d.designation && c == some d.source) [.kan]

-- coverage: 5.2.81 | exactIllness | Kan in a disease name from its ordinal time, cause or effect with the corresponding case
-- reading: 5.2.81 | exactIllness | Kāśikā and Nyāsa with Bālamanoramā restricting time to a temporal ordinal and saṃjñā drawn from the following rule | Disease denotation, conventional designation, ordinal or causal analysis of the base and source case | https://sanskritvidya.com/panini/5/2/81
theorem exactIllness : RuleExact "5.2.81" (test diseaseName)
    (fun q => q.input.disease ∧ q.input.designation ∧
      ((q.input.connection = .ordinalTime ∧ q.input.source = .loc) ∨
       (q.input.connection = .cause ∧ q.input.source = .instr) ∨
       (q.input.connection = .effect ∧ q.input.source = .nom)) ∧ q.proposed = .kan) := by
  refine ⟨?_,⟨⟨⟨.nom,.effect,true,true⟩,.kan⟩,rfl⟩,
    ⟨⟨⟨.instr,.effect,true,true⟩,.kan⟩,rfl⟩⟩
  intro q
  cases h : q.input.connection <;> cases k : q.input.source <;>
    simp [diseaseName,h,k,and_assoc]

/-- Abundance is the contextual reading of prāya. A numerical majority
would impose a threshold absent from the gloss. -/
inductive FoodUse where
  | predominant | occasional | nonFood
  deriving DecidableEq

structure Meal where
  base : String
  source : Vibhakti
  target : Vibhakti
  use : FoodUse
  designation : Bool

def food (special : Bool) (x : Meal) : List Affix :=
  let a : Affix := if x.base = "kulmāṣa" then .«añ» else
    if x.base = "vaṭaka" then .ini else .kan
  gate (x.source == .nom && x.target == .loc && x.use == .predominant &&
    x.designation && (a == .«añ») == special) [a]

def foodReading (s : Bool) (q : Query Meal Affix) : Prop :=
  q.input.source = .nom ∧ q.input.target = .loc ∧ q.input.use = .predominant ∧
    q.input.designation ∧
    if s then q.input.base = "kulmāṣa" ∧ q.proposed = .«añ»
    else (q.input.base = "vaṭaka" ∧ q.proposed = .ini) ∨
      (q.input.base ≠ "vaṭaka" ∧ q.input.base ≠ "kulmāṣa" ∧ q.proposed = .kan)

theorem food_iff (s : Bool) (q : Query Meal Affix) :
    test (food s) q = true ↔ foodReading s q := by
  by_cases h : q.input.base = "kulmāṣa"
  · cases s <;> simp [food,foodReading,h,and_assoc]
  · by_cases k : q.input.base = "vaṭaka" <;> cases s <;>
      simp [food,foodReading,h,k,and_assoc]

-- coverage: 5.2.82 | exactFood | Name the locus of a predominant nominative food by kan, with ini on vaṭaka and kulmāṣa reserved
-- reading: 5.2.82 | exactFood | Kāśikā with the vaṭaka supplement, prāya as abundance and naming of the whole derivative | Lexeme, cases, food predominance and naming use | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactFood : RuleExact "5.2.82" (test (food false)) (foodReading false) := by
  exact ⟨food_iff _,⟨⟨⟨"vaṭaka",.nom,.loc,.predominant,true⟩,.ini⟩,rfl⟩,
    ⟨⟨⟨"kulmāṣa",.nom,.loc,.predominant,true⟩,.kan⟩,rfl⟩⟩

-- coverage: 5.2.83 | exactKulmasa | Kulmāṣa requires añ in the predominant-food designation
-- reading: 5.2.83 | exactKulmasa | Kāśikā retains both cases and the naming condition, marking añ for grade and accent | Lexeme, cases, food predominance and naming use | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactKulmasa : RuleExact "5.2.83" (test (food true)) (foodReading true) := by
  exact ⟨food_iff _,⟨⟨⟨"kulmāṣa",.nom,.loc,.predominant,true⟩,.«añ»⟩,rfl⟩,
    ⟨⟨⟨"kulmāṣa",.nom,.loc,.occasional,true⟩,.«añ»⟩,rfl⟩⟩

structure Student where
  event : B106.Event
  source : Vibhakti
  who : Nat

/-- Nipātana taken as the whole word. Preserve the accent indicator n
of śrotriyan in the citation. The ordinary option is chāndasa. -/
def student (x : Student) : List String :=
  (B106.student x.event x.source x.who).map
    (fun w => if w = "śrotriya" then w ++ "n" else w)

-- coverage: 5.2.84 | exactStudent | Study of accusative chandas licenses the stipulated śrotriyan with its accent marker or regular chāndasa
-- reading: 5.2.84 | exactStudent | Kāśikā whole-word interpretation with vā from 5.2.77 retaining the ordinary derivative | Study event, Veda as chandas, object case and identity of the actor | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactStudent : RuleExact "5.2.84" (test student)
    (fun q => q.input.who = q.input.event.actor ∧ q.input.event.act = .study ∧
      q.input.event.object = "chandas" ∧ q.input.source = .acc ∧
      (q.proposed = "śrotriyan" ∨ q.proposed = "chāndasa")) := by
  refine ⟨?_,⟨⟨⟨⟨0,.study,"chandas",1⟩,.acc,0⟩,"śrotriyan"⟩,rfl⟩,
    ⟨⟨⟨⟨0,.study,"chandas",1⟩,.acc,1⟩,"chāndasa"⟩,rfl⟩⟩
  intro q
  simp only [test_iff, student, B106.student, ← and_assoc]
  split <;> rename_i h <;> simp [h]


/-! ### Agent with anena

Times refer to the intervals relevant to the paraphrase. The day
contrast for śrāddha differs from the strict precedence in pūrvam.
The event associated with the first member of a pūrva-compound is
represented by its analysed action expression, which can itself be
complex. Independent object case government in the resulting sentence
is subsequent to affix assignment. -/

structure Agent where
  actor : Nat
  target : Nat
  targetCase : Vibhakti

def asAgent (x : Agent) : Bool := x.targetCase == .instr && x.target == x.actor

structure Offering where
  agent : Agent
  food : String
  source : Vibhakti
  eaten : Bool
  mealDay : Nat
  referenceDay : Nat

def dinner (x : Offering) : List Affix :=
  gate (asAgent x.agent && x.food == "śrāddha" && x.source == .nom &&
    x.eaten && x.mealDay == x.referenceDay) [.ini,.«ṭhan»]

-- coverage: 5.2.85 | exactDinner | Ini and ṭhan denote the instrumental eater of the nominative śrāddha meal in the same day context
-- reading: 5.2.85 | exactDinner | Kāśikā and Bālamanoramā on the ritual name used for the meal and the same-time condition | Nominal identity, source and agent cases, eater, actual consumption and relevant days | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.85.htm
theorem exactDinner : RuleExact "5.2.85" (test dinner)
    (fun q => q.input.agent.targetCase = .instr ∧ q.input.agent.target = q.input.agent.actor ∧
      q.input.food = "śrāddha" ∧ q.input.source = .nom ∧ q.input.eaten ∧
      q.input.mealDay = q.input.referenceDay ∧ (q.proposed = .ini ∨ q.proposed = .«ṭhan»)) := by
  refine ⟨?_,⟨⟨⟨⟨1,1,.instr⟩,"śrāddha",.nom,true,4,4⟩,.«ṭhan»⟩,rfl⟩,
    ⟨⟨⟨⟨1,1,.instr⟩,"śrāddha",.nom,true,4,5⟩,.ini⟩,rfl⟩⟩
  intro q
  simp [dinner,asAgent,and_assoc]

structure Earlier where
  agent : Agent
  eventExpression : String
  eventTime : Nat
  reference : Nat
  members : List String

def earlier (compounded : Bool) (x : Earlier) : List Affix :=
  let head := if compounded then [x.eventExpression] else []
  gate (asAgent x.agent && decide (x.eventTime < x.reference) &&
    x.members == head ++ ["pūrva"]) [.ini]

def earlierReading (s : Bool) (q : Query Earlier Affix) : Prop :=
  q.input.agent.targetCase = .instr ∧ q.input.agent.target = q.input.agent.actor ∧
  q.input.eventTime < q.input.reference ∧
  (if s then q.input.members = [q.input.eventExpression,"pūrva"]
   else q.input.members = ["pūrva"]) ∧ q.proposed = .ini

theorem earlier_iff (s : Bool) (q : Query Earlier Affix) :
    test (earlier s) q = true ↔ earlierReading s q := by
  cases s <;> simp [earlier,asAgent,earlierReading,and_assoc]

-- coverage: 5.2.86 | exactPrior | Bare pūrva takes ini for the instrumental agent of any understood earlier action
-- reading: 5.2.86 | exactPrior | Kāśikā carries anena with an action supplied from context, separating 5.2.87 | Agent, instrumental paraphrase, action occurrence and reference times, lexical constituents | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactPrior : RuleExact "5.2.86" (test (earlier false)) (earlierReading false) := by
  exact ⟨earlier_iff _,⟨⟨⟨⟨1,1,.instr⟩,"gata",4,5,["pūrva"]⟩,.ini⟩,rfl⟩,
    ⟨⟨⟨⟨1,1,.instr⟩,"pīta",5,5,["pūrva"]⟩,.ini⟩,rfl⟩⟩

-- coverage: 5.2.87 | exactPriorCompound | Extend ini to a compound ending in pūrva with its preceding action expression
-- reading: 5.2.87 | exactPriorCompound | Kāśikā on pūrva as final member after compounding, retaining the instrumental agent | Outer compound parse, expression of the action, agent, case and time relative to the reference | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactPriorCompound : RuleExact "5.2.87" (test (earlier true)) (earlierReading true) := by
  exact ⟨earlier_iff _,⟨⟨⟨⟨1,1,.instr⟩,"kṛta",4,5,["kṛta","pūrva"]⟩,.ini⟩,rfl⟩,
    ⟨⟨⟨⟨1,1,.instr⟩,"kṛta",4,5,["pūrva"]⟩,.ini⟩,rfl⟩⟩

/-- Iṣṭādi in the Puṣpā transcription. The group is larger than
the examples studied in B106. -/
def doneWords : List String :=
  ["iṣṭa","pūrta","upasādita","nigadita","parivādita","nikathita","parikathita",
   "saṃkalita","nipaṭhita","saṃkalpita","anarcita","vikalita","saṃrakṣita","nipatita",
   "paṭhita","parikalita","arcita","parirakṣita","pūjita","parigaṇita","upagaṇita",
   "avakīrṇa","parita","āyukta","āmnāta","śruta","adhīta","āsevita","apavārita",
   "avakalpita","nirākṛta","upakṛta","upākṛta","anuyukta","upanata","anuguṇita",
   "anupaṭhita","vyākulita","nigṛhīta"]

structure Accomplished where
  agent : Agent
  base : String
  source : Vibhakti
  expression : String

def accomplishment (x : Accomplished) : List Affix :=
  gate (asAgent x.agent && x.source == .nom && x.expression == x.base &&
    doneWords.contains x.base) [.ini]

-- coverage: 5.2.88 | exactIshta | Ini on the full Puṣpā iṣṭādi list denotes the instrumental agent of the expressed act
-- reading: 5.2.88 | exactIshta | Kāśikā on anena, with the separate locative of an object downstream | Act expressed by the completed-action stem, canonical base, agent and cases | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactIshta : RuleExact "5.2.88" (test accomplishment)
    (fun q => q.input.source = .nom ∧ q.input.agent.targetCase = .instr ∧
      q.input.agent.actor = q.input.agent.target ∧
      (∃ w ∈ doneWords, q.input.expression = w ∧ q.input.base = w) ∧ q.proposed = .ini) := by
  refine ⟨?_,⟨⟨⟨⟨4,4,.instr⟩,"iṣṭa",.nom,"iṣṭa"⟩,.ini⟩,rfl⟩,
    ⟨⟨⟨⟨4,4,.instr⟩,"kṛta",.nom,"kṛta"⟩,.ini⟩,rfl⟩⟩
  intro q
  simp [accomplishment,asAgent,and_assoc,and_left_comm,and_comm]
  intros
  exact eq_comm


/-! ### Stipulated stems and the eyewitness -/

structure Rival where
  register : Register
  opposition : List (Nat × Nat)
  who : Nat
  against : Nat

def opponents (x : Rival) : List String :=
  B106.opponent x.register x.opposition x.who x.against

-- coverage: 5.2.89 | exactRival | Two Vedic stems paripanthin and pariparin denote one who stands against another
-- reading: 5.2.89 | exactRival | Kāśikā on the Vedic stipulation, with the two pari formations reconstructed before ini | Register, directed opposition relations and the two participants | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactRival : RuleExact "5.2.89" (test opponents)
    (fun q => q.input.register = .vedic ∧
      (q.input.who,q.input.against) ∈ q.input.opposition ∧
      (q.proposed = "paripanthin" ∨ q.proposed = "pariparin")) := by
  refine ⟨?_,⟨⟨⟨.vedic,[(1,2)],1,2⟩,"pariparin"⟩,rfl⟩,
    ⟨⟨⟨.common,[(1,2)],1,2⟩,"pariparin"⟩,rfl⟩⟩
  intro q
  simp only [test_iff, opponents, B106.opponent, ← and_assoc]
  split <;> rename_i h
  · rw [show (["pantha","para"].map (fun s => B106.replaceA ("pari" ++ s) "in")) =
        ["paripanthin","pariparin"] from rfl]
    simp [h]
  · simp [h]

/-- Track owners are arbitrary referents. The cited cows and camels
do not restrict the class. Searches and trails are independent facts. -/
structure Pursuit where
  register : Register
  searches : List (Nat × Nat)
  seeker : Nat
  sought : Nat
  trailsFollowed : List Nat

def trail (x : Pursuit) : List String :=
  x.trailsFollowed.filterMap (B106.tracker x.register x.searches x.seeker x.sought)

-- coverage: 5.2.90 | exactSeeker | Stipulate anupadin for the seeker following the track of what is sought
-- reading: 5.2.90 | exactSeeker | Kāśikā and Nyāsa on anupadam behind the footprint, with the preceding Vedic restriction discontinued | Directed searches, seeker and object identities, owners of followed trails and register | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.90.htm
theorem exactSeeker : RuleExact "5.2.90" (test trail)
    (fun q => (q.input.seeker,q.input.sought) ∈ q.input.searches ∧
      q.input.sought ∈ q.input.trailsFollowed ∧ q.proposed = "anupadin") := by
  refine ⟨?_,⟨⟨⟨.common,[(1,2)],1,2,[3,2]⟩,"anupadin"⟩,rfl⟩,
    ⟨⟨⟨.common,[(1,2)],1,2,[3]⟩,"anupadin"⟩,rfl⟩⟩
  intro q
  have classify (r : Register) (ss : List (Nat × Nat)) (x y z : Nat) (w : String) :
      B106.tracker r ss x y z = some w ↔ ((x,y) ∈ ss ∧ z = y) ∧ w = "anupadin" := by
    have form : B106.indeclinableIni "anupadam" = "anupadin" := rfl
    by_cases h : (x,y) ∈ ss ∧ z = y <;> cases r <;> simp [B106.tracker,h,form]
    all_goals exact eq_comm
  simp only [test_iff, trail, List.mem_filterMap, classify]
  constructor
  · rintro ⟨z,h,⟨s,hz⟩,e⟩
    exact ⟨s,hz ▸ h,e⟩
  · rintro ⟨s,h,e⟩
    exact ⟨_,h,⟨s,rfl⟩,e⟩

/-- Parties include a giver and recipient when present and may be
empty. This accommodates an event with no transaction at all. -/
structure Observation where
  particle : String
  designate : Bool
  parties : List Nat
  directObservers : List Nat
  who : Nat

def witness (s : Observation) : List (Affix × String) :=
  let others := s.directObservers.filter fun x => !s.parties.contains x
  gate (s.particle == "sākṣāt" && s.designate && others.contains s.who)
    [(.ini,B106.indeclinableIni s.particle)]

-- coverage: 5.2.91 | exactWitness | From sākṣāt derive sākṣin with ini for a designated direct witness distinct from the parties
-- reading: 5.2.91 | exactWitness | Kāśikā and Nyāsa, upadraṣṭṛ excludes giver and receiver even if they also saw the event | Particle identity, naming, observers, parties and proposed witness | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.91.htm
theorem exactWitness : RuleExact "5.2.91" (test witness)
    (fun q => q.input.particle = "sākṣāt" ∧ q.input.designate ∧
      q.input.who ∈ q.input.directObservers ∧ q.input.who ∉ q.input.parties ∧
      q.proposed = (.ini,"sākṣin")) := by
  refine ⟨?_,⟨⟨⟨"sākṣāt",true,[1,2],[1,3],3⟩,.ini,"sākṣin"⟩,rfl⟩,
    ⟨⟨⟨"sākṣāt",true,[1,2],[1,3],1⟩,.ini,"sākṣin"⟩,rfl⟩⟩
  intro q
  by_cases h : q.input.particle = "sākṣāt" <;>
    simp [witness,h,and_assoc,show B106.indeclinableIni "sākṣāt" = "sākṣin" from rfl]

inductive Field where
  | laterBody | transferredBody | cropField | anotherSpouse | other
  deriving DecidableEq

inductive Treatment where
  | diseaseUncurableHere | poisonAfterTransfer | weedsToRemove | adultererToRestrain | other
  deriving DecidableEq

structure FieldUse where
  parts : List String
  source : Vibhakti
  locus : Field
  act : Treatment

def fieldFor : Treatment → Option Field
  | .diseaseUncurableHere => some .laterBody
  | .poisonAfterTransfer => some .transferredBody
  | .weedsToRemove => some .cropField
  | .adultererToRestrain => some .anotherSpouse
  | .other => none

/-- Whole-word nipātana with the final accent marker c. -/
def fieldName (s : FieldUse) : List String :=
  gate (s.parts == ["para","kṣetra"] && s.source == .loc &&
    fieldFor s.act == some s.locus) ["kṣetriyac"]

-- coverage: 5.2.92 | exactField | Stipulate kṣetriyac for the four interpretations of parakṣetre cikitsyaḥ with its accent marker
-- reading: 5.2.92 | exactField | Kāśikā whole-word account with all four readings including transferred poison, weeds and restraint | Lexical constituents, locative case, sense of field and the relevant kind of treatment or restraint | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactField : RuleExact "5.2.92" (test fieldName)
    (fun q => q.input.parts = ["para","kṣetra"] ∧ q.input.source = .loc ∧
      ((q.input.locus = .laterBody ∧ q.input.act = .diseaseUncurableHere) ∨
       (q.input.locus = .transferredBody ∧ q.input.act = .poisonAfterTransfer) ∨
       (q.input.locus = .cropField ∧ q.input.act = .weedsToRemove) ∨
       (q.input.locus = .anotherSpouse ∧ q.input.act = .adultererToRestrain)) ∧
      q.proposed = "kṣetriyac") := by
  refine ⟨?_,⟨⟨⟨["para","kṣetra"],.loc,.cropField,.weedsToRemove⟩,"kṣetriyac"⟩,rfl⟩,
    ⟨⟨⟨["para","kṣetra"],.loc,.cropField,.poisonAfterTransfer⟩,"kṣetriyac"⟩,rfl⟩⟩
  intro q
  cases e : q.input.act <;> cases k : q.input.locus <;>
    simp [fieldName,fieldFor,e,k,and_assoc]


/-! ### The possessive domain

In 5.2.94 the base's referent is presented as existing in a relation
to the target. We follow Kāśikā's reading of iti, with the six modes
detailed by Nyāsa and the overt existence reading exemplified by
astimān. Presence is recorded as a count of instances, including
instances of qualities. Abundance and excess are relative to the
context. Contact means characteristic, directed association as with
a staff actually carried. Mere incidental presence is insufficient.

The relation and interpretation are those of the actual paraphrase.
For a conventional lexeme they concern its stipulated interpretation.
E.g. the affection sense of vatsa is independent of actual calves.
The optionality carried by anyatarasyām in 5.2.96 is cumulative with
matup in this series. We list matup where it is retained, except in a
question specifically about the added operation of a later provision.
Independent lexical provisions may overlap. A suffix selection is
prior to the separate guṇavacana luk supplement and sound changes
unless an operation is explicitly part of the question.
-/

inductive Aspect where
  | abundance | disparagement | praise | constant | excess | contact | explicitBeing | incidental
  deriving DecidableEq

structure Support where
  source : Vibhakti
  target : Vibhakti
  instances : Nat
  aspect : Aspect

def supported (s : Support) : Bool :=
  B106.Support.valid ⟨s.source,s.target,s.instances,s.aspect != .incidental⟩

def Appropriate (s : Support) : Prop :=
  s.source = .nom ∧ (s.target = .gen ∨ s.target = .loc) ∧
  (∃ n, s.instances = n+1) ∧ (s.aspect = .abundance ∨ s.aspect = .disparagement ∨
   s.aspect = .praise ∨ s.aspect = .constant ∨ s.aspect = .excess ∨
   s.aspect = .contact ∨ s.aspect = .explicitBeing)

theorem supported_iff (s : Support) : supported s = true ↔ Appropriate s := by
  have count : 0 < s.instances ↔ ∃ n, s.instances = n+1 := by
    cases s.instances <;> simp
  cases e : s.aspect <;> simp [supported, B106.Support.valid, Appropriate, e, ← count]

structure Claim (X Y : Type) where
  support : Support
  base : X
  proposed : Y

def offer [DecidableEq Y] (f : X → List Y) (q : Claim X Y) : Bool :=
  (gate (supported q.support) (f q.base)).contains q.proposed

def scope (meaning : X → Y → Prop) (q : Claim X Y) : Prop :=
  Appropriate q.support ∧ meaning q.base q.proposed

@[simp] theorem offer_iff [DecidableEq Y] (f : X → List Y) (q : Claim X Y) :
    offer f q = true ↔ Appropriate q.support ∧ q.proposed ∈ f q.base := by
  simp [offer, supported_iff]

def owner : Support := ⟨.nom,.gen,1,.constant⟩
def abundant : Support := ⟨.nom,.gen,10,.abundance⟩
def place : Support := ⟨.nom,.loc,10,.abundance⟩

/-- At the head the same permission supplies the general affix
for any stem before later lexical additions and restrictions. -/
def ordinary (s : Support) := gate (supported s) [Affix.matup]

-- coverage: 5.2.94 | exactMatup | The nominative in a positive intended possession or location paraphrase supplies default matup
-- reading: 5.2.94 | exactMatup | Kāśikā and Nyāsa on the domain specified by iti, before individual replacements or the independent quality luk supplement | Paraphrase cases, existence count and contextual mode of presentation including directed contact | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.94.htm
theorem exactMatup : RuleExact "5.2.94" (test ordinary)
    (fun q => Appropriate q.input ∧ q.proposed = .matup) := by
  refine ⟨?_,⟨⟨place,.matup⟩,rfl⟩,⟨⟨⟨.nom,.loc,1,.incidental⟩,.matup⟩,rfl⟩⟩
  intro q
  simp [ordinary,supported_iff]

/-- For this calculation the stem is in SLP1. Vowel length and
diphthongs each occupy one vowel token. The six lexical entries of
rasādi qualify in their sensory sense, with ekāc independent. -/
structure Sensory where
  stem : B112.Tape
  senseQuality : Bool

def sensation (s : Sensory) : List Affix :=
  let words := ["rasa","rUpa","ganDa","sparSa","Sabda","sneha"].map String.toList
  gate (B112.vowelCount s.stem == 1 || (s.senseQuality && words.contains s.stem)) [.matup]

def oneVowel (w : B112.Tape) : Prop := ∃ c, w.filter B112.isVowel = [c]

theorem single_vowel (w : B112.Tape) : B112.vowelCount w = 1 ↔ oneVowel w := by
  simp [B112.vowelCount,oneVowel,List.length_eq_one_iff]

-- coverage: 5.2.95 | exactRasa | Restrict the choice to matup for any single-vowel stem and for six sensory qualities in their literal use
-- reading: 5.2.95 | exactRasa | Kāśikā second account with Nyāsa on guṇāt qualifying the six entries and ekācaḥ as a separate class | Common possessive support, canonical SLP1 stem and sensory quality as distinct from emotion or beauty | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.95.htm
-- connects: Panini.Batch.B106 | Panini.Batch.B112 | exactRasa | The possession test and SLP1 vowel count jointly determine the restrictive selection
theorem exactRasa : RuleExact "5.2.95" (offer sensation)
    (scope fun s y => (oneVowel s.stem ∨ (s.senseQuality ∧
      (s.stem = "rasa".toList ∨ s.stem = "rUpa".toList ∨ s.stem = "ganDa".toList ∨
       s.stem = "sparSa".toList ∨ s.stem = "Sabda".toList ∨ s.stem = "sneha".toList))) ∧
      y = .matup) := by
  refine ⟨?_,⟨⟨owner,⟨"rasa".toList,true⟩,.matup⟩,rfl⟩,
    ⟨⟨owner,⟨"rasa".toList,false⟩,.matup⟩,rfl⟩⟩
  intro q
  simp [scope,sensation,single_vowel]

inductive Locus where
  | livingPart | livingOther | elsewhere
  deriving DecidableEq

structure Anatomical where
  stem : String
  locus : Locus

def body (x : Anatomical) : List Affix :=
  gate (x.locus == .livingPart && x.stem.toList.getLast? == some 'ā') [.lac,.matup]

theorem final_iff (w : String) (c : Char) :
    w.toList.getLast? = some c ↔ ∃ p, w.toList = p ++ [c] := by
  exact List.getLast?_eq_some_iff

-- coverage: 5.2.96 | exactBody | Offer lac and matup on a long ā stem denoting a part of a living being
-- reading: 5.2.96 | exactBody | Kāśikā with the prāṇyaṅga qualifier excluding intentions and inanimate supports | Common possessive support, stem and whether the referent is a body part | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactBody : RuleExact "5.2.96" (offer body)
    (scope fun x y => x.locus = .livingPart ∧ (∃ p, x.stem.toList = p ++ ['ā']) ∧
      (y = .lac ∨ y = .matup)) := by
  refine ⟨?_,⟨⟨owner,⟨"cūḍā",.livingPart⟩,.lac⟩,rfl⟩,
    ⟨⟨owner,⟨"cikīrṣā",.livingOther⟩,.lac⟩,rfl⟩⟩
  intro q
  simp [scope,body,and_assoc]
  intros
  exact final_iff _ _


/-- Lexical classification distinct from the purpose of the statement.
The latter supplies the kṣepa restriction on jaṭā, ghaṭā and kalā. -/
inductive Thing where
  | tinyCreature | ailment | other
  deriving DecidableEq

structure Listed where
  stem : String
  denoted : Thing

def sidhmaWords : List String :=
  ["sidhma","gaḍu","maṇi","nābhi","jīva","niṣpāva","pāṃsu","saktu","hanu","māṃsa",
   "paraśu","parṇa","udaka","prajñā","maṇḍa","pārśva","gaṇḍa","granthi","sakthi",
   "karṇa","sneha","śīta","śyāma","piṅga","pitta","śuṣka","pṛthu","mṛdu","mañju",
   "patra","caṭu","kapi","kaṇḍu","saṃjñā"]

def longI : List String := ["pārṣṇi","dhamani"]
def longU : List String := ["vāta","danta","bala","lalāṭa"]
def reproach : List String := ["jaṭā","ghaṭā","kalā"]

/-- The changed base is returned alongside lac. Matup always
receives the unchanged input. -/
def lacBase (w : String) : String :=
  if longI.contains w then B106.replaceA w "ī"
  else if longU.contains w then B106.replaceA w "ū"
  else w

def sidhma (s : Support) (x : Listed) : List (String × Affix) :=
  gate ((sidhmaWords ++ longI ++ longU).contains x.stem ||
    (reproach.contains x.stem && s.aspect == .disparagement) || x.denoted != .other)
    [(lacBase x.stem,.lac),(x.stem,.matup)]

def inUse [DecidableEq Y] (f : Support → X → List Y) (q : Claim X Y) : Bool :=
  offer (f q.support) q

def adjusted (w z : String) : Prop :=
  if w ∈ longI then z = w.dropRight 1 ++ "ī"
  else if w ∈ longU then z = w.dropRight 1 ++ "ū"
  else z = w

theorem lac_iff (w z : String) : z = lacBase w ↔ adjusted w z := by
  by_cases i : w ∈ longI <;> by_cases u : w ∈ longU <;>
    simp [lacBase,adjusted,i,u,B106.replaceA]

def sidhmaClass (s : Support) (x : Listed) : Prop :=
  x.stem ∈ sidhmaWords ∨ x.stem ∈ longI ∨ x.stem ∈ longU ∨
  (x.stem ∈ reproach ∧ s.aspect = .disparagement) ∨
  x.denoted = .tinyCreature ∨ x.denoted = .ailment

-- coverage: 5.2.97 | exactSidhma | Sidhmādi admits lac with the specified base changes and matup on the unaltered base
-- reading: 5.2.97 | exactSidhma | Kāśikā with all Puṣpā entries and gaṇa instructions, including the two productive classes, lengthening, ū substitution and kṣepa | Common support, lexical stem, small creature or ailment denotation and disparagement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactSidhma : RuleExact "5.2.97" (inUse sidhma)
    (fun q => Appropriate q.support ∧ sidhmaClass q.support q.base ∧
      ((adjusted q.base.stem q.proposed.1 ∧ q.proposed.2 = .lac) ∨
       q.proposed = (q.base.stem,.matup))) := by
  refine ⟨?_,⟨⟨owner,⟨"danta",.other⟩,"dantū",.lac⟩,rfl⟩,
    ⟨⟨owner,⟨"danta",.other⟩,"danta",.lac⟩,rfl⟩⟩
  rintro ⟨s,⟨w,k⟩,z,a⟩
  cases k <;> simp [inUse,sidhma,sidhmaClass,← lac_iff,or_assoc]

structure Vatsa where
  stem : String
  meaning : B106.Reading

def nonliteral (x : Vatsa) : List Affix :=
  let gloss := match x.meaning with
    | .affection => some "vatsa"
    | .strength => some "aṃsa"
    | _ => none
  gate (gloss == some x.stem) [.lac]

-- coverage: 5.2.98 | exactAffection | Vatsa in the affection sense and aṃsa in the strength sense require lac alone
-- reading: 5.2.98 | exactAffection | Kāśikā on obligatory lexical readings, separating literal calves and shoulders and excluding matup in these meanings | Possessive support, base identity and its contextual sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactAffection : RuleExact "5.2.98" (offer nonliteral)
    (scope fun x y => ((x.stem = "vatsa" ∧ x.meaning = .affection) ∨
      (x.stem = "aṃsa" ∧ x.meaning = .strength)) ∧ y = .lac) := by
  refine ⟨?_,⟨⟨owner,⟨"vatsa",.affection⟩,.lac⟩,rfl⟩,
    ⟨⟨owner,⟨"aṃsa",.strength⟩,.matup⟩,rfl⟩⟩
  intro q
  cases e : q.base.meaning <;> simp [scope,nonliteral,e]
  all_goals intros; exact eq_comm

def foam (w : String) : List Affix := gate (w == "phena") [.ilac,.lac,.matup]

-- coverage: 5.2.99 | exactFoam | Phena admits ilac, lac and matup
-- reading: 5.2.99 | exactFoam | Kāśikā, ca adds lac and the carried anyatarasyām includes matup | Possessive support and canonical lexical identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactFoam : RuleExact "5.2.99" (offer foam)
    (scope fun w y => w = "phena" ∧ (y = .ilac ∨ y = .lac ∨ y = .matup)) := by
  refine ⟨?_,⟨⟨owner,"phena",.lac⟩,rfl⟩,⟨⟨owner,"phena",.ini⟩,rfl⟩⟩
  intro q
  simp [scope,foam]


/-! ### Paired suffixes and cumulative choices

B107.Operation distinguishes ṇa (nna), aṇ (an), ṭhan (than) and
ṭhañ (thanj). We ask about the new prescriptions in the pinned text.
In particular the Puṣpā reading includes vṛtti at 5.2.101, treated
as a separate vārttika by Bālamanoramā 1883. That text numbers this
rule 5.2.100. Its three-base wording identifies pinned 5.2.101.
The jyotsnā supplement to
5.2.103 is also a separate source of aṇ.
-/

open B107 (Operation)

def three (w : String) : List Operation :=
  gate (decide (.nna ∈ B107.groups w)) [.nna,.matup]

-- coverage: 5.2.101 | exactThree | Prajñā, śraddhā and arcā license ṇa alongside matup in this provision
-- reading: 5.2.101 | exactThree | Pinned three-base wording as in Bālamanoramā 1883 (there 5.2.100), which treats vṛtti separately, before combining with other gaṇa prescriptions | Possessive support and canonical lexical identity | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.101.htm
-- connects: Panini.Batch.B106 | Panini.Batch.B107 | exactThree | The positive possession test gates the ṇa projection of the overlapping lexical groups
theorem exactThree : RuleExact "5.2.101" (offer three)
    (scope fun w y => (w = "prajñā" ∨ w = "śraddhā" ∨ w = "arcā") ∧
      (y = .nna ∨ y = .matup)) := by
  refine ⟨?_,⟨⟨owner,"prajñā",.nna⟩,rfl⟩,⟨⟨owner,"vṛtti",.nna⟩,rfl⟩⟩
  intro q
  simp [scope,three,B107.retroflex_iff]

theorem withMatup_iff (xs : List Operation) (y : Operation) :
    y ∈ B107.withMatup xs ↔ y ∈ xs ∨ (xs ≠ [] ∧ y = .matup) := by
  cases xs <;> simp [B107.withMatup,or_assoc]

/-- Only tapas and sahasra supply the two antecedents in 5.2.103.
The shared aṇ can be added without dropping either paired affix. -/
def pairMenu (extra : Bool) (w : String) : List Operation :=
  let both := B107.withMatup (B107.paired w)
  if extra && !both.isEmpty then .an :: both else both

def pairSpec (extra : Bool) (w : String) (y : Operation) : Prop :=
  (w = "tapas" ∧ (y = .vini ∨ y = .matup ∨ (extra ∧ y = .an))) ∨
  (w = "sahasra" ∧ (y = .ini ∨ y = .matup ∨ (extra ∧ y = .an)))

theorem pair_iff (s : Bool) (q : Claim String Operation) :
    offer (pairMenu s) q = true ↔ scope (pairSpec s) q := by
  by_cases ht : q.base = "tapas"
  · cases s <;> simp [scope,pairSpec,pairMenu,ht,B107.paired,B107.offer,
      B107.withMatup,or_assoc,or_left_comm,or_comm]
  · by_cases hs : q.base = "sahasra" <;> cases s <;>
      simp [scope,pairSpec,pairMenu,ht,hs,B107.paired,B107.offer,B107.withMatup,
        or_assoc,or_left_comm,or_comm]

-- coverage: 5.2.102 | exactOrdered | Pair tapas with vini and sahasra with ini while retaining matup and excluding ṭhan
-- reading: 5.2.102 | exactOrdered | Kāśikā, ordering relates the bases and suffixes but does not distribute the two possible relation cases, prior to 5.2.103 | Possessive support and canonical lexical identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactOrdered : RuleExact "5.2.102" (offer (pairMenu false)) (scope (pairSpec false)) := by
  exact ⟨pair_iff _,⟨⟨owner,"tapas",.vini⟩,rfl⟩,⟨⟨owner,"sahasra",.than⟩,rfl⟩⟩

-- coverage: 5.2.103 | exactBoth | Add aṇ to both tapas and sahasra while preserving the paired options and matup
-- reading: 5.2.103 | exactBoth | Kāśikā on ca in the two-base sūtra, with the distinct jyotsnā supplement outside this prescription | Possessive support and canonical lexical identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactBoth : RuleExact "5.2.103" (offer (pairMenu true)) (scope (pairSpec true)) := by
  exact ⟨pair_iff _,⟨⟨place,"sahasra",.an⟩,rfl⟩,⟨⟨owner,"sahasra",.vini⟩,rfl⟩⟩

structure Mineral where
  stem : String
  region : Bool

inductive MineralPlan where
  | overt (a : Operation)
  | suppressed (a : Operation)
  deriving DecidableEq

/-- In the place sense there is no distinguishing criterion for
which of the available suffixes undergoes lup. Preserve its identity
on each suppressed route. -/
def minerals (region : Bool) (x : Mineral) : List MineralPlan :=
  let ops := if x.region then [Operation.an,.ilac,.matup] else [.an,.matup]
  gate (region == x.region && ["sikatā","śarkarā"].contains x.stem)
    (ops.map .overt ++ if x.region then ops.map .suppressed else [])

def mineralSpec (r : Bool) (x : Mineral) (y : MineralPlan) : Prop :=
  x.region = r ∧ (x.stem = "sikatā" ∨ x.stem = "śarkarā") ∧
    if r then ∃ a, (a = Operation.an ∨ a = .ilac ∨ a = .matup) ∧
      (y = .overt a ∨ y = .suppressed a)
    else y = .overt .an ∨ y = .overt .matup

theorem mineral_iff (r : Bool) (q : Claim Mineral MineralPlan) :
    offer (minerals r) q = true ↔ scope (mineralSpec r) q := by
  have expand (y : MineralPlan) :
      (∃ a, (a = Operation.an ∨ a = .ilac ∨ a = .matup) ∧
        (y = .overt a ∨ y = .suppressed a)) ↔
      y ∈ [Operation.an,.ilac,.matup].map MineralPlan.overt ++
        [Operation.an,.ilac,.matup].map MineralPlan.suppressed := by
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨a,ha,(e|e)⟩
      · exact Or.inl ⟨a,ha,e.symm⟩
      · exact Or.inr ⟨a,ha,e.symm⟩
    · rintro (⟨a,ha,e⟩|⟨a,ha,e⟩)
      · exact ⟨a,ha,Or.inl e.symm⟩
      · exact ⟨a,ha,Or.inr e.symm⟩
  cases r <;> cases e : q.base.region <;>
    simp only [offer_iff,minerals,gate_iff,scope,mineralSpec,expand,e] <;> simp

-- coverage: 5.2.104 | exactMineral | From sikatā or śarkarā outside the region sense carry aṇ and retain matup
-- reading: 5.2.104 | exactMineral | Kāśikā distinguishes non-regional examples before the extension for a region | Possessive support, lexical identity and whether the referent is a region | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactMineral : RuleExact "5.2.104" (offer (minerals false)) (scope (mineralSpec false)) := by
  exact ⟨mineral_iff _,⟨⟨owner,⟨"sikatā",false⟩,.overt .an⟩,rfl⟩,
    ⟨⟨place,⟨"śarkarā",false⟩,.suppressed .an⟩,rfl⟩⟩

-- coverage: 5.2.105 | exactRegion | In the region sense sikatā and śarkarā have aṇ, ilac and matup and lup of any one of them
-- reading: 5.2.105 | exactRegion | Kāśikā leaves the underlying suffix of lup undistinguished, with the three overt options preserved | Possessive support, lexical identity and region denotation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactRegion : RuleExact "5.2.105" (offer (minerals true)) (scope (mineralSpec true)) := by
  exact ⟨mineral_iff _,⟨⟨place,⟨"sikatā",true⟩,.suppressed .ilac⟩,rfl⟩,
    ⟨⟨place,⟨"śarkarā",true⟩,.suppressed .ini⟩,rfl⟩⟩


/-! ### Explicit suffixes and lexical designations -/

structure Tooth where
  base : String
  protruding : Bool

def teeth (x : Tooth) : List Operation :=
  gate x.protruding (B107.withMatup (B107.conditioned x.base .protruding))

-- coverage: 5.2.106 | exactTeeth | The protruding tooth reading of danta licenses urac alongside carried matup
-- reading: 5.2.106 | exactTeeth | Kāśikā takes unnata to qualify the base, before separate name formation | Possessive support, base and condition of the teeth | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactTeeth : RuleExact "5.2.106" (offer teeth)
    (scope fun x y => x.protruding ∧ x.base = "danta" ∧ (y = .urac ∨ y = .matup)) := by
  refine ⟨?_,⟨⟨owner,⟨"danta",true⟩,.urac⟩,rfl⟩,
    ⟨⟨owner,⟨"danta",false⟩,.urac⟩,rfl⟩⟩
  intro q
  by_cases h : q.base.base = "danta" <;>
    simp [scope,teeth,B107.conditioned,B107.offer,h,B107.withMatup]

structure Naming where
  stem : String
  designation : Bool

/-- The dyu citation uses the variant in u. The lexicalized readings
do not express their sense with free matup. -/
def fixedMa (x : Naming) : List Operation :=
  gate x.designation ((B107.lexical x.stem).filter (· == .ma))

-- coverage: 5.2.108 | exactMa | Dyu and dru require ma in their lexicalized possessive meanings
-- reading: 5.2.108 | exactMa | Kāśikā on rūḍhi with no matup alternant, using the dyu form in the sūtra | Possessive support, canonical base and conventional rather than literal interpretation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactMa : RuleExact "5.2.108" (offer fixedMa)
    (scope fun x y => x.designation ∧ (x.stem = "dyu" ∨ x.stem = "dru") ∧ y = .ma) := by
  refine ⟨?_,⟨⟨owner,⟨"dru",true⟩,.ma⟩,rfl⟩,⟨⟨owner,⟨"dyu",true⟩,.matup⟩,rfl⟩⟩
  intro q
  by_cases h : q.proposed = .ma <;> simp [scope,fixedMa,h,B107.lexical,B107.mem_offer,and_assoc]

def hair (w : String) : List Operation :=
  B107.offer w ["keśa"] [.va,.ini,.than,.matup]

-- coverage: 5.2.109 | exactHair | Keśa has exactly va, ini, ṭhan and matup in the four-way prescription
-- reading: 5.2.109 | exactHair | Kāśikā distinguishes the repeated anyatarasyām restoring ini and ṭhan from the earlier inclusion of matup | Possessive support and lexical identity for the named base, independent supplements separate | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactHair : RuleExact "5.2.109" (offer hair)
    (scope fun w y => w = "keśa" ∧ (y = .va ∨ y = .ini ∨ y = .than ∨ y = .matup)) := by
  refine ⟨?_,⟨⟨abundant,"keśa",.than⟩,rfl⟩,⟨⟨abundant,"keśa",.thanj⟩,rfl⟩⟩
  intro q
  simp [scope,hair,B107.mem_offer]

def nameVa (x : Naming) : List Operation :=
  gate x.designation
    ((B107.conditioned x.stem .designation).filter (· == .va) ++ B107.offer x.stem ["gāṇḍi"] [.va])

-- coverage: 5.2.110 | exactBow | In a conventional designation gāṇḍī, gāṇḍi and ajaga take va
-- reading: 5.2.110 | exactBow | Kāśikā includes both vowel lengths under the same sandhi, with Bālamanoramā excluding optional matup for lexicalized names | Possessive support, underlying lexical identity and conventional designation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.110.htm
theorem exactBow : RuleExact "5.2.110" (offer nameVa)
    (scope fun x y => x.designation ∧
      (x.stem = "gāṇḍī" ∨ x.stem = "ajaga" ∨ x.stem = "gāṇḍi") ∧ y = .va) := by
  refine ⟨?_,⟨⟨owner,⟨"gāṇḍi",true⟩,.va⟩,rfl⟩,
    ⟨⟨owner,⟨"gāṇḍī",false⟩,.va⟩,rfl⟩⟩
  intro q
  by_cases h : q.proposed = .va <;>
    simp [scope,nameVa,h,B107.conditioned,B107.mem_offer,or_assoc,and_assoc]

def ira (w : String) : List Operation :=
  B107.offer w ["kāṇḍa"] [.iran,.matup] ++ B107.offer w ["aṇḍa"] [.irac,.matup]

-- coverage: 5.2.111 | exactIra | Pair kāṇḍa and aṇḍa with īran and īrac respectively alongside matup
-- reading: 5.2.111 | exactIra | Kāśikā on ordered correspondence with distinct markers despite visible īra in both derivatives | Possessive support and canonical lexical identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactIra : RuleExact "5.2.111" (offer ira)
    (scope fun w y => (w = "kāṇḍa" ∧ (y = .iran ∨ y = .matup)) ∨
      (w = "aṇḍa" ∧ (y = .irac ∨ y = .matup))) := by
  refine ⟨?_,⟨⟨owner,"kāṇḍa",.iran⟩,rfl⟩,⟨⟨owner,"aṇḍa",.iran⟩,rfl⟩⟩
  intro q
  simp [scope,ira,B107.mem_offer]

def nameVala (x : Naming) : List Operation :=
  gate x.designation ((B107.conditioned x.stem .designation).filter (· == .valac))

-- coverage: 5.2.113 | exactNamedVala | Conventional designations from danta and śikhā take valac
-- reading: 5.2.113 | exactNamedVala | Kāśikā on the continued valac in saṃjñā, including names of both animate and inanimate things | Possessive support, base identity and conventional designation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactNamedVala : RuleExact "5.2.113" (offer nameVala)
    (scope fun x y => x.designation ∧ (x.stem = "danta" ∨ x.stem = "śikhā") ∧
      y = .valac) := by
  refine ⟨?_,⟨⟨owner,⟨"śikhā",true⟩,.valac⟩,rfl⟩,
    ⟨⟨owner,⟨"danta",false⟩,.valac⟩,rfl⟩⟩
  intro q
  by_cases h : q.proposed = .valac <;>
    simp [scope,nameVala,h,B107.conditioned,B107.mem_offer,and_assoc]


/-- The first two forms are returned as a-stems before the separate
feminine operation. This keeps tamisra available e.g. with neuter
nabhas. The indicated designation on jyotis is moonlight. The other
six results are the lexical stems, two of them with as added to ūrj. -/
def prescribed (x : Naming) : List String :=
  gate x.designation
    (gate (x.stem == "jyotis") ["jyots" ++ "na"] ++
     gate (x.stem == "tamas") ["tamis" ++ "ra"] ++
     gate (x.stem == "śṛṅga") ["śṛṅg" ++ "iṇa"] ++
     B107.exceptional x.stem .designation)

theorem olderForms (s w : String) :
    w ∈ B107.exceptional s .designation ↔
      (s = "ūrj" ∧ (w = "ūrjasvin" ∨ w = "ūrjasvala")) ∨
      (s = "go" ∧ w = "gomin") ∨ (s = "mala" ∧ (w = "malina" ∨ w = "malīmasa")) := by
  by_cases u : s = "ūrj"
  · simp [u, B107.fixedForms.1]
  by_cases g : s = "go"
  · simp [g,B107.fixedForms.2.1]
  by_cases m : s = "mala"
  · simp [m,B107.fixedForms.2.2.1]
  simp [B107.exceptional,u,g,m]

-- coverage: 5.2.114 | exactStipulated | All eight stipulated possessive stems from jyotis through mala, with the shared ūrj augment and both pairs of alternatives
-- reading: 5.2.114 | exactStipulated | Kāśikā on conventional names with femininity nonessential, outputs before separate feminine marking | Possessive support and canonical lexeme in its conventional naming use, including the moonlight sense for jyotis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactStipulated : RuleExact "5.2.114" (offer prescribed)
    (scope fun x y => x.designation ∧
      ((x.stem = "jyotis" ∧ y = "jyotsna") ∨ (x.stem = "tamas" ∧ y = "tamisra") ∨
       (x.stem = "śṛṅga" ∧ y = "śṛṅgiṇa") ∨
       (x.stem = "ūrj" ∧ (y = "ūrjasvin" ∨ y = "ūrjasvala")) ∨
       (x.stem = "go" ∧ y = "gomin") ∨
       (x.stem = "mala" ∧ (y = "malina" ∨ y = "malīmasa")))) := by
  refine ⟨?_,⟨⟨owner,⟨"ūrj",true⟩,"ūrjasvin"⟩,rfl⟩,
    ⟨⟨owner,⟨"ūrj",true⟩,"ūrjvin"⟩,rfl⟩⟩
  intro q
  simp [scope,prescribed,olderForms,or_assoc]

structure Belly where
  stem : String
  riceKind : Bool
  ownLimb : Bool
  enlarged : Bool

/-- Vrīhi as a meaning in tundādi includes śāli and other rice
names, following the explanation at 5.2.116. -/
def belly (x : Belly) : List Operation :=
  let names := ["tunda","udara","picaṇḍa","ghaṭa","yava","vrīhi"]
  gate (names.contains x.stem || x.riceKind || (x.ownLimb && x.enlarged))
    [.ilac,.ini,.than,.matup]

-- coverage: 5.2.117 | exactBelly | Tundādi and enlarged body parts admit ilac, ini, ṭhan and matup
-- reading: 5.2.117 | exactBelly | Kāśikā on ca with the semantic extension of vrīhi from 5.2.116 and the svāṅga condition | Possessive support, stem, rice-kind meaning and enlarged or ordinary body part | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactBelly : RuleExact "5.2.117" (offer belly)
    (scope fun x y =>
      (x.stem = "tunda" ∨ x.stem = "udara" ∨ x.stem = "picaṇḍa" ∨
       x.stem = "ghaṭa" ∨ x.stem = "yava" ∨ x.stem = "vrīhi" ∨ x.riceKind ∨
       (x.ownLimb ∧ x.enlarged)) ∧
      (y = .ilac ∨ y = .ini ∨ y = .than ∨ y = .matup)) := by
  refine ⟨?_,⟨⟨owner,⟨"śāli",true,false,false⟩,.ilac⟩,rfl⟩,
    ⟨⟨owner,⟨"karṇa",false,true,false⟩,.ilac⟩,rfl⟩⟩
  intro q
  simp [scope,belly,or_assoc]

/-- A member can itself be complex. The second field retains its
final segment as presented for suffixation, after any samāsānta.
Instances with a different outer arity can also be queried. -/
def initial (parts : List String) : List Operation :=
  match parts with
  | [x,y] => gate (["eka","go"].contains x) (B107.compound [x,y])
  | _ => []

-- coverage: 5.2.118 | exactInitial | A short-a base with eka or go as first member requires ṭhañ alone
-- reading: 5.2.118 | exactInitial | Kāśikā retains at and uses nityam to block matup as well as the two general alternatives | Possessive support and outer members with final form after compound-final operations | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactInitial : RuleExact "5.2.118" (offer initial)
    (scope fun xs y => (∃ w z p, xs = [w,z] ∧ (w = "eka" ∨ w = "go") ∧
      z.toList = p ++ ['a']) ∧ y = .thanj) := by
  refine ⟨?_,⟨⟨owner,["eka","śata"],.thanj⟩,rfl⟩,
    ⟨⟨owner,["eka","viṃśati"],.thanj⟩,rfl⟩⟩
  rintro ⟨s,xs,y⟩
  cases xs with
  | nil => simp [scope,initial]
  | cons w xs =>
    cases xs with
    | nil => simp [scope,initial]
    | cons z xs =>
      cases xs with
      | cons => simp [scope,initial]
      | nil =>
        by_cases h : w ∈ ["eka","go"]
        · rw [offer_iff]
          simp only [initial,gate_iff,List.contains_iff_mem,h,true_and,
            (B107.obligatoryCompound w z h).1]
          simp at h
          simp [scope,h,and_assoc,List.getLast?_eq_some_iff]
        · simp at h
          simp [scope,initial,h]

def coins (xs : List String) : List Operation :=
  gate (xs.head? == some "niṣka") (B107.compound xs)

-- coverage: 5.2.119 | exactCoins | Ṭhañ extends to niṣkaśata and niṣkasahasra, excluding a further prior member
-- reading: 5.2.119 | exactCoins | Kāśikā on niṣka immediately preceding the final numeral with suvarṇaniṣkaśata expressly excluded | Possessive support and lexical outer members | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactCoins : RuleExact "5.2.119" (offer coins)
    (scope fun xs y => (xs = ["niṣka","śata"] ∨ xs = ["niṣka","sahasra"]) ∧
      y = .thanj) := by
  refine ⟨?_,⟨⟨owner,["niṣka","sahasra"],.thanj⟩,rfl⟩,
    ⟨⟨owner,["suvarṇa","niṣka","śata"],.thanj⟩,rfl⟩⟩
  rintro ⟨s,xs,y⟩
  cases xs with
  | nil => simp [scope,coins]
  | cons w xs =>
    cases xs with
    | nil => simp [scope,coins,B107.compound]
    | cons z xs =>
      cases xs with
      | cons => simp [scope,coins,B107.compound]
      | nil =>
        by_cases hw : w = "niṣka"
        · by_cases h : z = "śata" ∨ z = "sahasra" <;> simp [scope,coins,B107.compound,hw,h]
        · simp [scope,coins,hw]

end Panini.Certified.Possession
