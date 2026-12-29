import Panini.RuleExact
import Panini.Certified.Associations
import Panini.Batch.B078
import Panini.Certified.OriginSense

/-!
# Texts, places and residual relations in 4.2

The source is the Kāśikāvṛtti in the Puṣpā transcription
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/ .
The numbering is the pinned recitation's. Additional sources are cited by
section. Independent supplements are separate unless expressly included.
Each question asks what a particular provision contributes in the branch
of 4.1.82 that actually makes a derivative. A meaning instruction gives
the default aṇ proposal of 4.1.83, subject to special rules. The special
provisions make their individual proposals, including competing choices
within a rule. A prohibition cancels the specified earlier proposal.
Ordering distinct rules, it removal, grading and inflection are separate.

Stems are sense-disambiguated lexical citations in SLP1, one character per
sound. Suffix names retain indicatory letters and are written in IAST.
The nominal support in the grammatical paraphrase has an actual case and
number ending. Its dependency on the intended head, the case analysis and
the first-position test use the same representation as the earlier 4.2
derivatives. All semantic features describe that pair in the intended
reading. One can query separate analyses of the same phrase.
-/

namespace Panini.Certified.Schools

open Associations (Frame Setting linked Related linked_iff)
open Batch.B078 (vowels)

inductive Act where
  | add (suffix : String)
  | luk (underlying : String)
  | lup (underlying : String)
  | bar (earlier : Nat) (suffix : String)
  | kuk (augmented : String) (suffix : String)
  | alter (base : String) (suffix : String)
  | defer
  deriving DecidableEq

/-- The token and base are part of the result, even for silent affixes.
A bar identifies the preceding rule in this pāda as well as the suffix. -/
structure Question (α : Type) where
  frame : Frame
  facts : α
  result : Nat × String × Act

variable {α : Type}

abbrev Menu (α : Type) := String → α → List Act
abbrev Selection (α : Type) := String → α → List String

def derive (s : Setting α) (p : Menu α) (f : Frame) (a : α) : List (Nat × String × Act) :=
  if linked f (s.row a) && s.test a then
    (p f.source.stem a).map fun y => (f.source.token,f.source.stem,y)
  else []

def run (s : Setting α) (p : Menu α) (q : Question α) :=
  (derive s p q.frame q.facts).contains q.result

def Law (s : Setting α) (l : String → α → Act → Prop) (q : Question α) :=
  Related q.frame (s.row q.facts) ∧ s.meaning q.facts ∧
    q.result.1 = q.frame.source.token ∧ q.result.2.1 = q.frame.source.stem ∧
    l q.frame.source.stem q.facts q.result.2.2

private theorem menuIff (s : Setting α) (p : Menu α) (l : String → α → Act → Prop)
    (h : ∀ k a y, y ∈ p k a ↔ l k a y) :
    ∀ q, run s p q = true ↔ Law s l q := by
  rintro ⟨f,a,i,b,y⟩
  simp [run,derive,Law,s.check,linked_iff,h,and_assoc,
    eq_comm (a := f.source.token),eq_comm (a := f.source.stem)]
  intro _ _
  constructor
  · rintro ⟨_,h₁,h₂,h₃,rfl⟩
    exact ⟨h₂,h₃,h₁⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨_,h₃,h₁,h₂,rfl⟩

def propose (s : Setting α) (p : Selection α) :=
  run s (fun k a => (p k a).map Act.add)

def Accepts (s : Setting α) (l : String → α → String → Prop) :=
  Law s (fun k a y => ∃ t, y = .add t ∧ l k a t)

private theorem selectionIff (s : Setting α) (p : Selection α) (l : String → α → String → Prop)
    (h : ∀ k a t, t ∈ p k a ↔ l k a t) :
    ∀ q, propose s p q = true ↔ Accepts s l q := by
  apply menuIff
  intro k a y
  simp only [List.mem_map,h,eq_comm (a := y),and_comm]

def pick (test : Bool) (ts : List String) := if test then ts else []

@[simp] theorem pick_iff (b : Bool) (ts : List String) (t : String) :
    t ∈ pick b ts ↔ b = true ∧ t ∈ ts := by
  cases b <;> simp [pick]

private def trial (k : String) (i : Fin 21) (a : α) (y : Act) : Question α :=
  ⟨⟨⟨1,k,.sup i⟩,2,[1,2],[(1,2)]⟩,a,(1,k,y)⟩

/-- Upadhā is the penultimate **sound** of the given stem. -/
def penult (s : String) (x : Char) : Bool :=
  (s.toList.reverse[1]?) == some x

def Penultimate (s : String) (x : Char) :=
  ∃ p z, s.toList = p ++ [x,z]

theorem penult_iff (s : String) (x : Char) : penult s x = true ↔ Penultimate s x := by
  simp only [penult,beq_iff_eq,Penultimate]
  constructor
  · intro h
    match e : s.toList.reverse with
    | [] | [_] => rw [e] at h; simp at h
    | z :: y :: ys =>
      rw [e] at h
      simp at h
      subst y
      exact ⟨ys.reverse,z,by simpa using congrArg List.reverse e⟩
  · rintro ⟨p,z,e⟩
    rw [e]
    simp

/-! ## Opening metres, participants and action nouns

The relation is the intended one (iti). In 55 the cited metre must be
first, including in a pragātha with more than one metre. In 58 the primary
derivative includes its gati or kāraka dependents. The construction is
feminine and can describe a date as well as a game. See also
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.58.htm .
The independent neuter svārtha supplement to 55 is separate.
-/

inductive Role where
  | metre (position : Nat) | wording (position : Nat)
  | stake | fighter | observer | weapon | ornament | action | other
  deriving DecidableEq

inductive Subject where
  | pragatha | battle | game | other
  deriving DecidableEq

inductive Link where
  | belongsTo | occursIn | other
  deriving DecidableEq

structure Occasion where
  role : Role
  head : Subject
  link : Link
  feminine : Bool := false
  primarySuffix : Option String := none

private def firstCase (α : Type) : Setting α where
  row _ := 0
  test _ := true
  meaning _ := True
  check _ := by simp

def opening : Selection Occasion := fun _ a =>
  pick (a.role == .metre 0 && a.head == .pragatha && a.link == .belongsTo) ["aṇ"]

private def chant : Occasion := ⟨.metre 0,.pragatha,.belongsTo,false,none⟩

-- coverage: 4.2.55 | exactOpening | Propose aṇ for a pragātha from the nominative metre at its very beginning.
-- reading: 4.2.55 | exactOpening | Kāśikā on the opening metre and the genitive sense of the derivative | Indexed role, head genre, relation and linked nominal source | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactOpening : RuleExact "4.2.55" (propose (firstCase _) opening)
    (Accepts (firstCase _) fun _ a t =>
      a.head = .pragatha ∧ a.link = .belongsTo ∧ a.role = .metre 0 ∧ t = "aṇ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "paNkti" 0 chant (.add "aṇ"),by decide⟩,
    ⟨trial "anuzwuB" 0 {chant with role := .metre 1} (.add "aṇ"),by decide⟩⟩
  intros
  simp [opening,and_assoc,and_left_comm,and_comm]

def combat : Selection Occasion := fun _ a =>
  pick (a.link == .belongsTo && a.head == .battle && [Role.stake,.fighter].contains a.role) ["aṇ"]

private def war : Occasion := ⟨.stake,.battle,.belongsTo,false,none⟩

-- coverage: 4.2.56 | exactCombat | Propose aṇ for a battle from a nominative objective or participant fighting in it.
-- reading: 4.2.56 | exactCombat | Kāśikā carries the nominative and genitive relation while replacing both object conditions | Battle, role of the linked source, nominal case and relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactCombat : RuleExact "4.2.56" (propose (firstCase _) combat)
    (Accepts (firstCase _) fun _ a t => a.link = .belongsTo ∧ a.head = .battle ∧
      (a.role = .stake ∨ a.role = .fighter) ∧ t = "aṇ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "BadrA" 0 war (.add "aṇ"),by decide⟩,
    ⟨trial "suBadrA" 0 {war with role := .observer} (.add "aṇ"),by decide⟩⟩
  intros
  simp [combat,and_assoc]

def sport : Selection Occasion := fun _ a =>
  pick (a.link == .occursIn && a.feminine && a.head == .game && a.role == .weapon) ["ṇa"]

private def striking : Occasion := ⟨.weapon,.game,.occursIn,true,none⟩

-- coverage: 4.2.57 | exactSport | A nominative striking implement in a game gives ṇa in the feminine locative sense.
-- reading: 4.2.57 | exactSport | Kāśikā requires praharaṇa and krīḍā together | Intended role, feminine head and locative relation with linked nominative | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactSport : RuleExact "4.2.57" (propose (firstCase _) sport)
    (Accepts (firstCase _) fun _ a t =>
      a.role = .weapon ∧ a.head = .game ∧ a.feminine = true ∧ a.link = .occursIn ∧ t = "ṇa") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "daRqa" 0 striking (.add "ṇa"),by decide⟩,
    ⟨trial "mAlA" 0 {striking with role := .ornament} (.add "ṇa"),by decide⟩⟩
  intros
  simp [sport,and_assoc,and_left_comm,and_comm]

def action : Selection Occasion := fun _ a =>
  pick (a.link == .occursIn && a.feminine && a.primarySuffix == some "ghañ" &&
    a.role == .action) ["ña"]

private def falling : Occasion := ⟨.action,.other,.occursIn,true,some "ghañ"⟩

-- coverage: 4.2.58 | exactAction | Ña from a nominative action noun in ghañ in the feminine locative construction, even outside play.
-- reading: 4.2.58 | exactAction | Kāśikā includes gati and kāraka dependents in the primary derivative and drops the game restriction | Linked case, primary suffix history, denotation and feminine locative sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactAction : RuleExact "4.2.58" (propose (firstCase _) action)
    (Accepts (firstCase _) fun _ a t => a.link = .occursIn ∧ a.feminine = true ∧
      a.role = .action ∧ a.primarySuffix = some "ghañ" ∧ t = "ña") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "daRqapAta" 0 falling (.add "ña"),by decide⟩,
    ⟨trial "Syenapatana" 0 {falling with primarySuffix := some "lyuṭ"} (.add "ña"),by decide⟩⟩
  intros
  simp [action,and_assoc,and_left_comm,and_comm]

/-! ## Study and knowledge

The two verbs license derivatives separately. For the two deletion
instructions, the actual pending affix supplied by the preceding study
rules is retained as the argument of luk. Prokta describes the last
derivational layer, so merely containing a prokta derivative is
insufficient. Nyāsa takes varṣāśarada as the compound with the collective
ending and requires a numeral as the basis of the suffix in 65.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.63.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.65.htm
-/

inductive Study where
  | reads | knows | other
  deriving DecidableEq

inductive Genre where
  | sutra | text | other
  deriving DecidableEq

inductive Formation where
  | taughtBy (teacher : String)
  | fromNumber (numberWord : String) (suffix : String)
  | other
  deriving DecidableEq

structure Lesson where
  relation : Study
  genre : Genre := .text
  origin : Formation := .other
  pending : Option String := none

def school : Setting Lesson where
  row _ := 1
  test a := a.relation != .other
  meaning a := a.relation = .reads ∨ a.relation = .knows
  check a := by cases h : a.relation <;> simp [h]

private def student : Lesson := {relation := .reads}

-- coverage: 4.2.59 | exactStudy | Each of study and knowledge licenses ordinary aṇ on a linked accusative object.
-- reading: 4.2.59 | exactStudy | Kāśikā reads the repeated tad as two independent licenses without a restriction to Vedic texts | Relation of the intended derivative to its object, dependency and actual ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactStudy : RuleExact "4.2.59" (propose school (fun _ _ => ["aṇ"]))
    (Accepts school fun _ _ t => t = "aṇ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "vyAkaraRa" 3 student (.add "aṇ"),by decide⟩,
    ⟨trial "vyAkaraRa" 0 student (.add "aṇ"),by decide⟩⟩
  intros
  simp

def krama : Selection Lesson := fun k _ =>
  pick (["krama","pada","SikzA","mImAMsA","sAman"].contains k) ["vun"]

-- coverage: 4.2.61 | exactKrama | Vun in either accusative construction for krama, pada, śikṣā, mīmāṃsā or sāman.
-- reading: 4.2.61 | exactKrama | Kāśikā list of five kramādi entries | Lexical citation, study or knowledge relation and linked case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactKrama : RuleExact "4.2.61" (propose school krama)
    (Accepts school fun k _ t => (k = "krama" ∨ k = "pada" ∨ k = "SikzA" ∨
      k = "mImAMsA" ∨ k = "sAman") ∧ t = "vun") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "sAman" 3 student (.add "vun"),by decide⟩,
    ⟨trial "pada" 3 student (.add "vuñ"),by decide⟩⟩
  intros
  simp [krama]

def ancillary : Selection Lesson := fun k _ => pick (k == "anubrAhmaRa") ["ini"]

-- coverage: 4.2.62 | exactAncillary | Ini on anubrāhmaṇa for the student or knower, preserving the accusative support.
-- reading: 4.2.62 | exactAncillary | Kāśikā takes the title of the analogous work as a single word | Lexical citation, linked case and relation to the work | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactAncillary : RuleExact "4.2.62" (propose school ancillary)
    (Accepts school fun k _ t => k = "anubrAhmaRa" ∧ t = "ini") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "anubrAhmaRa" 3 student (.add "ini"),by decide⟩,
    ⟨trial "brAhmaRa" 3 student (.add "ini"),by decide⟩⟩
  intros
  simp [ancillary]

def seasonal : Selection Lesson := fun k a =>
  pick (a.genre != .other && ["vasanta","varzASarada","hemanta","SiSira","praTama",
    "guRa","carama","anuguRa","aparvan","aTarvan"].contains k) ["ṭhak"]

-- coverage: 4.2.63 | exactSeasonal | Ṭhak for the ten vasantādi text names on either reading of study or knowledge.
-- reading: 4.2.63 | exactSeasonal | Kāśikā and Nyāsa on collective varṣāśarada and texts associated with seasons | Linked object, citation and denotation of the title, including the collective compound | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactSeasonal : RuleExact "4.2.63" (propose school seasonal)
    (Accepts school fun k a t => a.genre ≠ .other ∧
      (k = "vasanta" ∨ k = "varzASarada" ∨ k = "hemanta" ∨ k = "SiSira" ∨
      k = "praTama" ∨ k = "guRa" ∨ k = "carama" ∨ k = "anuguRa" ∨
      k = "aparvan" ∨ k = "aTarvan") ∧ t = "ṭhak") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "vasanta" 3 student (.add "ṭhak"),by decide⟩,
    ⟨trial "vasanta" 3 {student with genre := .other} (.add "ṭhak"),by decide⟩⟩
  intros
  simp [seasonal,and_assoc]

def silent (b : Bool) (a : Lesson) :=
  if b then a.pending.toList.map Act.luk else []

theorem silent_iff (b : Bool) (a : Lesson) (y : Act) :
    y ∈ silent b a ↔ b ∧ ∃ t, a.pending = some t ∧ y = .luk t := by
  cases b <;> cases e : a.pending <;> simp [silent,e,eq_comm]

def taught : Menu Lesson := fun _ a =>
  silent (match a.origin with | .taughtBy _ => true | _ => false) a

private def grammar : Lesson :=
  {relation := .reads,genre := .sutra,origin := .taughtBy "pARini",pending := some "aṇ"}

-- coverage: 4.2.64 | exactTaught | Suppress the actual student or knower suffix by luk after a prokta derivative.
-- reading: 4.2.64 | exactTaught | Kāśikā specifies a final prokta suffix in the supporting base | Source case, last layer of the text title, study relation and pending affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactTaught : RuleExact "4.2.64" (run school taught)
    (Law school fun _ a y => (∃ teacher, a.origin = .taughtBy teacher) ∧
      ∃ t, a.pending = some t ∧ y = .luk t) := by
  refine ⟨menuIff _ _ _ ?_,⟨trial "pARinIya" 3 grammar (.luk "aṇ"),by decide⟩,
    ⟨trial "pARinIya" 3 grammar (.lup "aṇ"),by decide⟩⟩
  intro k a y
  cases e : a.origin <;> simp [taught,silent_iff,e]

def numbered : Menu Lesson := fun k a =>
  silent (penult k 'k' && a.genre == .sutra &&
    match a.origin with | .fromNumber .. => true | _ => false) a

private def eight : Lesson :=
  {relation := .knows,genre := .sutra,origin := .fromNumber "azwan" "kan",pending := some "aṇ"}

-- coverage: 4.2.65 | exactNumbered | Luk on the outer student or knower affix for a sūtra title derived from a numeral with penultimate k.
-- reading: 4.2.65 | exactNumbered | Kāśikā including the numeral qualification. The sūtra is the referent of the derived name | Title, genre, derivational history, pending affix and linked study construction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactNumbered : RuleExact "4.2.65" (run school numbered)
    (Law school fun k a y => Penultimate k 'k' ∧ a.genre = .sutra ∧
      (∃ n t, a.origin = .fromNumber n t) ∧ ∃ t, a.pending = some t ∧ y = .luk t) := by
  refine ⟨menuIff _ _ _ ?_,⟨trial "azwaka" 3 eight (.luk "aṇ"),by decide⟩,
    ⟨trial "catuzwaya" 3 {eight with origin := .fromNumber "catur" "tayap"} (.luk "aṇ"),by decide⟩⟩
  intro k a y
  cases e : a.origin <;> simp [numbered,silent_iff,e,penult_iff,and_assoc]

/-! ## The four senses of a place name, 67–79

The derivative is intended as the name of a place, which may be a
particular built feature. Cause and agent are separate instrumental
analyses of nirvṛtta. For the inherited construction the actual case
of the base must agree with the relation. A place can have several
names. For 81 and 85 we also compare the relevant surface stem against
the conventionally used local citations as required by the Kāśikā.
Phonemic strings for an inner base are supplied by the prior derivation,
independently of the derivative's own spelling.
-/

inductive Ground where
  | present | agent | cause | resident | nearby | other
  deriving DecidableEq

inductive Feature where
  | well | river | janapada | otherPlace | nonPlace
  deriving DecidableEq

inductive Region where
  | sauvira | salva | east | other
  deriving DecidableEq

inductive Bank where
  | north | south | elsewhere
  deriving DecidableEq

/-- The two kumuda lists are distinct. Membership may overlap.
These are traditional lexical classes supplied independently of the
affix calculation, including varaṇādi as an open ākṛtigaṇa. -/
inductive Group where
  | sankala | suvastu
  | arihana | krshashva | rshya | kumudaFirst | kasha | trna
  | preksha | ashman | sakhi | sankasha | bala | paksha | karna
  | sutangama | pragadin | varaha | kumudaLast
  | varana | madhu | utkara
  deriving DecidableEq

structure Place where
  ground : Ground
  feature : Feature := .otherPlace
  proper : Bool := true
  region : Region := .other
  bankOfVipash : Bank := .elsewhere
  feminine : Bool := false
  matupBase : Option String := none
  finalMember : Option String := none
  classes : List Group := []
  pending : Option String := none
  names : List String := []
  matupStem : Option String := none

def geo : Setting Place where
  row a := match a.ground with
    | .present => 0
    | .agent | .cause => 2
    | _ => 5
  test a := a.proper && a.feature != .nonPlace && a.ground != .other
  meaning a := a.proper = true ∧ a.feature ≠ .nonPlace ∧
    (a.ground = .present ∨ a.ground = .agent ∨ a.ground = .cause ∨
      a.ground = .resident ∨ a.ground = .nearby)
  check a := by cases h : a.ground <;> simp [h,and_assoc]

private def located : Place := {ground := .present}
private def made : Place := {ground := .agent}
private def home : Place := {ground := .resident}
private def near : Place := {ground := .nearby}

def byGround (gs : List Ground) : Selection Place := fun _ a =>
  pick (gs.contains a.ground) ["aṇ"]

-- coverage: 4.2.67 | exactContent | Propose aṇ for a place named by what is present there, with nominative support.
-- reading: 4.2.67 | exactContent | Kāśikā on existence in the place and the intended use as a name | Presence relation, target, naming intention and linked nominal | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactContent : RuleExact "4.2.67" (propose geo (byGround [.present]))
    (Accepts geo fun _ a t => a.ground = .present ∧ t = "aṇ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "udumbara" 2 located (.add "aṇ"),by decide⟩,
    ⟨trial "udumbara" 2 {located with proper := false} (.add "aṇ"),by decide⟩⟩
  intros
  simp [byGround]

-- coverage: 4.2.68 | exactFoundation | Propose aṇ from the instrumental agent or cause by which a named place came about.
-- reading: 4.2.68 | exactFoundation | Kāśikā carries the place name restriction for both senses of the third case | Role in bringing about the site, intended name and linked case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactFoundation : RuleExact "4.2.68" (propose geo (byGround [.agent,.cause]))
    (Accepts geo fun _ a t => (a.ground = .agent ∨ a.ground = .cause) ∧ t = "aṇ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "kuSAmba" 6 made (.add "aṇ"),by decide⟩,
    ⟨trial "sahasra" 3 {made with ground := .cause} (.add "aṇ"),by decide⟩⟩
  intros
  simp [byGround]

-- coverage: 4.2.69 | exactResidence | Propose aṇ on a genitive inhabitant for the name of the place where that inhabitant lives.
-- reading: 4.2.69 | exactResidence | Kāśikā on nivāsa as the locus of living | Inhabitation relation, place name use and linked case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactResidence : RuleExact "4.2.69" (propose geo (byGround [.resident]))
    (Accepts geo fun _ a t => a.ground = .resident ∧ t = "aṇ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "Sibi" 17 home (.add "aṇ"),by decide⟩,
    ⟨trial "Sibi" 17 near (.add "aṇ"),by decide⟩⟩
  intros
  simp [byGround]

-- coverage: 4.2.70 | exactVicinity | Propose aṇ from a genitive landmark for the name of a nearby place.
-- reading: 4.2.70 | exactVicinity | Kāśikā retains the genitive. The shared geo setting carries all four senses forward | Relation to landmark, naming intent, site and linked case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactVicinity : RuleExact "4.2.70" (propose geo (byGround [.nearby]))
    (Accepts geo fun _ a t => a.ground = .nearby ∧ t = "aṇ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "vidiSA" 15 near (.add "aṇ"),by decide⟩,
    ⟨trial "vidiSA" 6 near (.add "aṇ"),by decide⟩⟩
  intros
  simp [byGround]

def endsIn (s : String) (x : Char) := s.toList.getLast? == some x
def EndsIn (s : String) (x : Char) := ∃ p, s.toList = p ++ [x]

theorem ends_iff (s : String) (x : Char) : endsIn s x = true ↔ EndsIn s x := by
  exact (beq_iff_eq).trans List.getLast?_eq_some_iff

def uClass (k : String) := endsIn k 'u' || endsIn k 'U'
def UClass (k : String) := EndsIn k 'u' ∨ EndsIn k 'U'

theorem u_iff (k : String) : uClass k = true ↔ UClass k := by
  simp [uClass,UClass,ends_iff]

def fromU : Selection Place := fun k _ => pick (uClass k) ["añ"]

-- coverage: 4.2.71 | exactPlaceU | Propose añ from a u or ū stem in each of the four place-name relations.
-- reading: 4.2.71 | exactPlaceU | Kāśikā takes the u class at the end of the supporting stem before narrower overrides | Sound sequence, place relation, naming and linked source case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactPlaceU : RuleExact "4.2.71" (propose geo fromU)
    (Accepts geo fun k _ t => UClass k ∧ t = "añ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "araqu" 0 located (.add "añ"),by decide⟩,
    ⟨trial "araqa" 0 located (.add "añ"),by decide⟩⟩
  intros
  simp [fromU,u_iff]

/-- Three or more vowels, with the single characters E and O for ai and au. -/
def many (s : String) := !((vowels s.toList).drop 2).isEmpty

theorem many_iff (s : String) : many s = true ↔ 3 ≤ (vowels s.toList).length := by
  simp [many,List.drop_eq_nil_iff]
  omega

def possessive : Selection Place := fun _ a => pick (a.matupBase.any many) ["añ"]

-- coverage: 4.2.72 | exactInnerCount | Añ on a matup derivative when its input stem has at least three vowels.
-- reading: 4.2.72 | exactInnerCount | Kāśikā counts the aṅga supplied to matup in any of the four place-name relations | Last derivational layer with original sound sequence and the linked place-name analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactInnerCount : RuleExact "4.2.72" (propose geo possessive)
    (Accepts geo fun _ a t => (∃ k, a.matupBase = some k ∧
      3 ≤ (vowels k.toList).length) ∧ t = "añ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "siDrakavat" 17
    {home with matupBase := some "siDraka"} (.add "añ"),by decide⟩,
    ⟨trial "ahimat" 17 {home with matupBase := some "ahi"} (.add "añ"),by decide⟩⟩
  intro k a t
  cases e : a.matupBase <;> simp [possessive,e,many_iff]

def wells : Selection Place := fun k a =>
  pick (a.feature == .well && many k) ["añ"]

-- coverage: 4.2.73 | exactWell | Añ for a named well if the whole supporting stem has three or more vowels.
-- reading: 4.2.73 | exactWell | Kāśikā restores counting the prātipadika and retains all applicable location senses | Place relation, feature named, linked nominal and entire stem | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactWell : RuleExact "4.2.73" (propose geo wells)
    (Accepts geo fun k a t => a.feature = .well ∧ 3 ≤ (vowels k.toList).length ∧ t = "añ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "dIrGavaratra" 6
    {made with feature := .well} (.add "añ"),by decide⟩,
    ⟨trial "datta" 6 {made with feature := .well} (.add "añ"),by decide⟩⟩
  intros
  simp [wells,many_iff,and_assoc]

def vipash : Selection Place := fun _ a =>
  pick (a.feature == .well && a.bankOfVipash == .north) ["añ"]

-- coverage: 4.2.74 | exactVipash | The north-bank well of the Vipāś takes añ without any vowel-count restriction.
-- reading: 4.2.74 | exactVipash | Kāśikā retains wells and extends the rule to shorter stems on the northern bank | River bank, named feature and linked construction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactVipash : RuleExact "4.2.74" (propose geo vipash)
    (Accepts geo fun _ a t => a.feature = .well ∧ a.bankOfVipash = .north ∧ t = "añ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "datta" 6
    {made with feature := .well,bankOfVipash := .north} (.add "añ"),by decide⟩,
    ⟨trial "datta" 6 {made with feature := .well,bankOfVipash := .south} (.add "añ"),by decide⟩⟩
  intros
  simp [vipash,and_assoc]

def listed (g : Group) (suffix : String) : Selection Place := fun _ a =>
  pick (a.classes.contains g) [suffix]

-- coverage: 4.2.75 | exactSankala | Añ for saṅkalādi across all four naming relations, including places other than wells.
-- reading: 4.2.75 | exactSankala | Kāśikā drops the earlier well restriction | Membership in the traditional saṅkalādi class and linked naming construction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactSankala : RuleExact "4.2.75" (propose geo (listed .sankala "añ"))
    (Accepts geo fun _ a t => .sankala ∈ a.classes ∧ t = "añ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "saNkala" 6
    {made with classes := [.sankala]} (.add "añ"),by decide⟩,
    ⟨trial "datta" 6 made (.add "añ"),by decide⟩⟩
  intros
  simp [listed]

def regional : Selection Place := fun _ a =>
  pick (a.feminine && a.region != .other) ["añ"]

-- coverage: 4.2.76 | exactRegional | Propose añ for feminine place names in Sauvīra, Sālva or the east.
-- reading: 4.2.76 | exactRegional | Kāśikā applies gender and region to the place denoted | Gender, location and linked naming relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactRegional : RuleExact "4.2.76" (propose geo regional)
    (Accepts geo fun _ a t => a.feminine = true ∧
      (a.region = .sauvira ∨ a.region = .salva ∨ a.region = .east) ∧ t = "añ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "kakanda" 6
    {made with feminine := true,region := .east} (.add "añ"),by decide⟩,
    ⟨trial "kakanda" 6 {made with region := .east} (.add "añ"),by decide⟩⟩
  intro k a t
  cases e : a.region <;> simp [regional,e]

-- coverage: 4.2.77 | exactSuvastu | Restore aṇ for suvāstvādi even for a named river or well.
-- reading: 4.2.77 | exactSuvastu | Kāśikā specifies aṇ to override the ordinary river matup as well as añ | Traditional suvāstvādi membership and linked place-name analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactSuvastu : RuleExact "4.2.77" (propose geo (listed .suvastu "aṇ"))
    (Accepts geo fun _ a t => .suvastu ∈ a.classes ∧ t = "aṇ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "suvAstu" 15
    {near with feature := .river,classes := [.suvastu]} (.add "aṇ"),by decide⟩,
    ⟨trial "suvAstu" 15 {near with classes := [.suvastu]} (.add "añ"),by decide⟩⟩
  intros
  simp [listed]

def roni : Selection Place := fun k a =>
  pick (k == "roRI" || a.finalMember == some "roRI") ["aṇ"]

-- coverage: 4.2.78 | exactRoni | Aṇ from roṇī both alone and as the final member of a complex base.
-- reading: 4.2.78 | exactRoni | Kāśikā on the uninflected citation and both structural positions | Lexical identity, segmentation and the linked naming construction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactRoni : RuleExact "4.2.78" (propose geo roni)
    (Accepts geo fun k a t => (k = "roRI" ∨ a.finalMember = some "roRI") ∧ t = "aṇ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "ajakaroRI" 6
    {made with finalMember := some "roRI",feature := .well} (.add "aṇ"),by decide⟩,
    ⟨trial "datta" 6 made (.add "aṇ"),by decide⟩⟩
  intros
  simp [roni]

def withK : Selection Place := fun k _ => pick (penult k 'k') ["aṇ"]

-- coverage: 4.2.79 | exactPlaceK | Restore aṇ on a k-penultimate stem in any of the four place-name senses.
-- reading: 4.2.79 | exactPlaceK | Kāśikā gives this aṇ independently of whether añ arose from a well or final u | Actual stem sounds and linked naming construction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactPlaceK : RuleExact "4.2.79" (propose geo withK)
    (Accepts geo fun k _ t => Penultimate k 'k' ∧ t = "aṇ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "kfkavAku" 6 made (.add "aṇ"),by decide⟩,
    ⟨trial "kfkavAKu" 6 made (.add "aṇ"),by decide⟩⟩
  intros
  simp [withK,penult_iff]

/-! ## Overlapping classes and silent suffixes

The two kumudādi lists of 80 are indexed separately. Their other members
need not coincide. Matching uses every class of the actual lexical entry,
so crossing lists never forces a first-match policy. The gaṇa analysis
is prior to the rule, including lexical restrictions on individual
members. The operation here is the seventeen-way suffix assignment.

In 81 an actual convention for the bare base as a regional name is
essential. In 83 the optional deletion concerns the general aṇ only.
The suffixes of 80 and 84 remain audible by those other provisions.
-/

def heads : List Group :=
  [.arihana,.krshashva,.rshya,.kumudaFirst,.kasha,.trna,.preksha,.ashman,
    .sakhi,.sankasha,.bala,.paksha,.karna,.sutangama,.pragadin,.varaha,.kumudaLast]

def endings : List String :=
  ["vuñ","chaṇ","ka","ṭhac","ila","sa","ini","ra","ḍhañ","ṇya",
    "ya","phak","phiñ","iñ","ñya","kak","ṭhak"]

def parallel : Selection Place := fun _ a =>
  ((heads.zip endings).filter fun r => a.classes.contains r.1).map Prod.snd

def Assigned (g : Group) (t : String) : Prop :=
  match g with
  | .arihana => t = "vuñ"
  | .krshashva => t = "chaṇ"
  | .rshya => t = "ka"
  | .kumudaFirst => t = "ṭhac"
  | .kasha => t = "ila"
  | .trna => t = "sa"
  | .preksha => t = "ini"
  | .ashman => t = "ra"
  | .sakhi => t = "ḍhañ"
  | .sankasha => t = "ṇya"
  | .bala => t = "ya"
  | .paksha => t = "phak"
  | .karna => t = "phiñ"
  | .sutangama => t = "iñ"
  | .pragadin => t = "ñya"
  | .varaha => t = "kak"
  | .kumudaLast => t = "ṭhak"
  | _ => False

private theorem columns (g : Group) (t : String) :
    (g,t) ∈ heads.zip endings ↔ Assigned g t := by
  cases g <;> simp [heads,endings,List.zip,Assigned]

-- coverage: 4.2.80 | exactParallel | Zip the seventeen lexical classes with their respective affixes and allow each matching row.
-- reading: 4.2.80 | exactParallel | Kāśikā on yathāsaṅkhya with two distinct kumudādi lists and sa in sixth position | Full independent gaṇa memberships, possibly multiple, and the linked place-name relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactParallel : RuleExact "4.2.80" (propose geo parallel)
    (Accepts geo fun _ a t => ∃ g ∈ a.classes, Assigned g t) := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "kumuda" 2
    {located with classes := [.kumudaFirst,.kumudaLast]} (.add "ṭhak"),by decide⟩,
    ⟨trial "kumuda" 2
    {located with classes := [.kumudaFirst,.kumudaLast]} (.add "kak"),by decide⟩⟩
  intro k a t
  simp only [parallel,List.mem_map,List.mem_filter,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨g,u⟩,⟨h,hg⟩,rfl⟩
    exact ⟨g,hg,(columns _ _).mp h⟩
  · rintro ⟨g,hg,h⟩
    exact ⟨(g,t),⟨(columns _ _).mpr h,hg⟩,rfl⟩

def erase (test : Bool) (a : Place) :=
  if test then a.pending.toList.map Act.lup else []

private theorem erase_iff (b : Bool) (a : Place) (y : Act) :
    y ∈ erase b a ↔ b = true ∧ ∃ t, a.pending = some t ∧ y = .lup t := by
  cases b <;> cases e : a.pending <;> simp [erase,e,eq_comm]

def regionalName : Menu Place := fun k a =>
  erase (a.feature == .janapada && a.names.contains k) a

-- coverage: 4.2.81 | exactJanapada | Apply lup to the place-name suffix when the base itself names the janapada.
-- reading: 4.2.81 | exactJanapada | Kāśikā on the conventional name after lup, distinguishing the audumbara counterexample | Regional referent, known stem citations of that place, actual place-name affix and linked analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactJanapada : RuleExact "4.2.81" (run geo regionalName)
    (Law geo fun k a y => a.feature = .janapada ∧ k ∈ a.names ∧
      ∃ t, a.pending = some t ∧ y = .lup t) := by
  refine ⟨menuIff _ _ _ ?_,⟨trial "paYcAla" 17
    {home with feature := .janapada,names := ["paYcAla"],pending := some "aṇ"} (.lup "aṇ"),by decide⟩,
    ⟨trial "udumbara" 2
    {located with feature := .janapada,names := ["Odumbara"],pending := some "aṇ"} (.lup "aṇ"),by decide⟩⟩
  intros
  simp [regionalName,erase_iff,and_assoc]

def varana : Menu Place := fun _ a => erase (a.classes.contains .varana) a

-- coverage: 4.2.82 | exactVarana | Apply lup to a pending place-name suffix on varaṇādi, extending beyond janapadas.
-- reading: 4.2.82 | exactVarana | Kāśikā reads ca as opening the class to other conventional entries | Traditional varaṇādi membership, linked place-name construction and actual affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactVarana : RuleExact "4.2.82" (run geo varana)
    (Law geo fun _ a y => .varana ∈ a.classes ∧ ∃ t, a.pending = some t ∧ y = .lup t) := by
  refine ⟨menuIff _ _ _ ?_,⟨trial "varaRa" 17
    {near with classes := [.varana],pending := some "aṇ"} (.lup "aṇ"),by decide⟩,
    ⟨trial "varaRa" 17 {near with classes := [.varana]} (.lup "aṇ"),by decide⟩⟩
  intros
  simp [varana,erase_iff]

def gravel : Menu Place := fun k a =>
  if k == "SarkarA" && a.pending == some "aṇ" then [.lup "aṇ",.add "aṇ"] else []

-- coverage: 4.2.83 | exactGravel | Retain or suppress by lup the ordinary aṇ from śarkarā, leaving the special affixes outside this choice.
-- reading: 4.2.83 | exactGravel | Kāśikā on the two options for the general suffix within the account of six formations | Stem and pending place-name suffix, linked case and naming relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactGravel : RuleExact "4.2.83" (run geo gravel)
    (Law geo fun k a y => k = "SarkarA" ∧ a.pending = some "aṇ" ∧
      (y = .add "aṇ" ∨ y = .lup "aṇ")) := by
  refine ⟨menuIff _ _ _ ?_,⟨trial "SarkarA" 2
    {located with pending := some "aṇ"} (.lup "aṇ"),by decide⟩,
    ⟨trial "SarkarA" 2 {located with pending := some "ṭhac"} (.lup "ṭhac"),by decide⟩⟩
  intros
  simp [gravel,and_assoc,or_comm]

def gravelPair : Selection Place := fun k _ => pick (k == "SarkarA") ["ṭhak","cha"]

-- coverage: 4.2.84 | exactGravelPair | Propose both ṭhak and cha for the place name derived from śarkarā.
-- reading: 4.2.84 | exactGravelPair | Kāśikā adds two independent suffixes without carrying over lup | Stem, linked case and naming relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactGravelPair : RuleExact "4.2.84" (propose geo gravelPair)
    (Accepts geo fun k _ t => k = "SarkarA" ∧ (t = "ṭhak" ∨ t = "cha")) := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "SarkarA" 2 located (.add "cha"),by decide⟩,
    ⟨trial "SarkarA" 2 located (.add "ṭhac"),by decide⟩⟩
  intros
  simp [gravelPair]

/-- The conventional river name can come from a different formation,
as with bhāgīrathī. A competing matup form is tested against the actual
lexicon of that referent. The morphology giving its surface stem is
supplied, with the suvāstvādi precedence stated at 77. -/
def river : Selection Place := fun _ a =>
  pick (a.feature == .river && !a.classes.contains .suvastu &&
    a.matupStem.any a.names.contains) ["matup"]

-- coverage: 4.2.85 | exactRiver | Matup for a river conventionally called by that formation, respecting the explicit suvāstvādi exception.
-- reading: 4.2.85 | exactRiver | Kāśikā on the naming test and the force of the explicit aṇ of 77 | Feature, current matup stem realization, local names, lexical classes and linked construction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactRiver : RuleExact "4.2.85" (propose geo river)
    (Accepts geo fun _ a t => a.feature = .river ∧ .suvastu ∉ a.classes ∧
      (∃ w ∈ a.names, a.matupStem = some w) ∧ t = "matup") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "ikzu" 2
    {located with feature := .river,matupStem := some "ikzumatI",names := ["ikzumatI"]} (.add "matup"),by decide⟩,
    ⟨trial "BagIraTa" 6 {made with feature := .river,matupStem := some "BagIraTavatI",names := ["BAgIraTI"]} (.add "matup"),by decide⟩⟩
  intro k a t
  cases e : a.matupStem <;> simp [river,e,and_assoc]

-- coverage: 4.2.86 | exactMadhu | Extend matup to madhu and the remaining members of its class without requiring a river.
-- reading: 4.2.86 | exactMadhu | Kāśikā on the independent non-river extension | Traditional madhvādi membership and linked place-name construction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactMadhu : RuleExact "4.2.86" (propose geo (listed .madhu "matup"))
    (Accepts geo fun _ a t => .madhu ∈ a.classes ∧ t = "matup") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "maDu" 0
    {located with classes := [.madhu]} (.add "matup"),by decide⟩,
    ⟨trial "datta" 6 made (.add "matup"),by decide⟩⟩
  intros
  simp [listed]

def rushes : Selection Place := fun k _ => pick (["kumuda","naqa","vetasa"].contains k) ["ḍmatup"]

-- coverage: 4.2.87 | exactRushes | Propose ḍmatup after kumuda, naḍa and vetasa for any of the four naming constructions.
-- reading: 4.2.87 | exactRushes | Kāśikā on the three sūtra entries, treating the mahiṣa supplement separately | Lexical identity, linked source and naming relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactRushes : RuleExact "4.2.87" (propose geo rushes)
    (Accepts geo fun k _ t => (k = "kumuda" ∨ k = "naqa" ∨ k = "vetasa") ∧ t = "ḍmatup") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "vetasa" 2 located (.add "ḍmatup"),by decide⟩,
    ⟨trial "vetasa" 2 located (.add "matup"),by decide⟩⟩
  intros
  simp [rushes]

def reeds : Selection Place := fun k _ => pick (["naqa","SAda"].contains k) ["ḍvalac"]

-- coverage: 4.2.88 | exactReeds | Propose ḍvalac from naḍa or śāda in the four place-name senses.
-- reading: 4.2.88 | exactReeds | Kāśikā preserving the initial marker distinct from plain valac | Lexical identity, linked case and intended place name | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactReeds : RuleExact "4.2.88" (propose geo reeds)
    (Accepts geo fun k _ t => (k = "naqa" ∨ k = "SAda") ∧ t = "ḍvalac") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "SAda" 2 located (.add "ḍvalac"),by decide⟩,
    ⟨trial "naqa" 2 located (.add "valac"),by decide⟩⟩
  intros
  simp [reeds]

def crest : Selection Place := fun k _ => pick (k == "SiKA") ["valac"]

-- coverage: 4.2.89 | exactCrest | Plain valac from śikhā in the place-name construction.
-- reading: 4.2.89 | exactCrest | Kāśikā distinguishes the separately prescribed nongeographic valac of 5.2.113 | Lexical identity and linked naming relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactCrest : RuleExact "4.2.89" (propose geo crest)
    (Accepts geo fun k _ t => k = "SiKA" ∧ t = "valac") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "SiKA" 2 located (.add "valac"),by decide⟩,
    ⟨trial "SiKA" 2 {located with feature := .nonPlace} (.add "valac"),by decide⟩⟩
  intros
  simp [crest]

-- coverage: 4.2.90 | exactUtkara | Cha from utkarādi for each of the four place-name relations.
-- reading: 4.2.90 | exactUtkara | Kāśikā assigns cha without the base augment of 91 | Traditional utkarādi membership, linked nominal and intended place name | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactUtkara : RuleExact "4.2.90" (propose geo (listed .utkara "cha"))
    (Accepts geo fun _ a t => .utkara ∈ a.classes ∧ t = "cha") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "utkara" 0
    {located with classes := [.utkara]} (.add "cha"),by decide⟩,
    ⟨trial "naqa" 2 located (.add "cha"),by decide⟩⟩
  intros
  simp [listed]

/-- The overt k of kuk is appended to the base. The gaṇasūtras for
kruñcā and takṣan adjust that base before the append operation.
See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.91.htm . -/
def withKuk : Menu Place := fun k _ =>
  let plain := ["naqa","plakza","bilva","veRu","vetra","vetasa","tfRa","ikzu","kAzWa","kapota"]
  let stem := if k == "kruYcA" then some "kruYca"
    else if k == "takzan" then some "takza" else if plain.contains k then some k else none
  stem.toList.map fun s => .kuk (s ++ "k") "cha"

def KukResult (k : String) (y : Act) :=
  (k = "kruYcA" ∧ y = .kuk "kruYcak" "cha") ∨
  (k = "takzan" ∧ y = .kuk "takzak" "cha") ∨
  ((k = "naqa" ∨ k = "plakza" ∨ k = "bilva" ∨ k = "veRu" ∨ k = "vetra" ∨
    k = "vetasa" ∨ k = "tfRa" ∨ k = "ikzu" ∨ k = "kAzWa" ∨ k = "kapota") ∧
    y = .kuk (k ++ "k") "cha")

-- coverage: 4.2.91 | exactKuk | Append k of kuk to every naḍādi base with cha, shortening kruñcā and removing final n of takṣan.
-- reading: 4.2.91 | exactKuk | Kāśikā and gaṇasūtras 90 and 91, retaining the augment separately from cha | Lexical citation and linked place-name analysis with proposed augmented base and suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactKuk : RuleExact "4.2.91" (run geo withKuk)
    (Law geo fun k _ y => KukResult k y) := by
  refine ⟨menuIff _ _ _ ?_,⟨trial "kruYcA" 2 located (.kuk "kruYcak" "cha"),by decide⟩,
    ⟨trial "takzan" 6 made (.kuk "takzank" "cha"),by decide⟩⟩
  intro k a y
  by_cases h : k = "kruYcA"
  · subst k
    simp [withKuk,KukResult]
  by_cases g : k = "takzan"
  · subst k
    simp [withKuk,KukResult]
  simp [withKuk,KukResult,h,g]
  constructor
  · rintro ⟨_,⟨h,rfl⟩,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,⟨h,rfl⟩,rfl⟩

/-! ## The residual suffixes

The semantic domain comes from the śeṣa heading. We use the classifier
of OriginSense for the born-there construction and its successors.
Further residual meanings carry their own applicable case from the
semantic instruction. Earlier meanings such as offspring and collectivity
are outside. The source may be an indeclinable. The case is the one in
the grammatical analysis before any independent loss of its ending.
The same lexical item can have different feature analyses. For instance,
the target of 100 is an animal, whereas the place specified in 103
qualifies the source. In these rules we keep those roles separate.
-/

inductive Denotation where
  | dog | sword | ornament | bull | human | otherCreature | other
  deriving DecidableEq

inductive Locality where
  | nonPlace | village | desert | janapada | borderJanapada | borderVillage | other
  deriving DecidableEq

inductive Clan where
  | eastern | bharata | other
  deriving DecidableEq

/-- The suffix giving the current base its final derivational layer
and the meaning of its original prescription. -/
structure Prior where
  suffix : String
  gotra : Bool
  kanvaGroup : Bool
  clan : Clan

/-- A true first and final member exist only in a compound. A bare
lexeme with a prefixal affix such as bahuc has neither member. -/
structure Members where
  first : String
  last : String
  direction : Bool
  deriving DecidableEq

inductive UsageNumber where
  | singular | dual | plural
  deriving DecidableEq

inductive AdverbEnding where
  | tasi | tra | other
  deriving DecidableEq

inductive Import where
  | constant | gone | other
  deriving DecidableEq

structure Lex where
  sense : OriginSense.Sense := .birth
  time : OriginSense.TimeKind := .nonTemporal
  target : Denotation := .other
  indecl : Bool := false
  adverbEnding : AdverbEnding := .other
  importOfWord : Import := .other
  vedic : Bool := false
  locality : Locality := .nonPlace
  eastern : Bool := false
  northern : Bool := false
  varnu : Bool := false
  vahika : Bool := false
  usinara : Bool := false
  vrddha : Bool := false
  name : Bool := false
  finalHigh : Bool := false
  paladi : Bool := false
  compound : Option Members := none
  derivation : Option Prior := none
  numbers : List UsageNumber := [.singular,.dual,.plural]

def caseRow : OriginSense.Vibhakti → Fin 7
  | .nom => 0 | .acc => 1 | .ins => 2 | .dat => 3
  | .abl => 4 | .gen => 5 | .loc => 6

def requiresTime : OriginSense.Heading → Bool
  | .seasonal | .sowing | .repayment | .calling | .practice => true
  | _ => false

def residual : Setting Lex where
  row a := match a.sense with
    | .remaining c => caseRow c
    | .accustomed _ => 0
    | _ => 6
  test a := (OriginSense.classify a.sense).any fun h =>
    !requiresTime h || a.time != .nonTemporal
  meaning a := ∃ h, OriginSense.Expresses a.sense h ∧
    (requiresTime h = true → a.time ≠ .nonTemporal)
  check a := by
    simp only [← OriginSense.classifies]
    cases e : OriginSense.classify a.sense with
    | none => simp
    | some h => cases g : requiresTime h <;> simp [g]

private def born : Lex := {}
private def localUse : Lex := {sense := .remaining .loc}
private def belongs : Lex := {sense := .remaining .gen}

def banks : Selection Lex := fun k _ =>
  pick (k == "rAzwra") ["gha"] ++
  pick (["avArapAra","avAra","pAra","pArAvAra"].contains k) ["kha"]

-- coverage: 4.2.93 | exactBanks | Give gha for rāṣṭra and kha for avārapāra including the two separate terms and their reversal.
-- reading: 4.2.93 | exactBanks | Kāśikā with its vigṛhīta and viparīta extensions and a residual relation | Lexical citation, semantic analysis and linked supporting case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactBanks : RuleExact "4.2.93" (propose residual banks)
    (Accepts residual fun k _ t => (k = "rAzwra" ∧ t = "gha") ∨
      ((k = "avArapAra" ∨ k = "avAra" ∨ k = "pAra" ∨ k = "pArAvAra") ∧ t = "kha")) := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "avAra" 18 born (.add "kha"),by decide⟩,
    ⟨trial "rAzwra" 18 born (.add "kha"),by decide⟩⟩
  intros
  simp [banks]

def grama : Selection Lex := fun k _ => pick (k == "grAma") ["ya","khañ"]

-- coverage: 4.2.94 | exactGrama | Both ya and khañ after grāma for a residual derivative.
-- reading: 4.2.94 | exactGrama | Kāśikā on the pair of affixes, independently of grāma in the following list | Lexical citation, residual meaning and linked supporting case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactGrama : RuleExact "4.2.94" (propose residual grama)
    (Accepts residual fun k _ t => k = "grAma" ∧ (t = "ya" ∨ t = "khañ")) := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "grAma" 18 born (.add "khañ"),by decide⟩,
    ⟨trial "grAma" 18 {born with sense := .outside} (.add "ya"),by decide⟩⟩
  intros
  simp [grama]

/-- The Puṣpā list includes puṣkala. For gaṇasūtra 92 we take
kuḍyā with its y deleted, as distinguished from the kulyā variant
in https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.95.htm . -/
def katri : Menu Lex := fun k _ =>
  (if k == "kuqyA" then [Act.alter "kuqA" "ḍhakañ"] else []) ++
  (pick (["katri","umBi","puzkara","puzkala","modana","kumBI","kuRqina","nagara",
    "vaYjI","Bakti","mAhizmatI","carmaRvatI","grAma","uKyA"].contains k)
    ["ḍhakañ"]).map Act.add

-- coverage: 4.2.95 | exactKatri | Give ḍhakañ on the katryādi list, deleting y of kuḍyā by the accompanying gaṇasūtra.
-- reading: 4.2.95 | exactKatri | Kāśikā in the Puṣpā recension including puṣkala and kuḍyā | Lexical citation, residual meaning, case and resulting base treatment | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactKatri : RuleExact "4.2.95" (run residual katri)
    (Law residual fun k _ y =>
      (k = "kuqyA" ∧ y = .alter "kuqA" "ḍhakañ") ∨
      ((k = "katri" ∨ k = "umBi" ∨ k = "puzkara" ∨ k = "puzkala" ∨ k = "modana" ∨
        k = "kumBI" ∨ k = "kuRqina" ∨ k = "nagara" ∨ k = "vaYjI" ∨ k = "Bakti" ∨
        k = "mAhizmatI" ∨ k = "carmaRvatI" ∨ k = "grAma" ∨ k = "uKyA") ∧ y = .add "ḍhakañ")) := by
  refine ⟨menuIff _ _ _ ?_,⟨trial "kuqyA" 18 born (.alter "kuqA" "ḍhakañ"),by decide⟩,
    ⟨trial "kuqyA" 18 born (.add "ḍhakañ"),by decide⟩⟩
  intros
  simp [katri,and_assoc,exists_and_left,eq_comm (a := Act.add "ḍhakañ")]

def trio : Selection Lex := fun k a =>
  pick ([("kula",Denotation.dog),("kukzi",.sword),("grIvA",.ornament)].contains
    (k,a.target)) ["ḍhakañ"]

-- coverage: 4.2.96 | exactTrio | In the residual senses pair kula with dog, kukṣi with sword and grīvā with ornament for ḍhakañ.
-- reading: 4.2.96 | exactTrio | Kāśikā on yathāsaṅkhya restricting the denotation separately for each of the three sources | Lexeme, target referent, residual relation and linked source case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactTrio : RuleExact "4.2.96" (propose residual trio)
    (Accepts residual fun k a t =>
      ((k = "kula" ∧ a.target = .dog) ∨ (k = "kukzi" ∧ a.target = .sword) ∨
        (k = "grIvA" ∧ a.target = .ornament)) ∧ t = "ḍhakañ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "kula" 18 {born with target := .dog} (.add "ḍhakañ"),by decide⟩,
    ⟨trial "kula" 18 {born with target := .sword} (.add "ḍhakañ"),by decide⟩⟩
  intros
  simp [trio]

/-- Of the two attested parsings of pūrvanagarī take the single
city name. Nadī is the lexical stem. See also Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.97.htm . -/
def nadi : Selection Lex := fun k a =>
  pick (["nadI","mahI","vArARasI","SrAvastI","kOSAmbI","navakOSAmbI","kASaParI",
    "KAdirI","pUrvanagarI","pAvA","mAvA","sAlvA","dArvA","dAlvA","vAsenakI"].contains k ||
      (k == "vaqavA" && a.target == .bull)) ["ḍhak"]

-- coverage: 4.2.97 | exactNadi | Give ḍhak for the nadyādi entries with the bull restriction on vaḍavā.
-- reading: 4.2.97 | exactNadi | Kāśikā with pūrvanagarī read as one entry and gaṇasūtra 93 on vaḍavā | Lexical identity, target denotation and linked residual case relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactNadi : RuleExact "4.2.97" (propose residual nadi)
    (Accepts residual fun k a t =>
      (k = "nadI" ∨ k = "mahI" ∨ k = "vArARasI" ∨ k = "SrAvastI" ∨ k = "kOSAmbI" ∨
        k = "navakOSAmbI" ∨ k = "kASaParI" ∨ k = "KAdirI" ∨ k = "pUrvanagarI" ∨
        k = "pAvA" ∨ k = "mAvA" ∨ k = "sAlvA" ∨ k = "dArvA" ∨ k = "dAlvA" ∨
        k = "vAsenakI" ∨ (k = "vaqavA" ∧ a.target = .bull)) ∧ t = "ḍhak") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "vaqavA" 18 {born with target := .bull} (.add "ḍhak"),by decide⟩,
    ⟨trial "vaqavA" 18 {born with target := .dog} (.add "ḍhak"),by decide⟩⟩
  intros
  simp [nadi,or_assoc]

def positions : Selection Lex := fun k a =>
  pick (a.indecl && ["dakziRA","paScAt","puras"].contains k) ["tyak"]

-- coverage: 4.2.98 | exactPositions | Tyak from the directional indeclinables dakṣiṇā, paścāt and puras.
-- reading: 4.2.98 | exactPositions | Kāśikā on the three lexical sources in the residual domain | Lexeme and indeclinable analysis, linked relation and required case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactPositions : RuleExact "4.2.98" (propose residual positions)
    (Accepts residual fun k a t => a.indecl = true ∧
      (k = "dakziRA" ∨ k = "paScAt" ∨ k = "puras") ∧ t = "tyak") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "puras" 18 {localUse with indecl := true} (.add "tyak"),by decide⟩,
    ⟨trial "dakziRA" 18 localUse (.add "tyak"),by decide⟩⟩
  intros
  simp [positions,and_assoc]

def kapishi : Selection Lex := fun k _ => pick (k == "kApiSI") ["ṣphak"]

-- coverage: 4.2.99 | exactKapishi | Propose ṣphak from kāpiśī for a residual relation, retaining the marker ṣ.
-- reading: 4.2.99 | exactKapishi | Kāśikā on the single sūtra entry with the additional vārttika treated separately | Lexical citation and linked residual construction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactKapishi : RuleExact "4.2.99" (propose residual kapishi)
    (Accepts residual fun k _ t => k = "kApiSI" ∧ t = "ṣphak") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "kApiSI" 18 localUse (.add "ṣphak"),by decide⟩,
    ⟨trial "kApiSI" 18 localUse (.add "phak"),by decide⟩⟩
  intros
  simp [kapishi]

def ranku : Selection Lex := fun k a =>
  pick (k == "raNku" && [Denotation.dog,.bull,.otherCreature].contains a.target) ["aṇ","ṣphak"]

-- coverage: 4.2.100 | exactRanku | Both aṇ and ṣphak for a nonhuman animate referent derived from raṅku.
-- reading: 4.2.100 | exactRanku | Kāśikā takes amanuṣya as a human-like living creature and excludes the blanket from this prescription | Referent of the derivative, stem and linked residual construction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactRanku : RuleExact "4.2.100" (propose residual ranku)
    (Accepts residual fun k a t => k = "raNku" ∧
      (a.target = .dog ∨ a.target = .bull ∨ a.target = .otherCreature) ∧
      (t = "aṇ" ∨ t = "ṣphak")) := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "raNku" 18 {born with target := .bull} (.add "aṇ"),by decide⟩,
    ⟨trial "raNku" 18 localUse (.add "ṣphak"),by decide⟩⟩
  intros
  simp [ranku,and_assoc]

def directional : Selection Lex := fun k a =>
  pick (["div","prAc","apAc","udac","pratyac"].contains k &&
    !(a.indecl && a.time != .nonTemporal)) ["yat"]

-- coverage: 4.2.101 | exactDirectional | Yat on div, prāc, apāc, udac and pratyac except in the temporal indeclinable construction.
-- reading: 4.2.101 | exactDirectional | Kāśikā with the later priority of ṭyu and ṭyul and both inflecting and adverbial directions | Lexical citation, adverbial status, temporal sense and linked relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactDirectional : RuleExact "4.2.101" (propose residual directional)
    (Accepts residual fun k a t =>
      (k = "div" ∨ k = "prAc" ∨ k = "apAc" ∨ k = "udac" ∨ k = "pratyac") ∧
      (a.indecl = true → a.time = .nonTemporal) ∧ t = "yat") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "prAc" 18 localUse (.add "yat"),by decide⟩,
    ⟨trial "prAc" 18 {localUse with time := .direct,indecl := true} (.add "yat"),by decide⟩⟩
  intro k a t
  cases e : a.indecl <;> simp [directional,e,and_assoc]

def kantha : Selection Lex := fun k _ => pick (k == "kanTA") ["ṭhak"]

-- coverage: 4.2.102 | exactKantha | Propose ṭhak from kanthā throughout the residual construction before the Varṇu exception.
-- reading: 4.2.102 | exactKantha | Kāśikā on the general kanthā prescription prior to 103 | Lexical citation, linked case and residual sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactKantha : RuleExact "4.2.102" (propose residual kantha)
    (Accepts residual fun k _ t => k = "kanTA" ∧ t = "ṭhak") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "kanTA" 18 born (.add "ṭhak"),by decide⟩,
    ⟨trial "kanTA" 18 born (.add "vuk"),by decide⟩⟩
  intros
  simp [kantha]

def varnu : Selection Lex := fun k a =>
  pick (k == "kanTA" && a.varnu) ["vuk"]

-- coverage: 4.2.103 | exactVarnu | Propose vuk instead of ṭhak on kanthā referring to the locality by the Varṇu.
-- reading: 4.2.103 | exactVarnu | Kāśikā applies the proximity condition to the land associated with the source word | Lexical source, location of its referent and residual sense with linked case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactVarnu : RuleExact "4.2.103" (propose residual varnu)
    (Accepts residual fun k a t => k = "kanTA" ∧ a.varnu = true ∧ t = "vuk") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "kanTA" 18 {born with varnu := true} (.add "vuk"),by decide⟩,
    ⟨trial "kanTA" 18 born (.add "vuk"),by decide⟩⟩
  intros
  simp [varnu,and_assoc]

/-! ## Adverbial and compound sources

At 104 use the Kāśikā's parigaṇana. The tasi and tra classes are
analyses of actual suffixes. A word such as paratas from asuc does
not enter the tasi class by spelling. The additional tyap uses from
ni, nis and Vedic āvis are included. At 105 declining tyap means
returning the unchanged source to later suffix choice, including
the alternatives of 4.3.15 and 4.3.23. No unmarked derivative
is licensed by that branch.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.104.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.105.htm
-/

def tyap : Selection Lex := fun k a =>
  pick (a.indecl && (["amA","iha","kva"].contains k ||
    [AdverbEnding.tasi,.tra].contains a.adverbEnding ||
    (k == "ni" && a.importOfWord == .constant) ||
    (k == "nis" && a.importOfWord == .gone) || (k == "Avis" && a.vedic))) ["tyap"]

private def adv : Lex := {localUse with indecl := true}

-- coverage: 4.2.104 | exactAdverb | Tyap on the restricted adverbs, including the special senses of ni and nis and Vedic āvis.
-- reading: 4.2.104 | exactAdverb | Kāśikā parigaṇana with its further tyap provisions before competing rules | Indeclinable citation, suffix history, sense, register and linked residual construction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactAdverb : RuleExact "4.2.104" (propose residual tyap)
    (Accepts residual fun k a t => a.indecl = true ∧
      (k = "amA" ∨ k = "iha" ∨ k = "kva" ∨ a.adverbEnding = .tasi ∨ a.adverbEnding = .tra ∨
        (k = "ni" ∧ a.importOfWord = .constant) ∨ (k = "nis" ∧ a.importOfWord = .gone) ∨
        (k = "Avis" ∧ a.vedic = true)) ∧ t = "tyap") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "itas" 18 {adv with adverbEnding := .tasi} (.add "tyap"),by decide⟩,
    ⟨trial "paratas" 18 adv (.add "tyap"),by decide⟩⟩
  intros
  simp [tyap,and_assoc,or_assoc]

def whenAdverb : Menu Lex := fun k a =>
  if a.indecl && a.time != .nonTemporal && ["Ezamas","hyas","Svas"].contains k
  then [.add "tyap",.defer] else []

-- coverage: 4.2.105 | exactTimeAdverb | On aiṣamas, hyas and śvas allow tyap or leave the source for the other temporal suffixes.
-- reading: 4.2.105 | exactTimeAdverb | Kāśikā and Nyāsa on the optional tyap event before separate 4.3.15 and 4.3.23 choices | Temporal indeclinable, linked residual analysis and choice to apply or defer | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactTimeAdverb : RuleExact "4.2.105" (run residual whenAdverb)
    (Law residual fun k a y => a.indecl = true ∧ a.time ≠ .nonTemporal ∧
      (k = "Ezamas" ∨ k = "hyas" ∨ k = "Svas") ∧ (y = .add "tyap" ∨ y = .defer)) := by
  refine ⟨menuIff _ _ _ ?_,⟨trial "Svas" 18 {adv with time := .direct} .defer,by decide⟩,
    ⟨trial "iha" 18 adv .defer,by decide⟩⟩
  intros
  simp [whenAdverb,and_assoc]

def banksAndShape : Selection Lex := fun _ a =>
  let last := a.compound.map Members.last
  pick (last == some "tIra") ["añ"] ++ pick (last == some "rUpya") ["ña"]

-- coverage: 4.2.106 | exactFinalMembers | Assign añ to tīra and ña to rūpya as real final members of compounds.
-- reading: 4.2.106 | exactFinalMembers | Kāśikā takes rūpya and ña as in the pinned text and excludes the affix bahuc from compounding | Top-level member analysis of the base and linked residual relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactFinalMembers : RuleExact "4.2.106" (propose residual banksAndShape)
    (Accepts residual fun _ a t => ∃ m, a.compound = some m ∧
      ((m.last = "tIra" ∧ t = "añ") ∨ (m.last = "rUpya" ∧ t = "ña"))) := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "kakatIra" 18
    {localUse with compound := some ⟨"kaka","tIra",false⟩} (.add "añ"),by decide⟩,
    ⟨trial "bahutIra" 18 localUse (.add "añ"),by decide⟩⟩
  intro k a t
  cases e : a.compound <;> simp [banksAndShape,e]

def directionFirst : Selection Lex := fun _ a =>
  pick (a.compound.any Members.direction && !a.name) ["ña"]

-- coverage: 4.2.107 | exactFirstMember | Ña after a compound starting with a direction if the supporting compound is not a proper name.
-- reading: 4.2.107 | exactFirstMember | Kāśikā applies asaṃjñā to the source and interprets dik by meaning | First-member denotation, naming status of the source and linked residual relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactFirstMember : RuleExact "4.2.107" (propose residual directionFirst)
    (Accepts residual fun _ a t => (∃ m, a.compound = some m ∧ m.direction = true) ∧
      a.name = false ∧ t = "ña") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "pUrvaSAlA" 18
    {localUse with compound := some ⟨"pUrva","SAlA",true⟩} (.add "ña"),by decide⟩,
    ⟨trial "diggaja" 18
      {localUse with compound := some ⟨"diS","gaja",false⟩} (.add "ña"),by decide⟩⟩
  intro k a t
  cases e : a.compound <;> simp [directionFirst,e,and_assoc]

def territory : Locality → Bool
  | .janapada | .borderJanapada => true
  | _ => false

def Territory (x : Locality) := x = .janapada ∨ x = .borderJanapada

private theorem territory_iff (x : Locality) : territory x = true ↔ Territory x := by
  cases x <;> simp [territory,Territory]

def onlyPlural (a : Lex) :=
  a.numbers.contains .plural && a.numbers.all (· == .plural)

def OnlyPlural (a : Lex) :=
  .plural ∈ a.numbers ∧ ∀ n ∈ a.numbers, n = .plural

private theorem plural_iff (a : Lex) : onlyPlural a = true ↔ OnlyPlural a := by
  simp [onlyPlural,OnlyPlural]

def madra : Selection Lex := fun _ a =>
  pick (territory a.locality && onlyPlural a &&
    a.compound.any (fun m => m.direction && m.last == "madra")) ["añ"]

/-- The territorial Madras of the plural citation. Its plural is lexical,
independent of the number of the derivative. See Bālamanoramā at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.108.htm . -/
private def madras : Lex :=
  {localUse with locality := .janapada, name := true, numbers := [.plural],
                 compound := some ⟨"pUrva","madra",true⟩}

-- coverage: 4.2.108 | exactMadra | Añ on the territorial Madra compound with direction first, including proper names.
-- reading: 4.2.108 | exactMadra | Kāśikā and Bālamanoramā on direction and plural territorial Madra | Compound structure, lexical numbers, territorial denotation and linked śaiṣika relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactMadra : RuleExact "4.2.108" (propose residual madra)
    (Accepts residual fun _ a t => Territory a.locality ∧ OnlyPlural a ∧
      (∃ m, a.compound = some m ∧ m.direction = true ∧ m.last = "madra") ∧ t = "añ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "pUrvamadra" 20 madras (.add "añ"),by decide⟩,
    ⟨trial "madra" 20 {madras with compound := none} (.add "añ"),by decide⟩⟩
  intro k a t
  cases e : a.compound <;> simp [madra,e,territory_iff,plural_iff,and_assoc]

def village (x : Locality) := [Locality.village,.borderVillage].contains x
def Village (x : Locality) := x = .village ∨ x = .borderVillage

private theorem village_iff (x : Locality) : village x = true ↔ Village x := by
  simp [village,Village]

def north : Selection Lex := fun k a =>
  pick (village a.locality && a.northern && many k && a.finalHigh) ["añ"]

private def northern : Lex :=
  {localUse with locality := .village,northern := true,finalHigh := true}

-- coverage: 4.2.109 | exactNorth | Añ on a northern village name of at least three vowels accented on the last.
-- reading: 4.2.109 | exactNorth | Kāśikā drops direction and combines the three source conditions before exceptions | Region, locality, accent, sound sequence and linked residual case relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactNorth : RuleExact "4.2.109" (propose residual north)
    (Accepts residual fun k a t => Village a.locality ∧ a.northern = true ∧
      3 ≤ (vowels k.toList).length ∧ a.finalHigh = true ∧ t = "añ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "Sivapura" 18 northern (.add "añ"),by decide⟩,
    ⟨trial "DvajI" 18 northern (.add "añ"),by decide⟩⟩
  intros
  simp [north,village_iff,many_iff,and_assoc]

def northernException : Selection Lex := fun k a =>
  pick (a.compound.any (fun m => m.last == "prasTa") || a.paladi || penult k 'k') ["aṇ"]

-- coverage: 4.2.110 | exactNorthernException | Restore aṇ after a prastha final member, a paladyādi entry or a stem with penultimate k.
-- reading: 4.2.110 | exactNorthernException | Kāśikā takes all three independent triggers, with no northern restriction on the lexical rule | Top-level members, paladyādi membership, sounds and linked residual construction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactNorthernException : RuleExact "4.2.110" (propose residual northernException)
    (Accepts residual fun k a t => ((∃ m, a.compound = some m ∧ m.last = "prasTa") ∨
      a.paladi = true ∨ Penultimate k 'k') ∧ t = "aṇ") := by
  refine ⟨selectionIff _ _ _ ?_,⟨trial "mAdrIprasTa" 18
    {northern with compound := some ⟨"mAdrI","prasTa",false⟩} (.add "aṇ"),by decide⟩,
    ⟨trial "uttamakarRIprasTa" 18
    {northern with compound := some ⟨"uttama","karRIprasTa",false⟩} (.add "aṇ"),by decide⟩⟩
  intro k a t
  cases e : a.compound <;> simp [northernException,e,penult_iff,or_assoc]

end Panini.Certified.Schools
