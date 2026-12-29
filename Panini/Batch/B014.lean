import Std

/-!
# Aṣṭādhyāyī 1.4.20–39

Three local questions are treated here. Which final changes survive in two
Vedic examples? Which number column of a nominal or verbal triplet expresses
a given cardinality? Which participant in an analysed situation receives
one of the kāraka designations licensed by 1.4.24–39?

Sources
* Text and numbering from the pinned sūtrapāṭha
  https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
* Kāśikāvṛtti on 1.4.20–39, including the contrastive examples
  https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/चतुर्थः_पादः
* Śrīśa Chandra Vasu's commentary on the two forms at 1.4.20
  https://brijs.github.io/ashtadhyayi-explorer/sutra/1.4.20/
* On the desire of the cow at 1.4.27, see the teaching explanation at
  https://akshara.ru/sutraani/1/4/27
  We select this reading of īpsita. The alternative emphasizing the
  owner's wish to protect the barley is outside this model.

The rules below work with supplied lexical and semantic analyses. They
do not parse Sanskrit, infer mental states, select case endings from roles,
or resolve conflicts with rules beyond this span. A failed lookup says
only that this fragment has no designation for that link.
-/

namespace Panini.Batch.B014

/-! ## Two examples from the open class in 1.4.20

We retain two checkpoints for the stem before the given suffix. The first
controls the change of c to k. The second controls voicing of k or the
net change of -as to -o in these contexts. The latter change abbreviates
several phonological operations. This is an account of the cited readings,
not a general rule for compounds, phonological order or Vedic variation.
-/

inductive Status where
  | pada | bha
  deriving DecidableEq, Repr

inductive Sample where
  | ayasMaya | rcVat
  deriving DecidableEq, Repr

inductive FinalPart where
  | asEnding | o | c | k | g
  deriving DecidableEq, Repr

def palatalStep : Status → FinalPart → FinalPart
  | .pada, .c => .k
  | _, f => f

def voicedContext : Status → FinalPart → FinalPart
  | .pada, .k => .g
  | .pada, .asEnding => .o
  | _, f => f

def FinalPart.spelling : FinalPart → String
  | .asEnding => "as"
  | .o => "o"
  | .c => "c"
  | .k => "k"
  | .g => "g"

def spell (s : Sample) (early late : Status) : String :=
  let (base, last, tail) : String × FinalPart × String :=
    match s with
    | .ayasMaya => ("ay", .asEnding, "maya")
    | .rcVat => ("ṛ", .c, "vat")
  base ++ (voicedContext late (palatalStep early last)).spelling ++ tail

def spelling (vedic : Bool) (s : Sample) : String :=
  let early := if vedic && s == .ayasMaya then Status.bha else Status.pada
  let late := if vedic then Status.bha else Status.pada
  spell s early late

-- coverage: 1.4.20 | vedicReadings | Two cited stems and the mixed pada and bha effects needed for ṛkvat
theorem vedicReadings (vedic : Bool) (early late : Status) :
    (spelling vedic .ayasMaya = "ayasmaya" ↔ vedic = true) ∧
    (spelling vedic .rcVat = "ṛkvat" ↔ vedic = true) ∧
    (spell .rcVat early late = "ṛkvat" ↔ early = .pada ∧ late = .bha) := by
  cases vedic <;> cases early <;> cases late <;> decide

example : spelling false .ayasMaya = "ayomaya" ∧
    spelling false .rcVat = "ṛgvat" := by decide

/-! ## Number selection

The input is the intended number of individuals for an ordinary count
reading. Zero, indeclinables, honorific uses and collective readings are
outside this test. Each triplet is supplied in singular, dual, plural order.
-/

inductive Vacana where
  | eka | dvi | bahu
  deriving DecidableEq, Repr

def column : Nat → Option Vacana
  | 0 => none
  | 1 => some .eka
  | 2 => some .dvi
  | _ + 3 => some .bahu

def select {α : Type} (row : α × α × α) (n : Nat) : Option α :=
  (column n).map fun
    | .eka => row.1
    | .dvi => row.2.1
    | .bahu => row.2.2

-- coverage: 1.4.21 | pluralColumn | In an ordinary count reading the plural column is selected exactly from three onward
theorem pluralColumn (n : Nat) :
    column n = some .bahu ↔ 3 ≤ n := by
  match n with
  | 0 | 1 | 2 => decide
  | n + 3 => simp [column]

-- coverage: 1.4.22 | smallerColumns | Singular and dual number are recovered exactly from counts one and two
theorem smallerColumns (n : Nat) :
    (column n = some .dvi ↔ n = 2) ∧ (column n = some .eka ↔ n = 1) := by
  match n with
  | 0 | 1 | 2 => decide
  | n + 3 => simp [column]

/-- Nominal and verbal triplets have different entries but share the
number column. The outputs here are affix names, before realization. -/
theorem parallelSelection (n : Nat) :
    let nominal := select ("su", "au", "jas") n
    let verbal := select ("tip", "tas", "jhi") n
    (nominal = some "su" ↔ verbal = some "tip") ∧
    (nominal = some "au" ↔ verbal = some "tas") ∧
    (nominal = some "jas" ↔ verbal = some "jhi") ∧
    (nominal = none ↔ n = 0) := by
  match n with
  | 0 | 1 | 2 => decide
  | n + 3 => simp [select, column]

/-! ## Participants of an action

An event has a token identifier and a pivot participant. A fact has an
independent attachment and two ordered endpoints. For example, a threat
points from a danger to the threatened person, while a wish points from
the person to the desired thing. An event of fearing uses the person as
pivot and reads the first endpoint. A longing event uses the person as
pivot and reads the second endpoint. No edge contains a grammatical role.

Only one relation per fact is considered. Several facts can be tested
against one event. The labels for actions stand for analysed senses
except where the sūtra prescribes particular roots. Inflection, prefix
segmentation, and the validity of an input combination are external.
-/

inductive Role where
  | apadana | sampradana | karman
  deriving DecidableEq, Repr

inductive Head where
  | action (token : Nat)
  | noun (token : Nat)
  deriving DecidableEq, Repr

inductive HazardVerb where
  | fear | protect
  deriving DecidableEq, Repr

inductive DisclosureVerb where
  | slagh | hnu | stha | sap
  deriving DecidableEq, Repr

inductive HostileVerb where
  | krudh | druh | irsya | asuya
  deriving DecidableEq, Repr

inductive InquiryVerb where
  | radh | iks
  deriving DecidableEq, Repr

inductive Verb where
  | depart
  | hazard (v : HazardVerb)
  | ji (withPara : Bool)
  | prevent
  | conceal
  | learn (regulated : Bool)
  | jan
  | praBhu
  | give
  | please
  | disclose (v : DisclosureVerb)
  | dhari
  | sprh
  | hostile (v : HostileVerb) (prefixed : Bool)
  | inquire (v : InquiryVerb)
  | other
  deriving DecidableEq, Repr

inductive Relation where
  /-- Distances to the reference point before and after the motion. -/
  | distance (initial final : Nat)
  | threatens
  | experiences (bearable : Bool)
  | defeats
  | wants
  /-- Observer first. The second participant aims to escape the observer's
  notice if `avoid` holds. Actual perception is recorded separately. -/
  | observes (avoid seen : Bool)
  | instructs
  | materialOf
  | firstSiteOf
  /-- Prospective owner first and gift second, in the donor's plan. -/
  | plannedOwnership
  | likes
  | informs (intended : Bool)
  /-- Simple loan from the first to the second, with no interest. -/
  | lends (principal repaid : Nat)
  | resents
  | asksAbout (fortune : Bool)
  | locatedAt
  deriving DecidableEq, Repr

structure Event (α : Type) where
  token : Nat
  verb : Verb
  pivot : α

structure Fact (α : Type) where
  head : Head
  first : α
  relation : Relation
  second : α

inductive Direction where
  | forward | backward
  deriving DecidableEq, Repr

/-- The pivot is first for a forward edge and second for a backward edge.
The two appearances of `wants` deliberately consume identical evidence. -/
def orientation : Verb → Relation → Option Direction
  | .depart, .distance d₀ d₁ =>
    if d₀ = 0 ∧ 0 < d₁ then some .forward else none
  | .hazard _, .threatens => some .backward
  | .ji true, .experiences false => some .forward
  | .prevent, .wants => some .forward
  | .conceal, .observes true _ => some .backward
  | .learn true, .instructs => some .backward
  | .jan, .materialOf => some .backward
  | .praBhu, .firstSiteOf => some .backward
  | .give, .plannedOwnership => some .backward
  | .please, .likes => some .backward
  | .disclose _, .informs true => some .forward
  | .dhari, .lends p r => if r < p then some .backward else none
  | .sprh, .wants => some .forward
  | .hostile _ _, .resents => some .forward
  | .inquire _, .asksAbout true => some .forward
  | _, _ => none

/-- 1.4.38 supersedes 1.4.37 only for the two specified prefixed roots.
The same semantic test applies to both. No role is assigned for a verb
without a successful orientation and a matching attachment. -/
def designation : Verb → Role
  | .depart | .hazard _ | .ji _ | .prevent | .conceal | .learn _ | .jan | .praBhu =>
    .apadana
  | .hostile .krudh true | .hostile .druh true => .karman
  | _ => .sampradana

variable {α : Type} [DecidableEq α]

def assign (e : Event α) (f : Fact α) : Option (α × Role) :=
  if f.head = .action e.token then
    match orientation e.verb f.relation with
    | some .forward =>
      if f.first = e.pivot then some (f.second, designation e.verb) else none
    | some .backward =>
      if f.second = e.pivot then some (f.first, designation e.verb) else none
    | none => none
  else none

def resolve (e : Event α) (fs : List (Fact α)) : List (α × Role) :=
  fs.filterMap (assign e)

private theorem gate {β : Type} {p : Prop} [Decidable p] {a : Option β} {b : β} :
    (if p then a else none) = some b ↔ p ∧ a = some b := by
  by_cases h : p <;> simp [h]

theorem assign_iff (e : Event α) (f : Fact α) (q : α) (r : Role) :
    assign e f = some (q, r) ↔
    f.head = .action e.token ∧
      ((orientation e.verb f.relation = some .forward ∧
         f.first = e.pivot ∧ f.second = q) ∨
       (orientation e.verb f.relation = some .backward ∧
         f.second = e.pivot ∧ f.first = q)) ∧
      designation e.verb = r := by
  unfold assign
  cases orientation e.verb f.relation with
  | none => simp [gate]
  | some d => cases d <;> simp [gate, and_assoc]

-- coverage: 1.4.23 | actionScope | Every recovered role has a witness linked to the same action and its pivot
theorem actionScope (e : Event α) (fs : List (Fact α)) (q : α) (r : Role)
    (h : (q, r) ∈ resolve e fs) :
    ∃ f ∈ fs, f.head = .action e.token ∧
      ((f.first = e.pivot ∧ f.second = q) ∨ (f.second = e.pivot ∧ f.first = q)) := by
  obtain ⟨f, hf, hq⟩ := List.mem_filterMap.mp h
  obtain ⟨hgovernor, hdir, _⟩ := (assign_iff e f q r).mp hq
  refine ⟨f, hf, hgovernor, ?_⟩
  exact hdir.imp And.right And.right

/-- An attributive genitive, such as 'of the tree' in 'the tree's leaf
falls', cannot change this analysis even when the endpoints coincide. -/
theorem nounIgnored (e : Event α) (fs : List (Fact α)) (n : Nat)
    (a b : α) (rel : Relation) :
    resolve e (⟨.noun n, a, rel, b⟩ :: fs) = resolve e fs := by
  simp [resolve, List.filterMap_cons, assign]

/-- Within this fragment each analysed event licenses at most one kind
of role. A fuller grammar can of course assign other roles in the same
sentence. -/
theorem uniqueRole (e : Event α) (fs : List (Fact α)) (x y : α) (r s : Role)
    (hr : (x, r) ∈ resolve e fs) (hs : (y, s) ∈ resolve e fs) : r = s := by
  obtain ⟨f, _, hf⟩ := List.mem_filterMap.mp hr
  obtain ⟨g, _, hg⟩ := List.mem_filterMap.mp hs
  exact ((assign_iff e f x r).mp hf).2.2.symm.trans ((assign_iff e g y s).mp hg).2.2

/-! ## Apādāna

In each characterization `p` is the pivot and `q` is the participant
whose designation we query. The two endpoints `x` and `y` are independent
of both. In particular, none of the proofs assumes that a query has
already picked the appropriate endpoint.
-/

variable (i : Nat) (g : Head) (p x y q : α)

/-- In the spatial sample the moving participant starts at the reference
point and moves away from it. Distance is relative, so this covers a fall
from a moving vehicle as well as departure from a village. -/
-- coverage: 1.4.24 | separation | Physical separation from an initially coincident reference point measured by relative distance
theorem separation (d₀ d₁ : Nat) :
    assign ⟨i, .depart, p⟩ ⟨g, x, .distance d₀ d₁, y⟩ = some (q, .apadana) ↔
    g = .action i ∧ d₀ = 0 ∧ 0 < d₁ ∧ x = p ∧ y = q := by
  simp [assign_iff, orientation, gate, designation, and_assoc, Nat.pos_iff_ne_zero]

-- coverage: 1.4.25 | dangerSource | Fear and protection select the origin of the threat to the pivot
theorem dangerSource (v : HazardVerb) :
    assign ⟨i, .hazard v, p⟩ ⟨g, x, .threatens, y⟩ = some (q, .apadana) ↔
    g = .action i ∧ y = p ∧ x = q := by
  simp [assign_iff, orientation, designation]

/-- The forest as a mere location gives no result for either verb. -/
theorem locationIsNotDanger (v : HazardVerb) :
    assign ⟨i, .hazard v, p⟩ ⟨g, x, .locatedAt, y⟩ = none := by
  simp [assign, orientation]

-- coverage: 1.4.26 | unbearable | Both parā and inability to endure are required in the ji experience frame
theorem unbearable (para bearable : Bool) :
    assign ⟨i, .ji para, p⟩ ⟨g, x, .experiences bearable, y⟩ = some (q, .apadana) ↔
    g = .action i ∧ para = true ∧ bearable = false ∧ x = p ∧ y = q := by
  cases para <;> cases bearable <;> simp [assign_iff, orientation, designation]

theorem defeatingEnemies :
    assign ⟨i, .ji true, p⟩ ⟨g, x, .defeats, y⟩ = none := by
  simp [assign, orientation]

-- coverage: 1.4.27 | wardedOff | In prevention the pivot is the one restrained and the goal of its desire is apādāna
theorem wardedOff :
    assign ⟨i, .prevent, p⟩ ⟨g, x, .wants, y⟩ = some (q, .apadana) ↔
    g = .action i ∧ x = p ∧ y = q := by
  simp [assign_iff, orientation, designation]

-- coverage: 1.4.28 | avoidedObserver | Concealment selects the observer whom the pivot wishes to escape even if actually seen
theorem avoidedObserver (avoid seen : Bool) :
    assign ⟨i, .conceal, p⟩ ⟨g, x, .observes avoid seen, y⟩ = some (q, .apadana) ↔
    g = .action i ∧ avoid = true ∧ y = p ∧ x = q := by
  cases avoid <;> simp [assign_iff, orientation, designation]

theorem sightDoesNotMatter (avoid : Bool) :
    assign ⟨i, .conceal, p⟩ ⟨g, x, .observes avoid true, y⟩ =
    assign ⟨i, .conceal, p⟩ ⟨g, x, .observes avoid false, y⟩ := by
  cases avoid <;> rfl

-- coverage: 1.4.29 | instructor | The teacher of the pivot is selected only in the regulated learning frame
theorem instructor (regulated : Bool) :
    assign ⟨i, .learn regulated, p⟩ ⟨g, x, .instructs, y⟩ = some (q, .apadana) ↔
    g = .action i ∧ regulated = true ∧ y = p ∧ x = q := by
  cases regulated <;> simp [assign_iff, orientation, designation]

-- coverage: 1.4.30 | materialCause | Material origin of the product serving as the subject of jan
theorem materialCause :
    assign ⟨i, .jan, p⟩ ⟨g, x, .materialOf, y⟩ = some (q, .apadana) ↔
    g = .action i ∧ y = p ∧ x = q := by
  simp [assign_iff, orientation, designation]

-- coverage: 1.4.31 | firstSite | Place of first appearance of the subject of pra-bhū
theorem firstSite :
    assign ⟨i, .praBhu, p⟩ ⟨g, x, .firstSiteOf, y⟩ = some (q, .apadana) ↔
    g = .action i ∧ y = p ∧ x = q := by
  simp [assign_iff, orientation, designation]

/-- A source connected to another product or river does not transfer. -/
theorem unrelatedOrigin (hne : y ≠ p) :
    assign ⟨i, .jan, p⟩ ⟨g, x, .materialOf, y⟩ = none ∧
    assign ⟨i, .praBhu, p⟩ ⟨g, x, .firstSiteOf, y⟩ = none := by
  simp [assign, orientation, hne]

/-! ## Sampradāna and the exception in 1.4.38 -/

-- coverage: 1.4.32 | intendedOwner | The intended possessor is selected through the particular object of giving
theorem intendedOwner :
    assign ⟨i, .give, p⟩ ⟨g, x, .plannedOwnership, y⟩ = some (q, .sampradana) ↔
    g = .action i ∧ y = p ∧ x = q := by
  simp [assign_iff, orientation, designation]

-- coverage: 1.4.33 | experiencer | For a pleasing stimulus the participant who likes it is selected
theorem experiencer :
    assign ⟨i, .please, p⟩ ⟨g, x, .likes, y⟩ = some (q, .sampradana) ↔
    g = .action i ∧ y = p ∧ x = q := by
  simp [assign_iff, orientation, designation]

-- coverage: 1.4.34 | intendedAudience | Intended communication by the pivot with ślāgh, hnu, sthā or śap
theorem intendedAudience (v : DisclosureVerb) (intended : Bool) :
    assign ⟨i, .disclose v, p⟩ ⟨g, x, .informs intended, y⟩ = some (q, .sampradana) ↔
    g = .action i ∧ intended = true ∧ x = p ∧ y = q := by
  cases intended <;> simp [assign_iff, orientation, designation]

-- coverage: 1.4.35 | creditor | Dhāri selects the lender of a simple loan to the pivot with a strictly positive outstanding balance
theorem creditor (principal repaid : Nat) :
    assign ⟨i, .dhari, p⟩ ⟨g, x, .lends principal repaid, y⟩ = some (q, .sampradana) ↔
    g = .action i ∧ 0 < principal - repaid ∧ y = p ∧ x = q := by
  have h : repaid < principal ↔ principal - repaid ≠ 0 := by omega
  simp [assign_iff, orientation, gate, designation, h, Nat.pos_iff_ne_zero]

-- coverage: 1.4.36 | longing | The desired endpoint for spṛh differs in designation from the same endpoint under prevention
theorem longing :
    (assign ⟨i, .sprh, p⟩ ⟨g, x, .wants, y⟩ = some (q, .sampradana) ↔
      g = .action i ∧ x = p ∧ y = q) ∧
    (assign ⟨i, .sprh, p⟩ ⟨g, x, .wants, y⟩ = some (q, .sampradana) ↔
      assign ⟨i, .prevent, p⟩ ⟨g, x, .wants, y⟩ = some (q, .apadana)) := by
  simp [assign_iff, orientation, designation]

private theorem angerDirection (v : HostileVerb) (pre : Bool) (rel : Relation) :
    orientation (.hostile v pre) rel =
      if rel = .resents then some .forward else none := by
  cases rel <;> simp [orientation]

-- coverage: 1.4.37 | directedAnger | Directed hostility for the four named roots with the two prefixed exceptions excluded
theorem directedAnger (v : HostileVerb) (pre : Bool) (rel : Relation) :
    assign ⟨i, .hostile v pre, p⟩ ⟨g, x, rel, y⟩ = some (q, .sampradana) ↔
    g = .action i ∧ rel = .resents ∧ x = p ∧ y = q ∧
      (pre = false ∨ v = .irsya ∨ v = .asuya) := by
  cases v <;> cases pre <;> simp [assign_iff, angerDirection, gate, designation, and_assoc]

-- coverage: 1.4.38 | prefixedException | Karman replaces sampradāna precisely for the anger target of prefixed krudh or druh
theorem prefixedException (v : HostileVerb) (pre : Bool) (rel : Relation) :
    assign ⟨i, .hostile v pre, p⟩ ⟨g, x, rel, y⟩ = some (q, .karman) ↔
    g = .action i ∧ rel = .resents ∧ x = p ∧ y = q ∧
      pre = true ∧ (v = .krudh ∨ v = .druh) := by
  cases v <;> cases pre <;> simp [assign_iff, angerDirection, gate, designation, and_assoc]

/-- In this four-root sample adding the prefix changes neither eligibility
nor the participant. Only the designation can change. -/
theorem prefixPreservesTarget (v : HostileVerb) (f : Fact α) :
    (assign ⟨i, .hostile v true, p⟩ f).map Prod.fst =
    (assign ⟨i, .hostile v false, p⟩ f).map Prod.fst := by
  by_cases h : f.head = .action i
  · by_cases hr : f.relation = .resents
    · by_cases hp : f.first = p <;> simp [assign, h, hr, orientation, hp]
    · simp [assign, h, angerDirection, hr]
  · simp [assign, h]

/-- This is the Kāśikā's interpretation in terms of the person whose
fortune is examined, who need not be identified via the questioner. -/
-- coverage: 1.4.39 | fortuneInquiry | For rādh and īkṣ the person whose fortune the diviner examines is selected
theorem fortuneInquiry (v : InquiryVerb) (fortune : Bool) :
    assign ⟨i, .inquire v, p⟩ ⟨g, x, .asksAbout fortune, y⟩ = some (q, .sampradana) ↔
    g = .action i ∧ fortune = true ∧ x = p ∧ y = q := by
  cases fortune <;> simp [assign_iff, orientation, designation]

/-! ## Contrastive readings with multiple candidate participants

These are tests of semantic inputs built from the commentary's examples,
including some additional distractors. The strings identify participants.
-/

example : resolve ⟨1, .depart, "leaf"⟩
    [⟨.noun 1, "leaf", .distance 0 2, "tree"⟩,
     ⟨.action 1, "leaf", .distance 0 0, "twig"⟩,
     ⟨.action 2, "leaf", .distance 0 2, "tree"⟩] = [] := by decide

example : resolve ⟨1, .hazard .protect, "traveller"⟩
    [⟨.action 1, "thieves", .threatens, "traveller"⟩,
     ⟨.action 1, "traveller", .locatedAt, "forest"⟩] =
    [("thieves", .apadana)] := by decide

example : resolve ⟨1, .prevent, "cow"⟩
    [⟨.action 1, "cow", .wants, "barley"⟩,
     ⟨.action 1, "cow", .locatedAt, "field"⟩,
     ⟨.action 1, "farmer", .wants, "cow"⟩] =
    [("barley", .apadana)] := by decide

example : resolve ⟨1, .conceal, "pupil"⟩
    [⟨.action 1, "teacher", .observes true true, "pupil"⟩,
     ⟨.action 1, "friend", .observes false false, "pupil"⟩,
     ⟨.action 1, "pupil", .observes true false, "thief"⟩] =
    [("teacher", .apadana)] := by decide

example : resolve ⟨1, .give, "cow"⟩
    [⟨.action 1, "teacher", .plannedOwnership, "cow"⟩,
     ⟨.action 1, "boy", .plannedOwnership, "alms"⟩] =
    [("teacher", .sampradana)] := by decide

example : resolve ⟨1, .please, "sweet"⟩
    [⟨.action 1, "Devadatta", .likes, "sweet"⟩,
     ⟨.action 1, "sweet", .locatedAt, "path"⟩] =
    [("Devadatta", .sampradana)] := by decide

example : resolve ⟨1, .dhari, "borrower"⟩
    [⟨.action 1, "Devadatta", .lends 100 20, "borrower"⟩,
     ⟨.action 1, "other", .lends 100 100, "borrower"⟩,
     ⟨.action 1, "borrower", .locatedAt, "village"⟩] =
    [("Devadatta", .sampradana)] := by decide

example :
    let fs : List (Fact String) := [⟨.action 1, "agent", .resents, "Devadatta"⟩]
    resolve ⟨1, .hostile .krudh false, "agent"⟩ fs = [("Devadatta", .sampradana)] ∧
    resolve ⟨1, .hostile .krudh true, "agent"⟩ fs = [("Devadatta", .karman)] ∧
    resolve ⟨1, .hostile .druh true, "agent"⟩ fs = [("Devadatta", .karman)] := by
  decide

end Panini.Batch.B014
