import Panini.RuleExact
import Panini.Batch.B018
import Panini.Batch.B073
import Panini.Batch.B074

/-!
# Related nominal sources in 4.2

We follow the Kāśikāvṛtti in the Puṣpā transcription
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/ .
The headings agree with the pinned sūtrapāṭha after identifying
*cha ca* by its text. That transcription prints 2.4.28 for 4.2.28.
Supplementary proposals introduced by vaktavyam, iṣyate or
upasaṅkhyānam are separate unless explicitly included.

The queries are on the derivative branch of 4.1.82. The option of
expressing the original paraphrase instead belongs to that earlier
rule. The first argument in the **grammatical analysis** supplies the
nominal support, with its own case ending and a dependency on the
intended head. Word positions here are occurrence identifiers. They
need not be in surface order or denote distinct objects.

Every question concerns a single prescription. A general meaning
instruction licenses the ordinary aṇ proposal of 4.1.83 **before**
displacement by particular suffixes. The Kāśikā's yathāvihitam leaves
the final choice to the other provisions. An exception makes its
own proposal at the same site. Where the instruction offers a choice
we include the competing outcomes in the same query. The output is
the resulting stem and marked suffix pair at this stage. Deletion
by lup retains the identity of the underlying suffix. Independent
grading, gender, accent and exterior inflection are later operations.
Lexical keys are complete, sense-disambiguated citations in IAST,
including their underlying morphology, never a search for substrings.
-/

namespace Panini.Certified.Associations

open Batch
open B018 (Word)

/-! ## Applying the inherited instructions -/

structure Frame where
  source : Word
  focus : Nat
  arguments : List Nat
  dependencies : List (Nat × Nat)

/-- Find the nominated source, head and dependency and read its case
from the actual suP position. The source is a nominal base under 4.1.1. -/
def linked (f : Frame) (r : Fin 7) : Bool :=
  f.arguments.head? == some f.source.token && f.arguments.tail.contains f.focus &&
  f.source.token != f.focus && f.dependencies.contains (f.source.token,f.focus) &&
  B018.nominalRow f.source == some r

def Related (f : Frame) (r : Fin 7) : Prop :=
  (∃ xs, f.arguments = f.source.token :: xs ∧ f.focus ∈ xs) ∧
    f.source.token ≠ f.focus ∧ (f.source.token,f.focus) ∈ f.dependencies ∧
    ∃ i, f.source.ending = .sup i ∧ 3 * r.val ≤ i.val ∧ i.val < 3 * r.val + 3

private theorem triplet (w : Word) (r : Fin 7) :
    B018.nominalRow w = some r ↔
    ∃ i, w.ending = .sup i ∧ 3 * r.val ≤ i.val ∧ i.val < 3 * r.val + 3 := by
  rcases w with ⟨n,s,a⟩
  cases a with
  | sup i =>
    simp [B018.nominalRowSup, B018.caseAt]
    rw [Fin.ext_iff]
    change i.val / 3 = r.val ↔ _
    omega
  | _ => simp [B018.nominalRow, B018.classify]

theorem linked_iff (f : Frame) (r : Fin 7) : linked f r = true ↔ Related f r := by
  cases h : f.arguments <;> simp [linked, Related, h, triplet, and_assoc]

/-- The source, selected base, explicitly marked suffix and its
treatment. A stipulated form carries its own uninflected citation. -/
inductive Mode where
  | live | lup | stipulated (form : String)
  deriving DecidableEq, Repr

structure Mark where
  base : String
  suffix : String
  mode : Mode := .live
  deriving DecidableEq, Repr

variable {α : Type}

/-- Independent semantic features of the linked pair. -/
structure Query (α : Type) where
  frame : Frame
  facts : α
  answer : Nat × Mark

/-- The case in the paraphrase and a certified test of the meaning.
A case can depend on the perspective of a relation, as in 4.2.13. -/
structure Setting (α : Type) where
  row : α → Fin 7
  test : α → Bool
  meaning : α → Prop
  check : ∀ f, test f = true ↔ meaning f

abbrev Plan (α : Type) := String → α → List Mark
abbrev Law (α : Type) := String → α → Mark → Prop
abbrev Affixes (α : Type) := String → α → List String
abbrev RuleOf (α : Type) := String → α → String → Prop

def generate (s : Setting α) (plan : Plan α) (f : Frame) (a : α) : List (Nat × Mark) :=
  if linked f (s.row a) && s.test a then
    (plan f.source.stem a).map fun m => (f.source.token,m)
  else []

def applyPlan (s : Setting α) (p : Plan α) (q : Query α) :=
  (generate s p q.frame q.facts).contains q.answer

def Allows (s : Setting α) (law : Law α) (q : Query α) :=
  Related q.frame (s.row q.facts) ∧ s.meaning q.facts ∧
  q.answer.1 = q.frame.source.token ∧ law q.frame.source.stem q.facts q.answer.2

private theorem planIff (s : Setting α) (p : Plan α) (l : Law α)
    (h : ∀ k a m, m ∈ p k a ↔ l k a m) :
    ∀ q, applyPlan s p q = true ↔ Allows s l q := by
  rintro ⟨f,a,i,m⟩
  simp [applyPlan, generate, Allows, s.check, linked_iff, and_assoc, h,
    eq_comm (a := f.source.token)]
  exact fun _ _ => and_comm

def ordinary (p : Affixes α) : Plan α :=
  fun k a => (p k a).map fun t => ⟨k,t,.live⟩

def Attached (l : RuleOf α) : Law α :=
  fun k a m => m.base = k ∧ m.mode = .live ∧ l k a m.suffix

def offer (s : Setting α) (p : Affixes α) := applyPlan s (ordinary p)
def Permits (s : Setting α) (l : RuleOf α) := Allows s (Attached l)

private theorem offerIff (s : Setting α) (p : Affixes α) (l : RuleOf α)
    (h : ∀ k a t, t ∈ p k a ↔ l k a t) :
    ∀ q, offer s p q = true ↔ Permits s l q := by
  apply planIff
  rintro k a ⟨b,t,o⟩
  simp only [ordinary, List.mem_map, Mark.mk.injEq, Attached, h]
  constructor
  · rintro ⟨x,hx,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,hx⟩
  · rintro ⟨rfl,rfl,hx⟩
    exact ⟨_,hx,rfl,rfl,rfl⟩

def fromWords (keys suffixes : List String) : Affixes α :=
  fun k _ => if keys.contains k then suffixes else []

def generic (s : Setting α) := offer s (fun _ _ => ["aṇ"])
def Default (s : Setting α) := Permits s (fun _ _ t => t = "aṇ")

private theorem genericIff (s : Setting α) : ∀ q, generic s q = true ↔ Default s q := by
  apply offerIff
  intros
  simp

private def sample (k : String) (i : Fin 21) (a : α) (suffix : String)
    (mode : Mode := .live) (base : Option String := none) : Query α :=
  ⟨⟨⟨1,k,.sup i⟩,2,[1,2],[(1,2)]⟩,a,(1,⟨base.getD k,suffix,mode⟩)⟩

/-! ## Dyeing

The source supplies colour. An agent who dyes an object, an existing
natural resemblance, and an unchanged white original fail this test.
For śakala and kardama we include the additional aṇ forms explicitly
accepted in the Kāśikā under 4.2.2. The separate supplements beginning
with nīlī are outside the four-member rule.
-/

inductive Contribution where
  | colourant | worker | comparison | other
  deriving DecidableEq

structure Dye where
  contribution : Contribution
  before : String
  after : String

def dyeing : Setting Dye where
  row := fun _ => 2
  test d := d.contribution == .colourant && d.before == "white" && d.after != d.before
  meaning d := d.contribution = .colourant ∧ d.before = "white" ∧ d.after ≠ "white"
  check d := by
    simp [and_assoc]
    exact fun _ h => by rw [h]

private def red : Dye := ⟨.colourant,"white","red"⟩

-- coverage: 4.2.1 | exactDyeing | A linked instrumental dye changing white to another colour licenses the ordinary aṇ proposal.
-- reading: 4.2.1 | exactDyeing | Kāśikā takes rañj as changing a white original and rāga as the dye, before special suffixes | Source case and dependency, role in colouring, original and resulting colours in a common vocabulary | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactDyeing : RuleExact "4.2.1" (generic dyeing) (Default dyeing) := by
  exact ⟨genericIff _, ⟨sample "kaṣāya" 6 red "aṇ",by decide⟩,
    ⟨sample "devadatta" 6 {red with contribution := .worker} "aṇ",by decide⟩⟩

def coloured : Affixes Dye := fun k d =>
  fromWords ["lākṣā","rocanā","śakala","kardama"] ["ṭhak"] k d ++
  fromWords ["śakala","kardama"] ["aṇ"] k d

def ColourSuffix : RuleOf Dye := fun k _ t =>
  ((k = "lākṣā" ∨ k = "rocanā") ∧ t = "ṭhak") ∨
  ((k = "śakala" ∨ k = "kardama") ∧ (t = "aṇ" ∨ t = "ṭhak"))

-- coverage: 4.2.2 | exactFourDyes | Ṭhak for the four dyes and also aṇ for śakala and kardama, only in the dyeing construction.
-- reading: 4.2.2 | exactFourDyes | Kāśikā including the aṇ alternatives for the last two named dyes | Lexical identity of the dye, case, semantic link and actual colour transition | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactFourDyes :
    RuleExact "4.2.2" (offer dyeing coloured) (Permits dyeing ColourSuffix) := by
  refine ⟨offerIff _ _ _ ?_,⟨sample "kardama" 6 red "aṇ",by decide⟩,
    ⟨sample "rocanā" 6 red "aṇ",by decide⟩⟩
  intro k d t
  simp [coloured, fromWords, ColourSuffix, or_and_right, and_or_left,
    or_assoc, or_left_comm, or_comm]


/-! ## The time of a lunar conjunction

A nakṣatra name here denotes the moon near that asterism. Neither a
bare reference to the moon nor the converse, where the thing joined
is the moon itself, qualifies. A dvandva must have at least two members
and all must be mansions. A whole interval is the undifferentiated
day and night of the conjunction. A part identifies night, daytime,
a muhūrta or any other particular portion.

The pending mark, if present, is the actual suffix already introduced
for this construction. It is required only by the deletion operations.
For those operations we apply the explicit priority of 4.2.6 in the
Kāśikā. The choice of gender and number after lup is a separate step.
-/

inductive Celestial where
  | mansion (id : Nat) | moon | other
  deriving DecidableEq

inductive Basis where
  | single (x : Celestial)
  | coordination (x y : Celestial) (rest : List Celestial)
  | other
  deriving DecidableEq

inductive Span where
  | undivided | portion (id : Nat) | nonTemporal
  deriving DecidableEq

structure Conjunction where
  source : Basis
  lunarProximity : Bool
  time : Span
  name : Bool
  pending : Option String

def mansions : Basis → List Celestial
  | .single x => [x]
  | .coordination x y zs => x :: y :: zs
  | .other => []

def stellar : Celestial → Bool
  | .mansion _ => true
  | _ => false

def StarSource : Basis → Prop
  | .single x => ∃ i, x = .mansion i
  | .coordination x y zs => (∃ i, x = .mansion i) ∧ (∃ j, y = .mansion j) ∧
      ∀ z ∈ zs, ∃ n, z = .mansion n
  | .other => False

def joining : Setting Conjunction where
  row := fun _ => 2
  test a := !(mansions a.source).isEmpty && (mansions a.source).all stellar &&
    a.lunarProximity && a.time != .nonTemporal
  meaning a := StarSource a.source ∧ a.lunarProximity = true ∧
    (a.time = .undivided ∨ ∃ n, a.time = .portion n)
  check a := by
    have star (z : Celestial) : stellar z = true ↔ ∃ i, z = .mansion i := by
      cases z <;> simp [stellar]
    cases hs : a.source <;> cases ht : a.time <;>
      simp [mansions, StarSource, star, List.all_eq_true, and_assoc]

private def pusya : Conjunction :=
  ⟨.single (.mansion 1),true,.undivided,false,some "aṇ"⟩

private def starPair : Conjunction :=
  {pusya with source := .coordination (.mansion 2) (.mansion 3) []}

-- coverage: 4.2.3 | exactConjunction | A time associated with the moon near an instrumental mansion or group of mansions licenses the default affix.
-- reading: 4.2.3 | exactConjunction | Kāśikā on the indirect lunar reference of a particular nakṣatra and the time denoted by the derivative | Dependency, case, source constituents, proximity and temporal analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactConjunction : RuleExact "4.2.3" (generic joining) (Default joining) := by
  exact ⟨genericIff _, ⟨sample "puṣya" 6 pusya "aṇ",by decide⟩,
    ⟨sample "puṣya" 6 {pusya with time := .nonTemporal} "aṇ",by decide⟩⟩

def eraseIf (condition : String → Conjunction → Bool) : Plan Conjunction :=
  fun k a =>
    if (mansions a.source).length == 1 && condition k a then
      a.pending.toList.map fun t => ⟨k,t,.lup⟩
    else []

def Loss (qualifier : String → Conjunction → Prop) : Law Conjunction :=
  fun k a m => (∃ x, a.source = .single x) ∧ qualifier k a ∧
    a.pending = some m.suffix ∧ m.base = k ∧ m.mode = .lup

private theorem eraseIff (b : String → Conjunction → Bool)
    (p : String → Conjunction → Prop) (h : ∀ k a, b k a = true ↔ p k a) :
    ∀ q, applyPlan joining (eraseIf b) q = true ↔ Allows joining (Loss p) q := by
  apply planIff
  rintro k a ⟨w,t,m⟩
  have one : (mansions a.source).length = 1 ↔ ∃ x, a.source = .single x := by
    cases a.source <;> simp [mansions]
  cases e : a.pending <;>
    simp [eraseIf, Loss, e, h, one, and_assoc, and_left_comm, and_comm,
      eq_comm (b := w), eq_comm (b := t), eq_comm (b := m)]

def wholeTime := eraseIf (fun _ a => a.time == .undivided)
def WholeTime := Loss (fun _ a => a.time = .undivided)

-- coverage: 4.2.4 | exactUndivided | Mark the existing conjunction suffix as lup for an undifferentiated day and night, excluding the later dvandva case.
-- reading: 4.2.4 | exactUndivided | Kāśikā on the complete period and the priority given to cha by 4.2.6 | Analysis of the linked nominal and time span, selected prior suffix if any and proposed affix record | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactUndivided :
    RuleExact "4.2.4" (applyPlan joining wholeTime) (Allows joining WholeTime) := by
  exact ⟨eraseIff _ _ (by intros; simp),⟨sample "puṣya" 6 pusya "aṇ" .lup,by decide⟩,
    ⟨sample "rādhānurādhā" 6 starPair "aṇ" .lup,by decide⟩⟩

def namedTime := eraseIf fun k a =>
  a.name && a.time != .nonTemporal && a.time != .undivided &&
    ["śravaṇa","aśvattha"].contains k

def NamedTime := Loss fun k a =>
  (k = "śravaṇa" ∨ k = "aśvattha") ∧ (∃ n, a.time = .portion n) ∧ a.name = true

-- coverage: 4.2.5 | exactNamedTime | Lup extends to a named particular portion with śravaṇa or aśvattha.
-- reading: 4.2.5 | exactNamedTime | Kāśikā takes this as the special extension to a specified interval in conventional naming | Source as a mansion name, case, lunar proximity, named time, prior suffix and proposed result | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactNamedTime :
    RuleExact "4.2.5" (applyPlan joining namedTime) (Allows joining NamedTime) := by
  let day := {pusya with time := .portion 5, name := true}
  refine ⟨eraseIff _ _ ?_,⟨sample "śravaṇa" 6 day "aṇ" .lup,by decide +revert⟩,
    ⟨sample "śravaṇa" 6 {day with name := false} "aṇ" .lup,by decide +revert⟩⟩
  intro k a
  cases a.time <;> simp [and_comm]

def starSuffix : Affixes Conjunction :=
  fun _ a => if (mansions a.source).length > 1 then ["cha"] else []

def StarSuffix : RuleOf Conjunction := fun _ a t =>
  (∃ x y zs, a.source = .coordination x y zs) ∧ t = "cha"

-- coverage: 4.2.6 | exactStarPair | A dvandva of two or more mansion names takes visible cha for both whole and specified intervals.
-- reading: 4.2.6 | exactStarPair | Kāśikā excludes lup in favour of the later cha prescription even for aviśeṣa | Full coordination structure, stellar meanings, time and linked case support | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactStarPair :
    RuleExact "4.2.6" (offer joining starSuffix) (Permits joining StarSuffix) := by
  refine ⟨offerIff _ _ _ ?_,⟨sample "rādhānurādhā" 6 starPair "cha",by decide⟩,
    ⟨sample "puṣya" 6 pusya "cha",by decide⟩⟩
  intro k a t
  cases hs : a.source <;> simp [starSuffix, StarSuffix, mansions, hs]

/-! ## Revelation and covering -/

inductive Work where
  | saman | verse | other
  deriving DecidableEq

inductive Action where
  | discerned | performed | copied | other
  deriving DecidableEq

structure Vision where
  work : Work
  action : Action

def revelation : Setting Vision where
  row := fun _ => 2
  test v := (v.action,v.work) == (Action.discerned, Work.saman)
  meaning v := v.work = .saman ∧ v.action = .discerned
  check v := by simp [and_comm]

private def seen : Vision := ⟨.saman,.discerned⟩

-- coverage: 4.2.7 | exactRevelation | The instrumental seer of a sāman supplies the source for the ordinary proposal.
-- reading: 4.2.7 | exactRevelation | Kāśikā restricts the discerned work to sāman before local affix exceptions | Kind of work, relation of the source to it, nominal case and dependency | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactRevelation : RuleExact "4.2.7" (generic revelation) (Default revelation) := by
  exact ⟨genericIff _, ⟨sample "kruñca" 6 seen "aṇ",by decide⟩,
    ⟨sample "kruñca" 6 ⟨.verse,.discerned⟩ "aṇ",by decide⟩⟩

-- coverage: 4.2.8 | exactKali | Replace the default proposal by ḍhak from Kali in the sāman construction.
-- reading: 4.2.8 | exactKali | Kāśikā on Kali as the seer, excluding the wider agni and kali supplement across meanings | Lexeme, instrumental dependency and kind of revelation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactKali :
    RuleExact "4.2.8" (offer revelation (fromWords ["kali"] ["ḍhak"]))
      (Permits revelation (fun k _ t => k = "kali" ∧ t = "ḍhak")) := by
  exact ⟨offerIff _ _ _ (by intros; simp [fromWords]),
    ⟨sample "kali" 6 seen "ḍhak",by decide⟩,⟨sample "agni" 6 seen "ḍhak",by decide⟩⟩

-- coverage: 4.2.9 | exactVamadeva | Offer either marked suffix ḍyat or ḍya from Vāmadeva for the sāman he discerned.
-- reading: 4.2.9 | exactVamadeva | Kāśikā distinguishes the affixes even when their accentless surfaces coincide | Seer lexeme, instrumental dependency, work and action | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactVamadeva :
    RuleExact "4.2.9" (offer revelation (fromWords ["vāmadeva"] ["ḍyat","ḍya"]))
      (Permits revelation (fun k _ t => k = "vāmadeva" ∧ (t = "ḍya" ∨ t = "ḍyat"))) := by
  exact ⟨offerIff _ _ _ (by intros; simp [fromWords, or_comm]),
    ⟨sample "vāmadeva" 6 seen "ḍya",by decide⟩,⟨sample "vāmadeva" 6 seen "yat",by decide⟩⟩

inductive ObjectKind where
  | chariot | body | other
  deriving DecidableEq

inductive Covering where
  | wrapped | surrounded | other
  deriving DecidableEq

/-- Identifiers of all parts of this object and the parts wrapped
in this material. Surrounding a chariot with people does not wrap it. -/
structure Wrap where
  kind : ObjectKind
  action : Covering
  parts : List Nat
  wrapped : List Nat

def enclosure : Setting Wrap where
  row := fun _ => 2
  test w := w.kind == .chariot && w.action == .wrapped &&
    !w.parts.isEmpty && w.parts.all w.wrapped.contains
  meaning w := w.kind = .chariot ∧ w.action = .wrapped ∧ w.parts ≠ [] ∧
    (∀ i ∈ w.parts, i ∈ w.wrapped)
  check w := by simp [List.all_eq_true, and_assoc]

private def chariot : Wrap := ⟨.chariot,.wrapped,[1,2,3],[3,2,1]⟩

-- coverage: 4.2.10 | exactChariot | Propose aṇ from an instrumental wrapping every part of a chariot.
-- reading: 4.2.10 | exactChariot | Kāśikā on complete covering, explicitly distinguished from surrounding the vehicle | Object type, full inventory of parts, parts wrapped, manner and source dependency | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactChariot : RuleExact "4.2.10" (generic enclosure) (Default enclosure) := by
  exact ⟨genericIff _,⟨sample "vastra" 6 chariot "aṇ",by decide⟩,
    ⟨sample "vastra" 6 {chariot with wrapped := [1,3]} "aṇ",by decide⟩⟩

-- coverage: 4.2.11 | exactRoyalWrap | Ini from pāṇḍukambala as the full wrapping of a chariot.
-- reading: 4.2.11 | exactRoyalWrap | Kāśikā takes the cited lexeme as the special royal covering and blocks the ordinary aṇ here | Lexical identity in that sense, coverage of the chariot and related instrumental | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactRoyalWrap :
    RuleExact "4.2.11" (offer enclosure (fromWords ["pāṇḍukambala"] ["ini"]))
      (Permits enclosure (fun k _ t => k = "pāṇḍukambala" ∧ t = "ini")) := by
  exact ⟨offerIff _ _ _ (by intros; simp [fromWords]),
    ⟨sample "pāṇḍukambala" 6 chariot "ini",by decide⟩,
    ⟨sample "kambala" 6 chariot "ini",by decide⟩⟩

-- coverage: 4.2.12 | exactHides | The two hide terms dvaipa and vaiyāghra take añ in the same complete covering construction.
-- reading: 4.2.12 | exactHides | Kāśikā prescribes añ rather than aṇ for these animal products, maintaining the accent distinction | Hide lemma, actual covering, object type and related instrumental source | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactHides :
    RuleExact "4.2.12" (offer enclosure (fromWords ["dvaipa","vaiyāghra"] ["añ"]))
      (Permits enclosure (fun k _ t => (k = "dvaipa" ∨ k = "vaiyāghra") ∧ t = "añ")) := by
  exact ⟨offerIff _ _ _ (by intros; simp [fromWords]),
    ⟨sample "dvaipa" 6 chariot "añ",by decide⟩,
    ⟨sample "dvaipa" 6 chariot "aṇ",by decide⟩⟩


/-! ## The two perspectives on a first marriage

The first analysis in the Kāśikā assigns the accusative to kumārī
in describing her husband. In describing the bride it assigns her
nominative as the source of a derivative in the base's own sense.
It is the bride's first marriage in either case. The Tattvabodhinī
expressly leaves the husband's previous marriages unrestricted.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.13.htm
-/

structure Marriage where
  described : B073.Spouse
  takingInMarriage : Bool
  previousHusbands : List Nat
  previousWives : List Nat

def wedding : Setting Marriage where
  row x := if x.described == .husband then 1 else 0
  test x := x.takingInMarriage && x.previousHusbands.isEmpty
  meaning x := x.takingInMarriage = true ∧ ∀ n, n ∉ x.previousHusbands
  check x := by
    simp only [Bool.and_eq_true, List.isEmpty_iff]
    apply and_congr_right'
    constructor
    · intro empty n
      simp [empty]
    · intro h
      cases hx : x.previousHusbands with
      | nil => rfl
      | cons i _ => exact False.elim (h i (by simp [hx]))

def partners : Plan Marriage := fun k a =>
  if k == "kumārī" then
    let w := if a.described == .wife then "kaumārī" else "kaumāra"
    [⟨k,"aṇ",.stipulated w⟩]
  else []

def Partner : Law Marriage := fun k a m =>
  k = "kumārī" ∧ m.base = k ∧ m.suffix = "aṇ" ∧
    ((a.described = .husband ∧ m.mode = .stipulated "kaumāra") ∨
     (a.described = .wife ∧ m.mode = .stipulated "kaumārī"))

private def firstMarriage : Marriage := ⟨.husband,true,[],[8]⟩

-- coverage: 4.2.13 | exactMarriage | Kaumāra or kaumārī from kumārī with aṇ, using the accusative for her husband and the nominative for herself at her first marriage.
-- reading: 4.2.13 | exactMarriage | Kāśikā first analysis of the stipulation with Tattvabodhinī on whose marriage history matters | Spouse described, marital relation, prior husbands and wives and related nominal support | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.13.htm
theorem exactMarriage :
    RuleExact "4.2.13" (applyPlan wedding partners) (Allows wedding Partner) := by
  refine ⟨planIff _ _ _ ?_,
    ⟨sample "kumārī" 3 firstMarriage "aṇ" (.stipulated "kaumāra"),by decide⟩,
    ⟨sample "kumārī" 3 {firstMarriage with previousHusbands := [3]}
       "aṇ" (.stipulated "kaumāra"),by decide⟩⟩
  rintro k a ⟨b,t,m⟩
  cases h : a.described <;> simp [partners, Partner, h]

example :
    let a := {firstMarriage with described := B073.Spouse.wife}
    applyPlan wedding partners (sample "kumārī" 0 a "aṇ" (.stipulated "kaumārī")) = true ∧
    applyPlan wedding partners (sample "kumārī" 3 a "aṇ" (.stipulated "kaumārī")) = false :=
  by decide

/-! ## Locative sources through 4.2.20

For 4.2.14 we follow the Kāśikā's bhuktocchiṣṭam and the Tattvabodhinī
on a portion remaining and deposited in the vessel. The locative is
that of depositing, not of taking away from a source.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.14.htm
-/

inductive Receptacle where
  | vessel | hand | other
  deriving DecidableEq

inductive Portion where
  | mealRemainder | originalSupply | other
  deriving DecidableEq

structure Serving where
  receptacle : Receptacle
  portion : Portion
  deposited : Bool

def settingAside : Setting Serving where
  row := fun _ => 6
  test x := x.deposited &&
    (x.receptacle,x.portion) == (Receptacle.vessel, Portion.mealRemainder)
  meaning x := x.receptacle = .vessel ∧ x.deposited = true ∧ x.portion = .mealRemainder
  check x := by simp [and_left_comm]

private def remainder : Serving := ⟨.vessel,.mealRemainder,true⟩

-- coverage: 4.2.14 | exactServing | The vessel in which a remainder of a meal is set aside licenses the ordinary aṇ proposal from the locative.
-- reading: 4.2.14 | exactServing | Kāśikā on uddhṛta, with Tattvabodhinī on the locus of putting down the remainder | Source as vessel or other support, portion, deposition, case and link | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.14.htm
theorem exactServing :
    RuleExact "4.2.14" (generic settingAside) (Default settingAside) := by
  exact ⟨genericIff _,⟨sample "śarāva" 20 remainder "aṇ",by decide⟩,
    ⟨sample "pāṇi" 18 {remainder with receptacle := .hand} "aṇ",by decide⟩⟩

inductive Obligation where
  | prescribedObservance | habit | incidental
  deriving DecidableEq

structure Sleep where
  sleeper : Nat
  sleepingOnSource : Bool
  vows : List (Nat × Obligation)

def observance : Setting Sleep where
  row := fun _ => 6
  test x := x.sleepingOnSource &&
    x.vows.any (fun e => e.1 == x.sleeper && e.2 == .prescribedObservance)
  meaning x := (x.sleeper,.prescribedObservance) ∈ x.vows ∧ x.sleepingOnSource = true
  check x := by
    rw [and_comm]
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    apply and_congr_right'
    constructor
    · rintro ⟨e,he,h₁,h₂⟩
      simpa [← h₁, ← h₂] using he
    · exact fun h => ⟨_,h,rfl,rfl⟩

/-- Each obligation is a reading of the sleeping practice itself.
Sleeper is the referent of the proposed derivative, distinct from
the grammatical position at which it is expressed. -/
private def monk : Sleep := ⟨5,true,[(5,.prescribedObservance)]⟩

-- coverage: 4.2.15 | exactSleeper | Locative sthaṇḍila describes the sleeper when sleeping there is a prescribed observance for that person.
-- reading: 4.2.15 | exactSleeper | Kāśikā requires a scripturally prescribed restraint expressed by the whole rather than an incidental act of sleep | Source lexical identity, associated sleeper and interpretations of that practice indexed by person | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactSleeper :
    RuleExact "4.2.15" (offer observance (fromWords ["sthaṇḍila"] ["aṇ"]))
      (Permits observance (fun k _ t => k = "sthaṇḍila" ∧ t = "aṇ")) := by
  exact ⟨offerIff _ _ _ (by intros; simp [fromWords]),
    ⟨sample "sthaṇḍila" 18 monk "aṇ",by decide⟩,
    ⟨sample "sthaṇḍila" 18 {monk with sleeper := 7} "aṇ",by decide⟩⟩

/-- Bhakṣa is the culinary class described at 4.2.16, including
the preparation of yavāgū exemplified at 4.2.20. The locative can
name a vessel, spit or medium. In particular the curd of 4.2.18
is the substrate, while salt or another substance improves the food.
An instrumental for the improving agent belongs to another rule. -/
inductive Product where
  | bhaksa | otherFood | nonFood
  deriving DecidableEq

inductive ContributionToFood where
  | locus | enhancingAgent | other
  deriving DecidableEq

structure Preparation where
  product : Product
  improvement : Bool
  sourceFunction : ContributionToFood

def cooking : Setting Preparation where
  row := fun _ => 6
  test x := x.improvement &&
    (x.sourceFunction,x.product) == (ContributionToFood.locus, Product.bhaksa)
  meaning x := x.product = .bhaksa ∧ x.sourceFunction = .locus ∧ x.improvement = true
  check x := by simp [and_assoc, and_comm, and_left_comm]

private def food : Preparation := ⟨.bhaksa,true,.locus⟩

-- coverage: 4.2.16 | exactFood | A locative support of an improving preparation of bhakṣa licenses the ordinary aṇ proposal.
-- reading: 4.2.16 | exactFood | Kāśikā takes saṃskāra as imparting an excellence and continues the locative through milk in 4.2.20 | Food class, effect of preparation, function of the source and its case analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactFood : RuleExact "4.2.16" (generic cooking) (Default cooking) := by
  exact ⟨genericIff _, ⟨sample "bhrāṣṭra" 18 food "aṇ",by decide⟩,
    ⟨sample "puṣpapuṭa" 18 {food with product := .nonFood} "aṇ",by decide⟩⟩

-- coverage: 4.2.17 | exactSpit | Śūla and ukhā in the locative give yat for food prepared on or in them.
-- reading: 4.2.17 | exactSpit | Kāśikā continues the restriction to prepared bhakṣa on both lexical bases | Preparation and medium analysis, linked case and entire lexical citation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactSpit :
    RuleExact "4.2.17" (offer cooking (fromWords ["śūla","ukhā"] ["yat"]))
      (Permits cooking (fun k _ t => (k = "śūla" ∨ k = "ukhā") ∧ t = "yat")) := by
  exact ⟨offerIff _ _ _ (by intros; simp [fromWords]),
    ⟨sample "śūla" 18 food "yat",by decide⟩,
    ⟨sample "ukhā" 18 {food with product := .nonFood} "yat",by decide⟩⟩

-- coverage: 4.2.18 | exactCurd | Dadhi as the medium of preparation in the locative gives ṭhak.
-- reading: 4.2.18 | exactCurd | Kāśikā distinguishes preparation in curd from instrumental preparation by it | Role of the material, preparation of the food, linked case and lemma | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactCurd :
    RuleExact "4.2.18" (offer cooking (fromWords ["dadhi"] ["ṭhak"]))
      (Permits cooking (fun k _ t => k = "dadhi" ∧ t = "ṭhak")) := by
  exact ⟨offerIff _ _ _ (by intros; simp [fromWords]),
    ⟨sample "dadhi" 18 food "ṭhak",by decide⟩,
    ⟨sample "dadhi" 6 {food with sourceFunction := .enhancingAgent} "ṭhak",by decide⟩⟩

-- coverage: 4.2.19 | exactButtermilk | Udaśvit retains both ṭhak and the alternative aṇ as a locative medium of preparation.
-- reading: 4.2.19 | exactButtermilk | Kāśikā carries ṭhak from dadhi and restores the ordinary aṇ on declining it | Lexeme and linked case, role, effect of preparation and food class | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactButtermilk :
    RuleExact "4.2.19" (offer cooking (fromWords ["udaśvit"] ["ṭhak","aṇ"]))
      (Permits cooking (fun k _ t => k = "udaśvit" ∧ (t = "aṇ" ∨ t = "ṭhak"))) := by
  exact ⟨offerIff _ _ _ (by intros; simp [fromWords, or_comm]),
    ⟨sample "udaśvit" 18 food "aṇ",by decide⟩,
    ⟨sample "udaśvit" 18 food "yat",by decide⟩⟩

-- coverage: 4.2.20 | exactMilk | Kṣīra as the medium gives ḍhañ in the prepared-food sense.
-- reading: 4.2.20 | exactMilk | Kāśikā explicitly retains bhakṣa here, exemplifying gruel, without the wider unrestricted interpretation | Lexeme and linked case, role of the milk and class of the improved product | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactMilk :
    RuleExact "4.2.20" (offer cooking (fromWords ["kṣīra"] ["ḍhañ"]))
      (Permits cooking (fun k _ t => k = "kṣīra" ∧ t = "ḍhañ")) := by
  exact ⟨offerIff _ _ _ (by intros; simp [fromWords]),
    ⟨sample "kṣīra" 18 food "ḍhañ",by decide⟩,
    ⟨sample "kṣīra" 18 food "ṭhak",by decide⟩⟩


/-! ## Full-moon names

The source is the nominative full moon, not the containing interval.
The Kāśikā identifies only calendar months, half-months and years as
the things named, excluding a wage month and a mere group of nights.
The name is the conventional designation of the whole period. We
compare the full moon's date with the dates of that particular period.
As in B073 the key for aśvattha is the lexical citation, including
its feminine name use. Kārttikī follows the spelling of the pinned text.
-/

inductive Phase where
  | full | newMoon | other
  deriving DecidableEq

inductive Period where
  | month | halfMonth | year | wageMonth | other
  deriving DecidableEq

inductive Use where
  | name | description
  deriving DecidableEq

structure Calendar where
  moon : Phase
  date : Nat
  interval : Period
  days : List Nat
  usage : Use

def naming : Setting Calendar where
  row := fun _ => 0
  test x := x.moon == .full && x.days.contains x.date && x.usage == .name &&
    [Period.month,.halfMonth,.year].contains x.interval
  meaning x := (x.interval = .month ∨ x.interval = .halfMonth ∨ x.interval = .year) ∧
    x.usage = .name ∧ x.moon = .full ∧ x.date ∈ x.days
  check x := by simp [and_assoc, and_left_comm, and_comm]

private def namedMonth : Calendar :=
  ⟨.full,15,.month,List.range 30,.name⟩

-- coverage: 4.2.21 | exactCalendar | A nominative full moon within a month, half-month or year licenses the ordinary proposal for a conventional name of that interval.
-- reading: 4.2.21 | exactCalendar | Kāśikā takes iti and saṃjñā to require established naming use, excluding wage months and arbitrary spans | Phase and date, grammatical dependency, interval class and contents and conventional use | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactCalendar :
    RuleExact "4.2.21" (generic naming) (Default naming) := by
  exact ⟨genericIff _,⟨sample "pauṣī" 0 namedMonth "aṇ",by decide⟩,
    ⟨sample "pauṣī" 0 {namedMonth with interval := .wageMonth} "aṇ",by decide⟩⟩

-- coverage: 4.2.22 | exactTwoMoons | Āgrahāyaṇī and aśvattha take ṭhak in the full-moon naming construction.
-- reading: 4.2.22 | exactTwoMoons | Kāśikā carries all of 4.2.21 and supersedes the normal aṇ here | Full-moon lexeme, date, conventional interval use, nominative source and dependency | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactTwoMoons :
    RuleExact "4.2.22" (offer naming (fromWords ["āgrahāyaṇī","aśvattha"] ["ṭhak"]))
      (Permits naming (fun k _ t => (k = "āgrahāyaṇī" ∨ k = "aśvattha") ∧ t = "ṭhak")) := by
  exact ⟨offerIff _ _ _ (by intros; simp [fromWords]),
    ⟨sample "āgrahāyaṇī" 0 namedMonth "ṭhak",by decide⟩,
    ⟨sample "aśvattha" 0 {namedMonth with date := 35} "ṭhak",by decide⟩⟩

def AlternativeMoon : RuleOf Calendar := fun k _ t =>
  (k = "phālgunī" ∨ k = "śravaṇā" ∨ k = "kārttikī" ∨ k = "caitrī") ∧
  (t = "aṇ" ∨ t = "ṭhak")

-- coverage: 4.2.23 | exactFourMoons | Four further full-moon names permit ṭhak alongside aṇ for the periods named after them.
-- reading: 4.2.23 | exactFourMoons | Kāśikā interprets vibhāṣā relative to the ordinary aṇ for each of the four sources | Lexical identity, date, phase, conventional name use, nominal case and link | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactFourMoons :
    RuleExact "4.2.23" (offer naming (fromWords B073.optionalMoons ["ṭhak","aṇ"]))
      (Permits naming AlternativeMoon) := by
  exact ⟨offerIff _ _ _ (by intros; simp [fromWords, B073.optionalMoons, AlternativeMoon, or_comm]),
    ⟨sample "phālgunī" 0 namedMonth "aṇ",by decide⟩,
    ⟨sample "caitrī" 0 {namedMonth with usage := .description} "ṭhak",by decide⟩⟩

/-! ## A deity of an offering or mantra

The relationship is expressed by a nominative source and a genitive
sense for the target. The repeated sā ends the naming condition.
In the Kāśikā the deity is the sacrificial recipient, with an extension
to the one praised in a mantra. Mere ownership, family connections
and the additional derivation by comparison are different grounds.

Ka is the name of Prajāpati. At 4.2.25 its final vowel becomes i
**with** aṇ. For 4.2.27–28 the names aponapāt and apānnapāt similarly
have stipulated forms aponaptṛ and apānnaptṛ with their affixes.
See also https://sanskritvidya.com/panini/4/2/25 .
We retain the nasal assimilation used in B073. The split into two
rules avoids matching one name to just one affix. The separate
supplements to 4.2.28 concern further bases.
-/

inductive Link where
  | recipient | objectOfPraise | owner | kin | other
  deriving DecidableEq

inductive Subject where
  | sacrifice | mantra | other
  deriving DecidableEq

structure Religion where
  role : Link
  subject : Subject

def deityTest (x : Religion) : Bool :=
  [(Link.recipient,Subject.sacrifice),(.objectOfPraise,.mantra)].contains (x.role,x.subject)

def Devata (x : Religion) :=
  (x.subject = .sacrifice ∧ x.role = .recipient) ∨
  (x.subject = .mantra ∧ x.role = .objectOfPraise)

def deity : Setting Religion where
  row := fun _ => 0
  test := deityTest
  meaning := Devata
  check x := by simp [deityTest, Devata, and_comm]

private def rite : Religion := ⟨.recipient,.sacrifice⟩
private def verse : Religion := ⟨.objectOfPraise,.mantra⟩

-- coverage: 4.2.24 | exactDeity | The sacrificial recipient or one praised in a mantra supplies the nominative source for the ordinary deity proposal.
-- reading: 4.2.24 | exactDeity | Kāśikā includes mantra praise by extension and drops the full-moon naming condition | Subject to be described, interpreted relationship, dependency and nominal case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactDeity : RuleExact "4.2.24" (generic deity) (Default deity) := by
  exact ⟨genericIff _,⟨sample "indra" 0 verse "aṇ",by decide⟩,
    ⟨sample "indra" 0 ⟨.owner,.sacrifice⟩ "aṇ",by decide⟩⟩

def kaStep : Plan Religion := fun k _ =>
  if k == "ka" then [⟨B073.attachedBase k .«aṇ»,"aṇ",.live⟩] else []

def FromKa : Law Religion := fun k _ m =>
  k = "ka" ∧ m.base = "ki" ∧ m.suffix = "aṇ" ∧ m.mode = .live

-- coverage: 4.2.25 | exactKa | In the deity relation Ka becomes ki together with the affix aṇ.
-- reading: 4.2.25 | exactKa | Kāśikā construes the i substitution in conjunction with the affix, before vṛddhi | Lexical key ka for Prajāpati, case support, kind of subject and relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactKa :
    RuleExact "4.2.25" (applyPlan deity kaStep) (Allows deity FromKa) := by
  refine ⟨planIff _ _ _ ?_, ⟨sample "ka" 0 rite "aṇ" .live (some "ki"),by decide⟩,
    ⟨sample "ka" 0 rite "aṇ",by decide⟩⟩
  rintro k a ⟨b,t,m⟩
  by_cases h : k = "ka" <;> simp [kaStep, FromKa, h, B073.attachedBase]

-- coverage: 4.2.26 | exactSukra | Śukra in the deity construction gives ghan with its final marker.
-- reading: 4.2.26 | exactSukra | Kāśikā replaces the ordinary aṇ only from the cited lexical source | Lexical identity, related nominative, role and subject | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactSukra :
    RuleExact "4.2.26" (offer deity (fromWords ["śukra"] ["ghan"]))
      (Permits deity (fun k _ t => k = "śukra" ∧ t = "ghan")) := by
  exact ⟨offerIff _ _ _ (by intros; simp [fromWords]),
    ⟨sample "śukra" 0 rite "ghan",by decide⟩,⟨sample "śukra" 0 rite "gha",by decide⟩⟩

def waterPlan (useCha : Bool) : Plan Religion := fun k _ =>
  if B073.waters.contains k then
    let options := if useCha then [B073.Affix.gha,.cha] else [.gha]
    options.map fun t => ⟨B073.attachedBase k t, if t == .cha then "cha" else "gha", .live⟩
  else []

def Water (also : Bool) : Law Religion := fun k _ m =>
  ((k = "aponapāt" ∧ m.base = "aponaptṛ") ∨
    (k = "apānnapāt" ∧ m.base = "apānnaptṛ")) ∧
    (m.suffix = "gha" ∨ also = true ∧ m.suffix = "cha") ∧ m.mode = .live

private theorem waters (c : Bool) :
    ∀ q, applyPlan deity (waterPlan c) q = true ↔ Allows deity (Water c) q := by
  apply planIff
  rintro k a ⟨b,t,m⟩
  by_cases h : k = "aponapāt"
  · cases c <;> simp [waterPlan, B073.waters, Water, h, B073.attachedBase, and_or_left,
      or_and_right, and_assoc, and_left_comm, and_comm]
  by_cases g : k = "apānnapāt" <;> cases c <;>
    simp [waterPlan, B073.waters, Water, h, g, B073.attachedBase, and_or_left,
      or_and_right, and_assoc, and_left_comm, and_comm]

-- coverage: 4.2.27 | exactWaterGha | Both water-deity names acquire their respective naptṛ bases and gha.
-- reading: 4.2.27 | exactWaterGha | Kāśikā's stipulated base change at affixation, prior to the addition of cha | Underlying deity name in nasal-assimilated spelling, nominal case, role and subject | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactWaterGha :
    RuleExact "4.2.27" (applyPlan deity (waterPlan false)) (Allows deity (Water false)) := by
  exact ⟨waters _,⟨sample "aponapāt" 0 rite "gha" .live (some "aponaptṛ"),by decide⟩,
    ⟨sample "apānnapāt" 0 rite "gha",by decide⟩⟩

-- coverage: 4.2.28 | exactWaterCha | Add cha to gha for each water-deity name with the respective change to naptṛ.
-- reading: 4.2.28 | exactWaterCha | Kāśikā on cha ca and avoidance of one-to-one pairing, excluding the separately proposed additions | Underlying deity name, case, dependency and interpretation of the subject | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactWaterCha :
    RuleExact "4.2.28" (applyPlan deity (waterPlan true)) (Allows deity (Water true)) := by
  exact ⟨waters _,⟨sample "apānnapāt" 0 rite "cha" .live (some "apānnaptṛ"),by decide⟩,
    ⟨sample "aponapāt" 0 rite "cha" .live (some "apānnaptṛ"),by decide⟩⟩

-- coverage: 4.2.29 | exactMahendra | Mahendra offers all three of gha, aṇ and cha in the deity relation.
-- reading: 4.2.29 | exactMahendra | Kāśikā takes ca to add cha to the two expressly named suffixes | Mahendra lexeme, related nominative source, subject and role | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactMahendra :
    RuleExact "4.2.29" (offer deity (fromWords ["mahendra"] ["gha","aṇ","cha"]))
      (Permits deity (fun k _ t => k = "mahendra" ∧
        (t = "aṇ" ∨ t = "cha" ∨ t = "gha"))) := by
  exact ⟨offerIff _ _ _ (by intros; simp [fromWords, or_comm, or_assoc, or_left_comm]),
    ⟨sample "mahendra" 0 rite "cha",by decide⟩,⟨sample "mahendra" 0 rite "ghan",by decide⟩⟩

-- coverage: 4.2.30 | exactSoma | Soma in the deity construction gives ṭyaṇ, preserving both markers.
-- reading: 4.2.30 | exactSoma | Kāśikā includes a sūkta or ṛc and distinguishes the ṭ and ṇ markers | Soma as deity, subject of the adjective, case support and interpreted relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactSoma :
    RuleExact "4.2.30" (offer deity (fromWords ["soma"] ["ṭyaṇ"]))
      (Permits deity (fun k _ t => k = "soma" ∧ t = "ṭyaṇ")) := by
  exact ⟨offerIff _ _ _ (by intros; simp [fromWords]),
    ⟨sample "soma" 0 verse "ṭyaṇ",by decide⟩,⟨sample "soma" 0 verse "ya",by decide⟩⟩


def Four : RuleOf Religion := fun k _ t =>
  (k = "vāyu" ∨ k = "ṛtu" ∨ k = "pitṛ" ∨ k = "uṣas") ∧ t = "yat"

-- coverage: 4.2.31 | exactFourGods | Vāyu, ṛtu, pitṛ and uṣas take yat in the deity construction.
-- reading: 4.2.31 | exactFourGods | Kāśikā's four cited stems, with pitṛ interpreted as the divine Fathers in this use | Deity identity, manner of relation, associated target and nominative source | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactFourGods :
    RuleExact "4.2.31" (offer deity (fromWords B073.four ["yat"])) (Permits deity Four) := by
  exact ⟨offerIff _ _ _ (by intros; simp [fromWords, Four, B073.four]),
    ⟨sample "pitṛ" 2 rite "yat",by decide⟩,⟨sample "pitṛ" 2 ⟨.kin,.other⟩ "yat",by decide⟩⟩

def Six : RuleOf Religion := fun k _ t =>
  (k = "dyāvāpṛthivī" ∨ k = "śunāsīra" ∨ k = "marutvat" ∨
    k = "agnīṣoma" ∨ k = "vāstoṣpati" ∨ k = "gṛhamedha") ∧
    (t = "yat" ∨ t = "cha")

-- coverage: 4.2.32 | exactSixGods | Each of the six names including the joint deity names takes both cha and yat.
-- reading: 4.2.32 | exactSixGods | Kāśikā carries yat by ca, without distributing the two affixes over different bases | Complete lexical identities, including dual subjects, as well as role, dependency and case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactSixGods :
    RuleExact "4.2.32" (offer deity (fromWords B073.six ["cha","yat"])) (Permits deity Six) := by
  exact ⟨offerIff _ _ _ (by intros; simp [fromWords, Six, B073.six, or_comm]),
    ⟨sample "dyāvāpṛthivī" 1 rite "yat",by decide⟩,
    ⟨sample "agnīṣoma" 1 rite "gha",by decide⟩⟩

-- coverage: 4.2.33 | exactAgni | Agni as the deity takes ḍhak.
-- reading: 4.2.33 | exactAgni | Kāśikā on Agni in the deity sense, treating the wider agni and kali provision separately | Lexeme, associated subject, role analysis, case and dependency | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactAgni :
    RuleExact "4.2.33" (offer deity (fromWords ["agni"] ["ḍhak"]))
      (Permits deity (fun k _ t => k = "agni" ∧ t = "ḍhak")) := by
  exact ⟨offerIff _ _ _ (by intros; simp [fromWords]),
    ⟨sample "agni" 0 rite "ḍhak",by decide⟩,⟨sample "agni" 0 rite "aṇ",by decide⟩⟩

/-! ## Transferring another prescription

For both 4.2.34 and 4.2.46, vat transfers the affixes with all their
source qualifications. The input is an independent lexicon of actual
analyses in the comparison meanings (4.3.11ff. or the dharma extension
at 4.3.126ff.). Qualifications identify the full set of conditions on
the base, such as a particular lexical reading. An entry is a result
in that comparison sense, never an instruction for a deity or collective.
We select only analyses of that same qualified source and that same
comparison sense, preserving all the marked suffix alternatives.
This does not implement the rules of 4.3 themselves.
-/

inductive Comparison where
  | occurringIn | schoolPractice | other
  deriving DecidableEq

structure Evidence where
  kind : Comparison
  key : String
  conditions : Nat
  suffix : String
  deriving DecidableEq

structure Catalogue where
  conditions : Nat
  evidence : List Evidence

def transfer (which : Comparison) (c : Catalogue) (key : String) : List String :=
  c.evidence.filterMap fun e =>
    if e.kind == which && e.key == key && e.conditions == c.conditions then
      some e.suffix
    else none

def Parallel (which : Comparison) (c : Catalogue) (k t : String) : Prop :=
  (⟨which,k,c.conditions,t⟩ : Evidence) ∈ c.evidence

private theorem transferIff (w : Comparison) (c : Catalogue) (k t : String) :
    t ∈ transfer w c k ↔ Parallel w c k t := by
  simp only [transfer, List.mem_filterMap, Parallel]
  constructor
  · rintro ⟨⟨i,v,s,x⟩,h,e⟩
    simp at e
    rcases e with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
    exact h
  · exact fun h => ⟨_,h,by simp⟩

inductive TimeMeaning where
  | particularInterval | nonTemporal
  deriving DecidableEq

structure Temporal where
  relation : Religion
  reading : TimeMeaning
  parallels : Catalogue

def divineTime : Setting Temporal where
  row := fun _ => 0
  test x := x.reading == .particularInterval && deity.test x.relation
  meaning x := Devata x.relation ∧ x.reading = .particularInterval
  check x := by simp [deity.check, show deity.meaning = Devata from rfl, and_comm]

private def times : Temporal :=
  ⟨rite,.particularInterval,⟨1,[⟨.occurringIn,"māsa",1,"ṭhañ"⟩,
    ⟨.occurringIn,"prāvṛṣ",1,"eṇya"⟩]⟩⟩

-- coverage: 4.2.34 | exactDivineTime | For a time term used as a deity, transfer precisely the marked suffixes of that same source under bhava.
-- reading: 4.2.34 | exactDivineTime | Kāśikā and Tattvabodhinī take vat to require matching all conditions on the base | Qualified time lexeme, deity relation and independently supplied affix analyses for the comparison senses | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.34.htm
theorem exactDivineTime :
    RuleExact "4.2.34"
      (offer divineTime (fun k f => transfer .occurringIn f.parallels k))
      (Permits divineTime (fun k f t => Parallel .occurringIn f.parallels k t)) := by
  exact ⟨offerIff _ _ _ (fun _ _ _ => transferIff _ _ _ _),
    ⟨sample "prāvṛṣ" 0 times "eṇya",by decide⟩,
    ⟨sample "prāvṛṣ" 0 times "ṭhañ",by decide⟩⟩

-- coverage: 4.2.35 | exactTwoGods | Mahārāja and proṣṭhapada in the deity sense take ṭhañ.
-- reading: 4.2.35 | exactTwoGods | Kāśikā on the last deity prescription, treating the navayajña and pūrṇamāsa additions in other meanings separately | Deity identity in context, case dependency and associated subject | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactTwoGods :
    RuleExact "4.2.35" (offer deity (fromWords ["mahārāja","proṣṭhapada"] ["ṭhañ"]))
      (Permits deity (fun k _ t => (k = "mahārāja" ∨ k = "proṣṭhapada") ∧ t = "ṭhañ")) := by
  exact ⟨offerIff _ _ _ (by intros; simp [fromWords]),
    ⟨sample "mahārāja" 0 rite "ṭhañ",by decide⟩,
    ⟨sample "proṣṭhapada" 0 rite "ṭhak",by decide⟩⟩

/-! ## Stipulated kin terms

Use the Kāśikā's marked suffix analysis, including ṣit when the
referent is the mother of one of the parents. The mark [ṣit] below
is a feature of ḍāmahac and explains the later feminine in ī.
For the alternative mahac analysis see the Tattvabodhinī under
4.2.34. Lexical pitr̥ and mātr̥ here name a particular parent.
A link reads *the second individual is the stated relative of the
first*. We query the relative of that parent in the genitive.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.36.htm
-/

inductive Kin where
  | brother | father | mother | other
  deriving DecidableEq

structure Family where
  parent : Nat
  relative : Nat
  links : List (Nat × Nat × Kin)

def family : Setting Family where
  row := fun _ => 5
  test x := x.parent != x.relative
  meaning x := x.parent ≠ x.relative
  check _ := by simp

def kinTerm (s : String) (r : Kin) : Option Mark :=
  if !["pitṛ","mātṛ"].contains s then none else
  let short := s.dropRight 1
  match r with
  | .brother =>
    if s == "pitṛ" then some ⟨s,"vyat",.stipulated (s ++ "vya")⟩
    else some ⟨s,"ḍulac",.stipulated (short ++ "ula")⟩
  | .father => some ⟨s,"ḍāmahac",.stipulated (short ++ "āmaha")⟩
  | .mother => some ⟨s,"ḍāmahac[ṣit]",.stipulated (short ++ "āmahī")⟩
  | .other => none

def kinship : Plan Family := fun s x =>
  x.links.filterMap fun e =>
    if e.1 == x.parent && e.2.1 == x.relative then kinTerm s e.2.2 else none

def Stipulation (k : String) (r : Kin) (m : Mark) : Prop :=
  (k = "pitṛ" ∧
    ((r = .brother ∧ m = ⟨"pitṛ","vyat",.stipulated "pitṛvya"⟩) ∨
     (r = .father ∧ m = ⟨"pitṛ","ḍāmahac",.stipulated "pitāmaha"⟩) ∨
     (r = .mother ∧ m = ⟨"pitṛ","ḍāmahac[ṣit]",.stipulated "pitāmahī"⟩))) ∨
  (k = "mātṛ" ∧
    ((r = .brother ∧ m = ⟨"mātṛ","ḍulac",.stipulated "mātula"⟩) ∨
     (r = .father ∧ m = ⟨"mātṛ","ḍāmahac",.stipulated "mātāmaha"⟩) ∨
     (r = .mother ∧ m = ⟨"mātṛ","ḍāmahac[ṣit]",.stipulated "mātāmahī"⟩)))

def Relative : Law Family := fun k x m =>
  ∃ r, (x.parent,x.relative,r) ∈ x.links ∧ Stipulation k r m

private theorem kinIff (k : String) (r : Kin) (m : Mark) :
    kinTerm k r = some m ↔ Stipulation k r m := by
  by_cases h : k = "pitṛ"
  · subst k
    cases r <;> simp [kinTerm, Stipulation, eq_comm (b := m)] <;> rfl
  by_cases g : k = "mātṛ"
  · subst k
    cases r <;> simp [kinTerm, Stipulation, eq_comm (b := m)] <;> rfl
  simp [kinTerm, Stipulation, h, g]

private def relatives : Family := ⟨3,4,[(3,4,.brother),(3,5,.mother)]⟩

-- coverage: 4.2.36 | exactKin | Derive the two uncle names and four grandparent names with their affixes from genitive pitṛ and mātṛ.
-- reading: 4.2.36 | exactKin | Kāśikā's nipātana with vyat, ḍulac and ḍāmahac including its ṣit variant for a grandmother | Source and target persons, parental lexeme, grammatical case, kinship links and proposed marked form | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactKin :
    RuleExact "4.2.36" (applyPlan family kinship) (Allows family Relative) := by
  refine ⟨planIff _ _ _ ?_,
    ⟨sample "mātṛ" 15 relatives "ḍulac" (.stipulated "mātula"),by decide⟩,
    ⟨sample "pitṛ" 15 relatives "ḍulac" (.stipulated "mātula"),by decide⟩⟩
  intro k x m
  simp only [kinship, List.mem_filterMap, Relative]
  constructor
  · rintro ⟨⟨i,j,r⟩,h,e⟩
    simp [kinIff] at e
    rcases e with ⟨⟨rfl,rfl⟩,g⟩
    exact ⟨r,h,g⟩
  · rintro ⟨r,h,g⟩
    exact ⟨_,h,by simp [kinIff,g]⟩

example :
    applyPlan family kinship
      (sample "pitṛ" 15 {relatives with relative := 5} "ḍāmahac[ṣit]"
        (.stipulated "pitāmahī")) = true := by decide


/-! ## Collectives

The source names the members rather than, for instance, the owner
of a group. The genitive and the collective sense continue through
4.2.51. These are local grants. For example an initial anudātta can
satisfy 4.2.44 even in the presence of a stronger lexical provision.
A list in one provision does not remove a separate grant by another.

Kāśikā on 4.2.45 explicitly recognizes tadantavidhi in this section.
The nominal base therefore supplies its own analysis and those of
all **proper terminal constituents** available to that instruction.
A lexical test on hastin can thus reach vanahastin. The resulting
affix belongs to the complete source. Neither a syllabic ending nor
an arbitrary first member counts as a terminal constituent. The
citation of a lexical item includes its gender variants where
applicable. In particular the printed bhikṣādi key yuvati includes
the feminine under discussion in the commentary. Accent and the
meaning of an inanimate source concern the whole word.
-/

inductive Referent where
  | aggregate | individual | other
  deriving DecidableEq

inductive FunctionInGroup where
  | member | owner | neighbour | other
  deriving DecidableEq

inductive Pitch where
  | low | high | svarita
  deriving DecidableEq

inductive Origin where
  | directDescendant | laterDescendant | unrelated
  deriving DecidableEq

/-- The immediate left neighbour is a morphological nañ where
so marked. The gotra feature is a descent reading, not a phonetic
test of the end of a lineage name. -/
structure Traits where
  descent : Origin := .unrelated
  afterNegative : Bool := false
  deriving DecidableEq

structure Part where
  key : String
  traits : Traits := {}
  deriving DecidableEq

structure Group where
  denotes : Referent
  sourceRole : FunctionInGroup
  own : Traits := {}
  terminals : List Part := []
  pitches : List Pitch := []
  armyName : Bool := false
  sentient : Bool := true
  school : Bool := false
  parallels : Catalogue := ⟨0,[]⟩

def community : Setting Group where
  row := fun _ => 5
  test g := (g.sourceRole,g.denotes) == (FunctionInGroup.member, Referent.aggregate)
  meaning g := g.denotes = .aggregate ∧ g.sourceRole = .member
  check g := by simp [and_comm]

private def group : Group := {denotes := .aggregate, sourceRole := .member}
private def objects : Group := {group with sentient := false}

-- coverage: 4.2.37 | exactCollection | The genitive naming members licenses the ordinary collective aṇ proposal.
-- reading: 4.2.37 | exactCollection | Kāśikā's general collective provision before the exceptions through 4.2.51 | Group or other referent, semantic role of the source, case and dependency | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactCollection :
    RuleExact "4.2.37" (generic community) (Default community) := by
  exact ⟨genericIff _,⟨sample "kāka" 17 group "aṇ",by decide⟩,
    ⟨sample "kāka" 17 {group with sourceRole := .owner} "aṇ",by decide⟩⟩

abbrev ByPart := Part → Group → List String
abbrev PerPart := Part → Group → String → Prop

def selectPart (p : ByPart) : Affixes Group := fun k x =>
  (⟨k,x.own⟩ :: x.terminals).flatMap (fun u => p u x)

def Final (l : PerPart) : RuleOf Group := fun k x t =>
  l ⟨k,x.own⟩ x t ∨ ∃ u ∈ x.terminals, l u x t

def collect (p : ByPart) := offer community (selectPart p)
def Collective (l : PerPart) := Permits community (Final l)

private theorem collectIff (p : ByPart) (l : PerPart)
    (h : ∀ u x t, t ∈ p u x ↔ l u x t) :
    ∀ q, collect p q = true ↔ Collective l q := by
  apply offerIff
  intro k x t
  simp [selectPart, Final, h]

def byKeys (keys suffixes : List String) : ByPart :=
  fun u g => fromWords keys suffixes u.key g

def bhiksa : List String :=
  ["bhikṣā","garbhiṇī","kṣetra","karīṣa","aṅgāra","carmin","dharmin",
   "sahasra","yuvati","padāti","paddhati","atharvan","dakṣiṇā","bhūta"]

-- coverage: 4.2.38 | exactAlms | The fourteen bhikṣādi entries, including a qualifying final member, explicitly receive aṇ in a collective.
-- reading: 4.2.38 | exactAlms | Kāśikā on the explicit reintroduction of aṇ despite competing defaults, with its published lexical class | Genitive source, collective interpretation and full lexical analysis of the base and its terminal units | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactAlms :
    RuleExact "4.2.38" (collect (byKeys bhiksa ["aṇ"]))
      (Collective (fun u _ t => u.key ∈ bhiksa ∧ t = "aṇ")) := by
  exact ⟨collectIff _ _ (by intros; simp [byKeys,fromWords]),
    ⟨sample "bhikṣā" 17 objects "aṇ",by decide⟩,
    ⟨sample "garbhiṇī" 17 group "añ",by decide⟩⟩

def lineageSuffix : ByPart := fun u _ =>
  if u.traits.descent != .unrelated || B074.names39.contains u.key then ["vuñ"] else []

def Lineage : PerPart := fun u _ t =>
  (u.traits.descent = .directDescendant ∨ u.traits.descent = .laterDescendant ∨
   u.key = "ukṣan" ∨ u.key = "uṣṭra" ∨ u.key = "urabhra" ∨ u.key = "rājan" ∨
   u.key = "rājanya" ∨ u.key = "rājaputra" ∨ u.key = "vatsa" ∨
   u.key = "manuṣya" ∨ u.key = "aja") ∧ t = "vuñ"

private def patronymics : Group :=
  {group with own := {descent := .directDescendant}}

-- coverage: 4.2.39 | exactLineage | Collective vuñ applies to any descent name or the nine specified lexical sources, including terminal constituents.
-- reading: 4.2.39 | exactLineage | Kāśikā explicitly takes gotra as any progeny here, independent of the narrower technical grade in the apatya domain | Genitive and collective relation, descent and lexical identity of the base and its terminal units | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactLineage :
    RuleExact "4.2.39" (collect lineageSuffix) (Collective Lineage) := by
  refine ⟨collectIff _ _ ?_,⟨sample "aupagava" 17 patronymics "vuñ",by decide⟩,
    ⟨sample "kāka" 17 group "vuñ",by decide⟩⟩
  intro u g t
  cases h : u.traits.descent <;> simp [lineageSuffix, Lineage, B074.names39, h]

-- coverage: 4.2.40 | exactField | Kedāra licenses both yañ and vuñ for an aggregate of fields.
-- reading: 4.2.40 | exactField | Kāśikā carries vuñ by ca and adds yañ, before the separate ṭhañ of 4.2.41 | Collective relation, linked genitive and terminal analyses of the complete source | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactField :
    RuleExact "4.2.40" (collect (byKeys ["kedāra"] ["yañ","vuñ"]))
      (Collective (fun u _ t => u.key = "kedāra" ∧ (t = "vuñ" ∨ t = "yañ"))) := by
  exact ⟨collectIff _ _ (by intros; simp [byKeys,fromWords,or_comm]),
    ⟨sample "kedāra" 17 objects "vuñ",by decide⟩,
    ⟨sample "kedāra" 17 objects "ṭhak",by decide⟩⟩

-- coverage: 4.2.41 | exactArmour | Ṭhañ is added for kavacin and for the carried kedāra, without copying the two earlier suffixes to kavacin.
-- reading: 4.2.41 | exactArmour | Kāśikā carries only the base kedāra by ca, with its earlier alternatives licensed separately | Genitive support, group reading and analyzed lexical units of the source | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactArmour :
    RuleExact "4.2.41" (collect (byKeys ["kavacin","kedāra"] ["ṭhañ"]))
      (Collective (fun u _ t => (u.key = "kedāra" ∨ u.key = "kavacin") ∧ t = "ṭhañ")) := by
  exact ⟨collectIff _ _ (by intros; simp [byKeys,fromWords,or_comm]),
    ⟨sample "kedāra" 17 objects "ṭhañ",by decide⟩,
    ⟨sample "kavacin" 17 group "yañ",by decide⟩⟩

-- coverage: 4.2.42 | exactStudents | Brahmin, māṇava and vāḍava collectives give yan with its accent marker.
-- reading: 4.2.42 | exactStudents | Kāśikā on yan from the three named sources, prior to the proposed additions for further words | Genitive case, group interpretation and lexical analysis including the end of the stem | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactStudents :
    RuleExact "4.2.42" (collect (byKeys ["brāhmaṇa","māṇava","vāḍava"] ["yan"]))
      (Collective (fun u _ t => (u.key = "brāhmaṇa" ∨ u.key = "māṇava" ∨ u.key = "vāḍava") ∧
        t = "yan")) := by
  exact ⟨collectIff _ _ (by intros; simp [byKeys,fromWords]),
    ⟨sample "brāhmaṇa" 17 group "yan",by decide⟩,
    ⟨sample "māṇava" 17 group "yañ",by decide⟩⟩

-- coverage: 4.2.43 | exactPeople | Grāma, jana, bandhu and sahāya supply the collective suffix tal.
-- reading: 4.2.43 | exactPeople | Kāśikā on the named four, excluding the separate proposal for gaja | Genitive case and relation, whole lexical source and proper terminal units | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactPeople :
    RuleExact "4.2.43" (collect (byKeys ["grāma","jana","bandhu","sahāya"] ["tal"]))
      (Collective (fun u _ t => (u.key = "grāma" ∨ u.key = "jana" ∨ u.key = "bandhu" ∨
        u.key = "sahāya") ∧ t = "tal")) := by
  exact ⟨collectIff _ _ (by intros; simp [byKeys,fromWords]),
    ⟨sample "jana" 17 group "tal",by decide⟩,
    ⟨sample "sahāya" 17 {group with denotes := .individual} "tal",by decide⟩⟩

def lowStart : Affixes Group := fun _ g =>
  if g.pitches.head? == some .low then ["añ"] else []

def LowStart : RuleOf Group := fun _ g t =>
  (∃ rest, g.pitches = .low :: rest) ∧ t = "añ"

-- coverage: 4.2.44 | exactInitialLow | An initial anudātta of the base licenses añ in the collective sense before conflict resolution.
-- reading: 4.2.44 | exactInitialLow | Kāśikā and Nyāsa use the initial accent, independent of rules selecting other suffixes at the same site | Full sequence of lexical vowel accents in order, genitive case and group link | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactInitialLow :
    RuleExact "4.2.44" (offer community lowStart) (Permits community LowStart) := by
  refine ⟨offerIff _ _ _ ?_,
    ⟨sample "kapota" 17 {group with pitches := [.low,.high,.low]} "añ",by decide⟩,
    ⟨sample "kāka" 17 {group with pitches := [.high,.low]} "añ",by decide⟩⟩
  intro k g t
  cases h : g.pitches <;> simp [lowStart, LowStart, h]

def khandika : List String :=
  ["khaṇḍikā","vaḍavā","bhikṣuka","śuka","ulūka","śvan","yuga","ahan","varatrā","halabandha"]

def exceptionalAn : ByPart := fun u g =>
  let keys := if g.armyName then "kṣudrakamālava" :: khandika else khandika
  byKeys keys ["añ"] u g

def ExceptionalAn : PerPart := fun u g t =>
  (u.key ∈ khandika ∨ (u.key = "kṣudrakamālava" ∧ g.armyName = true)) ∧ t = "añ"

-- coverage: 4.2.45 | exactKhandika | Extend collective añ to the khaṇḍikādi inventory, restricting kṣudrakamālava to an army name.
-- reading: 4.2.45 | exactKhandika | Puṣpā Kāśikā with the sena naming provision and tadantavidhi, computing the specific añ grant separately from gotra vuñ | Entire member and terminal analyses, genitive and collective sense, conventional army-name interpretation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactKhandika :
    RuleExact "4.2.45" (collect exceptionalAn) (Collective ExceptionalAn) := by
  refine ⟨collectIff _ _ ?_,
    ⟨sample "kṣudrakamālava" 17 {group with armyName := true} "añ",by decide⟩,
    ⟨sample "kṣudrakamālava" 17 group "añ",by decide⟩⟩
  intro u g t
  cases h : g.armyName <;> simp [exceptionalAn, byKeys, fromWords, ExceptionalAn, h, or_comm]


/-! For a school collective the input identifies a name of students of
a Vedic branch. The comparison lexicon supplies the suffixes of that
same qualified base denoting the school's dharma (4.3.126ff.).
For dhenu we include the Kāśikā's express nañ qualification. -/

def students : Affixes Group := fun k x =>
  if x.school then transfer .schoolPractice x.parallels k else []

def Students : RuleOf Group := fun k x t =>
  Parallel .schoolPractice x.parallels k t ∧ x.school = true

private def schoolGroup : Group :=
  {group with school := true, parallels := ⟨1,[⟨.schoolPractice,"kaṭha",1,"vuñ"⟩,
    ⟨.schoolPractice,"chandoga",1,"ñya"⟩]⟩}

-- coverage: 4.2.46 | exactSchool | Transfer the same qualified school's dharma affixes to its genitive collective use.
-- reading: 4.2.46 | exactSchool | Kāśikā and Nyāsa on complete correspondence with the dharma provision at 4.3.126 and following | Genitive source, community of a Vedic branch, context and independent suffix analyses of the comparison meanings | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.46.htm
theorem exactSchool :
    RuleExact "4.2.46" (offer community students) (Permits community Students) := by
  exact ⟨offerIff _ _ _ (by intros; simp [students, Students, transferIff, and_comm]),
    ⟨sample "kaṭha" 17 schoolGroup "vuñ",by decide⟩,
    ⟨sample "kaṭha" 17 schoolGroup "ñya",by decide⟩⟩

def inanimate : ByPart := fun u x =>
  if !x.sentient || u.key == "hastin" || (u.key == "dhenu" && !u.traits.afterNegative)
  then ["ṭhak"] else []

def Inanimate : PerPart := fun u x t =>
  (x.sentient = false ∨ u.key = "hastin" ∨
    (u.key = "dhenu" ∧ u.traits.afterNegative = false)) ∧ t = "ṭhak"

private def cattle (neg : Bool) : Group :=
  {group with terminals := [⟨"dhenu",{afterNegative := neg}⟩]}

-- coverage: 4.2.47 | exactInanimate | Collective ṭhak for the inanimate and for hastin or dhenu, excluding a preceding nañ in the dhenu clause.
-- reading: 4.2.47 | exactInanimate | Kāśikā with the nañ restriction on dhenu and terminal inclusion from 4.2.45 | Sentience of the whole source, collective genitive and lexical units with the immediately preceding negative | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactInanimate :
    RuleExact "4.2.47" (collect inanimate) (Collective Inanimate) := by
  exact ⟨collectIff _ _ (by intros; simp [inanimate, Inanimate, or_assoc]),
    ⟨sample "godhenu" 17 (cattle false) "ṭhak",by decide⟩,
    ⟨sample "adhenu" 17 (cattle true) "ṭhak",by decide⟩⟩

/-- The two optional outcomes restore different regular affixes.
The Nyāsa and Bālamanoramā expressly pair keśa with ṭhak and
aśva with aṇ on declining the special choice. -/
def optionalPair : ByPart := fun u _ =>
  match B074.paired u.key ["keśa","aśva"] [.yaJ,.cha] with
  | some .yaJ => ["yañ","ṭhak"]
  | some .cha => ["cha","aṇ"]
  | _ => []

def HairHorse : PerPart := fun u _ t =>
  (u.key = "keśa" ∧ (t = "ṭhak" ∨ t = "yañ")) ∨
  (u.key = "aśva" ∧ (t = "aṇ" ∨ t = "cha"))

-- coverage: 4.2.48 | exactHairHorse | Pair keśa with yañ or ṭhak and aśva with cha or aṇ for aggregate formation.
-- reading: 4.2.48 | exactHairHorse | Nyāsa and Bālamanoramā on ordered matching and the two distinct restored suffixes | Lexical source, terminal analyses, nominal case and aggregate relation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.48.htm
theorem exactHairHorse :
    RuleExact "4.2.48" (collect optionalPair) (Collective HairHorse) := by
  refine ⟨collectIff _ _ ?_,⟨sample "keśa" 17 objects "ṭhak",by decide⟩,
    ⟨sample "aśva" 17 group "yañ",by decide⟩⟩
  intro u x t
  by_cases h : u.key = "keśa"
  · simp [optionalPair, HairHorse, B074.paired, h, or_comm]
  by_cases g : u.key = "aśva" <;> simp [optionalPair, HairHorse, B074.paired, h, g, or_comm]

def pasa : List String :=
  ["pāśa","tṛṇa","dhūma","vāta","aṅgāra","pota","bālaka","piṭaka",
   "piṭāka","śakaṭa","hala","naḍa","vana"]

-- coverage: 4.2.49 | exactPasa | Collective ya for the thirteen pāśādi entries, including lexical terminal constituents.
-- reading: 4.2.49 | exactPasa | Puṣpā Kāśikā list, preserving both piṭaka and piṭāka | Whole and final lexical entries, genitive dependency and collective meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactPasa :
    RuleExact "4.2.49" (collect (byKeys pasa ["ya"]))
      (Collective (fun u _ t => u.key ∈ pasa ∧ t = "ya")) := by
  exact ⟨collectIff _ _ (by intros; simp [byKeys,fromWords]),
    ⟨sample "tṛṇa" 17 objects "ya",by decide⟩,
    ⟨sample "tṛṇa" 17 objects "yat",by decide⟩⟩

def three := ["khala","go","ratha"]

-- coverage: 4.2.50 | exactThree | Khala, go and ratha also license collective ya.
-- reading: 4.2.50 | exactThree | Kāśikā keeps the three distinct from pāśādi for the next prescription | Linked genitive and collective meaning, lexical units of the source | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactThree :
    RuleExact "4.2.50" (collect (byKeys three ["ya"]))
      (Collective (fun u _ t => (u.key = "khala" ∨ u.key = "go" ∨ u.key = "ratha") ∧
        t = "ya")) := by
  exact ⟨collectIff _ _ (by intros; simp [byKeys,fromWords,three]),
    ⟨sample "go" 17 group "ya",by decide⟩,⟨sample "go" 17 group "yan",by decide⟩⟩

def matched : ByPart := fun u _ =>
  ((three.zip ["ini","tra","kaṭyac"]).filter fun z => z.1 == u.key).map Prod.snd

def Ordered : PerPart := fun u _ t =>
  (u.key = "khala" ∧ t = "ini") ∨ (u.key = "go" ∧ t = "tra") ∨
    (u.key = "ratha" ∧ t = "kaṭyac")

-- coverage: 4.2.51 | exactOrdered | The three additional collective suffixes pair ini with khala, tra with go, and kaṭyac with ratha.
-- reading: 4.2.51 | exactOrdered | Kāśikā's ordered prescription. Prior ya belongs to 4.2.50 and the separate khalādi and other additions are outside this reading. | Terminal lexical structure, obligatory genitive support and meaning of the group | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactOrdered :
    RuleExact "4.2.51" (collect matched) (Collective Ordered) := by
  refine ⟨collectIff _ _ ?_,⟨sample "go" 17 group "tra",by decide⟩,
    ⟨sample "go" 17 group "ini",by decide⟩⟩
  intro u x t
  simp only [matched, List.mem_map, List.mem_filter]
  simp [three, Ordered, eq_comm (b := t), eq_comm (b := u.key), or_and_right]
  constructor
  · rintro ⟨a,b,⟨⟨⟨rfl,rfl⟩,h⟩,rfl⟩ | ⟨⟨⟨rfl,rfl⟩,h⟩,rfl⟩ | ⟨⟨⟨rfl,rfl⟩,h⟩,rfl⟩⟩ <;> simp [h]
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩)
    · exact ⟨_,_,.inl ⟨⟨⟨rfl,rfl⟩,h⟩,rfl⟩⟩
    · exact ⟨_,_,.inr (.inl ⟨⟨⟨rfl,rfl⟩,h⟩,rfl⟩)⟩
    · exact ⟨_,_,.inr (.inr ⟨⟨⟨rfl,rfl⟩,h⟩,rfl⟩)⟩

/-! ## Territorial jurisdiction

Viṣaya now denotes a region of settlements. It does not describe a
perceptible object, a field of expertise or merely where a creature
lives. The genitive is still the supporting case. The previous rule
about member collections, including its special terminal tests, ends.
-/

inductive Domain where
  | settlements | objectOfSense | fieldOfStudy | habitat | other
  deriving DecidableEq

structure Region where
  domain : Domain
  possessors : List Nat
  sourceReferent : Nat
  moreRajanya : List String := []

def territory : Setting Region where
  row := fun _ => 5
  test x := x.possessors.contains x.sourceReferent && x.domain == .settlements
  meaning x := x.domain = .settlements ∧ x.sourceReferent ∈ x.possessors
  check _ := by simp [and_comm]

private def country : Region := {domain := .settlements, possessors := [1,2], sourceReferent := 1}

-- coverage: 4.2.52 | exactTerritory | A genitive holder of a territorial domain licenses the ordinary aṇ proposal.
-- reading: 4.2.52 | exactTerritory | Kāśikā restricts viṣaya to a region of settlements, dropping the collective relation | Referent of the genitive, holders of the domain, domain kind and syntactic analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactTerritory :
    RuleExact "4.2.52" (generic territory) (Default territory) := by
  exact ⟨genericIff _,⟨sample "śibi" 17 country "aṇ",by decide⟩,
    ⟨sample "devadatta" 15 {country with domain := .fieldOfStudy} "aṇ",by decide⟩⟩

/-- The fifteen printed entries followed by the three additional
examples cited to establish that this is an ākṛtigaṇa. -/
def rajanya : List String :=
  ["rājanya","devayāna","śālaṅkāyana","jālandharāyaṇa","ātmakāmeya",
   "ambarīṣaputra","vasāti","bailvavana","śailūṣa","udumbara","bailvata",
   "ārjunāyana","saṃpriya","dākṣi","ūrṇanābha","mālava","virāṭa","trigarta"]

def rulers : Affixes Region := fun k x =>
  fromWords (rajanya ++ x.moreRajanya) ["vuñ"] k x

-- coverage: 4.2.53 | exactRulers | Rājanyādi territorial names take vuñ from the genitive holder.
-- reading: 4.2.53 | exactRulers | Kāśikā's list and explicit open-class analysis, including the three further examples | Source lexeme, separate additional lexical entries in the open class, territory and genitive relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactRulers :
    RuleExact "4.2.53" (offer territory rulers)
      (Permits territory (fun k x t => (k ∈ rajanya ∨ k ∈ x.moreRajanya) ∧ t = "vuñ")) := by
  exact ⟨offerIff _ _ _ (by intros; simp [rulers,fromWords]),
    ⟨sample "mālava" 17 country "vuñ",by decide⟩,
    ⟨sample "rājanya" 17 {country with sourceReferent := 5} "vuñ",by decide⟩⟩

def bhauriki : List String :=
  ["bhauriki","vaipeya","bhauliki","caiṭayata","kāṇeya","vāṇijaka","vālija",
   "vālijyaka","śaikayata","vaikayata"]

def aisukari : List String :=
  ["aiṣukāri","sārasyāyana","cāndrāyaṇa","dvyākṣāyaṇa","tryākṣāyaṇa",
   "auḍāyana","jaulāyana","khāḍāyana","sauvīra","dāsamitri","dāsamitrāyaṇa",
   "śaudrāyaṇa","dākṣāyaṇa","śayaṇḍa","tārkṣyāyaṇa","śaubhrāyaṇa","sāyaṇḍi",
   "śauṇḍi","vaiśvamāṇava","vaiśvadhenava","nada","tuṇḍadeva","viśadeva"]

def regions : Affixes Region := fun k a =>
  fromWords bhauriki ["vidhal"] k a ++ fromWords aisukari ["bhaktal"] k a

def RegionPair : RuleOf Region := fun k _ t =>
  (t = "vidhal" ∧ k ∈ bhauriki) ∨ (t = "bhaktal" ∧ k ∈ aisukari)

-- coverage: 4.2.54 | exactRegions | Pair the ten bhauriki entries with vidhal and the twenty-three aiṣukāri entries with bhaktal in the territorial sense.
-- reading: 4.2.54 | exactRegions | Puṣpā Kāśikā's two inventories and ordered pairing under the genitive territory heading | Complete source lexeme, holder identity, type of domain and genitive construction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactRegions :
    RuleExact "4.2.54" (offer territory regions) (Permits territory RegionPair) := by
  exact ⟨offerIff _ _ _ (by intros; simp [regions,fromWords,RegionPair,and_comm]),
    ⟨sample "bhauriki" 17 country "vidhal",by decide⟩,
    ⟨sample "aiṣukāri" 17 country "vidhal",by decide⟩⟩

end Panini.Certified.Associations

