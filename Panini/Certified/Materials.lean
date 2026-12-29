import Panini.RuleExact
import Panini.Batch.B085

/-!
# From the manuals to the fruit names

Numbers follow the pinned sūtras. For the commentary and the gaṇas
this file uses the Puṣpā text of the Kāśikā throughout 4.3.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/

An input supplies an analyzed nominal, including feminine formations,
before removal of the supporting case. The stem keys are normalized
IAST lexical citations, without accents. Each denotes the particular
lexeme in the commentary. Semantic roles and the referent of the
derivative come from the intended paraphrase. Occurrences are indexed
in its canonical grammatical order, independently of surface order.

A query asks for one LOCAL contribution. For example a general sound
rule is tested on its own terms, before displacement by a more specific
lexical instruction. Thus a default and its exception can both be
applicable at their respective steps. Their proposals are not a union
of final alternatives. A rule of meaning and case opens its domain for
the inherited suffixes. An affix rule specifies a marked suffix and
any simultaneous edit. An option preserving a prior choice preserves
its actual base and suffix. A prohibition subtracts from the specified
source of proposals. Downstream accent, grading, it deletion, inflection
and independently stated vārttikas are separate unless explicitly
incorporated below.
-/

namespace Panini.Certified.Materials

inductive Case where
  | nom | acc | ins | dat | abl | gen | loc
  deriving DecidableEq

inductive Relation where
  | taught | aligned (fromDir toDir : Nat)
  | knowledge (instructors : List Nat)
  | made | belonging | sequence | changed | component | other
  deriving DecidableEq

inductive Category where
  | animal | herb | tree | other
  deriving DecidableEq

inductive Referent where
  | monkManual | actorManual | text | chariotPiece | load
  | hostility | marriage | law | recitation | society | brand | emblem | cry
  | staffStudent | disciple | dung | cake | offering | bow | measure | fruit | other
  deriving DecidableEq

inductive Register where
  | ordinary | vedic
  deriving DecidableEq

/-- A connected paraphrase has its source first among the related
terms under 4.1.82. The head is a distinct dependent occurrence.
An aligned pair gives direction-class indices, independent knowledge
concerns something already existing, made indicates production.
Belonging denotes a genuine expressed genitive association. Bare
sequencing as in devadattasyānantaram is encoded separately. -/
structure Frame where
  stem : String
  sense : Relation := .changed
  role : Case := .gen
  source : Nat := 1
  head : Nat := 2
  order : List Nat := [1,2]
  links : List (Nat × Nat) := [(1,2)]
  kind : Category := .other
  target : Referent := .other
  named : Bool := false
  register : Register := .ordinary

def support (c : Case) (f : Frame) : Bool :=
  f.role == c && f.order.head? == some f.source && f.head != f.source &&
    f.order.contains f.head && f.links.contains (f.source, f.head)

def Support (c : Case) (f : Frame) : Prop :=
  f.role = c ∧ (∃ tail, f.order = f.source :: tail ∧ f.head ∈ tail) ∧
    f.head ≠ f.source ∧ (f.source, f.head) ∈ f.links

theorem supports (c : Case) (f : Frame) : support c f = true ↔ Support c f := by
  cases e : f.order with
  | nil => simp [support, Support, e]
  | cons a l =>
    by_cases h : f.head = f.source
    · simp [support, Support, e, h]
    · simp [support, Support, e, h, and_assoc]
      exact fun _ ha _ he => (h (he.trans ha)).elim

inductive Mark where
  | nini | ini | tasi | yat | an | anj | yanj | inj | vunj | vun | thak
  | nya | cha | tlanj | mayat | kan | dhanj | vaya | other (i : Nat)
  deriving DecidableEq

/-- Mark names distinguish aṇ (an), añ (anj), ñya (nya), ṇini
(nini), ṭhak (thak), ṭlañ (tlanj), ḍhañ (dhanj), mayaṭ (mayat).
Other suffixes may be supplied with arbitrary distinct identifiers. -/
inductive Effect where
  | add (base : String) (mark : Mark)
  | luk (base : String) (elided : Mark)
  | lup (base : String)
  | replace (base : String) (elided added : Mark)
  deriving DecidableEq

inductive Action where
  | leave (order : List Nat)
  | perform (source : Nat) (op : Effect)
  deriving DecidableEq

structure Ask where
  input : Frame
  answer : Action

def request (f : Frame) (m : Mark) : Ask :=
  ⟨f, .perform f.source (.add f.stem m)⟩

/-- Optional non-formation under 4.1.82 retains the original
analysis. Distinct affix prescriptions themselves can be obligatory. -/
def choose (q : Ask) (ok : Bool) (menu : List Effect) :=
  ok && (.leave q.input.order :: menu.map (Action.perform q.input.source)).contains q.answer

def give (q : Ask) (ok : Bool) (marks : List Mark) :=
  choose q ok (marks.map (Effect.add q.input.stem))

def Keep (q : Ask) := q.answer = .leave q.input.order
def Does (q : Ask) (e : Effect) := q.answer = .perform q.input.source e
def Takes (q : Ask) (m : Mark) := Does q (.add q.input.stem m)
def Single (q : Ask) (m : Mark) := Keep q ∨ Takes q m
def EitherMark (q : Ask) (m n : Mark) := Single q m ∨ Takes q n

theorem chosen (q : Ask) (b : Bool) (xs : List Effect) :
    choose q b xs = true ↔ b = true ∧ (Keep q ∨ ∃ e ∈ xs, Does q e) := by
  simp [choose, Keep, Does]
  intro _
  exact or_congr Iff.rfl (exists_congr fun _ => and_congr Iff.rfl eq_comm)

theorem single (q : Ask) (b : Bool) (m : Mark) :
    give q b [m] = true ↔ b = true ∧ Single q m := by
  simp [give, chosen, Single, Takes]

theorem pair (q : Ask) (b : Bool) (m n : Mark) :
    give q b [m,n] = true ↔ b = true ∧ EitherMark q m n := by
  simp [give, chosen, EitherMark, Single, Takes, or_assoc]

/-- The prior menu consists of actual competing operations on the
same source. It can contain multiple operations and co-prescribed edits. -/
structure OptionAsk extends Ask where
  prior : List Effect

def also (q : OptionAsk) (b : Bool) (m : Mark) :=
  choose q.toAsk b (.add q.input.stem m :: q.prior)

def Include (q : OptionAsk) (m : Mark) :=
  Single q.toAsk m ∨ ∃ e ∈ q.prior, Does q.toAsk e

theorem included (q : OptionAsk) (b : Bool) (m : Mark) :
    also q b m = true ↔ b = true ∧ Include q m := by
  simp [also, chosen, Include, Single, Takes, or_assoc]

/-! ## Manuals and the instrumental headings -/

/-- The two sūtra types are treated as chandas by extension for
tadviṣayatā. The derivative in the proclaimed sense is bound to a
continuation under tad adhīte tad veda (4.2.59). We test the requested
continuation without performing its suffix loss under 4.2.64.
The Kāśikā on 4.2.66 expressly includes these four cases and
excludes even the vākya alternative, so no leave action is issued.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
Compare Nyāsa and Bālamanoramā at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.110.htm . -/
inductive Continuation where
  | study | know | standalone | other
  deriving DecidableEq

structure Manual extends Ask where
  next : Continuation

open Panini.Batch in
def manual (second : Bool) (q : Manual) : Bool :=
  let f := q.input
  let work := match f.target with
    | .monkManual => B085.Work.«bhikṣuSūtra»
    | .actorManual => .«naṭaSūtra»
    | _ => .other
  let key := if second then [("karmanda", B085.Teacher.karmanda), ("kṛśāśva", .«kṛśāśva»)]
    else [("pārāśarya", B085.Teacher.«pārāśarya»), ("śilālin", .«śilālin»)]
  let options := key.flatMap fun p =>
    if f.stem == p.1 then B085.proclaimed p.2 work else []
  support .ins f && f.sense == .taught &&
    [Continuation.study, .know].contains q.next &&
    options.contains (if second then .ini else .«ṇini») &&
    q.answer == .perform f.source (.add f.stem (if second then .ini else .nini))

def Teaching (q : Manual) :=
  Support .ins q.input ∧ q.input.sense = .taught ∧ (q.next = .study ∨ q.next = .know)

def Pairing (q : Manual) (x y : String) :=
  (q.input.stem = x ∧ q.input.target = .monkManual) ∨
    (q.input.stem = y ∧ q.input.target = .actorManual)

def firstPair (q : Manual) := Teaching q ∧ Pairing q "pārāśarya" "śilālin" ∧ Takes q.toAsk .nini
def secondPair (q : Manual) := Teaching q ∧ Pairing q "karmanda" "kṛśāśva" ∧ Takes q.toAsk .ini

private def lesson (s : String) (t : Referent) (m : Mark) (n : Continuation) : Manual :=
  ⟨request {stem := s, role := .ins, sense := .taught, target := t} m, n⟩

-- coverage: 4.3.110 | exactNini | Ṇini selects the two ordered proclamation and manual pairs in the context of further study or knowledge.
-- reading: 4.3.110 | exactNini | Kāśikā resumes ṇini over ḍhinuk and extends chandas treatment to both manuals for tadviṣayatā. | Instrumental paraphrase, proclaimed rather than authored work, manual genre and continuation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactNini : RuleExact "4.3.110" (manual false) firstPair := by
  constructor
  · intro q
    cases h : q.input.target <;>
      simp [manual, h, Takes, Does, supports, firstPair, Teaching, Pairing, Panini.Batch.B085.proclaimed,
        List.flatMap, and_assoc, List.mem_ite_nil_right]
  · exact ⟨lesson "pārāśarya" .monkManual .nini .study, rfl⟩
  · exact ⟨lesson "pārāśarya" .actorManual .nini .study, rfl⟩

-- coverage: 4.3.111 | exactIni | Ini selects Karmanda with the monastic manual and Kṛśāśva with the dramatic manual under the same continuation.
-- reading: 4.3.111 | exactIni | Kāśikā carries the ordered manual senses and their study restriction, replacing aṇ by ini. | Teacher, work genre, instrumental transmission relation and requested continuation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactIni : RuleExact "4.3.111" (manual true) secondPair := by
  constructor
  · intro q
    cases h : q.input.target <;>
      simp [manual, h, Takes, Does, supports, secondPair, Teaching, Pairing, Panini.Batch.B085.proclaimed,
        List.flatMap, and_assoc, List.mem_ite_nil_right]
  · exact ⟨lesson "kṛśāśva" .actorManual .ini .know, rfl⟩
  · exact ⟨lesson "karmanda" .monkManual .ini .standalone, rfl⟩


theorem no_standalone_manual (second : Bool) (q : Manual)
    (h : q.answer = .leave q.input.order) : manual second q = false := by
  simp [manual, h]

/-- The second tena ends the preceding chandas context. The labels
identify directions, with arbitrary many possible directions. -/
def sameWay (f : Frame) :=
  support .ins f && match f.sense with
   | .aligned a b => a == b
   | _ => false

def Direction (f : Frame) :=
  Support .ins f ∧ ∃ d, f.sense = .aligned d d

private def along (s : String) (a b : Nat) : Frame :=
  {stem := s, role := .ins, sense := .aligned a b}

-- coverage: 4.3.112 | exactDirection | The shared-direction sense opens the inherited domain for an instrumental source and coincident directions.
-- reading: 4.3.112 | exactDirection | Kāśikā on eka as sameness and on the renewed tena ending the chandas condition. | Canonical supporting analysis and direction identifiers for both objects. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactDirection : RuleExact "4.3.112" sameWay Direction := by
  constructor
  · intro f
    cases e : f.sense <;> simp [sameWay, Direction, supports, e]
    exact fun _ => eq_comm
  · exact ⟨along "sudāman" 3 3, rfl⟩
  · exact ⟨along "sudāman" 3 4, rfl⟩

def extraTasi (q : OptionAsk) := also q (sameWay q.input) .tasi
def additional (q : OptionAsk) := Direction q.input ∧ Include q .tasi

-- coverage: 4.3.113 | exactTasi | Add tasi for the same direction without discarding the inherited affix operations.
-- reading: 4.3.113 | exactTasi | Kāśikā reads ca as adding another derivative. Its indeclinability follows separately from svarādi. | Instrumental directional relation, prior affix operations and proposed action. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactTasi : RuleExact "4.3.113" extraTasi additional := by
  constructor
  · intro q; simp [extraTasi, included, exactDirection.iff_spec, additional]
  · exact ⟨⟨request (along "himavat" 1 1) .an, [.add "himavat" .an]⟩, rfl⟩
  · exact ⟨⟨request (along "himavat" 1 2) .tasi, [.add "himavat" .an]⟩, rfl⟩

def breast (q : Ask) :=
  give q (sameWay q.input && q.input.stem == "uras") [.yat,.tasi]
def breastReading (q : Ask) :=
  Direction q.input ∧ q.input.stem = "uras" ∧ EitherMark q .yat .tasi

-- coverage: 4.3.114 | exactUras | Uras selects yat in place of aṇ and retains tasi in the shared-direction construction.
-- reading: 4.3.114 | exactUras | Kāśikā carries the instrumental and reads ca as preserving tasi. | Uras lexeme, direction labels, supporting analysis and proposed affix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactUras : RuleExact "4.3.114" breast breastReading := by
  constructor
  · intro q; simp [breast, pair, exactDirection.iff_spec, breastReading, and_assoc]
  · exact ⟨request (along "uras" 1 1) .tasi, rfl⟩
  · exact ⟨request (along "uras" 1 1) .an, rfl⟩

def discovery (f : Frame) :=
  support .ins f && match f.sense with
    | .knowledge l => l.isEmpty
    | _ => false

def Independent (f : Frame) := Support .ins f ∧ f.sense = .knowledge []

private def byMaker (s : String) : Frame := {stem := s, role := .ins, sense := .made}

-- coverage: 4.3.115 | exactDiscovery | An instrumental source opens the discovery construction for knowledge of an existing object with no instructor.
-- reading: 4.3.115 | exactDiscovery | Kāśikā contrasts self-discovery with instruction and with making a new work. | Kind of event, list of instructors and supporting case. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactDiscovery : RuleExact "4.3.115" discovery Independent := by
  constructor
  · intro f
    cases e : f.sense <;> simp [discovery, Independent, supports, e]
  · exact ⟨{byMaker "pāṇini" with sense := .knowledge []}, rfl⟩
  · exact ⟨{byMaker "pāṇini" with sense := .knowledge [7]}, rfl⟩

def creation (name : Bool) (f : Frame) :=
  support .ins f && f.sense == .made &&
    (if name then f.named else [Referent.monkManual, .actorManual, .text].contains f.target)

def Made (f : Frame) := Support .ins f ∧ f.sense = .made

def Text (f : Frame) := Made f ∧
  (f.target = .monkManual ∨ f.target = .actorManual ∨ f.target = .text)

def Named (f : Frame) := Made f ∧ f.named = true

-- coverage: 4.3.116 | exactText | Open the instrumental construction for the creator of a text, excluding other artifacts and mere discovery.
-- reading: 4.3.116 | exactText | Kāśikā takes grantha to include verses, distinct from a palace and from a pre-existing discovery. | The two manual subtypes and all other texts, type of event and support. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactText : RuleExact "4.3.116" (creation false) Text := by
  constructor
  · intro f; simp [creation, supports, Text, Made, and_assoc]
  · exact ⟨{byMaker "vararuci" with target := .text}, rfl⟩
  · exact ⟨byMaker "takṣan", rfl⟩

-- coverage: 4.3.117 | exactName | The instrumental creator construction extends to production when the whole derivative is a conventional name.
-- reading: 4.3.117 | exactName | Kāśikā carries kṛta and tena without grantha, as in established names for honey. | Whole-expression naming status, production relation and instrumental support. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactName : RuleExact "4.3.117" (creation true) Named := by
  constructor
  · intro f; simp [creation, supports, Named, Made, and_assoc]
  · exact ⟨{byMaker "makṣikā" with named := true}, rfl⟩
  · exact ⟨byMaker "makṣikā", rfl⟩

/-- The 18 entries in the Puṣpā recension with underlying pariṣad
for pause-form pariṣat. In particular the reading here is siridhra
(सिरिध्र), not the variant सिरघ्र. -/
def potters : List String :=
  ["kulāla","varuḍa","caṇḍāla","niṣāda","karmāra","senā","siridhra","sendriya","devarāja",
   "pariṣad","vadhū","ruru","dhruva","rudra","anaḍuh","brahman","kumbhakāra","śvapāka"]

def naming (group : List String) (m : Mark) (q : Ask) :=
  give q (creation true q.input && group.contains q.input.stem) [m]

def Potters (s : String) : Prop :=
  s = "kulāla" ∨ s = "varuḍa" ∨ s = "caṇḍāla" ∨ s = "niṣāda" ∨
  s = "karmāra" ∨ s = "senā" ∨ s = "siridhra" ∨ s = "sendriya" ∨
  s = "devarāja" ∨ s = "pariṣad" ∨ s = "vadhū" ∨ s = "ruru" ∨
  s = "dhruva" ∨ s = "rudra" ∨ s = "anaḍuh" ∨ s = "brahman" ∨
  s = "kumbhakāra" ∨ s = "śvapāka"

def potterReading (q : Ask) :=
  Named q.input ∧ Potters q.input.stem ∧ Single q .vunj

-- coverage: 4.3.118 | exactPotters | All eighteen makers in the kulālādi list take vuñ for a name of something made by them.
-- reading: 4.3.118 | exactPotters | Kāśikā in the Puṣpā recension continues instrumental, creation and naming together. | Normalized maker lexeme, production event, naming status and case. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactPotters : RuleExact "4.3.118" (naming potters .vunj) potterReading := by
  constructor
  · intro q
    simp [naming, exactName.iff_spec, single, potterReading, potters, Potters, and_assoc]
  · exact ⟨request {byMaker "kumbhakāra" with named := true} .vunj, rfl⟩
  · exact ⟨request (byMaker "kulāla") .vunj, rfl⟩

def fourMakers (q : Ask) := naming ["kṣudrā","bhramara","vaṭara","pādapa"] .anj q
def makerReading (q : Ask) :=
  Named q.input ∧ (q.input.stem = "kṣudrā" ∨ q.input.stem = "bhramara" ∨
    q.input.stem = "vaṭara" ∨ q.input.stem = "pādapa") ∧ Single q .anj

-- coverage: 4.3.119 | exactFour | The four specified makers take añ for conventional names of what they have made, preserving the accent-relevant mark.
-- reading: 4.3.119 | exactFour | Kāśikā continues all three conditions and displaces aṇ. No blanket restriction to honey is imposed. | Maker lexeme, event, name of the whole derivative and supporting analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactFour : RuleExact "4.3.119" fourMakers makerReading := by
  constructor
  · intro q; simp [fourMakers, naming, exactName.iff_spec, single, makerReading, and_assoc]
  · exact ⟨request {byMaker "kṣudrā" with named := true} .anj, rfl⟩
  · exact ⟨request {byMaker "bhramara" with named := true} .an, rfl⟩


/-! ## Specializations of tasya idam

The intended association expressed by a genitive is supplied here,
including the conventional restrictions on what can be denoted.
This is not an attempt to decide all cases of anabhidhāna in 4.3.120.
In particular an association with a vehicle differs from modification
of its material. A chariot piece can be any part, beyond the exemplified
wheel and yoke. For the inherited restriction in 4.3.122 see also
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.122.htm .
-/

def related (f : Frame) := support .gen f && f.sense == .belonging
def Related (f : Frame) := Support .gen f ∧ f.sense = .belonging

theorem related_iff (f : Frame) : related f = true ↔ Related f := by
  simp [related, Related, supports]

private def ofBase (s : String) (t : Referent := .other) : Frame :=
  {stem := s, target := t, sense := .belonging}

inductive FirstMember where
  | conveyance | other
  deriving DecidableEq

/-- The member preceding the head may itself be complex. The
last string is the independently segmented head lexeme. -/
structure Vehicle extends Ask where
  parts : Option (FirstMember × String)

def chariot (special : Bool) (q : Vehicle) :=
  let fromRatha := match q.parts with
    | none => q.input.stem == "ratha" && !special
    | some (a,b) => b == "ratha" && (!special || a == .conveyance)
  give q.toAsk (related q.input && q.input.target == .chariotPiece && fromRatha)
    [if special then .anj else .yat]

def Wheel (q : Vehicle) := Related q.input ∧ q.input.target = .chariotPiece

def wheelReading (q : Vehicle) :=
  Wheel q ∧ ((q.parts = none ∧ q.input.stem = "ratha") ∨
    ∃ a, q.parts = some (a,"ratha")) ∧ Single q.toAsk .yat

def draughtReading (q : Vehicle) :=
  Wheel q ∧ q.parts = some (.conveyance,"ratha") ∧ Single q.toAsk .anj

-- coverage: 4.3.121 | exactChariot | Yat is proposed for any part of a chariot from ratha alone or a compound whose head is ratha.
-- reading: 4.3.121 | exactChariot | Kāśikā includes the tadanta extension and restricts the intended object to a chariot part, before 4.3.122. | Genitive association, lexical segmentation, chariot identity and referent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactChariot : RuleExact "4.3.121" (chariot false) wheelReading := by
  constructor
  · intro q
    rcases e : q.parts with _ | ⟨a,b⟩ <;> simp [chariot, e, single, related_iff, wheelReading, Wheel, and_assoc]
  · exact ⟨⟨request (ofBase "paramaratha" .chariotPiece) .yat, some (.other,"ratha")⟩, rfl⟩
  · exact ⟨⟨request (ofBase "ratha" .load) .yat, none⟩, rfl⟩

-- coverage: 4.3.122 | exactDraught | A conveyance as the preceding member of a ratha compound replaces yat by añ in the part reading.
-- reading: 4.3.122 | exactDraught | Kāśikā takes patra as vāhana, with the chariot-part restriction explicit in Tattvabodhinī. | Segmented compound, preceding member sense and genitive association to a chariot part. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactDraught : RuleExact "4.3.122" (chariot true) draughtReading := by
  constructor
  · intro q
    rcases e : q.parts with _ | ⟨a,b⟩ <;>
      simp [chariot, e, single, related_iff, draughtReading, Wheel, and_assoc, and_left_comm, and_comm]
  · exact ⟨⟨request (ofBase "aśvaratha" .chariotPiece) .anj, some (.conveyance,"ratha")⟩, rfl⟩
  · exact ⟨⟨request (ofBase "paramaratha" .chariotPiece) .anj, some (.other,"ratha")⟩, rfl⟩

structure Transport extends Ask where
  sourceUse : FirstMember

def burden (q : Transport) :=
  let f := q.input
  give q.toAsk (related f && (["adhvaryu","pariṣad"].contains f.stem ||
    q.sourceUse == .conveyance && f.target == .load)) [.anj]

def burdenReading (q : Transport) :=
  Related q.input ∧ (q.input.stem = "adhvaryu" ∨ q.input.stem = "pariṣad" ∨
    (q.sourceUse = .conveyance ∧ q.input.target = .load)) ∧ Single q.toAsk .anj

-- coverage: 4.3.123 | exactLoad | Añ applies to adhvaryu and pariṣad, and to a conveyance only for what is to be carried.
-- reading: 4.3.123 | exactLoad | Kāśikā and Nyāsa restrict the semantic patra branch to vāhya. The preceding ratha condition has ceased. | Lexeme, conveyance meaning, load referent and genitive association. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactLoad : RuleExact "4.3.123" burden burdenReading := by
  constructor
  · intro q; simp [burden, single, related_iff, burdenReading, and_assoc, or_assoc]
  · exact ⟨⟨request (ofBase "uṣṭra" .load) .anj, .conveyance⟩, rfl⟩
  · exact ⟨⟨request (ofBase "uṣṭra") .anj, .conveyance⟩, rfl⟩

def plough (q : Ask) :=
  give q (related q.input && ["hala","sīra"].contains q.input.stem) [.thak]
def ploughReading (q : Ask) := Related q.input ∧
  (q.input.stem = "hala" ∨ q.input.stem = "sīra") ∧ Single q .thak

-- coverage: 4.3.124 | exactPlough | The associated-object reading of either hala or sīra selects ṭhak without the preceding load restriction.
-- reading: 4.3.124 | exactPlough | Kāśikā treats the two plough terms as exceptions to aṇ in tasya idam. | Genitive analysis, lexeme and intended relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactPlough : RuleExact "4.3.124" plough ploughReading := by
  constructor
  · intro q; simp [plough, ploughReading, single, related_iff, and_assoc]
  · exact ⟨request (ofBase "sīra") .thak, rfl⟩
  · exact ⟨request {stem := "hala"} .thak, rfl⟩

/-- The lexical group headed by devāsura is supplied as a class,
including e.g. rakṣo'sura. The vārttika in the Kāśikā excludes this
class only in hostility. The natural feminine gender of the outcome
is a subsequent property. Compare Bālamanoramā at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.125.htm . -/
inductive Compound where
  | devasuradi | otherDvandva | other
  deriving DecidableEq

structure Alliance extends Ask where
  sourceType : Compound

def alliance (q : Alliance) :=
  let ok := match q.input.target with
    | .marriage => q.sourceType != .other
    | .hostility => q.sourceType == .otherDvandva
    | _ => false
  give q.toAsk (related q.input && ok) [.vun]

def allianceReading (q : Alliance) :=
  Related q.input ∧ (q.sourceType = .devasuradi ∨ q.sourceType = .otherDvandva) ∧
    (q.input.target = .marriage ∨
      (q.input.target = .hostility ∧ q.sourceType ≠ .devasuradi)) ∧ Single q.toAsk .vun

-- coverage: 4.3.125 | exactAlliance | Dvandvas select vun for marriage or hostility, with devāsurādi excluded from hostility alone.
-- reading: 4.3.125 | exactAlliance | Kāśikā includes the hostility vārttika, and takes maithunikā as marriage. | Dvandva classification with independently supplied devāsurādi membership, genitive connection and referent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactAlliance : RuleExact "4.3.125" alliance allianceReading := by
  constructor
  · intro q
    cases h : q.sourceType <;> cases e : q.input.target <;>
      simp [alliance, single, related_iff, allianceReading, e, h, and_assoc]
  · exact ⟨⟨request (ofBase "devāsura" .marriage) .vun, .devasuradi⟩, rfl⟩
  · exact ⟨⟨request (ofBase "devāsura" .hostility) .vun, .devasuradi⟩, rfl⟩

inductive Group where
  | gotra | school | other
  deriving DecidableEq

structure Affiliation extends Ask where
  group : Group

def doctrinal (f : Frame) := [Referent.law, .recitation].contains f.target
def Doctrine (f : Frame) := f.target = .law ∨ f.target = .recitation

def groupMark (q : Affiliation) :=
  give q.toAsk (related q.input && (q.group == .gotra ||
    q.group == .school && doctrinal q.input)) [.vunj]
def groupReading (q : Affiliation) :=
  Related q.input ∧ (q.group = .gotra ∨ (q.group = .school ∧ Doctrine q.input)) ∧
    Single q.toAsk .vunj

-- coverage: 4.3.126 | exactGroup | Gotra selects vuñ generally and caraṇa selects it for dharma or transmission of the text.
-- reading: 4.3.126 | exactGroup | Kāśikā and Nyāsa restrict the caraṇa branch alone at this initial step before separate exceptions. | Analyzed lineage or school denotation, object and genitive association. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactGroup : RuleExact "4.3.126" groupMark groupReading := by
  constructor
  · intro q; simp [groupMark, single, related_iff, groupReading, doctrinal, Doctrine, and_assoc]
  · exact ⟨⟨request (ofBase "kāṭha" .law) .vunj, .school⟩, rfl⟩
  · exact ⟨⟨request (ofBase "kāṭha" .society) .vunj, .school⟩, rfl⟩

/-- A brand identifies the owner of the marked item. An emblem is
characteristic of the marked group itself. Ghoṣa is included as in
the commentary, hence no one-to-one pairing. -/
def corporate (f : Frame) :=
  [Referent.society,.brand,.emblem,.cry].contains f.target
def Corporate (f : Frame) := f.target = .society ∨ f.target = .brand ∨
    f.target = .emblem ∨ f.target = .cry

structure Ancestry extends Affiliation where
  last : Option Mark

def clan (q : Ancestry) :=
  give q.toAsk (related q.input && q.group == .gotra &&
    [some Mark.anj,some .yanj,some .inj].contains q.last && corporate q.input) [.an]

def clanReading (q : Ancestry) :=
  Related q.input ∧ q.group = .gotra ∧
    (q.last = some .anj ∨ q.last = some .yanj ∨ q.last = some .inj) ∧
    Corporate q.input ∧ Single q.toAsk .an

-- coverage: 4.3.127 | exactClan | A gotra in añ, yañ or iñ takes aṇ in each of the four corporate meanings including ghoṣa.
-- reading: 4.3.127 | exactClan | Kāśikā with its ghoṣa addition and the preceding gotra scope, taking the cross product rather than ordered correspondence. | Actual final suffix of the gotra, intended corporate meaning and support. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactClan : RuleExact "4.3.127" clan clanReading := by
  constructor
  · intro q; simp [clan, single, related_iff, clanReading, corporate, Corporate, and_assoc]
  · exact ⟨⟨⟨request (ofBase "gārgya" .cry) .an, .gotra⟩, some .yanj⟩, rfl⟩
  · exact ⟨⟨⟨request (ofBase "gārgya" .law) .an, .gotra⟩, some .yanj⟩, rfl⟩

def sakala (q : Affiliation) :=
  give q.toAsk (related q.input && q.group == .school && q.input.stem == "śākala" &&
    corporate q.input) [.an,.vunj]
def sakalaReading (q : Affiliation) :=
  Related q.input ∧ q.group = .school ∧ q.input.stem = "śākala" ∧
    Corporate q.input ∧ EitherMark q.toAsk .an .vunj

-- coverage: 4.3.128 | exactSakala | For the Śākala school and the four corporate readings allow aṇ alongside vuñ.
-- reading: 4.3.128 | exactSakala | Kāśikā explicitly gives both results for each meaning. This is a special school prescription beyond the general restriction in 4.3.126. | Identification as an adherent of the school, referent and genitive relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactSakala : RuleExact "4.3.128" sakala sakalaReading := by
  constructor
  · intro q; simp [sakala, pair, related_iff, sakalaReading, corporate, Corporate, and_assoc]
  · exact ⟨⟨request (ofBase "śākala" .emblem) .vunj, .school⟩, rfl⟩
  · exact ⟨⟨request (ofBase "śākala" .law) .an, .school⟩, rfl⟩

def reciters (q : Ask) :=
  give q (related q.input && doctrinal q.input &&
    ["chandoga","aukthika","yājñika","bahvṛca","naṭa"].contains q.input.stem) [.nya]
def reciterReading (q : Ask) :=
  Related q.input ∧ Doctrine q.input ∧
    (q.input.stem = "chandoga" ∨ q.input.stem = "aukthika" ∨ q.input.stem = "yājñika" ∨
     q.input.stem = "bahvṛca" ∨ q.input.stem = "naṭa") ∧ Single q .nya

-- coverage: 4.3.129 | exactReciters | The five named sources select ñya solely for dharma and āmnāya, including naṭa by association.
-- reading: 4.3.129 | exactReciters | Kāśikā ends the corporate meanings, replacing school vuñ or ordinary aṇ. | Canonical school and performer lexemes, intended meaning and supporting case. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactReciters : RuleExact "4.3.129" reciters reciterReading := by
  constructor
  · intro q; simp [reciters, single, related_iff, reciterReading, doctrinal, Doctrine, and_assoc]
  · exact ⟨request (ofBase "naṭa" .law) .nya, rfl⟩
  · exact ⟨request (ofBase "naṭa" .society) .nya, rfl⟩


/-! ### Prohibitions on an individual source of proposals

The incoming list is a menu on one route, including any fallback
marks, before applying this prohibition. Other routes are separate.
We ask for the actual cancellation of at least one offending offer.
A cancellation preserves the order and multiplicity of every other
mark. Which background affixes were independently available is an
input, not a consequence of the prohibition. -/
structure Cancellation where
  input : Frame
  before : List Mark
  after : List Mark

def cancel (q : Cancellation) (b : Bool) (m : Mark) :=
  b && q.before.contains m && q.before.filter (· != m) == q.after

def Removed (m : Mark) : List Mark → List Mark → Prop
  | [], ys => ys = []
  | a :: xs, ys => (a = m ∧ Removed m xs ys) ∨
    (a ≠ m ∧ ∃ tail, ys = a :: tail ∧ Removed m xs tail)

theorem removed_iff (m : Mark) (xs ys : List Mark) :
    Removed m xs ys ↔ ys = xs.filter (· != m) := by
  induction xs generalizing ys with
  | nil => simp [Removed]
  | cons a xs ih =>
    by_cases h : a = m <;> simp [Removed, h, ih]

def DropMark (q : Cancellation) (m : Mark) : Prop :=
  m ∈ q.before ∧ Removed m q.before q.after

theorem canceled (q : Cancellation) (b : Bool) (m : Mark) :
    cancel q b m = true ↔ b = true ∧ DropMark q m := by
  simp [cancel, DropMark, removed_iff, and_assoc]
  exact fun _ _ => eq_comm

structure Pupils extends Cancellation where
  group : Group

def pupils (q : Pupils) :=
  cancel q.toCancellation (related q.input && q.group == .gotra &&
    [Referent.staffStudent, .disciple].contains q.input.target) .vunj
def pupilReading (q : Pupils) :=
  Related q.input ∧ q.group = .gotra ∧
    (q.input.target = .staffStudent ∨ q.input.target = .disciple) ∧
    DropMark q.toCancellation .vunj

-- coverage: 4.3.130 | exactPupils | Cancel the gotra vuñ proposal for daṇḍamāṇavas and antevāsins, preserving the other marks.
-- reading: 4.3.130 | exactPupils | Kāśikā and Nyāsa carry gotra from 4.3.126. They prohibit vuñ specifically. | Lineage source, genitive association, intended pupil class, and the menu on this route before and after cancellation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactPupils : RuleExact "4.3.130" pupils pupilReading := by
  constructor
  · intro q; simp [pupils, canceled, related_iff, pupilReading, and_assoc]
  · exact ⟨⟨⟨ofBase "dākṣi" .disciple, [.an,.vunj], [.an]⟩, .gotra⟩, rfl⟩
  · exact ⟨⟨⟨ofBase "dākṣi" .disciple, [.an,.vunj], []⟩, .gotra⟩, rfl⟩

def lineage (xs : List String) (m : Mark) (q : Affiliation) :=
  give q.toAsk (related q.input && q.group == .gotra && xs.contains q.input.stem) [m]

def raivatika : List String :=
  ["raivatika","svāpiśi","kṣaimavṛddhi","gauragrīvi","audameyi","audavāhi","baijavāpi"]

def seven (q : Affiliation) :=
  Related q.input ∧ q.group = .gotra ∧
    (q.input.stem = "raivatika" ∨ q.input.stem = "svāpiśi" ∨ q.input.stem = "kṣaimavṛddhi" ∨
     q.input.stem = "gauragrīvi" ∨ q.input.stem = "audameyi" ∨ q.input.stem = "audavāhi" ∨
     q.input.stem = "baijavāpi") ∧ Single q.toAsk .cha

-- coverage: 4.3.131 | exactSeven | All seven entries of raivatikādi select cha in the lineage association.
-- reading: 4.3.131 | exactSeven | Kāśikā lists seven gotra derivatives, replacing the gotra proposal vuñ. | Normalized gotra lexeme, lineage analysis and genitive relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactSeven : RuleExact "4.3.131" (lineage raivatika .cha) seven := by
  constructor
  · intro q; simp [lineage, single, related_iff, seven, raivatika, and_assoc]
  · exact ⟨⟨request (ofBase "svāpiśi") .cha, .gotra⟩, rfl⟩
  · exact ⟨⟨request (ofBase "raivatika") .vunj, .gotra⟩, rfl⟩

def twoGotras := lineage ["kaupiñjala","hāstipada"] .an
def twoReading (q : Affiliation) :=
  Related q.input ∧ q.group = .gotra ∧
   (q.input.stem = "kaupiñjala" ∨ q.input.stem = "hāstipada") ∧ Single q.toAsk .an

-- coverage: 4.3.132 | exactTwo | Kaupiñjala and hāstipada in the gotra use take aṇ in the genitive association.
-- reading: 4.3.132 | exactTwo | Kāśikā carries the lineage restriction and substitutes aṇ for vuñ. | Both named stems in their lineage use, intended relation and support. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactTwo : RuleExact "4.3.132" twoGotras twoReading := by
  constructor
  · intro q; simp [twoGotras, lineage, single, related_iff, twoReading, and_assoc]
  · exact ⟨⟨request (ofBase "kaupiñjala") .an, .gotra⟩, rfl⟩
  · exact ⟨⟨request (ofBase "hāstipada") .cha, .gotra⟩, rfl⟩

def atharvan (q : Affiliation) :=
  let f := q.input
  choose q.toAsk (related f && q.group == .school && doctrinal f && f.stem == "ātharvaṇika")
    [.add (f.stem.dropRight 3) .an]
def atharvanReading (q : Affiliation) :=
  Related q.input ∧ q.group = .school ∧ Doctrine q.input ∧ q.input.stem = "ātharvaṇika" ∧
    (Keep q.toAsk ∨ Does q.toAsk (.add "ātharvaṇ" .an))

-- coverage: 4.3.133 | exactAtharvan | Ātharvaṇika in the school law and recitation senses loses ika together with aṇ attachment.
-- reading: 4.3.133 | exactAtharvan | Kāśikā takes the entire ika ending away before attaching aṇ and restores the caraṇa restriction. | Analyzed school lexeme, genitive association, intended referent and proposed edited base. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactAtharvan : RuleExact "4.3.133" atharvan atharvanReading := by
  constructor
  · intro q
    have h : "ātharvaṇika".dropRight 3 = "ātharvaṇ" := rfl
    by_cases e : q.input.stem = "ātharvaṇika" <;>
      simp [atharvan, chosen, related_iff, atharvanReading, doctrinal, Doctrine, e, h, and_assoc]
  · exact ⟨⟨⟨ofBase "ātharvaṇika" .law, .perform 1 (.add "ātharvaṇ" .an)⟩, .school⟩, rfl⟩
  · exact ⟨⟨request (ofBase "ātharvaṇika" .law) .an, .school⟩, rfl⟩


/-! ## The separate material domain

Vikāra is a new state of the material cause. Avayava is a constituent.
The source classes below mean prāṇin, oṣadhi and vṛkṣa respectively,
with vanaspati included in the last as in Nyāsa. The renewed tasya
separates the two material routes from the residual route. In
particular the earlier genitive grounds alone cannot carry the
śaiṣika gha series into these proposals. -/
inductive Domain where
  | residual | substance | portion
  deriving DecidableEq

def route (f : Frame) : Option Domain :=
  if support .gen f then
    match f.sense with
    | .belonging => some .residual
    | .changed => some .substance
    | .component => if f.kind == .other then none else some .portion
    | _ => none
  else none

def product (f : Frame) := route f == some .substance
def Product (f : Frame) := Support .gen f ∧ f.sense = .changed

-- coverage: 4.3.134 | exactProduct | An altered state of the source material opens the product route for any well-supported genitive, separate from residual association.
-- reading: 4.3.134 | exactProduct | Kāśikā reads renewed tasya as terminating the śaiṣika prescriptions. Vikāra means a change in the material cause. | Analyzed product relation distinct from mere belonging or an unchanged component, supporting case and order. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactProduct : RuleExact "4.3.134" product Product := by
  constructor
  · intro f
    cases h : f.sense <;> cases e : support .gen f <;>
      simp [product, route, h, Product, ← supports, e] <;> split <;> simp
  · exact ⟨{stem := "aśman"}, rfl⟩
  · exact ⟨ofBase "hala", rfl⟩

def material (f : Frame) :=
  match route f with
  | some .substance | some .portion => true
  | _ => false

def Living (f : Frame) := f.kind = .animal ∨ f.kind = .herb ∨ f.kind = .tree
def Material (f : Frame) :=
  Support .gen f ∧ (f.sense = .changed ∨ (f.sense = .component ∧ Living f))

private def partOf (s : String) (k : Category) : Frame :=
  {stem := s, kind := k, sense := .component}

-- coverage: 4.3.135 | exactMaterial | Keep the genitive change route for every material and additionally allow a component for animals, herbs and trees.
-- reading: 4.3.135 | exactMaterial | Kāśikā takes ca to preserve vikāra and carries the resulting distribution into the following prescriptions. | Source class including vanaspati among trees, genitive support and intended material relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactMaterial : RuleExact "4.3.135" material Material := by
  constructor
  · intro f
    cases e : support .gen f <;> cases h : f.sense <;>
      simp [material, route, h, Material, ← supports, e]
    cases k : f.kind <;> simp [Living, k]
  · exact ⟨partOf "mūrvā" .herb, rfl⟩
  · exact ⟨partOf "aśman" .other, rfl⟩

theorem separate (f : Frame) (h : material f = true) : related f = false := by
  have d := (exactMaterial.iff_spec f).mp h
  rcases d.2 with e | ⟨e,_⟩ <;> simp [related, e]

def lex (xs : List String) (m : Mark) (q : Ask) :=
  give q (material q.input && xs.contains q.input.stem) [m]

def bilva : List String :=
  ["bilva","vrīhi","kāṇḍa","mudga","masūra","godhūma","ikṣu","veṇu","gavedhukā",
    "karpāsī","pāṭalī","karkandhū","kuṭīra"]

def Bilva (s : String) :=
  s = "bilva" ∨ s = "vrīhi" ∨ s = "kāṇḍa" ∨ s = "mudga" ∨ s = "masūra" ∨
  s = "godhūma" ∨ s = "ikṣu" ∨ s = "veṇu" ∨ s = "gavedhukā" ∨
  s = "karpāsī" ∨ s = "pāṭalī" ∨ s = "karkandhū" ∨ s = "kuṭīra"
def bilvaReading (q : Ask) := Material q.input ∧ Bilva q.input.stem ∧ Single q .an

-- coverage: 4.3.136 | exactBilva | Give aṇ to the thirteen bilvādi bases for a product or a licensed part, even where a sound rule would give añ.
-- reading: 4.3.136 | exactBilva | Kāśikā in the Puṣpā recension includes gavedhukā despite the separate k-penult rule. | Analyzed lexeme and source class, intended material relation and genitive support. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactBilva : RuleExact "4.3.136" (lex bilva .an) bilvaReading := by
  constructor
  · intro q; simp [lex, bilva, single, exactMaterial.iff_spec, bilvaReading, Bilva, and_assoc]
  · exact ⟨request (partOf "ikṣu" .herb) .an, rfl⟩
  · exact ⟨request (partOf "ikṣu" .herb) .anj, rfl⟩

/-- A projection of phonemic segmentation. Each entry represents one
sound, including a single entry for each diphthong or aspirated stop.
The two u constructors distinguish vowel length, without losing
nasalization or accent variants from their classes. Initial pitch is
the pitch of the first vowel, not the first written character. -/
inductive Phone where
  | k | otherConsonant | shortU | longU | otherVowel
  deriving DecidableEq

inductive Pitch where
  | high | low | svarita
  deriving DecidableEq

structure Spoken extends Ask where
  sounds : List Phone
  initial : Pitch

def penultK (xs : List Phone) :=
  match xs.reverse with
  | _ :: .k :: _ => true
  | _ => false

def KBeforeLast (xs : List Phone) := ∃ pre last, xs = pre ++ [.k,last]

theorem k_iff (xs : List Phone) : penultK xs = true ↔ KBeforeLast xs := by
  constructor
  · intro h
    unfold penultK at h
    split at h
    · rename_i last pre e
      exact ⟨pre.reverse, last, by simpa using congrArg List.reverse e⟩
    · contradiction
  · rintro ⟨pre, last, rfl⟩
    simp [penultK]

def byK (q : Spoken) := give q.toAsk (material q.input && penultK q.sounds) [.an]
def kReading (q : Spoken) := Material q.input ∧ KBeforeLast q.sounds ∧ Single q.toAsk .an

private def spindle (m : Mark) : Spoken :=
  ⟨request (partOf "tarku" .tree) m,
    [.otherConsonant,.otherVowel,.otherConsonant,.k,.shortU], .high⟩

-- coverage: 4.3.137 | exactK | Any segmented stem with k directly before its final sound takes material aṇ, overriding sound-based añ.
-- reading: 4.3.137 | exactK | Kāśikā on k as upadhā with the inherited distribution over products and components. | Phonemic analysis, source class, case and relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactK : RuleExact "4.3.137" byK kReading := by
  constructor
  · intro q; simp [byK, kReading, single, k_iff, exactMaterial.iff_spec, and_assoc]
  · exact ⟨spindle .an, rfl⟩
  · exact ⟨spindle .anj, rfl⟩

def tinLac (q : Ask) :=
  let f := q.input
  choose q (product f && ["trapu","jatu"].contains f.stem) [.add (f.stem.push 'ṣ') .an]

def tinReading (q : Ask) :=
  Product q.input ∧
  ((q.input.stem = "trapu" ∧ (Keep q ∨ Does q (.add "trapuṣ" .an))) ∨
   (q.input.stem = "jatu" ∧ (Keep q ∨ Does q (.add "jatuṣ" .an))))

-- coverage: 4.3.138 | exactTin | Append ṣ to trapu and jatu together with aṇ in a product, excluding mere parts and unaugmented alternatives.
-- reading: 4.3.138 | exactTin | Kāśikā couples ṣuk with aṇ instead of u-final añ. Neither lexeme belongs to the living classes. | Normalized lexeme, genitive product relation, proposed base after augment and suffix mark. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactTin : RuleExact "4.3.138" tinLac tinReading := by
  constructor
  · intro q
    by_cases h : q.input.stem = "trapu"
    · simp [tinLac, chosen, exactProduct.iff_spec, tinReading, h, show "trapu".push 'ṣ' = "trapuṣ" by rfl]
    · by_cases e : q.input.stem = "jatu" <;>
        simp [tinLac, chosen, exactProduct.iff_spec, tinReading, h, e, show "jatu".push 'ṣ' = "jatuṣ" by rfl]
  · exact ⟨⟨{stem := "trapu"}, .perform 1 (.add "trapuṣ" .an)⟩, rfl⟩
  · exact ⟨request {stem := "jatu"} .an, rfl⟩

def finalU (xs : List Phone) :=
  match xs.reverse with
  | .shortU :: _ | .longU :: _ => true
  | _ => false

def EndsU (xs : List Phone) :=
  ∃ pre, xs = pre ++ [.shortU] ∨ xs = pre ++ [.longU]

theorem final_iff (xs : List Phone) : finalU xs = true ↔ EndsU xs := by
  constructor
  · intro h
    unfold finalU at h
    split at h
    · rename_i pre e
      exact ⟨pre.reverse, Or.inl (by simpa using congrArg List.reverse e)⟩
    · rename_i pre e
      exact ⟨pre.reverse, Or.inr (by simpa using congrArg List.reverse e)⟩
    · contradiction
  · rintro ⟨pre, rfl | rfl⟩ <;> simp [finalU]

def byU (q : Spoken) := give q.toAsk (material q.input && finalU q.sounds) [.anj]
def uReading (q : Spoken) := Material q.input ∧ EndsU q.sounds ∧ Single q.toAsk .anj

private def cedar (m : Mark) : Spoken :=
  ⟨request (partOf "devadāru" .tree) m, [.otherConsonant,.otherVowel,.otherConsonant,
    .otherVowel,.otherConsonant,.otherVowel,.otherConsonant,.shortU], .high⟩

-- coverage: 4.3.139 | exactU | Short and long final u both trigger the general material añ proposal regardless of initial pitch.
-- reading: 4.3.139 | exactU | Kāśikā reads uvarṇa, before displacement by particular prescriptions including 4.3.137 and 4.3.138. | Segmented sound sequence, genitive, class and material relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactU : RuleExact "4.3.139" byU uReading := by
  constructor
  · intro q; simp [byU, uReading, single, final_iff, exactMaterial.iff_spec, and_assoc]
  · exact ⟨cedar .anj, rfl⟩
  · exact ⟨cedar .an, rfl⟩

def byPitch (q : Spoken) := give q.toAsk (material q.input && q.initial == .low) [.anj]
def lowReading (q : Spoken) := Material q.input ∧ q.initial = .low ∧ Single q.toAsk .anj

-- coverage: 4.3.140 | exactLow | Initial anudātta independently proposes añ on a product or licensed component without a final-u condition.
-- reading: 4.3.140 | exactLow | Kāśikā carries añ while adding a separate source of the proposal, before lexical overrides. | Accent of the first vowel, supporting analysis and intended relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactLow : RuleExact "4.3.140" byPitch lowReading := by
  constructor
  · intro q; simp [byPitch, lowReading, single, exactMaterial.iff_spec, and_assoc]
  · exact ⟨⟨request (partOf "kapittha" .tree) .anj, [.otherConsonant,.otherVowel,
      .otherConsonant,.otherVowel,.otherConsonant,.otherConsonant,.otherVowel], .low⟩, rfl⟩
  · exact ⟨cedar .anj, rfl⟩

/-- Four entries have añ already by initial pitch and four do not.
Vā therefore restores aṇ in the first group and adds añ in the second.
The Puṣpā list uses śiṃśapā and spandana. -/
def palasa (q : Ask) :=
  let low := ["palāśa","khadira","śiṃśapā","spandana"].contains q.input.stem
  let high := ["karīra","śirīṣa","yavāsa","vikaṅkata"].contains q.input.stem
  give q (material q.input && (low || high)) [.anj,.an]

def palasaReading (q : Ask) :=
  Material q.input ∧ (q.input.stem = "palāśa" ∨ q.input.stem = "khadira" ∨
    q.input.stem = "śiṃśapā" ∨ q.input.stem = "spandana" ∨ q.input.stem = "karīra" ∨
    q.input.stem = "śirīṣa" ∨ q.input.stem = "yavāsa" ∨ q.input.stem = "vikaṅkata") ∧
    EitherMark q .anj .an

-- coverage: 4.3.141 | exactPalasa | Either añ or aṇ is available throughout the eight-entry palāśādi list on both sides of the pitch split.
-- reading: 4.3.141 | exactPalasa | Kāśikā reads ubhayatravibhāṣā, with an existing añ on the first four and otherwise ordinary aṇ on the others. | Canonical Puṣpā lexemes, source class and supported material relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactPalasa : RuleExact "4.3.141" palasa palasaReading := by
  constructor
  · intro q; simp [palasa, palasaReading, pair, exactMaterial.iff_spec, and_assoc, or_assoc]
  · exact ⟨request (partOf "palāśa" .tree) .an, rfl⟩
  · exact ⟨request (partOf "karīra" .tree) .vunj, rfl⟩

def samiReading (q : Ask) := Material q.input ∧ q.input.stem = "śamī" ∧ Single q .tlanj

-- coverage: 4.3.142 | exactSami | Śamī selects ṭlañ in the product and component domain.
-- reading: 4.3.142 | exactSami | Kāśikā treats this special marker as an exception to añ. | Śamī lexeme, source class, intended sense and supporting case. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactSami : RuleExact "4.3.142" (lex ["śamī"] .tlanj) samiReading := by
  constructor
  · intro q; simp [lex, samiReading, single, exactMaterial.iff_spec, and_assoc]
  · exact ⟨request (partOf "śamī" .tree) .tlanj, rfl⟩
  · exact ⟨request (partOf "śamī" .tree) .anj, rfl⟩


/-! ## General and special mayaṭ

Bhāṣā and the exclusion of food and clothing are the joint
conditions of 4.3.143 and 4.3.144. We follow the separate statements
of the Kāśikā from 4.3.145 onward, which do not repeat that joint
restriction. In particular a named flour cake and a rice offering
have their own explicit prescriptions. The default in 4.3.143 can
operate even with a more specific competing affix. Actual precedence
of individual exceptions to these defaults is a separate step. -/

inductive Use where
  | food | clothing | other
  deriving DecidableEq

def ordinary (f : Frame) (u : Use) :=
  material f && f.register == .ordinary && u != .food && u != .clothing

def Ordinary (f : Frame) (u : Use) :=
  Material f ∧ f.register = .ordinary ∧ u = .other

theorem ordinary_iff (f : Frame) (u : Use) : ordinary f u = true ↔ Ordinary f u := by
  cases u <;> simp [ordinary, Ordinary, exactMaterial.iff_spec]

structure Speaking extends OptionAsk where
  use : Use

def freely (q : Speaking) := also q.toOptionAsk (ordinary q.input q.use) .mayat
def freeReading (q : Speaking) :=
  Ordinary q.input q.use ∧ Include q.toOptionAsk .mayat

-- coverage: 4.3.143 | exactFree | In ordinary usage outside food and clothing, add mayaṭ to any product or licensed part while retaining the competing options.
-- reading: 4.3.143 | exactFree | Kāśikā takes etayoḥ to extend the option even to sources with particular competing prescriptions. | Register, use of the referent, material analysis and independently available operations on this source. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactFree : RuleExact "4.3.143" freely freeReading := by
  constructor
  · intro q; simp [freely, included, freeReading, ordinary_iff]
  · exact ⟨⟨⟨request {stem := "kapota", kind := .animal} .anj, [.add "kapota" .anj]⟩, .other⟩, rfl⟩
  · exact ⟨⟨⟨request {stem := "mudga", kind := .herb} .mayat, [.add "mudga" .an]⟩, .food⟩, rfl⟩

def vowel : Phone → Bool
  | .k | .otherConsonant => false
  | _ => true

def nuclei : List Phone → Nat
  | [] => 0
  | a :: l => if vowel a then nuclei l + 1 else nuclei l

theorem nuclei_eq (l : List Phone) : nuclei l = (l.filter vowel).length := by
  induction l with
  | nil => rfl
  | cons a t ih => cases a <;> simp [nuclei, ih, vowel]

/-- Vṛddha is the actual technical designation including sources
designated by other rules than initial vowel quality. Śarādi uses
mṛd as the unsandhied form of mṛt. Nitya also has the independent
monosyllable force described by the Kāśikā. -/
structure Obligation extends Speaking where
  vrddha : Bool
  sounds : List Phone

def obligatory (q : Obligation) :=
  let group := ["śara","darbha","mṛd","kuṭī","tṛṇa","soma","balvaja"]
  give q.toAsk (ordinary q.input q.use &&
    (q.vrddha || group.contains q.input.stem || nuclei q.sounds == 1)) [.mayat]

def Reed (s : String) :=
  s = "śara" ∨ s = "darbha" ∨ s = "mṛd" ∨ s = "kuṭī" ∨
  s = "tṛṇa" ∨ s = "soma" ∨ s = "balvaja"

def fixedReading (q : Obligation) :=
  Ordinary q.input q.use ∧
    (q.vrddha = true ∨ Reed q.input.stem ∨ (q.sounds.filter vowel).length = 1) ∧
    Single q.toAsk .mayat

private def bark (m : Mark) : Obligation :=
  ⟨⟨⟨request {stem := "tvac"} m, [.add "tvac" .an]⟩,.other⟩, false,
    [.otherConsonant,.otherConsonant,.otherVowel,.otherConsonant]⟩

-- coverage: 4.3.144 | exactFixed | Make mayaṭ obligatory for vṛddha, seven śarādi bases and monosyllables in the ordinary nonfood, nonclothing domain.
-- reading: 4.3.144 | exactFixed | Kāśikā expressly extends nitya to ekāc and carries the two preceding restrictions. | Technical vṛddha status, phonemes, lexical citation, register, use and supported relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactFixed : RuleExact "4.3.144" obligatory fixedReading := by
  constructor
  · intro q
    simp [obligatory, single, ordinary_iff, nuclei_eq, fixedReading, Reed, and_assoc, or_assoc]
  · exact ⟨bark .mayat, rfl⟩
  · exact ⟨bark .an, rfl⟩

theorem bark_override : freely (bark .an).toSpeaking = true ∧ obligatory (bark .an) = false := by
  decide

def dung (q : Ask) :=
  give q (related q.input && q.input.stem == "go" && q.input.target == .dung) [.mayat]
def dungReading (q : Ask) :=
  Related q.input ∧ q.input.stem = "go" ∧ q.input.target = .dung ∧ Single q .mayat

-- coverage: 4.3.145 | exactDung | For cow dung choose mayaṭ in the genitive association, distinct from the two material routes.
-- reading: 4.3.145 | exactDung | Kāśikā and Nyāsa explicitly locate purīṣa under tasya idam and distinguish go under 4.3.160. | Cow lexeme, dung as the intended object, genitive and relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactDung : RuleExact "4.3.145" dung dungReading := by
  constructor
  · intro q; simp [dung, single, related_iff, dungReading, and_assoc]
  · exact ⟨request (ofBase "go" .dung) .mayat, rfl⟩
  · exact ⟨request {stem := "go", target := .dung} .mayat, rfl⟩

/-- Cake here is apūpa, and offering denotes the distinct sacrificial
puroḍāśa. For the conventional name piṣṭaka and the explicit contrast
with the offering see Bālamanoramā at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.147.htm . -/
def flour (special : Bool) (q : Ask) :=
  let f := q.input
  let cakeName := f.named && f.target == .cake
  give q (product f && f.stem == "piṣṭa" && (!special || cakeName))
    [if special then .kan else .mayat]

def flourReading (q : Ask) := Product q.input ∧ q.input.stem = "piṣṭa" ∧ Single q .mayat
def cakeReading (q : Ask) :=
  Product q.input ∧ q.input.stem = "piṣṭa" ∧ q.input.named = true ∧
    q.input.target = .cake ∧ Single q .kan

-- coverage: 4.3.146 | exactFlour | Give obligatory mayaṭ to a changed state of piṣṭa at the flour rule before the naming exception.
-- reading: 4.3.146 | exactFlour | Kāśikā restricts this prescription to vikāra and displaces aṇ. | Flour lexeme, supporting genitive and intended product. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactFlour : RuleExact "4.3.146" (flour false) flourReading := by
  constructor
  · intro q; simp [flour, single, exactProduct.iff_spec, flourReading, and_assoc]
  · exact ⟨request {stem := "piṣṭa"} .mayat, rfl⟩
  · exact ⟨request {stem := "piṣṭa"} .an, rfl⟩

-- coverage: 4.3.147 | exactCake | For the conventional name of the flour cake apūpa replace mayaṭ by kan, excluding the sacrificial puroḍāśa.
-- reading: 4.3.147 | exactCake | Kāśikā on the named flour product, with Bālamanoramā specifying the conventional cake referent. | Genitive modification relation, piṣṭa source, kind of cake and naming status of the whole. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactCake : RuleExact "4.3.147" (flour true) cakeReading := by
  constructor
  · intro q; simp [flour, single, exactProduct.iff_spec, cakeReading, and_assoc]
  · exact ⟨request {stem := "piṣṭa", named := true, target := .cake} .kan, rfl⟩
  · exact ⟨request {stem := "piṣṭa", named := true, target := .offering} .kan, rfl⟩

def rice (q : Ask) :=
  give q (product q.input && q.input.stem == "vrīhi" && q.input.target == .offering) [.mayat]
def riceReading (q : Ask) :=
  Product q.input ∧ q.input.stem = "vrīhi" ∧ q.input.target = .offering ∧ Single q .mayat

-- coverage: 4.3.148 | exactRice | Rice takes mayaṭ for the sacrificial cake puroḍāśa in the product sense alone.
-- reading: 4.3.148 | exactRice | Kāśikā displaces the bilvādi aṇ for the offering and resumes mayaṭ, without the preceding naming condition. | Rice lexeme, offering identity, modification and supporting case. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactRice : RuleExact "4.3.148" rice riceReading := by
  constructor
  · intro q; simp [rice, single, exactProduct.iff_spec, riceReading, and_assoc]
  · exact ⟨request {stem := "vrīhi", kind := .herb, target := .offering} .mayat, rfl⟩
  · exact ⟨request {stem := "vrīhi", kind := .herb, target := .cake} .mayat, rfl⟩

def grains (q : Ask) :=
  give q (material q.input && !q.input.named && ["tila","yava"].contains q.input.stem) [.mayat]
def grainReading (q : Ask) := Material q.input ∧ q.input.named = false ∧
  (q.input.stem = "tila" ∨ q.input.stem = "yava") ∧ Single q .mayat

-- coverage: 4.3.149 | exactGrains | Sesame and barley take this mayaṭ for a product or part only outside established names.
-- reading: 4.3.149 | exactGrains | Kāśikā carries both meanings and excludes the names exemplified by taila and yāvaka. | Grain lexeme, genitive relation, source class and conventional naming. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactGrains : RuleExact "4.3.149" grains grainReading := by
  constructor
  · intro q; simp [grains, single, exactMaterial.iff_spec, grainReading, and_assoc]
  · exact ⟨request (partOf "tila" .herb) .mayat, rfl⟩
  · exact ⟨request {stem := "tila", kind := .herb, named := true} .mayat, rfl⟩

def vedicTwo (f : Frame) (xs : List Phone) :=
  material f && f.register == .vedic && nuclei xs == 2

def VedicTwo (f : Frame) (xs : List Phone) :=
  Material f ∧ f.register = .vedic ∧ (xs.filter vowel).length = 2

theorem vedic_iff (f : Frame) (xs : List Phone) : vedicTwo f xs = true ↔ VedicTwo f xs := by
  simp [vedicTwo, VedicTwo, nuclei_eq, exactMaterial.iff_spec, and_assoc]

def inChandas (q : Spoken) := give q.toAsk (vedicTwo q.input q.sounds) [.mayat]
def chandasReading (q : Spoken) :=
  VedicTwo q.input q.sounds ∧ Single q.toAsk .mayat

private def blade (r : Register) : Spoken :=
  ⟨request {stem := "śara", register := r, kind := .herb} .mayat,
    [.otherConsonant,.otherVowel,.otherConsonant,.otherVowel], .high⟩

-- coverage: 4.3.150 | exactVedic | Vedic usage gives mayaṭ on every two-vowel base in the material domain before the prohibition.
-- reading: 4.3.150 | exactVedic | Kāśikā introduces the chandas rule independently of ordinary usage and illustrates even clothing. | Register, segmented sounds and supporting genitive product or component analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactVedic : RuleExact "4.3.150" inChandas chandasReading := by
  constructor
  · intro q; simp [inChandas, single, vedic_iff, chandasReading]
  · exact ⟨blade .vedic, rfl⟩
  · exact ⟨blade .ordinary, rfl⟩

structure VedicMenu extends Cancellation where
  sounds : List Phone

def noMayat (q : VedicMenu) :=
  cancel q.toCancellation
    (vedicTwo q.input q.sounds && (q.sounds.contains .shortU ||
      ["vardhra","bilva"].contains q.input.stem)) .mayat

def prohibition (q : VedicMenu) :=
  VedicTwo q.input q.sounds ∧
    (Phone.shortU ∈ q.sounds ∨ q.input.stem = "vardhra" ∨ q.input.stem = "bilva") ∧
    DropMark q.toCancellation .mayat

-- coverage: 4.3.151 | exactVedicBlock | Remove Vedic two-vowel mayaṭ for vardhra, bilva or any occurrence of short u. Long ū alone does not block.
-- reading: 4.3.151 | exactVedicBlock | Kāśikā takes t to restrict quantity and matup to include sounds inside a stem. | Input sounds, lexical identity, register, material analysis and the menu before and after cancellation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactVedicBlock : RuleExact "4.3.151" noMayat prohibition := by
  constructor
  · intro q; simp [noMayat, canceled, vedic_iff, prohibition, and_assoc]
  · exact ⟨⟨⟨{stem := "muñja", register := .vedic, kind := .herb}, [.mayat,.anj], [.anj]⟩,
      [.otherConsonant,.shortU,.otherConsonant,.otherConsonant,.otherVowel]⟩, rfl⟩
  · exact ⟨⟨⟨{stem := "dhūma", register := .vedic}, [.mayat], []⟩,
      [.otherConsonant,.longU,.otherConsonant,.otherVowel]⟩, rfl⟩


/-! ## More specific material proposals

For these rules the general options in 4.3.143 and the special
prescriptions are kept distinct. In particular a local addition of
añ does not itself say whether a separate mayaṭ can still operate.
The lexical lists are those of the same Puṣpā recension. -/

def palm (q : Ask) :=
  let f := q.input
  let plain := ["bārhiṇa","indrāliśa","indrādṛśa","indrāyudha","cāpa","śyāmāka","pīyūkṣā"]
  give q (material f && (plain.contains f.stem || f.stem == "tāla" && f.target == .bow)) [.an]

def palmReading (q : Ask) :=
  Material q.input ∧
    (q.input.stem = "bārhiṇa" ∨ q.input.stem = "indrāliśa" ∨ q.input.stem = "indrādṛśa" ∨
     q.input.stem = "indrāyudha" ∨ q.input.stem = "cāpa" ∨ q.input.stem = "śyāmāka" ∨
     q.input.stem = "pīyūkṣā" ∨ (q.input.stem = "tāla" ∧ q.input.target = .bow)) ∧
    Single q .an

-- coverage: 4.3.152 | exactPalm | Tālādi licenses aṇ for seven unqualified entries and tāla specifically for a bow.
-- reading: 4.3.152 | exactPalm | Kāśikā with the gaṇasūtra tālād dhanuṣi, overriding the otherwise applicable mayaṭ or añ. | Normalized Puṣpā lexeme, target, source class, material relation and supporting case. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactPalm : RuleExact "4.3.152" palm palmReading := by
  constructor
  · intro q; simp [palm, single, exactMaterial.iff_spec, palmReading, and_assoc, or_assoc]
  · exact ⟨request {stem := "tāla", kind := .tree, target := .bow} .an, rfl⟩
  · exact ⟨request {stem := "tāla", kind := .tree} .an, rfl⟩

/-- A measure in the target slot denotes a standard measure or
weight, e.g. the niṣka, as opposed to an arbitrary object merely
having some weight. The lexical meaning is independent of spelling. -/
inductive Substance where
  | gold | otherMetal | nonMetal
  deriving DecidableEq

structure MetalUse extends Ask where
  denotes : Substance

def weigh (q : MetalUse) :=
  give q.toAsk (product q.input && q.input.target == .measure && q.denotes == .gold) [.an]
def goldReading (q : MetalUse) :=
  Product q.input ∧ q.input.target = .measure ∧ q.denotes = .gold ∧ Single q.toAsk .an

-- coverage: 4.3.153 | exactGold | Any term denoting gold takes aṇ when the product is a measure or standard weight.
-- reading: 4.3.153 | exactGold | Kāśikā reads the plural jātarūpebhyaḥ semantically, covering all gold synonyms while excluding an ordinary rod. | Material denotation, target as measure, genitive and product relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactGold : RuleExact "4.3.153" weigh goldReading := by
  constructor
  · intro q; simp [weigh, single, exactProduct.iff_spec, goldReading, and_assoc]
  · exact ⟨⟨request {stem := "hāṭaka", target := .measure} .an, .gold⟩, rfl⟩
  · exact ⟨⟨request {stem := "hāṭaka"} .an, .gold⟩, rfl⟩

def silver : List String :=
  ["rajata","sīsa","loha","udumbara","nīladāru","rohitaka","bibhītaka",
    "pītadāru","tīvradāru","trikaṇṭaka","kaṇṭakāra"]

def animals (q : Ask) :=
  give q (material q.input && (q.input.kind == .animal || silver.contains q.input.stem)) [.anj]

def Rajata (s : String) :=
  s = "rajata" ∨ s = "sīsa" ∨ s = "loha" ∨ s = "udumbara" ∨ s = "nīladāru" ∨
  s = "rohitaka" ∨ s = "bibhītaka" ∨ s = "pītadāru" ∨ s = "tīvradāru" ∨
  s = "trikaṇṭaka" ∨ s = "kaṇṭakāra"

def animalReading (q : Ask) :=
  Material q.input ∧ (q.input.kind = .animal ∨ Rajata q.input.stem) ∧ Single q .anj

-- coverage: 4.3.154 | exactAnimals | Prāṇin or any of eleven rajatādi bases gives material añ, also on bases already qualifying through pitch.
-- reading: 4.3.154 | exactAnimals | Kāśikā in the Puṣpā recension includes pītadāru, before special animal prescriptions such as 4.3.157. | Source denotation including the open prāṇin class, stem, relation and supporting case. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactAnimals : RuleExact "4.3.154" animals animalReading := by
  constructor
  · intro q; simp [animals, single, exactMaterial.iff_spec, silver, Rajata, animalReading, and_assoc]
  · exact ⟨request (partOf "kapota" .animal) .anj, rfl⟩
  · exact ⟨request (partOf "rajata" .other) .anj, rfl⟩

def camelReading (q : Ask) :=
  Material q.input ∧ q.input.stem = "uṣṭra" ∧ Single q .vunj

-- coverage: 4.3.157 | exactCamel | Uṣṭra receives vuñ for a product or component in place of the general prāṇin añ.
-- reading: 4.3.157 | exactCamel | Kāśikā on the lexical exception for the camel. | Camel lexeme and source class, supporting case and material relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactCamel : RuleExact "4.3.157" (lex ["uṣṭra"] .vunj) camelReading := by
  constructor
  · intro q; simp [lex, single, exactMaterial.iff_spec, camelReading, and_assoc]
  · exact ⟨request (partOf "uṣṭra" .animal) .vunj, rfl⟩
  · exact ⟨request (partOf "uṣṭra" .animal) .anj, rfl⟩

theorem camel_competition (q : Ask) (ha : animals q = true)
    (hb : lex ["uṣṭra"] .vunj q = true) : Keep q := by
  rcases ((exactAnimals.iff_spec q).mp ha).2.2 with p | p
  · exact p
  rcases ((exactCamel.iff_spec q).mp hb).2.2 with r | r
  · exact r
  cases (show Action.perform q.input.source (.add q.input.stem .anj) =
    Action.perform q.input.source (.add q.input.stem .vunj) from p.symm.trans r)

/-- Nyāsa and Bālamanoramā explicitly identify different fallback marks
for flax and wool, despite their segmentally similar realizations.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.158.htm -/
def fibre (q : Ask) :=
  let other := if q.input.stem == "umā" then Mark.an else .anj
  give q (material q.input && ["umā","ūrṇā"].contains q.input.stem) [.vunj,other]
def fibreReading (q : Ask) :=
  Material q.input ∧ ((q.input.stem = "umā" ∧ EitherMark q .vunj .an) ∨
    (q.input.stem = "ūrṇā" ∧ EitherMark q .vunj .anj))

-- coverage: 4.3.158 | exactFibre | Optional vuñ alternates with aṇ on umā but with añ on ūrṇā.
-- reading: 4.3.158 | exactFibre | Kāśikā on both alternatives, with Nyāsa identifying the pitch-sensitive defaults. | Flax and wool lexemes, intended material sense, source class and genitive. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactFibre : RuleExact "4.3.158" fibre fibreReading := by
  constructor
  · intro q
    by_cases h : q.input.stem = "umā" <;>
      simp [fibre, pair, exactMaterial.iff_spec, fibreReading, h, and_assoc]
  · exact ⟨request {stem := "ūrṇā"} .anj, rfl⟩
  · exact ⟨request {stem := "ūrṇā"} .an, rfl⟩

def doeReading (q : Ask) :=
  Material q.input ∧ q.input.stem = "eṇī" ∧ Single q .dhanj

-- coverage: 4.3.159 | exactDoe | Eṇī receives ḍhañ in the material domain while the masculine eṇa remains outside the exception.
-- reading: 4.3.159 | exactDoe | Kāśikā explicitly contrasts the feminine and masculine antelope lexemes. | Gender-specific citation, source class and supported material relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactDoe : RuleExact "4.3.159" (lex ["eṇī"] .dhanj) doeReading := by
  constructor
  · intro q; simp [lex, single, exactMaterial.iff_spec, doeReading, and_assoc]
  · exact ⟨request (partOf "eṇī" .animal) .dhanj, rfl⟩
  · exact ⟨request (partOf "eṇa" .animal) .dhanj, rfl⟩

def bovine := lex ["go","payas"] .yat
def bovineReading (q : Ask) := Material q.input ∧
  (q.input.stem = "go" ∨ q.input.stem = "payas") ∧ Single q .yat

-- coverage: 4.3.160 | exactBovine | Go and payas receive yat on a product or licensed part, with no requirement that the prior suffix begin with a vowel.
-- reading: 4.3.160 | exactBovine | Kāśikā extends yat even to the mayaṭ context and distinguishes purīṣa as a separate association. | Cow or milk lexeme, source class and supported material relationship. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactBovine : RuleExact "4.3.160" bovine bovineReading := by
  constructor
  · intro q; simp [bovine, lex, single, exactMaterial.iff_spec, bovineReading, and_assoc]
  · exact ⟨request {stem := "payas"} .yat, rfl⟩
  · exact ⟨request (ofBase "go" .dung) .yat, rfl⟩

theorem dung_disjoint (q : Ask) (h : dung q = true) : bovine q = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have rel := (related_iff q.input).mpr ((exactDung.iff_spec q).mp h).1
  have mat := (exactMaterial.iff_spec q.input).mpr ((exactBovine.iff_spec q).mp yes).1
  rw [separate _ mat] at rel
  contradiction

def woodReading (q : Ask) := Material q.input ∧ q.input.stem = "dru" ∧ Single q .yat

-- coverage: 4.3.161 | exactWood | Dru receives yat in the material domain before the measure exception, displacing the u-final proposal.
-- reading: 4.3.161 | exactWood | Kāśikā carries yat from the preceding rule. | Dru lexeme, source class, intended relation and supporting case. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactWood : RuleExact "4.3.161" (lex ["dru"] .yat) woodReading := by
  constructor
  · intro q; simp [lex, single, exactMaterial.iff_spec, woodReading, and_assoc]
  · exact ⟨request (partOf "dru" .tree) .yat, rfl⟩
  · exact ⟨request (partOf "dru" .tree) .anj, rfl⟩

def woodMeasure (q : Ask) :=
  give q (product q.input && q.input.stem == "dru" && q.input.target == .measure) [.vaya]
def measureReading (q : Ask) := Product q.input ∧ q.input.stem = "dru" ∧
  q.input.target = .measure ∧ Single q .vaya

-- coverage: 4.3.162 | exactWoodMeasure | Only a measure made of dru selects vaya in place of yat.
-- reading: 4.3.162 | exactWoodMeasure | Kāśikā takes māna as a specific product, distinct from an unchanged component. | Dru lexeme, measure referent, genitive case and modification. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactWoodMeasure : RuleExact "4.3.162" woodMeasure measureReading := by
  constructor
  · intro q; simp [woodMeasure, single, exactProduct.iff_spec, measureReading, and_assoc]
  · exact ⟨request {stem := "dru", target := .measure} .vaya, rfl⟩
  · exact ⟨request {partOf "dru" .tree with target := .measure} .vaya, rfl⟩


/-! ## Fruit and the final coupled substitution

Ordinary fruit carries luk of the suffix introduced in the material
domain. The special overt aṇ of 4.3.164 and 4.3.165 survives by
vidhānasāmarthya. In the jambū option the record distinguishes three
outcomes, overt aṇ, luk of the background añ, and lup. Lup denotes
loss of the entire fruit suffix, with no remaining mark in that slot.
The record of this last outcome abstracts from the identity of the
erased suffix. Its distinction from luk is observable in agreement.

The additional vārttikas following 4.3.166 on annual plants, flowers
and roots are separate. For the agreement contrast see Nyāsa and
Bālamanoramā at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.166.htm .
-/

def fruit (f : Frame) := material f && f.target == .fruit
def Fruit (f : Frame) := Material f ∧ f.target = .fruit

theorem fruit_iff (f : Frame) : fruit f = true ↔ Fruit f := by
  simp [fruit, Fruit, exactMaterial.iff_spec]

structure Fruiting extends Ask where
  introduced : Mark

def lose (q : Fruiting) :=
  fruit q.input && q.answer == .perform q.input.source (.luk q.input.stem q.introduced)

def lossReading (q : Fruiting) :=
  Material q.input ∧ q.input.target = .fruit ∧
    Does q.toAsk (.luk q.input.stem q.introduced)

private def fruitOf (s : String) : Frame := {partOf s .tree with target := .fruit}

-- coverage: 4.3.163 | exactLoss | Luk removes the entire suffix previously introduced for a material product or component when the intended referent is fruit.
-- reading: 4.3.163 | exactLoss | Kāśikā accepts fruit under either material relation. This is the default loss before particular fruit rules. | Actual incoming marked affix, supporting analysis, source class, fruit denotation and proposed post-operation state. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactLoss : RuleExact "4.3.163" lose lossReading := by
  constructor
  · intro q; simp [lose, fruit_iff, Fruit, lossReading, Does, and_assoc]
  · exact ⟨⟨⟨fruitOf "āmalakī", .perform 1 (.luk "āmalakī" .mayat)⟩,.mayat⟩, rfl⟩
  · exact ⟨⟨⟨fruitOf "āmalakī", .perform 1 (.lup "āmalakī")⟩,.mayat⟩, rfl⟩

def figs (q : Ask) :=
  let trees := ["plakṣa","nyagrodha","aśvattha","iṅgudī","śigru","karkandhu","bṛhatī"]
  give q (fruit q.input && trees.contains q.input.stem) [.an]
def figReading (q : Ask) :=
  Fruit q.input ∧ (q.input.stem = "plakṣa" ∨ q.input.stem = "nyagrodha" ∨
   q.input.stem = "aśvattha" ∨ q.input.stem = "iṅgudī" ∨ q.input.stem = "śigru" ∨
   q.input.stem = "karkandhu" ∨ q.input.stem = "bṛhatī") ∧ Single q .an

-- coverage: 4.3.164 | exactFigs | The seven named plakṣādi stems select overt aṇ for fruit and do not lose that aṇ by the ordinary fruit rule.
-- reading: 4.3.164 | exactFigs | The Puṣpā Kāśikā lists śigru and short-final karkandhu here, with survival of aṇ required for the prescription to have effect. | Analyzed list lexeme, source class, material construction and fruit referent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactFigs : RuleExact "4.3.164" figs figReading := by
  constructor
  · intro q; simp [figs, single, fruit_iff, figReading, and_assoc]
  · exact ⟨request (fruitOf "plakṣa") .an, rfl⟩
  · exact ⟨⟨fruitOf "plakṣa", .perform 1 (.luk "plakṣa" .an)⟩, rfl⟩

def berry (extra : Bool) (q : Ask) :=
  let f := q.input
  let options := [Effect.add f.stem .an, Effect.luk f.stem .anj]
  choose q (fruit f && f.stem == "jambū")
    (if extra then .lup f.stem :: options else options)

def Jambu (q : Ask) := Fruit q.input ∧ q.input.stem = "jambū"
def berryReading (q : Ask) :=
  Jambu q ∧ (Single q .an ∨ Does q (.luk "jambū" .anj))
def extendedBerry (q : Ask) :=
  berryReading q ∨ (Jambu q ∧ Does q (.lup "jambū"))

private def berryAsk (e : Effect) : Ask := ⟨fruitOf "jambū", .perform 1 e⟩

-- coverage: 4.3.165 | exactBerry | For jambū fruit, offer overt aṇ or the ordinary añ with luk, excluding overt añ.
-- reading: 4.3.165 | exactBerry | Kāśikā carries fruit, makes aṇ optional and preserves that aṇ specifically against luk. | Jambū lexeme, fruit and genitive material relation, proposed marking or loss. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactBerry : RuleExact "4.3.165" (berry false) berryReading := by
  constructor
  · intro q
    by_cases e : q.input.stem = "jambū" <;>
      simp [berry, chosen, fruit_iff, berryReading, Jambu, e, Single, Takes, or_assoc]
  · exact ⟨berryAsk (.luk "jambū" .anj), rfl⟩
  · exact ⟨berryAsk (.add "jambū" .anj), rfl⟩

-- coverage: 4.3.166 | exactExtraLoss | For jambū fruit add lup to the two options already available, keeping lup distinct from luk.
-- reading: 4.3.166 | exactExtraLoss | Kāśikā continues vā and exemplifies three outcomes with a distinct agreement consequence for lup. | Jambū fruit analysis, supporting relation and proposed effect at the fruit suffix slot. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactExtraLoss : RuleExact "4.3.166" (berry true) extendedBerry := by
  constructor
  · intro q
    by_cases e : q.input.stem = "jambū" <;>
      simp [berry, chosen, fruit_iff, extendedBerry, berryReading, Jambu, e, Single, Takes,
        ← and_or_left, or_assoc, or_left_comm, or_comm]
  · exact ⟨berryAsk (.lup "jambū"), rfl⟩
  · exact ⟨berryAsk (.luk "jambū" .an), rfl⟩

inductive Gender where
  | feminine | neuter | masculine
  deriving DecidableEq

inductive Number where
  | singular | dual | plural
  deriving DecidableEq

abbrev Agreement := Gender × Number

def agreement (source target : Agreement) : Effect → Agreement
  | .lup _ => source
  | _ => target

/-- On jambū the difference survives the disappearance of the
affix. An arbitrary number for the fruit can differ from the number
of its source. This is the ordinary 1.2.51 consequence, independent
of the special treatment of harītakī later. -/
theorem berry_contrast (n m : Number) :
    let a := (Gender.feminine,n)
    let b := (Gender.neuter,m)
    let x := Effect.lup "jambū"
    let y := Effect.luk "jambū" .anj
    berry true (berryAsk x) = true ∧ berry true (berryAsk y) = true ∧
    agreement a b x = a ∧ agreement a b y = b ∧ agreement a b x ≠ agreement a b y := by
  exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩

/-- Prior analysis recovers the nominal before its last taddhita
and the last suffix itself. The operation replace represents luk of
precisely this suffix and installation of the new one on that nominal.
No earlier dhātu suffix is lost. In particular the input paraśavya
recovers paraśu, rather than mechanically truncating the surface.
Compare Nyāsa and Bālamanoramā at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.168.htm . -/
structure Layer extends Ask where
  innerNominal : String
  priorTaddhita : Mark

def recast (q : Layer) :=
  let z := (q.input.stem, q.innerNominal, q.priorTaddhita)
  let allowed := [("kaṃsīya","kaṃsa",Mark.cha), ("paraśavya","paraśu",Mark.yat)]
  let next := if q.priorTaddhita == .cha then Mark.yanj else .anj
  choose q.toAsk (product q.input && allowed.contains z)
    [.replace q.innerNominal q.priorTaddhita next]

def recastReading (q : Layer) :=
  Product q.input ∧
   ((q.input.stem = "kaṃsīya" ∧ q.innerNominal = "kaṃsa" ∧ q.priorTaddhita = .cha ∧
       (Keep q.toAsk ∨ Does q.toAsk (.replace "kaṃsa" .cha .yanj))) ∨
    (q.input.stem = "paraśavya" ∧ q.innerNominal = "paraśu" ∧ q.priorTaddhita = .yat ∧
       (Keep q.toAsk ∨ Does q.toAsk (.replace "paraśu" .yat .anj))))

-- coverage: 4.3.168 | exactRecast | For products of kaṃsīya and paraśavya erase the earlier nominal cha and yat respectively and install yañ and añ in order.
-- reading: 4.3.168 | exactRecast | Kāśikā with Nyāsa on luk of only the preceding taddhita, retaining the earlier nominal. | Stem analysis including the prior nominal and its actual suffix, product relation and supporting case. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
theorem exactRecast : RuleExact "4.3.168" recast recastReading := by
  constructor
  · intro q
    simp only [recast, chosen, Bool.and_eq_true, exactProduct.iff_spec, List.contains_iff_mem,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, recastReading]
    constructor
    · rintro ⟨⟨p,⟨h,e,g⟩ | ⟨h,e,g⟩⟩,a⟩
      · exact ⟨p, Or.inl ⟨h,e,g,by simpa [e,g] using a⟩⟩
      · exact ⟨p, Or.inr ⟨h,e,g,by simpa [e,g] using a⟩⟩
    · rintro ⟨p,⟨h,e,g,a⟩ | ⟨h,e,g,a⟩⟩
      · exact ⟨⟨p,Or.inl ⟨h,e,g⟩⟩, by simpa [e,g] using a⟩
      · exact ⟨⟨p,Or.inr ⟨h,e,g⟩⟩, by simpa [e,g] using a⟩
  · exact ⟨⟨⟨{stem := "paraśavya"}, .perform 1 (.replace "paraśu" .yat .anj)⟩,
       "paraśu", .yat⟩, rfl⟩
  · exact ⟨⟨request {stem := "kaṃsīya"} .yanj, "kaṃsa", .cha⟩, rfl⟩

end Panini.Certified.Materials
