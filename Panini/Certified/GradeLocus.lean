import Panini.RuleExact
import Panini.Table
import Panini.Batch.B001

/-!
# Restricting a proposed vowel grade

Sūtras 1.1.3–6 operate on *another* prescription. It supplies the
candidate positions of an aṅga before the ik test (e.g. the last sound,
or its penultimate). The input retains the whole set of such positions.
A position records its occurrence in the word, its sound family after
abstracting away quantity, accent and nasality, and its morphological
origin. The three prohibitions concern grades at an implicit locus.
The grade correspondence, sandhi and later realization of an accepted
proposal belong to other rules.

The Kāśikā and Nyāsa on 1.1.3–5 distinguish a grade named as such
from a literal replacement with the same sound, and a locus supplied by
this convention from one specified outright. Repeated occurrences of
an affix have different identifiers. All events concern the same base.
The origin codes dīdhīṅ and vevīṅ denote the two roots, iṭ the augment.
A root with a coincidentally identical surface string stays distinct.
-/

namespace Panini.Certified.GradeLocus

open Batch.B001 (Grade Source)

structure Position where
  index : Nat
  base : Sound
  source : Source
  deriving DecidableEq

inductive Wording where
  | grade (g : Grade)
  | literal (text : List Sound)
  | other
  deriving DecidableEq

structure Instruction where
  wording : Wording
  explicitLocus : Bool
  positions : List Position

structure Target where
  rule : Instruction
  atSite : Position
  kind : Grade

def targets (r : Instruction) : List (Position × Grade) :=
  if r.explicitLocus then [] else
  match r.wording with
  | .grade g => (r.positions.filter fun p => (decode .i 2).contains p.base).map (·,g)
  | _ => []

def supplies (q : Target) : Bool := (targets q.rule).contains (q.atSite,q.kind)

def licensed (q : Target) : Prop :=
  q.rule.wording = .grade q.kind ∧ q.rule.explicitLocus = false ∧
  q.atSite ∈ q.rule.positions ∧
  (q.atSite.base = .i ∨ q.atSite.base = .u ∨
   q.atSite.base = .«ṛ» ∨ q.atSite.base = .«ḷ»)

theorem classification (q : Target) : supplies q = true ↔ licensed q := by
  obtain ⟨⟨w,b,ps⟩,p,g⟩ := q
  cases w <;> cases b <;> simp [supplies, targets, licensed, decode_iK, and_assoc,
    and_left_comm, and_comm]

def sample (src : Source) (base : Sound := .i) (g : Grade := .guna) : Target :=
  let p : Position := ⟨2,base,src⟩
  ⟨⟨.grade g,false,[p]⟩,p,g⟩

-- coverage: 1.1.3 | exactLocus | In a prescription of guṇa or vṛddhi by name, supply precisely the ik sites if the locus is implicit.
-- reading: 1.1.3 | exactLocus | Kāśikā and Nyāsa read iko as an inserted genitive restricting an unspecified operand. A literal sound or a separately specified operand gets no added locus. | Prescription wording, whether it supplies its own operand, candidate sites under any other restrictions, and the proposed site and grade. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.3.htm
theorem exactLocus : RuleExact "1.1.3" supplies licensed :=
  ⟨classification,⟨sample .regular .«ḷ» .vrddhi, by decide⟩,
    ⟨sample .regular .a, by decide⟩⟩

inductive Loss where
  | rootPart | entireRoot | marker | suffix | other
  deriving DecidableEq

inductive MarkSource where
  | affix | conferred | lakara
  deriving DecidableEq

inductive Event where
  | deletion (cause : Nat) (kind : Loss)
  | marker (cause : Nat) (letter : Sound) (fromWhere : MarkSource)
  deriving DecidableEq

structure Derivation where
  target : Target
  trigger : Nat
  ardha : Bool
  events : List Event
  mrj : Bool := false
  onset : Option Sound := none

inductive Response where
  | block | reinstate
  deriving DecidableEq

structure Query where
  data : Derivation
  result : Response

def issue (decideAt : Derivation → List Response) (q : Query) : Bool :=
  supplies q.data.target && (decideAt q.data).contains q.result

theorem issued (f : Derivation → List Response) (q : Query) :
    issue f q = true ↔ licensed q.data.target ∧ q.result ∈ f q.data := by
  simp [issue, classification]

def afterLoss (d : Derivation) :=
  if d.ardha && d.events.any (fun
      | .deletion id .rootPart => id == d.trigger
      | _ => false)
    then [Response.block] else []

def lostPart (q : Query) : Prop :=
  licensed q.data.target ∧ q.data.ardha = true ∧
  Event.deletion q.data.trigger .rootPart ∈ q.data.events ∧ q.result = .block

theorem loss_test (d : Derivation) :
    d.events.any (fun
      | .deletion id .rootPart => id == d.trigger
      | _ => false) = true ↔ Event.deletion d.trigger .rootPart ∈ d.events := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e,h,he⟩
    cases e with
    | marker => contradiction
    | deletion id k =>
      cases k <;> simp at he
      exact he ▸ h
  · exact fun h => ⟨_,h,by simp⟩

def lossExample (id : Nat) : Derivation :=
  ⟨sample .regular, 2, true, [.deletion id .rootPart], false, none⟩

-- coverage: 1.1.4 | exactLoss | Block an implicit grade for the same ārdhadhātuka occurrence that causes loss of part of the root.
-- reading: 1.1.4 | exactLoss | The Kāśikā and Nyāsa construe dhātulopa as a property of the present suffix. Neither an affix or marker deletion nor loss due to another event suffices. | A proposed grade, suffix identity and class, and the event history distinguishing what is deleted and why. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.4.htm
theorem exactLoss : RuleExact "1.1.4" (issue afterLoss) lostPart := by
  constructor
  · intro q
    rw [issued]
    simp only [afterLoss, Bool.and_eq_true, loss_test, lostPart]
    split <;> simp_all [and_assoc]
  · exact ⟨⟨lossExample 2,.block⟩, by decide⟩
  · exact ⟨⟨lossExample 3,.block⟩, by decide⟩


/-!
For 1.1.5 the marker must belong to the cause. We distinguish the
ṅ of a lakāra from ṅ conferred on the operative suffix, a distinction
illustrated by the Nyāsa with yāsuṭ. At mṛj the local prohibition can
be overridden for vṛddhi before a vowel. Keep the ordinary block and
the optional reinstatement as distinct branches. A reinstatement
does not discharge a second, unrelated ban.
-/

def marked (id : Nat) : Event → Bool
  | .marker cause sound src =>
    cause == id && ([Sound.k,.g].contains sound ||
      (sound == .«ṅ» && src != .lakara))
  | _ => false

def hasCause (d : Derivation) : Prop :=
  ∃ letter src, Event.marker d.trigger letter src ∈ d.events ∧
    (letter = .k ∨ letter = .g ∨ (letter = .«ṅ» ∧ src ≠ .lakara))

theorem cause_test (d : Derivation) :
    d.events.any (marked d.trigger) = true ↔ hasCause d := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e,h,applies⟩
    cases e with
    | deletion => contradiction
    | marker id sound src =>
      simp [marked, or_assoc] at applies
      exact ⟨sound,src,applies.1 ▸ h, applies.2⟩
  · rintro ⟨letter,src,h,hs⟩
    exact ⟨_,h,by simp [marked,or_assoc,hs]⟩

def mayRestore (d : Derivation) : Bool :=
  d.mrj && d.target.kind == .vrddhi &&
    d.onset.any ((decode .a 4).contains ·)

def exception (d : Derivation) : Prop :=
  d.mrj = true ∧ d.target.kind = .vrddhi ∧
    ∃ first ∈ decode .a 4, d.onset = some first

theorem restore_iff (d : Derivation) : mayRestore d = true ↔ exception d := by
  cases h : d.onset <;> simp [mayRestore,exception,h,and_assoc]

def afterMarker (d : Derivation) : List Response :=
  if d.events.any (marked d.trigger) then
    if mayRestore d then [.block,.reinstate] else [.block]
  else []

def markerSpec (q : Query) : Prop :=
  licensed q.data.target ∧ hasCause q.data ∧
    (q.result = .block ∨ (exception q.data ∧ q.result = .reinstate))

theorem marker_equiv (q : Query) : issue afterMarker q = true ↔ markerSpec q := by
  rw [issued]
  rw [markerSpec, ← cause_test, ← restore_iff]
  cases he : q.data.events.any (marked q.data.trigger) <;>
    cases hv : mayRestore q.data <;> simp [afterMarker,he,hv]

def markedExample (letter : Sound) (src : MarkSource) : Derivation :=
  ⟨sample .regular .«ṛ» .vrddhi, 7, false, [.marker 7 letter src], true, some .a⟩

theorem causal_distinctions :
    issue afterMarker ⟨markedExample .g .affix,.block⟩ = true ∧
    issue afterMarker ⟨markedExample .g .affix,.reinstate⟩ = true ∧
    issue afterMarker ⟨markedExample .«ṅ» .lakara,.block⟩ = false ∧
    issue afterMarker ⟨markedExample .«ṅ» .conferred,.block⟩ = true := by decide

-- coverage: 1.1.5 | exactMarker | Block implicit grades caused by k, g or ṅ marked affixes, recognizing the special source of ṅ and the mṛj option.
-- reading: 1.1.5 | exactMarker | Kāśikā with Nyāsa, including g, no effect from the mere ṅ of a lakāra, and optional restoration of mṛj vṛddhi before a vowel when blocked. The relation is causal, independent of adjacency. | The grade prescription and proposed site, triggering affix, its onset, mṛj identity, effective marker occurrences and their origin. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.5.htm
theorem exactMarker : RuleExact "1.1.5" (issue afterMarker) markerSpec :=
  ⟨marker_equiv,⟨⟨markedExample .k .affix,.block⟩,by decide⟩,
    ⟨⟨markedExample .«ṅ» .lakara,.block⟩,by decide⟩⟩

def protectedOrigin (d : Derivation) : List Response :=
  match d.target.atSite.source with
  | .regular => []
  | _ => [.block]

def originSpec (q : Query) : Prop :=
  licensed q.data.target ∧
  (q.data.target.atSite.source = .didhi ∨
   q.data.target.atSite.source = .vevi ∨
   q.data.target.atSite.source = .itAugment) ∧ q.result = .block

def fromSite (origin : Source) : Query :=
  ⟨{ lossExample 4 with target := sample origin }, .block⟩

-- coverage: 1.1.6 | exactOrigin | Shield dīdhīṅ, vevīṅ and the iṭ augment from an otherwise proposed ik grade.
-- reading: 1.1.6 | exactOrigin | Kāśikā and Nyāsa identify the two specific roots and the augment as distinct from homonymous roots. This is a prohibition, which cannot generate an otherwise unavailable vṛddhi proposal for iṭ. | Other prescriptions supply actual grade proposals. Each occurrence records the lexical identity or augment from which its vowel comes. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.6.htm
theorem exactOrigin : RuleExact "1.1.6" (issue protectedOrigin) originSpec := by
  constructor
  · intro q
    rw [issued]
    cases h : q.data.target.atSite.source <;> simp [protectedOrigin,originSpec,h]
  · exact ⟨fromSite .itAugment, by decide⟩
  · exact ⟨fromSite .regular, by decide⟩

end Panini.Certified.GradeLocus
