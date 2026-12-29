import Panini.RuleExact
import Panini.Batch.B063
import Panini.Batch.B064

/-!
# Nominal supports and feminine suffixes

Each question asks for the *local* contribution of one sūtra, before
conflict resolution with independent rules. In particular a later
prohibition does not erase the evidence for an earlier general rule.
The exclusions and replacements below can act on that earlier result.

The Kāśikā on 4.1.1–3 distinguishes the domain of suP from the narrower
one in which the feminine affix itself is being introduced. Supplying a
prātipadika includes any independent prātipadika status established
elsewhere. The six extensions are identified by morphological history,
never by a final vowel alone. The other class includes unfinished
verbal stems and already inflected words without a new stem analysis.

All spellings are technical IAST, with the usual omission of it
nasalization in su and ṅasi. The operations leave markers in place.
The unit of output is a base and a separate suffix, before sandhi,
augment insertion or later stem operations.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.81.htm
-/

namespace Panini.Certified.Feminines

open Batch
open B063 (Gender Count Case)

inductive Basis where
  | stem | ngip | ngis | ngin | tap | dap | cap | other
  deriving DecidableEq, Repr

def nominal (b : Basis) := b != .other

def Nominal (b : Basis) : Prop :=
  b = .stem ∨ (b = .ngip ∨ b = .ngis ∨ b = .ngin) ∨
    (b = .tap ∨ b = .dap ∨ b = .cap)

theorem nominal_iff (b : Basis) : nominal b ↔ Nominal b := by
  cases b <;> simp [nominal, Nominal]

/-- Position of an actual clause in the received text. The first pāda
of chapter four has 178 rules. Everywhere else only the chapter and
the distinction from that first pāda matter here. -/
inductive Section where
  | firstPada (offset : Fin 178)
  | laterInFour | five | elsewhere
  deriving DecidableEq

structure Site where
  atRule : Section
  basis : Basis
  gender : Gender
  subordinate : Bool

inductive Requirement where
  | nominalBase | feminineStem | principal
  deriving DecidableEq

/-- Compute the inherited conditions at a clause. A new heading adds
its condition to following rules. The new heading at 4.1.82 ends both
the feminine and the subordinate restrictions. -/
def demands : Section → List Requirement
  | .elsewhere => []
  | .laterInFour | .five => [.nominalBase]
  | .firstPada i =>
    if i.val == 0 then []
    else if i.val < 3 || i.val ≥ 81 then [.nominalBase]
    else if i.val < 14 then [.nominalBase,.feminineStem]
    else [.nominalBase,.feminineStem,.principal]

def imposes (k : Requirement) (s : Site) : Bool :=
  (demands s.atRule).contains k && match k with
    | .nominalBase => nominal s.basis
    | .feminineStem => s.basis == .stem && s.gender == .feminine
    | .principal => !s.subordinate

def baseScope (s : Site) : Prop :=
  Nominal s.basis ∧
    (s.atRule = .five ∨ s.atRule = .laterInFour ∨
      ∃ i : Fin 178, s.atRule = .firstPada i ∧ 2 ≤ i.val + 1)

def InSection (s : Site) (start : Nat) : Prop :=
  ∃ i : Fin 178, s.atRule = .firstPada i ∧ start < i.val + 1 ∧ i.val + 1 ≤ 81

def striScope (s : Site) : Prop :=
  InSection s 3 ∧ s.gender = .feminine ∧ s.basis = .stem

def headScope (s : Site) : Prop :=
  InSection s 14 ∧ s.subordinate = false

private def site (n : Fin 178) (b : Basis) (sub : Bool := false) : Site :=
  ⟨.firstPada n, b, .feminine, sub⟩

-- coverage: 4.1.1 | exactDomain | Impose the stem or six nominal extension alternatives on the following clauses through the end of chapter five.
-- reading: 4.1.1 | exactDomain | Kāśikā on the common prakṛti condition from su through kap, before narrower restrictions | Actual clause location and support classification including ṅī and āp histories | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.1.htm
theorem exactDomain : RuleExact "4.1.1" (imposes .nominalBase) baseScope := by
  refine ⟨?_, ⟨site 1 .cap,rfl⟩, ⟨site 1 .other,rfl⟩⟩
  rintro ⟨p,b,g,u⟩
  cases p <;> simp [baseScope, imposes, demands, nominal_iff]
  split <;> try split
  all_goals by_cases h : Nominal b <;> simp [h] <;> omega

-- coverage: 4.1.3 | exactFeminine | Require the feminine use of a prātipadika at the clauses following this heading through 4.1.81.
-- reading: 4.1.3 | exactFeminine | Kāśikā taking striyām in the affix meaning or in the qualifying sense of the base, with only prātipadika carried into this section | Clause, support and intended grammatical gender on the selected reading | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.3.htm
theorem exactFeminine : RuleExact "4.1.3" (imposes .feminineStem) striScope := by
  refine ⟨?_, ⟨site 3 .stem,rfl⟩, ⟨site 81 .stem,rfl⟩⟩
  rintro ⟨p,b,g,u⟩
  cases p <;> simp [striScope, InSection, imposes, demands]
  split <;> try split
  all_goals by_cases h : b = .stem ∧ g = .feminine <;> simp [show (g = .feminine ∧ b = .stem) ↔ (b = .stem ∧ g = .feminine) from and_comm, h] <;> omega

-- coverage: 4.1.14 | exactPrincipal | Require non-subordination of the trigger at the following clauses through 4.1.81.
-- reading: 4.1.14 | exactPrincipal | Kāśikā on excluding an upasarjana as trigger while retaining a principal final member, isolating this heading's own condition | Actual clause and status of the specified trigger in the proposed derivation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.14.htm
theorem exactPrincipal : RuleExact "4.1.14" (imposes .principal) headScope := by
  refine ⟨?_, ⟨site 14 .stem,rfl⟩, ⟨site 14 .stem true,rfl⟩⟩
  rintro ⟨p,b,g,u⟩
  cases p <;> simp [headScope, InSection, imposes, demands]
  split <;> try split
  all_goals simp <;> omega

/-- A slot keeps its identity even when its technical name is shared.
The implementation reads a flat recitation. The specification uses
the independent case-by-number patterns in B063. -/
def recital := ["su","au","jas","am","auṭ","śas","ṭā","bhyām","bhis",
  "ṅe","bhyām","bhyas","ṅasi","bhyām","bhyas","ṅas","os","ām","ṅi","os","sup"]

structure SupQuery where
  basis : Basis
  word : String
  c : Case
  n : Count
  result : String × String

def index (c : Case) (n : Count) :=
  3 * [Case.nom,.acc,.instr,.dat,.abl,.gen,.loc].idxOf c + [Count.sg,.du,.pl].idxOf n

def inflect (q : SupQuery) : Bool :=
  nominal q.basis && recital[index q.c q.n]?.any (fun x => (q.word, x) == q.result)

def isInflection (q : SupQuery) : Prop :=
  Nominal q.basis ∧ q.result = (q.word, B063.sup q.c q.n)

theorem slot (c : Case) (n : Count) : recital[index c n]? = some (B063.sup c n) := by
  cases c <;> cases n <;> decide

-- coverage: 4.1.2 | exactSup | Append exactly the right member of the twenty-one suP positions after each of the seven classes of support.
-- reading: 4.1.2 | exactSup | Kāśikā on su through sup with meaning and number determined separately, retaining markers and repeated slots | Underlying support, word and assigned case and number before any replacement | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.2.htm
theorem exactSup : RuleExact "4.1.2" inflect isInflection := by
  refine ⟨?_, ⟨⟨.ngin,"śārṅgaravī",.acc,.du,"śārṅgaravī","auṭ"⟩,by decide⟩,
    ⟨⟨.ngin,"śārṅgaravī",.acc,.du,"śārṅgaravī","au"⟩,by decide⟩⟩
  intro q
  simp only [inflect, nominal_iff, slot, isInflection, Option.any_some, Bool.and_eq_true, beq_iff_eq]
  rw [eq_comm]

/-!
## Shared inflectional analysis

A query concerns an actual terminal constituent. The citation is the
lexical key of the specified unit, including a terminal unit under
tadantavidhi. In a rule about a compound type it is the compound
that must be principal. Its interior members need not be principal.
Before 4.1.14 that test is absent. The spelling of the entire stem
is separate from its terminal lexical history.

Gaṇa membership is supplied by an external lexicon on the full
analysis, including a gaṇasūtra's own sense, context or compound
restrictions. A raw homograph is insufficient. The seven svasrādi entries are
instead resolved directly. The ṣaṭ designation includes all sources
of this technical label, including ḍati.

The outputs are instructions at a morphological boundary. A retained
stem is a positive choice. The empty set means that this rule makes
no contribution. A veto deletes the indicated pending candidates and
does not itself license any suffix. Taddhita status is part of the
ṣpha operation, before the further application of 4.1.41.
-/

inductive Kind where
  | simple | bahuvrihi | dvigu | other
  deriving DecidableEq, Repr

inductive Unit where
  | root (key : String) | affix | substitute | nominal
  deriving DecidableEq, Repr

structure Entry where
  kind : Unit
  markers : List Char
  deriving DecidableEq, Repr

inductive Gana where
  | ajadi
  deriving DecidableEq

inductive Initial where
  | numeral | indeclinable | other
  deriving DecidableEq

structure Stem where
  word : String
  basis : Basis := .stem
  gender : Gender := .feminine
  subordinate : Bool := false
  citation : String := ""
  classes : List Gana := []
  terminal : List Entry := []
  kind : Kind := .simple
  samasanta : Option String := none
  rc : Bool := false
  sat : Bool := false
  suffixName : String := ""
  source : String := ""
  offspring : Bool := false
  eastern : Bool := false
  taddhitaLuk : Bool := false
  parimana : Bool := false
  field : Bool := false
  standard : Bool := false
  before : List Initial := []
  age : Bool := false
  upadhaLoss : Bool := false
  vedic : Bool := false
  name : Bool := false
  colour : Bool := false
  finalLow : Bool := false

inductive Offer where
  | tap | dap | ngip | ngis | taddhitaSpha | bare
  | vetoNgip | vetoAll
  deriving DecidableEq, Repr

/-- Each input list consists of feminine suffix proposals already
available. Unchanged inflection is not itself a feminine suffix. -/
def applyOffer (o : Offer) (previous : List Offer) : List Offer :=
  match o with
  | .vetoAll => previous.filter (· == .bare)
  | .vetoNgip => previous.filter (· != .ngip)
  | fresh => [fresh]

structure Query where
  s : Stem
  output : String × Offer

def fem (s : Stem) : Bool := s.gender == .feminine && s.basis == .stem
def main (s : Stem) : Bool := fem s && !s.subordinate

def Feminine (s : Stem) : Prop := s.basis = .stem ∧ s.gender = .feminine
def Principal (s : Stem) : Prop := Feminine s ∧ s.subordinate = false

theorem fem_iff (s : Stem) : fem s ↔ Feminine s := by simp [fem, Feminine, and_comm]
theorem main_iff (s : Stem) : main s ↔ Principal s := by simp [main, Principal, fem_iff]

abbrev Choices := Stem → List Offer

def run (choices : Choices) (q : Query) : Bool :=
  ((choices q.s).map fun o => (q.s.word, o)).contains q.output

def grant (test : Stem → Bool) (offers : List Offer) : Choices :=
  fun s => if test s then offers else []

def Puts (q : Query) (o : Offer) : Prop := q.output = (q.s.word,o)

theorem run_iff (r : Choices) (q : Query) :
    run r q ↔ ∃ o ∈ r q.s, Puts q o := by
  simp [run, Puts, eq_comm]

theorem grant_iff (t : Stem → Bool) (xs : List Offer) (q : Query) :
    run (grant t xs) q ↔ t q.s ∧ ∃ o ∈ xs, Puts q o := by
  by_cases h : t q.s <;> simp [grant, run_iff, h]

private def ask (s : Stem) (o : Offer) : Query := ⟨s, s.word, o⟩

def Ends (s : Stem) (c : Char) : Prop := ∃ xs, s.word.toList = xs ++ [c]

theorem ends_iff (s : Stem) (c : Char) : B063.endsIn s.word c ↔ Ends s c := by
  simp only [B063.endsIn, beq_iff_eq, List.getLast?_eq_some_iff, Ends]

def shortA (s : Stem) := B063.endsIn s.word 'a'

def regularA := grant (fun s => fem s && (shortA s || s.classes.contains .ajadi)) [.tap]

def regularASpec (q : Query) : Prop :=
  Feminine q.s ∧ (Gana.ajadi ∈ q.s.classes ∨ Ends q.s 'a') ∧ Puts q .tap

-- coverage: 4.1.4 | exactTap | Append ṭāp on either the short a condition or full ajādi membership, including consonant-final entries.
-- reading: 4.1.4 | exactTap | Kāśikā on the default and the separate gaṇa grant before competing special formations | Prātipadika spelling, feminine use and contextual ajādi entry from the lexicon including its gaṇasūtras | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
theorem exactTap : RuleExact "4.1.4" (run regularA) regularASpec := by
  refine ⟨?_, ⟨ask {word := "kruñc", classes := [.ajadi]} .tap,by decide⟩,
    ⟨ask {word := "kīlālapā"} .tap,by decide⟩⟩
  intro q
  simp [regularA, grant_iff, shortA, ends_iff, fem_iff, regularASpec, and_assoc, or_comm]

def rn := grant (fun s => fem s && ['ṛ','n'].any (B063.endsIn s.word)) [.ngip]

def rnSpec (q : Query) : Prop :=
  Feminine q.s ∧ (Ends q.s 'ṛ' ∨ Ends q.s 'n') ∧ Puts q .ngip

-- coverage: 4.1.5 | exactRN | Append ṅīp after ṛ or n before the later prohibitions.
-- reading: 4.1.5 | exactRN | Kāśikā on the two final sounds, retaining the ṛt length restriction | Full normalized prātipadika spelling and grammatical gender | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.5.htm
theorem exactRN : RuleExact "4.1.5" (run rn) rnSpec := by
  refine ⟨?_, ⟨ask {word := "kartṛ"} .ngip,by decide⟩, ⟨ask {word := "śuci"} .ngip,by decide⟩⟩
  intro q
  simp [rn, grant_iff, fem_iff, rnSpec, ends_iff, and_assoc]

/-- A terminal entry may be the last sound's substitute, an affix, a
word or a root. The same end can have more than one source of markers.
The root añc is the grammatical entry of añcati. -/
def uSource (e : Entry) : Bool :=
  match e.kind with
  | .root r => r == "añc"
  | _ => e.markers.any (fun m => ['u','ṛ','ḷ'].contains m)

def markedU := grant (fun s => fem s && s.terminal.any uSource) [.ngip]

def UGives (e : Entry) : Prop :=
  e.kind = .root "añc" ∨
  ((∀ k, e.kind ≠ .root k) ∧ ('u' ∈ e.markers ∨ 'ṛ' ∈ e.markers ∨ 'ḷ' ∈ e.markers))

theorem uSource_iff (e : Entry) : uSource e ↔ UGives e := by
  cases h : e.kind <;>
    simp [uSource, UGives, h, List.any_eq_true, and_or_left, exists_or]

def uSpec (q : Query) : Prop :=
  Feminine q.s ∧ (∃ e ∈ q.s.terminal, UGives e) ∧ Puts q .ngip

-- coverage: 4.1.6 | exactUgit | Append ṅīp from any terminal ugit source with the root exclusion and añc exception.
-- reading: 4.1.6 | exactUgit | Kāśikā and Nyāsa taking the final unit broadly and allowing only añc in the root branch | Complete terminal constituent histories with grammatical root identities and normalized it markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.6.htm
theorem exactUgit : RuleExact "4.1.6" (run markedU) uSpec := by
  refine ⟨?_, ⟨ask {word := "gomat", terminal := [⟨.affix,['u','p']⟩]} .ngip,by decide⟩,
    ⟨ask {word := "ukhāsrat", terminal := [⟨.root "sraṃs",['u']⟩]} .ngip,by decide⟩⟩
  intro q
  simp [markedU, grant_iff, fem_iff, uSpec, List.any_eq_true, uSource_iff, and_assoc]

/-- Here the samāsānta record "pāda" identifies the lexical item whose
final vowel was removed. A stem containing the sequence pād by mere accident
does not qualify. The ṛc condition concerns what is denoted, even in
ordinary speech. We separate the preliminary option from its override. -/
def reduced (s : Stem) :=
  fem s && s.samasanta == some "pāda" && ['p','ā','d'].isSuffixOf s.word.toList

def Reduced (s : Stem) : Prop :=
  Feminine s ∧ s.samasanta = some "pāda" ∧
    ∃ pre, pre ++ ['p','ā','d'] = s.word.toList

theorem reduced_iff (s : Stem) : reduced s ↔ Reduced s := by
  simp [reduced, Reduced, fem_iff, and_assoc, List.IsSuffix]

def pad := grant reduced [.bare,.ngip]
def verse := grant (fun s => reduced s && s.rc) [.tap]

def padSpec (q : Query) := Reduced q.s ∧ (Puts q .ngip ∨ Puts q .bare)
def verseSpec (q : Query) := Reduced q.s ∧ q.s.rc = true ∧ Puts q .tap

private def twoFeet : Stem := {word := "dvipād", samasanta := some "pāda"}

-- coverage: 4.1.8 | exactPad | Offer ṅīp and unchanged inflection for a compound ending in reduced pād at the general step.
-- reading: 4.1.8 | exactPad | Kāśikā on pād left by final deletion, before the ṛc exception | Compound-final deletion record for pāda, surviving spelling, nominal status and gender | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactPad : RuleExact "4.1.8" (run pad) padSpec := by
  refine ⟨?_, ⟨ask twoFeet .bare,by decide⟩,
    ⟨ask {twoFeet with samasanta := none} .ngip,by decide⟩⟩
  intro q
  simp [pad, grant_iff, reduced_iff, padSpec, or_and_right, exists_or, or_comm]

-- coverage: 4.1.9 | exactVerse | Replace the pād options by ṭāp alone when the referent is an ṛc.
-- reading: 4.1.9 | exactVerse | Kāśikā and Nyāsa distinguishing verse denotation from occurrence in a Vedic passage | Earlier pāda deletion, surviving spelling and referent independent of register | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.9.htm
theorem exactVerse : RuleExact "4.1.9" (run verse) verseSpec := by
  refine ⟨?_, ⟨ask {twoFeet with rc := true} .tap,by decide⟩,
    ⟨ask {twoFeet with vedic := true} .tap,by decide⟩⟩
  intro q
  simp [verse, grant_iff, reduced_iff, verseSpec, and_assoc]

def suppress := grant (fun s => fem s &&
  (s.sat || B063.svasradi.contains s.citation)) [.vetoAll]

def Svasradi (s : Stem) : Prop :=
  s.citation = "svasṛ" ∨ s.citation = "duhitṛ" ∨ s.citation = "nanāndṛ" ∨
  s.citation = "yātṛ" ∨ s.citation = "mātṛ" ∨ s.citation = "tisṛ" ∨ s.citation = "catasṛ"

def suppressionSpec (q : Query) : Prop :=
  Feminine q.s ∧ (q.s.sat ∨ Svasradi q.s) ∧ Puts q .vetoAll

-- coverage: 4.1.10 | exactSuppression | Suppress every pending feminine suffix for ṣaṭ and all seven svasrādi lexemes.
-- reading: 4.1.10 | exactSuppression | Kāśikā taking the prohibition to include ṭāp as well as ṅīp | Technical ṣaṭ designation independent of surface n loss and lexical identity of the terminal unit | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.10.htm
theorem exactSuppression : RuleExact "4.1.10" (run suppress) suppressionSpec := by
  refine ⟨?_, ⟨ask {word := "pañcan",sat := true} .vetoAll,by decide⟩,
    ⟨ask {word := "duhitṛ",citation := "duhitṛ"} .vetoNgip,by decide⟩⟩
  intro q
  simp [suppress, grant_iff, fem_iff, suppressionSpec, B063.svasradi, Svasradi, and_assoc]

def possessiveAn (s : Stem) :=
  s.kind == .bahuvrihi && ['a','n'].isSuffixOf s.word.toList

def manBlock := grant (fun s => fem s && ['m','a','n'].isSuffixOf s.word.toList) [.vetoNgip]
def anBlock := grant (fun s => fem s && possessiveAn s) [.vetoNgip]

def PossessiveAn (s : Stem) : Prop :=
  s.kind = .bahuvrihi ∧ ∃ pre, pre ++ ['a','n'] = s.word.toList

theorem possessive_iff (s : Stem) : possessiveAn s ↔ PossessiveAn s := by
  simp [possessiveAn, PossessiveAn, List.IsSuffix]

def manSpec (q : Query) : Prop :=
  Feminine q.s ∧ (∃ pre, pre ++ ['m','a','n'] = q.s.word.toList) ∧ Puts q .vetoNgip
def anSpec (q : Query) : Prop :=
  Feminine q.s ∧ PossessiveAn q.s ∧ Puts q .vetoNgip

-- coverage: 4.1.11 | exactMan | Veto ṅīp on every stem ending in man without requiring an independent suffix man.
-- reading: 4.1.11 | exactMan | Kāśikā including both meaningful and incidental final man, against the n-final default | Feminine nominal reading and stem before deletion | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.11.htm
theorem exactMan : RuleExact "4.1.11" (run manBlock) manSpec := by
  refine ⟨?_, ⟨ask {word := "sīman"} .vetoNgip,by decide⟩,
    ⟨ask {word := "rājan"} .vetoNgip,by decide⟩⟩
  intro q
  simp [manBlock, grant_iff, fem_iff, manSpec, List.IsSuffix, and_assoc]

-- coverage: 4.1.12 | exactAn | Block general ṅīp on an-final bahuvrīhis before the later special grants.
-- reading: 4.1.12 | exactAn | Kāśikā on the an-final bahuvrīhi prohibition as qualified later by 4.1.28 | Actual compound designation, gender and stem before weak-base operations | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.12.htm
theorem exactAn : RuleExact "4.1.12" (run anBlock) anSpec := by
  refine ⟨?_, ⟨ask {word := "suparvan",kind := .bahuvrihi} .vetoNgip,by decide⟩,
    ⟨ask {word := "atirājan",kind := .other} .vetoNgip,by decide⟩⟩
  intro q
  simp [anBlock, grant_iff, fem_iff, possessive_iff, anSpec, and_assoc]

/-- Check how the two sorts of prohibition affect arbitrary pending
alternatives, in particular leaving the independent ḍāp route intact. -/
theorem veto_effect (os : List Offer) (o : Offer) :
    (o ∈ applyOffer .vetoNgip os ↔ o ∈ os ∧ o ≠ .ngip) ∧
    (o ∈ applyOffer .vetoAll os ↔ o ∈ os ∧ o = .bare) := by
  simp [applyOffer]


/-!
## Patronymic history

Use the apatyagrahaṇa of the Kāśikā on 4.1.16. A yañ derivative from
dvīpa in the maritime sense offers no such history. The Eastern
resolution applies even to āvaṭya. We represent a school as an input,
so the general proposal and the Eastern replacement can be compared.
Other independently prescribed ṣpha rules can intervene in either school.
For 4.1.19 Nyāsa reads ca to include the āsuri supplement. The input
source and suffix are the derivational keys of the terminal stem. -/

def yanOrigin (s : Stem) :=
  main s && s.offspring && s.suffixName == "yañ" && shortA s

def Patronymic (s : Stem) : Prop :=
  Principal s ∧ s.offspring ∧ s.suffixName = "yañ" ∧ Ends s 'a'

theorem yanOrigin_iff (s : Stem) : yanOrigin s ↔ Patronymic s := by
  simp [yanOrigin, main_iff, shortA, ends_iff, Patronymic, and_assoc]

def patronymic := grant yanOrigin [.ngip]
def east := grant (fun s => yanOrigin s && s.eastern) [.taddhitaSpha]

def patronymicSpec (q : Query) := Patronymic q.s ∧ Puts q .ngip
def eastSpec (q : Query) := Patronymic q.s ∧ q.s.eastern = true ∧ Puts q .taddhitaSpha

private def gargya : Stem :=
  {word := "gārgya", source := "garga", suffixName := "yañ", offspring := true}

-- coverage: 4.1.16 | exactYanj | Prescribe ṅīp for a principal yañ derivative in the descendant sense.
-- reading: 4.1.16 | exactYanj | Kāśikā with apatyagrahaṇa before the school and lineage replacements | Actual terminal affix, descendant reading, support, spelling and subordination | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.16.htm
theorem exactYanj : RuleExact "4.1.16" (run patronymic) patronymicSpec := by
  refine ⟨?_, ⟨ask gargya .ngip,by decide⟩,
    ⟨ask {word := "dvaipya", source := "dvīpa", suffixName := "yañ"} .ngip,by decide⟩⟩
  intro q
  simp [patronymic, grant_iff, yanOrigin_iff, patronymicSpec]

-- coverage: 4.1.17 | exactEast | Give Eastern teachers' ṣpha replacement and its taddhita status after patronymic yañ.
-- reading: 4.1.17 | exactEast | Kāśikā extending sarvatra back to include even formations competing with cāp | Derivation as in 4.1.16 and selected school, before the separate ṣit operation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.17.htm
theorem exactEast : RuleExact "4.1.17" (run east) eastSpec := by
  refine ⟨?_, ⟨ask {gargya with eastern := true} .taddhitaSpha,by decide⟩,
    ⟨ask gargya .taddhitaSpha,by decide⟩⟩
  intro q
  simp [east, grant_iff, yanOrigin_iff, eastSpec, and_assoc]

def three := grant (fun s => main s && s.offspring &&
  [("kuru","ṇya"),("maṇḍūka","aṇ"),("asura","iñ")].contains
    (s.source,s.suffixName)) [.taddhitaSpha]

def threeSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.offspring ∧
  ((q.s.source = "kuru" ∧ q.s.suffixName = "ṇya") ∨
   (q.s.source = "maṇḍūka" ∧ q.s.suffixName = "aṇ") ∨
   (q.s.source = "asura" ∧ q.s.suffixName = "iñ")) ∧ Puts q .taddhitaSpha

-- coverage: 4.1.19 | exactLineages | Prescribe taddhita ṣpha after the kauravya, māṇḍūka and supplementary āsuri histories in either school.
-- reading: 4.1.19 | exactLineages | Kāśikā and Nyāsa on the precise lineage derivatives with ca including āsuri | Source, grammatical suffix identity, descent sense and principal status, independent of school | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.19.htm
theorem exactLineages : RuleExact "4.1.19" (run three) threeSpec := by
  refine ⟨?_,
    ⟨ask {word := "āsuri",source := "asura",suffixName := "iñ",offspring := true} .taddhitaSpha,by decide⟩,
    ⟨ask {word := "kaurava",source := "kuru",suffixName := "aṇ"} .taddhitaSpha,by decide⟩⟩
  intro q
  simp [three, grant_iff, main_iff, threeSpec, and_assoc]

/-!
## Dvigu

The Bālamanoramā on 4.1.21 retains short a and lets the special
ajādi grant prevail, e.g. triphalā. Here the general proposal
includes the dvigus whose later taddhita has undergone luk. In
4.1.22 parimāṇa is measurement in all dimensions, excluding mere
length, number and time. The three named measures also block ṅīp.
For 4.1.23 field refers to the *whole* dvigu. For 4.1.24 the linear
standard is the sense of the *final member*. The exceptional
resolutions override the earlier decision at that boundary.
-/

def dvigu (s : Stem) :=
  main s && s.kind == .dvigu && shortA s && !s.classes.contains .ajadi

def Dvigu (s : Stem) : Prop :=
  Principal s ∧ s.kind = .dvigu ∧ Ends s 'a' ∧ Gana.ajadi ∉ s.classes

theorem dvigu_iff (s : Stem) : dvigu s ↔ Dvigu s := by
  simp [dvigu, main_iff, shortA, ends_iff, Dvigu, and_assoc]

def countGrant := grant dvigu [.ngip]
def countSpec (q : Query) : Prop := Dvigu q.s ∧ Puts q .ngip

-- coverage: 4.1.21 | exactDvigu | Give ṅīp to a principal short a dvigu subject to the ajādi exception before luk restrictions.
-- reading: 4.1.21 | exactDvigu | Kāśikā and Bālamanoramā retaining ataḥ and the special triphalā type | Dvigu designation, gender, principal status, full spelling and contextual ajādi analysis | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.21.htm
theorem exactDvigu : RuleExact "4.1.21" (run countGrant) countSpec := by
  refine ⟨?_, ⟨ask {word := "pañcapūla",kind := .dvigu} .ngip,by decide⟩,
    ⟨ask {word := "triphala",kind := .dvigu,classes := [.ajadi]} .ngip,by decide⟩⟩
  intro q
  simp [countGrant, grant_iff, countSpec, dvigu_iff]

def deleted (s : Stem) := dvigu s && s.taddhitaLuk

def restriction := grant (fun s => deleted s &&
  (!s.parimana || ["bista","ācita","kambalya"].contains s.citation)) [.vetoNgip]

def restrictionSpec (q : Query) : Prop :=
  Dvigu q.s ∧ q.s.taddhitaLuk ∧
  (q.s.parimana = false ∨ q.s.citation = "bista" ∨
    q.s.citation = "ācita" ∨ q.s.citation = "kambalya") ∧ Puts q .vetoNgip

private def luk (x y : String) : Stem :=
  {word := x, kind := .dvigu, citation := y, taddhitaLuk := true}

-- coverage: 4.1.22 | exactLuk | At taddhita luk veto the dvigu grant for non-parimāṇa endings and for bista, ācita and kambalya.
-- reading: 4.1.22 | exactLuk | Kāśikā on all-dimensional measurement, before the kāṇḍa and puruṣa qualifications | Dvigu analysis, actual luk history, final lexical identity and parimāṇa sense | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.22.htm
theorem exactLuk : RuleExact "4.1.22" (run restriction) restrictionSpec := by
  refine ⟨?_, ⟨ask {luk "dvibista" "bista" with parimana := true} .vetoNgip,by decide⟩,
    ⟨ask {luk "dvyāḍhaka" "āḍhaka" with parimana := true} .vetoNgip,by decide⟩⟩
  intro q
  simp [restriction, deleted, grant_iff, restrictionSpec, dvigu_iff, and_assoc]

def kanda : Choices := fun s =>
  if deleted s && s.citation == "kāṇḍa" then
    if s.field then [.vetoNgip] else [.ngip]
  else []

def kandaSpec (q : Query) : Prop :=
  Dvigu q.s ∧ q.s.taddhitaLuk ∧ q.s.citation = "kāṇḍa" ∧
    ((q.s.field ∧ Puts q .vetoNgip) ∨ (q.s.field = false ∧ Puts q .ngip))

-- coverage: 4.1.23 | exactKanda | Restrict the preceding veto for kāṇḍa to field denotation and restore ṅīp otherwise.
-- reading: 4.1.23 | exactKanda | Nyāsa on niyama, testing the entire referent rather than merely the meaning of kāṇḍa | Luk of a taddhita in the dvigu, final citation and referent of the full stem | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.23.htm
theorem exactKanda : RuleExact "4.1.23" (run kanda) kandaSpec := by
  refine ⟨?_, ⟨ask {luk "dvikāṇḍa" "kāṇḍa" with field := true} .vetoNgip,by decide⟩,
    ⟨ask (luk "dvikāṇḍa" "kāṇḍa") .vetoNgip,by decide⟩⟩
  intro q
  rw [run_iff]
  unfold kanda
  split <;> rename_i h <;> simp [deleted, dvigu_iff, and_assoc] at h
  · cases e : q.s.field <;> simp [kandaSpec,e,h.1,h.2.1,h.2.2]
  · simp [kandaSpec]
    exact fun a b c => False.elim (h a b c)

def purusa := grant (fun s => deleted s && s.citation == "puruṣa" && s.standard)
  [.vetoNgip,.ngip]

def purusaSpec (q : Query) : Prop :=
  Dvigu q.s ∧ q.s.taddhitaLuk ∧ q.s.citation = "puruṣa" ∧ q.s.standard ∧
    (Puts q .ngip ∨ Puts q .vetoNgip)

-- coverage: 4.1.24 | exactPurusa | With puruṣa as length standard after luk either preserve or remove the veto on ṅīp.
-- reading: 4.1.24 | exactPurusa | Kāśikā on the optional prohibition in measurement, excluding purchase by men and ordinary collection | Final lexical and semantic analysis, actual taddhita luk and dvigu data | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.24.htm
theorem exactPurusa : RuleExact "4.1.24" (run purusa) purusaSpec := by
  refine ⟨?_, ⟨ask {luk "dvipuruṣa" "puruṣa" with standard := true} .ngip,by decide⟩,
    ⟨ask (luk "dvipuruṣa" "puruṣa") .ngip,by decide⟩⟩
  intro q
  simp [purusa, deleted, grant_iff, dvigu_iff, purusaSpec, and_assoc,
    or_and_right, exists_or, or_comm]

def overrideStep (specific general : Choices) : Choices := fun s =>
  if (specific s).isEmpty then general s else specific s

/-- Resolve only these four contributions with the ṭāp fallback.
Blocking ṅīp leaves the independent short-a suffix in place. -/
def countResults (s : Stem) : List Offer :=
  let decisions := overrideStep purusa (overrideStep kanda
    (overrideStep restriction countGrant)) s
  if decisions.isEmpty then regularA s
  else decisions.flatMap fun o => applyOffer o (countGrant s ++ regularA s)

example :
    countResults {luk "dvikāṇḍa" "kāṇḍa" with field := true} = [.tap] ∧
    countResults (luk "dvikāṇḍa" "kāṇḍa") = [.ngip] ∧
    countResults (luk "dvipuruṣa" "puruṣa") = [.tap] ∧
    countResults {luk "dvipuruṣa" "puruṣa" with standard := true} = [.tap,.ngip] := by decide


/-!
## Bahuvrīhi histories

Ūdhas is the terminal lexical citation, while the actual stem already
reflects the compound-final anaṅ of 5.4.131. See the Kāśikā and Nyāsa
at https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.131.htm .
The initial segment is analyzed down to its first constituent, as in
dvividha + ūdhas. Numeral takes precedence in the classification
when the same initial is also indeclinable. For 4.1.27 we follow the
Kāśikā and Nyāsa in carrying only numeral forward and restricting
hāyana to age. The 4.1.26 predicate chooses ṅīp per the sūtra and
Nyāsa, correcting a repeated ṅīṣ in the Puṣpā transcription.
-/

def udhas (s : Stem) :=
  main s && possessiveAn s && s.citation == "ūdhas" && s.samasanta == some "anaṅ"

def Udhas (s : Stem) : Prop :=
  Principal s ∧ PossessiveAn s ∧ s.citation = "ūdhas" ∧ s.samasanta = some "anaṅ"

theorem udhas_iff (s : Stem) : udhas s ↔ Udhas s := by
  simp [udhas, main_iff, possessive_iff, Udhas, and_assoc]

def udder := grant udhas [.ngis]
def udderSpec (q : Query) := Udhas q.s ∧ Puts q .ngis

private def pot : Stem :=
  {word := "kuṇḍodhan",kind := .bahuvrihi,citation := "ūdhas",samasanta := some "anaṅ",
   before := [.other],upadhaLoss := true}

-- coverage: 4.1.25 | exactUdhas | Append ṅīṣ to the an-final ūdhas bahuvrīhi at the general step.
-- reading: 4.1.25 | exactUdhas | Kāśikā on ūdhas after anaṅ, prior to the initial member exception and preferred over ordinary an options | Original final lexical item, samāsānta history, post-replacement spelling and status of the compound | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.25.htm
theorem exactUdhas : RuleExact "4.1.25" (run udder) udderSpec := by
  refine ⟨?_, ⟨ask pot .ngis,by decide⟩, ⟨ask {pot with kind := .other} .ngis,by decide⟩⟩
  intro q
  simp [udder, grant_iff, udhas_iff, udderSpec]

def initialUdhas := grant (fun s => udhas s &&
  s.before.head?.any [Initial.numeral,.indeclinable].contains) [.ngip]

def initialSpec (q : Query) : Prop :=
  Udhas q.s ∧
  (∃ rest, q.s.before = .numeral :: rest ∨ q.s.before = .indeclinable :: rest) ∧
  Puts q .ngip

-- coverage: 4.1.26 | exactInitial | Replace ṅīṣ by ṅīp for a numeral or indeclinable initial, allowing intervening constituents.
-- reading: 4.1.26 | exactInitial | Kāśikā and Nyāsa on ādi as first position even in dvividhodhnī | Full history of ūdhas as in 4.1.25 and ordered constituents before it | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.26.htm
theorem exactInitial : RuleExact "4.1.26" (run initialUdhas) initialSpec := by
  refine ⟨?_, ⟨ask {pot with word := "dvividhodhan",before := [.numeral,.other]} .ngip,by decide⟩,
    ⟨ask pot .ngip,by decide⟩⟩
  intro q
  cases h : q.s.before <;>
    simp [initialUdhas,grant_iff,udhas_iff,initialSpec,h,exists_or,and_assoc]

def cordYears := grant (fun s => main s && s.kind == .bahuvrihi &&
  s.before.head? == some .numeral &&
  (s.citation == "dāman" || (s.citation == "hāyana" && s.age))) [.ngip]

def cordSpec (q : Query) : Prop :=
  Principal q.s ∧ q.s.kind = .bahuvrihi ∧ (∃ rest, q.s.before = .numeral :: rest) ∧
  (q.s.citation = "dāman" ∨ (q.s.citation = "hāyana" ∧ q.s.age)) ∧ Puts q .ngip

private def twoYears : Stem :=
  {word := "dvihāyana",kind := .bahuvrihi,citation := "hāyana",before := [.numeral]}

-- coverage: 4.1.27 | exactCord | Give obligatory ṅīp to a numeral-initial bahuvrīhi ending in dāman or age-denoting hāyana.
-- reading: 4.1.27 | exactCord | Kāśikā limiting carryover to saṃkhyā and excluding elapsed years of a building | Principal compound, initial classes, final lexical citation and age sense | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.27.htm
theorem exactCord : RuleExact "4.1.27" (run cordYears) cordSpec := by
  refine ⟨?_, ⟨ask {twoYears with age := true} .ngip,by decide⟩,
    ⟨ask twoYears .ngip,by decide⟩⟩
  intro q
  cases h : q.s.before <;> simp [cordYears,grant_iff,main_iff,cordSpec,h,and_assoc]

/-- Upadhā loss is the independent morphophonological possibility
when ṅīp follows, as Nyāsa specifies. It is evaluated before selection.
A nonselection leaves ḍāp and unchanged inflection under 4.1.12–13.
The two lexical rules just above have their own priority. -/
def permitsLoss (s : Stem) := main s && possessiveAn s && s.upadhaLoss

def Loss (s : Stem) : Prop := Principal s ∧ PossessiveAn s ∧ s.upadhaLoss

theorem loss_iff (s : Stem) : permitsLoss s ↔ Loss s := by
  simp [permitsLoss,main_iff,possessive_iff,Loss,and_assoc]

def special (s : Stem) := s.vedic || s.name
def alternatives := grant permitsLoss [.bare,.dap,.ngip]
def obligatory := grant (fun s => permitsLoss s && special s) [.ngip]

def alternativeSpec (q : Query) : Prop :=
  Loss q.s ∧ (Puts q .ngip ∨ Puts q .dap ∨ Puts q .bare)

def obligatorySpec (q : Query) : Prop :=
  Loss q.s ∧ (q.s.name ∨ q.s.vedic) ∧ Puts q .ngip

private def manyKings : Stem :=
  {word := "bahurājan",kind := .bahuvrihi,citation := "rājan",upadhaLoss := true}

-- coverage: 4.1.28 | exactLoss | Add ṅīp as an option alongside ḍāp and no suffix on an-final bahuvrīhis permitting penultimate loss.
-- reading: 4.1.28 | exactLoss | Kāśikā and Nyāsa on loss possible before ṅīp, prior to obligatory special uses | Principal compound with pre-loss spelling and upstream weak-stem analysis | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.28.htm
theorem exactLoss : RuleExact "4.1.28" (run alternatives) alternativeSpec := by
  refine ⟨?_, ⟨ask manyKings .ngip,by decide⟩,
    ⟨ask {word := "suparvan",kind := .bahuvrihi} .ngip,by decide⟩⟩
  intro q
  simp [alternatives,grant_iff,loss_iff,alternativeSpec,or_and_right,exists_or,
    or_assoc,or_left_comm,or_comm]

-- coverage: 4.1.29 | exactObligatory | In names and Vedic use make the ṅīp of 4.1.28 obligatory.
-- reading: 4.1.29 | exactObligatory | Kāśikā on overriding the preceding option while retaining its an and loss conditions | Same weak-stem analysis and independent name and Vedic settings | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactObligatory : RuleExact "4.1.29" (run obligatory) obligatorySpec := by
  refine ⟨?_, ⟨ask {manyKings with name := true} .ngip,by decide⟩,
    ⟨ask {manyKings with vedic := true} .dap,by decide⟩⟩
  intro q
  simp [obligatory,grant_iff,loss_iff,special,obligatorySpec,and_assoc,or_comm]

def compoundResults :=
  overrideStep initialUdhas (overrideStep udder (overrideStep cordYears
    (overrideStep obligatory alternatives)))

theorem udhas_priority (s : Stem) (h : Udhas s) :
    compoundResults s =
      if s.before.head?.any [Initial.numeral,.indeclinable].contains then [.ngip] else [.ngis] := by
  simp [compoundResults,overrideStep,initialUdhas,udder,grant,udhas_iff,h]
  cases s.before.head?.any [Initial.numeral,.indeclinable].contains <;> simp

example :
    compoundResults manyKings = [.bare,.dap,.ngip] ∧
    compoundResults {manyKings with vedic := true} = [.ngip] ∧
    compoundResults pot = [.ngis] ∧
    compoundResults {pot with before := [.indeclinable],word := "atyūdhan"} = [.ngip] := by decide

/-!
## Nine citations and two colour decisions

4.1.30 carries forward use as a name or in Vedic speech. The Nyāsa's
restriction on māmaka also disallows an independent ṅīp from aṇ in
ordinary use. We represent that explicit negative effect without
prescribing the subsequent shortening in māmikā. The independent
gaṇa treatment of sumaṅgala as a name can add another derivation.

In 4.1.40 the inherited short a and its anudātta status are both
tested. The contrast with 4.1.39 concerns penultimate t. As in the
Nyāsa, 4.1.43 restricts the earlier colour grant to the Eastern
teachers for śoṇa. The other school falls back to short-a ṭāp.
-/

def named : Choices := fun s =>
  if main s && shortA s && B064.kevalaGroup.contains s.citation then
    if special s then [.ngip] else if s.citation == "māmaka" then [.vetoNgip] else []
  else []

def Nine (x : String) : Prop :=
  x = "kevala" ∨ x = "māmaka" ∨ x = "bhāgadheya" ∨ x = "pāpa" ∨
  x = "apara" ∨ x = "samāna" ∨ x = "āryakṛta" ∨ x = "sumaṅgala" ∨ x = "bheṣaja"

def namedSpec (q : Query) : Prop :=
  Principal q.s ∧ Ends q.s 'a' ∧ Nine q.s.citation ∧
    (((q.s.vedic ∨ q.s.name) ∧ Puts q .ngip) ∨
      (q.s.vedic = false ∧ q.s.name = false ∧ q.s.citation = "māmaka" ∧ Puts q .vetoNgip))

theorem nine_iff (x : String) : x ∈ B064.kevalaGroup ↔ Nine x := by
  simp [B064.kevalaGroup,Nine]

-- coverage: 4.1.30 | exactNine | Award ṅīp to the nine named stems under name or Vedic use and block ordinary māmaka from the independent aṇ grant.
-- reading: 4.1.30 | exactNine | Kāśikā with Nyāsa's specific niyama on māmaka, retaining saṃjñā and chandas | Principal terminal lexical identity, spelling, intended gender, name and Vedic contexts | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.30.htm
theorem exactNine : RuleExact "4.1.30" (run named) namedSpec := by
  refine ⟨?_, ⟨ask {word := "kevala",citation := "kevala",vedic := true} .ngip,by decide⟩,
    ⟨ask {word := "māmaka",citation := "māmaka"} .ngip,by decide⟩⟩
  intro q
  rw [run_iff]
  unfold named
  split <;> rename_i h <;> simp [main_iff,shortA,ends_iff,nine_iff,and_assoc] at h
  · cases hv : q.s.vedic <;> cases hn : q.s.name <;>
      simp [namedSpec,special,h.1,h.2.1,h.2.2,hv,hn]
    by_cases hm : q.s.citation = "māmaka" <;> simp [hm]
  · simp [namedSpec]
    exact fun a b c => False.elim (h a b c)

def otherColour (s : Stem) :=
  main s && s.colour && s.finalLow && shortA s && s.word.toList.dropLast.getLast? != some 't'

def Colour (s : Stem) : Prop :=
  Principal s ∧ s.colour ∧ s.finalLow ∧ Ends s 'a' ∧ s.word.toList.dropLast.getLast? ≠ some 't'

theorem other_iff (s : Stem) : otherColour s ↔ Colour s := by
  simp [otherColour,main_iff,shortA,ends_iff,Colour,and_assoc]

def colourGrant := grant otherColour [.ngis]
def colourSpec (q : Query) : Prop := Colour q.s ∧ Puts q .ngis

private def hue (w : String) : Stem :=
  {word := w,citation := w,colour := true,finalLow := true}

-- coverage: 4.1.40 | exactColour | Prescribe ṅīṣ for an anudātta short a colour stem whose penultimate sound differs from t.
-- reading: 4.1.40 | exactColour | Kāśikā ending the vā option and contrasting only the penultimate sound, prior to the school restriction | Principal stem, actual spelling, colour sense and accent of the final vowel | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.40.htm
theorem exactColour : RuleExact "4.1.40" (run colourGrant) colourSpec := by
  refine ⟨?_, ⟨ask (hue "śabala") .ngis,by decide⟩,
    ⟨ask (hue "harita") .ngis,by decide⟩⟩
  intro q
  simp [colourGrant,grant_iff,other_iff,colourSpec]

def red : Choices := fun s =>
  if otherColour s && s.citation == "śoṇa" then
    if s.eastern then [.ngis] else regularA s
  else []

def redSpec (q : Query) : Prop :=
  Colour q.s ∧ q.s.citation = "śoṇa" ∧
    ((q.s.eastern ∧ Puts q .ngis) ∨ (q.s.eastern = false ∧ Puts q .tap))

theorem a_fallback (s : Stem) (h : Colour s) : regularA s = [.tap] := by
  simp [regularA,grant,fem_iff,shortA,ends_iff,h.1.1,h.2.2.2.1]

-- coverage: 4.1.43 | exactRed | Limit the śoṇa colour grant of ṅīṣ to the Eastern school and recover ṭāp otherwise.
-- reading: 4.1.43 | exactRed | Nyāsa on the school restriction as niyama of 4.1.40 together with the 4.1.4 fallback | Grammatical school, lexical identity and principal colour analysis with final accent | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.43.htm
theorem exactRed : RuleExact "4.1.43" (run red) redSpec := by
  refine ⟨?_, ⟨ask {hue "śoṇa" with eastern := true} .ngis,by decide⟩,
    ⟨ask (hue "śoṇa") .ngis,by decide⟩⟩
  intro q
  rw [run_iff]
  unfold red
  split <;> rename_i h <;> simp [other_iff] at h
  · cases e : q.s.eastern <;> simp [redSpec,e,h.1,h.2,a_fallback _ h.1]
  · simp [redSpec]
    exact fun a b => False.elim (h a b)

end Panini.Certified.Feminines
