import Panini.RuleExact
import Panini.Batch.B067
import Panini.Batch.B068
import Panini.Batch.B069

/-!
# Descent, rank and family-name derivation

We distinguish the semantic construction, the choice of the source
in a descent history, the marked suffix awarded by a local rule,
and loss of an affix. This is a local semantics. For example a
short-a stem yields an iñ proposal over the general aṇ, subject to
displacement by more specific prescriptions. We do not infer that
every such proposal survives. Choices that the rule itself adds
to the earlier alternatives are kept together.

The supporting argument order is that of the prescription, independently
of actual word order. The source is a prātipadika, supplied together
with its suP analysis and its relation to the proposed head. Spellings
are citation forms in normalized lower-case IAST. They denote the
lexemes in question, with their conventional meanings, rather than
homophones. The genitive ending itself is never part of the stem tested
for short a. Neither number nor sex restricts the bare meaning apatya.
The specific grade intended by the speaker, when any, is supplied
after the rules of 4.1.162ff. It need not follow from distance alone.

Kāśikāvṛtti, first pāda, in the Puṣpā transcription cited below.
The actual sūtra numbers agree with the pinned text.
-/
namespace Panini.Certified.FamilyNames

open Batch
open B068 (Affix)
open B067 (CaseRole)

structure Query (α β : Type) where
  input : α
  answer : β

inductive Reading where
  | offspring | possession | other
  deriving DecidableEq

structure Frame where
  stem : String
  source : Nat := 1
  head : Nat := 2
  analysis : List Nat := [1,2]
  role : CaseRole := .genitive
  governor : Nat := 2
  sense : Reading := .offspring

def related (f : Frame) : Bool :=
  f.analysis.head? == some f.source && f.analysis.tail.contains f.head &&
    f.source != f.head && f.role == .genitive && f.governor == f.head &&
    f.sense == .offspring

def Descent (f : Frame) : Prop :=
  (∃ xs, f.analysis = f.source :: xs ∧ f.head ∈ xs) ∧
  f.source ≠ f.head ∧ f.role = .genitive ∧ f.governor = f.head ∧ f.sense = .offspring

theorem related_iff (f : Frame) : related f = true ↔ Descent f := by
  cases h : f.analysis <;> simp [related, Descent, h, and_assoc]

/-- This is the meaning instruction. An authorization specifies the
source occurrence and stem. The choice of suffix belongs to the
preceding and following affix rules. Declining the taddhita option
preserves the analysis and leaves any compound route to chapter two. -/
inductive Decision where
  | authorize (id : Nat) (stem : String)
  | leave (ids : List Nat)
  deriving DecidableEq

def interpret (q : Query Frame Decision) : Bool :=
  let f := q.input
  related f && [Decision.authorize f.source f.stem, .leave f.analysis].contains q.answer

def meaning (q : Query Frame Decision) : Prop :=
  Descent q.input ∧ (q.answer = .leave q.input.analysis ∨
    q.answer = .authorize q.input.source q.input.stem)

-- coverage: 4.1.92 | exactDescent | The descendant reading licenses derivation from the linked genitive in the first role or leaves the construction unexpanded.
-- reading: 4.1.92 | exactDescent | Kāśikā treats this as a meaning instruction common to earlier and later suffixes, irrespective of gender and number. | Supplied grammatical analysis order, citation stem, case, dependency and intended relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactDescent : RuleExact "4.1.92" interpret meaning := by
  constructor
  · intro q
    simp [interpret, meaning, related_iff, or_comm]
  · exact ⟨⟨{stem := "upagu"}, .authorize 1 "upagu"⟩, rfl⟩
  · exact ⟨⟨{stem := "upagu", governor := 3}, .authorize 1 "upagu"⟩, rfl⟩

/-!
The history records only previous descendant formations on this
line. A layer retains both its purpose and affix. Other affixes
can be represented without losing their identity. An empty history
denotes the initial source, even if it is itself morphologically
complex. The branch below is reached on choosing the derivative.
-/
inductive Mark where
  | known (a : Affix) | other (name : String)
  deriving DecidableEq

inductive Grade where
  | general | immediate | gotra | young
  deriving DecidableEq

structure Layer where
  grade : Grade
  mark : Mark
  deriving DecidableEq

inductive Clan where
  | bhrgu | vatsa | agrayana | kausika | angirasa | traigarta | bharadvaja | atri | other
  deriving DecidableEq

structure Family extends Frame where
  grade : Grade := .general
  feminine : Bool := false
  history : List Layer := []
  clan : Clan := .other
  brahmin : Bool := false

def target (f : Family) : Grade :=
  if f.grade == .young && f.feminine then .gotra else f.grade

def sourceOK (f : Family) : Bool :=
  match target f with
  | .gotra => f.history.isEmpty
  | .young => f.history.map Layer.grade == [.gotra]
  | _ => true

def Eligible (f : Family) : Prop :=
  Descent f.toFrame ∧
  (f.grade = .general ∨ f.grade = .immediate ∨
   (f.grade = .gotra ∧ f.history = []) ∨
   (f.grade = .young ∧ f.feminine = true ∧ f.history = []) ∨
   (f.grade = .young ∧ f.feminine = false ∧ ∃ a, f.history = [⟨.gotra,a⟩]))

theorem single_iff (h : List Layer) :
    h.map Layer.grade = [.gotra] ↔ ∃ a, h = [⟨.gotra,a⟩] := by
  cases h with
  | nil => simp
  | cons x t =>
    cases x
    simp

def start (f : Family) : Bool := related f.toFrame && sourceOK f

theorem start_iff (f : Family) : start f = true ↔ Eligible f := by
  cases g : f.grade <;> cases s : f.feminine <;>
    simp [start, related_iff, sourceOK, target, Eligible, g, s, single_iff,
      -List.map_eq_singleton_iff]

/-- A single new place for a suffix, with the preceding descent
layers still identifiable. This records the source restriction before
the more specific question which marked suffix fills the place. -/
def route (requested : Grade) (q : Query Family (List Grade)) : Bool :=
  let f := q.input
  f.grade == requested && start f &&
    q.answer == f.history.map Layer.grade ++ [target f]

def oneGotra (q : Query Family (List Grade)) : Prop :=
  Descent q.input.toFrame ∧ q.input.grade = .gotra ∧ q.input.history = [] ∧
    q.answer = [.gotra]

-- coverage: 4.1.93 | exactOne | A gotra formation has exactly one new affix position on the primary source, excluding repeated patronymic layering.
-- reading: 4.1.93 | exactOne | Kāśikā's second interpretation restricts the source itself to the initial prakṛti. | Genitive construction, intended gotra status and actual preceding descent history on this line. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactOne : RuleExact "4.1.93" (route .gotra) oneGotra := by
  constructor
  · intro q
    cases h : q.input.grade <;>
      simp [route, start_iff, Eligible, oneGotra, h, target, and_assoc]
    intro _
    exact fun e => by rw [e]; simp
  · exact ⟨⟨{stem := "garga", grade := .gotra}, [.gotra]⟩, rfl⟩
  · exact ⟨⟨{stem := "gārgi", grade := .gotra, history := [⟨.immediate,.known .«iñ»⟩]},
      [.immediate,.gotra]⟩, rfl⟩

def younger (q : Query Family (List Grade)) : Prop :=
  Descent q.input.toFrame ∧ q.input.grade = .young ∧
  ((q.input.feminine = true ∧ q.input.history = [] ∧ q.answer = [.gotra]) ∨
    (q.input.feminine = false ∧ (∃ a, q.input.history = [⟨.gotra,a⟩]) ∧
       q.answer = [.gotra,.young]))

-- coverage: 4.1.94 | exactYounger | Young descent adds one slot only to a gotra formation. In the feminine the young designation falls away and a single gotra slot remains.
-- reading: 4.1.94 | exactYounger | Kāśikā's yogavibhāga, with the feminine returning to the original source under 4.1.93. | Intended rank before this correction, feminine denotation, genitive analysis and prior descent layers. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactYounger : RuleExact "4.1.94" (route .young) younger := by
  constructor
  · intro q
    cases h : q.input.grade <;> cases k : q.input.feminine <;>
      simp [route, start_iff, Eligible, younger, h, k, target, ← single_iff, and_assoc,
        -List.map_eq_singleton_iff]
    all_goals
      intro _
      exact fun e => by rw [e]; simp
  · exact ⟨⟨{stem := "dakṣa", grade := .young, feminine := true}, [.gotra]⟩, rfl⟩
  · exact ⟨⟨{stem := "dakṣa", grade := .young}, [.young]⟩, rfl⟩

/-- A suffix proposal names its source occurrence, actual stem after
any co-prescribed substitution, and marked suffix. The separate option
declines taddhita formation under 4.1.82. Feminine inflection, vṛddhi,
it deletion and ordinary grade-dependent phonology come later. -/
inductive Proposal where
  | defer (analysis : List Nat)
  | attach (id : Nat) (base : String) (mark : Mark)
  deriving DecidableEq

abbrev Ask := Query Family Proposal

def attach (f : Family) (a : Affix) : Proposal := .attach f.source f.stem (.known a)

def award (q : Ask) (guard : Bool) (xs : List Proposal) :=
  start q.input && guard && (.defer q.input.analysis :: xs).contains q.answer

def Offer (q : Ask) (step : Proposal) : Prop :=
  q.answer = .defer q.input.analysis ∨ q.answer = step

def Options (q : Ask) (a b : Affix) : Prop :=
  q.answer = .defer q.input.analysis ∨
    q.answer = attach q.input a ∨ q.answer = attach q.input b

theorem award_one (q : Ask) (b : Bool) (p : Proposal) :
    award q b [p] = true ↔ Eligible q.input ∧ b = true ∧ Offer q p := by
  simp [award, start_iff, Offer, and_assoc]

theorem award_two (q : Ask) (b : Bool) (a c : Affix) :
    award q b [attach q.input a, attach q.input c] = true ↔
      Eligible q.input ∧ b = true ∧ Options q a c := by
  simp [award, start_iff, Options, and_assoc]

private def sample (s : String) (g : Grade := .general) : Family := {stem := s, grade := g}
private def add (s : String) (a : Affix) := Proposal.attach 1 s (.known a)

/-!
4.1.95 is an exception to the general aṇ rule. The implementation
selects the iñ proposal out of that two-way competition. This is
prior to the lexical and lineage exceptions below. A long vowel is
a single IAST character. The t marker limits the rule to the short
vowel. The rule is not a test on a case ending, nor on a substring,
and a one-sound stem can itself be final in a.

See Nyāsa and Tattvabodhinī
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.95.htm .
-/
def shortA (q : Ask) :=
  let a := B068.regular q.input.stem
  award q (a == .«iñ») [attach q.input a]

def shortReading (q : Ask) : Prop :=
  Eligible q.input ∧ (∃ l, q.input.stem.toList = l ++ ['a']) ∧
    Offer q (attach q.input .«iñ»)

theorem regular_iff (s : String) :
    B068.regular s = .«iñ» ↔ ∃ l, s.toList = l ++ ['a'] := by
  unfold B068.regular
  rw [← List.getLast?_eq_some_iff]
  split <;> simp_all

-- coverage: 4.1.95 | exactShortA | In the default aṇ versus iñ competition a stem ending in short a selects iñ in descent, excluding long ā and all other endings.
-- reading: 4.1.95 | exactShortA | Kāśikā on the t marker and Nyāsa on the final sound of the prātipadika, before particular overrides. The residual possessive reading falls outside. | Analyzed stem before the genitive ending, relation and grade, earlier layers and normalized IAST. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactShortA : RuleExact "4.1.95" shortA shortReading := by
  constructor
  · intro q
    simp only [shortA, award_one, beq_iff_eq, shortReading, ← regular_iff]
    exact and_congr_right fun _ => and_congr_right fun h => by rw [h]
  · exact ⟨⟨sample "dakṣa", add "dakṣa" .«iñ»⟩, rfl⟩
  · exact ⟨⟨sample "kīlālapā", add "kīlālapā" .«iñ»⟩, rfl⟩

theorem otherFinal (q : Ask) (xs : List Char) (c : Char)
    (last : q.input.stem.toList = xs ++ [c]) (notA : c ≠ 'a') : shortA q = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have y := (exactShortA.iff_spec q).mp h
  obtain ⟨ys,e⟩ := y.2.1
  rw [last] at e
  have eq := congrArg List.getLast? e
  simp [notA] at eq

theorem exclusions :
    shortA ⟨sample "a", add "a" .«iñ»⟩ = true ∧
    shortA ⟨sample "śubhaṃyā", add "śubhaṃyā" .«iñ»⟩ = false ∧
    shortA ⟨sample "kīlālapā", add "kīlālapā" .«iñ»⟩ = false ∧
    shortA ⟨sample "dakṣa", add "dakṣa" .«aṇ»⟩ = false ∧
    shortA ⟨{sample "daśaratha" with sense := .possession}, add "daśaratha" .«iñ»⟩ = false ∧
    shortA ⟨{sample "dakṣa" with role := .nominative}, add "dakṣa" .«iñ»⟩ = false ∧
    shortA ⟨{sample "dakṣa" with analysis := [2,1]}, add "dakṣa" .«iñ»⟩ = false ∧
    shortA ⟨sample "upagu", add "upagu" .«iñ»⟩ = false := by
  decide

/-- The final a of the cited akaṅ is for pronunciation. We retain
the actual replacement ak. The additional bases in the separate
vārttika do not form part of this sūtra.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.97.htm -/
def sudhatr (q : Ask) :=
  let x := q.input
  let y := B068.adjustedBase x.stem .«iñ»
  award q (x.stem == "sudhātṛ") [.attach x.source y (.known .«iñ»)]

def sudhatrReading (q : Ask) : Prop :=
  Eligible q.input ∧ q.input.stem = "sudhātṛ" ∧
    Offer q (.attach q.input.source "sudhātak" (.known .«iñ»))

-- coverage: 4.1.97 | exactSudhatr | Sudhātṛ licenses iñ together with replacement of final ṛ by ak.
-- reading: 4.1.97 | exactSudhatr | Kāśikā with Bālamanoramā on the pronunciation vowel. Additional vārttika bases are independent. | Lexical identity and genitive descent analysis, prior to vṛddhi. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactSudhatr : RuleExact "4.1.97" sudhatr sudhatrReading := by
  constructor
  · intro q
    simp only [sudhatr, award_one, beq_iff_eq, sudhatrReading]
    exact and_congr_right fun _ => and_congr_right fun h => by rw [h]; rfl
  · exact ⟨⟨sample "sudhātṛ", add "sudhātak" .«iñ»⟩, rfl⟩
  · exact ⟨⟨sample "sudhātṛ", add "sudhātaka" .«iñ»⟩, rfl⟩

def gotra (f : Family) := target f == .gotra

def Gotra (f : Family) : Prop :=
  f.grade = .gotra ∨ (f.grade = .young ∧ f.feminine = true)

theorem gotra_iff (f : Family) : gotra f = true ↔ Gotra f := by
  cases h : f.grade <;> cases k : f.feminine <;> simp [gotra, target, h, k, Gotra]

def kunjadi : List String :=
  ["kuñja","bradhna","śaṅkha","bhasman","gaṇa","loman","śaṭha",
    "śāka","śākaṭa","śuṇḍā","śubha","vipāśa","skanda","stambha"]

def kunja (q : Ask) :=
  award q (gotra q.input && kunjadi.contains q.input.stem) [attach q.input .«cphañ»]

def kunjaReading (q : Ask) : Prop :=
  Eligible q.input ∧ Gotra q.input ∧ q.input.stem ∈ kunjadi ∧
    Offer q (attach q.input .«cphañ»)

-- coverage: 4.1.98 | exactKunja | All fourteen members of the Kuñja list receive cphañ for gotra, excluding immediate descent.
-- reading: 4.1.98 | exactKunja | Kāśikā list from Kuñja through Stambha. This is the cphañ permission alone. Independent permissions on overlapping lists remain open. | Lexical stem, descent analysis and intended rank with the feminine correction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactKunja : RuleExact "4.1.98" kunja kunjaReading := by
  constructor
  · intro q
    simp [kunja, award_one, gotra_iff, kunjaReading, and_assoc]
  · exact ⟨⟨sample "kuñja" .gotra, add "kuñja" .«cphañ»⟩, rfl⟩
  · exact ⟨⟨sample "kuñja" .immediate, add "kuñja" .«cphañ»⟩, rfl⟩

/-- A phak from 4.1.101 needs a gotra source with the indicated
marked affix. Neither a homophonous suffix nor an earlier ordinary
descent iñ meets the source restriction. -/
def laterPhak (q : Ask) :=
  let f := q.input
  let h := f.history.map Layer.mark
  award q (target f == .young &&
    [Mark.known .«yañ», .known .«iñ»].any (fun a => h == [a])) [attach f .phak]

def laterReading (q : Ask) : Prop :=
  Descent q.input.toFrame ∧ q.input.grade = .young ∧ q.input.feminine = false ∧
  (q.input.history = [⟨.gotra,.known .«yañ»⟩] ∨
   q.input.history = [⟨.gotra,.known .«iñ»⟩]) ∧ Offer q (attach q.input .phak)

-- coverage: 4.1.101 | exactLaterPhak | An existing gotra yañ or iñ supports phak in a nonfeminine young formation, excluding suffixes of a different origin.
-- reading: 4.1.101 | exactLaterPhak | Kāśikā takes gotra with the two suffixes, and 4.1.94 fixes the rank of the next derivative. | Source history records marked affix and purpose. Genitive relation, grade and gender are supplied. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactLaterPhak : RuleExact "4.1.101" laterPhak laterReading := by
  constructor
  · intro q
    cases h : q.input.grade <;> cases k : q.input.feminine <;>
      simp [laterPhak, award, start, sourceOK, related_iff, laterReading, target, h, k,
        Offer, and_assoc]
    cases e : q.input.history with
    | nil => simp
    | cons x xs =>
      cases x
      cases xs <;> simp [and_assoc, ← and_or_left]
  · exact ⟨⟨{sample "gārgya" .young with history := [⟨.gotra,.known .«yañ»⟩]},
      add "gārgya" .phak⟩, rfl⟩
  · exact ⟨⟨{sample "dākṣi" .young with history := [⟨.immediate,.known .«iñ»⟩]},
      add "dākṣi" .phak⟩, rfl⟩

/-!
## Lineage qualifications

The clan is the particular family meaning expressed by the derivative.
It need not be recoverable from the stem. The brāhmaṇa condition is an
independent property of the descendant. Ordered assignment is computed
by zipping, so matching one name and a different name's clan fails.
-/
def paired (f : Family) (names : List String) (clans : List Clan) :=
  (names.zip clans).contains (f.stem,f.clan)

def onClan (q : Ask) (b : Bool) (a : Affix) :=
  award q (gotra q.input && b) [attach q.input a]

theorem clan_iff (q : Ask) (b : Bool) (a : Affix) :
    onClan q b a = true ↔ Eligible q.input ∧ Gotra q.input ∧ b = true ∧
      Offer q (attach q.input a) := by
  simp [onClan, award_one, gotra_iff, and_assoc]

private def familyOf (s : String) (c : Clan) : Family := {sample s .gotra with clan := c}

def matchedPhak (q : Ask) :=
  onClan q (paired q.input ["śaradvat","śunaka","darbha"] [.bhrgu,.vatsa,.agrayana]) .phak

def phakReading (q : Ask) : Prop :=
  Eligible q.input ∧ Gotra q.input ∧
    ((q.input.stem = "śaradvat" ∧ q.input.clan = .bhrgu) ∨
     (q.input.stem = "śunaka" ∧ q.input.clan = .vatsa) ∨
     (q.input.stem = "darbha" ∧ q.input.clan = .agrayana)) ∧
    Offer q (attach q.input .phak)

-- coverage: 4.1.102 | exactThreeClans | Gotra phak pairs Śaradvat with Bhṛgu, Śunaka with Vatsa and Darbha with Āgrāyaṇa in order.
-- reading: 4.1.102 | exactThreeClans | Kāśikā on yathāsaṃkhya overriding the ordinary añ or iñ provisions for these pairs. | Lexical base, genitive descent, grade, prior layers and intended lineage are supplied independently. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactThreeClans : RuleExact "4.1.102" matchedPhak phakReading := by
  constructor
  · intro q
    simp [matchedPhak, clan_iff, paired, List.zip, phakReading]
  · exact ⟨⟨familyOf "śunaka" .vatsa, add "śunaka" .phak⟩, rfl⟩
  · exact ⟨⟨familyOf "śunaka" .bhrgu, add "śunaka" .phak⟩, rfl⟩

/-- Droṇa is the ancient lineage source. Applying that designation to
a namesake by transfer is a separate interpretive matter. -/
def optionalPhak (q : Ask) :=
  award q (gotra q.input && ["droṇa","parvata","jīvanta"].contains q.input.stem)
    [attach q.input .phak, attach q.input (B068.regular q.input.stem)]

def dronaReading (q : Ask) : Prop :=
  Eligible q.input ∧ Gotra q.input ∧
  (q.input.stem = "droṇa" ∨ q.input.stem = "parvata" ∨ q.input.stem = "jīvanta") ∧
  Options q .phak .«iñ»

-- coverage: 4.1.103 | exactOptionalPhak | Droṇa, Parvata and Jīvanta permit gotra phak or the ordinary short-a iñ.
-- reading: 4.1.103 | exactOptionalPhak | Kāśikā on the traditional lineage readings. The direct child of the epic Droṇa is outside this permission. | Lexemes as lineage names, intended rank, history and genitive relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactOptionalPhak : RuleExact "4.1.103" optionalPhak dronaReading := by
  constructor
  · intro q
    simp [optionalPhak, award_two, gotra_iff, dronaReading, and_assoc]
    intro _ _ h
    rcases h with h | h | h <;> rw [h] <;> rfl
  · exact ⟨⟨sample "droṇa" .gotra, add "droṇa" .«iñ»⟩, rfl⟩
  · exact ⟨⟨sample "parvata" .immediate, add "parvata" .phak⟩, rfl⟩

def restrictedYanj (q : Ask) :=
  let f := q.input
  onClan q ([(("madhu" : String),f.brahmin), ("babhru",f.clan == .kausika)].contains
    (f.stem,true)) .«yañ»

def madhuReading (q : Ask) : Prop :=
  Eligible q.input ∧ Gotra q.input ∧
  ((q.input.stem = "madhu" ∧ q.input.brahmin = true) ∨
   (q.input.stem = "babhru" ∧ q.input.clan = .kausika)) ∧
  Offer q (attach q.input .«yañ»)

-- coverage: 4.1.106 | exactMadhu | Gotra yañ requires a brāhmaṇa descendant for Madhu and Kauśika descent for Babhru.
-- reading: 4.1.106 | exactMadhu | Kāśikā with the second condition restricting Babhru despite its Gargādi membership. | Brahmin status and clan of the descendant, source name, prior layers and genitive relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactMadhu : RuleExact "4.1.106" restrictedYanj madhuReading := by
  constructor
  · intro q
    simp [restrictedYanj, clan_iff, madhuReading]
  · exact ⟨⟨{sample "madhu" .gotra with brahmin := true}, add "madhu" .«yañ»⟩, rfl⟩
  · exact ⟨⟨{sample "babhru" .gotra with brahmin := true}, add "babhru" .«yañ»⟩, rfl⟩

def angirasa (q : Ask) :=
  onClan q (paired q.input ["kapi","bodha"] [.angirasa,.angirasa]) .«yañ»

def kapiReading (q : Ask) : Prop :=
  Eligible q.input ∧ Gotra q.input ∧
  (q.input.stem = "kapi" ∨ q.input.stem = "bodha") ∧ q.input.clan = .angirasa ∧
  Offer q (attach q.input .«yañ»)

-- coverage: 4.1.107 | exactAngirasa | Kapi and Bodha license gotra yañ only for an Āṅgirasa descendant.
-- reading: 4.1.107 | exactAngirasa | Kāśikā on the shared condition, also restricting Kapi's entry in Gargādi. | Name, family meaning, genitive relation, rank and previous formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactAngirasa : RuleExact "4.1.107" angirasa kapiReading := by
  constructor
  · intro q
    simp [angirasa, clan_iff, paired, List.zip, kapiReading, ← or_and_right, and_assoc]
  · exact ⟨⟨familyOf "kapi" .angirasa, add "kapi" .«yañ»⟩, rfl⟩
  · exact ⟨⟨familyOf "kapi" .kausika, add "kapi" .«yañ»⟩, rfl⟩

/-- Vataṇḍa occurs in both lists. Only in Āṅgirasa gotra is the
Śivādi alternative blocked. We ask for the affix before 4.1.109. -/
def vatanda (q : Ask) :=
  let f := q.input
  let c : B068.Context := {line := if f.clan == .angirasa then .«āṅgirasa» else .other}
  award q (gotra f && f.stem == "vataṇḍa") ((B068.gotra "vataṇḍa" c).map (attach f))

def vatandaReading (q : Ask) : Prop :=
  Eligible q.input ∧ Gotra q.input ∧ q.input.stem = "vataṇḍa" ∧
    (Offer q (attach q.input .«yañ») ∨
     (q.input.clan ≠ .angirasa ∧ q.answer = attach q.input .«aṇ»))

-- coverage: 4.1.108 | exactVatanda | For Vataṇḍa gotra yañ excludes Śivādi aṇ in Āṅgirasa descent while elsewhere both survive.
-- reading: 4.1.108 | exactVatanda | Kāśikā reconciles two lexical memberships with the special prescription, before feminine loss. | Vataṇḍa identity, actual lineage, rank, prior layers and genitive dependence. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactVatanda : RuleExact "4.1.108" vatanda vatandaReading := by
  constructor
  · intro q
    have ang : B068.gotra "vataṇḍa" {line := .«āṅgirasa»} = [.«yañ»] := rfl
    have outside : B068.gotra "vataṇḍa" {line := .other} = [.«yañ»,.«aṇ»] := rfl
    by_cases h : q.input.clan = .angirasa <;>
      simp [vatanda, award, start_iff, gotra_iff, h, ang, outside, vatandaReading, Offer,
        and_assoc, or_assoc]
  · exact ⟨⟨familyOf "vataṇḍa" .other, add "vataṇḍa" .«aṇ»⟩, rfl⟩
  · exact ⟨⟨familyOf "vataṇḍa" .angirasa, add "vataṇḍa" .«aṇ»⟩, rfl⟩

/-- Loss is queried on an actual proposal, including its attachment
site. The result is the surviving base and list of affixes at this
site. Subsequent feminine ṅīn is independent. -/
abbrev Loss := Query Ask (String × List Affix)

def removeYanj (q : Loss) :=
  let f := q.input.input
  let c : B068.Context := {line := .«āṅgirasa», feminine := f.feminine}
  vatanda q.input && f.clan == .angirasa && f.feminine &&
    q.input.answer == attach f .«yañ» &&
    q.answer == B068.realize f.stem c [.«yañ»]

def lossReading (q : Loss) : Prop :=
  let f := q.input.input
  Eligible f ∧ Gotra f ∧ f.stem = "vataṇḍa" ∧ f.clan = .angirasa ∧
  f.feminine = true ∧ q.input.answer = attach f .«yañ» ∧ q.answer = ("vataṇḍa",[])

-- coverage: 4.1.109 | exactFeminineLoss | Feminine Āṅgirasa gotra from Vataṇḍa drops the assigned yañ entirely.
-- reading: 4.1.109 | exactFeminineLoss | Kāśikā on luk in the immediately preceding qualified yañ branch, before the separate ṅīn. | Source and proposed marked affix, feminine sense, clan, genitive and grade analyses. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactFeminineLoss : RuleExact "4.1.109" removeYanj lossReading := by
  constructor
  · intro q
    by_cases h : q.input.input.stem = "vataṇḍa" <;>
      by_cases k : q.input.input.feminine = true <;>
      simp [removeYanj, exactVatanda.iff_spec, vatandaReading, h, k, lossReading,
        B068.realize, B068.adjustedBase, Offer, and_assoc]
    intro _ _ _ e _
    exact .inl (.inr e)
  · exact ⟨⟨⟨{familyOf "vataṇḍa" .angirasa with feminine := true},
        add "vataṇḍa" .«yañ»⟩, ("vataṇḍa",[])⟩, rfl⟩
  · exact ⟨⟨⟨{familyOf "vataṇḍa" .other with feminine := true},
        add "vataṇḍa" .«yañ»⟩, ("vataṇḍa",[])⟩, rfl⟩

def bharga (q : Ask) :=
  onClan q (paired q.input ["bharga"] [.traigarta]) .«phañ»

def bhargaReading (q : Ask) : Prop :=
  Eligible q.input ∧ Gotra q.input ∧ q.input.stem = "bharga" ∧
    q.input.clan = .traigarta ∧ Offer q (attach q.input .«phañ»)

-- coverage: 4.1.111 | exactBharga | Bharga licenses phañ only in the Traigarta gotra reading.
-- reading: 4.1.111 | exactBharga | Kāśikā inherits phañ and the gotra restriction through the last rule before Śivādi. | Source name, history, genitive analysis, gotra reading and line of descent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactBharga : RuleExact "4.1.111" bharga bhargaReading := by
  constructor
  · intro q
    simp [bharga, clan_iff, paired, List.zip, bhargaReading, and_assoc]
  · exact ⟨⟨familyOf "bharga" .traigarta, add "bharga" .«phañ»⟩, rfl⟩
  · exact ⟨⟨familyOf "bharga" .other, add "bharga" .«phañ»⟩, rfl⟩

/-!
## Ordinary descent after the end of the gotra restriction

Here 4.1.113 and 4.1.120 are compared in the presence of the
two-vowel counterexception 4.1.121. Other lexical exceptions, such
as Kanyā, have their own proposals. The extra provisions on vaḍavā,
kruñcā and kokilā in the commentary to 4.1.120 are separate vārttikas.

The supplied vṛddha designation is grammatical. In particular the
relevant feature of an ordinary name is its *first* vowel under
1.1.73. The analysis need not be guessed from a final long ā. The
feminine suffix is also a fact of derivation, independent of the sex
of the referent or of the descendant.
-/

inductive LastFormation where
  | feminine (marker : String)
  | other (marker : String)
  | basic
  deriving DecidableEq

structure Name where
  family : Family
  designation : Option B069.Referent
  vrddha : Bool
  ending : LastFormation

abbrev NameQuery := Query Name Proposal

def feminineBase : LastFormation → Bool
  | .feminine _ => true
  | _ => false

def specialName (n : Name) : Bool :=
  (n.designation.toList.any fun r => r != .other) && !n.vrddha &&
    !(feminineBase n.ending && B069.vowels n.family.stem.toList == 2)

def FeminineBase (n : Name) : Prop := ∃ a, n.ending = .feminine a

def NameCondition (n : Name) : Prop :=
  (n.designation = some .river ∨ n.designation = some .woman) ∧
    n.vrddha = false ∧ (FeminineBase n → B069.vowels n.family.stem.toList ≠ 2)

theorem feminine_iff (n : Name) : feminineBase n.ending = true ↔ FeminineBase n := by
  cases h : n.ending <;> simp [feminineBase, FeminineBase, h]

theorem specialName_iff (n : Name) : specialName n = true ↔ NameCondition n := by
  have r : (n.designation.toList.any fun x => x != .other) = true ↔
      n.designation = some .river ∨ n.designation = some .woman := by
    cases n.designation with
    | none => decide
    | some x => cases x <;> decide
  simp only [specialName, Bool.and_eq_true, Bool.not_eq_true', NameCondition, r]
  simp only [← Bool.not_eq_true, Bool.and_eq_true, feminine_iff, beq_iff_eq]
  simp [and_assoc]

def nameStep (q : NameQuery) :=
  award ⟨q.input.family,q.answer⟩ (specialName q.input) [attach q.input.family .«aṇ»]

def nameReading (q : NameQuery) : Prop :=
  Eligible q.input.family ∧ NameCondition q.input ∧
    Offer ⟨q.input.family,q.answer⟩ (attach q.input.family .«aṇ»)

-- coverage: 4.1.113 | exactName | A non-vṛddha proper name of a river or human woman receives aṇ, subject to the two-vowel feminine counterexception.
-- reading: 4.1.113 | exactName | Kāśikā on the naming and referent conditions, with the explicit priority reversal of 4.1.121 in this comparison. | The lexical analysis supplies a proper designation or none, grammatical vṛddha and the last formation independently of the descent request. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactName : RuleExact "4.1.113" nameStep nameReading := by
  constructor
  · intro q
    simp [nameStep, award_one, specialName_iff, nameReading]
  · exact ⟨⟨⟨sample "yamunā",some .river,false,.feminine "ṭāp"⟩, add "yamunā" .«aṇ»⟩, rfl⟩
  · exact ⟨⟨⟨sample "dattā",some .woman,false,.feminine "ṭāp"⟩, add "dattā" .«aṇ»⟩, rfl⟩

/-- These are classes of the *source*, not clan conditions on the
descendant. The test is for the aṇ award over iñ before later rules
such as 4.1.122 after Atri or the later sena provisions. -/
inductive Population where
  | andhaka | vrsni | kuru | other
  deriving DecidableEq

structure Origin where
  family : Family
  sage : Bool
  group : Population

abbrev OriginQuery := Query Origin Proposal

def privileged (x : Origin) := x.sage || x.group != .other

def SageOrClan (x : Origin) : Prop :=
  x.sage = true ∨ x.group = .andhaka ∨ x.group = .vrsni ∨ x.group = .kuru

theorem privileged_iff (x : Origin) : privileged x = true ↔ SageOrClan x := by
  cases h : x.group <;> simp [privileged, SageOrClan, h]

def originStep (q : OriginQuery) :=
  award ⟨q.input.family,q.answer⟩ (privileged q.input) [attach q.input.family .«aṇ»]

def originReading (q : OriginQuery) : Prop :=
  Eligible q.input.family ∧ SageOrClan q.input ∧
    Offer ⟨q.input.family,q.answer⟩ (attach q.input.family .«aṇ»)

-- coverage: 4.1.114 | exactOrigin | A sage or a source in the Andhaka, Vṛṣṇi or Kuru line receives an aṇ proposal in descent, overriding ordinary iñ.
-- reading: 4.1.114 | exactOrigin | Kāśikā's lineage interpretation, at the aṇ award before the later ḍhak and other exceptions. | Supplied sage and lineage analysis of the source, history and intended genitive relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactOrigin : RuleExact "4.1.114" originStep originReading := by
  constructor
  · intro q
    simp [originStep, award_one, privileged_iff, originReading]
  · exact ⟨⟨⟨sample "nakula",false,.kuru⟩, add "nakula" .«aṇ»⟩, rfl⟩
  · exact ⟨⟨⟨sample "vasudeva",false,.vrsni⟩, add "vasudeva" .«iñ»⟩, rfl⟩

/-- Combine the preceding competition with 4.1.95. This compares
only these two allocations. Other exceptions remain external. -/
def compareOrigin (q : OriginQuery) :=
  if privileged q.input then originStep q else shortA ⟨q.input.family,q.answer⟩

theorem shortSurvival (x : Origin) :
    compareOrigin ⟨x,attach x.family .«iñ»⟩ = true ↔
      Eligible x.family ∧ (∃ l, x.family.stem.toList = l ++ ['a']) ∧ ¬ SageOrClan x := by
  cases h : privileged x <;>
    simp [compareOrigin, exactOrigin.iff_spec, exactShortA.iff_spec, originReading,
      shortReading, Offer, attach, ← privileged_iff, h]

/-!
For 4.1.115 the first member retains its lexical identity in the
analysis. A numeral includes its stem at the compound junction, e.g.
ṣaṇ. The last member is independently interpreted. A masculine
measurer of grain, even if called mātṛ, is outside the mother sense.
The final sound replaced is ṛ. The u substitute is followed by r
under 1.1.51 before subsequent morphology.
-/
inductive First where
  | numeral (text : String)
  | other (text : String)
  deriving DecidableEq

def First.form : First → String
  | .numeral s | .other s => s

structure Compound where
  parent : Family
  first : First
  last : String
  mother : Bool

def firstOK : First → Bool
  | .numeral _ => true
  | .other s => ["sam","bhadra"].contains s

def replaceR (s : String) := String.mk (s.toList.dropLast ++ ['u','r'])

def maternal (q : Query Compound Proposal) :=
  let c := q.input
  let f := c.parent
  award ⟨f,q.answer⟩ (c.mother && c.last == "mātṛ" &&
      f.stem == c.first.form ++ c.last && firstOK c.first)
    [.attach f.source (replaceR f.stem) (.known .«aṇ»)]

def maternalReading (q : Query Compound Proposal) : Prop :=
  let c := q.input
  let f := c.parent
  Eligible f ∧ c.mother = true ∧ c.last = "mātṛ" ∧ f.stem = c.first.form ++ "mātṛ" ∧
    ((∃ s, c.first = .numeral s) ∨ c.first = .other "sam" ∨ c.first = .other "bhadra") ∧
    Offer ⟨f,q.answer⟩ (.attach f.source (c.first.form ++ "mātur") (.known .«aṇ»))

theorem replaceR_matr (s : String) : replaceR (s ++ "mātṛ") = s ++ "mātur" := by
  apply String.ext
  simp [replaceR]

-- coverage: 4.1.115 | exactMother | A numeral, sam or bhadra preceding maternal mātṛ requires the final u substitution with r and the suffix aṇ.
-- reading: 4.1.115 | exactMother | Kāśikā on the meaning of mother, computing the replacement together with 1.1.51. | Segmentation before ordinary phonology, first-member numeral status, sense of the final member and genitive relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactMother : RuleExact "4.1.115" maternal maternalReading := by
  constructor
  · intro q
    have first : firstOK q.input.first = true ↔
        (∃ s, q.input.first = .numeral s) ∨ q.input.first = .other "sam" ∨
          q.input.first = .other "bhadra" := by
      cases q.input.first <;> simp [firstOK]
    simp only [maternal, award_one, Bool.and_eq_true, beq_iff_eq, first, and_assoc,
      maternalReading]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h => ?_
    rw [h]
    exact and_congr_right fun e => by rw [e, replaceR_matr]
  · exact ⟨⟨⟨sample "dvimātṛ",.numeral "dvi","mātṛ",true⟩, add "dvimātur" .«aṇ»⟩, rfl⟩
  · exact ⟨⟨⟨sample "sumātṛ",.other "su","mātṛ",true⟩, add "sumātur" .«aṇ»⟩, rfl⟩

def maiden (q : Ask) :=
  let f := q.input
  award q (f.stem == "kanyā") [.attach f.source "kanīna" (.known .«aṇ»)]

def maidenReading (q : Ask) : Prop :=
  Eligible q.input ∧ q.input.stem = "kanyā" ∧
    Offer q (.attach q.input.source "kanīna" (.known .«aṇ»))

-- coverage: 4.1.116 | exactMaiden | Kanyā changes as a whole to kanīna in conjunction with aṇ, excluding unaltered kanyā and the ordinary ḍhak.
-- reading: 4.1.116 | exactMaiden | Kāśikā on simultaneous replacement and affix award before initial vṛddhi. | Lexical identity, genitive analysis, prior layers and intended rank. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactMaiden : RuleExact "4.1.116" maiden maidenReading := by
  constructor
  · intro q
    simp [maiden, award_one, maidenReading]
  · exact ⟨⟨sample "kanyā", add "kanīna" .«aṇ»⟩, rfl⟩
  · exact ⟨⟨sample "kanyā", add "kanyā" .«aṇ»⟩, rfl⟩

/-- The Kāśikā explicitly accepts both recensions of the middle stem.
It does not carry the gotra restriction of the earlier part of the pāda. -/
def laterPairs (q : Ask) :=
  award q (paired q.input ["vikarṇa","śuṅga","śuṅgā","chagala"]
    [.vatsa,.bharadvaja,.bharadvaja,.atri]) [attach q.input .«aṇ»]

def pairReading (q : Ask) : Prop :=
  Eligible q.input ∧
    ((q.input.stem = "vikarṇa" ∧ q.input.clan = .vatsa) ∨
     ((q.input.stem = "śuṅga" ∨ q.input.stem = "śuṅgā") ∧ q.input.clan = .bharadvaja) ∨
     (q.input.stem = "chagala" ∧ q.input.clan = .atri)) ∧
    Offer q (attach q.input .«aṇ»)

-- coverage: 4.1.117 | exactLaterPairs | Aṇ pairs Vikarṇa with Vatsa, Śuṅga or Śuṅgā with Bharadvāja, and Chagala with Atri.
-- reading: 4.1.117 | exactLaterPairs | Kāśikā on ordered assignment and both transmitted forms of the second stem. | Descent analysis, source lexeme and the particular lineage conveyed by the derivative. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactLaterPairs : RuleExact "4.1.117" laterPairs pairReading := by
  constructor
  · intro q
    simp [laterPairs, award_one, paired, List.zip, pairReading, or_and_right, or_assoc]
  · exact ⟨⟨{sample "śuṅgā" with clan := .bharadvaja}, add "śuṅgā" .«aṇ»⟩, rfl⟩
  · exact ⟨⟨{sample "chagala" with clan := .vatsa}, add "chagala" .«aṇ»⟩, rfl⟩

/-!
The next two cases use the affix plans of B069, which are complete
for these two particular names. Only unedited attachment is needed
in these plans.
-/
def fromPlan (f : Family) (p : B069.Plan) : Option Proposal :=
  match p.edit, p.affix with
  | .ordinary, .aN => some (attach f .«aṇ»)
  | .ordinary, .iNj => some (attach f .«iñ»)
  | .ordinary, .dhak => some (attach f .«ḍhak»)
  | _, _ => none

def pila (q : Ask) :=
  let ps := B069.femininePlans "pīlā" .woman true
  award q (q.input.stem == "pīlā") (ps.filterMap (fromPlan q.input))

def pilaReading (q : Ask) : Prop :=
  Eligible q.input ∧ q.input.stem = "pīlā" ∧ Options q .«aṇ» .«ḍhak»

-- coverage: 4.1.118 | exactPila | For Pīlā aṇ is optional alongside ḍhak.
-- reading: 4.1.118 | exactPila | Kāśikā on the optional return of aṇ after the two-vowel counterexception to 4.1.113. | The lexical citation of Pīlā, prior descent analysis and genitive link. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactPila : RuleExact "4.1.118" pila pilaReading := by
  constructor
  · intro q
    have forms : B069.femininePlans "pīlā" .woman true =
        [B069.plain .aN, B069.plain .dhak] := rfl
    simp [pila, forms, fromPlan, B069.plain, award_two, pilaReading]
  · exact ⟨⟨sample "pīlā", add "pīlā" .«aṇ»⟩, rfl⟩
  · exact ⟨⟨sample "pīlā", add "pīlā" .«iñ»⟩, rfl⟩

def manduka (q : Ask) :=
  let ps := B069.namePlans "maṇḍūka" false
  award q (q.input.stem == "maṇḍūka") (ps.filterMap (fromPlan q.input))

def mandukaReading (q : Ask) : Prop :=
  Eligible q.input ∧ q.input.stem = "maṇḍūka" ∧
    (Options q .«ḍhak» .«aṇ» ∨ q.answer = attach q.input .«iñ»)

-- coverage: 4.1.119 | exactManduka | For Maṇḍūka all three suffixes ḍhak, aṇ and the regular iñ remain available.
-- reading: 4.1.119 | exactManduka | Kāśikā on the conjunction and inherited vā producing three alternatives, with no special restriction to gotra. | Source lexeme, genitive relation, rank and prior layers. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactManduka : RuleExact "4.1.119" manduka mandukaReading := by
  constructor
  · intro q
    have forms : B069.namePlans "maṇḍūka" false =
        [B069.plain .dhak, B069.plain .aN, B069.plain .iNj] := rfl
    simp [manduka, forms, fromPlan, B069.plain, award, start_iff, mandukaReading, Options,
      or_assoc, and_assoc]
  · exact ⟨⟨sample "maṇḍūka", add "maṇḍūka" .«iñ»⟩, rfl⟩
  · exact ⟨⟨sample "maṇḍūka", add "maṇḍūka" .«yañ»⟩, rfl⟩

def marked (q : NameQuery) :=
  award ⟨q.input.family,q.answer⟩ (feminineBase q.input.ending && !specialName q.input)
    [attach q.input.family .«ḍhak»]

def markedReading (q : NameQuery) : Prop :=
  Eligible q.input.family ∧ FeminineBase q.input ∧
    (NameCondition q.input → False) ∧ Offer ⟨q.input.family,q.answer⟩ (attach q.input.family .«ḍhak»)

-- coverage: 4.1.120 | exactMarked | A feminine-suffix base licenses the ordinary ḍhak branch, subject in the name comparison to 4.1.113 and 4.1.121.
-- reading: 4.1.120 | exactMarked | Kāśikā on the morphological feminine class. Independent lexical rules and supplementary vārttikas are outside this default comparison. | Last suffix origin, grammatical vṛddha, naming status, stem and genitive descent analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactMarked : RuleExact "4.1.120" marked markedReading := by
  constructor
  · intro q
    simp [marked, award_one, markedReading, ← specialName_iff, feminine_iff, and_assoc]
  · exact ⟨⟨⟨sample "suparṇā",none,false,.feminine "ṭāp"⟩, add "suparṇā" .«ḍhak»⟩, rfl⟩
  · exact ⟨⟨⟨sample "iḍabiḍ",none,false,.basic⟩, add "iḍabiḍ" .«ḍhak»⟩, rfl⟩

theorem nameCompetition (x : Name) (h : Eligible x.family) (m : FeminineBase x) :
    nameStep ⟨x,attach x.family .«aṇ»⟩ = true ↔
    marked ⟨x,attach x.family .«ḍhak»⟩ = false := by
  rw [← Bool.not_eq_true, exactName.iff_spec, exactMarked.iff_spec]
  simp [nameReading, markedReading, Offer, h, m]

theorem alternatives :
    optionalPhak ⟨sample "jīvanta" .gotra, add "jīvanta" .phak⟩ = true ∧
    optionalPhak ⟨sample "jīvanta" .gotra, add "jīvanta" .«iñ»⟩ = true ∧
    pila ⟨sample "pīlā", add "pīlā" .«ḍhak»⟩ = true ∧
    manduka ⟨sample "maṇḍūka", add "maṇḍūka" .«aṇ»⟩ = true ∧
    manduka ⟨sample "maṇḍūka", add "maṇḍūka" .«ḍhak»⟩ = true ∧
    manduka ⟨sample "maṇḍūka", .defer [1,2]⟩ = true := by
  decide

/-!
## An intended later formation

The locative aci is read as the intended environment, before the
new suffix is assigned. A later formation can therefore depend on
the result of the operation without circularity. The rule number
is that of the meaning under consideration, as in the 4.1.83
heading, encoded by chapter, pāda and three digits. The anticipated
initial is supplied after relevant substitutions. Sound uses the
Śivasūtra representatives, e.g. i for both i and ī.

The last layer is recorded independently of requests for its luk.
A pending request for gotra loss comes from the earlier loss rules
such as 2.4.63. We certify the countermanding event, leaving the
supplementary number-based vārttikas to their own rules.
-/
structure Next where
  meaningRule : Nat
  onset : Option Sound
  earlier : List Layer
  last : Layer
  pendingLuk : Bool := false

abbrev After := Query Next (List Layer)

def contact (n : Next) :=
  n.onset.any (B067.vowelContact n.meaningRule)

def Ahead (n : Next) : Prop :=
  41083 < n.meaningRule ∧ n.meaningRule < 44002 ∧
    ∃ initial, n.onset = some initial ∧ initial ∈ [Sound.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au]

theorem contact_iff (n : Next) : contact n = true ↔ Ahead n := by
  have vowels : decode .a 4 = [Sound.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au] := rfl
  cases h : n.onset <;> simp [contact, Ahead, h, B067.contact_iff, vowels, and_assoc]

def retained (n : Next) := n.last :: n.earlier

def protect (q : After) :=
  let n := q.input
  contact n && n.pendingLuk && n.last.grade == .gotra && q.answer == retained n

def protectedReading (q : After) : Prop :=
  Ahead q.input ∧ q.input.last.grade = .gotra ∧ q.input.pendingLuk = true ∧
    q.answer = q.input.last :: q.input.earlier

-- coverage: 4.1.89 | exactProtect | Before an intended vowel-initial prāgdīvyatīya formation the whole gotra layer survives a pending luk.
-- reading: 4.1.89 | exactProtect | Kāśikā on preventing the earlier gotra luk, with aci as the domain of intention as explained by Nyāsa. | Supplied prior layer, request for its loss, arbitrary earlier layers, intended meaning citation and onset. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactProtect : RuleExact "4.1.89" protect protectedReading := by
  constructor
  · intro q
    simp [protect, contact_iff, retained, protectedReading, and_assoc, and_left_comm, and_comm]
  · exact ⟨⟨⟨43120,some .i,[],⟨.gotra,.known .«yañ»⟩,true⟩,
       [⟨.gotra,.known .«yañ»⟩]⟩, rfl⟩
  · exact ⟨⟨⟨51005,some .i,[],⟨.gotra,.known .«yañ»⟩,true⟩,
       [⟨.gotra,.known .«yañ»⟩]⟩, rfl⟩

def youngLoss (optional : Bool) (q : After) :=
  let n := q.input
  let alts := [Mark.known .phak,.known .«phiñ»].contains n.last.mark
  contact n && n.last.grade == .young && (!optional || alts) &&
    (if optional then [n.earlier,retained n] else [n.earlier]).contains q.answer

def youthReading (q : After) : Prop :=
  Ahead q.input ∧ q.input.last.grade = .young ∧ q.answer = q.input.earlier

-- coverage: 4.1.90 | exactYoungLoss | A contemplated vowel-initial prāgdīvyatīya affix triggers deletion of a yuvan layer, preserving all earlier layers.
-- reading: 4.1.90 | exactYoungLoss | Kāśikā before the option of 4.1.91. The next suffix is chosen afresh after removal. | Actual previous affix with its purpose, earlier history, intended meaning citation and initial sound. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactYoungLoss : RuleExact "4.1.90" (youngLoss false) youthReading := by
  constructor
  · intro q
    simp [youngLoss, contact_iff, youthReading, and_assoc]
  · exact ⟨⟨⟨43120,some .a,[⟨.gotra,.known .«iñ»⟩],⟨.young,.other "ṇa"⟩,false⟩,
      [⟨.gotra,.known .«iñ»⟩]⟩, rfl⟩
  · exact ⟨⟨⟨43120,some .a,[⟨.gotra,.known .«iñ»⟩],⟨.young,.other "ṇa"⟩,false⟩,
      []⟩, rfl⟩

def optionalReading (q : After) : Prop :=
  Ahead q.input ∧ q.input.last.grade = .young ∧
    (q.input.last.mark = .known .phak ∨ q.input.last.mark = .known .«phiñ») ∧
    (q.answer = q.input.earlier ∨ q.answer = q.input.last :: q.input.earlier)

-- coverage: 4.1.91 | exactOptionalLoss | A yuvan phak or phiñ under the vowel condition permits both elision and retention.
-- reading: 4.1.91 | exactOptionalLoss | Kāśikā takes anyatarasyām to relax the preceding mandatory loss for these two marked affixes. | Actual prior history, purpose of the last affix, prospective meaning rule and onset. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactOptionalLoss : RuleExact "4.1.91" (youngLoss true) optionalReading := by
  constructor
  · intro q
    simp [youngLoss, contact_iff, optionalReading, retained, and_assoc]
  · exact ⟨⟨⟨43120,some .i,[⟨.gotra,.known .«yañ»⟩],⟨.young,.known .phak⟩,false⟩,
      [⟨.young,.known .phak⟩,⟨.gotra,.known .«yañ»⟩]⟩, rfl⟩
  · exact ⟨⟨⟨43120,some .i,[],⟨.gotra,.known .phak⟩,false⟩, []⟩, rfl⟩

/-!
## Earlier selections common to several meanings

The intended meaning and case interpretation are supplied by a rule
of the semantic section. We retain the first-role and connection tests
independently of the lexical suffix class. A simple citation denotes a
base taken as one unit. A compound is represented by its first part
and final member before sandhi. A suffix query concerns the derivative
branch after accepting the general option of 4.1.82. Separate supplementary
vārttikas under 4.1.85, e.g. on Yama, have their own lexical scope.
-/
structure Common where
  base : B067.Base
  meaningRule : Nat
  occurrence : Nat := 1
  argumentOrder : List Nat := [1,2]
  links : List (Nat × Nat) := [(1,2)]
  head : Nat := 2

abbrev Selection := Query Common (Nat × B067.Affix)

def linked (x : Common) :=
  x.argumentOrder.head? == some x.occurrence && x.argumentOrder.tail.contains x.head &&
    x.links.contains (x.occurrence,x.head) && x.occurrence != x.head

def Linked (x : Common) : Prop :=
  (∃ xs, x.argumentOrder = x.occurrence :: xs ∧ x.head ∈ xs) ∧
    (x.occurrence,x.head) ∈ x.links ∧ x.occurrence ≠ x.head

theorem linked_iff (x : Common) : linked x = true ↔ Linked x := by
  cases h : x.argumentOrder <;> simp [linked, Linked, h, and_assoc]

def early (q : Selection) (b : Bool) (a : B067.Affix) :=
  linked q.input && B067.beforeDiv q.input.meaningRule && b &&
    q.answer == (q.input.occurrence,a)

def BeforeDiv (x : Common) : Prop :=
  Linked x ∧ 41083 < x.meaningRule ∧ x.meaningRule < 44002

theorem early_iff (q : Selection) (b : Bool) (a : B067.Affix) :
    early q b a = true ↔ BeforeDiv q.input ∧ b = true ∧ q.answer = (q.input.occurrence,a) := by
  simp [early, linked_iff, B067.beforeDiv, BeforeDiv, and_assoc]

def asvapati (q : Selection) :=
  early q ((B067.asvapatiFirst.map (fun w => B067.Base.compound w "pati")).contains q.input.base) .aN

def asvaReading (q : Selection) : Prop :=
  BeforeDiv q.input ∧
  (∃ x, x ∈ B067.asvapatiFirst ∧ q.input.base = .compound x "pati") ∧
  q.answer = (q.input.occurrence,.aN)

-- coverage: 4.1.84 | exactAsvapati | The thirteen listed pati compounds receive aṇ in the prāgdīvyatīya domain as an exception to ṇya.
-- reading: 4.1.84 | exactAsvapati | Kāśikā list from Aśvapati to Kṣetrapati and the stated priority over 4.1.85. | Given the grammatical case and meaning analysis, its citation, source segmentation and dependency on the derivative branch. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactAsvapati : RuleExact "4.1.84" asvapati asvaReading := by
  constructor
  · intro q
    simp only [asvapati, early_iff, asvaReading, List.contains_iff, List.mem_map]
    exact and_congr_right fun _ => and_congr_left fun _ =>
      exists_congr fun _ => and_congr_right fun _ => eq_comm
  · exact ⟨⟨{base := .compound "kṣetra" "pati", meaningRule := 41092}, (1,.aN)⟩, rfl⟩
  · exact ⟨⟨{base := .compound "prajā" "pati", meaningRule := 41092}, (1,.aN)⟩, rfl⟩

def residualPati (q : Selection) :=
  early q (match q.input.base with
    | .simple w => B067.ditiGroup.contains w
    | .compound x y => y == "pati" && !B067.asvapatiFirst.contains x) .Nya

def ditiReading (q : Selection) : Prop :=
  BeforeDiv q.input ∧
    (q.input.base = .simple "diti" ∨ q.input.base = .simple "aditi" ∨
     q.input.base = .simple "āditya" ∨
     ∃ x, q.input.base = .compound x "pati" ∧ x ∉ B067.asvapatiFirst) ∧
    q.answer = (q.input.occurrence,.Nya)

-- coverage: 4.1.85 | exactDiti | Diti, Aditi, Āditya and compounds with final member pati outside Aśvapatyādi license ṇya before dīvyati.
-- reading: 4.1.85 | exactDiti | Kāśikā with the earlier Aśvapatyādi exception. Supplementary vārttikas are separate prescriptions. | Source lexeme and segmentation, semantic case analysis, dependency and citation on choosing a derivative. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactDiti : RuleExact "4.1.85" residualPati ditiReading := by
  constructor
  · intro q
    cases h : q.input.base <;>
      simp [residualPati, early_iff, ditiReading, h, B067.ditiGroup, and_assoc]
  · exact ⟨⟨{base := .simple "diti", meaningRule := 41092}, (1,.Nya)⟩, rfl⟩
  · exact ⟨⟨{base := .compound "aśva" "pati", meaningRule := 41092}, (1,.Nya)⟩, rfl⟩

def wider (q : Selection) :=
  linked q.input && B067.beforeField q.input.meaningRule &&
    ([(B067.Base.simple "strī",B067.Affix.naNj),(.simple "puṃs",.snaNj)]).contains
      (q.input.base,q.answer.2) && q.answer.1 == q.input.occurrence

def widerReading (q : Selection) : Prop :=
  let x := q.input
  Linked x ∧ 41087 < x.meaningRule ∧ x.meaningRule < 52001 ∧
    (x.meaningRule < 51115 ∨ 51118 < x.meaningRule) ∧
    ((x.base = .simple "strī" ∧ q.answer = (x.occurrence,.naNj)) ∨
     (x.base = .simple "puṃs" ∧ q.answer = (x.occurrence,.snaNj)))

-- coverage: 4.1.87 | exactWider | Strī and puṃs take nañ and snañ respectively up to the field rule 5.2.1, excluding the vati senses.
-- reading: 4.1.87 | exactWider | Kāśikā extends the heading across dīvyati and excludes the vati context 5.1.115–118 by the indication of 6.3.34. | Lexical base, citation of an actual meaning and corresponding grammatical case, support and first role after choosing the derivative. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactWider : RuleExact "4.1.87" wider widerReading := by
  constructor
  · rintro ⟨x,i,a⟩
    have bound : ¬ (51115 ≤ x.meaningRule ∧ x.meaningRule ≤ 51118) ↔
        x.meaningRule < 51115 ∨ 51118 < x.meaningRule := by omega
    simp only [wider, B067.beforeField, Bool.and_eq_true, decide_eq_true_eq, bound,
      linked_iff, widerReading, List.contains_iff, List.mem_cons, List.not_mem_nil,
      Prod.mk.injEq, beq_iff_eq, and_assoc]
    by_cases h : i = x.occurrence <;> simp [h]
  · exact ⟨⟨{base := .simple "puṃs",meaningRule := 51005}, (1,.snaNj)⟩, rfl⟩
  · exact ⟨⟨{base := .simple "strī",meaningRule := 51115}, (1,.naNj)⟩, rfl⟩

end Panini.Certified.FamilyNames
