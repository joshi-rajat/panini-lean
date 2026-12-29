import Panini.RuleExact
import Panini.Batch.B134
import Panini.Batch.B135

/-!
# Primary accent of the first member

Local readings of Vāmana's Kāśikā, Puṣpā edition
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/

A query gives one analysed compound, its first member's original
accent over the vowel slots, the number of remaining vowel slots,
and the proposed **whole** primary contour. A high or independently
falling vowel is marked. Low vowels carry no mark. This representation
precedes inter-member coalescence, gliding and dependent pitches. It
also allows a wholly low first member, for which the commentary at
6.2.1 explicitly denies a preservation event. In that case e.g.
sama-bhāga takes ordinary compound accent independently.

The operative unit is one named ground for a change to the ordinary
compound accent (6.1.223). A general prescription gives its own
proposal even when a later rule can replace it. A local prohibition
or option against preservation states its result against the ordinary
final accent. Determining priority across unrelated grounds would
require a further pass. Lexemes are unaccented IAST keys at the
analysis in question, before external sandhi. The accent-bearing
slots are supplied separately since inflection, stem replacements and
the keys for lexical identity need not have the same vowel count.
-/

namespace Panini.Certified.FirstAccent

open Batch.B134 (Pitch Gender)

abbrev Contour := List (Option Pitch)
abbrev high : Option Pitch := some .udatta
abbrev falling : Option Pitch := some .svarita

inductive Plan where
  | retain | revert | vary | initial | initialOrRetain
  deriving DecidableEq

/-- The five lists describe all readings of a successful operation. -/
def accents (p : Plan) (x : Contour) (n : Nat) : List Contour :=
  let normal := x ++ List.replicate n none
  let rest := List.replicate (x.length + n - 1) none
  match p with
  | .retain => [normal]
  | .revert => [rest ++ [high]]
  | .vary => [normal, rest ++ [high]]
  | .initial => [high :: rest]
  | .initialOrRetain => [high :: rest, normal]

def Low (ys : Contour) (n : Nat) :=
  ys.length = n ∧ ∀ a ∈ ys, a = none

def Preserved (x : Contour) (n : Nat) (z : Contour) :=
  ∃ ys, Low ys n ∧ z = x ++ ys

def AtEnd (x : Contour) (n : Nat) (z : Contour) :=
  ∃ ys, Low ys (x.length + n - 1) ∧ z = ys ++ [high]

def AtStart (x : Contour) (n : Nat) (z : Contour) :=
  ∃ ys, Low ys (x.length + n - 1) ∧ z = high :: ys

theorem low_iff (ys : Contour) (n : Nat) :
    Low ys n ↔ ys = List.replicate n none := List.eq_replicate_iff.symm

def Realizes (x : Contour) (n : Nat) (z : Contour) : Plan → Prop
  | .retain => Preserved x n z
  | .revert => AtEnd x n z
  | .vary => Preserved x n z ∨ AtEnd x n z
  | .initial => AtStart x n z
  | .initialOrRetain => AtStart x n z ∨ Preserved x n z

theorem accents_iff (x : Contour) (n : Nat) (z : Contour) (p : Plan) :
    z ∈ accents p x n ↔ Realizes x n z p := by
  cases p <;> simp [accents,Realizes,Preserved,AtEnd,AtStart,low_iff]

/-- A genuine last vowel of a following member distinguishes every
retention output from a final accent. -/
theorem distinct_sites (x : Contour) (n : Nat) (z : Contour) (hn : 0 < n)
    (h : Preserved x n z) : ¬ AtEnd x n z := by
  rintro ⟨ys,_,hz⟩
  obtain ⟨w,hw,rfl⟩ := h
  rw [(low_iff _ _).mp hw] at hz
  have e := congrArg List.reverse hz
  cases n with
  | zero => omega
  | succ k =>
    rw [List.reverse_append, List.reverse_replicate, List.replicate_succ] at e
    simp [high] at e

/-- Apposition and numeral formation are independent refinements of
tatpuruṣa, so a karmadhāraya can also have dvigu status. -/
inductive Kind where
  | dependent | apposition | numeral | numeralApposition
  | bahuvrihi | avyayibhava | dvandva | other
  deriving DecidableEq

inductive Case where
  | nominative | accusative | instrumental | dative | ablative | genitive | locative | none
  deriving DecidableEq

inductive Role where
  | equal | standard | colour | inheritance | impededActivity | destination
  | merchandise | property | action | time
  deriving DecidableEq

inductive Sense where
  | measure | pretext | windShelter | seasonal | className | resemblance
  | benefit | specialDelight | mastery | conjecture | formerly | proximity
  | excluding | materialProduct
  deriving DecidableEq

inductive Head where
  | colour | quality | guild | time | dayPart | nightPart
  deriving DecidableEq

/-- What the first word modifies, independently of its identity.
The second word can denote a substance through a property, leaving
both referents available for semantic analysis. -/
inductive Target where
  | property | bearer | other
  deriving DecidableEq

/-- Two named formations of 2.1.68 and 2.1.61 are distinguished
from generic formation under 2.1.57 and all remaining constructions. -/
inductive Formation where
  | krtyaTulya | sanMahat | other
  deriving DecidableEq

inductive Part where
  | substitute (key : String)
  | base (key : String)
  | other
  deriving DecidableEq

/-- The original last segment of the second member by vowel family.
Quantity, accent and nasality are independent of ik membership. -/
inductive Ending where
  | a | i | u | vocalicR | vocalicL | e | o | ai | au | consonant
  deriving DecidableEq

/-- Independent predicates may overlap. For example a destination
expressed by a locative contributes to both 2 and 13. Case is the
case in the analysis before any suppression of endings. Dvigu in the
second member is distinct from the status of the outer formation. -/
structure Compound where
  formation : Formation := .other
  first : String
  second : String
  kind : Kind := .dependent
  sourceCase : Case := .none
  gender : Gender := .masculine
  roles : List Role := []
  senses : List Sense := []
  heads : List Head := []
  modifies : Target := .other
  secondDvigu : Bool := false
  parts : List Part := []
  ending : Ending := .a
  nipata : Bool := false
  krtya : Bool := false

structure Query where
  c : Compound
  old : Contour
  remaining : Nat
  out : Contour

def propose (test : Compound → Bool) (p : Plan) (q : Query) :=
  if test q.c && q.old.any Option.isSome then accents p q.old q.remaining else []

def run (test : Compound → Bool) (p : Plan) (q : Query) :=
  (propose test p q).contains q.out

def Event (p : Plan) (q : Query) :=
  (∃ t : Pitch, some t ∈ q.old) ∧ Realizes q.old q.remaining q.out p

theorem run_iff (t : Compound → Bool) (p : Plan) (q : Query) :
    run t p q = true ↔ t q.c = true ∧ Event p q := by
  have avail : q.old.any Option.isSome = true ↔ ∃ a : Pitch, some a ∈ q.old := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨_|a, hm, he⟩
      · contradiction
      exact ⟨a,hm⟩
    · rintro ⟨a,ha⟩
      exact ⟨some a,ha,rfl⟩
  simp only [run,List.contains_iff_mem,propose,Event,← avail]
  cases h : t q.c <;> cases h' : q.old.any Option.isSome <;> simp [accents_iff]

private def saved (c : Compound) (old : Contour) (n : Nat) : Query :=
  ⟨c, old, n, old ++ List.replicate n none⟩

def tat (c : Compound) := [.dependent,.apposition,.numeral,.numeralApposition].contains c.kind

def Tat (c : Compound) :=
  c.kind = .dependent ∨ c.kind = .apposition ∨ c.kind = .numeral ∨ c.kind = .numeralApposition

theorem tat_iff (c : Compound) : tat c = true ↔ Tat c := by
  simp [tat,Tat]

/-! ## Bahuvrīhi and tatpuruṣa

At 2 the indeclinable branch has the vārttika's nañ, ku and nipāta
restriction. The kṛtya and tulya branch uses the particular compound
formation of 2.1.68. Compare the objection on paṇya-kambala in the
Kāśikā at 6.2.42 and the answer of the Nyāsa there
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.42.htm .
An ordinary adjective with a class name can contain a kṛtya
derivative without being an instance of this construction.
-/

def possessive (c : Compound) :=
  c.kind == .bahuvrihi

def Possessive (q : Query) :=
  q.c.kind = .bahuvrihi ∧ Event .retain q

-- coverage: 6.2.1 | exactPossessive | Keep the accented first member of a bahuvrīhi, preserving both pitch and position.
-- reading: 6.2.1 | exactPossessive | Kāśikā retains udātta and independent svarita. An entirely low first member gives no event. | First contour, remaining vowel count, proposed contour, compound class. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactPossessive : RuleExact "6.2.1" (run possessive .retain) Possessive := by
  refine ⟨?_, ⟨saved {first := "manuṣya", second := "nātha", kind := .bahuvrihi}
    [none,none,falling] 2, by decide⟩,
    ⟨saved {first := "sama", second := "bhāga", kind := .bahuvrihi}
     [none,none] 2, by decide⟩⟩
  intro q
  simp [run_iff,Possessive,possessive,and_assoc,or_assoc]

def firstClasses (c : Compound) :=
  tat c && ((c.formation == .krtyaTulya && (c.roles.contains .equal || c.krtya)) ||
    [.instrumental,.locative,.accusative].contains c.sourceCase ||
    c.roles.contains .standard || ["nañ","ku"].contains c.first || c.nipata)

def FirstClasses (q : Query) :=
  Tat q.c ∧ ((q.c.formation = .krtyaTulya ∧ (.equal ∈ q.c.roles ∨ q.c.krtya = true)) ∨
    q.c.sourceCase = .instrumental ∨ q.c.sourceCase = .locative ∨
    q.c.sourceCase = .accusative ∨ .standard ∈ q.c.roles ∨
    q.c.first = "nañ" ∨ q.c.first = "ku" ∨ q.c.nipata = true) ∧ Event .retain q

-- coverage: 6.2.2 | exactFirstClasses | Retain the qualifying first members in the seven categories of tatpuruṣa.
-- reading: 6.2.2 | exactFirstClasses | Kāśikā with the particular kṛtya and equality construction, the restricted indeclinables, three cases and a standard of comparison. | First contour, remaining vowel count, proposed contour, formation, compound kind, underlying case, equality and standard roles, lexical key, kṛtya and nipāta status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactFirstClasses : RuleExact "6.2.2" (run firstClasses .retain) FirstClasses := by
  refine ⟨?_, ⟨saved {first := "bhojya", second := "uṣṇa", kind := .apposition,
                       formation := .krtyaTulya, krtya := true} [none,falling] 2, by decide⟩,
    ⟨saved {first := "paṇya", second := "kambala", kind := .apposition,
                  krtya := true} [high,none] 3, by decide⟩⟩
  intro q
  simp [run_iff,FirstClasses,firstClasses,tat_iff,and_assoc,or_assoc]

def colours (c : Compound) :=
  tat c && c.roles.contains .colour && c.heads.contains .colour && c.second != "eta"

def Colours (q : Query) :=
  Tat q.c ∧ .colour ∈ q.c.roles ∧ .colour ∈ q.c.heads ∧ q.c.second ≠ "eta" ∧ Event .retain q

-- coverage: 6.2.3 | exactColours | Preserve the first colour before a second colour excluding eta.
-- reading: 6.2.3 | exactColours | Kāśikā limits the exclusion to the second colour word and treats the colour vocabulary as open. | First contour, remaining vowel count, proposed contour, tatpuruṣa family, colour denotation on both sides and identity of the second member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactColours : RuleExact "6.2.3" (run colours .retain) Colours := by
  refine ⟨?_, ⟨saved {first := "kṛṣṇa", second := "sāraṅga", kind := .apposition,
                       roles := [.colour], heads := [.colour]} [none,high] 3, by decide⟩,
    ⟨saved {first := "kṛṣṇa", second := "eta", kind := .apposition,
                  roles := [.colour], heads := [.colour]} [none,high] 2, by decide⟩⟩
  intro q
  simp [run_iff,Colours,colours,tat_iff,and_assoc,or_assoc]

def quantity (c : Compound) :=
  tat c && ["gādha","lavaṇa"].contains c.second && c.senses.contains .measure

def Quantity (q : Query) :=
  Tat q.c ∧ (q.c.second = "gādha" ∨ q.c.second = "lavaṇa") ∧ .measure ∈ q.c.senses ∧ Event .retain q

-- coverage: 6.2.4 | exactQuantity | Preserve the first member before gādha or lavaṇa in the measure reading.
-- reading: 6.2.4 | exactQuantity | Kāśikā takes pramāṇa as delimiting quantity generally, including the amount of salt for an animal. | First contour, remaining vowel count, proposed contour, tatpuruṣa family, second lexeme and measure sense. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactQuantity : RuleExact "6.2.4" (run quantity .retain) Quantity := by
  refine ⟨?_, ⟨saved {first := "go", second := "lavaṇa", senses := [.measure]} [high] 3, by decide⟩,
    ⟨saved {first := "parama", second := "lavaṇa"} [none,none,high] 3, by decide⟩⟩
  intro q
  simp [run_iff,Quantity,quantity,tat_iff,and_assoc,or_assoc]

def inheritance (c : Compound) :=
  tat c && c.second == "dāyāda" && c.roles.contains .inheritance

def Inheritance (q : Query) :=
  Tat q.c ∧ q.c.second = "dāyāda" ∧ .inheritance ∈ q.c.roles ∧ Event .retain q

-- coverage: 6.2.5 | exactInheritance | Keep the accent on the inheritance before dāyāda.
-- reading: 6.2.5 | exactInheritance | Kāśikā requires the inherited thing, which can include learning. | First contour, remaining vowel count, proposed contour, tatpuruṣa family, head and relation to the heir. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactInheritance : RuleExact "6.2.5" (run inheritance .retain) Inheritance := by
  refine ⟨?_, ⟨saved {first := "vidyā", second := "dāyāda", roles := [.inheritance]} [none,high] 3, by decide⟩,
    ⟨saved {first := "parama", second := "dāyāda"} [none,none,high] 3, by decide⟩⟩
  intro q
  simp [run_iff,Inheritance,inheritance,tat_iff,and_assoc,or_assoc]

def impediment (c : Compound) :=
  tat c && ["cira","kṛcchra"].contains c.second && c.roles.contains .impededActivity

def Impediment (q : Query) :=
  Tat q.c ∧ (q.c.second = "cira" ∨ q.c.second = "kṛcchra") ∧ .impededActivity ∈ q.c.roles ∧ Event .retain q

-- coverage: 6.2.6 | exactImpediment | Preserve the first member naming an impeded activity before cira or kṛcchra.
-- reading: 6.2.6 | exactImpediment | Kāśikā specifies an activity delayed or made difficult by lack of some condition. | First contour, remaining vowel count, proposed contour, tatpuruṣa family, head and activity sense of the first member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactImpediment : RuleExact "6.2.6" (run impediment .retain) Impediment := by
  refine ⟨?_, ⟨saved {first := "gamana", second := "cira", roles := [.impededActivity]} [high,none,none] 2, by decide⟩,
    ⟨saved {first := "mūtra", second := "kṛcchra"} [high,none] 2, by decide⟩⟩
  intro q
  simp [run_iff,Impediment,impediment,tat_iff,and_assoc,or_assoc]

def pretext (c : Compound) :=
  tat c && c.second == "pada" && c.senses.contains .pretext

def Pretext (q : Query) :=
  Tat q.c ∧ q.c.second = "pada" ∧ .pretext ∈ q.c.senses ∧ Event .retain q

-- coverage: 6.2.7 | exactPretext | Keep the first pitch before pada when the compound denotes a pretext.
-- reading: 6.2.7 | exactPretext | Kāśikā identifies apadeśa with vyāja. | First contour, remaining vowel count, proposed contour, tatpuruṣa family, head and sense of the compound. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactPretext : RuleExact "6.2.7" (run pretext .retain) Pretext := by
  refine ⟨?_, ⟨saved {first := "mūtra", second := "pada", senses := [.pretext]} [high,none] 2, by decide⟩,
    ⟨saved {first := "viṣṇu", second := "pada"} [high,none] 2, by decide⟩⟩
  intro q
  simp [run_iff,Pretext,pretext,tat_iff,and_assoc,or_assoc]

def windbreak (c : Compound) :=
  tat c && c.second == "nivāta" && c.senses.contains .windShelter

def Windbreak (q : Query) :=
  Tat q.c ∧ q.c.second = "nivāta" ∧ .windShelter ∈ q.c.senses ∧ Event .retain q

-- coverage: 6.2.8 | exactWindbreak | Preserve the first member before nivāta for protection against wind.
-- reading: 6.2.8 | exactWindbreak | Kāśikā excludes mere vicinity even with the same head. | First contour, remaining vowel count, proposed contour, tatpuruṣa family, head and wind protection sense. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactWindbreak : RuleExact "6.2.8" (run windbreak .retain) Windbreak := by
  refine ⟨?_, ⟨saved {first := "kuṭī", second := "nivāta", senses := [.windShelter]} [none,high] 3, by decide⟩,
    ⟨saved {first := "mātṛ", second := "nivāta", senses := [.proximity]} [none,high] 3, by decide⟩⟩
  intro q
  simp [run_iff,Windbreak,windbreak,tat_iff,and_assoc,or_assoc]

def fresh (c : Compound) :=
  tat c && c.second == "śārada" && !c.senses.contains .seasonal

def Fresh (q : Query) :=
  Tat q.c ∧ q.c.second = "śārada" ∧ .seasonal ∉ q.c.senses ∧ Event .retain q

-- coverage: 6.2.9 | exactFresh | Preserve the first member before nonseasonal śārada.
-- reading: 6.2.9 | exactFresh | Kāśikā distinguishes freshly obtained from arising in the season. The latter reading is excluded. | First contour, remaining vowel count, proposed contour, tatpuruṣa family, head and seasonal analysis of śārada. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactFresh : RuleExact "6.2.9" (run fresh .retain) Fresh := by
  refine ⟨?_, ⟨saved {first := "rajju", second := "śārada"} [high,none] 3, by decide⟩,
    ⟨saved {first := "parama", second := "śārada", senses := [.seasonal]} [none,none,high] 3, by decide⟩⟩
  intro q
  simp [run_iff,Fresh,fresh,tat_iff,and_assoc,or_assoc]

def className (c : Compound) :=
  tat c && ["adhvaryu","kaṣāya"].contains c.second && c.senses.contains .className

def ClassName (q : Query) :=
  Tat q.c ∧ (q.c.second = "adhvaryu" ∨ q.c.second = "kaṣāya") ∧ .className ∈ q.c.senses ∧ Event .retain q

-- coverage: 6.2.10 | exactClassName | Preserve the first member before adhvaryu or kaṣāya in a class designation.
-- reading: 6.2.10 | exactClassName | Kāśikā includes both appositional and genitive formations. | First contour, remaining vowel count, proposed contour, tatpuruṣa family, head and class denotation of the compound. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactClassName : RuleExact "6.2.10" (run className .retain) ClassName := by
  refine ⟨?_, ⟨saved {first := "kaṭha", second := "adhvaryu", kind := .apposition, senses := [.className]} [none,high] 3, by decide⟩,
    ⟨saved {first := "parama", second := "kaṣāya"} [none,none,high] 3, by decide⟩⟩
  intro q
  simp [run_iff,ClassName,className,tat_iff,and_assoc,or_assoc]

def similarity (c : Compound) :=
  tat c && ["sadṛśa","pratirūpa"].contains c.second && c.senses.contains .resemblance

def Similarity (q : Query) :=
  Tat q.c ∧ (q.c.second = "sadṛśa" ∨ q.c.second = "pratirūpa") ∧ .resemblance ∈ q.c.senses ∧ Event .retain q

-- coverage: 6.2.11 | exactSimilarity | Retain before sadṛśa or pratirūpa when the compound expresses resemblance.
-- reading: 6.2.11 | exactSimilarity | Kāśikā admits retained genitive endings and distinguishes mere commendation. | First contour, remaining vowel count, proposed contour, tatpuruṣa family, head, resemblance sense and actual slots including retained endings. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactSimilarity : RuleExact "6.2.11" (run similarity .retain) Similarity := by
  refine ⟨?_, ⟨saved {first := "dāsī", second := "sadṛśa", sourceCase := .genitive, senses := [.resemblance]} [none,high] 3, by decide⟩,
    ⟨saved {first := "parama", second := "sadṛśa"} [none,none,high] 3, by decide⟩⟩
  intro q
  simp [run_iff,Similarity,similarity,tat_iff,and_assoc,or_assoc]

def nestedMeasure (c : Compound) :=
  tat c && c.secondDvigu && c.senses.contains .measure

def NestedMeasure (q : Query) :=
  Tat q.c ∧ q.c.secondDvigu = true ∧ .measure ∈ q.c.senses ∧ Event .retain q

-- coverage: 6.2.12 | exactNestedMeasure | Preserve the first member in a measure compound with dvigu as its second member.
-- reading: 6.2.12 | exactNestedMeasure | Kāśikā places dvigu status on the following member. The measure sense concerns the whole. | First contour, remaining vowel count, proposed contour, tatpuruṣa family, structure of the second member and measure sense. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactNestedMeasure : RuleExact "6.2.12" (run nestedMeasure .retain) NestedMeasure := by
  refine ⟨?_, ⟨saved {first := "prācya", second := "saptaśama", secondDvigu := true, senses := [.measure]} [high,none] 4, by decide⟩,
    ⟨saved {first := "parama", second := "saptaśama", secondDvigu := true} [none,none,high] 4, by decide⟩⟩
  intro q
  simp [run_iff,NestedMeasure,nestedMeasure,tat_iff,and_assoc,or_assoc]

def trade (c : Compound) :=
  tat c && c.second == "vāṇija" &&
    (c.roles.contains .destination || c.roles.contains .merchandise)

def Trade (q : Query) :=
  Tat q.c ∧ q.c.second = "vāṇija" ∧
    (.destination ∈ q.c.roles ∨ .merchandise ∈ q.c.roles) ∧ Event .retain q

-- coverage: 6.2.13 | exactTrade | Retain the first member naming a merchant's destination or wares before vāṇija.
-- reading: 6.2.13 | exactTrade | Kāśikā permits either relationship to the trader. | First contour, remaining vowel count, proposed contour, tatpuruṣa family, head and role of the first member in the trade. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactTrade : RuleExact "6.2.13" (run trade .retain) Trade := by
  refine ⟨?_, ⟨saved {first := "madra", second := "vāṇija", sourceCase := .locative, roles := [.destination]} [none,high] 3, by decide⟩,
    ⟨saved {first := "parama", second := "vāṇija"} [none,none,high] 3, by decide⟩⟩
  intro q
  simp [run_iff,Trade,trade,tat_iff,and_assoc,or_assoc]

def neuter (c : Compound) :=
  tat c && ["mātra","upajñā","upakrama","chāyā"].contains c.second && c.gender == .neuter

def Neuter (q : Query) :=
  Tat q.c ∧ (q.c.second = "mātra" ∨ q.c.second = "upajñā" ∨
    q.c.second = "upakrama" ∨ q.c.second = "chāyā") ∧ q.c.gender = .neuter ∧ Event .retain q

-- coverage: 6.2.14 | exactNeuter | Keep the first pitch in neuters ending in mātra, upajñā, upakrama or chāyā.
-- reading: 6.2.14 | exactNeuter | Kāśikā takes the gender of the whole and the lexical head before its neuter adjustment. | First contour, remaining vowel count, proposed contour, tatpuruṣa family, head identity and compound gender. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactNeuter : RuleExact "6.2.14" (run neuter .retain) Neuter := by
  refine ⟨?_, ⟨saved {first := "iṣu", second := "chāyā", gender := .neuter} [high,none] 2, by decide⟩,
    ⟨saved {first := "kuḍya", second := "chāyā", gender := .feminine} [high,none] 2, by decide⟩⟩
  intro q
  simp [run_iff,Neuter,neuter,tat_iff,and_assoc,or_assoc]


def pleasureHead (c : Compound) := ["sukha","priya"].contains c.second

def benefit (c : Compound) :=
  tat c && pleasureHead c && c.senses.contains .benefit

def Benefit (q : Query) :=
  Tat q.c ∧ (q.c.second = "sukha" ∨ q.c.second = "priya") ∧ .benefit ∈ q.c.senses ∧ Event .retain q

-- coverage: 6.2.15 | exactBenefit | Retain before sukha or priya when a benefit is denoted.
-- reading: 6.2.15 | exactBenefit | Kāśikā takes hita as conducive to later pleasure. | First contour, remaining vowel count, proposed contour, tatpuruṣa family, head and intended beneficial effect. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactBenefit : RuleExact "6.2.15" (run benefit .retain) Benefit := by
  refine ⟨?_, ⟨saved {first := "gamana", second := "sukha", kind := .apposition, senses := [.benefit]} [high,none,none] 2, by decide⟩,
    ⟨saved {first := "parama", second := "sukha"} [none,none,high] 2, by decide⟩⟩
  intro q
  simp [run_iff,Benefit,benefit,tat_iff,pleasureHead,and_assoc,or_assoc]

def delight (c : Compound) :=
  tat c && pleasureHead c && c.senses.contains .specialDelight

def Delight (q : Query) :=
  Tat q.c ∧ (q.c.second = "sukha" ∨ q.c.second = "priya") ∧ .specialDelight ∈ q.c.senses ∧ Event .retain q

-- coverage: 6.2.16 | exactDelight | Retain before either of the same two words in the sense of exceptional delight.
-- reading: 6.2.16 | exactDelight | Kāśikā requires the heightened degree of prīti beyond ordinary pleasantness. | First contour, remaining vowel count, proposed contour, tatpuruṣa family, head and degree of pleasure. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactDelight : RuleExact "6.2.16" (run delight .retain) Delight := by
  refine ⟨?_, ⟨saved {first := "kanyā", second := "priya", senses := [.specialDelight]} [none,falling] 2, by decide⟩,
    ⟨saved {first := "rājan", second := "priya"} [high,none] 2, by decide⟩⟩
  intro q
  simp [run_iff,Delight,delight,tat_iff,pleasureHead,and_assoc,or_assoc]

def property (c : Compound) :=
  tat c && c.second == "svāmin" && c.roles.contains .property

def Property (q : Query) :=
  Tat q.c ∧ q.c.second = "svāmin" ∧ .property ∈ q.c.roles ∧ Event .retain q

-- coverage: 6.2.17 | exactProperty | Preserve the accent of what is owned before svāmin.
-- reading: 6.2.17 | exactProperty | Kāśikā interprets svam as the possession indicated by the first member. | First contour, remaining vowel count, proposed contour, tatpuruṣa family, head and ownership relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactProperty : RuleExact "6.2.17" (run property .retain) Property := by
  refine ⟨?_, ⟨saved {first := "aśva", second := "svāmin", roles := [.property]} [high,none] 2, by decide⟩,
    ⟨saved {first := "parama", second := "svāmin"} [none,none,high] 2, by decide⟩⟩
  intro q
  simp [run_iff,Property,property,tat_iff,and_assoc,or_assoc]


/-! ## Authority and its exceptions

The old accents of bhū, vāk, cit and didhiṣū are blocked in 19.
The citation keys follow the Kāśikā, including the long vowel of
didhiṣū confirmed in Nyāsa on 19
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.19.htm .
The three local decisions share the same authority test.
-/

def lord (c : Compound) :=
  tat c && c.second == "pati" && c.senses.contains .mastery

def Lord (q : Query) :=
  Tat q.c ∧ q.c.second = "pati" ∧ .mastery ∈ q.c.senses ∧ Event .retain q

-- coverage: 6.2.18 | exactLord | Preserve the first member before pati denoting authority.
-- reading: 6.2.18 | exactLord | Kāśikā excludes the mere husband interpretation. This general proposal precedes the restrictions of 19 and 20. | Compound kind and meaning, second lexeme, lexical first contour, remaining count and proposed contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactLord : RuleExact "6.2.18" (run lord .retain) Lord := by
  refine ⟨?_, ⟨saved {first := "gṛha", second := "pati", senses := [.mastery]} [none,high] 2, by decide⟩,
    ⟨saved {first := "vṛṣalī", second := "pati"} [none,none,high] 2, by decide⟩⟩
  intro q
  simp [run_iff,Lord,lord,tat_iff,and_assoc]

def lordBar (c : Compound) :=
  lord c && Batch.B135.barred.contains c.first

def LordBar (q : Query) :=
  Tat q.c ∧ q.c.second = "pati" ∧ .mastery ∈ q.c.senses ∧
    (q.c.first = "bhū" ∨ q.c.first = "vāk" ∨ q.c.first = "cit" ∨ q.c.first = "didhiṣū") ∧ Event .revert q

-- coverage: 6.2.19 | exactLordBar | Block retention for four first members before pati of authority and restore final udātta.
-- reading: 6.2.19 | exactLordBar | Kāśikā expressly restores ordinary compound accent here. | First contour, remaining vowel count, proposed contour, both lexical keys, compound kind and authority sense. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactLordBar : RuleExact "6.2.19" (run lordBar .revert) LordBar := by
  refine ⟨?_, ⟨⟨{first := "bhū", second := "pati", senses := [.mastery]}, [high], 2, [none,none,high]⟩, by decide⟩,
    ⟨saved {first := "bhū", second := "pati", senses := [.mastery]} [high] 2, by decide⟩⟩
  intro q
  simp [run_iff,LordBar,lordBar,lord,tat_iff,Batch.B135.barred,and_assoc,or_assoc]

def worldLord (c : Compound) :=
  lord c && c.first == "bhuvana"

def WorldLord (q : Query) :=
  Tat q.c ∧ q.c.second = "pati" ∧ .mastery ∈ q.c.senses ∧ q.c.first = "bhuvana" ∧ Event .vary q

-- coverage: 6.2.20 | exactWorldLord | Allow either the old accent or final udātta for bhuvana-pati of authority.
-- reading: 6.2.20 | exactWorldLord | Kāśikā gives both the retained initial and ordinary final accent. | First contour, remaining vowel count, proposed contour, both lexical keys, compound kind and authority sense. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactWorldLord : RuleExact "6.2.20" (run worldLord .vary) WorldLord := by
  refine ⟨?_, ⟨saved {first := "bhuvana", second := "pati", senses := [.mastery]} [high,none,none] 2, by decide⟩,
    ⟨saved {first := "bhuvana", second := "pati"} [high,none,none] 2, by decide⟩⟩
  intro q
  simp [run_iff,WorldLord,worldLord,lord,tat_iff,and_assoc,or_assoc]

example :
    propose worldLord .vary
      (saved {first := "bhuvana", second := "pati", senses := [.mastery]} [high,none,none] 2) =
    [[high,none,none,none,none], [none,none,none,none,high]] := by decide

/-! ## Other tatpuruṣa contexts -/

def supposition (c : Compound) :=
  tat c && ["āśaṅka","ābādha","nedīyas"].contains c.second &&
    c.senses.contains .conjecture

def Supposition (q : Query) :=
  Tat q.c ∧ (q.c.second = "āśaṅka" ∨ q.c.second = "ābādha" ∨
    q.c.second = "nedīyas") ∧ .conjecture ∈ q.c.senses ∧ Event .retain q

-- coverage: 6.2.21 | exactSupposition | Preserve the first member in a supposition with āśaṅka, ābādha or nedīyas.
-- reading: 6.2.21 | exactSupposition | Kāśikā interprets saṃbhāvana as assuming that something is so. | First contour, remaining vowel count, proposed contour, tatpuruṣa family, second lexeme and intended supposition. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactSupposition : RuleExact "6.2.21" (run supposition .retain) Supposition := by
  refine ⟨?_, ⟨saved {first := "gamana", second := "ābādha", senses := [.conjecture]} [high,none,none] 3, by decide⟩,
    ⟨saved {first := "parama", second := "nedīyas"} [none,none,high] 3, by decide⟩⟩
  intro q
  simp [run_iff,Supposition,supposition,tat_iff,and_assoc,or_assoc]

def former (c : Compound) :=
  tat c && c.second == "pūrva" && c.senses.contains .formerly

def Former (q : Query) :=
  Tat q.c ∧ q.c.second = "pūrva" ∧ .formerly ∈ q.c.senses ∧ Event .retain q

-- coverage: 6.2.22 | exactFormer | Preserve the first member with pūrva in the sense of having once been such.
-- reading: 6.2.22 | exactFormer | Kāśikā distinguishes a former state from ordinary priority. | First contour, remaining vowel count, proposed contour, tatpuruṣa family, second lexeme and former-state reading. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactFormer : RuleExact "6.2.22" (run former .retain) Former := by
  refine ⟨?_, ⟨saved {first := "āḍhya", second := "pūrva", senses := [.formerly]} [none,high] 2, by decide⟩,
    ⟨saved {first := "parama", second := "pūrva"} [none,none,high] 2, by decide⟩⟩
  intro q
  simp [run_iff,Former,former,tat_iff,and_assoc,or_assoc]

def near (c : Compound) :=
  tat c && ["savidha","sanīḍa","samaryāda","saveśa","sadeśa"].contains c.second &&
    c.senses.contains .proximity

def Near (q : Query) :=
  Tat q.c ∧ (q.c.second = "savidha" ∨ q.c.second = "sanīḍa" ∨
    q.c.second = "samaryāda" ∨ q.c.second = "saveśa" ∨
    q.c.second = "sadeśa") ∧ .proximity ∈ q.c.senses ∧ Event .retain q

-- coverage: 6.2.23 | exactNear | Preserve the first member with all five specified proximity expressions.
-- reading: 6.2.23 | exactNear | Kāśikā requires nearness even for samaryāda, excluding the literal possession of a boundary. | First contour, remaining vowel count, proposed contour, tatpuruṣa family, second lexeme and proximity sense. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactNear : RuleExact "6.2.23" (run near .retain) Near := by
  refine ⟨?_, ⟨saved {first := "madra", second := "samaryāda", senses := [.proximity]} [none,high] 4, by decide⟩,
    ⟨saved {first := "devadatta", second := "samaryāda"} [none,none,none,high] 4, by decide⟩⟩
  intro q
  simp [run_iff,Near,near,tat_iff,and_assoc,or_assoc]


/-- The first Puṣpā reading has vicitra. The variant vicitta belongs
to another enumeration. The key saṃpanna uses anusvāra as printed. -/
def vispasta := ["vispaṣṭa","vicitra","vyakta","saṃpanna","paṭu",
  "paṇḍita","kuśala","capala","nipuṇa"]

/-- Kāśikā and Nyāsa take kaṭuka to denote a thing by its pungency.
Vispaṣṭa qualifies the pungency itself. This difference in referents
requires a dependent sup-sup compound and rules out karmadhāraya.
The formation is independent of dvigu, since none of the nine is
used as a numeral here.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.24.htm -/
def quality (c : Compound) :=
  c.kind == .dependent && vispasta.contains c.first && c.heads.contains .quality &&
    c.modifies == .property

def Quality (q : Query) :=
  q.c.kind = .dependent ∧ (q.c.first = "vispaṣṭa" ∨ q.c.first = "vicitra" ∨
    q.c.first = "vyakta" ∨ q.c.first = "saṃpanna" ∨ q.c.first = "paṭu" ∨
    q.c.first = "paṇḍita" ∨ q.c.first = "kuśala" ∨ q.c.first = "capala" ∨
    q.c.first = "nipuṇa") ∧ .quality ∈ q.c.heads ∧
    q.c.modifies = .property ∧ Event .retain q

-- coverage: 6.2.24 | exactQuality | Keep the first pitch when a vispaṣṭādi member qualifies the property in a non-appositional guṇavacana compound.
-- reading: 6.2.24 | exactQuality | Kāśikā and Nyāsa with vicitra. The modifier specifies the quality through which the second expression denotes its bearer, excluding karmadhāraya. | First contour, remaining vowel count, proposed contour, compound class, first lexical key, guṇavacana analysis and target of modification. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.24.htm
theorem exactQuality : RuleExact "6.2.24" (run quality .retain) Quality := by
  refine ⟨?_, ⟨saved {first := "vyakta", second := "kaṭuka", heads := [.quality],
                       modifies := .property} [falling,none] 3, by decide⟩,
    ⟨saved {first := "vispaṣṭa", second := "kaṭuka", kind := .apposition,
            heads := [.quality], modifies := .bearer} [high,none,none] 3, by decide⟩⟩
  intro q
  simp [run_iff,Quality,quality,vispasta,and_assoc,or_assoc]

example :
    let c : Compound := {first := "vispaṣṭa", second := "kaṭuka",
                         heads := [.quality], modifies := .property}
    let test := fun d => run quality .retain (saved d [high,none,none] 3)
    test c = true ∧ test {c with kind := .apposition} = false ∧
      test {c with modifies := .bearer} = false ∧
      test {c with second := "brāhmaṇa", heads := []} = false ∧
      test {c with first := "parama"} = false := by decide


/-! ## Karmadhāraya

The second member's morphological parts at 25 distinguish substitute
śra, jya and kan from fortuitously similar sounds in other roots.
See also the Nyāsa
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.25.htm .
Pāpavat covers the presence of pāpa, including in the two degrees.
Avama is named in its own right. The first word must be an action
nominal in the action sense. Thus the instrument reading of gamana
fails even with the same second member.

For 26–28 we use the Kāśikā's broad school throughout. Ordinary
kumāra has its high pitch on the third vowel. Optionally accenting
the initial vowel in 28 leaves the third vowel as the second choice.
The other school's compound-final alternative belongs to a different
interpretation of 26.
-/

def karm (c : Compound) := [.apposition,.numeralApposition].contains c.kind

def Karm (c : Compound) := c.kind = .apposition ∨ c.kind = .numeralApposition

theorem karm_iff (c : Compound) : karm c = true ↔ Karm c := by
  simp [karm,Karm]

def grades : List Part :=
  [.substitute "śra",.substitute "jya",.substitute "kan",.base "pāpa"]

def activity (c : Compound) :=
  karm c && c.roles.contains .action &&
    (c.second == "avama" || grades.any fun g => c.parts.contains g)

def Activity (q : Query) :=
  Karm q.c ∧ .action ∈ q.c.roles ∧
    (q.c.second = "avama" ∨ .substitute "śra" ∈ q.c.parts ∨
     .substitute "jya" ∈ q.c.parts ∨ .substitute "kan" ∈ q.c.parts ∨
     .base "pāpa" ∈ q.c.parts) ∧ Event .retain q

-- coverage: 6.2.25 | exactActivity | Retain an action-denoting first member in a karmadhāraya with the prescribed second formations.
-- reading: 6.2.25 | exactActivity | Kāśikā on śra, jya and kan as substitutes, avama as a word and pāpa within a formation. | First contour, remaining vowel count, proposed contour, karmadhāraya status, first role, second lexical key and morphological constituents. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactActivity : RuleExact "6.2.25" (run activity .retain) Activity := by
  refine ⟨?_, ⟨saved {first := "gamana", second := "śreyas", kind := .apposition, roles := [.action], parts := [.substitute "śra"]} [high,none,none] 2, by decide⟩,
    ⟨saved {first := "gamana", second := "śreyas", kind := .apposition, parts := [.substitute "śra"]} [high,none,none] 2, by decide⟩⟩
  intro q
  simp [run_iff,Activity,activity,karm_iff,grades,and_assoc,or_assoc]

def youth (c : Compound) :=
  karm c && c.first == "kumāra"

def Youth (q : Query) :=
  Karm q.c ∧ q.c.first = "kumāra" ∧ Event .retain q

-- coverage: 6.2.26 | exactYouth | Keep the accent of kumāra in a karmadhāraya.
-- reading: 6.2.26 | exactYouth | Kāśikā broad reading includes every karmadhāraya before 27–28 intervene. | First contour, remaining vowel count, proposed contour, class of compound and first lexical key. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactYouth : RuleExact "6.2.26" (run youth .retain) Youth := by
  refine ⟨?_, ⟨saved {first := "kumāra", second := "śramaṇā", kind := .apposition} [none,none,high] 3, by decide⟩,
    ⟨saved {first := "kumāra", second := "śramaṇā", sourceCase := .genitive} [none,none,high] 3, by decide⟩⟩
  intro q
  simp [run_iff,Youth,youth,karm_iff,and_assoc,or_assoc]

def pratyenas (c : Compound) :=
  youth c && c.second == "pratyenas"

def Pratyenas (q : Query) :=
  Karm q.c ∧ q.c.first = "kumāra" ∧ q.c.second = "pratyenas" ∧ Event .initial q

-- coverage: 6.2.27 | exactPratyenas | Move the primary accent to initial udātta in kumāra-pratyenas.
-- reading: 6.2.27 | exactPratyenas | Kāśikā keeps kumāra and karmadhāraya from 26 and requires initial high pitch. | First contour, remaining vowel count, proposed contour, compound class and both lexical keys. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactPratyenas : RuleExact "6.2.27" (run pratyenas .initial) Pratyenas := by
  refine ⟨?_, ⟨⟨{first := "kumāra", second := "pratyenas", kind := .apposition},
    [none,none,high], 3, [high,none,none,none,none,none]⟩, by decide⟩,
    ⟨saved {first := "kumāra", second := "pratyenas", kind := .apposition} [none,none,high] 3, by decide⟩⟩
  intro q
  simp [run_iff,Pratyenas,pratyenas,youth,karm_iff,and_assoc,or_assoc]

def guild (c : Compound) :=
  youth c && c.heads.contains .guild

def Guild (q : Query) :=
  Karm q.c ∧ q.c.first = "kumāra" ∧ .guild ∈ q.c.heads ∧ Event .initialOrRetain q

-- coverage: 6.2.28 | exactGuild | Before a pūga name allow either initial udātta or retained kumāra accent.
-- reading: 6.2.28 | exactGuild | Kāśikā broad school of 26 takes the unshifted branch on kumāra itself. | First contour, remaining vowel count, proposed contour, compound class, first lexical key and pūga denotation of the second member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactGuild : RuleExact "6.2.28" (run guild .initialOrRetain) Guild := by
  refine ⟨?_, ⟨saved {first := "kumāra", second := "cātaka", kind := .apposition, heads := [.guild]} [none,none,high] 3, by decide⟩,
    ⟨⟨{first := "kumāra", second := "cātaka", kind := .apposition, heads := [.guild]},
      [none,none,high], 3, [none,none,none,none,none,high]⟩, by decide⟩⟩
  intro q
  simp [run_iff,Guild,guild,youth,karm_iff,and_assoc,or_assoc]


example : propose guild .initialOrRetain
    (saved {first := "kumāra", second := "cātaka", kind := .apposition, heads := [.guild]} [none,none,high] 3) =
    [[high,none,none,none,none,none], [none,none,high,none,none,none]] := by decide

/-! ## Dvigu

The ik test takes the original final segment of the second member.
The Kāśikā expressly preserves its effect across external yaṇ and
guṇa. Thus aratni and the two measures in 31 still qualify by i.
Time-denotation in 29 belongs to the second member. This changes
sides in 32.
-/

def dvigu (c : Compound) := [.numeral,.numeralApposition].contains c.kind

def Dvigu (c : Compound) := c.kind = .numeral ∨ c.kind = .numeralApposition

theorem dvigu_iff (c : Compound) : dvigu c = true ↔ Dvigu c := by
  simp [dvigu,Dvigu]

def reckoning (c : Compound) :=
  dvigu c && ([.i,.u,.vocalicR,.vocalicL].contains c.ending || c.heads.contains .time ||
    ["kapāla","bhagāla","śarāva"].contains c.second)

def Reckoning (c : Compound) :=
  Dvigu c ∧ (c.ending = .i ∨ c.ending = .u ∨ c.ending = .vocalicR ∨ c.ending = .vocalicL ∨
    .time ∈ c.heads ∨ c.second = "kapāla" ∨ c.second = "bhagāla" ∨ c.second = "śarāva")

theorem reckoning_iff (c : Compound) : reckoning c = true ↔ Reckoning c := by
  simp [reckoning,Reckoning,dvigu_iff,or_assoc]

def MeasureBase (q : Query) := Reckoning q.c ∧ Event .retain q

-- coverage: 6.2.29 | exactMeasureBase | Retain the first member of a dvigu with an ik-final head, a time word, kapāla, bhagāla or śarāva.
-- reading: 6.2.29 | exactMeasureBase | Kāśikā uses the original ik family before external changes. This is the general prescription before 30 and 31. | Dvigu status, second lexical key, its original ending and sense, first contour, remaining count and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactMeasureBase : RuleExact "6.2.29" (run reckoning .retain) MeasureBase := by
  refine ⟨?_, ⟨saved {first := "pañca", second := "aratni", kind := .numeral, ending := .i} [high,none] 3, by decide⟩,
    ⟨saved {first := "pañca", second := "aśva", kind := .numeral} [high,none] 2, by decide⟩⟩
  intro q
  simp [run_iff,MeasureBase,reckoning_iff]

def many (c : Compound) :=
  reckoning c && c.first == "bahu"

def Many (q : Query) :=
  Reckoning q.c ∧ q.c.first = "bahu" ∧ Event .vary q

-- coverage: 6.2.30 | exactMany | Allow retention and final accent for bahu in precisely the dvigu contexts of 29.
-- reading: 6.2.30 | exactMany | Kāśikā retains all three routes of 29, with bahu as the added first-member condition. | First contour, remaining vowel count, proposed contour, dvigu status, both keys and second ending and denotation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactMany : RuleExact "6.2.30" (run many .vary) Many := by
  refine ⟨?_, ⟨saved {first := "bahu", second := "kapāla", kind := .numeral} [none,high] 3, by decide⟩,
    ⟨saved {first := "bahu", second := "aśva", kind := .numeral} [none,high] 2, by decide⟩⟩
  intro q
  simp [run_iff,Many,many,reckoning_iff,and_assoc,or_assoc]

def spans (c : Compound) :=
  dvigu c && ["diṣṭi","vitasti"].contains c.second

def Spans (q : Query) :=
  Dvigu q.c ∧ (q.c.second = "diṣṭi" ∨ q.c.second = "vitasti") ∧ Event .vary q

-- coverage: 6.2.31 | exactSpans | Allow retention and final accent in dvigus with diṣṭi or vitasti.
-- reading: 6.2.31 | exactSpans | Kāśikā carries the choice and dvigu, dropping the restriction to bahu. | First contour, remaining vowel count, proposed contour, dvigu status and identity of the last measure. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactSpans : RuleExact "6.2.31" (run spans .vary) Spans := by
  refine ⟨?_, ⟨⟨{first := "pañca", second := "diṣṭi", kind := .numeral, ending := .i},
    [high,none], 2, [none,none,none,high]⟩, by decide⟩,
    ⟨saved {first := "pañca", second := "aratni", kind := .numeral, ending := .i} [high,none] 3, by decide⟩⟩
  intro q
  simp [run_iff,Spans,spans,dvigu_iff,and_assoc,or_assoc]

/-! ## Locatives and adverbial compounds -/

def nonTemporal (c : Compound) :=
  c.sourceCase == .locative && !c.roles.contains .time &&
    ["siddha","śuṣka","pakva","bandha"].contains c.second

def NonTemporal (q : Query) :=
  q.c.sourceCase = .locative ∧ .time ∉ q.c.roles ∧
    (q.c.second = "siddha" ∨ q.c.second = "śuṣka" ∨
     q.c.second = "pakva" ∨ q.c.second = "bandha") ∧ Event .retain q

-- coverage: 6.2.32 | exactNonTemporal | Restore the non-temporal locative first accent before siddha, śuṣka, pakva or bandha.
-- reading: 6.2.32 | exactNonTemporal | Kāśikā reasserts a locative accent against a competing kṛt prescription. A time word in the locative is excluded. | First contour, remaining vowel count, proposed contour, case and denotation of the first member and lexical key of the second. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactNonTemporal : RuleExact "6.2.32" (run nonTemporal .retain) NonTemporal := by
  refine ⟨?_, ⟨saved {first := "kumbhī", second := "pakva", sourceCase := .locative} [none,high] 2, by decide⟩,
    ⟨saved {first := "pūrvāhṇa", second := "siddha", sourceCase := .locative, roles := [.time]} [none,none,high] 2, by decide⟩⟩
  intro q
  simp [run_iff,NonTemporal,nonTemporal,and_assoc,or_assoc]

/-- In the Kāśikā the new work of 33 concerns avyayībhāva. The
tatpuruṣa and bahuvrīhi grounds have already been supplied in 2
and 1. With pari and apa even a portion of the day or night is
excluded. Prati and upa take a portion of the day or night directly.
The first keys here denote the particles. -/
def exclusion (c : Compound) :=
  c.kind == .avyayibhava &&
    ((["pari","apa"].contains c.first && c.senses.contains .excluding) ||
     (["prati","upa"].contains c.first && !c.senses.contains .excluding &&
       (c.heads.contains .dayPart || c.heads.contains .nightPart)))

def Exclusion (q : Query) :=
  q.c.kind = .avyayibhava ∧
    (((q.c.first = "pari" ∨ q.c.first = "apa") ∧ .excluding ∈ q.c.senses) ∨
     ((q.c.first = "prati" ∨ q.c.first = "upa") ∧ .excluding ∉ q.c.senses ∧
      (.dayPart ∈ q.c.heads ∨ .nightPart ∈ q.c.heads))) ∧ Event .retain q

-- coverage: 6.2.33 | exactExclusion | Retain initial particles pari or apa with an excluded referent and prati or upa with a day or night portion in avyayībhāva.
-- reading: 6.2.33 | exactExclusion | Kāśikā distributes the senses according to the particles, including excluded times for apa and pari. | First contour, remaining vowel count, proposed contour, compound class, particle key, exclusion relation and denotation of second member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactExclusion : RuleExact "6.2.33" (run exclusion .retain) Exclusion := by
  refine ⟨?_, ⟨saved {first := "pari", second := "trigarta", kind := .avyayibhava, senses := [.excluding]} [high,none] 3, by decide⟩,
    ⟨saved {first := "prati", second := "agni", kind := .avyayibhava} [high,none] 2, by decide⟩⟩
  intro q
  simp [run_iff,Exclusion,exclusion,and_assoc,or_assoc]

example : run exclusion .retain
    (saved {first := "upa", second := "pūrvarātra", kind := .avyayibhava, heads := [.nightPart]} [high,none] 4) =
    true := by decide

/-! ## Dvandva

Nyāsa on 34 explicitly analyses a three-member dvandva. Both
nonfinal members preserve their original accents. Number refers to
the pre-compound words. For 36 the whole series must consist of
students whose designations have a teacher as subordinate element.
The teacher can be implicit through the text attributed to that
teacher. These are independent morphological and semantic analyses.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.34.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.36.htm
-/

inductive Number where | sg | du | pl
  deriving DecidableEq

inductive Clan where | andhaka | vrsni | other
  deriving DecidableEq

structure Member where
  key : String
  tones : Contour
  number : Number := .sg
  clan : Clan := .other
  warrior : Bool := false
  consecratedLineage : Bool := false
  numeral : Bool := false
  students : Bool := false
  teacherSubordinate : Bool := false

structure Series where
  kind : Kind := .dvandva
  first : Member
  middle : List Member := []
  last : Member
  out : Contour

def Series.earlier (s : Series) := s.first :: s.middle
def Series.allMembers (s : Series) := s.earlier ++ [s.last]

def keepSeries (test : Member → Bool) (s : Series) :=
  if s.kind == .dvandva && s.allMembers.all test then
    let old := s.earlier.flatMap Member.tones
    if old.any Option.isSome then (accents .retain old s.last.tones.length).contains s.out
    else false
  else false

def SeriesEvent (s : Series) :=
  (∃ m ∈ s.earlier, ∃ t : Pitch, some t ∈ m.tones) ∧
  Preserved (s.earlier.flatMap Member.tones) s.last.tones.length s.out

theorem keepSeries_iff (test : Member → Bool) (s : Series) :
    keepSeries test s = true ↔
      s.kind = .dvandva ∧ (∀ m ∈ s.allMembers, test m = true) ∧ SeriesEvent s := by
  have any : (s.earlier.flatMap Member.tones).any Option.isSome = true ↔
      ∃ m ∈ s.earlier, ∃ t : Pitch, some t ∈ m.tones := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨_|a, hm, he⟩
      · contradiction
      obtain ⟨m,h,ha⟩ := List.mem_flatMap.mp hm
      exact ⟨m,h,a,ha⟩
    · rintro ⟨m,h,a,ha⟩
      exact ⟨some a,List.mem_flatMap.mpr ⟨m,h,ha⟩,rfl⟩
  unfold SeriesEvent
  rw [← any]
  simp [keepSeries,List.contains_iff_mem,accents_iff,Realizes,and_assoc]

def princely (m : Member) :=
  m.number == .pl && m.warrior && m.consecratedLineage &&
    [.andhaka,.vrsni].contains m.clan

def Princes (s : Series) :=
  s.kind = .dvandva ∧ (∀ m ∈ s.allMembers, m.number = .pl ∧ m.warrior = true ∧
    m.consecratedLineage = true ∧ (m.clan = .andhaka ∨ m.clan = .vrsni)) ∧ SeriesEvent s

private def royal (key : String) (tones : Contour) : Member :=
  { key, tones, number := .pl, clan := .vrsni, warrior := true, consecratedLineage := true }

private def three : Series :=
  { first := royal "śvāphalka" [none,none,high]
    middle := [royal "caitraka" [none,none,high]]
    last := royal "rodhaka" [none,none,high]
    out := [none,none,high,none,none,high,none,none,none] }

-- coverage: 6.2.34 | exactPrinces | Keep all nonfinal accents of a dvandva of plural Andhaka or Vṛṣṇi royal lineages.
-- reading: 6.2.34 | exactPrinces | Kāśikā and Nyāsa require descent from consecrated warriors and plural number in each separate word. | Compound class, complete series with individual number, kṣatriya status, descent, clan, contours and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactPrinces : RuleExact "6.2.34" (keepSeries princely) Princes := by
  refine ⟨?_, ⟨three, by decide⟩,
    ⟨{three with middle := [{three.first with number := .sg}]}, by decide⟩⟩
  intro s
  simp [keepSeries_iff, Princes, princely, and_assoc]

/-- The numeral prescription applies member by member and imposes
no royal or plural restriction. On this ground alone only numeral
nonfinal members supply primary pitches. -/
def numeralLine (m : Member) :=
  if m.numeral then m.tones else List.replicate m.tones.length none

def numberSeries (s : Series) :=
  let line := s.earlier.flatMap numeralLine
  s.kind == .dvandva && line.any Option.isSome &&
    (accents .retain line s.last.tones.length).contains s.out

def Numerals (s : Series) :=
  s.kind = .dvandva ∧
    (∃ m ∈ s.earlier, m.numeral = true ∧ ∃ t : Pitch, some t ∈ m.tones) ∧
    Preserved (s.earlier.flatMap numeralLine) s.last.tones.length s.out

private def eleven : Series :=
  { first := {key := "eka", tones := [high,none], numeral := true}
    last := {key := "daśa", tones := [high,none], numeral := true}
    out := [high,none,none,none] }

-- coverage: 6.2.35 | exactNumerals | Preserve the original pitch of each nonfinal numeral in a dvandva.
-- reading: 6.2.35 | exactNumerals | Kāśikā carries only the dvandva condition from 34. Neither plural form nor royal descent is required. | Ordered members with numeral denotation and lexical contours, compound kind and candidate contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactNumerals : RuleExact "6.2.35" numberSeries Numerals := by
  refine ⟨?_, ⟨eleven, by decide⟩, ⟨{eleven with kind := .numeral}, by decide⟩⟩
  intro s
  have h : (s.earlier.flatMap numeralLine).any Option.isSome = true ↔
      ∃ m ∈ s.earlier, m.numeral = true ∧ ∃ t : Pitch, some t ∈ m.tones := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨_|a, hm, he⟩
      · contradiction
      obtain ⟨m,hm,ha⟩ := List.mem_flatMap.mp hm
      unfold numeralLine at ha
      split at ha
      · next hg => exact ⟨m,hm,hg,a,ha⟩
      · have := List.eq_of_mem_replicate ha
        contradiction
    · rintro ⟨m,hm,hg,a,ha⟩
      exact ⟨some a,List.mem_flatMap.mpr ⟨m,hm,by simp [numeralLine,hg,ha]⟩,rfl⟩
  unfold Numerals
  rw [← h]
  simp [numberSeries,List.contains_iff_mem,accents_iff,Realizes,and_assoc]

def pupils (m : Member) := m.students && m.teacherSubordinate

def Pupils (s : Series) :=
  s.kind = .dvandva ∧ (∀ m ∈ s.allMembers,
    m.students = true ∧ m.teacherSubordinate = true) ∧ SeriesEvent s

private def schools : Series :=
  { first := {key := "āpiśala", tones := [none,none,none,high],
              number := .pl, students := true, teacherSubordinate := true}
    last := {key := "pāṇinīya", tones := [none,none,high,none],
             number := .pl, students := true, teacherSubordinate := true}
    out := [none,none,none,high,none,none,none,none] }

-- coverage: 6.2.36 | exactPupils | Preserve nonfinal pitches of a dvandva of students designated by their teachers.
-- reading: 6.2.36 | exactPupils | Kāśikā checks all constituents. It admits teacher names mediated by a text but excludes names denoting texts alone. | Full compound series, student denotation and subordinate teacher reference per constituent, contours and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactPupils : RuleExact "6.2.36" (keepSeries pupils) Pupils := by
  refine ⟨?_, ⟨schools, by decide⟩,
    ⟨{schools with last := {schools.last with students := false}}, by decide⟩⟩
  intro s
  simp [keepSeries_iff,Pupils,pupils]

/-! ## Named members and dative relations

The dvandva condition ceases before 38. Mahat in 38 and its
continuation in 39 has the particular praise construction of
2.1.61. The keys distinguish lexical mahat from its surface
replacements. The two lexical rules for uṣṭra and go impose no
unique case analysis. In particular go-sāda can have go as an
object in an upapada compound, as the Nyāsa on 41 explains.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.38.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.41.htm
-/

def praised (c : Compound) :=
  c.first == "mahat" && c.formation == .sanMahat

def greatHeads := ["vrīhi","aparāhṇa","gṛṣṭi","iṣvāsa","jābāla",
  "bhāra","bhārata","hailihila","raurava","pravṛddha"]

def great (c : Compound) :=
  praised c && greatHeads.contains c.second

def Great (q : Query) :=
  q.c.first = "mahat" ∧ q.c.formation = .sanMahat ∧
    (q.c.second = "vrīhi" ∨ q.c.second = "aparāhṇa" ∨ q.c.second = "gṛṣṭi" ∨
     q.c.second = "iṣvāsa" ∨ q.c.second = "jābāla" ∨ q.c.second = "bhāra" ∨
     q.c.second = "bhārata" ∨ q.c.second = "hailihila" ∨ q.c.second = "raurava" ∨
     q.c.second = "pravṛddha") ∧ Event .retain q

-- coverage: 6.2.38 | exactGreat | Retain the accent of mahat before the ten listed second members in its particular praise construction.
-- reading: 6.2.38 | exactGreat | Kāśikā and Nyāsa exclude the genitive reading even with vrīhi. | First contour, remaining vowel count, proposed contour, both lexical identities and compound formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactGreat : RuleExact "6.2.38" (run great .retain) Great := by
  refine ⟨?_, ⟨saved {first := "mahat", second := "vrīhi", kind := .apposition, formation := .sanMahat} [none,high] 2, by decide⟩,
    ⟨saved {first := "mahat", second := "vrīhi", sourceCase := .genitive} [none,high] 2, by decide⟩⟩
  intro q
  simp [run_iff,Great,great,praised,greatHeads,and_assoc,or_assoc]

def allGods (c : Compound) :=
  c.second == "vaiśvadeva" && (c.first == "kṣullaka" || praised c)

def AllGods (q : Query) :=
  q.c.second = "vaiśvadeva" ∧
    (q.c.first = "kṣullaka" ∨ (q.c.first = "mahat" ∧ q.c.formation = .sanMahat)) ∧ Event .retain q

-- coverage: 6.2.39 | exactAllGods | Retain kṣullaka and the preceding rule's mahat before vaiśvadeva.
-- reading: 6.2.39 | exactAllGods | Kāśikā carries mahat by ca. Kṣullaka is introduced for this head alone. | First contour, remaining vowel count, proposed contour, member keys and formation of the mahat compound. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactAllGods : RuleExact "6.2.39" (run allGods .retain) AllGods := by
  refine ⟨?_, ⟨saved {first := "kṣullaka", second := "vaiśvadeva", kind := .apposition} [none,none,high] 4, by decide⟩,
    ⟨saved {first := "kṣullaka", second := "vrīhi", kind := .apposition} [none,none,high] 2, by decide⟩⟩
  intro q
  simp [run_iff,AllGods,allGods,praised,and_assoc,or_assoc]

def camel (c : Compound) :=
  c.first == "uṣṭra" && ["sādi","vāmi"].contains c.second

def Camel (q : Query) :=
  q.c.first = "uṣṭra" ∧ (q.c.second = "sādi" ∨ q.c.second = "vāmi") ∧ Event .retain q

-- coverage: 6.2.40 | exactCamel | Keep the first member uṣṭra with sādi or vāmi.
-- reading: 6.2.40 | exactCamel | Kāśikā gives both appositional and genitive analyses of the specified compounds. | First contour, remaining vowel count, proposed contour, lexical identities at the compound junction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactCamel : RuleExact "6.2.40" (run camel .retain) Camel := by
  refine ⟨?_, ⟨saved {first := "uṣṭra", second := "vāmi", kind := .apposition} [high,none] 2, by decide⟩,
    ⟨saved {first := "uṣṭra", second := "sāda", sourceCase := .genitive} [high,none] 2, by decide⟩⟩
  intro q
  simp [run_iff,Camel,camel,and_assoc,or_assoc]

def cow (c : Compound) :=
  c.first == "go" && ["sāda","sādi","sārathi"].contains c.second

def Cow (q : Query) :=
  q.c.first = "go" ∧
    (q.c.second = "sāda" ∨ q.c.second = "sādi" ∨ q.c.second = "sārathi") ∧ Event .retain q

-- coverage: 6.2.41 | exactCow | Keep go before sāda, sādi or sārathi.
-- reading: 6.2.41 | exactCow | Kāśikā and Nyāsa include both genitive and object analyses of go-sāda. | First contour, remaining vowel count, proposed contour, lexical identities at the compound junction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactCow : RuleExact "6.2.41" (run cow .retain) Cow := by
  refine ⟨?_, ⟨saved {first := "go", second := "sāda", sourceCase := .accusative} [high] 2, by decide⟩,
    ⟨saved {first := "go", second := "vāmi", sourceCase := .genitive} [high] 2, by decide⟩⟩
  intro q
  simp [run_iff,Cow,cow,and_assoc,or_assoc]


/-- Material-product relation is directional. The following member
denotes the material intended for the product denoted by the first.
An offering for a recipient does not supply this relation.
The commentary on 44 confirms that generic purpose alone
fails at 43, e.g. fodder for a horse. -/
def material (c : Compound) :=
  c.sourceCase == .dative && c.senses.contains .materialProduct

def Material (q : Query) :=
  q.c.sourceCase = .dative ∧ .materialProduct ∈ q.c.senses ∧ Event .retain q

-- coverage: 6.2.43 | exactMaterial | Retain a dative first member denoting the product for which the second member's material is intended.
-- reading: 6.2.43 | exactMaterial | Kāśikā limits tadartha to prakṛti-vikāra, as confirmed under 44. | First contour, remaining vowel count, proposed contour, case before suppression and direction of the material-product relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactMaterial : RuleExact "6.2.43" (run material .retain) Material := by
  refine ⟨?_, ⟨saved {first := "yūpa", second := "dāru", sourceCase := .dative, senses := [.materialProduct]} [high,none] 2, by decide⟩,
    ⟨saved {first := "aśva", second := "ghāsa", sourceCase := .dative} [high,none] 2, by decide⟩⟩
  intro q
  simp [run_iff,Material,material,and_assoc,or_assoc]

def purpose (c : Compound) :=
  c.sourceCase == .dative && c.second == "artha"

def Purpose (q : Query) :=
  q.c.sourceCase = .dative ∧ q.c.second = "artha" ∧ Event .retain q

-- coverage: 6.2.44 | exactPurpose | Keep the accent of a dative first member before artha.
-- reading: 6.2.44 | exactPurpose | Kāśikā carries dative into the explicit artha construction without the material restriction of 43. | First contour, remaining vowel count, proposed contour, case before suppression and second lexical identity. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactPurpose : RuleExact "6.2.44" (run purpose .retain) Purpose := by
  refine ⟨?_, ⟨saved {first := "mātṛ", second := "artha", sourceCase := .dative} [none,high] 2, by decide⟩,
    ⟨saved {first := "mātṛ", second := "artha", sourceCase := .genitive} [none,high] 2, by decide⟩⟩
  intro q
  simp [run_iff,Purpose,purpose,and_assoc,or_assoc]

/-! ## Interactions of the local decisions

Choose an exception's operation before interpreting the contour.
These comparisons only resolve priority within the indicated family.
-/

def authorityPlan (c : Compound) :=
  if lordBar c then Plan.revert else if worldLord c then .vary else .retain

theorem authority_final_iff (q : Query)
    (nonempty : 0 < q.remaining)
    (audible : ∃ t : Pitch, some t ∈ q.old)
    (ordinary : AtEnd q.old q.remaining q.out) :
    run lord (authorityPlan q.c) q = true ↔
      lord q.c = true ∧
      (q.c.first ∈ Batch.B135.barred ∨ q.c.first = "bhuvana") := by
  have fresh : ¬ Preserved q.old q.remaining q.out :=
    fun retained => distinct_sites _ _ _ nonempty retained ordinary
  have diff : "bhuvana" ∉ Batch.B135.barred := by decide
  by_cases hl : lord q.c = true
  · by_cases hb : q.c.first ∈ Batch.B135.barred <;>
      by_cases hw : q.c.first = "bhuvana" <;>
      simp [run_iff,authorityPlan,lordBar,worldLord,hl,hb,hw,diff,
        Event,audible,Realizes,fresh,ordinary]
  · simp [run_iff,hl]

example :
    let q := saved {first := "pañca", second := "vitasti", kind := .numeral, ending := .i}
      [high,none] 3
    propose reckoning .retain q = [[high,none,none,none,none]] ∧
    propose many .vary q = [] ∧
    propose spans .vary q = [[high,none,none,none,none],[none,none,none,none,high]] := by
  decide

example :
    let q := saved {first := "madra", second := "vāṇija", sourceCase := .locative,
                    roles := [.destination]} [none,high] 3
    run firstClasses .retain q = true ∧ run trade .retain q = true ∧
    run trade .retain {q with out := [none,falling,none,none,none]} = false := by decide

end Panini.Certified.FirstAccent
