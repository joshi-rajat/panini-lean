import Panini.RuleExact
import Panini.Batch.B063
import Panini.Batch.B144

/-!
# Retention of the internal sup

Local readings of the Kāśikā, Puṣpā edition, 6.3
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/ .
Numbering follows the pinned sūtrapāṭha. The Sanskrit Documents Nyāsa
links follow each sūtra's words, even where the inner heading is offset.

A frame is centred on the junction after a nominal. Upstream analysis
supplies an actual compound node, a directly attached suffix or an
external junction. For a compound, the right term is the immediately
following member. A separate frame can describe another junction in a
longer formation. Neither existence of a compound from free words nor
its kind is inferred here. The input sup belongs to the left member
at this junction. In particular a case of the whole compound must not
be used as this input. The case analysis and lexical senses need not
be reconstructed from the surface spelling.

Under 6.3.1 the aluk section ends before ānaṅ. Before then the object
of retention is the internal affix itself. The algorithm emits the
technical sup of the given number, or the empty slot for luk under
2.4.71. The specification checks a retained proposal through the
inverse 21-cell paradigm. Thus bhyām can have several readings, and a
phonologically zero ending is still distinct from a deleted slot.
Actual stem inflection, accent and sandhi are later steps.

Each theorem concerns the independent contribution of the cited rule
on the analysis supplied. A general clause is tested before its separate
exceptions. Silence offers no output on that ground. A negative rule
actively restores luk in its scope. The additional proposals introduced
as vārttikas are separate, except where expressly included. The variable
usage of 6.3.14 is not reduced to unrestricted optionality.
-/
namespace Panini.Certified.CaseRetention

open Panini.Batch
open B063 (Case Count)
open B144 (Usage)

inductive Kind where
  | tatpurusa | bahuvrihi | dvandva | other
  deriving DecidableEq

inductive Junction where
  | member (kind : Kind)
  | suffix (affix : String)
  | external
  deriving DecidableEq

inductive Sense where
  | little | near | far | time | bodyPart | other
  deriving DecidableEq

/-- Keys denote the uninflected lexeme in the cited sense, in standard
unaccented IAST. For example ājñāyin is the dispositional derivative,
and bandha can have more than one derivation. Root and suffix are
derivational identities, independently of their surviving letters.
Root identifies the verbal source of a kṛt derivative. The suffix
segment is the surviving exponent after removing its markers. -/
structure Member where
  key : String
  sense : Sense := .other
  ordinalSuffix : Bool := false
  root : Option String := none
  affix : String := ""
  suffixSegment : String := ""

structure Frame where
  left : Member
  right : Member
  atSite : Junction := .member .tatpurusa
  frontAugment : Option String := none
  usage : Usage := .ordinary
  /-- Region when the usage is outside the due names of B144. -/
  easternElsewhere : Bool := false
  vedic : Bool := false

def internalSite (f : Frame) :=
  match f.atSite with
  | .member _ => true
  | _ => false

def Internal (f : Frame) := ∃ k, f.atSite = .member k

private theorem internal_iff (f : Frame) : internalSite f = true ↔ Internal f := by
  cases h : f.atSite <;> simp [internalSite,Internal,h]

structure Query where
  f : Frame
  row : Case
  number : Count := .sg
  out : Option String

inductive Mode where
  | preserve | remove | optional
  deriving DecidableEq

def choices (q : Query) : Mode → List (Option String)
  | .preserve => [some (B063.sup q.row q.number)]
  | .remove => [none]
  | .optional => [some (B063.sup q.row q.number), none]

def run (c : Case) (test : Frame → Bool) (m : Mode) (q : Query) :=
  if q.row == c && test q.f then (choices q m).contains q.out else false

def Retained (q : Query) :=
  ∃ a, q.out = some a ∧ (q.row,q.number) ∈ B063.readSup a

def Deleted (q : Query) := q.out = none

def EitherForm (q : Query) := Retained q ∨ Deleted q

def Effect (q : Query) : Mode → Prop
  | .preserve => Retained q
  | .remove => Deleted q
  | .optional => EitherForm q

private theorem run_iff (c : Case) (test : Frame → Bool) (m : Mode) (q : Query) :
    run c test m q = true ↔ q.row = c ∧ test q.f = true ∧ Effect q m := by
  cases m <;>
    simp [run, choices, Effect, Retained, Deleted, EitherForm, B063.readSupIff, and_assoc]

def atMember (c : Case) (test : Frame → Bool) (m : Mode) :=
  run c (fun f => internalSite f && test f) m

def At (q : Query) (c : Case) := q.row = c ∧ Internal q.f

private theorem at_iff (c : Case) (test : Frame → Bool) (m : Mode) (q : Query) :
    atMember c test m q = true ↔ At q c ∧ test q.f = true ∧ Effect q m := by
  simp only [atMember,run_iff,At,Bool.and_eq_true,internal_iff,and_assoc]

private def pair (a b : String) : Frame := {left := {key := a},right := {key := b}}

private def kept (f : Frame) (c : Case) : Query :=
  {f,row := c,out := some (B063.sup c .sg)}

private def bare (f : Frame) (c : Case) : Query := {f,row := c,out := none}

/-- The first three entries are senses, as in 2.1.39. Kṛcchra is
a word. The Kāśikā specifically denies the compound for non-singular
inputs. Brāhmaṇācchaṃsin is a supplementary proposal.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.2.htm -/
def stoka (w : Member) :=
  [Sense.little,.near,.far].contains w.sense || w.key == "kṛcchra"

def Stoka (w : Member) :=
  w.sense = .little ∨ w.sense = .near ∨ w.sense = .far ∨ w.key = "kṛcchra"

def source (q : Query) :=
  q.number == .sg && atMember .abl (fun f => stoka f.left) .preserve q

def Source (q : Query) :=
  q.number = .sg ∧ At q .abl ∧ Stoka q.f.left ∧ Retained q

private def little : Frame :=
  {left := {key := "alpa",sense := .little},right := {key := "mukta"}}

-- coverage: 6.3.2 | exactSource | Preserve singular ablative sup of the stoka group before a following member.
-- reading: 6.3.2 | exactSource | Kāśikā three open synonym classes and the word kṛcchra, with the explicit number restriction. | Compound junction, case, number, lexical key and meaning of the first member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactSource : RuleExact "6.3.2" source Source := by
  constructor
  · intro q
    simp [source, Source, at_iff, stoka, Stoka, Effect, or_assoc]
  · exact ⟨kept little .abl, by decide⟩
  · exact ⟨{kept little .abl with number := .du, out := some "bhyām"}, by decide⟩

def four (f : Frame) := ["ojas","sahas","ambhas","tamas"].contains f.left.key

def Instrument (q : Query) :=
  At q .instr ∧ (q.f.left.key = "ojas" ∨ q.f.left.key = "sahas" ∨
    q.f.left.key = "ambhas" ∨ q.f.left.key = "tamas") ∧ Retained q

-- coverage: 6.3.3 | exactInstrument | Retain the instrumental after ojas, sahas, ambhas or tamas in a compound.
-- reading: 6.3.3 | exactInstrument | Kāśikā main clause, separate from the añjas, puṃsānuja and januṣāndha additions. | Compound junction, lexical first member, case and number. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactInstrument : RuleExact "6.3.3" (atMember .instr four .preserve) Instrument := by
  constructor
  · intro q
    simp [at_iff, four, Instrument, Effect]
  · exact ⟨kept (pair "ambhas" "kṛta") .instr, by decide⟩
  · exact ⟨kept (pair "ambhas" "kṛta") .abl, by decide⟩

/-- Usage.grammar and the individual due names are kinds of names.
The separate restrictions in 6.3.10 apply within the entire class. -/
def Named (u : Usage) := u ≠ .ordinary

private theorem name_iff (u : Usage) : u.isName = true ↔ Named u := by
  cases u <;> simp [Usage.isName, Named]

def mind (f : Frame) := f.left.key == "manas" && f.usage.isName

def Mind (q : Query) :=
  At q .instr ∧ q.f.left.key = "manas" ∧ Named q.f.usage ∧ Retained q

private def gift : Frame := {pair "manas" "dattā" with usage := .name}

-- coverage: 6.3.4 | exactMind | Preserve instrumental sup of manas when the compound is a name.
-- reading: 6.3.4 | exactMind | Kāśikā with the naming restriction on the entire formation. | Analysed junction, status of the compound as a name, first lexeme and sup cell. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactMind : RuleExact "6.3.4" (atMember .instr mind .preserve) Mind := by
  constructor
  · intro q
    simp [mind, at_iff, name_iff, Mind, Effect, and_assoc]
  · exact ⟨kept gift .instr, by decide⟩
  · exact ⟨kept {gift with usage := .ordinary} .instr, by decide⟩

def command (f : Frame) := (f.left.key,f.right.key) == ("manas","ājñāyin")

def Command (q : Query) :=
  At q .instr ∧ q.f.left.key = "manas" ∧ q.f.right.key = "ājñāyin" ∧ Retained q

-- coverage: 6.3.5 | exactCommand | Retain the instrumental of manas before ājñāyin even outside names.
-- reading: 6.3.5 | exactCommand | Kāśikā adds the lexical context without carrying the name requirement. | Adjacent compound members identified by lexeme, case and number. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactCommand : RuleExact "6.3.5" (atMember .instr command .preserve) Command := by
  constructor
  · intro q
    simp [command, at_iff, Command, Effect, and_assoc]
  · exact ⟨kept (pair "manas" "ājñāyin") .instr, by decide⟩
  · exact ⟨kept (pair "manas" "dattā") .instr, by decide⟩

def completes (f : Frame) := f.left.key == "ātman" && f.right.ordinalSuffix

def Completes (q : Query) :=
  At q .instr ∧ q.f.left.key = "ātman" ∧ q.f.right.ordinalSuffix ∧ Retained q

private def fifth : Frame :=
  {left := {key := "ātman"},right := {key := "pañcama", ordinalSuffix := true}}

-- coverage: 6.3.6 | exactOrdinal | Keep instrumental sup of ātman before a member ending in a pūraṇa suffix.
-- reading: 6.3.6 | exactOrdinal | Kāśikā requires the ordinal derivative and an instrumental relation, excluding the nominative bahuvrīhi analysis. | Actual ordinal suffix analysis, case and number of the first lexeme, compound junction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactOrdinal : RuleExact "6.3.6" (atMember .instr completes .preserve) Completes := by
  constructor
  · intro q
    simp [completes, at_iff, Completes, Effect, and_assoc]
  · exact ⟨kept fifth .instr, by decide⟩
  · exact ⟨kept {fifth with atSite := .member .bahuvrihi} .nom, by decide⟩

def term (key : String) (f : Frame) :=
  match f.usage with
  | .grammar => f.left.key == key
  | _ => false

def Terminology (a : String) (q : Query) :=
  At q .dat ∧ q.f.usage = .grammar ∧ q.f.left.key = a ∧ Retained q

private theorem term_iff (key : String) (q : Query) :
    atMember .dat (term key) .preserve q = true ↔ Terminology key q := by
  cases h : q.f.usage <;> simp [at_iff, term, Terminology, Effect, h]

private def technical (a : String) := {pair a "pada" with usage := .grammar}

-- coverage: 6.3.7 | exactSelf | Protect the dative of ātman in a technical term used by grammarians.
-- reading: 6.3.7 | exactSelf | Kāśikā restricts the whole formation to grammarians’ nomenclature. | Compound analysis, technical domain, first lexeme and sup cell. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactSelf : RuleExact "6.3.7" (atMember .dat (term "ātman") .preserve) (Terminology "ātman") := by
  exact ⟨term_iff _, ⟨kept (technical "ātman") .dat, by decide⟩,
    ⟨kept {technical "ātman" with usage := .name} .dat, by decide⟩⟩

-- coverage: 6.3.8 | exactOther | Extend the same grammatical dative retention to para.
-- reading: 6.3.8 | exactOther | Kāśikā carries the technical domain and dative from the preceding clause. | Compound analysis, technical domain, first lexeme and sup cell. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactOther : RuleExact "6.3.8" (atMember .dat (term "para") .preserve) (Terminology "para") := by
  exact ⟨term_iff _, ⟨kept (technical "para") .dat, by decide⟩,
    ⟨{kept (technical "para") .dat with out := some "ṅasi"}, by decide⟩⟩

theorem firstMemberControls :
    source (kept {little with atSite := .external} .abl) = false ∧
    atMember .instr mind .preserve (kept (pair "manas" "ājñāyin") .instr) = false ∧
    atMember .instr command .preserve (kept (pair "manas" "ājñāyin") .instr) = true ∧
    atMember .dat (term "para") .preserve (bare (technical "para") .dat) = false := by decide

/-!
## The locative

Initial or final consonants are checked on the citation stem, before
number or case inflection. Standard IAST digraphs for consonants each
begin and end with a consonant character. The vowel digraphs ai and
au do not end in a. The short a test distinguishes ā. For forms in
-n the citation key includes the nasal, as in mūrdhan. The category
bodyPart denotes the technical svāṅga class, including its usual
semantic restrictions.
-/
def consonants := "kghṅcjñṭḍṇtdnpbmyrlvśṣs".toList

def suitable (w : Member) :=
  w.key.toList.getLast?.any (('a' :: consonants).contains ·)

def Suitable (w : Member) :=
  ∃ c, (∃ xs, w.key.toList = xs ++ [c]) ∧ (c = 'a' ∨ c ∈ consonants)

private theorem suitable_iff (w : Member) : suitable w = true ↔ Suitable w := by
  unfold suitable Suitable
  simp only [← List.getLast?_eq_some_iff]
  cases w.key.toList.getLast? <;> simp

def begins (w : Member) := w.key.toList.head?.any consonants.contains

def Begins (w : Member) :=
  ∃ c, (∃ xs, w.key.toList = c :: xs) ∧ c ∈ consonants

private theorem begins_iff (w : Member) : begins w = true ↔ Begins w := by
  unfold begins Begins
  simp only [← List.head?_eq_some_iff]
  cases w.key.toList.head? <;> simp

def locative (test : Frame → Bool) (m : Mode) :=
  atMember .loc (fun f => suitable f.left && test f) m

def Locative (q : Query) := At q .loc ∧ Suitable q.f.left

private theorem loc_iff (test : Frame → Bool) (m : Mode) (q : Query) :
    locative test m q = true ↔ Locative q ∧ test q.f = true ∧ Effect q m := by
  simp only [locative,Locative,at_iff,Bool.and_eq_true,suitable_iff,and_assoc]


def Designation (q : Query) := Locative q ∧ Named q.f.usage ∧ Retained q

private def fixed : Frame := {pair "yudh" "sthira" with usage := .name}

-- coverage: 6.3.9 | exactDesignation | Keep locative sup in a name after a consonant-final or short-a-final stem.
-- reading: 6.3.9 | exactDesignation | Kāśikā general clause before the threefold restriction in 6.3.10. Gavi and supplemental hṛd and div are independent grounds. | Compound membership, stem spelling, naming use, case and number. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactDesignation : RuleExact "6.3.9" (locative (fun f => f.usage.isName) .preserve) Designation := by
  constructor
  · intro q
    simp only [loc_iff, name_iff, Designation, Effect]
  · exact ⟨kept fixed .loc, by decide⟩
  · exact ⟨kept {pair "nadī" "kukkuṭikā" with usage := .name} .loc, by decide⟩

/-- Geographic origin is independent of the object named. Usage.due
already records both geography and whether the payment is kāra, the
levy for royal protection. All other names also have an origin. -/
def east (f : Frame) :=
  match f.usage with
  | .due e _ => e
  | _ => f.easternElsewhere

def royalTax : Usage → Bool
  | .due _ t => t
  | _ => false

def Tax (f : Frame) := ∃ e, f.usage = .due e true

/-- Bālamanoramā explains each of the three restrictions in Kāśikā
by holding two circumstances fixed and requiring the third. With
fewer than two present, this rule leaves the 6.3.9 grant alone.
The executable counts the circumstances, while the specification
below gives each of the three separate ways to defeat the grant.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.10.htm -/
def due (q : Query) :=
  let f := q.f
  match ([east f, royalTax f.usage, begins f.right].filter id).length with
  | 3 => locative (fun m => m.usage.isName) .preserve q
  | 2 => locative (fun m => m.usage.isName) .remove q
  | _ => false

def Dues (q : Query) :=
  Locative q ∧ Named q.f.usage ∧
  ((east q.f = true ∧ Tax q.f ∧ Begins q.f.right ∧ Retained q) ∨
   (((east q.f = true ∧ Begins q.f.right ∧ ¬ Tax q.f) ∨
     (Tax q.f ∧ Begins q.f.right ∧ east q.f = false) ∨
     (east q.f = true ∧ Tax q.f ∧ ¬ Begins q.f.right)) ∧ Deleted q))

private def levy : Frame := {pair "hala" "dvipadikā" with usage := .due true true}

private def bamboo : Frame :=
  {pair "tvac" "sāra" with atSite := .member .bahuvrihi, usage := .name}

-- coverage: 6.3.10 | exactDues | Restrict the 6.3.9 grant for any name. All three conditions preserve it, exactly two reinstate luk and fewer leave it alone.
-- reading: 6.3.10 | exactDues | Kāśikā threefold niyama as unpacked by Bālamanoramā. Each pair among eastern origin, tax and consonant onset requires the third. | Naming use, geography even outside dues, royal tax status, stem spellings, compound junction, case and number. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.10.htm
theorem exactDues : RuleExact "6.3.10" due Dues := by
  constructor
  · intro q
    have ht : royalTax q.f.usage = true ↔ Tax q.f := by
      cases h : q.f.usage <;> simp [royalTax,Tax,h]
    cases a : east q.f <;> cases b : royalTax q.f.usage <;> cases c : begins q.f.right <;>
      simp [due,Dues,← ht,← begins_iff,a,b,c,loc_iff,Effect,name_iff,and_assoc]
  · exact ⟨kept levy .loc, by decide⟩
  · exact ⟨kept {levy with usage := .due false true} .loc, by decide⟩

theorem dueContrasts :
    due (bare {levy with usage := .due true false} .loc) = true ∧
    due (bare {levy with usage := .due false true} .loc) = true ∧
    due (bare {levy with right := {key := "uraṇa"}} .loc) = true ∧
    due (bare levy .loc) = false ∧
    due (kept {levy with left := {key := "nadī"}} .loc) = false := by decide

/-- A non-eastern tax before a vowel and a non-eastern non-tax name
before a consonant each have just one of the three features. Their
positive results come from 6.3.9. Changing only the second name's
geography supplies the pair that now requires a tax. -/
theorem singleFeature :
    let west := {levy with usage := .due false true, right := {key := "uraṇa"}}
    let eastern := {bamboo with easternElsewhere := true}
    locative (fun f => f.usage.isName) .preserve (kept west .loc) = true ∧
    due (kept west .loc) = false ∧ due (bare west .loc) = false ∧
    locative (fun f => f.usage.isName) .preserve (kept bamboo .loc) = true ∧
    due (kept bamboo .loc) = false ∧ due (bare bamboo .loc) = false ∧
    due (kept eastern .loc) = false ∧ due (bare eastern .loc) = true ∧
    due (bare {eastern with usage := .ordinary} .loc) = false := by decide

def middle (f : Frame) := (f.left.key, f.right.key) == ("madhya","guru")

def Middle (q : Query) :=
  At q .loc ∧ q.f.left.key = "madhya" ∧ q.f.right.key = "guru" ∧ Retained q

-- coverage: 6.3.11 | exactMiddle | Retain the locative of madhya specifically before guru.
-- reading: 6.3.11 | exactMiddle | Kāśikā sūtra proper, distinguishing the additional proposal for anta. | The two adjacent compound lexemes, case and number. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactMiddle : RuleExact "6.3.11" (atMember .loc middle .preserve) Middle := by
  constructor
  · intro q
    simp [at_iff,middle,Middle,Effect,and_assoc]
  · exact ⟨kept (pair "madhya" "guru") .loc, by decide⟩
  · exact ⟨kept (pair "madhya" "śikha") .loc, by decide⟩

def limb (f : Frame) :=
  f.left.sense == .bodyPart && !["mūrdhan","mastaka"].contains f.left.key &&
    f.right.key != "kāma"

def Limb (q : Query) :=
  Locative q ∧ q.f.left.sense = .bodyPart ∧ q.f.left.key ≠ "mūrdhan" ∧
    q.f.left.key ≠ "mastaka" ∧ q.f.right.key ≠ "kāma" ∧ Retained q

private def body (a b : String) : Frame :=
  {left := {key := a, sense := .bodyPart}, right := {key := b}, atSite := .member .bahuvrihi}

-- coverage: 6.3.12 | exactBodyPart | Keep eligible locatives of svāṅga stems except mūrdhan and mastaka, excluding a following kāma.
-- reading: 6.3.12 | exactBodyPart | Kāśikā with the inherited consonant or short a before the separate bandha rule. | Technical svāṅga status, nominal keys before inflection, compound junction and sup cell. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactBodyPart : RuleExact "6.3.12" (locative limb .preserve) Limb := by
  constructor
  · intro q
    simp [loc_iff,limb,Limb,Effect,← Bool.not_eq_true,not_or,and_assoc]
  · exact ⟨kept (body "kaṇṭha" "kāla") .loc, by decide⟩
  · exact ⟨kept (body "mukha" "kāma") .loc, by decide⟩

def bond (f : Frame) := (f.right.key, f.right.affix) == ("bandha","ghañ")

def Bond (q : Query) :=
  Locative q ∧ q.f.right.key = "bandha" ∧ q.f.right.affix = "ghañ" ∧ EitherForm q

private def bound (x : Frame) : Frame :=
  {x with right := {key := "bandha", root := some "bandh", affix := "ghañ"}}

-- coverage: 6.3.13 | exactBond | Allow the eligible locative to survive or be deleted before bandha formed with ghañ.
-- reading: 6.3.13 | exactBond | Kāśikā ubhayatravibhāṣā for svāṅga and other stems, including both tatpuruṣa and bahuvrīhi. | Stem spelling, compound junction, derivational identity of bandha and internal sup. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactBond : RuleExact "6.3.13" (locative bond .optional) Bond := by
  constructor
  · intro q
    simp [loc_iff,bond,Bond,Effect,and_assoc]
  · exact ⟨bare (bound (body "hasta" "bandha")) .loc, by decide⟩
  · exact ⟨kept (bound (pair "gupti" "bandha")) .loc, by decide⟩

/-!
### Particular cases alongside 6.3.14

The ja of 6.3.15–16 is from jan with ḍa under 3.2.97, in an upapada
tatpuruṣa. Lexical prāvṛṣ and śarad are cited before final devoicing or
other changes. The word kāla is distinct from the open semantic class
in 6.3.17. See also the Nyāsa under the respective headings
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.15.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.17.htm .
-/

def beforeJa (xs : List String) (f : Frame) :=
  f.atSite == .member .tatpurusa && f.right.key == "ja" &&
    f.right.root == some "jan" && f.right.affix == "ḍa" && xs.contains f.left.key

def Birth (q : Query) :=
  q.row = .loc ∧ q.f.atSite = .member .tatpurusa ∧
    q.f.right.key = "ja" ∧ q.f.right.root = some "jan" ∧ q.f.right.affix = "ḍa"

private theorem ja_iff (xs : List String) (m : Mode) (q : Query) :
    run .loc (beforeJa xs) m q = true ↔ Birth q ∧ q.f.left.key ∈ xs ∧ Effect q m := by
  simp [beforeJa,Birth,run_iff,and_assoc]

def fixedJa := beforeJa ["prāvṛṣ","śarad","kāla","div"]
def freeJa := beforeJa ["varṣa","kṣara","śara","vara"]

def FirstJa (q : Query) :=
  Birth q ∧ (q.f.left.key = "prāvṛṣ" ∨ q.f.left.key = "śarad" ∨
    q.f.left.key = "kāla" ∨ q.f.left.key = "div") ∧ Retained q

def SecondJa (q : Query) :=
  Birth q ∧ (q.f.left.key = "varṣa" ∨ q.f.left.key = "kṣara" ∨
    q.f.left.key = "śara" ∨ q.f.left.key = "vara") ∧ EitherForm q

private def born (a : String) : Frame :=
  {left := {key := a}, right := {key := "ja", root := some "jan", affix := "ḍa"}}

-- coverage: 6.3.15 | exactBirth | Preserve locative sup of prāvṛṣ, śarad, kāla and div before ja.
-- reading: 6.3.15 | exactBirth | Kāśikā specialization of the tatpuruṣa provision with the Nyāsa derivation of ja. | First lexeme, locative cell, compound analysis and jan derivative in ḍa. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactBirth : RuleExact "6.3.15" (run .loc fixedJa .preserve) FirstJa := by
  constructor
  · intro q
    simp [fixedJa, ja_iff, FirstJa, Effect]
  · exact ⟨kept (born "prāvṛṣ") .loc, by decide⟩
  · exact ⟨bare (born "śarad") .loc, by decide⟩

-- coverage: 6.3.16 | exactOtherBirth | Before ja allow retention or luk for the locatives of varṣa, kṣara, śara and vara.
-- reading: 6.3.16 | exactOtherBirth | Kāśikā new four-member list with the preceding ja and an explicit option. | First lexeme, locative cell, compound analysis and jan derivative in ḍa. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactOtherBirth : RuleExact "6.3.16" (run .loc freeJa .optional) SecondJa := by
  constructor
  · intro q
    simp [freeJa, ja_iff, SecondJa, Effect]
  · exact ⟨bare (born "varṣa") .loc, by decide⟩
  · exact ⟨kept (born "prāvṛṣ") .loc, by decide⟩

/-- For gha and tana the affix itself immediately follows the locative.
A compound member ending in such an affix does not supply this condition.
The other alternative is a following time-denoting word. -/
def nextTime (f : Frame) : Bool :=
  match f.atSite with
  | .member _ => f.right.sense == .time
  | .suffix affix => ["tarap","tamap"].contains affix ||
    (["ṭyu","ṭyul"].contains affix && f.frontAugment == some "tuṭ")
  | .external => false

def NextTime (f : Frame) :=
  (Internal f ∧ f.right.sense = .time) ∨
  f.atSite = .suffix "tarap" ∨ f.atSite = .suffix "tamap" ∨
  ((f.atSite = .suffix "ṭyu" ∨ f.atSite = .suffix "ṭyul") ∧
    f.frontAugment = some "tuṭ")

private theorem nextTime_iff (f : Frame) : nextTime f = true ↔ NextTime f := by
  cases h : f.atSite <;> simp [nextTime, NextTime, Internal, h, or_assoc]

def temporal (f : Frame) :=
  suitable f.left && f.left.sense == .time && nextTime f

def Temporal (q : Query) :=
  q.row = .loc ∧ Suitable q.f.left ∧ q.f.left.sense = .time ∧ NextTime q.f ∧ EitherForm q

private def earlierDay : Frame :=
  {left := {key := "pūrvāhṇa",sense := .time},right := {key := "kāla",sense := .time}}

private def dayAffix (a : String) : Frame :=
  {earlierDay with atSite := .suffix a,frontAugment := some "tuṭ"}

-- coverage: 6.3.17 | exactTime | Offer both locative outcomes for eligible time stems before gha, a time word or tana.
-- reading: 6.3.17 | exactTime | Kāśikā and Nyāsa take kāla semantically and the suffixes directly. Tana represents ṭyu or ṭyul with tuṭ. | Time denotation, stem spelling, sup cell and following compound member or affix identity with its augment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactTime : RuleExact "6.3.17" (run .loc temporal .optional) Temporal := by
  constructor
  · intro q
    simp [run_iff, temporal, Temporal, Effect, suitable_iff, nextTime_iff, and_assoc]
  · exact ⟨kept (dayAffix "ṭyul") .loc, by decide⟩
  · exact ⟨kept {dayAffix "ṭyu" with frontAugment := none} .loc, by decide⟩

def residence (f : Frame) :=
  f.left.sense != .time && ["śaya","vāsa","vāsin"].contains f.right.key

def Residence (q : Query) :=
  Locative q ∧ q.f.left.sense ≠ .time ∧
    (q.f.right.key = "śaya" ∨ q.f.right.key = "vāsa" ∨ q.f.right.key = "vāsin") ∧
    EitherForm q

private def resident : Frame :=
  {left := {key := "grāma"},
   right := {key := "vāsin",root := some "vas",affix := "ṇini",suffixSegment := "in"}}

-- coverage: 6.3.18 | exactResidence | Offer either locative outcome for non-time stems ending in hal or short a before śaya, vāsa or vāsin.
-- reading: 6.3.18 | exactResidence | Kāśikā three lexical heads. Akāla excludes all time words. The ap supplement is separate. | First lexeme and time sense, immediately following lexical member, case and number. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactResidence : RuleExact "6.3.18" (locative residence .optional) Residence := by
  constructor
  · intro q
    simp [loc_iff, residence, Residence, Effect, and_assoc]
  · exact ⟨kept resident .loc, by decide⟩
  · exact ⟨kept {resident with left := earlierDay.left} .loc, by decide⟩

theorem temporalContrasts :
    run .loc temporal .optional (kept earlierDay .loc) = true ∧
    run .loc temporal .optional (bare {earlierDay with atSite := .suffix "tarap"} .loc) = true ∧
    run .loc temporal .optional (kept
      {earlierDay with right := {key := "śuklatara", affix := "tarap"}} .loc) = false ∧
    run .loc temporal .optional (bare
      {earlierDay with left := {key := "rātri",sense := .time}} .loc) = false ∧
    locative residence .optional (bare resident .loc) = true := by decide

/-!
### Prohibitions within the kṛt tatpuruṣa domain

The Nyāsa on both provisions identifies the retention being denied
with that of 6.3.14. These are categorical restrictions within that
domain, independent of which other examples are conventional under
bahulam. We keep the specific options for ghañ bandha and for vāsin
where 6.3.13 and 6.3.18 supply them. The ac derivative bandha instead
belongs to the ordinary bandh prohibition. The lexical item stha in
6.3.20 is distinguished from other derivatives of sthā.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.19.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.20.htm
-/
def inDomain (f : Frame) :=
  f.atSite == .member .tatpurusa && f.right.root.isSome

def Domain (f : Frame) :=
  f.atSite = .member .tatpurusa ∧ ∃ r, f.right.root = some r

private theorem inDomain_iff (f : Frame) : inDomain f = true ↔ Domain f := by
  cases h : f.right.root <;> simp [inDomain,Domain,h]

def prohibited (f : Frame) :=
  inDomain f &&
    (f.right.suffixSegment == "in" || f.right.key == "siddha" || f.right.root == some "bandh") &&
    !(suitable f.left && (bond f || residence f))

def Prohibition (q : Query) :=
  q.row = .loc ∧ Domain q.f ∧
  (q.f.right.suffixSegment = "in" ∨ q.f.right.key = "siddha" ∨
    q.f.right.root = some "bandh") ∧
  ¬ (Suitable q.f.left ∧
    ((q.f.right.key = "bandha" ∧ q.f.right.affix = "ghañ") ∨
      (q.f.left.sense ≠ .time ∧ (q.f.right.key = "śaya" ∨ q.f.right.key = "vāsa" ∨
        q.f.right.key = "vāsin")))) ∧ Deleted q

private def wheel : Frame := bound (pair "cakra" "bandha")
private def wheelAc : Frame := {wheel with right := {wheel.right with affix := "ac"}}

-- coverage: 6.3.19 | exactProhibition | Require luk for locative tatpuruṣas with kṛt in, siddha or a bandh derivative, preserving the specific earlier options.
-- reading: 6.3.19 | exactProhibition | Kāśikā and Nyāsa on the 6.3.14 prohibition, with the 6.3.13 ghañ and 6.3.18 residence options taking precedence. | Tatpuruṣa junction, stem spelling and sense, right kṛt root, affix and exponent, case and number. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactProhibition : RuleExact "6.3.19" (run .loc prohibited .remove) Prohibition := by
  constructor
  · intro q
    simp [run_iff,prohibited,Prohibition,inDomain_iff,suitable_iff,bond,residence,
      ← Bool.not_eq_true, Effect, and_assoc, or_assoc]
    by_cases hu : Suitable q.f.left <;> by_cases ht : q.f.left.sense = .time <;>
      simp [hu,ht]
  · exact ⟨bare wheelAc .loc, by decide⟩
  · exact ⟨bare wheel .loc, by decide⟩

def standing (f : Frame) :=
  inDomain f && f.right.key == "stha" && !f.vedic

def Standing (q : Query) :=
  q.row = .loc ∧ Domain q.f ∧ q.f.right.key = "stha" ∧ q.f.vedic = false ∧ Deleted q

private def mountain : Frame :=
  {left := {key := "parvata"}, right := {key := "stha",root := some "sthā",affix := "ka"}}

-- coverage: 6.3.20 | exactStanding | Restore locative luk before stha in an ordinary-language kṛt tatpuruṣa.
-- reading: 6.3.20 | exactStanding | Kāśikā and Nyāsa prohibition on the 6.3.14 route, silent for Vedic speech. | Register, tatpuruṣa analysis, right derivative, case and number. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactStanding : RuleExact "6.3.20" (run .loc standing .remove) Standing := by
  constructor
  · intro q
    simp [run_iff,standing,Standing,inDomain_iff,Effect,and_assoc]
  · exact ⟨bare mountain .loc, by decide⟩
  · exact ⟨bare {mountain with vedic := true} .loc, by decide⟩

theorem lexicalContrasts :
    locative bond .optional (kept wheel .loc) = true ∧
    locative bond .optional (kept wheelAc .loc) = false ∧
    run .loc prohibited .remove (bare resident .loc) = false ∧
    run .loc prohibited .remove (bare
      {resident with right := {key := "vartin",root := some "vṛt",suffixSegment := "in"}} .loc)
      = true ∧
    run .loc standing .remove (kept mountain .loc) = false := by decide

end Panini.Certified.CaseRetention
