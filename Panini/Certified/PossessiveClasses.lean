import Panini.RuleExact
import Panini.Certified.Possession

/-!
Inputs are analyzed nominal bases in SLP1. We ask for the marked suffix on
the derivative branch of 4.1.82. Separate instructions such as restrictive
matup provisions in 5.2.95 are not a part of either local contribution.

Open usage is relative to a supplied lexicon of nominal citations. Each
record gives a source headword, contextual meaning and complete observed
stem. The observations must be in the same lexical sense as the query,
with verbal homonyms and unrelated derivations excluded by independent
analysis. We test itac for emergence and ini, ṭhan and matup for possession.
The test cannot disambiguate an unrelated homophonous ending by itself.
Stems are compared at the normalized junction, with exceptional surface
sandhi undone upstream. Thus absence of a citation can establish absence
from this data, never nonexistence in Sanskrit.
-/

namespace Panini.Certified.PossessiveClasses

open Batch.B106 (Vibhakti)
open Possession (Support supported supported_iff Appropriate owner place)

inductive Usage where
  | emergence | ownership | location
  deriving DecidableEq

structure Citation where
  origin : String
  meaning : Usage
  stem : String

def seen (cs : List Citation) (b : String) (u : Usage) (body tail : List Char) : Bool :=
  cs.any fun c => c.origin == b && c.meaning == u &&
    c.stem.toList.reverse == tail.reverse ++ body.reverse

def Evidence (cs : List Citation) (b : String) (u : Usage) (body tail : List Char) : Prop :=
  ∃ c ∈ cs, c.origin = b ∧ c.meaning = u ∧ c.stem.toList = body ++ tail

theorem seen_iff (cs : List Citation) (b : String) (u : Usage) (body tail : List Char) :
    seen cs b u body tail = true ↔ Evidence cs b u body tail := by
  simp only [seen, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, ← List.reverse_append,
    List.reverse_inj, Evidence, and_assoc]

inductive Suffix where
  | itac | ini | than | matup
  deriving DecidableEq

/-- Puṣpā Kāśikā including the printed pukṣā. Additional witnesses in
Padamañjarī at https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/पञ्चमोऽध्यायः/द्वितीयः_पादः
and the commentaries at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.36.htm .
Garbha has a separate gaṇa instruction. The time of the emergence need
not be past. The counts compare the same tokens before and after onset,
so other flowers already on the tree do not affect a new flowering. -/
def listed : List String :=
  ["tArakA","puzpa","mukula","kaRwaka","pipAsA","suKa","duHKa","fjIza",
   "kuqmala","sUcaka","roga","vicAra","vyADi","nizkramaRa","mUtra","purIza",
   "kisalaya","kusuma","pracAra","tandrA","vega","pukzA","SradDA","utkaRWA",
   "Bara","droha"]

def emergenceExamples : List Citation :=
  [⟨"buBukzA",.emergence,"buBukzita"⟩, ⟨"vraRa",.emergence,"vraRita"⟩,
   ⟨"Pala",.emergence,"Palita"⟩, ⟨"pulaka",.emergence,"pulakita"⟩,
   ⟨"romAYca",.emergence,"romAYcita"⟩, ⟨"paRqA",.emergence,"paRqita"⟩]

structure Onset where
  base : String
  source : Vibhakti
  target : Vibhakti
  animate : Bool
  before : Nat
  after : Nat
  records : List Citation
  proposed : Suffix

def junction (b : String) : List Char :=
  if b.toList.getLast?.any (fun c => "aAiI".toList.contains c) then b.toList.dropLast
  else b.toList

def emerges (q : Onset) : Bool :=
  let permitted := if q.base == "garBa" then !q.animate
    else listed.contains q.base ||
      seen (emergenceExamples ++ q.records) q.base .emergence (junction q.base) "ita".toList
  ((if q.source == .nom && q.target == .gen && q.before == 0 && q.after != 0 && permitted
    then [Suffix.itac] else []).contains q.proposed)

def EmergesSpec (q : Onset) : Prop :=
  q.source = .nom ∧ q.target = .gen ∧ q.before = 0 ∧ (∃ n, q.after = n+1) ∧
  ((q.base = "garBa" ∧ q.animate = false) ∨ (q.base ≠ "garBa" ∧
    (q.base ∈ listed ∨ Evidence (emergenceExamples ++ q.records) q.base
      .emergence (junction q.base) "ita".toList))) ∧
  q.proposed = .itac

theorem offer [DecidableEq α] (b : Bool) (xs : List α) (x : α) :
    (if b then xs else []).contains x = true ↔ b = true ∧ x ∈ xs := by
  cases b <;> simp


-- coverage: 5.2.36 | exactEmerges | Offer itac for newly manifest tārakādi, with restricted garbha and open usage
-- reading: 5.2.36 | exactEmerges | Kāśikā and Padamañjarī on the gaṇa, genitive relation and emergence without a past tense requirement | Nominal paraphrase, observed onset, target animacy and independent normalized citations for extensions | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactEmerges : RuleExact "5.2.36" emerges EmergesSpec := by
  refine ⟨?_, ⟨⟨"garBa",.nom,.gen,false,0,1,[],.itac⟩, by decide⟩,
    ⟨⟨"garBa",.nom,.gen,true,0,1,[⟨"garBa",.emergence,"garBita"⟩],.itac⟩, by decide⟩⟩
  intro q
  have count : q.after ≠ 0 ↔ ∃ n, q.after = n+1 := by cases q.after <;> simp
  by_cases g : q.base = "garBa" <;>
    simp [emerges, offer, EmergesSpec, g, seen_iff, count, and_assoc]


example : emerges ⟨"puzpa",.nom,.gen,false,1,1,[],.itac⟩ = false := by decide
example : emerges ⟨"puzpa",.nom,.gen,false,0,1,[],.itac⟩ = true := by decide
example : emerges ⟨"Pala",.nom,.gen,false,0,1,[],.itac⟩ = true := by decide
example : emerges ⟨"Pala",.nom,.loc,false,0,1,[],.itac⟩ = false := by decide

/-- Kāśikā's four customary exclusions read with the following qualification
by usage. For kāryika see also the Bālamanoramā on
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.115.htm .
The two affixes are tested independently. An attested -in derivative
alone does not establish a corresponding -ika derivative. -/
def usageExamples : List Citation :=
  [⟨"kArya",.ownership,"kAryin"⟩, ⟨"kArya",.ownership,"kAryika"⟩,
   ⟨"hArya",.ownership,"hAryin"⟩, ⟨"taRqula",.ownership,"taRqulin"⟩,
   ⟨"taRqula",.ownership,"taRqulika"⟩]

structure Possessor where
  support : Support
  base : String
  krtSuffix : Option String
  denotesKind : Bool
  records : List Citation
  proposed : Suffix

def syllables (s : String) : Nat :=
  (s.toList.filter fun c => "aAiIuUfFxXeEoO".toList.contains c).length

def relation (q : Possessor) : Usage :=
  if q.support.target == .loc then .location else .ownership

def exceptional (q : Possessor) (tail : String) : Bool :=
  seen (usageExamples ++ q.records) q.base (relation q) q.base.toList.dropLast tail.toList

def choices (q : Possessor) : List Suffix :=
  let restricted := syllables q.base == 1 || q.krtSuffix.isSome ||
    q.denotesKind || q.support.target == .loc
  if supported q.support && q.base.toList.getLast? == some 'a' then
    .matup :: ((if !restricted || exceptional q "in" then [.ini] else []) ++
              (if !restricted || exceptional q "ika" then [.than] else []))
  else []

def possess (q : Possessor) : Bool := (choices q).contains q.proposed

def Ordinary (q : Possessor) : Prop :=
  syllables q.base ≠ 1 ∧ q.krtSuffix = none ∧ q.denotesKind = false ∧ q.support.target ≠ .loc

def Licensed (q : Possessor) (tail : String) : Prop :=
  Ordinary q ∨ Evidence (usageExamples ++ q.records) q.base (relation q)
    q.base.toList.dropLast tail.toList

def PossessSpec (q : Possessor) : Prop :=
  Appropriate q.support ∧ (∃ xs, q.base.toList = xs ++ ['a']) ∧
    (q.proposed = .matup ∨ (Licensed q "in" ∧ q.proposed = .ini) ∨
      (Licensed q "ika" ∧ q.proposed = .than))

theorem singleton [DecidableEq α] (b : Bool) (x y : α) :
    x ∈ (if b then [y] else []) ↔ b = true ∧ x = y := by
  cases b <;> simp

-- coverage: 5.2.115 | exactPossess | Short a bases permit ini and ṭhan alongside matup, with four usage restrictions and independently observed departures
-- reading: 5.2.115 | exactPossess | Kāśikā and Bālamanoramā on the customary exclusions, anyatarasyām and the force of iti | 5.2.94 support, SLP1 nominal base, kṛt analysis, kind denotation and normalized lexical citations under the same relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactPossess : RuleExact "5.2.115" possess PossessSpec := by
  refine ⟨?_, ⟨⟨owner,"daRqa",none,false,[],.ini⟩, by decide⟩,
    ⟨⟨place,"daRqa",none,false,[],.ini⟩, by decide⟩⟩
  intro q
  unfold possess choices
  rw [offer]
  simp [singleton, supported_iff, PossessSpec, List.getLast?_eq_some_iff,
    Licensed, Ordinary, exceptional, seen_iff, and_assoc]


/-- On ordinary inputs all three choices survive, irrespective of which
lexicon supplements the built-in citations. -/
theorem allThree (q : Possessor) (s : Appropriate q.support)
    (b : ∃ xs, q.base.toList = xs ++ ['a']) (o : Ordinary q) :
    choices q = [.matup,.ini,.than] := by
  obtain ⟨v,k,j,c⟩ := o
  have a := List.getLast?_eq_some_iff.mpr b
  simp [choices, supported_iff, s, v, k, j, c]
  exact a

example : choices ⟨owner,"sva",none,false,[],.matup⟩ = [.matup] := by decide
example : choices ⟨owner,"kAraka",some "Rvul",false,[],.ini⟩ = [.matup] := by decide
example : choices ⟨owner,"kArya",some "Ryat",false,[],.ini⟩ =
    [.matup,.ini,.than] := by decide
example : choices ⟨owner,"hArya",some "Ryat",false,[],.ini⟩ =
    [.matup,.ini] := by decide
example : choices ⟨owner,"vyAGra",none,true,[],.ini⟩ = [.matup] := by decide
example : choices ⟨owner,"taRqula",none,true,[],.ini⟩ =
    [.matup,.ini,.than] := by decide
example : choices ⟨place,"daRqa",none,false,[],.ini⟩ = [.matup] := by decide
-- Long ā leaves even matup here to its independent general instruction.
example : choices ⟨owner,"SradDA",none,false,[],.ini⟩ = [] := by decide

end Panini.Certified.PossessiveClasses
