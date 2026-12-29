import Panini.Certified.CompoundScope

/-!
# A modifier and its head, 2.1.57

Take the [Kāśikā and Nyāsa on viśeṣaṇaṃ viśeṣyeṇa bahulam](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.56.htm).
The linked page number differs by one. It prints the Kāśikā lemma as
2.1.57. The Nyāsa requires each word to narrow the possible reference
of the other. This is stronger than simply sharing a referent. The
Tattvabodhinī records objections to that reading.

We take the modifier and head from the intended predication. Their
order here is semantic, independent of their order in a free expression.
For example, with two qualities either can be primary in different
analyses. The input includes a comparison class for each term in its
contextual sense. These are lists of possible referents. A name with
a settled meaning need not have all the alternatives obtained by
analysing it as an action word.

Bahulam here concerns conventional distribution. For the Kāśikā's
fixed and alternating readings we include its own judgments. Elsewhere
an independent lexical source gives examples in the intended senses.
Each citation is normalized to its inflecting units, each a list of
underlying stems with the inflection at its right edge abstracted away.
In particular the independent analysis has to recover stem identities
through junction and cannot be inferred just by splitting spaces.
A one-unit citation and a two-unit citation are different evidence.
The program computes the alternatives supported by the source. An empty
result in the open part of the lexicon does not prove that the expression
is impossible in Sanskrit. Completeness as a record of usage depends
on supplying the full applicable lexical evidence.
-/
namespace Panini.Certified.AttributeUsage
open CompoundScope
open Batch.B018 (Word nominalRowExists)

structure Reading where
  term : Term
  sense : String
  possible : List Nat

def narrows (a b : Reading) := b.possible.any fun t => !a.possible.contains t

def Narrows (a b : Reading) := ∃ i ∈ b.possible, i ∉ a.possible

theorem narrows_iff (a b : Reading) : narrows a b = true ↔ Narrows a b := by
  simp [narrows,Narrows,List.any_eq_true]

abbrev Lexeme := String × String
abbrev Citation := List (List Lexeme)
def Reading.key (a : Reading) : Lexeme := (a.term.word.stem,a.sense)

structure Input where
  modifier : Reading
  head : Reading
  usage : List Citation

def eligible (x : Input) :=
  let a := x.modifier
  let b := x.head
  together ⟨a.term,b.term⟩ && a.term.ground != b.term.ground &&
    a.term.referent == b.term.referent &&
    a.possible.contains a.term.referent && b.possible.contains b.term.referent &&
    narrows a b && narrows b a

def Linked (a b : Reading) : Prop :=
  Related ⟨a.term,b.term⟩ ∧ a.term.ground ≠ b.term.ground ∧
  (∃ i, a.term.referent = i ∧ b.term.referent = i ∧ i ∈ a.possible ∧ i ∈ b.possible) ∧
    Narrows a b ∧ Narrows b a

theorem eligible_iff (x : Input) : eligible x = true ↔ Linked x.modifier x.head := by
  have hr (p : Pair) : together p = true ↔ Related p := by
    simp [together,Related,nominal,Subanta,nominalRowExists,and_assoc,
      eq_comm (a := p.x.unitId)]
  by_cases h : x.modifier.term.referent = x.head.term.referent
  · simp [eligible,hr,Linked,narrows_iff,h,and_assoc]
  · simp [eligible,hr,Linked,narrows_iff,h,Ne.symm h,and_assoc]

/-- Lexical senses distinguish a conventional species designation from
an incidental predication of the same colour. -/
def fixed := [(("kṛṣṇa","cobra"),("sarpa","snake")),
              (("lohita","rice variety"),("śāli","rice"))]
def separate := [(("jāmadagnya","descent"),("rāma","son of Jamadagni")),
                 (("kārtavīrya","descent"),("arjuna","son of Kṛtavīrya"))]
def lotus := (("nīla","blue"),("utpala","lotus"))

inductive Result where
  | joined (kind : Head) (members : List Word)
  | apart (modifier head : Word)
  deriving DecidableEq

def alternatives (x : Input) :=
  let a := x.modifier
  let b := x.head
  let m := a.key
  let h := b.key
  let c := Result.joined .tatpurusa [a.term.word,b.term.word]
  let f := Result.apart a.term.word b.term.word
  if eligible x then
    if fixed.contains (m,h) then [c]
    else if separate.contains (m,h) then [f]
    else if (m,h) == lotus then [c,f]
    else
      (if x.usage.contains [[m,h]] then [c] else []) ++
      (if x.usage.contains [[m],[h]] || x.usage.contains [[h],[m]] then [f] else [])
  else []

def Fixed (k : Lexeme × Lexeme) :=
  k = (("kṛṣṇa","cobra"),("sarpa","snake")) ∨ k = (("lohita","rice variety"),("śāli","rice"))
def Free (k : Lexeme × Lexeme) :=
  k = (("jāmadagnya","descent"),("rāma","son of Jamadagni")) ∨
  k = (("kārtavīrya","descent"),("arjuna","son of Kṛtavīrya"))

def Warrant (m h : Lexeme) (us : List Citation) (compound : Bool) : Prop :=
  (m,h) = lotus ∨
    (compound = true ∧ (Fixed (m,h) ∨ (¬Free (m,h) ∧ [[m,h]] ∈ us))) ∨
    (compound = false ∧ (Free (m,h) ∨ (¬Fixed (m,h) ∧
      ([[m],[h]] ∈ us ∨ [[h],[m]] ∈ us))))

structure Query where
  x : Input
  out : Result

def offers (q : Query) := (alternatives q.x).contains q.out
def Prescription (q : Query) :=
  let a := q.x.modifier
  let b := q.x.head
  Linked a b ∧
    ((q.out = .joined .tatpurusa [a.term.word,b.term.word] ∧ Warrant a.key b.key q.x.usage true) ∨
     (q.out = .apart a.term.word b.term.word ∧ Warrant a.key b.key q.x.usage false))

theorem exact (q : Query) : offers q = true ↔ Prescription q := by
  have hf (k : Lexeme × Lexeme) : k ∈ fixed ↔ Fixed k := by
    simp [fixed,Fixed]
  have hg (k : Lexeme × Lexeme) : k ∈ separate ↔ Free k := by
    simp [separate,Free]
  let k := (q.x.modifier.key,q.x.head.key)
  by_cases h : Fixed k
  · have g : ¬Free k := by
      rcases h with e|e <;> rw [e] <;> unfold Free <;> decide
    have l : k ≠ lotus := by
      rcases h with e|e <;> rw [e] <;> decide
    dsimp only [k] at h g l
    simp [offers,alternatives,Prescription,Warrant,hf,hg,eligible_iff,h,g,l,List.mem_ite_nil_right]
  by_cases g : Free k
  · have l : k ≠ lotus := by
      rcases g with e|e <;> rw [e] <;> decide
    dsimp only [k] at h g l
    simp [offers,alternatives,Prescription,Warrant,hf,hg,eligible_iff,h,g,l,List.mem_ite_nil_right]
  have hnf := mt (hf k).mp h
  have hng := mt (hg k).mp g
  have ff : fixed.contains k = false := by simp [hnf]
  have fg : separate.contains k = false := by simp [hng]
  dsimp only [k] at h g ff fg
  by_cases l : (q.x.modifier.key,q.x.head.key) = lotus <;>
    simp [offers,alternatives,Prescription,Warrant,hf,hg,eligible_iff,
      h,g,l,ff,fg,List.mem_ite_nil_right,and_comm]
  intro _
  rw [ff,fg]
  simp

private def instanceOfPair (m h : Lexeme) (ms hs : List Nat := []) (us : List Citation := []) : Input :=
  ⟨⟨⟨⟨1,m.1,.sup 0⟩,1,1,1,false⟩,m.2,1::ms⟩,
   ⟨⟨⟨2,h.1,.sup 0⟩,1,1,2,false⟩,h.2,1::hs⟩,us⟩

private def blue := instanceOfPair lotus.1 lotus.2 [2] [3]
private def blueWord := Result.joined .tatpurusa [blue.modifier.term.word,blue.head.term.word]
private def bluePhrase := Result.apart blue.modifier.term.word blue.head.term.word

-- coverage: 2.1.57 | exactAttribute | Select the supported modifier-first tatpuruṣa and independent alternatives under common reference, mutual restriction and conventional usage.
-- reading: 2.1.57 | exactAttribute | Kāśikā and Nyāsa on mutual restriction, semantic priority and distributed bahulam. The webpage is labelled 2.1.56 but the Kāśikā lemma is 2.1.57. | Analyzed head and modifier, semantic comparison classes, nominal occurrences, sense-specific usage by inflectional unit for further words and proposed result. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.56.htm
theorem exactAttribute : RuleExact "2.1.57" offers Prescription := by
  refine ⟨exact,⟨⟨blue,blueWord⟩,by decide⟩,?_⟩
  exact ⟨⟨blue,.joined .tatpurusa [blue.head.term.word,blue.modifier.term.word]⟩,by decide⟩

theorem bothChoices : alternatives blue = [blueWord,bluePhrase] := by decide

theorem cobraFixed (us : List Citation) :
    let x := instanceOfPair ("kṛṣṇa","cobra") ("sarpa","snake") [2] [3] us
    alternatives x = [.joined .tatpurusa [x.modifier.term.word,x.head.term.word]] := by
  rfl

theorem separateName (us : List Citation) :
    let x := instanceOfPair ("jāmadagnya","descent") ("rāma","son of Jamadagni") [2] [3] us
    alternatives x = [.apart x.modifier.term.word x.head.term.word] := by
  rfl

/-- A settled name such as Takṣaka does not separate the class of snakes
from a further possibility for this name in the same context. -/
theorem insufficient (x : Input) (h : ∀ i ∈ x.modifier.possible, i ∈ x.head.possible) :
    alternatives x = [] := by
  have no : ¬Narrows x.head x.modifier := fun ⟨i,hm,hh⟩ => hh (h i hm)
  have ne : ¬Linked x.modifier x.head := fun l => no l.2.2.2.2
  simp [alternatives, eligible_iff, ne]

/-- Compare the wider contextual range of śiṃśapā including a fruit
with the reading narrowed to one particular kind of tree. -/
theorem tree :
    let a := ("śiṃśapā","plant")
    let b := ("vṛkṣa","tree")
    let citations := [[[a,b]]]
    let x := instanceOfPair a b [2] [3] citations
    alternatives x = [.joined .tatpurusa [x.modifier.term.word,x.head.term.word]] ∧
    alternatives (instanceOfPair a b [] [3] citations) = [] := by decide

end Panini.Certified.AttributeUsage
