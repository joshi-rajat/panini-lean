import Panini.Certified.ClusterChanges
import Panini.Batch.B015

/-!
# Two boundaries on retroflexion

We use the connected span and the full transmission test from
ClusterChanges. As there, the lexical affiliation of a source or target
is an input from analysis. We check the actual sound at that site.
-/
namespace Panini.Certified.NasalExceptions
open ClusterChanges

/-! ## Nas after a member of the prādi list

Use the printed bahulam reading in our text, also in the Kāśikā.
The [Nyāsa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.28.htm)
allows the prādi source independently of a verbal dependency. The input
identifies nas by its underlying word and its actual substitute, in
particular including nas from nāsikā under 5.4.119. Testing the source
lexeme alone would incorrectly turn the s of nis into a trigger.

The object computed is a rule of variation over usage. It gives the
two shapes in the alternation and its environment. It does not assert
that both occur in each individual context. The final vowel of a
particular recited no or naḥ is downstream of the identified nas and
does not control the rule in this edition. In particular we do not use
the alternative wording anotparaḥ. Vasu explicitly discontinues the
register restriction. No exclusion of secular compounds is made.
-/

structure Nas where
  w : Span
  source : String
  original : String
  substitute : String

/-- The result must give both the dental and retroflex realizations,
preserving every sound up to the target. Neither alone is a description
of the variation. -/
structure Variants where
  frame : Nas
  dental : List Letter
  retroflex : List Letter

def alternation (n : Nas) : Option (List Letter × List Letter) :=
  if soundPath n.w && Batch.B015.pradi.contains n.source &&
    n.substitute == "nas" && ["asmad","nāsikā"].contains n.original then
    some (n.w.emit .n,n.w.emit .«ṇ»)
  else none

def both (v : Variants) :=
  alternation v.frame == some (v.dental,v.retroflex)

def BothSpec (v : Variants) :=
  let n := v.frame
  Path n.w ∧ n.source ∈ Batch.B015.pradi ∧ n.substitute = "nas" ∧
    (n.original = "asmad" ∨ n.original = "nāsikā") ∧
    Keeps {n.w with out := v.dental} ∧ Changes {n.w with out := v.retroflex}

def pra (fromWord : String) : Variants :=
  ⟨⟨propose (lit .r) [lit .a],"pra",fromWord,"nas"⟩,
   [lit .r,lit .a,lit .n],[lit .r,lit .a,lit .«ṇ»]⟩

-- coverage: 8.4.28 | exactVariants | Locate the prādi trigger and both sides of the dental to retroflex alternation in nas, including nas from nāsikā.
-- reading: 8.4.28 | exactVariants | Vasu on bahulam as variation across usage, with the Nyāsa on prādi. This gives the domain and two forms of the alternation, without predicting the recitation of a particular passage. | Lexical analysis of the source containing the trigger, origin and identity of nas, actual connected sound interval and both proposed shapes. | https://brijs.github.io/ashtadhyayi-explorer/sutra/8.4.28/
theorem exactVariants : RuleExact "8.4.28" both BothSpec := by
  refine ⟨?_,⟨pra "asmad",by decide⟩,⟨pra "other",by decide⟩⟩
  intro v
  unfold both alternation BothSpec
  by_cases ht : v.frame.w.target = lit .n <;>
    simp [beq_iff_eq,sound_iff,Path,ht,Span.emit,Changes,Keeps,and_assoc] <;>
    simp only [@eq_comm _ v.dental, @eq_comm _ v.retroflex, imp_true_iff]

theorem nose : both (pra "nāsikā") = true ∧
    both {(pra "nāsikā") with retroflex := [lit .r,lit .a,lit .n]} = false := by decide

theorem blockedGap (xs ys : List Letter) :
    alternation ⟨propose (lit .r) (xs ++ lit .t :: ys),"pra","asmad","nas"⟩ = none := by
  have ht : (ClusterChanges.Unit.segment (lit .t)).clear = false := by decide
  simp [alternation,soundPath,propose,List.all_append,ht]

/-! ## 8.4.39

Use the Kāśikā enumeration, including tṛpnu, and the Nyāsa on
the locus of the prohibition. The analysis identifies the constituent
that contributed the proposed n, including a short-lived morpheme
such as the nu of tṛpnu. This lets the procedure distinguish a stem
preserved through vowel loss or substitution from a mere homonym.
For instance a kṣubh analysis without the formation kṣubhnā does
not suffice. In the two series of second members we use the second
series independently of naming, as in the Kāśikā list and its
discussion of parinandana. An inherited proposal is tested separately.

The two ācārya environments of the Nyāsa admit a choice. A regular
instrumental such as ācāryeṇa gets no such permission. The class is
open. Beyond the commentary's own list the lexical source supplies
headwords indexed by sense and the site of n, as for other open
gaṇas. We look up a citation by matching the whole headword, including
the position of the dental, against its two flanks. This is conditional
on lexical evidence, not a procedure for discovering new members.
-/

inductive Part where
  | formation (pastStems : List String)
  | verb (root affix : String)
  | second (first last : String) (name : Bool)
  | derivative (source suffix : String)
  | other
  deriving DecidableEq

/-- The historical stems are the successive forms of the constituent
bearing the n. First and last refer to compound members. In a suffix
derivation source is the base on which the suffix depends. -/
def named : List String := ["nandin","nandana","nagara"]
def later : List String := ["nartana","gahana","nandana","niveśa","nivāsa","agni","anūpa"]
def woods : List String := ["irikā","timira","samīra","kubera","hari","karmāra"]

def listed : Part → Bool
  | .formation ss => ss.any (["kṣubhnā","tṛpnu","nṛnamana"].contains ·)
  | .verb root affix => root == "nṛt" && affix == "yaṅ"
  | .second a b proper =>
    (a == "nṛ" && b == "namana") || (proper && named.contains b) ||
    later.contains b || (proper && b == "vana" && woods.contains a)
  | _ => false

def Listed : Part → Prop
  | .formation ss => "kṣubhnā" ∈ ss ∨ "tṛpnu" ∈ ss ∨ "nṛnamana" ∈ ss
  | .verb r s => r = "nṛt" ∧ s = "yaṅ"
  | .second a b proper =>
    (a = "nṛ" ∧ b = "namana") ∨
    (proper = true ∧ (b = "nandin" ∨ b = "nandana" ∨ b = "nagara")) ∨
    (b = "nartana" ∨ b = "gahana" ∨ b = "nandana" ∨ b = "niveśa" ∨
     b = "nivāsa" ∨ b = "agni" ∨ b = "anūpa") ∨
    (proper = true ∧ b = "vana" ∧ (a = "irikā" ∨ a = "timira" ∨
      a = "samīra" ∨ a = "kubera" ∨ a = "hari" ∨ a = "karmāra"))
  | _ => False

theorem listed_iff (p : Part) : listed p = true ↔ Listed p := by
  cases p with
  | formation ss =>
    simp only [listed,Listed,List.any_eq_true,List.contains_iff_mem,List.mem_cons,
      List.not_mem_nil,or_false]
    constructor
    · rintro ⟨s,hs,rfl | rfl | rfl⟩
      · exact .inl hs
      · exact .inr (.inl hs)
      · exact .inr (.inr hs)
    · rintro (h | h | h)
      · exact ⟨_,h,.inl rfl⟩
      · exact ⟨_,h,.inr (.inl rfl)⟩
      · exact ⟨_,h,.inr (.inr rfl)⟩
  | _ => simp [listed,Listed,woods,named,later,or_assoc,and_assoc]

structure BookEntry where
  sense : Nat
  word : List Letter
  index : Nat
  deriving DecidableEq

structure Veto where
  w : Span
  part : Part
  lexicon : List BookEntry := []
  sense : Nat := 0
  left : List Letter := []
  right : List Letter := []

def cited (q : Veto) :=
  q.lexicon.contains ⟨q.sense,q.left ++ [lit .n] ++ q.right,q.left.length⟩

def Cited (q : Veto) :=
  ∃ e ∈ q.lexicon, e.sense = q.sense ∧ e.index = q.left.length ∧
    e.word = q.left ++ lit .n :: q.right

theorem cited_iff (q : Veto) : cited q = true ↔ Cited q := by
  simp only [cited,List.contains_iff_mem,List.append_assoc,List.cons_append,List.nil_append,Cited]
  constructor
  · exact fun h => ⟨_,h,rfl,rfl,rfl⟩
  · rintro ⟨⟨s,w,i⟩,h,hs,hi,hw⟩
    simp only at hs hi hw
    subst s w i
    exact h

def teacher (q : Veto) :=
  [Part.derivative "ācārya" "ānuk",.derivative "ācāryabhoga" "kha"].contains q.part

def BothTeacher (q : Veto) :=
  q.part = .derivative "ācārya" "ānuk" ∨ q.part = .derivative "ācāryabhoga" "kha"

def veto (q : Veto) :=
  if teacher q then run q.w true .optional
  else run q.w (listed q.part || cited q) .forbidden

def VetoSpec (q : Veto) :=
  Path q.w ∧ ((BothTeacher q ∧ EitherForm q.w) ∨
    (¬BothTeacher q ∧ (Listed q.part ∨ Cited q) ∧ Keeps q.w))

private def churn : Veto :=
  {w := propose (lit .«ṣ») [lit .u,lit .bh] .n, part := .formation ["kṣubhnā","kṣubhnī"]}

-- coverage: 8.4.39 | exactVeto | Keep dental n throughout the kṣubhnā list, treating the two ācārya environments as variable and checking further lexical citations by sense and position.
-- reading: 8.4.39 | exactVeto | Kāśikā with Nyāsa on the kṣubhnā formation, the two ācārya cases and the open class. A local restriction on a proposed change. | Source to target span, historical formation or compound and suffix analysis of the affected site, additional gaṇa citations and focused headword, proposed output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.39.htm
theorem exactVeto : RuleExact "8.4.39" veto VetoSpec := by
  refine ⟨?_,⟨churn,by decide⟩,⟨{churn with part := .formation ["kṣobhana"]},by decide⟩⟩
  intro q
  have eqt : teacher q = true ↔ BothTeacher q := by simp [teacher,BothTeacher]
  by_cases h : BothTeacher q <;>
    simp [veto,VetoSpec,eqt,h,run_optional,run_forbidden,listed_iff,cited_iff]

theorem teacherLimit :
    let t : Veto := {w := propose (lit .r) [lit .y,.plain .aa] .n, part := .derivative "ācārya" "ānuk"}
    veto t = true ∧ veto {t with w := propose (lit .r) [lit .y,.plain .aa]} = true ∧
    veto {t with part := .derivative "ācārya" "ṭā",w := propose (lit .r) [lit .y,lit .e] .n} = false := by
  decide

theorem forestLimit :
    listed (.second "irikā" "vana" true) = true ∧
    listed (.second "irikā" "vana" false) = false ∧
    listed (.second "other" "vana" true) = false := by decide

end Panini.Certified.NasalExceptions
