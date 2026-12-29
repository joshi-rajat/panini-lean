import Panini.Certified.CaseRetention
import Panini.Batch.B145
import Panini.Table
import Panini.Batch.B147

/-!
# First-member changes and the boundary before an uttarapada

Kāśikā on the individual sūtras in the Puṣpā edition
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/ .
The headings and examples in the additional Nyāsa references identify
the passages even where their printed numbers are offset by one.

All tests are at an analysed immediate junction. A nested compound
can contribute many such junctions. The formation, lexical identities
including homonyms, syntactic readings, sense and derivational history
are supplied. They need not be inferred from the written form.
The rules do not license formation of the compound itself. The outputs
are local morphological edits, before the next sound changes. Keys use
unaccented IAST except when a particular substitute specifies an accent.

Each result belongs to the numbered ground. A failed guard gives no
result on that ground. The general rules operate before their separate
exceptions. For example the grant of 6.3.21 is relaxed by 6.3.22.
An optional rule offers both permitted outcomes. The separately proposed
supplements of the commentary are excluded unless stated explicitly.
-/

namespace Panini.Certified.WordJoins

open Panini.Batch
open B145 (Role)

abbrev Cell := CaseRetention.Query

/-- The case and number of the internal ending are in cell. The two
role classifications are independent. They cover kinship and learning,
including priestly relations. -/
structure Genitive where
  cell : Cell
  first : Role := .other
  second : Role := .other
  abuse : Bool := false

def issue (test : Genitive → Bool) (m : CaseRetention.Mode) (q : Genitive) :=
  CaseRetention.atMember .gen (fun _ => test q) m q.cell

def AtGenitive (q : Genitive) := CaseRetention.At q.cell .gen

private theorem issue_iff (test : Genitive → Bool) (m : CaseRetention.Mode) (q : Genitive) :
    issue test m q = true ↔ AtGenitive q ∧ test q ∧ CaseRetention.Effect q.cell m := by
  have h : CaseRetention.internalSite q.cell.f = true ↔ CaseRetention.Internal q.cell.f := by
    cases e : q.cell.f.atSite <;> simp [CaseRetention.internalSite, CaseRetention.Internal, e]
  cases m <;>
    simp [issue,CaseRetention.atMember,CaseRetention.run,CaseRetention.choices,AtGenitive,
      CaseRetention.At,h,CaseRetention.Effect,CaseRetention.EitherForm,CaseRetention.Deleted,
      CaseRetention.Retained,B063.readSupIff,and_assoc]

private def slot (a b : String) (keep : Bool := true) : Cell :=
  {f := {left := {key := a}, right := {key := b}}, row := .gen,
   out := if keep then some "ṅas" else none}

def Insult (q : Genitive) :=
  AtGenitive q ∧ q.abuse ∧ CaseRetention.Retained q.cell

private def thief : Genitive := {cell := slot "caura" "kula",abuse := true}

-- coverage: 6.3.21 | exactInsult | Retain genitive sup in an expression of abuse.
-- reading: 6.3.21 | exactInsult | Kāśikā before the putra option and independent of the additional lexical proposals. | Compound junction, internal sup cell and invective use of the compound. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactInsult : RuleExact "6.3.21" (issue Genitive.abuse .preserve) Insult := by
  constructor
  · intro q
    simp only [issue_iff, Insult, CaseRetention.Effect]
  · exact ⟨thief,by decide⟩
  · exact ⟨{thief with abuse := false},by decide⟩

def sonInsult (q : Genitive) := q.abuse && q.cell.f.right.key == "putra"

def SonInsult (q : Genitive) :=
  AtGenitive q ∧ q.abuse ∧ q.cell.f.right.key = "putra" ∧ CaseRetention.EitherForm q.cell

-- coverage: 6.3.22 | exactSon | Allow both retention and luk of the genitive in abuse before putra.
-- reading: 6.3.22 | exactSon | Kāśikā limits this change of modality to the invective sense. | Compound, internal sup, following word and invective use. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactSon : RuleExact "6.3.22" (issue sonInsult .optional) SonInsult := by
  constructor
  · intro q
    simp [issue_iff,sonInsult,SonInsult,CaseRetention.Effect,and_assoc]
  · exact ⟨{cell := slot "dāsī" "putra" false,abuse := true},by decide⟩
  · exact ⟨{cell := slot "brāhmaṇī" "putra"},by decide⟩

def Relation (x : Role) := x = .learning ∨ x = .kin

private theorem role_iff (x : Role) : (x != .other) = true ↔ Relation x := by
  cases x <;> simp [Relation]

def FinalR (s : String) := ∃ xs, s.toList = xs ++ ['ṛ']

private theorem r_iff (s : String) : B145.finalR s = true ↔ FinalR s := by
  simp [B145.finalR,FinalR,List.getLast?_eq_some_iff]

def relation (q : Genitive) :=
  B145.related ⟨q.cell.f.left.key,q.first⟩ ⟨q.cell.f.right.key,q.second⟩

def RelationPair (q : Genitive) :=
  FinalR q.cell.f.left.key ∧ Relation q.first ∧ Relation q.second

private theorem relation_iff (q : Genitive) : relation q = true ↔ RelationPair q := by
  simp only [relation,B145.related,Bool.and_eq_true,r_iff,role_iff,RelationPair,and_assoc]

def Linked (q : Genitive) :=
  AtGenitive q ∧ RelationPair q ∧ CaseRetention.Retained q.cell

private def pupil : Genitive :=
  {cell := slot "pitṛ" "antevāsin", first := .kin, second := .learning}

-- coverage: 6.3.23 | exactRelations | Preserve genitive sup of a final-ṛ relation word before another relation word.
-- reading: 6.3.23 | exactRelations | Kāśikā requires both members to denote a kinship or learning relationship, allowing the classes to differ. | Compound, internal sup, lexical stem and role of each member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactRelations : RuleExact "6.3.23" (issue relation .preserve) Linked := by
  constructor
  · intro q
    simp only [issue_iff,relation_iff,Linked,CaseRetention.Effect]
  · exact ⟨pupil,by decide⟩
  · exact ⟨{cell := slot "pitṛ" "dhana",first := .kin},by decide⟩

/-- Svasṛ and pati in 6.3.24 are the kin terms sister and husband.
The Kāśikā requires the relation reading on the first member.
Their alternatives precede the separate ṣatva rules. -/
def kin (q : Genitive) :=
  B145.finalR q.cell.f.left.key && q.first != .other &&
    B145.specialKin q.cell.f.right.key && q.second == .kin

def Kin (q : Genitive) :=
  AtGenitive q ∧ FinalR q.cell.f.left.key ∧ Relation q.first ∧
    (q.cell.f.right.key = "svasṛ" ∨ q.cell.f.right.key = "pati") ∧
    q.second = .kin ∧ CaseRetention.EitherForm q.cell

-- coverage: 6.3.24 | exactKin | Allow either genitive treatment before svasṛ or pati with a final-ṛ relation term.
-- reading: 6.3.24 | exactKin | Kāśikā specific option for the two kin terms before any later retroflexion. | Lexical identity and role of both members, compound and internal sup. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactKin : RuleExact "6.3.24" (issue kin .optional) Kin := by
  constructor
  · intro q
    simp only [issue_iff,kin,B145.specialKin,Bool.and_eq_true,r_iff,role_iff,
      Bool.or_eq_true,beq_iff_eq,Kin,CaseRetention.Effect,and_assoc]
  · exact ⟨{cell := slot "mātṛ" "svasṛ" false,first := .kin,second := .kin},by decide⟩
  · exact ⟨{cell := slot "bhoktṛ" "svasṛ",second := .kin},by decide⟩

/-!
## Coordinate compounds

The next rules replace material of the first member. Its current form
is segmented into phonemes independently of its lexical key. This keeps
āgni distinct from agni in a derivative. A local result includes the n
of ānaṅ. The ṅ is a marker, but n is subject to later deletion under
8.2.7 and prevents r-paratva. The exceptional final s of divas is
flagged as protected against ru. No saṃhitā changes are made here.
See the Nyāsa at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.25.htm ,
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.26.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.30.htm .
-/
structure Pair where
  left : String
  right : String
  current : List String
  kind : CaseRetention.Kind := .dvandva
  first : Role := .other
  second : Role := .other
  godLeft : Bool := false
  godRight : Bool := false
  customary : Bool := false
  recipients : List (List String) := []
  rightVrddhi : Bool := false

structure Change where
  p : Pair
  result : List String
  protectedS : Bool := false

def edit (test : Pair → Bool) (tail : List String) (q : Change) :=
  q.p.kind == .dvandva && test q.p && !q.p.current.isEmpty &&
    (q.result,q.protectedS) == (q.p.current.dropLast ++ tail,false)

def Changed (q : Change) (tail : List String) :=
  ∃ xs y, q.p.current = xs ++ [y] ∧ q.result = xs ++ tail ∧ q.protectedS = false

private theorem edit_iff (test : Pair → Bool) (tail : List String) (q : Change) :
    edit test tail q = true ↔ q.p.kind = .dvandva ∧ test q.p ∧ Changed q tail := by
  simp only [edit, Bool.and_eq_true,beq_iff_eq,Prod.mk.injEq,Changed,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h,hr,hp⟩
    have he : q.p.current ≠ [] := by simpa using h
    exact ⟨_,q.p.current.getLast he,(List.dropLast_concat_getLast he).symm,hr,hp⟩
  · rintro ⟨xs,y,h,hr,hp⟩
    simp [h,hr,hp]

def linked (p : Pair) :=
  B145.related ⟨p.left,p.first⟩ ⟨p.right,p.second⟩ &&
    (B145.finalR p.right || p.right == "putra")

def Paired (q : Change) :=
  q.p.kind = .dvandva ∧ FinalR q.p.left ∧ Relation q.p.first ∧ Relation q.p.second ∧
    (FinalR q.p.right ∨ q.p.right = "putra") ∧ Changed q ["ā","n"]

private def father : Pair :=
  {left := "pitṛ",right := "putra",current := ["p","i","t","ṛ"],first := .kin,second := .kin}

-- coverage: 6.3.25 | exactPaired | Replace the final ṛ in a relation dvandva by ān before another ṛ stem or putra.
-- reading: 6.3.25 | exactPaired | Kāśikā with the Nyāsa putra continuation and the actual pre-deletion n of ānaṅ. | Compound type, relation words, lexical finals and current phoneme sequence. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactPaired : RuleExact "6.3.25" (edit linked ["ā","n"]) Paired := by
  constructor
  · intro q
    simp only [edit_iff,linked,B145.related,Paired,Bool.and_eq_true,role_iff,r_iff,
      Bool.or_eq_true,beq_iff_eq,and_assoc]
  · exact ⟨{p := father, result := ["p","i","t","ā","n"]},by decide⟩
  · exact ⟨{p := {father with right := "pitāmaha"}, result := ["p","i","t","ā","n"]},by decide⟩

/-- Each recipient list is attached to a single offering in a mantra.
The other route uses the traditional close association in ordinary
usage. Neither route follows from the mere presence of two gods. -/
def gods (p : Pair) :=
  p.godLeft && p.godRight &&
    (p.customary || p.recipients.any fun r => r.contains p.left && r.contains p.right)

def Gods (p : Pair) :=
  p.godLeft ∧ p.godRight ∧ (p.customary ∨
    ∃ r ∈ p.recipients, p.left ∈ r ∧ p.right ∈ r)

private theorem gods_iff (p : Pair) : gods p = true ↔ Gods p := by
  simp [gods,Gods,and_assoc]

def Deities (q : Change) :=
  q.p.kind = .dvandva ∧ Gods q.p ∧ q.p.left ≠ "vāyu" ∧ q.p.right ≠ "vāyu" ∧
    Changed q ["ā","n"]

def allowedGods (p : Pair) := gods p && ![p.left,p.right].contains "vāyu"

private def ritual (x y : String) (s : List String) : Pair :=
  {left := x, right := y, current := s, godLeft := true, godRight := true,
   recipients := [[x,y]]}

private def indra := ritual "indra" "varuṇa" ["i","n","d","r","a"]
private def agni := ritual "agni" "soma" ["a","g","n","i"]

-- coverage: 6.3.26 | exactGods | Supply ān at the end of the first deity in an established pair unless either is Vāyu.
-- reading: 6.3.26 | exactGods | Kāśikā ordinary association or co-recipients of one offering. Includes the Vāyu veto before the separate lexical substitutions. | Dvandva analysis, deity identities, ordinary association, recipients per offering and current first stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactGods : RuleExact "6.3.26" (edit allowedGods ["ā","n"]) Deities := by
  constructor
  · intro q
    simp [edit_iff,allowedGods,gods_iff,Deities,← Bool.not_eq_true,not_or,
      eq_comm (a := "vāyu"),and_assoc]
  · exact ⟨{p := indra,result := ["i","n","d","r","ā","n"]},by decide⟩
  · exact ⟨{p := {indra with recipients := [["indra"],["varuṇa"]]},
            result := ["i","n","d","r","ā","n"]},by decide⟩

def fire (p : Pair) := gods p && p.left == "agni"

def Fire (p : Pair) := Gods p ∧ p.left = "agni"

private theorem fire_iff (p : Pair) : fire p = true ↔ Fire p := by
  simp [fire,Fire,gods_iff]

def longI (p : Pair) := fire p && ["soma","varuṇa"].contains p.right

def LongI (q : Change) :=
  q.p.kind = .dvandva ∧ Fire q.p ∧
    (q.p.right = "soma" ∨ q.p.right = "varuṇa") ∧ Changed q ["ī"]

-- coverage: 6.3.27 | exactAgni | Replace Agni’s final by ī before Soma or Varuṇa in a deity pair.
-- reading: 6.3.27 | exactAgni | Kāśikā exception to ānaṅ before the later vṛddhi provision and separate ṣatva. | Dvandva and deity analysis, lexical keys, association or offering recipients and segmented stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactAgni : RuleExact "6.3.27" (edit longI ["ī"]) LongI := by
  constructor
  · intro q
    simp [edit_iff,longI,LongI,fire_iff,and_assoc]
  · exact ⟨{p := agni,result := ["a","g","n","ī"]},by decide⟩
  · exact ⟨{p := {agni with godRight := false}, result := ["a","g","n","ī"]},by decide⟩

def shortI (p : Pair) := fire p && p.rightVrddhi && p.right != "viṣṇu"

def ShortI (q : Change) :=
  q.p.kind = .dvandva ∧ Fire q.p ∧ q.p.rightVrddhi ∧
    q.p.right ≠ "viṣṇu" ∧ Changed q ["i"]

private def grade (s : String) : Pair :=
  {ritual "agni" s ["ā","g","n","i"] with rightVrddhi := true}

-- coverage: 6.3.28 | exactShortAgni | Set Agni’s final to short i when the following deity has undergone vṛddhi, except Viṣṇu.
-- reading: 6.3.28 | exactShortAgni | Kāśikā with its Viṣṇu exclusion. The short i supersedes both ānaṅ and long ī, even away from Soma and Varuṇa. | Deity pair and ritual or ordinary association, lexical keys, current first stem and actual vṛddhi of the second. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactShortAgni : RuleExact "6.3.28" (edit shortI ["i"]) ShortI := by
  constructor
  · intro q
    simp [edit_iff,shortI,ShortI,fire_iff,and_assoc]
  · exact ⟨{p := grade "marut",result := ["ā","g","n","i"]},by decide⟩
  · exact ⟨{p := grade "viṣṇu",result := ["ā","g","n","i"]},by decide⟩

def whole (src : String) (options : List (List String × Bool)) (q : Change) :=
  q.p.kind == .dvandva && gods q.p && q.p.left == src &&
    options.contains (q.result,q.protectedS)

def FromGod (q : Change) (src : String) :=
  q.p.kind = .dvandva ∧ Gods q.p ∧ q.p.left = src

private theorem whole_iff (src : String) (ops : List (List String × Bool)) (q : Change) :
    whole src ops q = true ↔ FromGod q src ∧ (q.result,q.protectedS) ∈ ops := by
  simp [whole,FromGod,gods_iff,and_assoc]

def sky := (["d","y","ā","v","ā"],false)
def dawn := (["u","ṣ","ā","s","ā"],false)

def Sky (q : Change) :=
  FromGod q "div" ∧ q.result = ["d","y","ā","v","ā"] ∧ q.protectedS = false

private def heavens (s : String) := ritual "div" s ["d","i","v"]

-- coverage: 6.3.29 | exactSky | Supply dyāvā for the whole stem div as first member of a deity pair.
-- reading: 6.3.29 | exactSky | Kāśikā general substitution before the additional Pṛthivī option. | Compound type, deity keys and customary association or recipients of each offering. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactSky : RuleExact "6.3.29" (whole "div" [sky]) Sky := by
  constructor
  · intro q
    simp [whole_iff,sky,Sky]
  · exact ⟨{p := heavens "bhūmi",result := sky.1},by decide⟩
  · exact ⟨{p := heavens "bhūmi",result := ["d","i","v","ā"]},by decide⟩

def earth (q : Change) :=
  q.p.right == "pṛthivī" && whole "div" [sky,(["d","i","v","a","s"],true)] q

def Earth (q : Change) :=
  q.p.right = "pṛthivī" ∧ FromGod q "div" ∧
   ((q.result = ["d","y","ā","v","ā"] ∧ q.protectedS = false) ∨
    (q.result = ["d","i","v","a","s"] ∧ q.protectedS = true))

-- coverage: 6.3.30 | exactEarth | Admit divas with protected final s alongside dyāvā before Pṛthivī.
-- reading: 6.3.30 | exactEarth | Kāśikā takes the final a of the instruction as indicating that s is unchanged by later ru. | Dvandva, deity keys, association or ritual evidence, candidate phonemes and protection status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactEarth : RuleExact "6.3.30" earth Earth := by
  constructor
  · intro q
    simp [earth,whole_iff,sky,Earth]
  · exact ⟨{p := heavens "pṛthivī",result := ["d","i","v","a","s"],protectedS := true},by decide⟩
  · exact ⟨{p := heavens "pṛthivī",result := ["d","i","v","a","s"]},by decide⟩

def Dawn (q : Change) :=
  FromGod q "uṣas" ∧ q.result = ["u","ṣ","ā","s","ā"] ∧ q.protectedS = false

private def morning := ritual "uṣas" "nakta" ["u","ṣ","a","s"]

-- coverage: 6.3.31 | exactDawn | Replace the whole first member uṣas with uṣāsā in a deity pair.
-- reading: 6.3.31 | exactDawn | Kāśikā iṣṭa form with both long vowels, independent of the preceding Pṛthivī context. | Dvandva, deity lexemes, ordinary or ritual association and candidate substitute. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactDawn : RuleExact "6.3.31" (whole "uṣas" [dawn]) Dawn := by
  constructor
  · intro q
    simp [whole_iff,dawn,Dawn]
  · exact ⟨{p := morning,result := dawn.1},by decide⟩
  · exact ⟨{p := morning,result := ["u","ṣ","a","s","ā"]},by decide⟩

theorem divinityControls :
    edit allowedGods ["ā","n"]
      {p := ritual "agni" "vāyu" agni.current,result := ["a","g","n","ā","n"]} = false ∧
    earth {p := heavens "pṛthivī",result := sky.1} = true ∧
    edit shortI ["i"]
      {p := {grade "indra" with rightVrddhi := false},result := ["ā","g","n","i"]} = false := by decide

/-!
## Puṃvat, the masculine counterpart

A lexical record gives attestations of each lexeme as masculine
under particular grounds for applying the word. The Sanskrit term
is pravṛttinimitta. Two senses may share the same feminine spelling
and differ in whether a corresponding masculine exists. The record
returns full stems, so a change such as enī to eta can affect more than
the final vowel. The gender, ūṅ, member reference and the affix or
compound analysis are independent inputs.

The priyādi list of B145 is that of the Puṣpā text. The suffix
enumeration below follows the parigaṇana in this same text, including
thamu at 5.3.24 and both items from 5.4.41. The Nyāsa discusses other
accounts. Neither an unrestricted numerical range nor a test for an
affix ending the next member is used.
-/

inductive Kind where
  | tatpurusa | karmadharaya | bahuvrihi | avyayibhava | dvandva | other
  deriving DecidableEq

inductive Site where
  | member (k : Kind)
  | affix (key : String)
  | outside
  deriving DecidableEq

def inside : Site → Bool
  | .member _ => true
  | _ => false

def Inside (s : Site) := ∃ k, s = .member k

private theorem inside_iff (s : Site) : inside s = true ↔ Inside s := by
  cases s <;> simp [inside,Inside]

structure Feminine where
  form : String
  feminine : Bool := true
  ung : Bool := false
  basis : Nat := 0
  masculine : List (Nat × String)
  site : Site
  next : String := ""
  firstRef : Nat := 0
  nextRef : Nat := 0
  nextFeminine : Bool := false
  principalOrdinal : Bool := false

structure FQuery where
  f : Feminine
  result : String

def males (f : Feminine) :=
  (f.masculine.filter fun e => e.1 == f.basis).map Prod.snd

def masculine (test : Feminine → Bool) (q : FQuery) :=
  q.f.feminine && !q.f.ung && test q.f && (males q.f).contains q.result

def Equivalent (q : FQuery) :=
  q.f.feminine ∧ q.f.ung = false ∧ (q.f.basis,q.result) ∈ q.f.masculine

private theorem male_iff (f : Feminine) (s : String) :
    s ∈ males f ↔ (f.basis,s) ∈ f.masculine := by
  simp [males]

private theorem masc_iff (test : Feminine → Bool) (q : FQuery) :
    masculine test q = true ↔ Equivalent q ∧ test q.f := by
  simp [masculine,Equivalent,male_iff,and_assoc,and_left_comm,and_comm]

def agreement (f : Feminine) :=
  inside f.site && f.firstRef == f.nextRef && f.nextFeminine &&
    !f.principalOrdinal && !B145.priyadi.contains f.next

def Agreement (q : FQuery) :=
  Equivalent q ∧ Inside q.f.site ∧ q.f.firstRef = q.f.nextRef ∧
  q.f.nextFeminine ∧ q.f.principalOrdinal = false ∧ q.f.next ∉ B145.priyadi

private def wife : Feminine :=
  {form := "darśanīyā",masculine := [(0,"darśanīya")],site := .member .bahuvrihi,
   next := "bhāryā",nextFeminine := true}

-- coverage: 6.3.34 | exactAgreement | Use the corresponding masculine before a coreferential feminine member outside principal ordinals and priyādi.
-- reading: 6.3.34 | exactAgreement | Kāśikā with the principal-ordinal qualification and Puṣpā priyādi list, excluding ūṅ and requiring the same lexical sense. | Gender, formation, shared reference, ordinal status, member key and masculine attestations by sense. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactAgreement : RuleExact "6.3.34" (masculine agreement) Agreement := by
  constructor
  · intro q
    simp [masc_iff,agreement,Agreement,inside_iff,← Bool.not_eq_true,and_assoc]
  · exact ⟨⟨wife,"darśanīya"⟩,by decide⟩
  · exact ⟨⟨{wife with nextRef := 1},"darśanīya"⟩,by decide⟩

def enumerated := ["tral","tasil","tarap","tamap","caraṭ","jātīyar","kalpap",
  "deśya","deśīyar","rūpap","pāśap","thamu","thāl","dā","rhil","til","tātil"]

def tas (f : Feminine) :=
  match f.site with
  | .affix a => enumerated.contains a
  | _ => false

def Tas (q : FQuery) :=
  Equivalent q ∧ ∃ a ∈ enumerated, q.f.site = .affix a

private def sharp (a : String) : Feminine :=
  {form := "paṭvī",masculine := [(0,"paṭu")],site := .affix a}

-- coverage: 6.3.35 | exactTas | Supply the masculine counterpart before the seventeen enumerated affixes.
-- reading: 6.3.35 | exactTas | Kāśikā Puṣpā parigaṇana including thamu, til and tātil, before the prohibitions and excluding distinct supplemental clauses. | Feminine analysis and ūṅ status, lexical matches by sense, following affix in technical citation form. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactTas : RuleExact "6.3.35" (masculine tas) Tas := by
  constructor
  · intro q
    cases h : q.f.site <;> simp [masc_iff,tas,Tas,h]
  · exact ⟨⟨sharp "caraṭ","paṭu"⟩,by decide⟩
  · exact ⟨⟨sharp "kṛtvasuc","paṭu"⟩,by decide⟩

def manin (f : Feminine) := inside f.site && f.next == "mānin"
def Manin (f : Feminine) := Inside f.site ∧ f.next = "mānin"

private theorem manin_iff (f : Feminine) : manin f = true ↔ Manin f := by
  simp [manin,Manin,inside_iff]

def thinks (f : Feminine) := f.site == .affix "kyaṅ" || manin f

def Thinks (q : FQuery) :=
  Equivalent q ∧ (q.f.site = .affix "kyaṅ" ∨ Manin q.f)

private def conceited : Feminine :=
  {wife with next := "mānin", nextFeminine := false, nextRef := 1}

-- coverage: 6.3.36 | exactManin | Supply the masculine before affix kyaṅ or following member mānin.
-- reading: 6.3.36 | exactManin | Kāśikā retaining the common-sense and ūṅ conditions while dispensing with gender and coreference tests on mānin. | Feminine source, lexical correspondences by sense and affix versus member analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactManin : RuleExact "6.3.36" (masculine thinks) Thinks := by
  constructor
  · intro q
    simp [masc_iff,thinks,Thinks,manin_iff]
  · exact ⟨⟨conceited,"darśanīya"⟩,by decide⟩
  · exact ⟨⟨{conceited with basis := 2},"darśanīya"⟩,by decide⟩

theorem masculineContrasts :
    masculine agreement ⟨{wife with next := "priyā"},"darśanīya"⟩ = false ∧
    masculine agreement ⟨{wife with principalOrdinal := true},"darśanīya"⟩ = false ∧
    masculine agreement ⟨conceited,"darśanīya"⟩ = false ∧
    masculine thinks ⟨{form := "enī",masculine := [(0,"eta")],site := .affix "kyaṅ"},"eta"⟩ = true ∧
    masculine tas ⟨{sharp "caraṭ" with ung := true},"paṭu"⟩ = false := by decide

/-!
### Blocking a proposed masculine stem

The prohibitions concern an actual proposal, represented by a
candidate masculine stem and the analysis that would produce it.
The first three routes are checked with the operations just proved.
For the separate additions under 6.3.35 we also check the input to
the taddhita route, its suffix and sense. We follow the Nyāsa's
apatya reading of the ḍha exception, and the specific ṭhak and chas
of bhavat in 4.2.115. A block here restores exactly the feminine.
Reinstatement under 6.3.42 remains a distinct step.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.35.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.39.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.41.htm
-/

inductive Meaning where
  | many | few | quality | other
  deriving DecidableEq

inductive Secondary where
  | dyed | material | other
  deriving DecidableEq

/-- origin is the derivational source of a penultimate k. Secondary
classifies the innermost relevant taddhita of the feminine base, and
marks lists the markers of that suffix. The suffix at the outer edge
of the feminine is a separate input in the proposed formation. -/
structure History where
  proposal : FQuery
  additional : Bool := false
  outerTaddhita : Bool := false
  meaning : Meaning := .other
  bha : Bool := false
  descendant : Bool := false
  origin : B145.Origin := .other
  name : Bool := false
  ordinal : Bool := false
  secondary : Option Secondary := none
  marks : List String := []
  svanga : Bool := false
  jati : Bool := false
  out : String

def extension (h : History) (f : Feminine) :=
  h.outerTaddhita &&
  match f.site with
  | .affix a =>
    (a == "śas" && [Meaning.many,.few].contains h.meaning) ||
    (["tva","tal"].contains a && h.meaning == .quality) ||
    (h.bha && !("ḍh".toList.isPrefixOf a.toList && h.descendant)) ||
    (f.form == "bhavatī" && ["ṭhak","chas"].contains a)
  | _ => false

def Extension (h : History) (f : Feminine) :=
  h.outerTaddhita ∧ ∃ a, f.site = .affix a ∧
    ((a = "śas" ∧ (h.meaning = .many ∨ h.meaning = .few)) ∨
     ((a = "tva" ∨ a = "tal") ∧ h.meaning = .quality) ∨
     (h.bha ∧ ¬("ḍh".toList.isPrefixOf a.toList ∧ h.descendant)) ∨
     (f.form = "bhavatī" ∧ (a = "ṭhak" ∨ a = "chas")))

private theorem extension_iff (h : History) (f : Feminine) :
    extension h f = true ↔ Extension h f := by
  cases k : f.site <;> simp [extension,Extension,k,or_assoc,← Bool.not_eq_true]
  cases h.descendant <;> simp

def prior (h : History) :=
  if h.additional then masculine (extension h) h.proposal else
    masculine agreement h.proposal || masculine tas h.proposal || masculine thinks h.proposal

def Prior (h : History) :=
  (h.additional = true ∧ Equivalent h.proposal ∧ Extension h h.proposal.f) ∨
  (h.additional = false ∧ (Agreement h.proposal ∨ Tas h.proposal ∨ Thinks h.proposal))

private theorem prior_iff (h : History) : prior h = true ↔ Prior h := by
  cases k : h.additional
  · simp [prior,Prior,k,exactAgreement.iff_spec,exactTas.iff_spec,exactManin.iff_spec,or_assoc]
  · simp [prior,Prior,k,masc_iff,extension_iff]

def veto (cause : History → Bool) (h : History) :=
  prior h && cause h && h.out == h.proposal.f.form

def Restored (h : History) := Prior h ∧ h.out = h.proposal.f.form

private theorem veto_iff (cause : History → Bool) (h : History) :
    veto cause h = true ↔ Restored h ∧ cause h := by
  simp [veto,Restored,prior_iff,and_assoc,and_left_comm,and_comm]

private def proposed (f m : String) : History :=
  {proposal := ⟨{wife with form := f,masculine := [(0,m)]},m⟩, out := f}

def penultimate (h : History) :=
  h.proposal.f.form.toList.dropLast.getLast? == some 'k' && h.origin != .other

def Penultimate (h : History) :=
  Restored h ∧ (∃ xs, h.proposal.f.form.toList.dropLast = xs ++ ['k']) ∧
    (h.origin = .vu ∨ h.origin = .taddhita)

private def cook : History := {proposed "pācikā" "pācaka" with origin := .vu}

-- coverage: 6.3.37 | exactPenultimate | Withdraw puṃvat and restore the feminine when penultimate k belongs to vu or a taddhita.
-- reading: 6.3.37 | exactPenultimate | Kāśikā with the explicit source restriction, excluding an unrelated k, before 6.3.42. | Proposed masculine with sense and formation history, feminine spelling and derivational source of k. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactPenultimate : RuleExact "6.3.37" (veto penultimate) Penultimate := by
  constructor
  · intro h
    cases e : h.origin <;> simp [veto_iff,penultimate,Penultimate,e,List.getLast?_eq_some_iff]
  · exact ⟨cook,by decide⟩
  · exact ⟨proposed "pākā" "pāka",by decide⟩

def fixedUse (h : History) := h.name || h.ordinal

def FixedUse (h : History) := Restored h ∧ (h.name ∨ h.ordinal)

-- coverage: 6.3.38 | exactFixedUse | Restore a name or an ordinal feminine in place of proposed puṃvat.
-- reading: 6.3.38 | exactFixedUse | Kāśikā on the first feminine, independent of the distinct ordinal restriction on the second member. | Masculine proposal checked in its formation, name and ordinal use of the source. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactFixedUse : RuleExact "6.3.38" (veto fixedUse) FixedUse := by
  constructor
  · intro h
    simp [veto_iff,fixedUse,FixedUse]
  · exact ⟨{proposed "dattā" "datta" with name := true},by decide⟩
  · exact ⟨{proposed "pañcamī" "pañcama" with ordinal := true,out := "pañcama"},by decide⟩

def vrddhi (h : History) := h.secondary == some .other &&
    h.marks.any (["ñ","ṇ","k"].contains ·)

def Vrddhi (h : History) :=
  Restored h ∧ (∃ s, h.secondary = some s ∧ s ≠ .dyed ∧ s ≠ .material) ∧
    ("ñ" ∈ h.marks ∨ "ṇ" ∈ h.marks ∨ "k" ∈ h.marks)

private def mathura : History :=
  {proposed "māthurī" "māthura" with secondary := some .other,marks := ["ṇ"]}

-- coverage: 6.3.39 | exactVrddhi | Restore a feminine derived by vṛddhi-marked taddhita except in dye and material-product senses.
-- reading: 6.3.39 | exactVrddhi | Nyāsa reads vṛddhinimitta as an internal ñ, ṇ or k marker. Mere presence of a long vowel is insufficient. | Masculine proposal, source taddhita sense and marker inventory of that suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactVrddhi : RuleExact "6.3.39" (veto vrddhi) Vrddhi := by
  constructor
  · intro h
    have hs : (h.secondary = some .other) ↔
        ∃ s, h.secondary = some s ∧ s ≠ .dyed ∧ s ≠ .material := by
      cases h.secondary with
      | none => simp
      | some s => cases s <;> simp
    simp [veto_iff,vrddhi,Vrddhi,← hs,and_or_left,exists_or]
  · exact ⟨mathura,by decide⟩
  · exact ⟨{mathura with secondary := some .dyed},by decide⟩

def longBody (h : History) :=
  h.svanga && h.proposal.f.form.toList.getLast? == some 'ī' && !manin h.proposal.f

def LongBody (h : History) :=
  Restored h ∧ h.svanga ∧ (∃ xs, h.proposal.f.form.toList = xs ++ ['ī']) ∧ ¬Manin h.proposal.f

-- coverage: 6.3.40 | exactLongBody | Restore a feminine ending in ī after svāṅga except before mānin.
-- reading: 6.3.40 | exactLongBody | Kāśikā takes the vowel after the body term, so final ā alone does not suffice. | Proposed masculine, final feminine spelling, immediate body-part base analysis and following item. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactLongBody : RuleExact "6.3.40" (veto longBody) LongBody := by
  constructor
  · intro h
    simp [veto_iff,longBody,LongBody,List.getLast?_eq_some_iff,← Bool.not_eq_true,manin_iff,and_assoc]
  · exact ⟨{proposed "dīrghakeśī" "dīrghakeśa" with svanga := true},by decide⟩
  · exact ⟨{proposed "akeśā" "akeśa" with svanga := true},by decide⟩

def classWord (h : History) := h.jati && !manin h.proposal.f && !h.additional

def ClassWord (h : History) :=
  Restored h ∧ h.jati ∧ ¬Manin h.proposal.f ∧ h.additional = false

private def classExample : History := {proposed "kaṭhī" "kaṭha" with jati := true}

-- coverage: 6.3.41 | exactClass | Block the ordinary masculine treatment of a jāti feminine except before mānin.
-- reading: 6.3.41 | exactClass | Kāśikā drops the ī test. The inhibition does not extend to the supplemental puṃvat proposals. | Actual proposed masculine, technical jāti status, proposal provenance and mānin context. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactClass : RuleExact "6.3.41" (veto classWord) ClassWord := by
  constructor
  · intro h
    simp [veto_iff,classWord,ClassWord,← Bool.not_eq_true,manin_iff,and_assoc]
  · exact ⟨classExample,by decide⟩
  · exact ⟨{classExample with proposal :=
      ⟨{classExample.proposal.f with next := "mānin"},"kaṭha"⟩},by decide⟩

private def herd : History :=
  {proposal := ⟨{form := "hastinī",masculine := [(0,"hastin")],site := .affix "ṭhak"},"hastin"⟩,
   additional := true,bha := true,outerTaddhita := true,jati := true,out := "hastinī"}

theorem classControl : prior herd = true ∧ veto classWord herd = false := by decide

def reaffirm (f : Feminine) :=
  ([.member .karmadharaya, .affix "jātīyar", .affix "deśīyar"] : List Site).contains f.site

def Reaffirm (q : FQuery) :=
  Equivalent q ∧ (q.f.site = .member .karmadharaya ∨ q.f.site = .affix "jātīyar" ∨
    q.f.site = .affix "deśīyar")

private def properName : Feminine :=
  {form := "dattā", masculine := [(0,"datta")], site := .affix "jātīyar"}

-- coverage: 6.3.42 | exactReaffirm | Use the corresponding masculine in a karmadhāraya or directly before jātīyar or deśīyar.
-- reading: 6.3.42 | exactReaffirm | Kāśikā reassertion even in the prohibition classes, keeping the same-sense and ūṅ requirements. | Gender, ūṅ, corresponding attested masculine stems and exact compound type or affix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactReaffirm : RuleExact "6.3.42" (masculine reaffirm) Reaffirm := by
  constructor
  · intro q
    simp [masc_iff,reaffirm,Reaffirm]
  · exact ⟨⟨properName,"datta"⟩,by decide⟩
  · exact ⟨⟨{properName with site := .affix "deśya"},"datta"⟩,by decide⟩

/-!
### Shortening before the gha group

The word in focus is now represented as an arbitrary preceding part
and the final sound. In normalized IAST a vowel character anywhere
in the preceding part suffices to establish another syllable. This
does not count the two characters of ai or au as two vowels.
A nadī analysis and the affix that contributes the vowel are distinct
facts. Kṛt denotes a nadī whose long vowel itself belongs to the
primary suffix. A primary derivative followed by ṅī need not be one.
See Nyāsa at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.44.htm
and https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.45.htm .
-/
inductive Source where
  | ngi | krt | other
  deriving DecidableEq

structure Length where
  base : String
  finalSound : String
  source : Source
  site : Site
  next : String := ""
  sameSense : Bool := false
  nadi : Bool := false
  markers : List String := []
  result : String

def ghadi (q : Length) :=
  match q.site with
  | .affix k => ["tarap","tamap","rūpap","kalpap"].contains k
  | .member _ => ["celaṭ","bruva","gotra","mata","hata"].contains q.next
  | .outside => false

def Ghadi (q : Length) :=
  (q.site = .affix "tarap" ∨ q.site = .affix "tamap" ∨ q.site = .affix "rūpap" ∨
    q.site = .affix "kalpap") ∨
  (Inside q.site ∧ (q.next = "celaṭ" ∨ q.next = "bruva" ∨ q.next = "gotra" ∨
    q.next = "mata" ∨ q.next = "hata"))

private theorem gh_iff (q : Length) : ghadi q = true ↔ Ghadi q := by
  cases h : q.site <;> simp [ghadi,Ghadi,Inside,h]

def anotherVowel (s : String) :=
  s.toList.any ("aāiīuūṛṝḷeo".toList.contains ·)

def More (s : String) := ∃ a ∈ s.toList, a ∈ "aāiīuūṛṝḷeo".toList

private theorem more_iff (s : String) : anotherVowel s = true ↔ More s := by
  simp [anotherVowel,More]

def ngi (q : Length) :=
  ghadi q && q.source == .ngi && q.finalSound == "ī" && q.sameSense &&
    anotherVowel q.base && q.result == q.base ++ "i"

def Ngi (q : Length) :=
  Ghadi q ∧ q.source = .ngi ∧ q.finalSound = "ī" ∧ q.sameSense ∧
    More q.base ∧ q.result = q.base ++ "i"

private def brahmini : Length :=
  {base := "brāhmaṇ",finalSound := "ī",source := .ngi,site := .affix "tarap",
   sameSense := true,nadi := true,result := "brāhmaṇi"}

-- coverage: 6.3.43 | exactNgi | Shorten multisyllabic ṅī from a base with matching masculine use before the complete gha group.
-- reading: 6.3.43 | exactNgi | Kāśikā separates four affixes and five following members. General rule before the ugit option. | Phoneme split, ṅī derivation, masculine use in the same sense and immediate following item. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactNgi : RuleExact "6.3.43" ngi Ngi := by
  constructor
  · intro q
    simp [ngi,Ngi,gh_iff,more_iff,and_assoc]
  · exact ⟨brahmini,by decide⟩
  · exact ⟨{brahmini with sameSense := false},by decide⟩

def bothLengths (q : Length) :=
  let options := match q.finalSound with
    | "ī" => ["ī","i"]
    | "ū" => ["ū","u"]
    | _ => []
  ghadi q && q.nadi && (options.map (q.base ++ ·)).contains q.result

def Ends (q : Length) (a b : String) :=
  q.finalSound = a ∧ (q.result = q.base ++ a ∨ q.result = q.base ++ b)

def BothLengths (q : Length) :=
  Ghadi q ∧ q.nadi ∧ (Ends q "ī" "i" ∨ Ends q "ū" "u")

private theorem lengths_iff (q : Length) : bothLengths q = true ↔ BothLengths q := by
  unfold bothLengths
  dsimp
  split <;> simp_all [BothLengths,Ends,gh_iff,and_assoc]

def residue (q : Length) :=
  bothLengths q && q.source != .krt && !(q.source == .ngi && anotherVowel q.base)

def Residue (q : Length) :=
  BothLengths q ∧ (q.source = .other ∨ (q.source = .ngi ∧ ¬More q.base))

private def woman : Length :=
  {brahmini with base := "str",sameSense := false,result := "stri"}

-- coverage: 6.3.44 | exactResidue | Allow both lengths of residual nadī before the gha group, excluding kṛt nadī.
-- reading: 6.3.44 | exactResidue | Kāśikā and Nyāsa take the residue structurally as non-ṅī or monosyllabic ṅī. Missing masculine use alone does not suffice. | Nadī status, final and preceding sounds, origin of final vowel and following affix or member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactResidue : RuleExact "6.3.44" residue Residue := by
  constructor
  · intro q
    cases h : q.source <;> simp [residue,Residue,h,lengths_iff,← Bool.not_eq_true,more_iff]
  · exact ⟨woman,by decide⟩
  · exact ⟨{brahmini with sameSense := false},by decide⟩

def afterUgit (q : Length) := bothLengths q &&
  q.markers.any (["u","ṛ","ḷ"].contains ·)

def AfterUgit (q : Length) :=
  BothLengths q ∧ ("u" ∈ q.markers ∨ "ṛ" ∈ q.markers ∨ "ḷ" ∈ q.markers)

private def better : Length :=
  {brahmini with base := "śreyas",markers := ["u","n"],result := "śreyasī"}

-- coverage: 6.3.45 | exactUgit | Give both lengths for a nadī after an ugit base in the same gha group.
-- reading: 6.3.45 | exactUgit | Kāśikā vowel-length alternatives. The separate masculine derivation can start without feminine intent and is outside this operation. | It markers of the base before the nadī ending, nadī status, phonemes and next affix or member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactUgit : RuleExact "6.3.45" afterUgit AfterUgit := by
  constructor
  · intro q
    simp [afterUgit,AfterUgit,lengths_iff,or_assoc,and_or_left,exists_or]
  · exact ⟨better,by decide⟩
  · exact ⟨{better with markers := ["n"]},by decide⟩

/-!
## Lexical replacements

The frame separates the lexical key of the following member from its
suffix. A direct affix uses Site.affix instead. The two uses of aṇ in
6.3.50 distinguish these positions. An option with the unchanged stem
is always a choice at this step, before later changes like final n
deletion. We show the resulting stems mahā and aṣṭā with adjacent
a and ā coalesced, and trayas before any treatment of final s.
The proposed output covers the affected first stem only.
-/
inductive Family where
  | krt | taddhita | other
  deriving DecidableEq

inductive Reading where
  | foot | rcQuarter | coin | other
  deriving DecidableEq

structure Frame where
  left : String
  right : String := ""
  site : Site := .member .tatpurusa
  affixOfRight : String := ""
  primaryMeaning : Bool := true
  firstRef : Nat := 0
  nextRef : Nat := 0
  cardinal : Option Nat := none
  reading : Reading := .other
  purpose : Bool := false
  name : Bool := false
  toFill : Bool := false
  nextSounds : List Sound := []
  family : Family := .other
  markers : List String := []
  outer : String := ""
  vow : Bool := false
  animate : Bool := false
  blessing : Bool := false
  timeWord : Bool := false
  bookEnd : Bool := false
  surplus : Bool := false

structure Query where
  f : Frame
  out : String

def outputs (old new : String) (opt : Bool) :=
  if opt then [new,old] else [new]

def form (key : String) (test : Frame → Bool) (sub : String) (opt : Bool) (q : Query) :=
  q.f.left == key && test q.f && (outputs q.f.left sub opt).contains q.out

def Takes (q : Query) (key sub : String) := q.f.left = key ∧ q.out = sub

def Allows (q : Query) (key sub : String) :=
  q.f.left = key ∧ (q.out = sub ∨ q.out = key)

private theorem form_iff (key : String) (test : Frame → Bool) (sub : String) (q : Query) :
    form key test sub false q = true ↔ Takes q key sub ∧ test q.f := by
  simp [form,Takes,outputs,and_assoc,and_left_comm,and_comm]

private theorem option_iff (key : String) (test : Frame → Bool) (sub : String) (q : Query) :
    form key test sub true q = true ↔ Allows q key sub ∧ test q.f := by
  by_cases h : q.f.left = key <;>
    simp [form,Allows,outputs,h,and_assoc,and_left_comm,and_comm]

private def join (l r s : String) : Query := ⟨{left := l,right := r},s⟩

private def attach (l a s : String) : Query := ⟨{left := l,site := .affix a},s⟩

def great (f : Frame) :=
  f.primaryMeaning &&
    ((inside f.site && f.firstRef == f.nextRef) || f.site == .affix "jātīyar")

def Great (q : Query) :=
  Takes q "mahat" "mahā" ∧ q.f.primaryMeaning ∧
    ((Inside q.f.site ∧ q.f.firstRef = q.f.nextRef) ∨ q.f.site = .affix "jātīyar")

-- coverage: 6.3.46 | exactGreat | Use mahā for primary mahat before a coreferential member or directly before jātīyar.
-- reading: 6.3.46 | exactGreat | Kāśikā including bahuvrīhi, excluding secondary use in mahadbhūta. The supplemental cases are separate. | Lexical and primary sense analysis, reference indices, exact affix or compound junction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactGreat : RuleExact "6.3.46" (form "mahat" great "mahā" false) Great := by
  constructor
  · intro q
    simp [form_iff,great,Great,inside_iff]
  · exact ⟨join "mahat" "deva" "mahā",by decide⟩
  · exact ⟨⟨{left := "mahat",right := "putra",nextRef := 1},"mahā"⟩,by decide⟩

/-- The cardinal value belongs to the right numeral, not the whole
compound. The eighty exclusion uses aśīti itself. The case of hundreds
and higher is excluded by the prāk śatāt qualification. -/
def number (minimum : Nat) (f : Frame) :=
  inside f.site && f.site != .member .bahuvrihi && f.right != "aśīti" &&
    f.cardinal.any fun k => minimum ≤ k && k < 100

def Number (f : Frame) (minimum : Nat) :=
  (∃ k, f.site = .member k ∧ k ≠ .bahuvrihi) ∧ f.right ≠ "aśīti" ∧
    ∃ v, f.cardinal = some v ∧ minimum ≤ v ∧ v < 100

private theorem number_iff (m : Nat) (f : Frame) : number m f = true ↔ Number f m := by
  cases h : f.site <;> cases k : f.cardinal <;> simp [number,Number,h,k,inside,and_assoc]

def dualEight (q : Query) :=
  form "dvi" (number 1) "dvā" false q || form "aṣṭan" (number 1) "aṣṭā" false q

def DualEight (q : Query) :=
  (Takes q "dvi" "dvā" ∨ Takes q "aṣṭan" "aṣṭā") ∧ Number q.f 1

private def numeral (l r : String) (v : Nat) (s : String) : Query :=
  ⟨{left := l,right := r,cardinal := some v,site := .member .dvandva},s⟩

-- coverage: 6.3.47 | exactDouble | Change dvi and aṣṭan to dvā and aṣṭā before numerals below a hundred, outside bahuvrīhi and aśīti.
-- reading: 6.3.47 | exactDouble | Kāśikā including the prāk śatāt restriction before 6.3.49. The two exclusions apply to both stems. | Licensed compound, type, numeral identities and value of the second numeral. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactDouble : RuleExact "6.3.47" dualEight DualEight := by
  constructor
  · intro q
    simp only [dualEight, DualEight, Bool.or_eq_true, form_iff, number_iff, or_and_right]
  · exact ⟨numeral "dvi" "daśan" 10 "dvā",by decide⟩
  · exact ⟨numeral "aṣṭan" "śata" 100 "aṣṭā",by decide⟩

def Triple (q : Query) := Takes q "tri" "trayas" ∧ Number q.f 1

-- coverage: 6.3.48 | exactTriple | Substitute s-final trayas for tri under the same numeral restrictions.
-- reading: 6.3.48 | exactTriple | Kāśikā and Nyāsa s-final substitute prior to ru, outside bahuvrīhi and aśīti and below a hundred. | Licensed compound, type, second numeral and value, first lexeme. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactTriple : RuleExact "6.3.48" (form "tri" (number 1) "trayas" false) Triple := by
  constructor
  · intro q
    simp only [form_iff,Triple,number_iff]
  · exact ⟨numeral "tri" "viṃśati" 20 "trayas",by decide⟩
  · exact ⟨numeral "tri" "aśīti" 80 "trayas",by decide⟩

def higher (q : Query) :=
  form "dvi" (number 40) "dvā" true q || form "aṣṭan" (number 40) "aṣṭā" true q ||
    form "tri" (number 40) "trayas" true q

def Higher (q : Query) :=
  (Allows q "dvi" "dvā" ∨ Allows q "aṣṭan" "aṣṭā" ∨ Allows q "tri" "trayas") ∧
    Number q.f 40

-- coverage: 6.3.49 | exactForty | From forty allow each of the three numeral changes or the unaltered input, retaining both exclusions and the upper limit.
-- reading: 6.3.49 | exactForty | Kāśikā sarveṣām includes the two less immediate stems and tri. The unchanged input precedes independent n deletion. | First lexeme with its citation final, compound type and right numeral with value. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactForty : RuleExact "6.3.49" higher Higher := by
  constructor
  · intro q
    simp only [higher,Higher,Bool.or_eq_true,option_iff,number_iff,or_and_right,or_assoc]
  · exact ⟨numeral "aṣṭan" "pañcāśat" 50 "aṣṭan",by decide⟩
  · exact ⟨numeral "tri" "triṃśat" 30 "tri",by decide⟩

/-- Lexical keys below are those of the focused term, even when it
is embedded at the right edge of a longer base. Thus the ṣyañ option
can operate upon hṛdaya in suhṛdaya, leaving su in place before any
vṛddhi. A lexical member may be distinguished by its derivation. -/
def heart (f : Frame) :=
  (inside f.site && ((f.right,f.affixOfRight) == ("lekha","aṇ") || f.right == "lāsa")) ||
    [Site.affix "yat",.affix "aṇ"].contains f.site

private def writing (s : String) : Query :=
  ⟨{left := "hṛdaya",right := "lekha",affixOfRight := s},"hṛd"⟩

def Heart (q : Query) :=
  Takes q "hṛdaya" "hṛd" ∧ ((Inside q.f.site ∧
    ((q.f.right = "lekha" ∧ q.f.affixOfRight = "aṇ") ∨ q.f.right = "lāsa")) ∨
    q.f.site = .affix "yat" ∨ q.f.site = .affix "aṇ")

-- coverage: 6.3.50 | exactHeart | Substitute hṛd for hṛdaya before aṇ lekha, lāsa, or the affixes yat and aṇ.
-- reading: 6.3.50 | exactHeart | Kāśikā excludes the ghañ homonym of lekha, treating the two direct affixes independently. | Focused lexeme, following member and its derivation versus an immediately attached suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactHeart : RuleExact "6.3.50" (form "hṛdaya" heart "hṛd" false) Heart := by
  constructor
  · intro q
    simp [form_iff,Heart,heart,inside_iff,or_assoc,and_assoc]
  · exact ⟨writing "aṇ",by decide⟩
  · exact ⟨writing "ghañ",by decide⟩


def heartOption (f : Frame) :=
  f.site == .affix "ṣyañ" || (inside f.site && ["śoka","roga"].contains f.right)

def HeartOption (q : Query) :=
  Allows q "hṛdaya" "hṛd" ∧ (q.f.site = .affix "ṣyañ" ∨
    (Inside q.f.site ∧ (q.f.right = "śoka" ∨ q.f.right = "roga")))

-- coverage: 6.3.51 | exactHeartOption | Allow hṛd or hṛdaya before śoka, roga and the direct affix ṣyañ.
-- reading: 6.3.51 | exactHeartOption | Kāśikā lexical option before any subsequent strengthening, including an embedded hṛdaya. | Focused edge lexeme and exact following affix or compound member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactHeartOption : RuleExact "6.3.51" (form "hṛdaya" heartOption "hṛd" true) HeartOption := by
  constructor
  · intro q
    simp [option_iff,HeartOption,heartOption,inside_iff,and_assoc]
  · exact ⟨attach "hṛdaya" "ṣyañ" "hṛdaya",by decide⟩
  · exact ⟨attach "hṛdaya" "roga" "hṛd",by decide⟩


/-- Pāda is analysed for its denotation. In the first list āji and
āti use the citation keys of the Kāśikā for the Uṇādi derivatives of
aj and at. The acute on padá is part of the local substitution. Later
compound accent can override it. -/
def beforeFoot (xs : List String) (f : Frame) :=
  f.reading == .foot && inside f.site && xs.contains f.right

private def foot (r s : String) : Query := ⟨{left := "pāda",right := r,reading := .foot},s⟩

def four := beforeFoot ["āji","āti","ga","upahata"]

def Vocalic (q : Query) :=
  Takes q "pāda" "padá" ∧ q.f.reading = .foot ∧ Inside q.f.site ∧
    (q.f.right = "āji" ∨ q.f.right = "āti" ∨ q.f.right = "ga" ∨ q.f.right = "upahata")

-- coverage: 6.3.52 | exactVocalic | Give anatomical pāda the final-accented a-stem substitute padá before four heads.
-- reading: 6.3.52 | exactVocalic | Kāśikā in the cited āji, āti, ga and upahata constructions before later compound accent. | Sense of pāda and lexical identity of the adjacent compound member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactVocalic : RuleExact "6.3.52" (form "pāda" four "padá" false) Vocalic := by
  constructor
  · intro q
    simp [form_iff,Vocalic,four,beforeFoot,inside_iff,and_assoc]
  · exact ⟨foot "upahata" "padá",by decide⟩
  · exact ⟨foot "ga" "pad",by decide⟩


def noPurpose (f : Frame) := f.reading == .foot && f.site == .affix "yat" && !f.purpose

private def yat (forIt : Bool) : Query :=
  ⟨{left := "pāda",reading := .foot,site := .affix "yat",purpose := forIt},"pad"⟩

def NonPurposive (q : Query) :=
  Takes q "pāda" "pad" ∧ q.f.reading = .foot ∧ q.f.site = .affix "yat" ∧
    q.f.purpose = false

-- coverage: 6.3.53 | exactNonPurposive | Substitute consonant-final pad for anatomical pāda before non-purposive yat.
-- reading: 6.3.53 | exactNonPurposive | Kāśikā excludes the intended-for sense and monetary pāda. The separate ṣṭhan proposal is outside this rule. | Pāda denotation, actual yat suffix and semantic relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactNonPurposive : RuleExact "6.3.53" (form "pāda" noPurpose "pad" false) NonPurposive := by
  constructor
  · intro q
    simp [form_iff,NonPurposive,noPurpose,and_assoc]
  · exact ⟨yat false,by decide⟩
  · exact ⟨yat true,by decide⟩


def ice := beforeFoot ["hima","kāṣin","hati"]

def Ice (q : Query) :=
  Takes q "pāda" "pad" ∧ q.f.reading = .foot ∧ Inside q.f.site ∧
    (q.f.right = "hima" ∨ q.f.right = "kāṣin" ∨ q.f.right = "hati")

-- coverage: 6.3.54 | exactIce | Use pad for the foot before hima, kāṣin and hati.
-- reading: 6.3.54 | exactIce | Kāśikā continues the consonant-final substitute before these three members independently of yat. | Anatomical reading and lexical identity at the compound junction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactIce : RuleExact "6.3.54" (form "pāda" ice "pad" false) Ice := by
  constructor
  · intro q
    simp [form_iff,Ice,ice,beforeFoot,inside_iff,and_assoc]
  · exact ⟨foot "kāṣin" "pad",by decide⟩
  · exact ⟨foot "hati" "padá",by decide⟩


def verse (f : Frame) := f.reading == .rcQuarter && f.site == .affix "śas"

private def distribute (r : Reading) : Query :=
  ⟨{left := "pāda",reading := r,site := .affix "śas"},"pad"⟩

def Quarter (q : Query) :=
  Takes q "pāda" "pad" ∧ q.f.reading = .rcQuarter ∧ q.f.site = .affix "śas"

-- coverage: 6.3.55 | exactQuarter | Use pad before distributive śas for a quarter of an ṛc.
-- reading: 6.3.55 | exactQuarter | Kāśikā takes śa to refer to taddhita śas and distinguishes a quarter of a coin. | Denotation of pāda and direct affix identity, with śas keyed to the distributive suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactQuarter : RuleExact "6.3.55" (form "pāda" verse "pad" false) Quarter := by
  constructor
  · intro q
    simp [form_iff,Quarter,verse,and_assoc]
  · exact ⟨distribute .rcQuarter,by decide⟩
  · exact ⟨distribute .coin,by decide⟩


/-- Nyāsa derives limb reference for 53 from the semantic requirements
of the verbs in 52. It explicitly discusses the change to a quarter at
55. For 56 the Kāśikā and the Kaumudī supply pādasya without a sense
qualification. Nyāsa gives genitive constructions with ghoṣa and śabda
and an instrumental one with miśra. These are analyses of the examples.
At a given compound junction we test the three heads, leaving it to
compound formation to establish a meaningful analysis.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.53.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.56.htm -/
def noise (f : Frame) := inside f.site && ["ghoṣa","miśra","śabda"].contains f.right

def Noise (q : Query) :=
  Allows q "pāda" "pad" ∧ Inside q.f.site ∧
    (q.f.right = "ghoṣa" ∨ q.f.right = "miśra" ∨ q.f.right = "śabda")

-- coverage: 6.3.56 | exactNoise | Allow either pāda or pad before ghoṣa, miśra and śabda independently of pāda's denotation.
-- reading: 6.3.56 | exactNoise | Kāśikā and Kaumudī supply unqualified pādasya before the three heads. The niṣka supplement is separate. | Lexical pāda and adjacent member in a previously analysed compound before sound changes. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.56.htm
theorem exactNoise : RuleExact "6.3.56" (form "pāda" noise "pad" true) Noise := by
  constructor
  · intro q
    simp [option_iff,Noise,noise,inside_iff,and_assoc]
  · exact ⟨foot "miśra" "pāda",by decide⟩
  · exact ⟨foot "śabda" "padá",by decide⟩

theorem noiseSenseIndependent (q : Query) (r : Reading) :
    form "pāda" noise "pad" true {q with f := {q.f with reading := r}} =
    form "pāda" noise "pad" true q := rfl

theorem measuredQuarter :
    let f : Frame := {left := "pāda",right := "miśra",reading := .coin}
    form "pāda" noise "pad" true ⟨f,"pad"⟩ = true ∧
    form "pāda" noise "pad" true ⟨f,"pāda"⟩ = true ∧
    form "pāda" noise "pad" true ⟨{f with site := .outside},"pad"⟩ = false ∧
    form "pāda" noise "pad" true ⟨{f with right := "niṣka"},"pad"⟩ = false ∧
    form "pāda" noPurpose "pad" false ⟨{f with site := .affix "yat"},"pad"⟩ = false ∧
    form "pāda" verse "pad" false ⟨{f with site := .affix "śas"},"pad"⟩ = false := by
  decide


def named (f : Frame) := inside f.site && f.name

def NamedWater (q : Query) :=
  Takes q "udaka" "uda" ∧ Inside q.f.site ∧ q.f.name

-- coverage: 6.3.57 | exactNamedWater | Substitute uda for udaka in the first position of a naming compound.
-- reading: 6.3.57 | exactNamedWater | Kāśikā sūtra proper, distinct from the supplementary provision for final udaka. | Naming use of the compound and orientation of the udaka junction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactNamedWater : RuleExact "6.3.57" (form "udaka" named "uda" false) NamedWater := by
  constructor
  · intro q
    simp [form_iff,NamedWater,named,inside_iff,and_assoc]
  · exact ⟨⟨{left := "udaka",right := "megha",name := true},"uda"⟩,by decide⟩
  · exact ⟨join "udaka" "giri" "uda",by decide⟩


def heads (keys : List String) (f : Frame) := inside f.site && keys.contains f.right

def water := heads ["peṣam","vāsa","vāhana","dhi"]

def Water (q : Query) :=
  Takes q "udaka" "uda" ∧ Inside q.f.site ∧
    (q.f.right = "peṣam" ∨ q.f.right = "vāsa" ∨ q.f.right = "vāhana" ∨ q.f.right = "dhi")

-- coverage: 6.3.58 | exactWater | Use uda before peṣam, vāsa, vāhana and dhi whether or not the whole is a name.
-- reading: 6.3.58 | exactWater | Kāśikā including the ṇamul form of piṣ under the pre-sandhi key peṣam. | First lexeme, following lexical formation and compound junction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactWater : RuleExact "6.3.58" (form "udaka" water "uda" false) Water := by
  constructor
  · intro q
    simp [form_iff,Water,water,heads,inside_iff,and_assoc]
  · exact ⟨join "udaka" "peṣam" "uda",by decide⟩
  · exact ⟨join "udaka" "vāhana" "udaka",by decide⟩

/-- The following sounds are segmented before external sandhi.
An aspirate is one segment. In a single onset there is no second
consonant immediately adjacent to the first. -/
def lone : List Sound → Bool
  | [] => false
  | init :: more => (decode .h 14).contains init && !more.head?.any (decode .h 14).contains

def Lone (xs : List Sound) :=
  ∃ init tail, xs = init :: tail ∧ init ∈ decode .h 14 ∧
    ∀ second rest, tail = second :: rest → second ∉ decode .h 14

private theorem lone_iff (xs : List Sound) : lone xs = true ↔ Lone xs := by
  match xs with
  | [] | [_] | _ :: _ :: _ => simp [lone,Lone,and_assoc]

def fill (f : Frame) := inside f.site && f.toFill && lone f.nextSounds

private def vessel (s : String) (xs : List Sound) : Query :=
  ⟨{left := "udaka",right := s,toFill := true,nextSounds := xs},"uda"⟩

def Vessel (q : Query) :=
  Allows q "udaka" "uda" ∧ Inside q.f.site ∧ q.f.toFill ∧ Lone q.f.nextSounds

-- coverage: 6.3.59 | exactVessel | Allow uda alongside udaka before a word denoting something to be filled with a single initial consonant.
-- reading: 6.3.59 | exactVessel | Kāśikā takes eka as unaccompanied. A consonant cluster and a word lacking the intended-to-be-filled sense fail. | Object denotation, compound analysis and phonemes of the following member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactVessel : RuleExact "6.3.59" (form "udaka" fill "uda" true) Vessel := by
  constructor
  · intro q
    simp [option_iff,Vessel,fill,inside_iff,lone_iff,and_assoc]
  · exact ⟨vessel "kumbha" [.k,.u,.m,.bh,.a],by decide⟩
  · exact ⟨vessel "sthāla" [.s,.th,.a,.l,.a],by decide⟩


def nine := heads ["mantha","odana","saktu","bindu","vajra","bhāra","hāra","vīvadha","gāha"]

def Nine (q : Query) :=
  Allows q "udaka" "uda" ∧ Inside q.f.site ∧
    (q.f.right = "mantha" ∨ q.f.right = "odana" ∨ q.f.right = "saktu" ∨
      q.f.right = "bindu" ∨ q.f.right = "vajra" ∨ q.f.right = "bhāra" ∨
      q.f.right = "hāra" ∨ q.f.right = "vīvadha" ∨ q.f.right = "gāha")

-- coverage: 6.3.60 | exactNine | Allow uda or udaka before all nine members from mantha to gāha.
-- reading: 6.3.60 | exactNine | Kāśikā new list retaining optionality without the onset and container conditions. | Lexical keys and direct compound junction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactNine : RuleExact "6.3.60" (form "udaka" nine "uda" true) Nine := by
  constructor
  · intro q
    simp [option_iff,Nine,nine,heads,inside_iff,and_assoc]
  · exact ⟨join "udaka" "odana" "uda",by decide⟩
  · exact ⟨join "udaka" "giri" "uda",by decide⟩


/-- Earlier material remains separate, so a left term ending in
iṣṭakā, iṣīkā or mālā is covered without imposing a spelling test
on the earlier junction after sandhi. -/
structure Ordered where
  prior : String
  f : Frame
  result : String

def threePairs : List ((String × String) × String) :=
  [(("iṣṭakā","cita"),"iṣṭaka"),(("iṣīkā","tūla"),"iṣīka"),(("mālā","bhārin"),"māla")]

def shortenPair (q : Ordered) :=
  inside q.f.site && threePairs.any fun e =>
    (q.f.left,q.f.right) == e.1 && q.result == q.prior ++ e.2

def OrderedPair (q : Ordered) :=
  Inside q.f.site ∧
    ((q.f.left = "iṣṭakā" ∧ q.f.right = "cita" ∧ q.result = q.prior ++ "iṣṭaka") ∨
     (q.f.left = "iṣīkā" ∧ q.f.right = "tūla" ∧ q.result = q.prior ++ "iṣīka") ∨
     (q.f.left = "mālā" ∧ q.f.right = "bhārin" ∧ q.result = q.prior ++ "māla"))

-- coverage: 6.3.65 | exactPairs | Shorten final ā in each of the ordered pairs iṣṭakā and cita, iṣīkā and tūla, mālā and bhārin.
-- reading: 6.3.65 | exactPairs | Kāśikā yathāsaṃkhya reading with tadanta extension to complex first members. | Compound analysis, preceding portion and final lexical component of the left member before sandhi, right key. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactPairs : RuleExact "6.3.65" shortenPair OrderedPair := by
  constructor
  · intro q
    simp [shortenPair,threePairs,OrderedPair,inside_iff,and_assoc]
  · exact ⟨⟨"utpala",{left := "mālā",right := "bhārin"},"utpalamāla"⟩,by decide⟩
  · exact ⟨⟨"utpala",{left := "mālā",right := "cita"},"utpalamāla"⟩,by decide⟩

/-- For a direct affix, family is the technical class of that affix.
For a following compound member, family and markers describe its
final derivational suffix. -/
def afterOne (f : Frame) :=
  match f.site with
  | .member _ => true
  | .affix _ => f.family == Family.taddhita
  | .outside => false

def One (q : Query) :=
  Takes q "ekā" "eka" ∧ (Inside q.f.site ∨
    (q.f.family = .taddhita ∧ ∃ k, q.f.site = .affix k))

-- coverage: 6.3.62 | exactOne | Shorten feminine ekā before a following member or a taddhita.
-- reading: 6.3.62 | exactOne | Kāśikā includes the feminine under eka. The change concerns final ā and leaves e untouched. | Gender-specific stem and analysed compound junction or direct affix with its class. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactOne : RuleExact "6.3.62" (form "ekā" afterOne "eka" false) One := by
  constructor
  · intro q
    cases h : q.f.site <;> simp [form_iff,afterOne,One,h,Inside]
  · exact ⟨join "ekā" "kṣīra" "eka",by decide⟩
  · exact ⟨attach "ekā" "kyaṅ" "eka",by decide⟩

/-!
### Khit and the two locations of mum

For these two phoneme operations the input and output use **SLP1**,
one character per sound, as in B147. The first stem is split before
its final phoneme. We exclude the unattested long vocalic l. The
markers are those of the derivative ending the following member.
An initial kh in its spelling does not suffice. The general vowel
branch first does the short-vowel operation even for a vowel which
is already short. The later 6.3.68 provision for am is separate.
The lexical keys arus and dvizat identify arus and dviṣat. Mum is
m after the last vowel, before later consonant loss or anusvāra.
-/

structure Khit where
  init : List Char
  last : Char
  avyaya : Bool := false
  site : Site := .member .tatpurusa
  itLetters : List String
  out : List Char

def environment (q : Khit) :=
  inside q.site && q.itLetters.contains "kh" && !q.avyaya

def Environment (q : Khit) :=
  Inside q.site ∧ "kh" ∈ q.itLetters ∧ q.avyaya = false

private theorem environment_iff (q : Khit) : environment q = true ↔ Environment q := by
  simp [environment,Environment,inside_iff,and_assoc]

def brief (x : Char) := B147.vowel x && x != 'X'

def Short (x y : Char) :=
  ((x = 'a' ∨ x = 'A') ∧ y = 'a') ∨
  ((x = 'i' ∨ x = 'I' ∨ x = 'e' ∨ x = 'E') ∧ y = 'i') ∨
  ((x = 'u' ∨ x = 'U' ∨ x = 'o' ∨ x = 'O') ∧ y = 'u') ∨
  ((x = 'f' ∨ x = 'F') ∧ y = 'f') ∨ (x = 'x' ∧ y = 'x')

private theorem short_iff (x y : Char) :
    brief x = true ∧ y = B147.shortSound x ↔ Short x y := by
  simp [brief,B147.vowel,Short]
  constructor
  · rintro ⟨⟨h,hx⟩,rfl⟩
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst x <;> simp_all [B147.shortSound]
  · rintro (⟨(rfl|rfl),rfl⟩|⟨(rfl|rfl|rfl|rfl),rfl⟩|
      ⟨(rfl|rfl|rfl|rfl),rfl⟩|⟨(rfl|rfl),rfl⟩|⟨rfl,rfl⟩) <;> decide

def shortened (q : Khit) :=
  environment q && brief q.last &&
    q.out == q.init ++ [B147.shortSound q.last]

def Shortened (q : Khit) :=
  Environment q ∧ ∃ z, Short q.last z ∧ q.out = q.init ++ [z]

private def dark : Khit := {init := "kAl".toList,last := 'I',itLetters := ["kh"],out := "kAli".toList}

-- coverage: 6.3.66 | exactKhit | Produce the short final vowel of a non-indeclinable before a khit derivative.
-- reading: 6.3.66 | exactKhit | Kāśikā shortening prior to mum. The short counterparts of e and ai are i, of o and au are u. | SLP1 stem phonemes, indeclinability, compound position and actual it letters of the following derivative. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactKhit : RuleExact "6.3.66" shortened Shortened := by
  constructor
  · intro q
    simp [shortened,Shortened,← short_iff,environment_iff,and_assoc]
  · exact ⟨dark,by decide⟩
  · exact ⟨{dark with avyaya := true},by decide⟩

def mum (q : Khit) :=
  environment q &&
    ((brief q.last && q.out == q.init ++ [B147.shortSound q.last,'m']) ||
     ([( "aru".toList,'s'),("dviza".toList,'t')].contains (q.init,q.last) &&
       q.out == q.init ++ ['m',q.last]))

def Mum (q : Khit) :=
  Environment q ∧
    ((∃ z, Short q.last z ∧ q.out = q.init ++ [z,'m']) ∨
     ((q.init = "aru".toList ∧ q.last = 's') ∨ (q.init = "dviza".toList ∧ q.last = 't')) ∧
       q.out = q.init ++ ['m',q.last])

-- coverage: 6.3.67 | exactMum | Insert m after the last vowel of arus, dviṣat or a vowel-final non-indeclinable before khit.
-- reading: 6.3.67 | exactMum | Kāśikā including 6.3.66 before insertion, general augment prior to am exceptions and final cluster simplification. | SLP1 stem split at the final phoneme, indeclinability, member junction and right affix markers. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactMum : RuleExact "6.3.67" mum Mum := by
  constructor
  · intro q
    simp [mum,Mum,environment_iff,← short_iff,and_assoc]
  · exact ⟨{init := "aru".toList,last := 's',itLetters := ["kh"],out := "arums".toList},by decide⟩
  · exact ⟨{dark with out := "kAlIm".toList},by decide⟩

theorem shortBeforeMum :
    shortened dark = true ∧ mum {dark with out := "kAlim".toList} = true ∧
    mum {init := "dviza".toList,last := 't',itLetters := ["kh"],out := "dvizamt".toList} = true ∧
    mum {init := "dviza".toList,last := 't',itLetters := ["kh"],out := "dvizatm".toList} = false :=
  by decide

/-!
### Lexical am and further mum instructions

We return to IAST. The immediate right member in 6.3.69 is already
analysed as yama from yam in a vow or dara from the causative of dṝ
with khac. The result includes am on the left member, still before
anusvāra or its assimilation. The Puṣpā text numbers these as in the
pinned text. See also
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.69.htm .
-/
def twoAm (q : Query) :=
  inside q.f.site && q.f.affixOfRight == "khac" &&
    (((q.f.left,q.f.right) == ("vāc","yama") && q.f.vow) ||
      (q.f.left,q.f.right) == ("pur","dara")) &&
    q.out == q.f.left ++ "am"

def TwoAm (q : Query) :=
  Inside q.f.site ∧ q.f.affixOfRight = "khac" ∧
    ((q.f.left = "vāc" ∧ q.f.right = "yama" ∧ q.f.vow ∧ q.out = "vācam") ∨
     (q.f.left = "pur" ∧ q.f.right = "dara" ∧ q.out = "puram"))

private def restraint : Frame := {left := "vāc",right := "yama",affixOfRight := "khac",vow := true}

-- coverage: 6.3.69 | exactLexicalAm | Form vācam before yama and puram before dara by the exceptional am instruction.
-- reading: 6.3.69 | exactLexicalAm | Kāśikā nipātanas with Nyāsa khac derivations and the vow condition of 3.2.40. | Compound analysis, exact first and second lexemes, vow reading for yam and right suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactLexicalAm : RuleExact "6.3.69" twoAm TwoAm := by
  constructor
  · intro q
    by_cases h : q.f.left = "vāc"
    · have ne : "vāc" ≠ "pur" := by decide
      simp [twoAm, TwoAm, inside_iff, h, ne, and_assoc]
    · by_cases k : q.f.left = "pur" <;> simp [twoAm,TwoAm,inside_iff,h,k,and_assoc]
  · exact ⟨⟨restraint,"vācam"⟩,by decide⟩
  · exact ⟨⟨{restraint with right := "dara"},"vācam"⟩,by decide⟩

def addM (test : Frame → Bool) (q : Query) :=
  inside q.f.site && test q.f && q.out == q.f.left ++ "m"

def WithM (q : Query) := Inside q.f.site ∧ q.out = q.f.left ++ "m"

private theorem addM_iff (test : Frame → Bool) (q : Query) :
    addM test q = true ↔ WithM q ∧ test q.f := by
  simp [addM,WithM,inside_iff,and_assoc,and_left_comm,and_comm]

def maker (f : Frame) := f.right == "kāra" && ["satya","agada"].contains f.left

def Maker (q : Query) :=
  WithM q ∧ q.f.right = "kāra" ∧ (q.f.left = "satya" ∨ q.f.left = "agada")

-- coverage: 6.3.70 | exactMaker | Add m to satya or agada before kāra.
-- reading: 6.3.70 | exactMaker | Kāśikā principal two-item rule in the compound, independent of the proposals for astu and other words. | Lexical identities including the long vowel in kāra, and compound junction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactMaker : RuleExact "6.3.70" (addM maker) Maker := by
  constructor
  · intro q
    simp [addM_iff,maker,Maker]
  · exact ⟨join "agada" "kāra" "agadam",by decide⟩
  · exact ⟨join "satya" "kara" "satyam",by decide⟩

def fall (f : Frame) :=
  ["śyena","tila"].contains f.left &&
    (f.right,f.affixOfRight,f.outer) == ("pāta","ghañ","ña")

def Fall (q : Query) :=
  WithM q ∧ (q.f.left = "śyena" ∨ q.f.left = "tila") ∧
    q.f.right = "pāta" ∧ q.f.affixOfRight = "ghañ" ∧ q.f.outer = "ña"

private def hawk : Frame :=
  {left := "śyena",right := "pāta",affixOfRight := "ghañ",outer := "ña"}

-- coverage: 6.3.71 | exactFall | Add m to śyena or tila before pāta when the formation takes ña.
-- reading: 6.3.71 | exactFall | Kāśikā and Nyāsa. Pāta is the ghañ head and the outer ña of 4.2.58 is distinct from it. Output precedes vṛddhi. | First lexeme, immediate compound head, its kṛt affix and secondary suffix on the formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactFall : RuleExact "6.3.71" (addM fall) Fall := by
  constructor
  · intro q
    simp [addM_iff,fall,Fall]
  · exact ⟨⟨hawk,"śyenam"⟩,by decide⟩
  · exact ⟨⟨{hawk with outer := ""},"śyenam"⟩,by decide⟩

def night (f : Frame) :=
  inside f.site && f.family == .krt && !f.markers.contains "kh"

private def nightWalker : Frame := {left := "rātri",right := "cara",family := .krt}

def Night (q : Query) :=
  Allows q "rātri" "rātrim" ∧ Inside q.f.site ∧ q.f.family = .krt ∧
    "kh" ∉ q.f.markers

-- coverage: 6.3.72 | exactNight | Offer rātrim or rātri before a kṛt derivative lacking the kh marker.
-- reading: 6.3.72 | exactNight | Kāśikā aprāptavibhāṣā. This option does not relax obligatory mum before khit. | Lexical rātri, compound junction and class and markers of the following derivative’s suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactNight : RuleExact "6.3.72" (form "rātri" night "rātrim" true) Night := by
  constructor
  · intro q
    simp [option_iff,Night,night,inside_iff,← Bool.not_eq_true,and_assoc]
  · exact ⟨⟨nightWalker,"rātri"⟩,by decide⟩
  · exact ⟨⟨{nightWalker with right := "manya",markers := ["kh"]},"rātri"⟩,by decide⟩

/-!
## The negative particle

Here both sides of a boundary are proposed. The technical name nañ
denotes the negative particle as an independent first constituent.
Its audible material before the deletion is na. The right phonemes
use ordinary IAST before sandhi. A leading vowel is recognizable by
its first character, including a in ai or au.
-/
inductive SourceNa where
  | particle | suffix | other
  deriving DecidableEq

structure Negative where
  source : SourceNa := .particle
  site : Site := .member .tatpurusa
  next : String
  result : String × String

def deleteN (q : Negative) :=
  q.source == .particle && inside q.site &&
    q.result == (String.mk "na".toList.tail,q.next)

def DeletedN (q : Negative) :=
  q.source = .particle ∧ Inside q.site ∧ q.result = ("a",q.next)

private def slave : Negative := {next := "vṛṣala",result := ("a","vṛṣala")}

-- coverage: 6.3.73 | exactNegative | Delete n of nañ as first member, leaving a and the next word in separate positions.
-- reading: 6.3.73 | exactNegative | Kāśikā basic deletion before lexical exceptions. A suffix called nañ and the supplemental finite-verb use are outside the rule. | Identity of the negative constituent, compound site and adjacent member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactNegative : RuleExact "6.3.73" deleteN DeletedN := by
  constructor
  · intro q
    change (_ && _ && (q.result == ("a",q.next))) = true ↔ _
    simp [DeletedN,inside_iff,and_assoc]
  · exact ⟨slave,by decide⟩
  · exact ⟨{slave with source := .suffix},by decide⟩

structure AfterNegative where
  previous : Negative
  result : String × String

def nut (q : AfterNegative) :=
  let old := q.previous.result
  deleteN q.previous && old.2.toList.head?.any ("aāiīuūṛṝḷeo".toList.contains ·) &&
    q.result == (old.1,"n" ++ old.2)

def Nut (q : AfterNegative) :=
  DeletedN q.previous ∧
    (∃ x tail, q.previous.next.toList = x :: tail ∧ x ∈ "aāiīuūṛṝḷeo".toList) ∧
    q.result = ("a","n" ++ q.previous.next)

private theorem initialVowel (s : String) :
    s.toList.head?.any ("aāiīuūṛṝḷeo".toList.contains ·) = true ↔
    ∃ x tail, s.toList = x :: tail ∧ x ∈ "aāiīuūṛṝḷeo".toList := by
  cases s.toList <;> simp [and_assoc]

private def horse : Negative := {next := "aśva",result := ("a","aśva")}

-- coverage: 6.3.74 | exactNut | After effective nañ deletion prefix n to the vowel-initial following member.
-- reading: 6.3.74 | exactNut | Kāśikā places nuṭ on the right. The output does not make a left word ending in n. | Actual prior deletion proposal verified by 6.3.73, input member spelling and destination of the augment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactNut : RuleExact "6.3.74" nut Nut := by
  constructor
  · intro q
    by_cases h : DeletedN q.previous
    · simp only [nut,Nut,Bool.and_eq_true,exactNegative.iff_spec,h,h.2.2,initialVowel,
        beq_iff_eq,and_assoc]
    · simp [nut,Nut,exactNegative.iff_spec,h]
  · exact ⟨⟨horse,("a","naśva")⟩,by decide⟩
  · exact ⟨⟨horse,("an","aśva")⟩,by decide⟩

/-- For naga, ga is the ḍa derivative of gam. In this traditional
classification trees and mountains both count as aprāṇin. -/
structure Motion where
  q : Negative
  root : String
  affix : String
  animate : Bool

def naga (m : Motion) :=
  !m.animate && (m.root,m.affix,m.q.next) == ("gam","ḍa","ga") &&
    (deleteN m.q || (m.q.source == .particle && inside m.q.site &&
      m.q.result == ("na",m.q.next)))

def Naga (m : Motion) :=
  m.animate = false ∧ m.root = "gam" ∧ m.affix = "ḍa" ∧ m.q.next = "ga" ∧
    m.q.source = .particle ∧ Inside m.q.site ∧
    (m.q.result = ("a","ga") ∨ m.q.result = ("na","ga"))

private def mountain (s : String) : Motion :=
  ⟨{next := "ga",result := (s,"ga")},"gam","ḍa",false⟩

-- coverage: 6.3.77 | exactNaga | Allow both naga and aga for the inanimate nañ compound with ga.
-- reading: 6.3.77 | exactNaga | Kāśikā retaining or deleting n with the ḍa derivative of gam. The optional ground is silent for animate referents. | Lexical derivation of ga, compound junction, particle identity and traditional animacy analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactNaga : RuleExact "6.3.77" naga Naga := by
  constructor
  · intro m
    by_cases h : m.q.next = "ga" <;>
      simp [naga,Naga,exactNegative.iff_spec,DeletedN,inside_iff,h,and_assoc,and_or_left]
  · exact ⟨mountain "na",by decide⟩
  · exact ⟨{mountain "na" with animate := true},by decide⟩

theorem negativeControls :
    naga (mountain "a") = true ∧ deleteN (mountain "a").q = true ∧
    nut ⟨{horse with result := ("na","aśva")},("a","naśva")⟩ = false ∧
    nut ⟨{horse with source := .suffix},("a","naśva")⟩ = false ∧
    nut ⟨slave,("a","nvṛṣala")⟩ = false := by decide

/-!
## Saha

The key saha denotes the particle. Its local substitute is sá with
udātta, before any separate rule of compound accent. Unaccented saha
in an output means the original word with its own accent intact.
The compound kind is always that at this junction. An enclosing
bahuvrīhi cannot make a saha in a nested upapada compound eligible
for the optional treatment. See Nyāsa on
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.78.htm ,
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.80.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.82.htm .
-/

private def companion (s : String) : Frame :=
  {left := "saha",right := s,site := .member .bahuvrihi}

def NamedCompanion (q : Query) :=
  Takes q "saha" "sá" ∧ Inside q.f.site ∧ q.f.name

-- coverage: 6.3.78 | exactNamedCompanion | Replace saha with udātta sá when the compound is a name.
-- reading: 6.3.78 | exactNamedCompanion | Kāśikā supplied acute at substitution, prior to any later compound accent. | Particle identity, immediate compound junction and use of the whole as a name. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactNamedCompanion : RuleExact "6.3.78" (form "saha" named "sá" false) NamedCompanion := by
  constructor
  · intro q
    simp [form_iff,NamedCompanion,named,inside_iff,and_assoc]
  · exact ⟨⟨{companion "palāśa" with name := true},"sá"⟩,by decide⟩
  · exact ⟨join "saha" "yudhvan" "sá",by decide⟩


def extra (f : Frame) := inside f.site && (f.bookEnd || f.surplus)

private def finalSection : Frame :=
  {left := "saha",right := "muhūrta",site := .member .avyayibhava,bookEnd := true,timeWord := true}

def Extra (q : Query) :=
  Takes q "saha" "sá" ∧ Inside q.f.site ∧ (q.f.bookEnd ∨ q.f.surplus)

-- coverage: 6.3.79 | exactExtra | Use sá when saha marks the end of a text or an additional amount.
-- reading: 6.3.79 | exactExtra | Kāśikā including a time word used for the last section of a text. The later akāla limit is local to the avyayībhāva clause. | Immediate junction and intended boundary of a text or excess over a measure. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactExtra : RuleExact "6.3.79" (form "saha" extra "sá" false) Extra := by
  constructor
  · intro q
    simp [form_iff,Extra,extra,inside_iff,and_assoc]
  · exact ⟨⟨finalSection,"sá"⟩,by decide⟩
  · exact ⟨⟨{finalSection with bookEnd := false},"sá"⟩,by decide⟩


/-- A relation entry gives the principal and subordinate participants
associated by saha. The referenced right member is tested against
the subordinate. The inference record is directional. -/
structure Evidence where
  q : Query
  associated : List (Nat × Nat)
  observed : List Nat
  inferred : List (Nat × Nat)

def unseen (e : Evidence) :=
  let f := e.q.f
  form "saha" insideFrame "sá" false e.q &&
    !e.observed.contains f.nextRef &&
    e.associated.any fun r =>
      r.2 == f.nextRef && r.1 != r.2 && e.inferred.contains r
where
  insideFrame (f : Frame) := inside f.site

def Unseen (e : Evidence) :=
  Takes e.q "saha" "sá" ∧ Inside e.q.f.site ∧ e.q.f.nextRef ∉ e.observed ∧
    ∃ primary, (primary,e.q.f.nextRef) ∈ e.associated ∧ primary ≠ e.q.f.nextRef ∧
      (primary,e.q.f.nextRef) ∈ e.inferred

private def fireSign : Evidence :=
  {q := ⟨{companion "agni" with nextRef := 2},"sá"⟩,
   associated := [(1,2)], observed := [1], inferred := [(1,2)]}

-- coverage: 6.3.80 | exactUnseen | Use sá for the subordinate companion inferred from the principal and not directly perceived.
-- reading: 6.3.80 | exactUnseen | Kāśikā and Nyāsa on the direction of the association, as in fire inferred from a pigeon. | Immediate saha compound, referent of the right member, directed participant pairs, observations and inferences. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactUnseen : RuleExact "6.3.80" unseen Unseen := by
  constructor
  · intro e
    simp [unseen,Unseen,form_iff,unseen.insideFrame,inside_iff,← Bool.not_eq_true,and_assoc]
    intro _ _ _
    constructor
    · rintro ⟨a,_,h,rfl,ne,hi⟩
      exact ⟨a,h,ne,hi⟩
    · rintro ⟨a,h,ne,hi⟩
      exact ⟨a,_,h,rfl,ne,hi⟩
  · exact ⟨fireSign,by decide⟩
  · exact ⟨{fireSign with observed := [1,2]},by decide⟩

def accompanying (f : Frame) := f.site == .member .avyayibhava && !f.timeWord

def Accompanying (q : Query) :=
  Takes q "saha" "sá" ∧ q.f.site = .member .avyayibhava ∧ q.f.timeWord = false

-- coverage: 6.3.81 | exactAccompanying | Use sá in an avyayībhāva when the next member does not denote time.
-- reading: 6.3.81 | exactAccompanying | Kāśikā and Nyāsa read kāla semantically, including pūrvāhṇa in the exclusion. | Particle, compound type and denotation of the next member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactAccompanying : RuleExact "6.3.81" (form "saha" accompanying "sá" false) Accompanying := by
  constructor
  · intro q
    simp [form_iff,Accompanying,accompanying,and_assoc]
  · exact ⟨⟨{left := "saha",right := "cakra",site := .member .avyayibhava},"sá"⟩,by decide⟩
  · exact ⟨⟨finalSection,"sá"⟩,by decide⟩


def subordinate (f : Frame) := f.site == .member .bahuvrihi

def Subordinate (q : Query) :=
  Allows q "saha" "sá" ∧ q.f.site = .member .bahuvrihi

-- coverage: 6.3.82 | exactSubordinate | Offer sá and unchanged saha in the sarvopasarjana compound.
-- reading: 6.3.82 | exactSubordinate | Kāśikā takes upasarjana of the whole immediate compound as bahuvrīhi. The status of saha alone does not suffice. | Particle and immediate compound analysis, independent of enclosing compounds. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactSubordinate : RuleExact "6.3.82" (form "saha" subordinate "sá" true) Subordinate := by
  constructor
  · intro q
    simp [option_iff,Subordinate,subordinate,and_assoc]
  · exact ⟨⟨companion "putra","saha"⟩,by decide⟩
  · exact ⟨join "saha" "kṛtvan" "sá",by decide⟩


def wish (q : Query) :=
  q.f.blessing && form "saha" subordinate "sá" true q &&
    (["go","vatsa","hala"].contains q.f.right || q.out == "saha")

def Wish (q : Query) :=
  q.f.blessing ∧ q.f.site = .member .bahuvrihi ∧ q.f.left = "saha" ∧
   (q.out = "saha" ∨
     ((q.f.right = "go" ∨ q.f.right = "vatsa" ∨ q.f.right = "hala") ∧ q.out = "sá"))

private def bless (s : String) : Frame := {companion s with blessing := true}

-- coverage: 6.3.83 | exactWish | In a blessing keep saha, except before go, vatsa and hala where both outcomes survive.
-- reading: 6.3.83 | exactWish | Kāśikā restricts the actual 6.3.82 choices in the immediate bahuvrīhi, retaining the earlier option for the three exceptions. | Blessing use, adjacent lexical identities and immediate compound analysis. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactWish : RuleExact "6.3.83" wish Wish := by
  constructor
  · intro q
    rw [wish,Bool.and_eq_true,Bool.and_eq_true,exactSubordinate.iff_spec]
    by_cases h : q.out = "saha"
    · simp [Wish,Subordinate,Allows,h,and_assoc,and_left_comm,and_comm]
    · simp [Wish,Subordinate,Allows,h,and_assoc,and_left_comm,and_comm,or_assoc]
  · exact ⟨⟨bless "go","sá"⟩,by decide⟩
  · exact ⟨⟨bless "putra","sá"⟩,by decide⟩

theorem blessingsAndLimits :
    form "saha" subordinate "sá" true ⟨bless "putra","sá"⟩ = true ∧
    wish ⟨bless "putra","saha"⟩ = true ∧
    wish ⟨bless "vatsa","sá"⟩ = true ∧ wish ⟨bless "vatsa","saha"⟩ = true ∧
    wish ⟨bless "hala","sá"⟩ = true ∧
    unseen {fireSign with associated := [(2,1)]} = false ∧
    form "saha" extra "sá" false ⟨finalSection,"sá"⟩ = true ∧
    form "saha" accompanying "sá" false ⟨finalSection,"sá"⟩ = false := by decide

end Panini.Certified.WordJoins
