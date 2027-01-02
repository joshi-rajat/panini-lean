import Panini.Whole.EndNames
import Panini.Whole.NityaScale
import Panini.Whole.PrefixStack
import Panini.Whole.RelationGrants
import Panini.Certified.Sandhi

/-!
# Reading a boundary before and after a change in 8.2

For possessive matup take the positive paraphrase of 5.2.94, including the
intended possession or location even in a name. Compare the eight specific
whole-stem readings with the ordinary composition of stem and suffix. As in
B186, a lexical stipulation settles the whole stem, including ī in carmaṇvatī.
Do not add a second nasal to a stipulated stem. In the compositional branch,
follow EndNames on n-lopa, then 9–11 on the visible stem. The Vedic option
of 15 adds a choice outside those obligatory triggers. The open yavādi
list limits the productive change to v. Nuṭ consults the **original** edge
but augments the current suffix, which can already start with v.

The input gives a genuine lexical key in IAST and the prepared stem before
this n-lopa, allowing independent prior changes. The key identifies the
lexeme even when the visible segments differ. Exclude ahan, competing
affixes, independent lexical exceptions and later changes such as ṇatva,
accent and inflection. Compare the historical edge also before the two
gha suffixes of a nominal degree. Include tuṭ for bhūridāvan per the
supplement in Certified.WordEndings. The alternative formation in ī for
rathītara is outside the n-final branch.

For the lateral, check a restored prefix in the direct construction with
ayati or immediately before a following literal member. As in B186, the
focus is the segmented prefix before any later ru, with pra, parā, pari
and the prati control. This is a local replay of the contact, without
a general Tripādī scheduling claim. The bar reading of 3.3.84 supplies
literal gha, different from the degree designation of 1.1.22.

See Certified.WordEndings, B186, Whole.EndNames and the Kāśikā at
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.94.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.84.htm
-/

namespace Panini.Whole.PossessiveEdges

open Batch Certified WordEndings
open B126 (Phone Form)

def spell (xs : Form) := Integration.Nasal.spell (xs.map Grammar.Phonemes.from126)

structure Stem where
  key : String
  front : Form
  last : Phone
  vedic : Bool := false
  quality : Bool := false

def Stem.old (s : Stem) := s.front ++ [s.last]

/-- A nominal followed by a consonantal svādi suffix in the two
constructions considered here. -/
def bare (s : Stem) (pada : Bool) :=
  if dropN {front := s.front,last := s.last,pada,out := s.front}
  then s.front else s.old

def visible (s : Stem) := if s.last = .p .n then s.front else s.old

theorem bare_eq (s : Stem) {b : Bool} (h : b = true) : bare s b = visible s := by
  simp [bare,exactDropN.iff_spec,DropNSpec,FinalN,h,visible]

structure Input where
  stem : Stem
  support : Possession.Support
  naming : Bool := false
  reservoir : Bool := false
  goodRule : Bool := false
  extraYava : List String := []

def left (x : Input) := bare x.stem (EndNames.pada x.stem.old)

theorem left_eq (x : Input) : left x = visible x.stem :=
  bare_eq _ (EndNames.boundary _)

def mat : Form := [.p .m,.p .a,.p .t]
def changed : Form := [.p .v,.p .a,.p .t]

def query (x : Input) (z : Form) : AffixSite :=
  {key := x.stem.key,stem := left x,isName := x.naming,vedic := x.stem.vedic,
   extraYava := x.extraYava,form := mat,out := z}

def free (x : Input) := x.stem.key ∉ yavaList ∧ x.stem.key ∉ x.extraYava

def Forced (x : Input) :=
  free x ∧ (NearMa (visible x.stem).reverse ∨ EndsIn (visible x.stem) Jhay ∨ x.naming = true)

def Optional (x : Input) :=
  x.stem.vedic = true ∧ EndsIn (visible x.stem) Ir ∧ free x

def mustChange (x : Input) :=
  let q := query x changed
  maVat q || stopVat q || nameVat q

theorem site_iff (x : Input) (z : Form) : MatSite (query x z) ↔ free x := by
  simp [MatSite,query,mat,free]

theorem v_iff (x : Input) (z : Form) : WithV (query x z) ↔ z = changed := by
  simp [WithV,query,mat,changed]

theorem forced_iff (x : Input) : mustChange x = true ↔ Forced x := by
  simp only [mustChange,Bool.or_eq_true,exactMaVat.iff_spec,exactStopVat.iff_spec,
    exactNameVat.iff_spec,MaVatSpec,StopVatSpec,NameVatSpec,site_iff,v_iff,and_true]
  simp [Forced,query,left_eq,and_or_left,or_assoc]

theorem hymn_iff (x : Input) (z : Form) :
    hymnVat (query x z) = true ↔ Optional x ∧ (z = changed ∨ z = mat) := by
  rw [exactHymnVat.iff_spec,HymnVatSpec,site_iff,v_iff]
  simp [Optional,query,left_eq,and_assoc]

def choices (x : Input) :=
  if mustChange x then [changed]
  else if hymnVat (query x changed) then [mat,changed]
  else [mat]

def Right (x : Input) (z : Form) :=
  (Forced x ∧ z = changed) ∨
  (¬Forced x ∧ (z = mat ∨ (Optional x ∧ z = changed)))

theorem choices_iff (x : Input) (z : Form) : z ∈ choices x ↔ Right x z := by
  by_cases h : Forced x <;> by_cases v : Optional x <;>
    simp [choices,forced_iff,hymn_iff,Right,h,v]

def insert (x : Input) (z : Form) : AffixSite :=
  {query x z with stem := x.stem.old,form := z,out := .p .n :: z}

def augmented (x : Input) (z : Form) :=
  if nutMat (insert x z) then (insert x z).out else z

def Augment (x : Input) := x.stem.vedic = true ∧ AnEnding x.stem.old

theorem augmented_eq (x : Input) (z : Form) [Decidable (Augment x)] :
    augmented x z = if Augment x then .p .n :: z else z := by
  have t : nutMat (insert x z) = true ↔ Augment x := by
    simp [exactNutMat.iff_spec,NutMatSpec,insert,query,Augment]
  by_cases h : Augment x <;> simp [augmented,t,h]
  rfl

def regular (x : Input) := (choices x).map fun z => spell (left x ++ augmented x z)

def Composed (x : Input) (w : String) :=
  ∃ z, Right x z ∧
    ((Augment x ∧ w = spell (visible x.stem ++ .p .n :: z)) ∨
     (¬Augment x ∧ w = spell (visible x.stem ++ z)))

theorem regular_iff (x : Input) (w : String) : w ∈ regular x ↔ Composed x w := by
  classical
  by_cases h : Augment x <;>
    simp [regular,choices_iff,augmented_eq,left_eq,Composed,h,eq_comm (a := w)]

def lexeme : String → Lexeme
  | "āsana" => .asana
  | "asthi" => .asthi
  | "cakra" => .cakra
  | "kakṣyā" => .kaksya
  | "lavaṇa" => .lavana
  | "carman" => .carman
  | "udaka" => .udaka
  | "rājan" => .rajan
  | _ => .other

def prescribed (x : Input) (w : String) : Possessor :=
  {base := lexeme x.stem.key,naming := x.naming,waterRepository := x.reservoir,
   goodGovernment := x.goodRule,out := w}

def Fixed (x : Input) (w : String) :=
  SixNamesSpec (prescribed x w) ∨ UdanSpec (prescribed x w) ∨ GoodKingSpec (prescribed x w)

def stems := ["āsandīvat","aṣṭhīvat","cakrīvat","kakṣīvat","rumaṇvat","carmaṇvatī",
              "udanvat","rājanvat"]

def special (x : Input) := stems.filter fun w =>
  let q := prescribed x w
  sixNames q || udan q || goodKing q

theorem special_iff (x : Input) (w : String) : w ∈ special x ↔ Fixed x w := by
  simp only [special,List.mem_filter,Bool.or_eq_true,exactSixNames.iff_spec,
    exactUdan.iff_spec,exactGoodKing.iff_spec,or_assoc,Fixed]
  apply and_iff_right_of_imp
  simp only [SixNamesSpec,UdanSpec,GoodKingSpec,prescribed]
  rintro (⟨_,_,⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩⟩|
    ⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩) <;> simp [stems]

def grant (x : Input) := Possession.test Possession.ordinary ⟨x.support,.matup⟩

def possess (x : Input) :=
  if grant x then
    let words := special x
    if words.isEmpty then regular x else words
  else []

def Possessive (x : Input) (w : String) :=
  Possession.Appropriate x.support ∧
   (Fixed x w ∨ (¬(∃ u, Fixed x u) ∧ Composed x w))

-- connects: Panini.Certified.Possession | Panini.Certified.WordEndings | possess_iff | The same existential paraphrase licenses matup before fixed-stem competition, the yavādi veto and Vedic alternatives.
-- connects: Panini.Certified.Bases | Panini.Certified.WordEndings | possess_iff | The svādi boundary licenses deletion on the ordinary route while the historical an still governs the augment on the chosen suffix.
theorem possess_iff (x : Input) (w : String) : w ∈ possess x ↔ Possessive x w := by
  have g : grant x = true ↔ Possession.Appropriate x.support := by
    simp only [grant,Possession.exactMatup.iff_spec,and_true]
  have e : (special x).isEmpty = true ↔ ¬∃ u, Fixed x u := by
    simp only [← special_iff]
    cases special x <;> simp
  simp only [possess,Possessive]
  split
  · rename_i p
    rw [and_iff_right (g.mp p)]
    split
    · rename_i k
      have absent := e.mp k
      have no : ¬Fixed x w := fun h => absent ⟨_,h⟩
      simp [regular_iff,absent,no]
    · rename_i k
      simp [special_iff,mt e.mpr k]
  · rename_i p
    simp [mt g.mpr p]

/-! ## Gha on a ranked nominal

Reuse the frame and designation of NityaScale. Set the register on the
actual comparison, since it matters to the later augment. Both ranks
and the interpretation of the comparison expression are supplied.
We follow only consonant-initial degrees here.
-/

open B112 (Degree)

def comparison (s : Stem) (r : Nitya.Scale) : Comparisons.Comparison :=
  ⟨if s.quality then .quality else .otherNominal,r.rank,r.standard,r.frame,
    if s.vedic then .vedic else .ordinary⟩

def degrees (s : Stem) (r : Nitya.Scale) :=
  (Comparisons.ordinaryDegree (comparison s r)).filter Nitya.gha

theorem degrees_iff (s : Stem) (r : Nitya.Scale) (d : Degree) :
    d ∈ degrees s r ↔ r.standard < r.rank ∧ d = Nitya.selected r.frame := by
  have offer : d ∈ Comparisons.ordinaryDegree (comparison s r) ↔
      Comparisons.generalDegree ⟨comparison s r,d⟩ :=
    (Comparisons.test_iff _ ⟨comparison s r,d⟩).symm.trans
      (Comparisons.exactQualityFilter.iff_spec _)
  rw [degrees,List.mem_filter,offer,Nitya.pair]
  cases h : r.frame <;> cases q : s.quality <;> cases d <;>
    simp [Comparisons.generalDegree,Comparisons.feasible,Comparisons.nominal,
      Comparisons.higher,Comparisons.narrower,comparison,Nitya.selected,h,q]

def edge (s : Stem) (d : Degree) (tag : Bases.Title) : Bases.Edge :=
  let a : Bases.Suffix :=
    {family := .afterSupThroughKap (if d == .tarap then "tarap" else "tamap"),
     markers := [.p],onset := .t}
  ⟨s.old.map Phone.radical,some a,tag⟩

def degreePada (s : Stem) (d : Degree) :=
  Bases.classify Bases.svadi (edge s d .pada) &&
  !Bases.classify Bases.bha (edge s d .bha)

theorem degree_boundary (s : Stem) (d : Degree) : degreePada s d = true := by
  rw [degreePada,Bool.and_eq_true,Bases.exactSvadi.iff_spec,Bool.not_eq_true',
    ← Bool.not_eq_true,Bases.exactBha.iff_spec]
  refine ⟨⟨_,rfl,⟨.inr ⟨_,rfl⟩,rfl⟩,rfl⟩,?_⟩
  rintro ⟨a,ha,_,_,h,_⟩
  cases ha
  exact (by decide : ¬(Sound.t = .y ∨ Sound.t ∉ decode .h 14)) h

def suffix : Degree → Affix
  | .tarap => .tarap
  | .tamap => .tamap
  | _ => .other

def exponent : Degree → Form
  | .tarap => [.p .t,.p .a,.p .r,.p .a]
  | .tamap => [.p .t,.p .a,.p .m,.p .a]
  | _ => []

def augmentSound (s : Stem) : Phone :=
  if s.key == "bhūridāvan" then .p .t else .p .n

def attempt (s : Stem) (d : Degree) : AffixSite :=
  {key := s.key,stem := s.old,vedic := s.vedic,suffix := suffix d,
   form := exponent d,out := augmentSound s :: exponent d}

def degreeRight (s : Stem) (d : Degree) :=
  let q := attempt s d
  if nutGha q then q.out else q.form

def Expanded (s : Stem) (d : Degree) (z : Form) :=
  ((s.vedic = false ∨ s.last ≠ .p .n) ∧ z = exponent d) ∨
  (s.vedic = true ∧ s.last = .p .n ∧
    ((s.key = "bhūridāvan" ∧ z = .p .t :: exponent d) ∨
     (s.key ≠ "bhūridāvan" ∧ z = .p .n :: exponent d)))

theorem degree_right (s : Stem) (d : Degree) (a : d = .tarap ∨ d = .tamap) (z : Form) :
    z = degreeRight s d ↔ Expanded s d z := by
  have t : nutGha (attempt s d) = true ↔ s.vedic = true ∧ s.last = .p .n := by
    rw [exactNutGha.iff_spec]
    rcases a with rfl|rfl <;> by_cases k : s.key = "bhūridāvan" <;>
      simp [NutGhaSpec,attempt,suffix,Stem.old,augmentSound,k]
  by_cases k : s.key = "bhūridāvan" <;> cases h : s.vedic <;> by_cases n : s.last = .p .n <;>
    simp only [degreeRight,t,Expanded,k,h,n] <;> simp [attempt,augmentSound,k,n]

def degreesOf (s : Stem) (r : Nitya.Scale) :=
  (degrees s r).map fun d => spell (bare s (degreePada s d) ++ degreeRight s d)

def DegreeWord (s : Stem) (r : Nitya.Scale) (w : String) :=
  r.standard < r.rank ∧
    ∃ z, Expanded s (Nitya.selected r.frame) z ∧ w = spell (visible s ++ z)

-- connects: Panini.Certified.PronounScope | Panini.Certified.WordEndings | degree_words | Only the degree selected as gha takes the Vedic onset after the original n, with tuṭ for bhūridāvan.
-- connects: Panini.Certified.Comparisons | Panini.Certified.Bases | degree_words | A strict rank advantage provides the consonant-initial suffix at the svādi boundary where the final nasal is lost.
theorem degree_words (s : Stem) (r : Nitya.Scale) (w : String) :
    w ∈ degreesOf s r ↔ DegreeWord s r w := by
  have a : Nitya.selected r.frame = .tarap ∨ Nitya.selected r.frame = .tamap := by
    cases r.frame <;> decide
  simp only [degreesOf,List.mem_map,degrees_iff,DegreeWord,
    bare_eq s (degree_boundary s _),← degree_right s _ a]
  constructor
  · rintro ⟨_,⟨h,rfl⟩,rfl⟩
    exact ⟨h,_,rfl,rfl⟩
  · rintro ⟨h,_,rfl,rfl⟩
    exact ⟨_,⟨h,rfl⟩,rfl⟩

/-! ## The r of a prefix

The output for ayati stops at the prefixed ay member, before any
personal ending. The key "ayati" identifies the following verb.
Compute the shared contact with initial a also for the aṅka branch.
-/

inductive Pre where
  | pra | para | pari | prati
  deriving DecidableEq

def Pre.key : Pre → String
  | .pra => "pra" | .para => "parā" | .pari => "pari" | .prati => "prati"

def Pre.before : Pre → Form
  | .pra | .prati => [.p .p]
  | .para | .pari => [.p .p,.p .a]

def Pre.after : Pre → Form
  | .pra => [.p .a]
  | .para => [.aa]
  | .pari => [.p .i]
  | .prati => [.p .a,.p .t,.p .i]

def Pre.span (p : Pre) (liquid : Sound) := p.before ++ .p liquid :: p.after

theorem preverbs (p : Pre) : spell (p.span .r) = p.key ∧ p.key ∈ B015.pradi := by
  cases p <;> exact ⟨rfl,by decide⟩

structure Verb where
  pre : Pre
  governor : Nat
  nextVerb : Nat
  links : List Nat
  reference : Certified.Particles.Reference := .nonSubstantial
  gap : List String := []

def governs (x : Verb) :=
  Stack.marked ⟨x.governor,.other "ayati",true⟩
    {word := x.pre.key,reference := x.reference,related := x.links}

def Linked (x : Verb) :=
  x.reference = .nonSubstantial ∧ x.governor ∈ x.links ∧
  x.governor = x.nextVerb ∧ x.gap = []

theorem governs_iff (x : Verb) : governs x = true ↔
    x.reference = .nonSubstantial ∧ x.governor ∈ x.links := by
  simp [governs,Stack.marked_iff,Stack.Member,(preverbs x.pre).2]

def aySite (x : Verb) : Liquid :=
  {key := x.pre.key,role := if governs x then .preverb else .other,
   left := x.pre.before,right := x.pre.after,next := "ayati",
   governor := x.governor,nextVerb := x.nextVerb,gap := x.gap,out := x.pre.span .l}

theorem lateral_iff (x : Verb) :
    ayati (aySite x) = true ↔ Linked x ∧ x.pre ≠ .prati := by
  rw [exactAyati.iff_spec]
  have role : (aySite x).role = .preverb ↔
      x.reference = .nonSubstantial ∧ x.governor ∈ x.links := by
    rw [← governs_iff]
    cases h : governs x <;> simp [aySite,h]
  rw [AyatiSpec,role]
  cases h : x.pre <;>
    simp [Linked,Shows,aySite,h,Pre.after,Pre.key,Pre.span,and_assoc]

def intoA (p : Phone) : Form :=
  if Sandhi.homogeneous ⟨.ordinary p,Sandhi.basic .a,true,[Sandhi.aa]⟩ then [.aa]
  else if Sandhi.beforeVowel Sandhi.yan
    ⟨.ordinary p,Sandhi.basic .a,true,[Sandhi.basic .y,Sandhi.basic .a]⟩
    then [.p .y,.p .a] else [p,.p .a]

theorem contacts :
    intoA (.p .a) = [.aa] ∧ intoA .aa = [.aa] ∧ intoA (.p .i) = [.p .y,.p .a] := by
  have a (p : Phone) (h : p = .p .a ∨ p = .aa) :
      Sandhi.Homogeneous ⟨.ordinary p,Sandhi.basic .a,true,[Sandhi.aa]⟩ := by
    rcases h with rfl|rfl <;>
      exact ⟨rfl,Sandhi.aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩
  have n : ¬Sandhi.Homogeneous ⟨.ordinary (.p .i),Sandhi.basic .a,true,[Sandhi.aa]⟩ := by
    rintro ⟨_,v,h,_,e⟩
    have eq : v = Sandhi.aa := (List.cons.inj e).1.symm
    simp [Sandhi.Family,eq,Sandhi.aa,Sandhi.ii,Sandhi.Letter.base,Phone.radical] at h
  have y : Sandhi.BeforeVowel Sandhi.yanRows
      ⟨.ordinary (.p .i),Sandhi.basic .a,true,[Sandhi.basic .y,Sandhi.basic .a]⟩ :=
    ⟨rfl,.inl (by decide),.i,[Sandhi.basic .y],rfl,by decide,rfl⟩
  refine ⟨if_pos ((Sandhi.exactHomogeneous.iff_spec _).mpr (a _ (.inl rfl))),
    if_pos ((Sandhi.exactHomogeneous.iff_spec _).mpr (a _ (.inr rfl))),?_⟩
  rw [intoA,if_neg (mt (Sandhi.exactHomogeneous.iff_spec _).mp n),
    if_pos ((Sandhi.exactGlide.iff_spec _).mpr y)]

def joinA (p : Form) (afterA : String) :=
  spell (p.dropLast ++ intoA (p.getLast?.getD (.p .a))) ++ afterA

def prefixed (x : Verb) : Option String :=
  if ayati (aySite x) then some (joinA (aySite x).out "y")
  else if x.pre == .prati && governs x && x.governor == x.nextVerb && x.gap.isEmpty then
    some (joinA (x.pre.span .r) "y")
  else none

def ayMember : Pre → String
  | .pra => "plāy"
  | .para => "palāy"
  | .pari => "palyay"
  | .prati => "pratyay"

theorem ay_spelling (p : Pre) :
    joinA (p.span (if p == .prati then .r else .l)) "y" = ayMember p := by
  obtain ⟨a,b,c⟩ := contacts
  cases p <;> simp [joinA,Pre.span,Pre.before,Pre.after,a,b,c] <;> rfl

-- connects: Panini.Certified.Particles | Panini.Certified.WordEndings | ay_member | The linked non-substantial occurrence provides the prefix role and the restored phone count decides the lateral change.
-- connects: Panini.Certified.WordEndings | Panini.Certified.Sandhi | ay_member | The lateral alternation sees the restored prefix, whose final vowel then determines the spelling of the contact with ay.
theorem ay_member (x : Verb) (w : String) :
    prefixed x = some w ↔ Linked x ∧ w = ayMember x.pre := by
  have e : (x.pre == .prati && governs x && x.governor == x.nextVerb && x.gap.isEmpty) =
      true ↔ x.pre = .prati ∧ Linked x := by
    simp [Linked,governs_iff,and_assoc]
  have f := ay_spelling x.pre
  unfold prefixed
  split
  · rename_i h
    obtain ⟨k,p⟩ := (lateral_iff ..).mp h
    have t : (aySite x).out = x.pre.span .l := rfl
    simp [p] at f
    simp [t,k,f,eq_comm]
  · rename_i h
    split
    · rename_i g
      obtain ⟨p,k⟩ := e.mp g
      simp only [beq_iff_eq,p,if_true] at f
      simp [k,p,f,eq_comm]
    · rename_i g
      have no : ¬ Linked x := by
        intro k
        by_cases p : x.pre = .prati
        · exact g (e.mpr ⟨p,k⟩)
        · exact h ((lateral_iff ..).mpr ⟨k,p⟩)
      simp [no]

def neighbor (w : String) (gap : List String) (liquid : Sound) : Liquid :=
  {key := "pari",role := .preverb,left := Pre.pari.before,right := Pre.pari.after,
   next := w,gap,out := Pre.pari.span liquid}

def alternatives (w : String) (gap : List String) :=
  [Sound.r,.l].filter fun liquid => pari (neighbor w gap liquid)

theorem alternatives_iff (w : String) (gap : List String) (liquid : Sound) :
    liquid ∈ alternatives w gap ↔
      gap = [] ∧ (w = "gha" ∨ w = "aṅka") ∧ (liquid = .r ∨ liquid = .l) := by
  simp [alternatives,exactPari.iff_spec,PariSpec,Shows,neighbor,Pre.span,
    Pre.before,Pre.after]
  simp only [and_assoc,and_comm,and_left_comm,or_comm,and_self,and_self_left]

def splice (w : String) (liquid : Sound) :=
  if w == "aṅka" then joinA (Pre.pari.span liquid) "ṅka"
  else spell (Pre.pari.span liquid) ++ w

def members (w : String) (gap : List String) :=
  (alternatives w gap).map (splice w)

theorem anka : splice "aṅka" .r = "paryaṅka" ∧ splice "aṅka" .l = "palyaṅka" := by
  simp [splice,joinA,Pre.span,Pre.before,Pre.after,contacts.2.2]
  exact ⟨rfl,rfl⟩

-- connects: Panini.Certified.WordEndings | Panini.Certified.Sandhi | pari_members | Each permitted prefix variant takes yaṇ before aṅka while the literal gha member preserves the vowel.
theorem pari_members (w : String) (gap : List String) (z : String) :
    z ∈ members w gap ↔ gap = [] ∧
      ((w = "gha" ∧ (z = "parigha" ∨ z = "paligha")) ∨
       (w = "aṅka" ∧ (z = "paryaṅka" ∨ z = "palyaṅka"))) := by
  simp only [members,List.mem_map,alternatives_iff]
  constructor
  · rintro ⟨_,⟨g,(rfl|rfl),(rfl|rfl)⟩,rfl⟩
    · exact ⟨g,.inl ⟨rfl,.inl rfl⟩⟩
    · exact ⟨g,.inl ⟨rfl,.inr rfl⟩⟩
    · exact ⟨g,.inr ⟨rfl,.inl anka.1⟩⟩
    · exact ⟨g,.inr ⟨rfl,.inr anka.2⟩⟩
  · rintro ⟨g,⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩⟩
    · exact ⟨.r,⟨g,.inl rfl,.inl rfl⟩,rfl⟩
    · exact ⟨.l,⟨g,.inl rfl,.inr rfl⟩,rfl⟩
    · exact ⟨.r,⟨g,.inr rfl,.inl rfl⟩,anka.1⟩
    · exact ⟨.l,⟨g,.inr rfl,.inr rfl⟩,anka.2⟩

/-- Start from the root, word context and interpretation. Retain just
the pair consisting of the innermost prefix and the new nominal. -/
def bar (x : ActionRelations.Input) :=
  let d := RelationGrants.plain "gh" .ap
  if ActionRelations.hanForms ActionRelations.barTest [("gh",ActionRelations.add .ap)]
      (RelationGrants.site x d)
  then members (d.host ++ String.mk (RelationGrants.audible d.ending)) [] else []

-- connects: Panini.Certified.ActionRelations | Panini.Certified.WordEndings | bar_words | In an instrument name the replacement of han plus the surviving vowel of ap gives the literal gha required by pari.
theorem bar_words (x : ActionRelations.Input) (w : String) :
    w ∈ bar x ↔ ActionRelations.Han x ∧ x.name = true ∧ x.sense = .means ∧
      ActionRelations.With x .pari ∧ (w = "parigha" ∨ w = "paligha") := by
  have a : String.mk (RelationGrants.audible .ap) = "a" :=
    congrArg Prod.fst (RelationGrants.inventory .ap).2.2
  simp only [bar,List.mem_ite_nil_right,ActionRelations.exactBar.iff_spec]
  simp only [ActionRelations.BarReading,ActionRelations.Result,RelationGrants.site,
    RelationGrants.plain,RelationGrants.code,ActionRelations.add,pari_members,a]
  simp [and_assoc]

/-! ## Local controls

Use the examples of Certified.WordEndings at 11–17, 19 and 22.
Vary the interpretation, register, attachment and links independently.
-/

private def sample (key : String) (front : Form) (last : Phone) : Input :=
  {stem := {key,front,last},support := Possession.owner}

private def king := sample "rājan" [.p .r,.aa,.p .j,.p .a] (.p .n)
private def skin := sample "carman" [.p .c,.p .a,.p .r,.p .m,.p .a] (.p .n)
private def water := sample "udaka" [.p .u,.p .d,.p .a,.p .k] (.p .a)

example : possess king = ["rājavat"] ∧
    possess {king with goodRule := true} = ["rājanvat"] ∧
    possess {king with stem.vedic := true} = ["rājanvat"] ∧
    possess {king with goodRule := true,support.instances := 0} = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

example : possess skin = ["carmavat"] ∧
    possess {skin with naming := true} = ["carmaṇvatī"] ∧
    possess {skin with naming := true,stem.vedic := true} = ["carmaṇvatī"] :=
  ⟨rfl,rfl,rfl⟩

example : possess water = ["udakavat"] ∧
    possess {water with reservoir := true} = ["udanvat"] ∧
    possess {water with naming := true} = ["udanvat"] ∧
    possess {water with naming := true,support.aspect := .incidental} = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

private def snake := sample "ahi" [.p .a,.p .h] .ii
private def cane := sample "ikṣu" [.p .i,.p .k,.p .«ṣ»] (.p .u)
private def gold := sample "hari" [.p .h,.p .a,.p .r] (.p .i)

example : possess snake = ["ahīmat"] ∧
    possess {snake with naming := true} = ["ahīvat"] ∧
    possess {snake with naming := true,extraYava := ["ahi"]} = ["ahīmat"] ∧
    possess {cane with naming := true} = ["ikṣumat"] :=
  ⟨rfl,rfl,rfl,rfl⟩

example : possess gold = ["harimat"] ∧
    possess {gold with stem.vedic := true} = ["harimat","harivat"] ∧
    possess {gold with stem.vedic := true,naming := true} = ["harivat"] ∧
    possess {gold with stem.vedic := true,extraYava := ["hari"]} = ["harimat"] :=
  ⟨rfl,rfl,rfl,rfl⟩

private def path : Stem :=
  {key := "supathin",front := [.p .s,.p .u,.p .p,.p .a,.p .th,.p .i],
   last := .p .n,vedic := true}
private def giver : Stem :=
  {key := "bhūridāvan",front := [.p .bh,.uu,.p .r,.p .i,.p .d,.aa,.p .v,.p .a],
   last := .p .n,vedic := true}

example : degreesOf path ⟨3,1,.pair⟩ = ["supathintara"] ∧
    degreesOf {path with vedic := false} ⟨3,1,.pair⟩ = ["supathitara"] ∧
    degreesOf path ⟨3,1,.unmarked⟩ = ["supathintama"] ∧
    degreesOf giver ⟨3,1,.pair⟩ = ["bhūridāvattara"] ∧
    degreesOf path ⟨2,2,.pair⟩ = [] := ⟨rfl,rfl,rfl,rfl,rfl⟩

private def direct (pre : Pre) : Verb :=
  {pre,governor := 7,nextVerb := 7,links := [7]}

example : prefixed (direct .pra) = some "plāy" ∧
    prefixed (direct .para) = some "palāy" ∧
    prefixed (direct .pari) = some "palyay" ∧
    prefixed (direct .prati) = some "pratyay" ∧
    prefixed {direct .pra with nextVerb := 8} = none ∧
    prefixed {direct .prati with links := [8]} = none ∧
    prefixed {direct .para with gap := ["upa"]} = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def bolt : ActionRelations.Input :=
  {key := "han",sounds := "han",left.chain := [.pari],name := true,sense := .means}

example : bar bolt = ["parigha","paligha"] ∧
    bar {bolt with sense := .action} = [] ∧
    bar {bolt with left.chain := [.pari,.upa]} = [] ∧
    members "aṅka" [] = ["paryaṅka","palyaṅka"] ∧
    members "gha" ["upa"] = [] ∧ members "tarap" [] = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.PossessiveEdges
