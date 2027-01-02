import Panini.Whole.ColorStem
import Panini.Whole.ClassStem

/-!
# Effective feminine suffix at 4.1.47–49 and 61–64

A single analysed nominal determines the title relation, the last member
before compound sandhi, the class meaning of the whole, gender distribution,
register and contextual ajādi membership. The grade of the suffix is computed
from the actual markers of the winning operation. The only background here is
4.1.4 on short a and unchanged inflection elsewhere. Assume no additional
affix sources (including 4.1.39–46, 50–60 and 65 onward), supplementary
bases or conflicting homonym analyses. Input strings are unaccented IAST.
The supplied constituent, meaning and gaṇa analyses are trusted, as is ṇvi
history. No suffix, rule number or derivational priority comes from the input.

Following the Kāśikā on 49, the linked names receive only the augment
from 49, so the title grant itself must have survived. In the four special
senses 49 supplies both. The plain mātula alternative retains that grant.
Exclude divine Sūryā, whose separate cāp treatment would make a ṭāp fallback
incorrect. For vāh restrict to Vedic ṇvi, before ūṭh. For the two fixed forms
use the ordinary-language reading of the Kāśikā, omitting sporadic Vedic
extensions. For class terms take short a and the vāla reading and ajādi
priority of Certified.FeminineDerivations. 64 is a grant on the class
meaning of the compound even on the feminine-only reading excluded by 63.

Kāśikā, Nyāsa and Bālamanoramā
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.47.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.48.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.49.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.61.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.62.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.63.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.64.htm

Output is pre-inflection. Pitch concerns only the suffix. The optional
short-vowel consumer computes one boundary, before y loss, ṇatva and
other later operations. Neither automatic stem analysis nor attestation
of every feature combination is claimed.
-/

namespace Panini.Whole.EarlyOverride

open Certified FeminineAffixes FeminineDerivations
open Batch.B008 (Phone)
open Batch.B032 (Pitch)

structure Input where
  s : Stem
  sense : ClassTerms.Denotation := .individual
  onlyFemale : Bool := false
  ajadi : Bool := false

def citation (s : Stem) := if s.first = "" then s.word else s.last

def nominal (x : Input) : Feminines.Stem :=
  { word := x.s.word, citation := citation x.s,
    basis := if x.s.basis = .pratipadika then .stem else .other,
    gender := if x.s.feminine then .feminine else .masculine,
    subordinate := x.s.dependent, vedic := x.s.vedic,
    classes := if x.ajadi then [.ajadi] else [] }

def classQuery (x : Input) : ClassTerms.Input :=
  ⟨nominal x, x.sense, x.onlyFemale, if x.s.first = "" then none else some x.s.first,
    x.s.word, .ngis⟩

def Scope (x : Input) : Prop :=
  Principal x.s ∧
  (Ends x.s 'a' ∨ Ends x.s 'i' ∨ Ends x.s 'u' ∨ Ends x.s 'ū' ∨
    (x.s.vedic ∧ x.s.nvi ∧ ∃ p, p ++ ['v','ā','h'] = x.s.word.toList)) ∧
  (x.s.word = "sūrya" → x.s.deity = false) ∧
  (x.ajadi → Ends x.s 'a') ∧ (x.s.first ≠ "" → x.s.last ≠ "")

def admitted (x : Input) :=
  active x.s &&
  (FeminineAffixes.ends x.s 'a' || FeminineAffixes.ends x.s 'i' || FeminineAffixes.ends x.s 'u' || FeminineAffixes.ends x.s 'ū' ||
    (x.s.vedic && x.s.nvi && ['v','ā','h'].isSuffixOf x.s.word.toList)) &&
  (x.s.word != "sūrya" || !x.s.deity) && (!x.ajadi || FeminineAffixes.ends x.s 'a') &&
  (x.s.first == "" || x.s.last != "")

theorem domain (x : Input) : admitted x ↔ Scope x := by
  simp only [admitted, Scope, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    active_iff, ends_iff, beq_iff_eq, bne_iff_ne, List.isSuffixOf_iff_suffix,
    List.IsSuffix, and_assoc, or_assoc]
  cases h : x.ajadi <;> by_cases e : x.s.first = "" <;>
    by_cases w : x.s.word = "sūrya" <;> simp [e,w]

private theorem principal {x : Input} (h : Scope x) : Feminines.Principal (nominal x) := by
  obtain ⟨a,b,c⟩ := h.1
  simp [Feminines.Principal,Feminines.Feminine,nominal,a,b,c]

/-! Every ground is observable even when a more specific operation
changes the result. In particular a title remains a *reason* for ī
when the operation consisting solely of adding ī is unavailable. -/

inductive Reason where
  | vedicBhu | title | carrier | friend | childless | general | plant
  deriving DecidableEq, Repr

def reasons : List Reason :=
  [.vedicBhu, .title, .carrier, .friend, .childless, .general, .plant]

def ClassUseOK (x : Input) := ClassTerms.Jati x.sense ∧ x.ajadi = false

def General (x : Input) :=
  ClassUseOK x ∧ x.onlyFemale = false ∧ Ends x.s 'a' ∧
    ((∃ p, p ++ ['y','a'] = x.s.word.toList) →
      citation x.s = "haya" ∨ citation x.s = "gavaya" ∨ citation x.s = "mukaya" ∨
      citation x.s = "matsya" ∨ citation x.s = "manuṣya")

def Plant (x : Input) :=
  ClassUseOK x ∧ x.s.first ≠ "" ∧ Ends x.s 'a' ∧
  (x.s.last = "pāka" ∨ x.s.last = "karṇa" ∨ x.s.last = "parṇa" ∨
   x.s.last = "puṣpa" ∨ x.s.last = "phala" ∨ x.s.last = "mūla" ∨ x.s.last = "vāla")

def Ground (x : Input) : Reason → Prop
  | .vedicBhu => x.s.vedic ∧ Ends x.s 'u' ∧
      (x.s.word = "bhu" ∨ x.s.last = "bhu" ∨ "bhu" ∈ x.s.innerFinals)
  | .title => Ends x.s 'a' ∧ x.s.maleTitle ∧ x.s.link = .throughMale ∧
      .gopalakadi ∉ x.s.classes
  | .carrier => x.s.vedic ∧ Ends x.s 'h' ∧ x.s.nvi ∧
      (x.s.last = "vāh" ∨ x.s.word = "vāh" ∨ "vāh" ∈ x.s.innerFinals)
  | .friend => x.s.vedic = false ∧ (x.s.word = "sakhi" ∨
      (x.s.word = "sakha" ∧ x.s.first = "saha" ∧ x.s.last = "kha" ∧ x.s.bahuvrihi))
  | .childless => x.s.vedic = false ∧ x.s.word = "aśiśu" ∧
      x.s.bahuvrihi ∧ x.s.first = "nañ" ∧ x.s.last = "śiśu"
  | .general => General x
  | .plant => Plant x

def plain (x : Input) := Operation.attach x.s.word .ngis
def inserted (x : Input) := Operation.augment x.s.word "ān" (decide (x.s.word = "ācārya")) .ngis

def test (x : Input) : Reason → Bool
  | .vedicBhu => check vedicBhu ⟨x.s, plain x⟩
  | .title => check title ⟨x.s, plain x⟩
  | .carrier => x.s.vedic && FeminineAffixes.ends x.s 'h' && check carrier ⟨x.s, plain x⟩
  | .friend => Particular.fixed ⟨x.s, plain x, "sakhī"⟩
  | .childless => Particular.fixed ⟨x.s, plain x, "aśiśvī"⟩
  | .general => ClassTerms.common ClassTerms.ordinary (classQuery x)
  | .plant => FeminineAffixes.ends x.s 'a' && ClassTerms.common ClassTerms.compound (classQuery x)

def grounds (x : Input) := reasons.filter (test x)

private theorem assigned {x : Input} (d : Scope x) :
    ClassTerms.Assignment (classQuery x) ↔ ClassUseOK x := by
  simp only [ClassTerms.Assignment, classQuery, principal d, true_and]
  cases a : x.ajadi <;> simp [nominal,a,ClassUseOK]

-- connects: Panini.Certified.FeminineAffixes | Panini.Certified.FeminineDerivations | grounds_iff | Recover the concurrent title, fixed-form, Vedic and class grounds from one principal nominal and its terminal analysis.
theorem grounds_iff {x : Input} (d : Scope x) (r : Reason) :
    r ∈ grounds x ↔ Ground x r := by
  have m : r ∈ reasons := by cases r <;> decide
  rw [grounds,List.mem_filter,and_iff_right m]
  cases r with
  | vedicBhu => simp [test,exactVedicBhu.iff_spec,vedicBhuSpec,Appends,plain,d.1,Ground]
  | title =>
    simp [test,exactTitle.iff_spec,titleSpec,Appends,plain,d.1,Ground]
    exact fun _ _ _ _ => d.2.2.1
  | carrier => simp [test,exactCarrier.iff_spec,carrierSpec,Appends,plain,d.1,ends_iff,Ground,and_assoc]
  | friend | childless =>
    simp [test,Particular.exactFixed.iff_spec,Particular.fixedSpec,plain,d.1,Ground,
      show "sakhī" ≠ "aśiśvī" by decide, show "aśiśvī" ≠ "sakhī" by decide]
  | general =>
    rw [test,ClassTerms.exactKind.iff_spec,ClassTerms.ordinarySpec,assigned d]
    rfl
  | plant =>
    rw [test,Bool.and_eq_true,ends_iff,ClassTerms.exactPlant.iff_spec,
      ClassTerms.compoundSpec,assigned d]
    by_cases f : x.s.first = "" <;>
      simp [Ground,Plant,classQuery,nominal,citation,f,and_assoc,and_left_comm,and_comm]

def Special (x : Input) := ∃ r, Ground x r

def special (x : Input) := !(grounds x).isEmpty

theorem special_iff {x : Input} (d : Scope x) : special x ↔ Special x := by
  simp only [special, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · intro h
    obtain ⟨r,m⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨r,(grounds_iff d r).mp m⟩
  · rintro ⟨r,m⟩
    exact List.ne_nil_of_mem ((grounds_iff d r).mpr m)

/-! The personal and independent clauses of 49 have different prerequisites.
No independent grant comes merely from being a name in the list. -/

def Personal (s : Stem) :=
  s.word = "indra" ∨ s.word = "varuṇa" ∨ s.word = "bhava" ∨ s.word = "śarva" ∨
  s.word = "rudra" ∨ s.word = "mṛḍa" ∨ s.word = "mātula" ∨ s.word = "ācārya"

def Independent (s : Stem) :=
  ((s.word = "hima" ∨ s.word = "araṇya") ∧ s.meaning = "greatness") ∨
  (s.word = "yava" ∧ s.meaning = "fault") ∨ (s.word = "yavana" ∧ s.meaning = "script")

def Augment (x : Input) :=
  (Personal x.s ∧ Ground x .title) ∨ Independent x.s

def freeName (s : Stem) := ["hima","araṇya","yava","yavana"].contains s.word

def insert (x : Input) :=
  check anuk ⟨x.s,inserted x⟩ && (freeName x.s || (grounds x).contains .title)

def retain (x : Input) := check anuk ⟨x.s,plain x⟩

private theorem separate {s : Stem} (h : Personal s) : freeName s = false := by
  rcases h with h|h|h|h|h|h|h|h <;> rw [freeName,h] <;> decide

private theorem independent {s : Stem} (h : Independent s) : freeName s := by
  rcases h with ⟨h|h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> rw [freeName,h] <;> decide

-- connects: Panini.Certified.FeminineAffixes | Panini.Certified.FeminineDerivations | insertion_iff | Use the recovered title licence for personal ānuk and permit the four meaning-specific cases independently of it.
theorem insertion_iff {x : Input} (d : Scope x) : insert x ↔ Augment x := by
  simp only [insert,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,grounds_iff d,
    exactAnuk.iff_spec,anukSpec,d.1,inserted,eq_self_iff_true,true_or,and_true,true_and]
  change (((Personal x.s ∧ x.s.link = .throughMale) ∨ Independent x.s) ∧ _) ↔ _
  constructor
  · rintro ⟨(⟨p,_⟩|i),g⟩
    · exact .inl ⟨p,g.resolve_left (fun y => Bool.false_ne_true ((separate p).symm.trans y))⟩
    · exact .inr i
  · rintro (⟨p,g⟩|i)
    · exact ⟨.inl ⟨p,g.2.2.1⟩,.inr g⟩
    · exact ⟨.inr i,.inl (independent i)⟩

private theorem retain_iff {x : Input} (d : Scope x) (a : Augment x) :
    retain x ↔ x.s.word = "mātula" := by
  have k : AugmentDomain x.s := by
    rcases a with ⟨p,g⟩|i
    · exact .inl ⟨p,g.2.2.1⟩
    · exact .inr i
  simp [retain,exactAnuk.iff_spec,anukSpec,d.1,k,Appends,plain]

def background (x : Input) :=
  Feminines.run Feminines.regularA ⟨nominal x,x.s.word,.tap⟩

private theorem background_iff {x : Input} (d : Scope x) :
    background x ↔ Ends x.s 'a' := by
  rw [background,Feminines.exactTap.iff_spec,Feminines.regularASpec,
    and_iff_right (principal d).1]
  have e : Feminines.Gana.ajadi ∈ (nominal x).classes ↔ x.ajadi := by
    cases a : x.ajadi <;> simp [nominal,a]
  rw [e]
  exact ⟨fun h => h.1.elim d.2.2.2.1 id,fun a => ⟨.inr a,rfl⟩⟩

inductive Choice where
  | withAn | direct | ordinary | unchanged
  deriving DecidableEq, Repr

def Licensed (x : Input) (a : Choice) :=
  Scope x ∧ match a with
    | .withAn => Augment x
    | .direct => (Augment x ∧ x.s.word = "mātula") ∨ (¬ Augment x ∧ Special x)
    | .ordinary => ¬ Augment x ∧ ¬ Special x ∧ Ends x.s 'a'
    | .unchanged => ¬ Augment x ∧ ¬ Special x ∧ ¬ Ends x.s 'a'

def choices (x : Input) : List Choice :=
  if admitted x then
    if insert x then if retain x then [.withAn,.direct] else [.withAn]
    else if special x then [.direct]
    else if background x then [.ordinary] else [.unchanged]
  else []

-- connects: Panini.Certified.FeminineDerivations | Panini.Certified.Feminines | choices_iff | Resolve the special grounds against 4.1.4, retaining the plain alternative only where ānuk permits it and separating unchanged stems from ṭāp.
theorem choices_iff (x : Input) (a : Choice) : a ∈ choices x ↔ Licensed x a := by
  by_cases d : Scope x
  · simp only [choices,(domain x).mpr d,if_true,Licensed,d,true_and]
    by_cases i : Augment x
    · rw [if_pos ((insertion_iff d).mpr i)]
      by_cases m : x.s.word = "mātula" <;> cases a <;>
        simp [retain_iff d i,m,i]
    · rw [if_neg (mt (insertion_iff d).mp i)]
      by_cases g : Special x
      · rw [if_pos ((special_iff d).mpr g)]
        cases a <;> simp [i,g]
      · rw [if_neg (mt (special_iff d).mp g)]
        by_cases b : Ends x.s 'a' <;> cases a <;> simp [background_iff d,b,i,g]
  · simp [choices,Licensed,domain,d]

theorem productive (x : Input) : choices x ≠ [] ↔ Scope x := by
  unfold choices
  by_cases d : Scope x
  · rw [if_pos ((domain x).mpr d)]
    split <;> split <;> simp [d]
    split <;> decide
  · simp [domain,d]

theorem optional_iff (x : Input) :
    (choices x).length = 2 ↔ Scope x ∧ Augment x ∧ x.s.word = "mātula" := by
  by_cases d : Scope x
  · by_cases i : Augment x
    · simp only [choices,(domain x).mpr d,(insertion_iff d).mpr i,if_true,d,i,true_and]
      by_cases m : x.s.word = "mātula" <;> simp [retain_iff d i,m]
    · simp only [choices,(domain x).mpr d,if_true,if_neg (mt (insertion_iff d).mp i)]
      split <;> simp [i]
      split <;> decide
  · simp [choices,domain,d]

/-! The second pass receives precisely the selected suffix. For the bare
branch even the empty marker list and absence of pitch are checked.
The retained augment and its ṇatva flag belong to the operation trace. -/

def suffix : Choice → Option ClassStem.Ending
  | .withAn | .direct => some .ngis
  | .ordinary => some .tap
  | .unchanged => none

def operation (x : Input) : Choice → Operation
  | .withAn => inserted x
  | .direct => plain x
  | .ordinary => .attach x.s.word .tap
  | .unchanged => .attach x.s.word .bare

def select : Pass Input Choice (Option ClassStem.Ending) where
  accepts := Scope
  allows x a e := Licensed x a ∧ e = suffix a
  run x := (choices x).map fun a => (a,suffix a)
  checked := by
    intro x a e
    simp only [List.mem_map,Prod.mk.injEq,choices_iff]
    constructor
    · rintro ⟨_,m,rfl,rfl⟩
      exact ⟨m,rfl⟩
    · rintro ⟨m,rfl⟩
      exact ⟨a,m,rfl,rfl⟩
  progress := by
    intro x
    rw [← productive]
    constructor
    · intro h
      obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨a,_,(choices_iff x a).mp m,rfl⟩
    · rintro ⟨a,_,h,_⟩
      exact List.ne_nil_of_mem ((choices_iff x a).mpr h)

structure Sound where
  vowel : List Phone
  pitch : Option Pitch
  deriving DecidableEq

def vocalize : Option ClassStem.Ending → Sound
  | none => ⟨[],none⟩
  | some e => ⟨ClassStem.visible e,some (ClassStem.pitch e)⟩

def removed : Option ClassStem.Ending → List Phone
  | none => []
  | some e => ClassStem.deleted e

def Pronounced : Option ClassStem.Ending → List Phone → Sound → Prop
  | none, m, s => m = [] ∧ s = ⟨[],none⟩
  | some e, m, s => ClassStem.Marked e s.vowel m ∧
      ∃ p, s.pitch = some p ∧ ClassStem.Accented s.vowel m p

theorem pronounced_iff (e : Option ClassStem.Ending) (m : List Phone) (s : Sound) :
    Pronounced e m s ↔ m = removed e ∧ s = vocalize e := by
  cases e with
  | none => rfl
  | some a =>
    rcases s with ⟨v,p⟩
    simp only [Pronounced,ClassStem.marking_iff,removed,vocalize]
    constructor
    · rintro ⟨⟨rfl,rfl⟩,u,rfl,h⟩
      cases (ClassStem.accent_iff _ _).mp h
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,k⟩
      cases k
      exact ⟨⟨rfl,rfl⟩,_,rfl,(ClassStem.accent_iff _ _).mpr rfl⟩

def readSuffix : Pass (Option ClassStem.Ending) (List Phone) Sound where
  accepts _ := True
  allows := Pronounced
  run e := [(removed e,vocalize e)]
  checked := by intro e m s; simp [pronounced_iff]
  progress := by
    intro e
    exact iff_of_true trivial ⟨_,_,(pronounced_iff _ _ _).mpr ⟨rfl,rfl⟩⟩

def grammar := select.chain readSuffix (by intro _ _ _ _; trivial)

theorem progression (x : Input) : grammar.run x ≠ [] ↔ Scope x :=
  (grammar.productive x).symm

def results (x : Input) : List (Operation × Sound) :=
  (grammar.run x).map fun t => (operation x t.1.1, t.2)

def Derives (x : Input) (o : Operation) (s : Sound) :=
  ∃ a, Licensed x a ∧ o = operation x a ∧ ∃ m, Pronounced (suffix a) m s

-- connects: Panini.Whole.ClassStem | Panini.Certified.FeminineDerivations | complete | Recover a winning operation and a deletion and pitch analysis of its actual suffix, including the distinct branches with coincident ī.
theorem complete (x : Input) (o : Operation) (s : Sound) :
    (o,s) ∈ results x ↔ Derives x o s := by
  rw [results,List.mem_map]
  constructor
  · rintro ⟨⟨⟨a,e,m⟩,z⟩,h,p⟩
    change (operation x a,z) = (o,s) at p
    cases p
    obtain ⟨⟨l,u⟩,k⟩ := (grammar.checked _ _ _).mp h
    change e = suffix a at u
    subst e
    exact ⟨a,l,rfl,m,k⟩
  · rintro ⟨a,l,rfl,m,k⟩
    exact ⟨((a,suffix a,m),s),(grammar.checked _ _ _).mpr ⟨⟨l,rfl⟩,k⟩,rfl⟩

theorem run_length (x : Input) : (results x).length = (choices x).length := by
  simp [results,grammar,Pass.chain,select,readSuffix,List.flatMap_map,Function.comp_def]
  induction choices x with
  | nil => rfl
  | cons _ _ ih => simp [ih,Nat.add_comm]

/-- All seven reasons are tested on finite input. The only branching
happens before a single parse of the suffix of each surviving choice. -/
theorem bounded (x : Input) : (results x).length ≤ 2 := by
  rw [run_length]
  unfold choices
  split
  · split
    · split <;> decide
    · split
      · decide
      · split <;> decide
  · decide

/-- Discard the augment and its flag and infer the effective marked
suffix from the audible vowel and its pitch. The two ānuk choices both
have the *same* suffix and neither introduces a low ī. -/
def recover (s : Sound) : Option Mark :=
  if s = ⟨[],none⟩ then some .bare
  else if s = ⟨[Batch.B008.oral .ii],some .udatta⟩ then some .ngis
  else if s = ⟨[Batch.B008.oral .aa],some .anudatta⟩ then some .tap
  else none

def mark : Operation → Option Mark
  | .attach _ m | .augment _ _ _ m => some m
  | _ => none

theorem recovered {x : Input} {o : Operation} {s : Sound} (h : (o,s) ∈ results x) :
    recover s = mark o := by
  obtain ⟨a,_,rfl,m,k⟩ := (complete x o s).mp h
  rw [((pronounced_iff _ _ _).mp k).2]
  cases a <;> rfl

theorem fallback_iff (x : Input) :
    some .tap ∈ (grammar.outputs x).map recover ↔
      Scope x ∧ ¬ Augment x ∧ ¬ Special x ∧ Ends x.s 'a' := by
  rw [List.mem_map]
  constructor
  · rintro ⟨z,h,k⟩
    obtain ⟨⟨a,e,m⟩,⟨l,u⟩,p⟩ := (grammar.realizes _ _).mp h
    change e = suffix a at u
    subst e
    change Pronounced (suffix a) m z at p
    rw [((pronounced_iff _ _ _).mp p).2] at k
    cases a with
    | ordinary => exact l
    | withAn | direct =>
      exact False.elim ((by decide : recover (vocalize (some .ngis)) ≠ some .tap) k)
    | unchanged => exact False.elim ((by decide : recover (vocalize none) ≠ some .tap) k)
  · intro h
    exact ⟨vocalize (some .tap),(grammar.realizes _ _).mpr
      ⟨(.ordinary,some .tap,removed (some .tap)),⟨h,rfl⟩,
        (pronounced_iff (some .tap) _ _).mpr ⟨rfl,rfl⟩⟩,rfl⟩

/-! A short-vowel split is checked against the original stem. The ā of
ānuk first contracts with a in the same window as the ordinary a + ā
of ClassStem. Record n here, before the separate question of ṇatva.
The non-short inputs still have full suffix and accent results above. -/

def spell (b : ColorStem.Input) : Choice → String
  | .withAn => ColorStem.join b .regular ++ "nī"
  | .direct => ColorStem.join b .longI
  | .ordinary | .unchanged => ColorStem.join b .regular

def Written (b : ColorStem.Input) : Choice → String → Prop
  | .withAn,w => b.vowel = .a ∧ w = b.front ++ "ānī"
  | .direct,w => ColorStem.Written b .longI w
  | .ordinary,w => b.vowel = .a ∧ w = b.front ++ "ā"
  | .unchanged,w => b.vowel ≠ .a ∧ w = ColorStem.word b

private theorem augmentEnds {x : Input} (h : Augment x) : Ends x.s 'a' := by
  rcases h with ⟨_,t⟩|i
  · exact t.1
  · rw [← ends_iff]
    rcases i with ⟨e|e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> rw [FeminineAffixes.ends,e] <;> decide

private theorem spelling {x : Input} {b : ColorStem.Input} {a : Choice}
    (e : ColorStem.word b = x.s.word) (h : Licensed x a) (w : String) :
    spell b a = w ↔ Written b a w := by
  have f : Ends x.s 'a' ↔ b.vowel = .a := by
    change (∃ p, x.s.word.toList = p ++ ['a']) ↔ _
    rw [← e,← List.getLast?_eq_some_iff]
    cases v : b.vowel <;> simp [ColorStem.word,ColorStem.letter,v]
  have j := (ColorStem.joined b .regular _).mp rfl
  cases a with
  | direct => exact ColorStem.joined b .longI w
  | withAn =>
    have v := f.mp (augmentEnds h.2)
    have q := j.resolve_right (fun k => k.1 v)
    simp [spell,Written,v,q.2,String.append_assoc,eq_comm]
  | ordinary =>
    have v := f.mp h.2.2.2
    have q := j.resolve_right (fun k => k.1 v)
    simp [spell,Written,v,q.2,eq_comm]
  | unchanged =>
    have v : b.vowel ≠ .a := mt f.mpr h.2.2.2
    have q := j.resolve_left (fun k => v k.1)
    simp [spell,Written,v,q.2,eq_comm]

def shortForms (x : Input) (b : ColorStem.Input) : List (Operation × String) :=
  if ColorStem.word b = x.s.word then
    (choices x).map fun a => (operation x a,spell b a)
  else []

-- connects: Panini.Whole.ColorStem | Panini.Certified.FeminineAffixes | short_iff | Check the short-vowel split, then carry the winning treatment through contraction or deletion or glide formation with its own augment status.
theorem short_iff (x : Input) (b : ColorStem.Input) (o : Operation) (w : String) :
    (o,w) ∈ shortForms x b ↔ ColorStem.word b = x.s.word ∧
      ∃ a, Licensed x a ∧ operation x a = o ∧ Written b a w := by
  by_cases e : ColorStem.word b = x.s.word
  · simp only [shortForms,e,if_true,List.mem_map,Prod.mk.injEq,choices_iff,true_and]
    constructor
    · rintro ⟨a,h,u,k⟩
      exact ⟨a,h,u,(spelling e h w).mp k⟩
    · rintro ⟨a,h,u,k⟩
      exact ⟨a,h,u,(spelling e h w).mpr k⟩
  · simp [shortForms,e]

theorem short_progress (x : Input) (b : ColorStem.Input) :
    shortForms x b ≠ [] ↔ ColorStem.word b = x.s.word ∧ Scope x := by
  by_cases e : ColorStem.word b = x.s.word <;> simp [shortForms,e,← productive]

/-! Examples and near misses. These are complete lists for the indicated
analyses. Controls with changed features test the interface in isolation. -/

private def vibhu : Input := {s := {word := "vibhu", last := "bhu", vedic := true}}
private def child : Input :=
  {s := {word := "aśiśu", first := "nañ", last := "śiśu", bahuvrihi := true}}
private def carries : Input :=
  {s := {word := "dityavāh", last := "vāh", nvi := true, vedic := true}}
private def nameOf (w : String) : Input :=
  {s := {word := w, maleTitle := true, link := .throughMale}, sense := .wife}
private def plant : Input :=
  {s := {word := "śālaparṇa",first := "śāla",last := "parṇa"},
   sense := .species, onlyFemale := true}
private def tri : Input :=
  {s := {word := "triphala",first := "tri",last := "phala"},
   sense := .species, onlyFemale := true, ajadi := true}

theorem registers :
    shortForms vibhu {front := "vibh",vowel := .u} =
      [(.attach "vibhu" .ngis,"vibhvī")] ∧
    choices {vibhu with s.vedic := false} = [.unchanged] ∧
    choices {s := {word := "svayambhū",last := "bhū",vedic := true}} = [.unchanged] ∧
    choices carries = [.direct] ∧ choices {carries with s.nvi := false} = [] ∧
    shortForms child {front := "aśiś",vowel := .u} =
      [(.attach "aśiśu" .ngis,"aśiśvī")] ∧
    choices {child with s.bahuvrihi := false} = [.unchanged] ∧
    choices {child with s.vedic := true} = [.unchanged] ∧
    shortForms {s := {word := "sakhi"}} {front := "sakh",vowel := .i} =
      [(.attach "sakhi" .ngis,"sakhī")] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem titles :
    shortForms (nameOf "gaṇaka") {front := "gaṇak"} =
      [(.attach "gaṇaka" .ngis,"gaṇakī")] ∧
    choices {nameOf "gaṇaka" with s.link := .none} = [.ordinary] ∧
    choices {nameOf "gopālaka" with s.classes := [.gopalakadi]} = [.ordinary] ∧
    choices {nameOf "sūrya" with s.deity := true} = [] ∧
    grounds (nameOf "indra") = [.title] ∧ choices (nameOf "indra") = [.withAn] ∧
    choices {nameOf "indra" with s.maleTitle := false} = [.ordinary] ∧
    shortForms (nameOf "mātula") {front := "mātul"} =
      [(.augment "mātula" "ān" false .ngis,"mātulānī"),(.attach "mātula" .ngis,"mātulī")] ∧
    (results (nameOf "ācārya")).map Prod.fst = [.augment "ācārya" "ān" true .ngis] ∧
    choices {s := {word := "yavana",meaning := "script"}} = [.withAn] ∧
    choices {s := {word := "yavana",meaning := "people"}} = [.ordinary] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem classes :
    choices {s := {word := "kṣatriya"},sense := .otherClass} = [.ordinary] ∧
    choices {s := {word := "matsya"},sense := .species} = [.direct] ∧
    grounds plant = [.plant] ∧ grounds {plant with onlyFemale := false} = [.general,.plant] ∧
    choices {plant with onlyFemale := false} = [.direct] ∧
    shortForms plant {front := "śālaparṇ"} = [(.attach "śālaparṇa" .ngis,"śālaparṇī")] ∧
    choices {plant with sense := .individual} = [.ordinary] ∧
    shortForms tri {front := "triphal"} = [(.attach "triphala" .tap,"triphalā")] ∧
    choices {plant with s.dependent := true} = [] ∧
    shortForms plant {front := "triphal"} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.EarlyOverride
