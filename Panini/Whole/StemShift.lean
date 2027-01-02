import Panini.Certified.Sandhi
import Panini.Certified.AugmentChoices
import Panini.Certified.Absolutives
import Panini.Certified.NominalBases

/-!
# Choosing the surviving aṅga at a 6.4 boundary

These are local decision procedures on analysed SLP1 segments. They take
the lexical and suffix histories of Certified.StemChanges and
Certified.NominalBases, including effective markers, original accent,
visible augments and word boundaries. Each input is for one locus.
The caller establishes the analysis, including consistency of tags with
sounds. The contrasts include synthetic controls that change a single
feature. No general sequencing of different loci, claim that every
analysis is attainable, or subsequent grading. We include sandhi only
in the explicitly identified contacts in the last section.

The readings are those of the Kāśikā cited with those certificates
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
and the local contrasts in Batch.B152. In particular we distinguish an
unchanged result positively prescribed by a prohibition from silence.
A competing general operation can only supply a result in the absence
of *any* stronger derivation. Results are lists interpreted by membership.
When reusing a query record as input its old output field is ignored.
-/

namespace Panini.Whole.StemShift
open Certified StemChanges

variable {α : Type}

/-- Prefer a whole set of options to a weaker set. In particular, a failed
test of the requested output cannot reactivate the weaker rule. -/
def prefer (xs ys : List α) := if xs.isEmpty then ys else xs

def Wins (P Q : α → Prop) (y : α) := P y ∨ (¬∃ z, P z) ∧ Q y

def Enumerates (xs : List α) (P : α → Prop) := ∀ y, y ∈ xs ↔ P y

theorem Enumerates.prefer {xs ys : List α} {P Q : α → Prop}
    (p : Enumerates xs P) (q : Enumerates ys Q) :
    Enumerates (StemShift.prefer xs ys) (Wins P Q) := by
  intro y
  simp only [Wins, ← p _, ← q _]
  cases xs with
  | nil => simp [StemShift.prefer]
  | cons x xs =>
    have h : ∃ z, z ∈ x :: xs := ⟨x,by simp⟩
    simp [StemShift.prefer,h]

theorem candidates {xs : List α} {b : α → Bool} {P : α → Prop}
    (h : ∀ y, b y = true ↔ P y) (total : ∀ y, P y → y ∈ xs) :
    Enumerates (xs.filter b) P := by
  intro y
  rw [List.mem_filter,h]
  exact and_iff_right_of_imp (total y)

theorem identity (x : α) : Enumerates [x] (· = x) := fun _ => List.mem_singleton

/-! ## Penultimate n

6.4.28–29 deliver finished inner nouns, so we keep those results
separate from the bare stems. In particular the root in the fixed
formation is reconstructed from the *same* cut. The unmarked Uṇādi man
is distinguished from the ordinary .other tag by its suffix history.
For the remaining choices compare Batch.B152.nChoice. -/

structure Penult where
  site : Middle
  prior : String := ""
  man : Bool := false

def nominalSuffix (x : Penult) : Option Batch.B152.Suffix :=
  match x.site.following.tag with
  | .ghan => some .ghan
  | .other => if x.man then some .man else none
  | _ => none

def fixed (x : Penult) (f : Batch.B152.Suffix) (s : String) : Fixed :=
  ⟨x.prior,String.mk x.site.old,f,x.site.sense,s⟩

def nouns (x : Penult) :=
  ["syada","avoda","eDa","odma","praSraTa","himaSraTa"].filter fun w =>
    (nominalSuffix x).any fun f => swiftness (fixed x f w) || special (fixed x f w)

def Noun (x : Penult) (w : String) :=
  ∃ f, nominalSuffix x = some f ∧ (Swiftness (fixed x f w) ∨ Special (fixed x f w))

theorem nouns_iff (x : Penult) : Enumerates (nouns x) (Noun x) := by
  apply candidates
  · intro w
    cases e : nominalSuffix x <;> simp [e,exactSpeed.iff_spec,exactFive.iff_spec,Noun]
  · rintro w ⟨f,_,h⟩
    simp only [Swiftness, Special, fixed] at h
    rcases h with ⟨_,_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ |
      ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> simp

def trialN (x : Middle) (y : Text) := {x with out := y}

def middle (x : Middle) :=
  let attempts := [x.left ++ [x.last],x.left ++ ['n',x.last]]
  let guard := attempts.filter fun y =>
    edit worship .keep (trialN x y) || edit twoGerunds .keep (trialN x y)
  let option := attempts.filter fun y =>
    edit optionalGerund .both (trialN x y) || edit breakCin .both (trialN x y)
  let loss := attempts.filter fun y =>
    edit threeSap .drop (trialN x y) || edit colorSap .drop (trialN x y) ||
    edit colorGhan .drop (trialN x y) || edit Middle.applicable .drop (trialN x y)
  prefer guard (prefer option (prefer loss [x.old]))

def Bar (x : Middle) (y : Text) := Worship (trialN x y) ∨ TwoGerunds (trialN x y)
def EitherN (x : Middle) (y : Text) :=
  OptionalGerund (trialN x y) ∨ BreakCin (trialN x y)
def LoseN (x : Middle) (y : Text) :=
  ThreeSap (trialN x y) ∨ ColorSap (trialN x y) ∨
  ColorGhan (trialN x y) ∨ RegularN (trialN x y)
def MiddleResult (x : Middle) :=
  Wins (Bar x) (Wins (EitherN x) (Wins (LoseN x) (· = x.old)))

theorem middle_iff (x : Middle) : Enumerates (middle x) (MiddleResult x) := by
  unfold middle MiddleResult
  refine Enumerates.prefer (candidates ?_ ?_) (.prefer (candidates ?_ ?_)
    (.prefer (candidates ?_ ?_) (identity x.old)))
  · intro y
    simp only [Bool.or_eq_true, exactHonor.iff_spec, exactGerunds.iff_spec, Bar]
  · intro y h
    rcases h with ⟨_,_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ <;> simp only [Retain,trialN] at e <;> simp [e]
  · intro y
    simp only [Bool.or_eq_true,exactOptionalGerund.iff_spec,exactBreak.iff_spec,EitherN]
  · intro y h
    rcases h with ⟨_,_,_,_,(e|e)⟩ | ⟨_,_,_,_,(e|e)⟩ <;>
      simp only [Loss,Retain,trialN] at e <;> simp [e]
  · intro y
    simp only [Bool.or_eq_true,exactThree.iff_spec,exactColor.iff_spec,exactGhan.iff_spec,
      exactRegularN.iff_spec,LoseN,or_assoc]
  · intro y h
    rcases h with ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,_,e⟩ | ⟨_,_,_,e⟩ <;>
      simp only [Loss,trialN] at e <;> simp [e]

inductive Product where
  | innerNoun (s : String)
  | stem (s : Text)
  deriving DecidableEq

def penultimate (x : Penult) :=
  prefer ((nouns x).map Product.innerNoun) ((middle x.site).map Product.stem)

def FixedResult (x : Penult) : Product → Prop
  | .innerNoun w => Noun x w
  | .stem _ => False

def StemResult (x : Penult) : Product → Prop
  | .stem w => MiddleResult x.site w
  | .innerNoun _ => False

theorem penultimate_iff (x : Penult) :
    Enumerates (penultimate x) (Wins (FixedResult x) (StemResult x)) := by
  apply Enumerates.prefer
  · intro p
    cases p <;> simp [FixedResult,nouns_iff x _]
  · intro p
    cases p <;> simp [StemResult,middle_iff x.site _]

private def nj : Middle :=
  { left := "ra".toList, penult := 'n', last := 'j', following := sap, out := [] }

theorem penultContrast :
    middle nj = ["raj".toList] ∧
    middle {nj with left := "sa".toList} = ["saj".toList] ∧
    middle {nj with following := {sap with tag := .other}} = ["ranj".toList] ∧
    middle {nj with following := {tag := .cin, sounds := ['i']}, left := "Ba".toList}
      = ["Baj".toList,"Banj".toList] ∧
    middle {nj with left := ['a'], last := 'c', following := kta, sense := .worship}
      = ["anc".toList] ∧
    middle {nj with left := ['a'], last := 'c', following := kta} = ["ac".toList] := by
  decide

private def flow : Penult :=
  {site := {nj with left := "sya".toList,last := 'd',following := ghan,sense := .speed}}

theorem fixedContrast :
    penultimate flow = [.innerNoun "syada"] ∧
    penultimate {flow with site := {flow.site with sense := .ordinary}} =
      [.stem "syand".toList] ∧
    penultimate {site := {flow.site with left := ['u']},prior := "ava"} =
      [.innerNoun "avoda"] := by decide

/-! ## Final nasal

We solve the competition in 37–42 and 45, at the pre-coalescence
boundary of StemChanges. As in Derivation.AngaChange, the lexical
ā replacement supersedes the early deletion and san with ktic has its
own three-way resolution. The distinct y-initial grants 43–44, tuk
and the lengthening of a penult lie outside this comparison. -/

def edgeN (x : Final) (w : Text) := {x with out := w}

def nasalForms (x : Final) :=
  let options := [x.left ++ ['A'],x.old,x.left]
  let three := options.filter fun y =>
    lastRun specialKtic [.longA,.keep,.omit] (edgeN x y)
  let lexical := options.filter fun y =>
    lastRun inKvi [.omit] (edgeN x y) || lastRun beforeVit [.longA] (edgeN x y) ||
    lastRun beforeSan [.longA] (edgeN x y)
  let exceptions := options.filter fun y =>
    lastRun kticBlock [.keep] (edgeN x y) || withLyap (edgeN x y)
  let basic := [x.left].filter fun y => lastRun standard [.omit] (edgeN x y)
  prefer three (prefer lexical (prefer exceptions (prefer basic [x.old])))

def Lexical (x : Final) (y : Text) :=
  InKvi (edgeN x y) ∨ BeforeVit (edgeN x y) ∨ BeforeSan (edgeN x y)

def Early (x : Final) (y : Text) :=
  KticBlock (edgeN x y) ∨ WithLyap (edgeN x y)

def NasalResult (x : Final) :=
  Wins (fun y => SpecialKtic (edgeN x y)) (Wins (Lexical x) (Wins (Early x)
    (Wins (fun y => Standard (edgeN x y)) (· = x.old))))

theorem nasal_iff (x : Final) : Enumerates (nasalForms x) (NasalResult x) := by
  unfold nasalForms NasalResult
  refine Enumerates.prefer (candidates ?_ ?_) (.prefer (candidates ?_ ?_)
    (.prefer (candidates ?_ ?_) (.prefer (candidates ?_ ?_) (identity x.old))))
  · exact fun _ => exactThreeWays.iff_spec _
  · intro y h
    rcases h with ⟨_,n,_,(e|e|e)⟩ <;>
      simp only [edgeN] at n e <;> simp [Final.old,e,n]
  · intro y
    simp only [Bool.or_eq_true,exactGam.iff_spec,exactVit.iff_spec,exactSan.iff_spec,
      Lexical,or_assoc]
  · intro y h
    rcases h with ⟨_,l,_,_,e⟩ | ⟨_,_,e⟩ | ⟨_,_,_,e⟩
    · simp only [edgeN] at l e
      simp [l,e]
    all_goals simp only [edgeN] at e; simp [e]
  · intro y
    simp only [Bool.or_eq_true,exactKtic.iff_spec,exactLyap.iff_spec,Early]
  · intro y h
    rcases h with ⟨_,_,e⟩ | ⟨_,_,(e|⟨m,e⟩)⟩
    · simp only [edgeN] at e
      simp [Final.old,e]
    · simp only [edgeN] at e
      simp [e]
    · simp only [edgeN] at m e
      simp [Final.old,m,e]
  · exact fun _ => exactStandard.iff_spec _
  · intro y h
    exact List.mem_singleton.mpr h.2.2.2

/-- Regardless of what weaker conditions hold, no fourth output can
escape via the ordinary rule, and all three survive. -/
theorem three_exact (x : Final) (v : x.verb = .sanoti) (n : x.last = 'n')
    (k : x.following.tag = .ktic) (w : Text) :
    w ∈ nasalForms x ↔ w = x.left ++ ['A'] ∨ w = x.old ∨ w = x.left := by
  have hit : ∃ y, SpecialKtic (edgeN x y) := ⟨x.left,v,n,k,.inr (.inr rfl)⟩
  rw [nasal_iff x w,NasalResult,Wins]
  simp only [hit,not_true_eq_false,false_and,or_false]
  simp only [SpecialKtic,edgeN,v,n,k,
    Final.old,true_and]

private def voyage : Final :=
  {left := ['g','a'],last := 'm',following := lyap,unaccentedTeaching := true,
   verb := .gam,out := []}

private def giving : Final :=
  {left := ['s','a'],last := 'n',following := {kta with tag := .ktic,sounds := ['t','i']},
   group := .tanadi,verb := .sanoti,out := []}

theorem nasalContrasts :
    nasalForms voyage = ["gam".toList,"ga".toList] ∧
    nasalForms {voyage with following := {kta with tag := .kvip,sounds := []}} =
      ["ga".toList] ∧
    nasalForms {voyage with following := {tag := .vit,sounds := []}} =
      ["gaA".toList] ∧
    nasalForms giving = ["saA".toList,"san".toList,"sa".toList] ∧
    nasalForms {giving with verb := .tanoti,left := "ta".toList} = ["tan".toList] ∧
    nasalForms {giving with following := {giving.following with tag := .other}} =
      ["saA".toList] ∧
    nasalForms {giving with following := {tag := .san,sounds := "isa".toList,it := true}} =
      ["san".toList] := by decide

/-! ## Which boundary has the ārdhadhātuka condition?

Here we derive the status for ordinary non-personal suffixes under
3.4.114 from the basis and markers. The letter ś is written S at the
SLP1 interface. Only śit matters to this designation. Personal liṭ and
liṅ, Vedic double designation and other reclassifications are outside.
The Boolean below is positive only for a recipient *of this heading*
whose suffix actually satisfies the inherited condition. -/

open NominalBases (heading)
open Absolutives (Basis)

def designation (b : Basis) (ms : Text) : Absolutives.Designation :=
  {basis := b,personal := none,markers := if ms.contains 'S' then ['ś'] else [],
   out := [.ardhadhatuka]}

def licensed (n : Nat) (b : Basis) (ms : Text) :=
  heading 46 69 .ardha ⟨n,[.anga],[.ardha,.anga]⟩ &&
    Absolutives.assigns (designation b ms) .ardhadhatuka

def Scoped (n : Nat) (b : Basis) (ms : Text) :=
  47 ≤ n ∧ n ≤ 68 ∧ b = .dhatoh ∧ 'S' ∉ ms

-- connects: Panini.Certified.NominalBases | Panini.Certified.Absolutives | licensed_iff | Intersect the transmitted requirement with the nonpersonal suffix designation.
theorem licensed_iff (n : Nat) (b : Basis) (ms : Text) :
    licensed n b ms = true ↔ Scoped n b ms := by
  simp only [licensed, Bool.and_eq_true, NominalBases.exactArdha.iff_spec,
    Absolutives.exactRemainder.iff_spec, Absolutives.RemainderSpec,
    designation,Scoped,List.mem_range'_1]
  by_cases h : 'S' ∈ ms <;> simp [h,and_assoc,Nat.lt_succ_iff]

def roastForms (b : Basis) (ms root : Text) :=
  [root,NominalBases.rearrange root].filter fun y =>
    NominalBases.roast ⟨root, licensed 47 b ms, ms, y⟩

def RoastResult (b : Basis) (ms root y : Text) :=
  b = .dhatoh ∧ 'S' ∉ ms ∧ 'k' ∉ ms ∧ 'N' ∉ ms ∧ root = "Brasj".toList ∧
    (y = "Brasj".toList ∨ y = "Barj".toList)

theorem roast_iff (b : Basis) (ms root : Text) :
    Enumerates (roastForms b ms root) (RoastResult b ms root) := by
  apply candidates
  · intro y
    simp [NominalBases.exactRoast.iff_spec, licensed_iff,Scoped,RoastResult,NominalBases.w,
      and_assoc]
  · intro y h
    rcases h with ⟨_,_,_,_,rfl,rfl|rfl⟩ <;> decide

theorem roastContrast :
    roastForms .dhatoh [] "Brasj".toList = ["Brasj".toList,"Barj".toList] ∧
    roastForms .dhatoh ['k'] "Brasj".toList = [] ∧
    roastForms .dhatoh ['S','p'] "Brasj".toList = [] ∧
    roastForms .nominal [] "Brasj".toList = [] ∧
    licensed 68 .dhatoh [] ∧ ¬licensed 69 .dhatoh [] := by decide

/-! A final ya is given as a cut, irrespective of whether it is a whole
unit. On the retained branch of the ky option, and on a mere substring,
the short a alone must be lost under 48. -/

structure YaCut where
  before : Text
  source : YaSource
  following : Affix

def atYa (x : YaCut) (w : Text) : YaSite := ⟨x.before,['y','a'],x.source,x.following,w⟩

def atA (x : YaCut) (w : Text) : Final :=
  {left := x.before ++ ['y'],last := 'a',following := x.following,out := w}

def wholeYa (x : YaCut) := [x.before].filter fun w => removeYa (atYa x w)
def finalA (x : YaCut) :=
  [x.before ++ ['y']].filter fun w => lastRun shortA [.omit] (atA x w)

def yaForms (x : YaCut) :=
  let ky := (wholeYa x ++ finalA x).filter fun w => chooseYa (atYa x w)
  prefer ky (prefer (wholeYa x) (prefer (finalA x) [x.before ++ ['y','a']]))

def YaResult (x : YaCut) :=
  Wins (fun w => ChooseYa (atYa x w)) (Wins (fun w => RemoveYa (atYa x w))
    (Wins (fun w => ShortA (atA x w)) (· = x.before ++ ['y','a'])))

theorem ya_iff (x : YaCut) : Enumerates (yaForms x) (YaResult x) := by
  have whole : Enumerates (wholeYa x) (fun w => RemoveYa (atYa x w)) :=
    candidates (fun _ => exactYa.iff_spec _) (fun _ h => List.mem_singleton.mpr h.2.2)
  have vowel : Enumerates (finalA x) (fun w => ShortA (atA x w)) :=
    candidates (fun _ => exactShortA.iff_spec _) (fun _ h => List.mem_singleton.mpr h.2.2)
  unfold yaForms YaResult
  refine Enumerates.prefer (candidates (fun _ => exactKy.iff_spec _) ?_)
    (.prefer whole (.prefer vowel (identity _)))
  intro y h
  rw [List.mem_append, whole y, vowel y]
  rcases h with ⟨frame,src,(loss|keep)⟩
  · exact .inl ⟨frame,src.imp_right Or.inl,loss⟩
  · exact .inr ⟨frame.1,rfl,keep⟩

private def wood : YaCut :=
  ⟨"samiD".toList,.kyac,{tag := .trc,sounds := "itf".toList,secondary := true,it := true}⟩

theorem yaContrast :
    yaForms wood = ["samiD".toList,"samiDy".toList] ∧
    yaForms {wood with source := .otherYa} = ["samiD".toList] ∧
    yaForms {wood with source := .part} = ["samiDy".toList] ∧
    yaForms {wood with following := sap} = ["samiDya".toList] := by decide

/-! Compare the general and niṣṭhā deletion domains for ṇi with the
positive ay of 55. The special tṛc and lyap rules have separate
derivations in KinNasal and GerundStem and are outside this comparison.
The input cut precedes final i, whatever its morphological source. -/

def niForms (x : NiSite) :=
  let ay := [x.before ++ ['a','y']].filter fun w =>
    niRun (fun q => [Tag.amPerfect,.anta,.alu,.ayya,.itnu,.isnu].contains q.following.tag)
      [['a','y']] {x with out := w}
  let loss := [x.before].filter fun w =>
    niRun (fun q => !q.following.it && ![Tag.kta,.ktavatu].contains q.following.tag)
      [[]] {x with out := w} ||
    niRun (fun q => [Tag.kta,.ktavatu].contains q.following.tag && q.following.it)
      [[]] {x with out := w}
  prefer ay (prefer loss [x.before ++ ['i']])

def NiResult (x : NiSite) :=
  Wins (fun w => Six {x with out := w}) (Wins
    (fun w => PlainNi {x with out := w} ∨ Participle {x with out := w})
    (· = x.before ++ ['i']))

theorem ni_iff (x : NiSite) : Enumerates (niForms x) (NiResult x) := by
  unfold niForms NiResult
  refine Enumerates.prefer (candidates ?_ ?_) (.prefer (candidates ?_ ?_) (identity _))
  · exact fun _ => exactSix.iff_spec _
  · exact fun _ h => List.mem_singleton.mpr h.2.2
  · intro w
    rw [Bool.or_eq_true]
    exact or_congr (exactNi.iff_spec _) (exactParticiple.iff_spec _)
  · intro w h
    exact List.mem_singleton.mpr (h.elim (·.2.2.2) (·.2.2.2))

private def work : NiSite :=
  {before := "kAr".toList,source := .nic,following := kta,out := []}

theorem niContrast :
    niForms work = ["kAri".toList] ∧
    niForms {work with following := {kta with sounds := "ita".toList,it := true}}
      = ["kAr".toList] ∧
    niForms {work with following := {kta with tag := .other}} = ["kAr".toList] ∧
    niForms {work with following := {tag := .amPerfect,sounds := "Am".toList,secondary := true}}
      = ["kAray".toList] := by decide

/-! At the ghvādi boundary compare 66 with 69 and its own qualification
70. We leave the separate liṅ comparison of GhuElide outside the domain. -/

def longForms (x : LongSite) :=
  let old := x.left ++ [x.last]
  let me := [x.left ++ ['i'],x.left ++ ['A']].filter fun w => transferI {x with out := w}
  let bar := [x.left ++ ['A']].filter fun w => ghuRetain {x with out := w}
  let raise := [x.left ++ ['I']].filter fun w => ghuI {x with out := w}
  prefer me (prefer bar (prefer raise [old]))

def LongResult (x : LongSite) :=
  Wins (fun w => TransferI {x with out := w}) (Wins (fun w => GhuRetain {x with out := w})
    (Wins (fun w => GhuI {x with out := w}) (· = x.left ++ [x.last])))

theorem long_iff (x : LongSite) : Enumerates (longForms x) (LongResult x) := by
  unfold longForms LongResult
  refine Enumerates.prefer (candidates ?_ ?_) (.prefer (candidates ?_ ?_)
    (.prefer (candidates ?_ ?_) (identity _)))
  · exact fun _ => exactTransferI.iff_spec _
  · intro y h
    simpa using h.2.2.2
  · exact fun _ => exactGhuRetain.iff_spec _
  · exact fun _ h => List.mem_singleton.mpr h.2.2.2
  · exact fun _ => exactGhuI.iff_spec _
  · exact fun _ h => List.mem_singleton.mpr h.2.2

private def handover : LongSite :=
  {left := ['m'],last := 'A',entry := .meng,following := lyap,out := []}

theorem longContrast :
    longForms handover = ["mi".toList,"mA".toList] ∧
    longForms {handover with entry := .mang} = ["mA".toList] ∧
    longForms {handover with following := {lyap with tag := .yak}} =
      ["mI".toList] := by decide

/-! ## Evidence at a past-tense locus

The Vedic extension shares the ordinary prohibition. A cited reversal
can independently reinstate an augment or remove the ordinary one.
The evidence is a collection of utterances in context, not flags attached
to individual candidates. Compare the examples in NominalBases for āyunak
and janiṣṭhā, with the newly supplied accent tracked separately. -/

open NominalBases (VersePast ReversedPast Attested)

abbrev Accented := Text × Option Nat

def readPast (x : VersePast) (p : Accented) :=
  {x with site := {x.site with out := p}}

def pastForms (x : VersePast) : List Accented :=
  let base := x.site.first :: x.site.tail
  [(base,none),('a' :: base,some 0),('A' :: base,some 0)].filter fun p =>
    let y := readPast x p
    NominalBases.reversedPast y || forbidPast y.site ||
      (x.site.link != .prohibitiveMang &&
        ((!(vowels.contains x.site.first) && addPast 'a' y.site) || longPast y.site ||
          NominalBases.extension y))

def PastResult (x : VersePast) (p : Accented) :=
  let y := readPast x p
  ReversedPast y ∨ ForbidPast y.site ∨
    (x.site.link ≠ .prohibitiveMang ∧
      ((x.site.first ∉ vowels ∧ AddPast 'a' y.site) ∨ LongPast y.site ∨
       (x.vedic ∧ AddPast 'A' y.site ∧ Attested x.evidence p.1)))

-- connects: Panini.Certified.StemChanges | Panini.Certified.NominalBases | past_iff | Combine prohibitive scope and vowel onset with evidence for exceptional Vedic augments or omissions.
theorem past_iff (x : VersePast) : Enumerates (pastForms x) (PastResult x) := by
  apply candidates
  · intro p
    simp only [Bool.or_eq_true,Bool.and_eq_true,NominalBases.exactPastReversal.iff_spec,
      exactForbidPast.iff_spec,exactPast.iff_spec,exactLongPast.iff_spec,
      NominalBases.exactVedicAt.iff_spec, PastResult,readPast,or_assoc]
    simp
  · rintro ⟨w,a⟩ h
    simp only [PastResult,ReversedPast,ForbidPast,LongPast,AddPast,readPast,
      List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h ⊢
    rcases h with ⟨_,_,_,(⟨_,(⟨_,e⟩|e)⟩|⟨_,e⟩)⟩ | ⟨_,_,e⟩ |
      ⟨_,(⟨_,_,e⟩|⟨_,_,e⟩|⟨_,⟨_,e⟩,_⟩)⟩ <;>
      first | exact .inl e | exact .inr (.inl e) | exact .inr (.inr e)

private def yoke : VersePast :=
  ⟨true,⟨.lang,.other,'y',"unak".toList,([],none)⟩,
    ⟨1,[],[],[(1,"Ayunak".toList)]⟩⟩

private def injunctive : VersePast :=
  ⟨true,⟨.lung,.other,'j',"aniz".toList,([],none)⟩,
    ⟨2,[],"WA".toList,[(2,"janizWA".toList)]⟩⟩

theorem pastContrast :
    pastForms yoke = [("ayunak".toList,some 0),("Ayunak".toList,some 0)] ∧
    pastForms {yoke with vedic := false} = [("ayunak".toList,some 0)] ∧
    pastForms {yoke with site := {yoke.site with link := .prohibitiveMang}} =
      [("yunak".toList,none),("Ayunak".toList,some 0)] ∧
    pastForms injunctive = [("janiz".toList,none),("ajaniz".toList,some 0)] ∧
    pastForms {injunctive with evidence := {injunctive.evidence with construction := 3}} =
      [("ajaniz".toList,some 0)] := by decide

/-! ## Which suffix is seen?

A shared conditioning occurrence at 6.4.76 and 64 hides the shortening
of ire. In the comparison of 63 with 82 the same-support exception for
yuṭ before yaṇ exposes the *new* onset. Both queries retain the actual
suffix. See Batch.B154.perfectIre and the exceptions documented at
NominalBases.exactView. -/

open NominalBases (Visibility Shared Ire)

def observe (v : Visibility) :=
  if NominalBases.inspect {v with readOut := v.after,retained := v.after} then
    v.after else v.before

theorem observe_hidden (v : Visibility) (h : Shared v) : observe v = v.before := by
  unfold observe
  split
  · rename_i test
    rcases ((NominalBases.exactView.iff_spec _).mp test).1 with ⟨_,e⟩ | ⟨no,_⟩
    · exact e
    · exact (no h).elim
  · rfl

theorem observe_open (v : Visibility) (h : ¬ Shared v) : observe v = v.after := by
  exact if_pos ((NominalBases.exactView.iff_spec
    {v with readOut := v.after,retained := v.after}).mpr ⟨.inr ⟨h,rfl⟩,rfl⟩)

/-- At this site both sources of ire are given the marked perfect
analysis. Only the ā-final branch of 64 is under investigation. The
caller supplies the external frame. Extend its left side with the
actual stem after ā deletion when consulting the citations. -/
def ireFrame (l : Text) (x : Ire) :=
  {x.evidence with left := x.evidence.left ++ l}

def ireView (x : Ire) (s : Text) : Visibility :=
  ⟨⟨6,4,76⟩,⟨6,4,64⟩,0,0,.other,.other,x.ending,s,[],[]⟩

def ireEdge (l : Text) (x : Ire) (s : Text) : Edge :=
  ⟨l,'A',{tag := .other, sounds := observe (ireView x s),marks := ['k'],secondary := true},l⟩

def perfect (l : Text) (x : Ire) :=
  ([x.ending,x.ending.tail].filter fun s =>
    aLopa (ireEdge l x s) &&
      NominalBases.re {x with evidence := ireFrame l x,out := s}).map (l ++ ·)

def PerfectResult (l : Text) (x : Ire) (w : Text) :=
  x.vedic ∧ (x.source = .irec ∨ x.source = .itWithRe) ∧ x.ending = "ire".toList ∧
  ∃ s, (s = "ire".toList ∨ s = "re".toList) ∧ Attested x.evidence w ∧ w = l ++ s

theorem readIre (l : Text) (x : Ire) (s : Text) (e : x.ending = "ire".toList) :
    aLopa (ireEdge l x s) := by
  have h : Shared (ireView x s) := by
    simp [Shared,ireView,NominalBases.InSection,List.mem_range'_1]
  have read : observe (ireView x s) = "ire".toList :=
    (observe_hidden _ h).trans e
  exact (exactALopa.iff_spec _).mpr
    ⟨rfl,rfl,⟨'i',['r','e'],read,by decide⟩,.inl (.inl (by simp [ireEdge])),rfl⟩

-- connects: Panini.Certified.NominalBases | Panini.Certified.StemChanges | perfect_iff | The retained Vedic re can coexist with ā deletion because the second operation reads ire.
theorem perfect_iff (l : Text) (x : Ire) : Enumerates (perfect l x) (PerfectResult l x) := by
  intro w
  simp only [perfect,List.mem_map,List.mem_filter,Bool.and_eq_true,
    NominalBases.exactRe.iff_spec,NominalBases.w, PerfectResult]
  constructor
  · rintro ⟨s,⟨_,⟨_,⟨v,k,e,a,b⟩⟩⟩,rfl⟩
    exact ⟨v,k,e,s,a,by simpa [Attested,ireFrame,List.append_assoc] using b,rfl⟩
  · rintro ⟨v,k,e,s,a,b,rfl⟩
    refine ⟨s,⟨?_,readIre l x s e,v,k,e,a,?_⟩,rfl⟩
    · rw [e]
      simpa only [List.mem_cons,List.not_mem_nil,or_false,
        show "ire".toList.tail = "re".toList by rfl] using a
    · simpa [Attested,ireFrame,List.append_assoc] using b

private def held : Ire :=
  ⟨true,.irec,"ire".toList,⟨1,[],[],[(1,"daDre".toList)]⟩,[]⟩

theorem dadhre :
    perfect "daD".toList held = ["daDre".toList] ∧
    perfect "daD".toList {held with source := .other} = [] ∧
    perfect "daDA".toList held = [] ∧
    ¬ aLopa ⟨"daD".toList,'A',{kta with sounds := "re".toList},"daD".toList⟩ := by decide

/-- The dhātu cut for yaṇ and the root identity for yuṭ are supplied
together. This projection stops at yaṇ competition, before any grade
or other substitution. -/
def bare (x : Many) := x.outside ++ x.internal ++ [x.last]
def glideY (x : Many) := x.outside ++ x.internal ++ ['y']
def withY (x : Many) := 'y' :: x.affix.sounds

def yutSite (r : DSource) (x : Many) : YuT :=
  ⟨r,bare x,x.affix,(bare x,withY x)⟩

def yutView (x : Many) : Visibility :=
  ⟨⟨6,4,63⟩,⟨6,4,82⟩,0,0,.yut,.yan,x.affix.sounds,withY x,[],[]⟩

def testGlide (x : Many) (s : Text) :=
  {x with affix := {x.affix with sounds := s},out := glideY x}

def yutBoundary (r : DSource) (x : Many) :=
  let inserted := augmentY (yutSite r x)
  let view := if inserted then observe (yutView x) else x.affix.sounds
  let stem := if manyY (testGlide x view) then glideY x else bare x
  (stem, if inserted then withY x else x.affix.sounds)

def Insert (r : DSource) (x : Many) :=
  r = .dingDecay ∧ x.affix.secondary ∧ Marked x.affix ∧ Begins (· ∈ vowels) x.affix

def YutResult (r : DSource) (x : Many) (p : Text × Text) :=
  (Insert r x ∧ p = (bare x,withY x)) ∨
  (¬Insert r x ∧ (((ManySite x ∧ IClass x.last) ∧ p = (glideY x,x.affix.sounds)) ∨
    (¬(ManySite x ∧ IClass x.last) ∧ p = (bare x,x.affix.sounds))))

theorem insert_iff (r : DSource) (x : Many) :
    augmentY (yutSite r x) ↔ Insert r x := by
  rw [exactYut.iff_spec]
  simp only [AugmentY,yutSite,Insert,Begins,withY]
  exact and_congr_right' (and_congr_right' (and_congr_right' (by
    constructor
    · rintro ⟨c,cs,e,v,_⟩
      exact ⟨c,cs,e,v⟩
    · rintro ⟨c,cs,e,v⟩
      exact ⟨c,cs,e,v,by rw [e]⟩)))

theorem inserted_blocks (x : Many) : ¬manyY (testGlide x (observe (yutView x))) := by
  have h : ¬Shared (yutView x) := fun k => k.2.2.2.2 ⟨rfl,rfl⟩
  rw [observe_open _ h, exactManyY.iff_spec]
  intro k
  obtain ⟨c,cs,e,v⟩ := k.1.2.2.2.2
  change 'y' :: x.affix.sounds = c :: cs at e
  cases e
  exact (by decide : 'y' ∉ vowels) v

-- connects: Panini.Certified.NominalBases | Panini.Certified.StemChanges | yut_iff | A shared support leaves the inserted y visible to yaṇ, blocking its vowel prerequisite.
theorem yut_iff (r : DSource) (x : Many) (p : Text × Text) :
    yutBoundary r x = p ↔ YutResult r x p := by
  have g : manyY (testGlide x x.affix.sounds) ↔ ManySite x ∧ IClass x.last := by
    rw [exactManyY.iff_spec]
    exact and_congr_right' (and_iff_left rfl)
  by_cases h : Insert r x
  · have i := (insert_iff r x).mpr h
    simp only [yutBoundary,i,if_true,inserted_blocks,if_false,YutResult,h,true_and,
      not_true_eq_false,false_and,or_false]
    exact eq_comm
  · have i := mt (insert_iff r x).mp h
    simp only [yutBoundary,i,if_false,YutResult,h,false_and,false_or,not_false_eq_true,
      true_and]
    by_cases k : ManySite x ∧ IClass x.last <;> simp [g,k] <;> exact eq_comm

private def decay : Many :=
  ⟨.root,.noMember,"di".toList,['d'],'I',{kta with tag := .other,sounds := ['e']},false,[]⟩

theorem didiye :
    manyY (testGlide decay decay.affix.sounds) ∧
    yutBoundary .dingDecay decay = ("didI".toList,"ye".toList) ∧
    yutBoundary .other decay = ("didy".toList,['e']) ∧
    yutBoundary .dingDecay {decay with affix := kta} = ("didI".toList,"ta".toList) := by
  decide

/-! ## The iṭ of grah

Project the two paths actually licensed by 62 for a non-liṭ formative
onto the suffix, before later specific iṭ bans and stem changes. The
ordinary path asks 7.2.35 for an iṭ. The other already has one, identical
in sound. Its source matters for 7.2.37 (see Batch.B166.grah_length).
A missing result denies this paired derivation only. -/

open NominalBases (Formative Voice Treatment)

structure Grasp where
  ardha : Bool
  voice : Voice
  id : Formative
  first : Char
  tail : Text

def cinTrial (x : Grasp) (t : Treatment) : NominalBases.ExtendedIt :=
  let body := x.first :: x.tail
  ⟨x.ardha,"grah".toList,x.voice,x.id,body,
   if t == .plain then body else 'i' :: body,t⟩

def grahTrial (x : Grasp) (p : AugmentChoices.Prior) (c : Char) :
    AugmentChoices.Query :=
  {root := "grah",onset := x.first,tail := x.tail,prior := p,
   category := if x.ardha then .ardha else .other,out := c :: x.first :: x.tail}

def grahPath (x : Grasp) (t : Treatment) : Option Text :=
  if NominalBases.cin (cinTrial x t) then
    let p := if t == .plain then AugmentChoices.Prior.ordinary else .cinvat
    if t == .plain && !(AugmentChoices.defaultRun (grahTrial x .absent 'i')) then none
    else if AugmentChoices.grahLengthRun (grahTrial x p 'I') then some ('I' :: x.first :: x.tail)
    else some (if t == .plain then (grahTrial x .absent 'i').out else (cinTrial x t).out)
  else none

def PairSite (x : Grasp) :=
  x.ardha ∧ (x.voice = .impersonal ∨ x.voice = .passive) ∧
    (x.id = .sya ∨ x.id = .sic ∨ x.id = .siyut ∨ x.id = .tasi)

def GraspResult (x : Grasp) (t : Treatment) (w : Text) :=
  PairSite x ∧
    ((t = .plain ∧ AugmentChoices.Val x.first ∧ w = 'I' :: x.first :: x.tail) ∨
     (t = .cinForAnga ∧ w = 'i' :: x.first :: x.tail))

private theorem cin_trial (x : Grasp) (t : Treatment) :
    NominalBases.cin (cinTrial x t) ↔ PairSite x := by
  rw [NominalBases.exactCin.iff_spec]
  cases t <;> simp [NominalBases.Cin,cinTrial,PairSite,NominalBases.w]

-- connects: Panini.Certified.NominalBases | Panini.Certified.AugmentChoices | grah_iff | The paired ciṇ treatment supplies an iṭ exempt from grah lengthening while the independently inserted iṭ lengthens.
theorem grah_iff (x : Grasp) (t : Treatment) (w : Text) :
    grahPath x t = some w ↔ GraspResult x t w := by
  by_cases h : PairSite x
  · have a := h.1
    cases t <;> by_cases v : AugmentChoices.Val x.first <;>
      simp [grahPath,cin_trial,h,GraspResult,AugmentChoices.exactDefault.iff_spec,
        AugmentChoices.exactGrahLength.iff_spec,AugmentChoices.GrahLength,
        AugmentChoices.DefaultIt,AugmentChoices.Site,AugmentChoices.Short,
        AugmentChoices.Existing,AugmentChoices.Long,grahTrial,a,v] <;> exact eq_comm
  · simp [grahPath,cin_trial,h,GraspResult]

private def takeHold : Grasp := ⟨true,.passive,.sya,'s',"ya".toList⟩

theorem grasps :
    grahPath takeHold .plain = some "Isya".toList ∧
    grahPath takeHold .cinForAnga = some "isya".toList ∧
    grahPath {takeHold with voice := .agent} .cinForAnga = none ∧
    grahPath {takeHold with id := .other} .cinForAnga = none := by decide

/-! ## The two high-vowel contacts

First consider internal saṃhitā after an abhyāsa, restricting both
sides to i/ī and u/ū. For a dissimilar vowel 78 leaves the two
vowels separated by a glide. When 78 is silent the exposed pair
contracts under 6.1.101. This is a comparison of these two operations
on supplied cuts, without deriving the abhyāsa or accent. -/

inductive High where
  | i | ii | u | uu
  deriving DecidableEq

def High.char : High → Char
  | .i => 'i' | .ii => 'I' | .u => 'u' | .uu => 'U'

def High.letter : High → Sandhi.Letter
  | .i => Sandhi.basic .i | .ii => Sandhi.ii
  | .u => Sandhi.basic .u | .uu => Sandhi.uu

def High.long : High → High
  | .i | .ii => .ii
  | .u | .uu => .uu

def High.spread : High → Text
  | .i | .ii => ['i','y']
  | .u | .uu => ['u','v']

def spreadSite (l : Text) (a b : High) : CopyBoundary :=
  ⟨.abhyasa,l,a.char,b.char,l ++ a.spread⟩

def sameSite (a b : High) : Sandhi.Window :=
  ⟨a.letter,b.letter,true,[a.long.letter]⟩

def copyJoin (l : Text) (a b : High) (r : Text) : Option Text :=
  if expansion (spreadSite l a b) then some (l ++ a.spread ++ b.char :: r)
  else if Sandhi.homogeneous (sameSite a b) then some (l ++ a.long.char :: r)
  else none

def CopyResult (l : Text) (a b : High) (r w : Text) :=
  (a.long = b.long ∧ w = l ++ a.long.char :: r) ∨
  (a.long ≠ b.long ∧ w = l ++ a.spread ++ b.char :: r)

theorem spread_iff (l : Text) (a b : High) :
    expansion (spreadSite l a b) ↔ a.long ≠ b.long := by
  rw [exactExpansion.iff_spec]
  cases a <;> cases b <;>
    simp [Expansion,spreadSite,High.char,High.long,High.spread,IClass,UClass,
      show 'i' ∈ vowels by decide,show 'I' ∈ vowels by decide,
      show 'u' ∈ vowels by decide,show 'U' ∈ vowels by decide]

theorem same_iff (a b : High) :
    Sandhi.homogeneous (sameSite a b) ↔ a.long = b.long := by
  rw [Sandhi.exactHomogeneous.iff_spec]
  have key (c : High) (z : Sandhi.Letter) :
      Sandhi.Family c.letter z ↔ z = c.long.letter := by
    cases c <;>
      simp [Sandhi.Family,High.long,High.letter,Sandhi.basic,Sandhi.ii,Sandhi.uu,
        Sandhi.Letter.base,Batch.B126.Phone.radical]
  simp only [Sandhi.Homogeneous,sameSite,key]
  cases a <;> cases b <;> simp [High.long] <;> decide

-- connects: Panini.Certified.StemChanges | Panini.Certified.Sandhi | copy_iff | Glide expansion separates dissimilar high vowels while the remaining homogeneous pair contracts.
theorem copy_iff (l : Text) (a b : High) (r w : Text) :
    copyJoin l a b r = some w ↔ CopyResult l a b r w := by
  by_cases h : a.long = b.long <;>
    simp only [copyJoin,spread_iff,same_iff,CopyResult,ne_eq,h,not_true_eq_false,
      not_false_eq_true,if_true,if_false,true_and,false_and,false_or,or_false,
      Option.some.injEq] <;> exact eq_comm

theorem copyContrast :
    copyJoin [] .i .ii ['t'] = some "It".toList ∧
    copyJoin [] .i .uu ['t'] = some "iyUt".toList ∧
    copyJoin [] .uu .i [] = some "uvi".toList ∧
    copyJoin [] .uu .u [] = some ['U'] := by decide

/-! At the outer boundary the identity of the ending, independently of
its onset, determines the strī option. The lexical exception iṇ takes
precedence over the general root expansion. This is the 77, 79–81
window, prior to the many-vowel and grading comparison. -/

def outside (x : Simple) :=
  let old := x.left ++ [x.last]
  let iy := x.left ++ ['i','y']
  let ay := [x.left ++ ['y']].filter fun w => goY {x with out := w}
  let acc := [iy,old].filter fun w => accusative {x with out := w}
  let usual := [iy,x.left ++ ['u','v']].filter fun w =>
    feminineIy {x with out := w} || extended {x with out := w}
  prefer ay (prefer acc (prefer usual [old]))

def OuterResult (x : Simple) :=
  Wins (fun w => GoY {x with out := w}) (Wins (fun w => Accusative {x with out := w})
    (Wins (fun w => FeminineIy {x with out := w} ∨ Extended {x with out := w})
      (· = x.left ++ [x.last])))

theorem outside_iff (x : Simple) : Enumerates (outside x) (OuterResult x) := by
  unfold outside OuterResult
  refine Enumerates.prefer (candidates ?_ ?_) (.prefer (candidates ?_ ?_)
    (.prefer (candidates ?_ ?_) (identity _)))
  · exact fun _ => exactGoY.iff_spec _
  · exact fun _ h => List.mem_singleton.mpr h.2.2.2
  · exact fun _ => exactAccusative.iff_spec _
  · intro y h
    simpa using h.2.2
  · intro y
    rw [Bool.or_eq_true]
    exact or_congr (exactFeminineIy.iff_spec _) (exactExtended.iff_spec _)
  · intro y h
    simp only [List.mem_cons,List.mem_singleton]
    rcases h with ⟨_,e⟩ | ⟨_,⟨_,_,e⟩|⟨_,_,e⟩⟩
    · exact .inl e
    · exact .inl e
    · exact .inr (.inl e)

private def go : Simple :=
  {left := [],last := 'i',source := .inGo,
   following := {tag := .other,sounds := "anti".toList},out := []}

def womanAm (l : Text) : Simple :=
  {left := l,last := 'I',source := .stri,
   following := {tag := .am,sounds := ['a','m']},out := []}

theorem glideContrast :
    outside go = [['y']] ∧
    outside {go with source := .ik} = [['i','y']] ∧
    outside {go with following := kta} = [['i']] ∧
    outside (womanAm "str".toList) = ["striy".toList,"strI".toList] ∧
    outside {womanAm "str".toList with following := {tag := .other,sounds := ['a','m']}}
      = ["striy".toList] := by decide

/-- Ordinary accusative am. Only the branch still ending in ī can
consume the a at this second step. A y-final stem takes the full am. -/
def attachAm (s : Text) :=
  if s.getLast? == some 'I' &&
      Sandhi.accusative ⟨⟨Sandhi.ii,Sandhi.basic .a,true,[Sandhi.ii]⟩,.am,false⟩ then
    s ++ ['m']
  else s ++ ['a','m']

theorem woman_pair (l y : Text) :
    y ∈ outside (womanAm l) ↔ y = l ++ ['i','y'] ∨ y = l ++ ['I'] := by
  have has : ∃ s, Accusative {womanAm l with out := s} :=
    ⟨l ++ ['I'],⟨rfl,.inr rfl,⟨'a',['m'],rfl,by decide⟩⟩,.inl rfl,.inr rfl⟩
  have no (w : Text) : ¬ GoY {womanAm l with out := w} := fun h =>
    (by decide : LastUnit.stri ≠ .inGo) h.1
  rw [outside_iff _ _,OuterResult,Wins,Wins]
  simp only [has,no,not_true_eq_false,false_and,or_false,false_or,
    not_false_eq_true,true_and,exists_false]
  obtain ⟨_,e⟩ := has
  exact (and_iff_right e.1).trans (and_iff_right (.inl rfl))

-- connects: Panini.Certified.StemChanges | Panini.Certified.Sandhi | woman_am_iff | Only the retained ī exposes an ak vowel to am, yielding strīm alongside striyam.
theorem woman_am_iff (l w : Text) :
    w ∈ (outside (womanAm l)).map attachAm ↔
      w = l ++ ['i','y','a','m'] ∨ w = l ++ ['I','m'] := by
  have ok : Sandhi.accusative ⟨⟨Sandhi.ii,Sandhi.basic .a,true,[Sandhi.ii]⟩,.am,false⟩ :=
    (Sandhi.exactAm.iff_spec _).mpr ⟨rfl,by unfold Sandhi.Ak; decide,rfl,rfl,.inl rfl⟩
  simp only [List.mem_map,woman_pair,or_and_right,exists_or,exists_eq_left]
  simp [attachAm,ok,List.append_assoc,eq_comm]

theorem womanForms :
    (outside (womanAm "str".toList)).map attachAm =
      ["striyam".toList,"strIm".toList] := by decide

end Panini.Whole.StemShift
