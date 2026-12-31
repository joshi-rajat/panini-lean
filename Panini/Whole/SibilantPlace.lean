import Panini.Whole.Residual
import Panini.Whole.Nominal
import Panini.Whole.ObliqueGrade
import Panini.Whole.KharPlace
import Panini.Certified.Pause
import Panini.Certified.SibilantLimits

/-!
# Which -as stands before pṛṣṭha in continuous Vedic speech?

Kāśikā 8.3.53 cites divaspṛṣṭhe (Śaunaka 13.2.37), and at 54 gives
iḍāyāspṛṣṭham and iḍāyāḥ pṛṣṭham. The Nyāsa on 54 explicitly treats
the preceding genitive instruction as obligatory. We distinguish these
examples from a prediction for the same contact after a source ablative.
In the latter test the two tokens are adjacent in a larger utterance,
without a possessive link between them. No claim of textual attestation
or of free variation in every particular hymn.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.54.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.50.htm

Assume div with unchanged prevocalic stem, and iḍā with live āP on
the yāṭ branch only. The caller supplies the dependency analysis or
analysed participant, lexical identities, register and the right cell.
Only retained, singular inflections, ordinary neuter pṛṣṭha, and no
other case demand, repetition or intervening sound. We neither decide
compound formation nor derive the stems. Stop at dental s or retained
ḥ, without expanding the latter into additional phonetic variants.
No pitch. In contrast to NamedRetro, the site is a word-final sound.
LexVisarga considers ordinary gati before a kṛ gerund. ChildTone treats
kin terms in compounds. Here the citation must survive marker loss
because the neutralized contact alone cannot decide the two outputs.
-/

namespace Panini.Whole.SibilantPlace

open Batch Certified
open SibilantLimits (Register Vedic CaseOf Recital)
open Khar (Mark)

inductive Noun where
  | sky | ida
  deriving DecidableEq

def Noun.key : Noun → String
  | .sky => "div"
  | .ida => "iḍā"

inductive Head where
  | direct | locus
  deriving DecidableEq

def Head.row : Head → B063.Case
  | .direct => .nom
  | .locus => .loc

inductive Frame where
  | dependent (edges : Residual.Edges)
  | participant (arg : CaseAssignment.Argument)

def Frame.row : Frame → B063.Case
  | .dependent _ => .gen
  | .participant _ => .abl

def Frame.licensed : Frame → Bool
  | .dependent es => Residual.genitive es 0 1 .sg
  | .participant a => CaseAssignment.assign [.source] .abl (Cases.canonical a .sg .abl)

def Frame.Legal : Frame → Prop
  | .dependent es => Residual.Connects es 0 1
  | .participant a => CaseAssignment.Unexpressed a ∧ a.target.role = .source

structure Input where
  noun : Noun
  frame : Frame
  head : Head
  register : Register
  count : Nat := 1
  continuous : Bool := true

def Domain (x : Input) :=
  x.frame.Legal ∧ x.count = 1 ∧ x.continuous = true ∧ Vedic x.register

def test (x : Input) :=
  x.frame.licensed && Nominal.acceptsNumber x.frame.row x.count .sg &&
  x.continuous && SibilantLimits.vedic x.register

-- connects: Panini.Whole.Residual | Panini.Certified.CaseAssignment | test_iff | A link to this head or an outstanding source role must license the singular used at the contact.
theorem test_iff (x : Input) : test x = true ↔ Domain x := by
  have l (f : Frame) : f.licensed = true ↔ f.Legal := by
    cases f with
    | dependent es => exact Residual.genitive_iff ..
    | participant a =>
      simp [Frame.licensed,CaseAssignment.exactSource.iff_spec,
        CaseAssignment.sourceSpec,Cases.reads_iff,Frame.Legal]
      rfl
  simp [test,l,Nominal.number_iff,Nominal.Numbered,SibilantLimits.vedic_iff,
    Domain,and_assoc]

def citation (f : Frame) := Nominal.notationOf (Nominal.recorded f.row .sg)

def taught : Frame → String
  | .dependent _ => "ṅas"
  | .participant _ => "ṅasi"

theorem citation_eq (f : Frame) : citation f = taught f := by
  rw [citation,(Nominal.recitations f.row .sg).2.1]
  cases f <;> rfl

def raw : String → List B008.Phone
  | "ṅas" => [ObliqueGrade.velar,B008.oral .a,.c .s]
  | "ṅasi" => [ObliqueGrade.velar,B008.oral .a,.c .s,.v .i .unspecified true]
  | _ => []

def audible (s : String) := B008.surface (.affix false true) (raw s)

theorem same_tail (f : Frame) :
    audible (citation f) = [B008.oral .a,.c .s] := by
  rw [citation_eq]
  cases f <;> rfl

open VowelStrength in
def site (f : Frame) : Query :=
  {last := .aa, history := .ap, gender := .feminine, ending := .sg .other,
   proposed := prepose .yat, right := [.a,.s], vedic := true,
   markers := if Bases.ngit (.sup (Nominal.cellIndex f.row .sg)) then [.«ṅ»] else []}

def merge := Sandhi.homogeneous ⟨Sandhi.aa,Sandhi.basic .a,true,[Sandhi.aa]⟩

/-- Split off the actual surviving final, retaining the preceding material. -/
def left (n : Noun) (f : Frame) : Option (String × Char) :=
  match audible (citation f) with
  | [.v .a _ false,.c .s] =>
    match n with
    | .sky => some (n.key ++ "a",'s')
    | .ida =>
      if VowelStrength.augmentAp (site f) && merge then some (n.key ++ "yā",'s')
      else none
  | _ => none

def body : Noun → String
  | .sky => "diva"
  | .ida => "iḍāyā"

-- connects: Panini.Certified.VowelStrength | Panini.Certified.Sandhi | left_eq | Both distinct ṅit citations admit initial yāṭ after iḍā and its ā merges with the surviving a.
theorem left_eq (n : Noun) (f : Frame) : left n f = some (body n,'s') := by
  have m : Bases.ngit (.sup (Nominal.cellIndex f.row .sg)) = true := by
    rw [Bases.ngit_iff]
    cases f <;> simp only [Frame.row,Bases.ngitSpec] <;> decide
  have a : VowelStrength.augmentAp (site f) = true := by
    rw [VowelStrength.exactApAugment.iff_spec]
    refine ⟨⟨.inl ⟨.other,rfl⟩,?_⟩,⟨rfl,rfl⟩,.inl rfl⟩
    simp [site,m]
  have h : merge = true :=
    (Sandhi.exactHomogeneous.iff_spec _).mpr
      ⟨rfl,Sandhi.aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩
  unfold left
  rw [same_tail]
  cases n <;> simp only [B008.oral,a,h] <;> rfl

def words (h : Head) :=
  (Nominal.grammar false).outputs ⟨"pṛṣṭha",.neuter,h.row,1⟩

def spoken : Head → String
  | .direct => "pṛṣṭham"
  | .locus => "pṛṣṭhe"

theorem words_eq (h : Head) : words h = [spoken h] := by
  rw [words,Nominal.agreement]
  cases h <;> rfl

def opens (p : String × Char) (w : String) :=
  let mid := (p.1.data,B191.Phone.ru)
  w.data.take 2 == ['p','ṛ'] &&
  Pause.ruRun ⟨p.1.data,p.2,true,mid⟩ &&
  Pause.visargaRun ⟨mid.1,mid.2,.across (.unvoiced .labial false),p.1.data ++ ['ḥ']⟩

-- connects: Panini.Whole.Nominal | Panini.Certified.Pause | contact | Every generated right form exposes the very labial before which left s goes through ru to visarga.
theorem contact (h : Head) (b w : String) (hw : w ∈ words h) :
    opens (b,'s') w = true := by
  rw [words_eq,List.mem_singleton] at hw
  subst w
  have on : (spoken h).data.take 2 = ['p','ṛ'] := by cases h <;> rfl
  have env : Pause.Environment (.across (.unvoiced .labial false)) :=
    .inr (.inl ⟨_,rfl,.inl ⟨_,_,rfl⟩⟩)
  simp [opens,on,Pause.exactRu.iff_spec,Pause.Ru,Pause.exactVisarga.iff_spec,
    Pause.Visarga,env]

structure Cut where
  first : Noun
  affix : String
  stem : String
  following : String
  register : Register

def prepare (x : Input) : Option Cut := do
  guard (test x)
  let p ← left x.noun x.frame
  let w ← (words x.head).head?
  guard (opens p w)
  return ⟨x.noun,citation x.frame,p.1,w,x.register⟩

def expected (x : Input) : Cut :=
  ⟨x.noun,taught x.frame,body x.noun,spoken x.head,x.register⟩

theorem prepared (x : Input) :
    prepare x = if test x then some (expected x) else none := by
  have k := contact x.head (body x.noun) (spoken x.head) (by simp [words_eq])
  cases h : test x <;>
    simp [prepare,h,left_eq,words_eq,k,guard,citation_eq,expected]

def origin (s : String) : CaseOf :=
  if (B063.readSup s).contains (.gen,.sg) then .genitive
  else if (B063.readSup s).contains (.abl,.sg) then .ablative else .other

def window : Khar.Window := ⟨.p .p,some (.p .«ṛ»)⟩

def recital (j : Cut) (m : Mark) : Recital :=
  {c := Khar.contact window m, first := j.first.key, following := "pṛṣṭha",
   register := j.register, origin := origin j.affix}

/-- Probe applicability with a dental, admitted by each prescription.
The chosen prescription alone tests the proposed output. -/
def offer (j : Cut) (m : Mark) :=
  if SibilantLimits.ida (recital j .dental) then SibilantLimits.ida (recital j m)
  else if SibilantLimits.genitive (recital j .dental) then
    SibilantLimits.genitive (recital j m)
  else SibilantLimits.hymn (recital j m)

open SibilantLimits in
theorem proposals (j : Cut) (m : Mark) (v : Vedic j.register) :
    (hymn (recital j m) = true ↔ m = .dental ∨ m = .keep) ∧
    (genitive (recital j m) = true ↔ origin j.affix = .genitive ∧ m = .dental) ∧
    (ida (recital j m) = true ↔ origin j.affix = .genitive ∧ j.first = .ida ∧
      (m = .dental ∨ m = .keep)) := by
  have a : Sibilants.AfterH (Khar.contact window m) :=
    ⟨Khar.origin _ _,.inr (.inl rfl)⟩
  have d : Sibilants.Output (Khar.contact window m) (Sibilants.lit .s) ↔
      m = .dental := Khar.edit window m .dental
  have e : j.first.key = "iḍā" ↔ j.first = .ida := by cases j.first <;> decide
  rw [exactHymn.iff_spec,exactGenitive.iff_spec,exactIda.iff_spec]
  simp [HymnSpec,GenitiveSpec,IdaSpec,VedicContact,SevenSpec,EitherS,recital,
    a,v,d,Khar.keep,e]

def Flexible (x : Input) := x.frame.row = .abl ∨ x.noun = .ida

def Choice (x : Input) (m : Mark) :=
  m = .dental ∨ (m = .keep ∧ Flexible x)

-- connects: Panini.Whole.KharWindow | Panini.Certified.SibilantLimits | priority | The generic Vedic option is defeated for a genitive at this labial, with both readings restored for iḍā.
theorem priority (x : Input) (v : Vedic x.register) (m : Mark) :
    offer (expected x) m = true ↔ Choice x m := by
  obtain ⟨a,b,c⟩ := proposals (expected x) m v
  obtain ⟨_,g,i⟩ := proposals (expected x) .dental v
  have k (f : Frame) : origin (taught f) = .genitive ↔ f.row ≠ .abl := by
    cases f <;> simp only [taught,Frame.row] <;> decide
  simp only [expected,k] at a b c g i
  unfold offer expected Choice Flexible
  simp [a,b,c,g,i]
  by_cases r : x.frame.row = .abl <;> by_cases n : x.noun = .ida <;>
    simp [r,n]

def sign : Mark → Char
  | .dental => 's'
  | .keep => 'ḥ'
  | .back => 'ẖ'
  | .lip => 'ḫ'

theorem labial (m : Mark) : Khar.realize window.right m = sign m := by
  cases m <;> rfl

def surface (x : Input) (m : Mark) :=
  (body x.noun).push (sign m) ++ spoken x.head

abbrev Trace := String × Mark

def candidates : List Mark := [.dental,.keep]

def readings (j : Cut) : List (Trace × String) :=
  (candidates.filter (offer j)).map fun m =>
    ((j.affix,m),j.stem.push (Khar.realize window.right m) ++ j.following)

def run (x : Input) := (prepare x).toList.flatMap readings

def Reading (x : Input) (t : Trace) (w : String) :=
  Domain x ∧ t.1 = taught x.frame ∧ Choice x t.2 ∧ w = surface x t.2

-- connects: Panini.Whole.Residual | Panini.Certified.SibilantLimits | sound_complete | Preserve the dependency or source reading past the shared -as and visarga to characterize exactly the generated junctions.
theorem sound_complete (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Reading x t w := by
  rw [run,prepared]
  split
  · rename_i h
    have dom := (test_iff _).mp h
    have p := priority x dom.2.2.2
    simp only [Option.toList_some,List.flatMap_singleton,readings,List.mem_map,
      List.mem_filter,p,Prod.mk.injEq,labial,Reading,dom,true_and]
    constructor
    · rintro ⟨m,⟨_,e⟩,rfl,c⟩
      exact ⟨rfl,e,c.symm⟩
    · rintro ⟨a,b,c⟩
      have mem : t.2 ∈ candidates := by
        rcases b with e|⟨e,_⟩ <;> simp [candidates,e]
      exact ⟨t.2,⟨mem,b⟩,Prod.ext a.symm rfl,c.symm⟩
  · rename_i h
    simp [Reading,mt (test_iff x).mpr h]

theorem progress (x : Input) : Domain x ↔ ∃ t w, Reading x t w := by
  constructor
  · intro h
    exact ⟨(taught x.frame,.dental),surface x .dental,h,rfl,.inl rfl,rfl⟩
  · rintro ⟨_,_,h,_⟩
    exact h

def grammar : Pass Input Trace String := ⟨Domain,Reading,run,sound_complete,progress⟩

theorem bound (x : Input) : (run x).length ≤ 2 := by
  unfold run
  cases prepare x with
  | none => exact Nat.zero_le _
  | some j =>
    simp only [Option.toList_some,List.flatMap_singleton,readings,List.length_map]
    exact List.length_filter_le _ _

def sky : Input := ⟨.sky,.dependent Residual.family,.locus,.otherVedic,1,true⟩
def goddess : Input := {sky with noun := .ida,head := .direct}
def source : Input := {sky with frame := .participant ⟨⟨2,0,.source⟩,[]⟩}

theorem witnesses :
    run sky = [(("ṅas",.dental),"divaspṛṣṭhe")] ∧
    run goddess = [(("ṅas",.dental),"iḍāyāspṛṣṭham"),(("ṅas",.keep),"iḍāyāḥpṛṣṭham")] ∧
    run source = [(("ṅasi",.dental),"divaspṛṣṭhe"),(("ṅasi",.keep),"divaḥpṛṣṭhe")] := by
  simp only [run,prepared]
  exact ⟨rfl,rfl,rfl⟩

theorem controls :
    (("ṅas",.keep),"divaḥpṛṣṭhe") ∉ run sky ∧
    (("ṅasi",.dental),"divaspṛṣṭhe") ∉ run sky ∧
    (("ṅas",.dental),"iḍāspṛṣṭham") ∉ run goddess ∧
    run {sky with register := .ordinary} = [] ∧
    run {sky with count := 2} = [] ∧
    run {goddess with continuous := false} = [] ∧
    run {sky with frame := .dependent [(⟨2,[.connection]⟩,0)]} = [] ∧
    run {sky with frame := .participant ⟨⟨2,0,.source⟩,[⟨⟨2,0,.source⟩,some .ting⟩]⟩} = [] := by
  rw [witnesses.1,witnesses.2.1]
  simp only [run,prepared]
  decide

end Panini.Whole.SibilantPlace
