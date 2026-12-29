import Panini.RuleExact
import Panini.Batch.B126

/-!
# Selected readings in 8.2

[Kāśikā on this pāda](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/)
is the source throughout. Numbers follow the pinned sūtras. All questions
are **local**. The input is the analysis visible when a rule is consulted,
including lexical identity and history through lopa, accent or stem changes
as appropriate. A rule with no jurisdiction grants no output. A positive
prescription states its own contribution before narrower prescriptions,
unless explicitly integrated. No computation of the general asiddha
relation, derivation of the input parse or global arbitration is claimed.

Different families naturally have different carriers. On a nucleus, the
vowel and accent are distinct from any preceding or following consonants.
A field of type Nucleus captures the entire local output of a tone edit.
The pluta flag records the assignment of three morae to the nucleus,
before the separate question of diphthong realization.
-/

namespace Panini.Certified.WordEndings

open Batch.B126 (Phone)

inductive Vocalic where
  | a | aa | i | ii | u | uu | r | rr | l | e | o | ai | au
  deriving DecidableEq

inductive Tone where | high | low | svarita
  deriving DecidableEq

structure Nucleus where
  vowel : Vocalic
  tone : Tone := .low
  pluta : Bool := false
  deriving DecidableEq

structure AfterGlide where
  previous : Sound
  substitutedFor : Option Tone
  target : Nucleus
  out : Nucleus

def glideAccent (q : AfterGlide) :=
  (decode .y 6).contains q.previous &&
  [some Tone.high,some Tone.svarita].contains q.substitutedFor &&
  q.target.tone == .low && q.out == {q.target with tone := .svarita}

def GlideAccentSpec (q : AfterGlide) :=
  (q.previous = .y ∨ q.previous = .v ∨ q.previous = .r ∨ q.previous = .l) ∧
  (q.substitutedFor = some .high ∨ q.substitutedFor = some .svarita) ∧
  q.target.tone = .low ∧ q.out = ⟨q.target.vowel,.svarita,q.target.pluta⟩

private def kumaryah : AfterGlide :=
  ⟨.y,some .high,⟨.a,.low,false⟩,⟨.a,.svarita,false⟩⟩

-- coverage: 8.2.4 | exactGlideAccent | Assign svarita to the low nucleus immediately after yaṇ substituted for a high or svarita vowel.
-- reading: 8.2.4 | exactGlideAccent | Kāśikā's inclusive reading, including the cited school allowing a prior derived svarita. The stricter Bhāṣya policy is separate. | Preceding phoneme, source accent if substituted, following nucleus and proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactGlideAccent : RuleExact "8.2.4" glideAccent GlideAccentSpec := by
  refine ⟨?_,⟨kumaryah,by decide⟩,⟨{kumaryah with substitutedFor := none},by decide⟩⟩
  intro q
  have h : decode .y 6 = [.y,.v,.r,.l] := by decide
  simp [glideAccent,GlideAccentSpec,h,and_assoc]

structure Union where
  left : Tone
  right : Tone
  commonReplacement : Bool
  rightStartsPada : Bool
  result : Nucleus
  out : Nucleus

def mixed (q : Union) :=
  q.commonReplacement && [q.left,q.right].contains .high &&
  [q.left,q.right].contains .low

def MixedSpec (q : Union) :=
  q.commonReplacement = true ∧
  ((q.left = .high ∧ q.right = .low) ∨ (q.left = .low ∧ q.right = .high))

theorem mixed_iff (q : Union) : mixed q = true ↔ MixedSpec q := by
  cases h : q.left <;> cases k : q.right <;> simp [mixed,MixedSpec,h,k]

def highUnion (q : Union) := mixed q && q.out == {q.result with tone := .high}
def HighUnionSpec (q : Union) :=
  MixedSpec q ∧ q.out = ⟨q.result.vowel,.high,q.result.pluta⟩

private def unionExample : Union :=
  ⟨.high,.low,true,false,⟨.ii,.low,false⟩,⟨.ii,.high,false⟩⟩

-- coverage: 8.2.5 | exactHighUnion | Give the common vowel substitute high tone when one source is high and the other low.
-- reading: 8.2.5 | exactHighUnion | Kāśikā reads udāttena saha without an order restriction. The option at a word beginning follows in 6. | Source tones, the ekādeśa analysis, resulting vowel and proposed tone-bearing nucleus. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactHighUnion : RuleExact "8.2.5" highUnion HighUnionSpec := by
  refine ⟨?_,⟨unionExample,by decide⟩,⟨{unionExample with left := .low},by decide⟩⟩
  intro q
  simp [highUnion,HighUnionSpec,mixed_iff]

def initialUnion (q : Union) := mixed q && q.rightStartsPada && q.right == .low &&
  [Tone.svarita,.high].any (fun t => q.out == {q.result with tone := t})

def InitialUnionSpec (q : Union) :=
  q.commonReplacement = true ∧ q.left = .high ∧ q.right = .low ∧
  q.rightStartsPada = true ∧
  (q.out = ⟨q.result.vowel,.svarita,q.result.pluta⟩ ∨
   q.out = ⟨q.result.vowel,.high,q.result.pluta⟩)

-- coverage: 8.2.6 | exactInitialUnion | Allow high or svarita on a common substitute when the right low vowel starts a pada and the left is high.
-- reading: 8.2.6 | exactInitialUnion | Kāśikā takes anudātta at the beginning of the following pada and explicitly allows both accents. | Original tones and boundary, common replacement status, resulting vowel and proposed nucleus. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactInitialUnion : RuleExact "8.2.6" initialUnion InitialUnionSpec := by
  refine ⟨?_,⟨{unionExample with rightStartsPada := true},by decide⟩,⟨unionExample,by decide⟩⟩
  intro q
  cases k : q.right <;>
    simp [initialUnion,InitialUnionSpec,mixed_iff,MixedSpec,k,and_assoc]

/-! ## Nominal n
The focus is the last sound of the candidate stem, which must also
end a pada. The lexical day stem ahan is kept for 68 and 69. The
following ending records even a deleted ṅi. The vocative pertains to
this stem, not to the larger compound containing it. -/

inductive Ending where | locSingular | vocSingular | other
  deriving DecidableEq

structure Nominal where
  front : List Phone := []
  last : Phone := .p .n
  stem : Bool := true
  pada : Bool := true
  day : Bool := false
  following : Ending := .other
  furtherMember : Bool := false
  neuter : Bool := false
  out : List Phone

def finalN (q : Nominal) :=
  q.stem && q.pada && q.last == .p .n && !q.day

def FinalN (q : Nominal) :=
  q.stem = true ∧ q.pada = true ∧ q.last = .p .n ∧ q.day = false

theorem finalN_iff (q : Nominal) : finalN q = true ↔ FinalN q := by
  simp [finalN,FinalN,and_assoc]

def dropN (q : Nominal) := finalN q && q.out == q.front
def DropNSpec (q : Nominal) := FinalN q ∧ q.out = q.front

private def raja : Nominal :=
  {front := [.p .r,.aa,.p .j,.aa],out := [.p .r,.aa,.p .j,.aa]}

-- coverage: 8.2.7 | exactDropN | Delete final n of a nominal stem that is a pada, with the ahan exception, before 8.
-- reading: 8.2.7 | exactDropN | Kāśikā includes the exception for the day stem inferred from 68. This is the positive proposal before the following prohibition. | Last segment and rest of candidate, nominal and pada analysis, lexical ahan status and resulting sequence. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactDropN : RuleExact "8.2.7" dropN DropNSpec := by
  refine ⟨?_,⟨raja,by decide⟩,⟨{raja with pada := false},by decide⟩⟩
  intro q
  simp [dropN,DropNSpec,finalN_iff]

def preserveN (q : Nominal) :=
  finalN q && (q.following == .vocSingular ||
    (q.following == .locSingular && !q.furtherMember)) &&
  (q.out == q.front ++ [q.last] ||
    (q.following == .vocSingular && q.neuter && q.out == q.front))

def PreserveNSpec (q : Nominal) :=
  FinalN q ∧
  ((q.following = .locSingular ∧ q.furtherMember = false ∧ q.out = q.front ++ [q.last]) ∨
   (q.following = .vocSingular ∧
     (q.out = q.front ++ [q.last] ∨ (q.neuter = true ∧ q.out = q.front))))

private def carman : Nominal :=
  {front := [.p .c,.p .a,.p .r,.p .m,.p .a],following := .vocSingular,neuter := true,
   out := [.p .c,.p .a,.p .r,.p .m,.p .a]}

-- coverage: 8.2.8 | exactPreserveN | Retain n at ṅi outside the following-member exception and in the singular vocative, optionally deleting it in the neuter vocative.
-- reading: 8.2.8 | exactPreserveN | Kāśikā with the two qualifications on uttarapada and neuter address as illustrated by he carman and he carma. | Competing 7 locus, grammatical ending even through lopa, compound position, gender and proposed sequence. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactPreserveN : RuleExact "8.2.8" preserveN PreserveNSpec := by
  refine ⟨?_,⟨carman,by decide⟩,⟨{carman with neuter := false},by decide⟩⟩
  intro q
  cases k : q.following <;>
    simp [preserveN,PreserveNSpec,finalN_iff,k,and_assoc]


/-! ## matup and nuṭ
The output here is the **affix span**. The stem is given separately
as its lexical key and its actual form available for testing. A key
distinguishes lexemes, not homophonous uses. The yava group is an
ākṛtigaṇa. All items explicitly listed in the Kāśikā are built in,
and an external extension lexicon can add members, never remove them.
The external lexicon is not inferred from a proposed spelling.

For 16 and 17, the ending of the stem is read in the history before
n-lopa. The suffix is the current one, e.g. already vat by 9. This
keeps the augment outside the scope of the m-to-v substitution.
-/

inductive Affix where | matup | tarap | tamap | other
  deriving DecidableEq

structure AffixSite where
  key : String
  stem : List Phone
  extraYava : List String := []
  isName : Bool := false
  vedic : Bool := false
  suffix : Affix := .matup
  form : List Phone := [.p .m,.p .a,.p .t]
  out : List Phone := [.p .v,.p .a,.p .t]

def yavaList : List String :=
  ["yava","dalmi","ūrmi","bhūmi","kṛmi","kruñcā","vaśā","drākṣā",
   "dhraji","dhvaji","sañji","harit","kakut","garut","ikṣu","madhu","druma","maṇḍa","dhūma"]

def matSite (q : AffixSite) :=
  q.suffix == .matup && q.form.head? == some (.p .m) &&
    !(yavaList ++ q.extraYava).contains q.key

def MatSite (q : AffixSite) :=
  q.suffix = .matup ∧ q.form.head? = some (.p .m) ∧
  q.key ∉ yavaList ∧ q.key ∉ q.extraYava

theorem matSite_iff (q : AffixSite) : matSite q = true ↔ MatSite q := by
  simp [matSite,MatSite,and_assoc]

def vForm (q : AffixSite) := Phone.p .v :: q.form.tail
def WithV (q : AffixSite) :=
  ∃ tail, q.form = .p .m :: tail ∧ q.out = .p .v :: tail

def vat (q : AffixSite) (b : Bool) := matSite q && b && q.out == vForm q

theorem vat_iff (q : AffixSite) (b : Bool) :
    vat q b = true ↔ MatSite q ∧ b = true ∧ WithV q := by
  cases h : q.form with
  | nil => simp [vat,matSite_iff,MatSite,h]
  | cons x xs =>
    by_cases k : x = .p .m <;> simp [vat,matSite_iff,MatSite,vForm,WithV,h,k,and_assoc]

def ma (x : Phone) := [Sound.m,.a].contains x.radical
def Ma (x : Phone) := x = .p .m ∨ x = .p .a ∨ x = .aa

theorem ma_iff (x : Phone) : ma x = true ↔ Ma x := by
  cases x <;> simp [ma,Ma,Phone.radical]

def nearMa (rev : List Phone) := (rev.take 2).any ma
def NearMa (rev : List Phone) :=
  (∃ x rest, rev = x :: rest ∧ Ma x) ∨
  (∃ x z rest, rev = x :: z :: rest ∧ Ma z)

theorem nearMa_iff (rev : List Phone) : nearMa rev = true ↔ NearMa rev := by
  cases rev with
  | nil => simp [nearMa,NearMa]
  | cons x rest =>
    cases rest <;> simp [nearMa,NearMa,ma_iff,and_assoc]

def maVat (q : AffixSite) := vat q (nearMa q.stem.reverse)
def MaVatSpec (q : AffixSite) :=
  MatSite q ∧ NearMa q.stem.reverse ∧ WithV q

private def sami : AffixSite := {key := "śamī",stem := [.p .«ś»,.p .a,.p .m,.ii]}

-- coverage: 8.2.9 | exactMaVat | Substitute v for initial m of matup after final or penultimate m, a or ā, excluding yavādi.
-- reading: 8.2.9 | exactMaVat | Kāśikā includes all four positions and treats yavādi as open. The operation is on the currently visible stem. | Lexical key, full current stem, external additions to the named gaṇa, affix identity and actual suffix span. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.9.htm
theorem exactMaVat : RuleExact "8.2.9" maVat MaVatSpec := by
  refine ⟨?_,⟨sami,by decide⟩,
    ⟨{key := "yava",stem := [.p .y,.p .a,.p .v,.p .a]},by decide⟩⟩
  intro q
  simp [maVat,MaVatSpec,vat_iff,nearMa_iff]

def jhay (x : Phone) := (decode .jh 12).contains x.radical
def Jhay (x : Phone) :=
  x.radical ∈ [Sound.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d,.kh,.ph,.ch,.«ṭh»,.th,
    .c,.«ṭ»,.t,.k,.p]

theorem jhay_iff (x : Phone) : jhay x = true ↔ Jhay x := by
  have h : decode .jh 12 = [.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d,.kh,.ph,.ch,.«ṭh»,.th,
    .c,.«ṭ»,.t,.k,.p] := by decide
  simp [jhay,Jhay,h]

def lastSatisfies (xs : List Phone) (p : Phone → Bool) := xs.getLast?.any p
def EndsIn (xs : List Phone) (p : Phone → Prop) :=
  ∃ x, xs.getLast? = some x ∧ p x

theorem last_iff (xs : List Phone) (p : Phone → Bool) (P : Phone → Prop)
    (h : ∀ x, p x = true ↔ P x) : lastSatisfies xs p = true ↔ EndsIn xs P := by
  unfold lastSatisfies EndsIn
  cases xs.getLast? <;> simp [h]

def stopVat (q : AffixSite) := vat q (lastSatisfies q.stem jhay)
def StopVatSpec (q : AffixSite) := MatSite q ∧ EndsIn q.stem Jhay ∧ WithV q

-- coverage: 8.2.10 | exactStopVat | Change matup m to v after a jhay-final stem outside yavādi.
-- reading: 8.2.10 | exactStopVat | Kāśikā on 9 and 10 keeps the exception, including harit, kakut and garut. | Stem sounds, lexical key and extra gaṇa entries, actual following matup and its proposed form. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactStopVat : RuleExact "8.2.10" stopVat StopVatSpec := by
  refine ⟨?_,⟨{key := "marut",stem := [.p .m,.p .a,.p .r,.p .u,.p .t]},by decide⟩,
    ⟨{key := "garut",stem := [.p .g,.p .a,.p .r,.p .u,.p .t]},by decide⟩⟩
  intro q
  simp [stopVat,StopVatSpec,vat_iff,last_iff _ _ _ jhay_iff]

def nameVat (q : AffixSite) := vat q q.isName
def NameVatSpec (q : AffixSite) := MatSite q ∧ q.isName = true ∧ WithV q

private def ahi : AffixSite :=
  {key := "ahi",stem := [.p .a,.p .h,.ii],isName := true}

-- coverage: 8.2.11 | exactNameVat | Use v in matup in a name even without a preceding jhay or m or a-vowel, still excluding yavādi.
-- reading: 8.2.11 | exactNameVat | Kāśikā on 9 and 11 includes the name-specific yavādi exceptions such as ikṣu and madhu. | Name use, lexical key, external gaṇa extensions, affix identity and actual suffix span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactNameVat : RuleExact "8.2.11" nameVat NameVatSpec := by
  refine ⟨?_,⟨ahi,by decide⟩,⟨{ahi with isName := false},by decide⟩⟩
  intro q
  simp [nameVat,NameVatSpec,vat_iff]


/-- The lexical prescriptions give an entire stem, including any
specified feminine ending. We follow the first analyses for āsana and
lavaṇa, and the n-retaining reading for carman. Here the object of
comparison is the cited stem in IAST, without subsequent inflection. -/
inductive Lexeme where
  | asana | asthi | cakra | kaksya | lavana | carman | udaka | rajan | other
  deriving DecidableEq

structure Possessor where
  base : Lexeme
  suffix : Affix := .matup
  naming : Bool := false
  waterRepository : Bool := false
  goodGovernment : Bool := false
  out : String

def spelling : Lexeme → Option (String × String)
  | .asana => some ("āsandī","")
  | .asthi => some ("aṣṭhī","")
  | .cakra => some ("cakrī","")
  | .kaksya => some ("kakṣī","")
  | .lavana => some ("rumaṇ","")
  | .carman => some ("carmaṇ","ī")
  | _ => none

def sixNames (q : Possessor) :=
  q.naming && q.suffix == .matup &&
  (spelling q.base).any (fun pair => q.out == pair.1 ++ "vat" ++ pair.2)

def SixNamesSpec (q : Possessor) :=
  q.naming = true ∧ q.suffix = .matup ∧
  ((q.base = .asana ∧ q.out = "āsandīvat") ∨ (q.base = .asthi ∧ q.out = "aṣṭhīvat") ∨
   (q.base = .cakra ∧ q.out = "cakrīvat") ∨ (q.base = .kaksya ∧ q.out = "kakṣīvat") ∨
   (q.base = .lavana ∧ q.out = "rumaṇvat") ∨ (q.base = .carman ∧ q.out = "carmaṇvatī"))

private def river : Possessor := {base := .carman,naming := true,out := "carmaṇvatī"}

-- coverage: 8.2.12 | exactSixNames | Derive the six named matup stems including the feminine carmaṇvatī and the five special bases with vat.
-- reading: 8.2.12 | exactSixNames | Kāśikā first analyses derive āsandī from āsana, rumaṇ from lavaṇa and retain and retroflex the nasal in carman. | Base lexeme, matup, naming use and the complete cited stem, before case endings. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactSixNames : RuleExact "8.2.12" sixNames SixNamesSpec := by
  refine ⟨?_,⟨river,by decide⟩,⟨{river with out := "carmavatī"},by decide⟩⟩
  intro q
  cases h : q.base <;> simp [sixNames,SixNamesSpec,spelling,h,and_assoc] <;> rfl

def specialVat (q : Possessor) (x : Lexeme) (guard : Bool) (stem : String) :=
  q.base == x && q.suffix == .matup && guard && q.out == stem ++ "vat"

def udan (q : Possessor) := specialVat q .udaka (q.naming || q.waterRepository) "udan"
def UdanSpec (q : Possessor) :=
  q.base = .udaka ∧ q.suffix = .matup ∧ (q.naming = true ∨ q.waterRepository = true) ∧
  q.out = "udanvat"

private def ocean : Possessor := {base := .udaka,waterRepository := true,out := "udanvat"}

-- coverage: 8.2.13 | exactUdan | Form udanvat from udaka before matup as a name or in the sense of a repository of water.
-- reading: 8.2.13 | exactUdan | Kāśikā retains saṃjñā as a distinct alternative. Mere possession of water by a pot is insufficient. | Lexeme, affix, name or repository sense and stem before inflection. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactUdan : RuleExact "8.2.13" udan UdanSpec := by
  refine ⟨?_,⟨ocean,by decide⟩,⟨{ocean with waterRepository := false},by decide⟩⟩
  intro q
  simp [udan,specialVat,UdanSpec,and_assoc] <;> rfl

def goodKing (q : Possessor) := specialVat q .rajan q.goodGovernment "rājan"
def GoodKingSpec (q : Possessor) :=
  q.base = .rajan ∧ q.suffix = .matup ∧ q.goodGovernment = true ∧ q.out = "rājanvat"

private def country : Possessor := {base := .rajan,goodGovernment := true,out := "rājanvat"}

-- coverage: 8.2.14 | exactGoodKing | Preserve the n of rājan and attach vat where the possession of a good ruler is meant.
-- reading: 8.2.14 | exactGoodKing | Kāśikā contrasts ordinary rājavat, applying the special stem also before the feminine ending. | Base lexeme, suffix, good-rule sense and proposed stem before gender and case suffixes. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactGoodKing : RuleExact "8.2.14" goodKing GoodKingSpec := by
  refine ⟨?_,⟨country,by decide⟩,⟨{country with goodGovernment := false},by decide⟩⟩
  intro q
  simp [goodKing,specialVat,GoodKingSpec,and_assoc] <;> rfl

def ir (x : Phone) := [Sound.i,.r].contains x.radical
def Ir (x : Phone) := x = .p .i ∨ x = .ii ∨ x = .p .r

theorem ir_iff (x : Phone) : ir x = true ↔ Ir x := by
  cases x <;> simp [ir,Ir,Phone.radical]

def hymnVat (q : AffixSite) :=
  q.vedic && lastSatisfies q.stem ir &&
  (vat q true || (matSite q && q.out == q.form))

def HymnVatSpec (q : AffixSite) :=
  q.vedic = true ∧ EndsIn q.stem Ir ∧ MatSite q ∧ (WithV q ∨ q.out = q.form)

private def hari : AffixSite :=
  {key := "hari",stem := [.p .h,.p .a,.p .r,.p .i],vedic := true}

-- coverage: 8.2.15 | exactHymnVat | In Vedic usage license vat or unchanged mat after i, ī or consonantal r outside yavādi.
-- reading: 8.2.15 | exactHymnVat | Kāśikā explicitly invokes Vedic variation for the retained m examples, and 9 lists exceptions to 15. | Register, stem sounds, key and added yavādi entries, matup analysis and proposed affix span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactHymnVat : RuleExact "8.2.15" hymnVat HymnVatSpec := by
  refine ⟨?_,⟨hari,by decide⟩,⟨{hari with vedic := false},by decide⟩⟩
  intro q
  simp [hymnVat,HymnVatSpec,vat_iff,matSite_iff,last_iff _ _ _ ir_iff,and_assoc,and_or_left]

def anEnding (xs : List Phone) := xs.reverse.take 2 == [.p .n,.p .a]
def AnEnding (xs : List Phone) := ∃ front, xs = front ++ [.p .a,.p .n]

theorem an_iff (xs : List Phone) : anEnding xs = true ↔ AnEnding xs := by
  simp only [anEnding,beq_iff_eq,AnEnding]
  constructor
  · intro h
    refine ⟨(xs.reverse.drop 2).reverse,?_⟩
    have e := List.take_append_drop 2 xs.reverse
    rw [h] at e
    simpa using congrArg List.reverse e.symm
  · rintro ⟨front,rfl⟩
    simp

def nutMat (q : AffixSite) :=
  q.vedic && q.suffix == .matup && anEnding q.stem && q.out == .p .n :: q.form

def NutMatSpec (q : AffixSite) :=
  q.vedic = true ∧ q.suffix = .matup ∧ AnEnding q.stem ∧ q.out = .p .n :: q.form

private def asthan : AffixSite :=
  {key := "asthan",stem := [.p .a,.p .s,.p .th,.p .a,.p .n],vedic := true,
   form := [.p .v,.p .a,.p .t],out := [.p .n,.p .v,.p .a,.p .t]}

-- coverage: 8.2.16 | exactNutMat | Prefix the sound n to matup following an an-final base in Vedic usage.
-- reading: 8.2.16 | exactNutMat | Kāśikā distinguishes nuṭ from the lost stem-final nasal and from the earlier m-to-v operation. | Pre-deletion stem, Vedic register, matup identity and its current form before nuṭ. Subsequent ṇatva separate. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.16.htm
theorem exactNutMat : RuleExact "8.2.16" nutMat NutMatSpec := by
  refine ⟨?_,⟨asthan,by decide⟩,⟨{asthan with stem := [.p .a,.p .s,.p .th,.p .a]},by decide⟩⟩
  intro q
  simp [nutMat,NutMatSpec,an_iff,and_assoc]

def nutGha (q : AffixSite) :=
  q.vedic && [Affix.tarap,.tamap].contains q.suffix &&
  q.stem.getLast? == some (.p .n) &&
  q.out == (if q.key == "bhūridāvan" then Phone.p .t else .p .n) :: q.form

def NutGhaSpec (q : AffixSite) :=
  q.vedic = true ∧ (q.suffix = .tarap ∨ q.suffix = .tamap) ∧
  q.stem.getLast? = some (.p .n) ∧
  ((q.key = "bhūridāvan" ∧ q.out = .p .t :: q.form) ∨
   (q.key ≠ "bhūridāvan" ∧ q.out = .p .n :: q.form))

private def supathin : AffixSite :=
  {key := "supathin",stem := [.p .s,.p .u,.p .p,.p .a,.p .th,.p .i,.p .n],vedic := true,
   suffix := .tarap,form := [.p .t,.p .a,.p .r,.p .a],
   out := [.p .n,.p .t,.p .a,.p .r,.p .a]}

-- coverage: 8.2.17 | exactNutGha | Insert n before Vedic gha after a nasal n ending, or t for bhūridāvan.
-- reading: 8.2.17 | exactNutGha | Kāśikā with the tuṭ supplement, taking rathītara by the alternative ī derivative of ratha, outside the n-final class. | Historical stem and lexeme, register, tarap or tamap identity per 1.1.22, actual affix and proposed augmented span. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.17.htm
theorem exactNutGha : RuleExact "8.2.17" nutGha NutGhaSpec := by
  refine ⟨?_,⟨supathin,by decide⟩,⟨{supathin with vedic := false},by decide⟩⟩
  intro q
  by_cases h : q.key = "bhūridāvan" <;> simp [nutGha,NutGhaSpec,and_assoc,h]


/-! ## The lateral
The window comprises one focused constituent in the representation
available at this stage, including the parts of a contraction restored
for conditioning. A prefix's r is tested before later ru is assigned.
Inputs to 21 retain the vocalic onset of a deleted ṇi where applicable.
We use the girati-only analysis of gṝ in 20 and 21.
-/

inductive Role where | root | preverb | other
  deriving DecidableEq

inductive Reading where | bodyPart | poison | other
  deriving DecidableEq

structure Liquid where
  key : String
  role : Role := .root
  left : List Phone := []
  focus : Phone := .p .r
  right : List Phone := []
  next : String := ""
  gap : List String := []
  affixedToRoot : Bool := false
  initial : Option Phone := none
  governor : Nat := 0
  nextVerb : Nat := 0
  sense : Reading := .other
  out : List Phone := [.p .l]

def amend (q : Liquid) (x : Phone) := q.left ++ (x :: q.right)
def Shows (q : Liquid) (x : Phone) := q.out = q.left ++ (x :: q.right)

def lateralize (q : Liquid) (b : Bool) (values : List Phone) :=
  b && q.focus == .p .r && values.any (fun x => q.out == amend q x)

def fixL (q : Liquid) (b : Bool) := lateralize q b [.p .l]
def varyL (q : Liquid) (b : Bool) := lateralize q b [.p .l,.p .r]

theorem fixL_iff (q : Liquid) (b : Bool) :
    fixL q b = true ↔ b = true ∧ q.focus = .p .r ∧ Shows q (.p .l) := by
  simp [fixL,lateralize,amend,Shows,and_assoc]

theorem varyL_iff (q : Liquid) (b : Bool) :
    varyL q b = true ↔ b = true ∧ q.focus = .p .r ∧
      (Shows q (.p .l) ∨ Shows q (.p .r)) := by
  simp [varyL,lateralize,amend,Shows,and_assoc]

def krp (q : Liquid) := q.role == .root && q.key == "kṛp" &&
  ([(Phone.p .r,Phone.p .l),(.p .«ṛ»,.p .«ḷ»)]).any
    (fun pair => q.focus == pair.1 && q.out == amend q pair.2)

def KrpSpec (q : Liquid) :=
  q.role = .root ∧ q.key = "kṛp" ∧
  ((q.focus = .p .r ∧ Shows q (.p .l)) ∨ (q.focus = .p .«ṛ» ∧ Shows q (.p .«ḷ»)))

private def klp : Liquid :=
  {key := "kṛp",left := [.p .k],focus := .p .«ṛ»,right := [.p .p],out := [.p .k,.p .«ḷ»,.p .p]}

-- coverage: 8.2.18 | exactKrp | Convert r to l or the rhotic part of ṛ to give ḷ throughout the root kṛp.
-- reading: 8.2.18 | exactKrp | Kāśikā reads the common auditory component and distinguishes secondary kṛp from krap. Unrelated supplementary word lists are separate. | Root identity and the actual focused segment with arbitrary preserved material on each side. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactKrp : RuleExact "8.2.18" krp KrpSpec := by
  refine ⟨?_,⟨klp,by decide⟩,⟨{klp with key := "krap"},by decide⟩⟩
  intro q
  simp [krp,KrpSpec,amend,Shows,and_assoc]

def ayati (q : Liquid) := fixL q (q.role == .preverb && q.next == "ayati" &&
  q.governor == q.nextVerb && q.gap.isEmpty && q.right.length ≤ 1 &&
  !["nis","dus"].contains q.key)

def AyatiSpec (q : Liquid) :=
  q.role = .preverb ∧ q.next = "ayati" ∧ q.governor = q.nextVerb ∧ q.gap = [] ∧
  (q.right = [] ∨ ∃ x, q.right = [x]) ∧ q.key ≠ "nis" ∧ q.key ≠ "dus" ∧
  q.focus = .p .r ∧ Shows q (.p .l)

private def playate : Liquid :=
  {key := "pra",role := .preverb,left := [.p .p],right := [.p .a],next := "ayati",
   out := [.p .p,.p .l,.p .a]}

-- coverage: 8.2.19 | exactAyati | Change a governing prefix's r before ayati with at most one intervening segment of the prefix.
-- reading: 8.2.19 | exactAyati | Kāśikā first reading relates ayati to r, excluding prati with two intervening segments, and later ru in nis and dus. | Prefix identity, restored prefix span, governor and directly following verb before any ru application. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactAyati : RuleExact "8.2.19" ayati AyatiSpec := by
  refine ⟨?_,⟨playate,by decide⟩,⟨{playate with nextVerb := 1},by decide⟩⟩
  intro q
  have h : q.right.length ≤ 1 ↔ q.right = [] ∨ ∃ x, q.right = [x] := by
    cases q.right with
    | nil => simp
    | cons x xs => simp
  simp [ayati,AyatiSpec,fixL_iff,h,and_assoc]

def girati (q : Liquid) :=
  q.role == .root && q.key == "gṝ-girati" && q.affixedToRoot && q.gap.isEmpty

def GiratiSpec (q : Liquid) :=
  q.role = .root ∧ q.key = "gṝ-girati" ∧ q.affixedToRoot = true ∧ q.gap = []

theorem girati_iff (q : Liquid) : girati q = true ↔ GiratiSpec q := by
  simp [girati,GiratiSpec,and_assoc]

def intensive (q : Liquid) := fixL q (girati q && q.next == "yaṅ")
def IntensiveSpec (q : Liquid) :=
  GiratiSpec q ∧ q.next = "yaṅ" ∧ q.focus = .p .r ∧ Shows q (.p .l)

private def swallow : Liquid := {key := "gṝ-girati",next := "yaṅ",affixedToRoot := true}

-- coverage: 8.2.20 | exactIntensive | Require l for r of girati before the intensive yaṅ.
-- reading: 8.2.20 | exactIntensive | Kāśikā's narrower root analysis. The existence and formation of yaṅ are upstream. | Root identity, suffix and its direct attachment, focused repha and output span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactIntensive : RuleExact "8.2.20" intensive IntensiveSpec := by
  refine ⟨?_,⟨swallow,by decide⟩,⟨{swallow with next := "yak"},by decide⟩⟩
  intro q
  simp [intensive,IntensiveSpec,fixL_iff,girati_iff,and_assoc]

def Vowel (x : Phone) :=
  x.radical ∈ [Sound.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au]

theorem vowel_iff (x : Phone) : x.vowel = true ↔ Vowel x := by
  have h : decode .a 4 = [.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au] := by decide
  simp [Phone.vowel,Vowel,h]

theorem onset_iff (x : Option Phone) :
    x.any Phone.vowel = true ↔ ∃ u, x = some u ∧ Vowel u := by
  cases x <;> simp [vowel_iff]

def availableLiquids : Reading → List Phone
  | .bodyPart => [.p .l]
  | .poison => [.p .r]
  | .other => [.p .l,.p .r]

def vowelAffix (q : Liquid) :=
  lateralize q (girati q && q.initial.any Phone.vowel) (availableLiquids q.sense)

def VowelAffixSpec (q : Liquid) :=
  GiratiSpec q ∧ (∃ x, q.initial = some x ∧ Vowel x) ∧ q.focus = .p .r ∧
  ((q.sense ≠ .poison ∧ Shows q (.p .l)) ∨ (q.sense ≠ .bodyPart ∧ Shows q (.p .r)))

private def throat : Liquid :=
  {swallow with next := "ap",initial := some (.p .a),sense := .bodyPart}

-- coverage: 8.2.21 | exactVowelAffix | Allow r or l in girati before directly attached vowel-initial affixes, forcing l for the body part and r for poison.
-- reading: 8.2.21 | exactVowelAffix | Kāśikā's restricted variation including the deleted ṇi by sthānivad, excluding nominal endings of gir. | Root analysis, suffix relation and initial sound in the restored representation, lexical sense and proposed span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactVowelAffix : RuleExact "8.2.21" vowelAffix VowelAffixSpec := by
  refine ⟨?_,⟨throat,by decide⟩,⟨{throat with sense := .poison},by decide⟩⟩
  intro q
  cases h : q.sense <;>
    simp [vowelAffix,VowelAffixSpec,lateralize,availableLiquids,h,girati_iff,
      onset_iff,Shows,amend,and_assoc]

def pari (q : Liquid) :=
  varyL q (q.key == "pari" && q.gap.isEmpty && ["gha","aṅka"].contains q.next)

def PariSpec (q : Liquid) :=
  q.key = "pari" ∧ q.gap = [] ∧ (q.next = "gha" ∨ q.next = "aṅka") ∧
  q.focus = .p .r ∧ (Shows q (.p .l) ∨ Shows q (.p .r))

private def paligha : Liquid :=
  {key := "pari",role := .preverb,next := "gha",left := [.p .p,.p .a],right := [.p .i],
   out := [.p .p,.p .a,.p .l,.p .i]}

-- coverage: 8.2.22 | exactPari | Allow r or l in pari directly before literal gha or aṅka.
-- reading: 8.2.22 | exactPari | Kāśikā takes gha as the word itself, excluding the technical suffix class. The yoga supplement is a separate prescription. | Lexical identities in one formation, intervening items and actual prefix window. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactPari : RuleExact "8.2.22" pari PariSpec := by
  refine ⟨?_,⟨paligha,by decide⟩,⟨{paligha with next := "tarap"},by decide⟩⟩
  intro q
  simp [pari,PariSpec,varyL_iff,and_assoc]

/-- Immediately successive consonants visible to the internal
operation, not an external yaṇ of the following sandhi. -/
structure Edge where
  front : List Phone
  last : Phone
  pada : Bool := true
  out : List Phone

def dropCluster (q : Edge) :=
  q.pada && q.last.hal &&
  q.front.getLast?.any (fun x => x.hal && (x != .p .r || q.last == .p .s)) &&
  q.out == q.front

def DropClusterSpec (q : Edge) :=
  q.pada = true ∧ ¬ Vowel q.last ∧
  (∃ x, q.front.getLast? = some x ∧ ¬ Vowel x ∧ (x = .p .r → q.last = .p .s)) ∧
  q.out = q.front

theorem hal_iff (x : Phone) : x.hal = true ↔ ¬ Vowel x := by
  unfold Vowel
  cases x with
  | p sym => cases sym <;> decide
  | _ => decide

private def goman : Edge :=
  {front := [.p .g,.p .o,.p .m,.aa,.p .n],last := .p .t,out := [.p .g,.p .o,.p .m,.aa,.p .n]}

-- coverage: 8.2.23 | exactDropCluster | Delete the last member of a pada-final cluster, only deleting s after r under 24.
-- reading: 8.2.23 | exactDropCluster | Kāśikā with the following niyama and a phonological representation before external yaṇ. | Actual adjacent segment sequence in the visible pada, including consonants and vowels, with proposed remaining sequence. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactDropCluster : RuleExact "8.2.23" dropCluster DropClusterSpec := by
  refine ⟨?_,⟨goman,by decide⟩,⟨{goman with pada := false},by decide⟩⟩
  intro q
  cases h : q.front.getLast? with
  | none => simp [dropCluster,DropClusterSpec,h]
  | some x =>
    by_cases hx : x = .p .r <;> simp [dropCluster,DropClusterSpec,h,hx,hal_iff,and_assoc]



/-! ## Different final r's
A ru-substitute and ordinary consonantal r are distinct even when
indistinguishable on the surface. We keep this distinction through
the interface. No later sandhi is performed.
-/
inductive Final where | ru | plain (x : Sound)
  deriving DecidableEq

/-- 67 concerns the named mantra derivations. We compute the fixed
lengthened stem before ru and return both parts. This implements the
special force in the vocative, where 6.4.14 alone is insufficient. -/
structure Mantra where
  prior : String
  root : String
  ritualText : Bool := true
  nvin : Bool := true
  dasSuffix : Bool := true
  vocative : Bool := true
  pada : Bool := true
  out : String × Final

def longInvocation (q : Mantra) :=
  q.ritualText && q.nvin && q.dasSuffix && q.vocative && q.pada &&
  [("ava","yaj","avay"),("śveta","vah","śvetav"),
   ("puras","dāś","puroḍ"),("uktha","śas","ukthaś")].any
   (fun entry => q.prior == entry.1 && q.root == entry.2.1 &&
     q.out == (entry.2.2 ++ "ā",Final.ru))

def LongInvocationSpec (q : Mantra) :=
  q.ritualText = true ∧ q.nvin = true ∧ q.dasSuffix = true ∧ q.vocative = true ∧ q.pada = true ∧
  ((q.prior = "ava" ∧ q.root = "yaj" ∧ q.out = ("avayā",.ru)) ∨
   (q.prior = "śveta" ∧ q.root = "vah" ∧ q.out = ("śvetavā",.ru)) ∨
   (q.prior = "puras" ∧ q.root = "dāś" ∧ q.out = ("puroḍā",.ru)) ∨
   (q.prior = "uktha" ∧ q.root = "śas" ∧ q.out = ("ukthaśā",.ru)))

private def uktha : Mantra := {prior := "uktha",root := "śas",out := ("ukthaśā",.ru)}

-- coverage: 8.2.67 | exactInvocation | Supply the exceptional long ā and ru in the four mantra vocatives.
-- reading: 8.2.67 | exactInvocation | Kāśikā reads ca as adding ukthaśāḥ and finds the distinct force of the nipātana in sambuddhi. Ordinary non-vocatives follow independently. | Parsed preceding term and root, mantra ṇvin and ḍas derivation, vocative and pada status, stem and proposed tagged final. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.67.htm
theorem exactInvocation : RuleExact "8.2.67" longInvocation LongInvocationSpec := by
  refine ⟨?_,⟨uktha,by decide⟩,⟨{uktha with out := ("ukthaśa",.ru)},by decide⟩⟩
  intro q
  simp [longInvocation,LongInvocationSpec,and_assoc] <;> rfl

/-- The key refers to the lexical or morphological owner of the
final segment. The local output is the entire replacement segment. -/
structure EndSite where
  key : String
  sound : Sound := .s
  pada : Bool := true
  vedic : Bool := false
  out : Final := .ru

def finish (q : EndSite) (guard : Bool) (outs : List Final) :=
  q.pada && guard && outs.contains q.out

theorem finish_iff (q : EndSite) (guard : Bool) (outs : List Final) :
    finish q guard outs = true ↔ q.pada = true ∧ guard = true ∧ q.out ∈ outs := by
  simp [finish,and_assoc]

inductive SupHistory where | present | ordinaryLopa | lumat | absent
  deriving DecidableEq

structure Day where
  site : EndSite := {key := "ahan",sound := .n}
  ending : SupHistory
  following : String := ""

def dayEnd (q : Day) := q.site.key == "ahan" && q.site.sound == .n

def dayRuContext (q : Day) :=
  [SupHistory.present,.ordinaryLopa].contains q.ending ||
  ["rūpa","rātri","rathantara"].contains q.following

def dayRu (q : Day) := finish q.site (dayEnd q && dayRuContext q) [.ru]
def DayRuSpec (q : Day) :=
  q.site.pada = true ∧ q.site.key = "ahan" ∧ q.site.sound = .n ∧
  (q.ending = .present ∨ q.ending = .ordinaryLopa ∨ q.following = "rūpa" ∨
   q.following = "rātri" ∨ q.following = "rathantara") ∧ q.site.out = .ru

private def ahoratra : Day := {ending := .lumat,following := "rātri"}

-- coverage: 8.2.68 | exactDayRu | Substitute ru for the final nasal of lexical ahan before effective sup or in the three specified contexts excepted from 69.
-- reading: 8.2.68 | exactDayRu | Kāśikā with rūpa, rātri and rathantara, not the alternative extension to every r onset. A verb merely spelled ahan is distinct. | Final lexical owner and segment, pada status, sup deletion history, next item and proposed substitute. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.68.htm
theorem exactDayRu : RuleExact "8.2.68" dayRu DayRuSpec := by
  refine ⟨?_,⟨ahoratra,by decide⟩,⟨{ahoratra with following := "dadāti"},by decide⟩⟩
  intro q
  simp [dayRu,DayRuSpec,finish_iff,dayEnd,dayRuContext,and_assoc,or_assoc]

def dayR (q : Day) := finish q.site (dayEnd q && !dayRuContext q) [.plain .r]
def DayRSpec (q : Day) :=
  q.site.pada = true ∧ q.site.key = "ahan" ∧ q.site.sound = .n ∧
  (q.ending = .lumat ∨ q.ending = .absent) ∧ q.following ≠ "rūpa" ∧
  q.following ≠ "rātri" ∧ q.following ≠ "rathantara" ∧ q.site.out = .plain .r

private def ahardadati : Day :=
  {site := {key := "ahan",sound := .n,out := .plain .r},ending := .lumat,following := "dadāti"}

-- coverage: 8.2.69 | exactDayR | Substitute plain r for the n of ahan without effective sup outside the three exceptions in 68.
-- reading: 8.2.69 | exactDayR | Kāśikā counts an ordinary lopa of sup by pratyayalakṣaṇa but denies that effect for a lumat deletion. | Lexical owner, final sound, pada status, ending history and following item with proposed tagged output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.69.htm
theorem exactDayR : RuleExact "8.2.69" dayR DayRSpec := by
  refine ⟨?_,⟨ahardadati,by decide⟩,
    ⟨{ahardadati with ending := .ordinaryLopa},by decide⟩⟩
  intro q
  cases h : q.ending <;>
    simp [dayR,DayRSpec,finish_iff,dayEnd,dayRuContext,and_assoc,h]

theorem dayDisjoint (q : Day) (h : dayRu q = true) : dayR q = false := by
  have h' := exactDayRu.iff_spec q |>.mp h
  have k : q.site.out = .ru := h'.2.2.2.2
  simp [dayR,finish,k]

def alternateR (q : EndSite) (guard : Bool) :=
  finish q (q.vedic && q.sound == .s && guard) [.ru,.plain .r]

def BothR (q : EndSite) := q.out = .ru ∨ q.out = .plain .r

theorem alternateR_iff (q : EndSite) (b : Bool) :
    alternateR q b = true ↔
      q.pada = true ∧ q.vedic = true ∧ q.sound = .s ∧ b = true ∧ BothR q := by
  simp [alternateR,finish_iff,BothR,and_assoc]

def threeR (q : EndSite) := alternateR q (["amnas","ūdhas","avas"].contains q.key)
def ThreeRSpec (q : EndSite) :=
  q.pada = true ∧ q.vedic = true ∧ q.sound = .s ∧
  (q.key = "amnas" ∨ q.key = "ūdhas" ∨ q.key = "avas") ∧ BothR q

-- coverage: 8.2.70 | exactThreeR | Allow either ru or repha for the s of Vedic amnas, ūdhas and avas.
-- reading: 8.2.70 | exactThreeR | Kāśikā reads ubhayathā as two distinct operations. The additional prācetas and ahar lists are separate supplements. | Vedic context, lexical identity, final sound and pada analysis, tagged replacement. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactThreeR : RuleExact "8.2.70" threeR ThreeRSpec := by
  refine ⟨?_,⟨{key := "avas",vedic := true,out := .plain .r},by decide⟩,
    ⟨{key := "avas",vedic := false,out := .plain .r},by decide⟩⟩
  intro q
  simp [threeR,ThreeRSpec,alternateR_iff]

structure Bhuvas where
  site : EndSite
  indeclinable : Bool
  refersToMidSpace : Bool

def utterance (q : Bhuvas) := alternateR q.site
  (q.site.key == "bhuvas" && q.indeclinable && q.refersToMidSpace)

def UtteranceSpec (q : Bhuvas) :=
  q.site.pada = true ∧ q.site.vedic = true ∧ q.site.sound = .s ∧
  q.site.key = "bhuvas" ∧ q.indeclinable = true ∧ q.refersToMidSpace = true ∧ BothR q.site

private def bhuvas : Bhuvas := ⟨{key := "bhuvas",vedic := true},true,true⟩

-- coverage: 8.2.71 | exactUtterance | Offer ru or plain r for the Vedic mahāvyāhṛti bhuvas.
-- reading: 8.2.71 | exactUtterance | Kāśikā and Nyāsa distinguish the indeclinable utterance denoting the middle region from an inflected homophone. | Lexeme, final sound and pada, register, inflectional status, referent and proposed replacement. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.71.htm
theorem exactUtterance : RuleExact "8.2.71" utterance UtteranceSpec := by
  refine ⟨?_,⟨bhuvas,by decide⟩,⟨{bhuvas with indeclinable := false},by decide⟩⟩
  intro q
  simp [utterance,UtteranceSpec,alternateR_iff,and_assoc]


/-- Lexical keys here name the *terminal constituent*: "vasu"
means the participial affix, not the noun vasu, and the two verb
keys name the roots, even in longer compounds. The visible final
segment is independent of that identity. The n still visible in a
num-form such as anaḍvān must not become d. -/
def fourD (q : EndSite) :=
  finish q ((["vasu","sraṃs","dhvaṃs"].contains q.key && q.sound == .s) ||
            (q.key == "anaḍuh" && q.sound == .h)) [.plain .d]

def FourDSpec (q : EndSite) :=
  q.pada = true ∧
  (((q.key = "vasu" ∨ q.key = "sraṃs" ∨ q.key = "dhvaṃs") ∧ q.sound = .s) ∨
   (q.key = "anaḍuh" ∧ q.sound = .h)) ∧ q.out = .plain .d

-- coverage: 8.2.72 | exactFourD | Prescribe d for s of vasu, sraṃs or dhvaṃs and h of anaḍuh at the pada boundary.
-- reading: 8.2.72 | exactFourD | Kāśikā distinguishes vasu's nasal realization and preserves the nasal of a num-form of anaḍuh. Final s is inherent for both named verb roots. | Identity of the final grammatical item, still visible segment after earlier operations, pada analysis and proposed final. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactFourD : RuleExact "8.2.72" fourD FourDSpec := by
  refine ⟨?_,⟨{key := "anaḍuh",sound := .h,out := .plain .d},by decide⟩,
    ⟨{key := "anaḍuh",sound := .n,out := .plain .d},by decide⟩⟩
  intro q
  simp [fourD,FourDSpec,finish_iff]

/-- The following personal ending is known from the derivation even
when unpronounced. The source is tagged separately because only the
two sip rules require the final sound to belong to the root. -/
inductive PersonEnding where | tip | sip | other
  deriving DecidableEq

structure Personal where
  site : EndSite
  follows : PersonEnding
  ofRoot : Bool

def third (q : Personal) := finish q.site
  (q.follows == .tip && q.site.sound == .s && q.site.key != "asti") [.plain .d]

def ThirdSpec (q : Personal) :=
  q.site.pada = true ∧ q.follows = .tip ∧ q.site.sound = .s ∧
  q.site.key ≠ "asti" ∧ q.site.out = .plain .d

private def acakad : Personal :=
  ⟨{key := "cakās",out := .plain .d},.tip,true⟩

-- coverage: 8.2.73 | exactThird | Change a pada-final s before tip to d except in the verb asti.
-- reading: 8.2.73 | exactThird | Kāśikā treats the copular verb, not merely that surface string, as the exception. | Following ending by derivational history, final s owner, pada status and proposed final. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactThird : RuleExact "8.2.73" third ThirdSpec := by
  refine ⟨?_,⟨acakad,by decide⟩,
    ⟨⟨{key := "asti",out := .plain .d},.tip,true⟩,by decide⟩⟩
  intro q
  simp [third,ThirdSpec,finish_iff,and_assoc]

def second (x : Sound) (q : Personal) := finish q.site
  (q.follows == .sip && q.ofRoot && q.site.sound == x) [.ru,.plain .d]

def SecondSpec (q : Personal) (x : Sound) :=
  q.site.pada = true ∧ q.follows = .sip ∧ q.ofRoot = true ∧ q.site.sound = x ∧
  (q.site.out = .ru ∨ q.site.out = .plain .d)

-- coverage: 8.2.74 | exactSecondS | Choose ru or d for a root's pada-final s before sip.
-- reading: 8.2.74 | exactSecondS | Kāśikā carries d as the second alternative and does not carry anasteḥ. | Following ending by history, root ownership of the final segment, pada analysis and proposed final. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactSecondS : RuleExact "8.2.74" (second .s) (fun q => SecondSpec q .s) := by
  refine ⟨?_,⟨{acakad with follows := .sip},by decide⟩,⟨acakad,by decide⟩⟩
  intro q
  simp [second,SecondSpec,finish_iff,and_assoc]

private def abhinad : Personal :=
  ⟨{key := "bhid",sound := .d},.sip,true⟩

-- coverage: 8.2.75 | exactSecondD | For root-final d ending a pada before sip, allow ru or retained d.
-- reading: 8.2.75 | exactSecondD | Kāśikā extends both outputs of 74 to d, including retention as an actual alternative. | Personal ending, root ownership, final segment, pada status and proposed replacement. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactSecondD : RuleExact "8.2.75" (second .d) (fun q => SecondSpec q .d) := by
  refine ⟨?_,⟨abhinad,by decide⟩,⟨{abhinad with ofRoot := false},by decide⟩⟩
  intro q
  simp [second,SecondSpec,finish_iff,and_assoc]

theorem secondContrast :
    second .s abhinad = false ∧ second .d abhinad = true ∧
    second .d {abhinad with site := {abhinad.site with out := .plain .d}} = true ∧
    second .d {abhinad with site := {abhinad.site with out := .plain .r}} = false := by decide


/-! ## Pluta in speech and recitation
A span holds every nucleus of the unit named in the rule, in order,
including those followed by a consonant coda. Pitch and quantity change
only the indicated nucleus. The predicates below compare the full output
projection, so any additional tone or quantity change in that span fails.
Consonants are preserved by construction, except for the explicit whole
ṭi replacement in 89. Lexical analyses identify the span independently.

We follow the general instructions of 82 for tone and ṭi, overruled by
the specific choices of location and pitch. These are local positive
instructions. We do not superimpose the separate maxim that every
pluta may be declined. Explicit alternatives and the specific Vedic
variation in 91 are included.
-/
abbrev Line := List Nucleus

structure Span where
  input : Line
  out : Line

def prolong (tone : Tone) (x : Nucleus) : Nucleus := ⟨x.vowel,tone,true⟩

def changeFirst (t : Tone) : Line → Option Line
  | [] => none
  | x :: xs => some (prolong t x :: xs)

def changeLast (t : Tone) (xs : Line) :=
  (changeFirst t xs.reverse).map List.reverse

def Last (q : Span) (t : Tone) :=
  ∃ earlier x, q.input = earlier ++ [x] ∧
    q.out = earlier ++ [⟨x.vowel,t,true⟩]

theorem changeLast_iff (q : Span) (t : Tone) :
    changeLast t q.input = some q.out ↔ Last q t := by
  constructor
  · intro e
    cases h : q.input.reverse with
    | nil => simp [changeLast,h,changeFirst] at e
    | cons x xs =>
      refine ⟨xs.reverse,x,?_,?_⟩
      · simpa using congrArg List.reverse h
      · simpa [changeLast,changeFirst,h,prolong] using e.symm
  · rintro ⟨earlier,x,h,k⟩
    simp [h,k,changeLast,changeFirst,prolong]

def required (q : Span) (b : Bool) (t : Tone) := b && changeLast t q.input == some q.out
def optional (q : Span) (b : Bool) (t : Tone) :=
  b && (changeLast t q.input == some q.out || (!q.input.isEmpty && q.out == q.input))

def LastOrSame (q : Span) (t : Tone) :=
  Last q t ∨ (q.input ≠ [] ∧ q.out = q.input)

theorem required_iff (q : Span) (b : Bool) (t : Tone) :
    required q b t = true ↔ b = true ∧ Last q t := by
  simp [required,changeLast_iff]

theorem optional_iff (q : Span) (b : Bool) (t : Tone) :
    optional q b t = true ↔ b = true ∧ LastOrSame q t := by
  simp [optional,LastOrSame,changeLast_iff]

def low (x : Vocalic) : Nucleus := ⟨x,.low,false⟩
def highThree (x : Vocalic) : Nucleus := ⟨x,.high,true⟩
def one (x : Vocalic) : Span := ⟨[low x],[highThree x]⟩

/-- The carrier in a distant address is the focused word. The lists
on either side record the other words of this sentence. The two
particle keys designate actual particles of address, not homographs.
Extra effort measures what is needed for the hearer to hear the call.
The rule covers addresses in commands as well as summonses. -/
structure Call where
  addressed : Bool
  extraEffortNeeded : Bool
  earlier : List String := []
  word : String
  vocative : Bool
  later : List String := []
  span : Span

def calls (x : String) := ["hai","he"].contains x
def distant (q : Call) := required q.span (q.addressed && q.extraEffortNeeded &&
  q.vocative && q.later.isEmpty && !calls q.word && !q.earlier.contains "hai" && !q.earlier.contains "he") .high

def DistantSpec (q : Call) :=
  q.addressed = true ∧ q.extraEffortNeeded = true ∧ q.vocative = true ∧
  q.later = [] ∧ q.word ≠ "hai" ∧ q.word ≠ "he" ∧
  "hai" ∉ q.earlier ∧ "he" ∉ q.earlier ∧ Last q.span .high

private def devadatta : Call :=
  {addressed := true,extraEffortNeeded := true,earlier := ["āgaccha"],word := "devadatta",
   vocative := true,
   span := ⟨[low .e,low .a,low .a,low .a],[low .e,low .a,low .a,highThree .a]⟩}

-- coverage: 8.2.84 | exactDistant | Assign high pluta to the last nucleus of a sentence-final vocative in distant address, subject to the hai and he exception.
-- reading: 8.2.84 | exactDistant | Kāśikā uses the need for extra vocal effort, includes address without a summons, and requires a final address word. Special alternative sites of 86 are separate. | Address use, acoustic context, ordered word keys and complete nucleus span of the focused word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactDistant : RuleExact "8.2.84" distant DistantSpec := by
  refine ⟨?_,⟨devadatta,by decide⟩,⟨{devadatta with earlier := ["he"]},by decide⟩⟩
  intro q
  have h : calls q.word = false ↔ q.word ≠ "hai" ∧ q.word ≠ "he" := by simp [calls]
  simp [distant,DistantSpec,required_iff,h,and_assoc]

def particleCall (q : Call) :=
  required q.span (q.addressed && q.extraEffortNeeded && calls q.word) .high

def ParticleCallSpec (q : Call) :=
  q.addressed = true ∧ q.extraEffortNeeded = true ∧
  (q.word = "hai" ∨ q.word = "he") ∧ Last q.span .high

private def he : Call :=
  {addressed := true,extraEffortNeeded := true,word := "he",vocative := false,
   later := ["devadatta"],span := one .e}

-- coverage: 8.2.85 | exactParticleCall | In distant address select hai or he itself for high pluta even in nonfinal position.
-- reading: 8.2.85 | exactParticleCall | Kāśikā restricts prolongation to the particle where used, with both particle orders. | Particles identified by lexical key, full focus word, address use and effort required for audibility. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactParticleCall : RuleExact "8.2.85" particleCall ParticleCallSpec := by
  refine ⟨?_,⟨he,by decide⟩,⟨devadatta,by decide⟩⟩
  intro q
  simp [particleCall,ParticleCallSpec,required_iff,calls,and_assoc]



/-! ## Ritual formulas
A recitation span is the lexical item (87, 88, 91), the final
sentence of a proposed yājyā (90), or the whole two-part command
(92). Thus anu preceding brūhi is outside the item whose first
vowel receives pluta. A lexical key denotes the indicated item
independently of the sandhi at its boundary.
-/

inductive Setting where | performance | study | other
  deriving DecidableEq

structure Recital where
  setting : Setting := .performance
  key : String
  following : List String := []
  atOpening : Bool := false
  yajyakanda : Bool := false
  laterSentences : List String := []
  priest : String := ""
  command : Bool := false
  span : Span

def opening (q : Recital) :=
  required q.span (q.key == "om" && q.atOpening) .high

def OpeningSpec (q : Recital) :=
  q.key = "om" ∧ q.atOpening = true ∧ Last q.span .high

private def om : Recital := {key := "om",atOpening := true,span := one .o}

-- coverage: 8.2.87 | exactOpening | Assign high pluta to om at the commencement of an undertaking.
-- reading: 8.2.87 | exactOpening | Kāśikā takes abhyādāna as beginning, excluding a mere citation of the word. | Lexical om, opening function and the word's nucleus span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactOpening : RuleExact "8.2.87" opening OpeningSpec := by
  refine ⟨?_,⟨om,by decide⟩,⟨{om with atOpening := false},by decide⟩⟩
  intro q
  simp [opening,OpeningSpec,required_iff,and_assoc]

def ye (q : Recital) :=
  required q.span (q.setting == .performance && q.key == "ye" &&
    q.following.head? == some "yajāmahe") .high

def YeSpec (q : Recital) :=
  q.setting = .performance ∧ q.key = "ye" ∧
  (∃ rest, q.following = "yajāmahe" :: rest) ∧ Last q.span .high

private def yeRite : Recital := {key := "ye",following := ["yajāmahe"],span := one .e}

-- coverage: 8.2.88 | exactYe | Prolong ye with high tone in ye yajāmahe during actual sacrifice.
-- reading: 8.2.88 | exactYe | Kāśikā excludes the same sequence in private study and other ye formulas. | Setting, lexical key of focus, following words and local word span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactYe : RuleExact "8.2.88" ye YeSpec := by
  refine ⟨?_,⟨yeRite,by decide⟩,⟨{yeRite with setting := .study},by decide⟩⟩
  intro q
  cases h : q.following <;> simp [ye,YeSpec,required_iff,h,and_assoc]

/-- Unlike a quantity change, praṇava replaces the entire ṭi. The
complete old coda, of arbitrary length, is discarded. -/
structure Ti where
  nucleus : Nucleus
  coda : List Sound
  deriving DecidableEq

inductive Boundary where | verseFoot | halfVerse | other
  deriving DecidableEq

structure Pranava where
  setting : Setting
  terminal : Boundary
  input : Ti
  out : Ti

def pranava (q : Pranava) :=
  q.setting == .performance && q.terminal != .other &&
  ([[],[Sound.m]] : List (List Sound)).any
    (fun tail => q.out == {q.input with nucleus := highThree .o,coda := tail})

def PranavaSpec (q : Pranava) :=
  q.setting = .performance ∧ (q.terminal = .verseFoot ∨ q.terminal = .halfVerse) ∧
  (q.out = ⟨⟨.o,.high,true⟩,[]⟩ ∨ q.out = ⟨⟨.o,.high,true⟩,[.m]⟩)

private def jinvati : Pranava :=
  ⟨.performance,.verseFoot,⟨low .i,[]⟩,⟨highThree .o,[.m]⟩⟩

-- coverage: 8.2.89 | exactPranava | Replace the entire ṭi at the end of a pāda or half verse in performance with high three-mora o or om.
-- reading: 8.2.89 | exactPranava | Kāśikā and Nyāsa take ṭi as requiring total substitution, including the coda. | Actual performance, kind of verse boundary, input and output from final nucleus through coda. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.89.htm
theorem exactPranava : RuleExact "8.2.89" pranava PranavaSpec := by
  refine ⟨?_,⟨jinvati,by decide⟩,⟨{jinvati with terminal := .other},by decide⟩⟩
  intro q
  cases h : q.terminal <;> simp [pranava,PranavaSpec,h,highThree,and_assoc]

def yajyanta (q : Recital) :=
  required q.span (q.setting == .performance && q.yajyakanda &&
    q.laterSentences.isEmpty) .high

def YajyantaSpec (q : Recital) :=
  q.setting = .performance ∧ q.yajyakanda = true ∧
  q.laterSentences = [] ∧ Last q.span .high

private def agnaye : Recital :=
  {key := "agnaye",yajyakanda := true,
   span := ⟨[low .a,low .a,low .e],[low .a,low .a,highThree .e]⟩}

-- coverage: 8.2.90 | exactYajyanta | Prolong with high pitch the very last nucleus of a yājyā in ritual use.
-- reading: 8.2.90 | exactYajyanta | Kāśikā requires the last sentence even for a mantra composed of several sentences. | Ritual setting, membership in the yājyā collection, later sentences in that mantra and current sentence span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactYajyanta : RuleExact "8.2.90" yajyanta YajyantaSpec := by
  refine ⟨?_,⟨agnaye,by decide⟩,⟨{agnaye with laterSentences := ["next"]},by decide⟩⟩
  intro q
  simp [yajyanta,YajyantaSpec,required_iff,and_assoc]

def fiveInitial (q : Recital) :=
  q.setting == .performance &&
  ["brūhi","preṣya","śrauṣaṭ","vauṣaṭ","āvaha"].contains q.key &&
  (some q.span.out == changeFirst .high q.span.input ||
    (!q.span.input.isEmpty && q.span.out == q.span.input))

def FiveInitialSpec (q : Recital) :=
  q.setting = .performance ∧
  (q.key = "brūhi" ∨ q.key = "preṣya" ∨ q.key = "śrauṣaṭ" ∨
    q.key = "vauṣaṭ" ∨ q.key = "āvaha") ∧
  ∃ x tail, q.span.input = x :: tail ∧
    (q.span.out = ⟨x.vowel,.high,true⟩ :: tail ∨ q.span.out = x :: tail)

private def bruhi : Recital :=
  {key := "brūhi",span := ⟨[low .uu,low .i],[highThree .uu,low .i]⟩}

-- coverage: 8.2.91 | exactFiveInitial | Offer high pluta on the first nucleus of the five ritual expressions or leave the expression unchanged.
-- reading: 8.2.91 | exactFiveInitial | Kāśikā's Vedic variation, illustrated by āvaha, with ādi measured from the named part even in anubrūhi. | Setting, named unit and full nucleus sequence of that unit, excluding preceding material. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactFiveInitial : RuleExact "8.2.91" fiveInitial FiveInitialSpec := by
  refine ⟨?_,⟨bruhi,by decide⟩,
    ⟨{bruhi with span := ⟨[low .uu,low .i],[low .uu,highThree .i]⟩},by decide⟩⟩
  intro q
  cases h : q.span.input <;>
    simp [fiveInitial,FiveInitialSpec,changeFirst,prolong,h,and_assoc]

def firstTwo (xs : Line) : Option Line :=
  match xs with
  | x :: z :: tail => some (prolong .high x :: prolong .high z :: tail)
  | _ => none

def dispatch (q : Recital) :=
  q.setting == .performance && q.priest == "agnīdh" && q.command &&
  ["ā","o"].contains q.key && q.following == ["śrāvaya"] &&
  some q.span.out == firstTwo q.span.input

def DispatchSpec (q : Recital) :=
  q.setting = .performance ∧ q.priest = "agnīdh" ∧ q.command = true ∧
  (q.key = "ā" ∨ q.key = "o") ∧ q.following = ["śrāvaya"] ∧
  ∃ x z rest, q.span.input = x :: z :: rest ∧
    q.span.out = ⟨x.vowel,.high,true⟩ :: ⟨z.vowel,.high,true⟩ :: rest

private def asravaya : Recital :=
  {key := "ā",following := ["śrāvaya"],priest := "agnīdh",command := true,
   span := ⟨[low .aa,low .aa,low .a,low .a],[highThree .aa,highThree .aa,low .a,low .a]⟩}

-- coverage: 8.2.92 | exactDispatch | Apply high pluta to both first and following nuclei in ā or o śrāvaya addressed to the agnīdh at sacrifice.
-- reading: 8.2.92 | exactDispatch | Kāśikā's restricted distribution confines the operation to the two formulas, excluding other commands. Before later accent effects. | Command and priest analysis, setting, whole formula and its ordered nuclei. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.92.htm
theorem exactDispatch : RuleExact "8.2.92" dispatch DispatchSpec := by
  refine ⟨?_,⟨asravaya,by decide⟩,⟨{asravaya with priest := "hotṛ"},by decide⟩⟩
  intro q
  cases h : q.span.input with
  | nil => simp [dispatch,DispatchSpec,firstTwo,h]
  | cons x xs =>
    cases xs <;> simp [dispatch,DispatchSpec,firstTwo,h,prolong,and_assoc]



/-! ## Responses, repeated calls and predicates
The first two optional cases target different units. For hi it is
the particle, for the reproachful challenge the whole response.
Identifiers track which question was answered or which thesis was
challenged. -/

inductive Exchange where | answer | challenge | other
  deriving DecidableEq

structure Dialogue where
  kind : Exchange
  preceding : Nat
  refersTo : Nat
  wasQuestion : Bool
  refutedByReason : Bool := false
  particle : String := ""
  span : Span

def hi (q : Dialogue) :=
  optional q.span (q.kind == .answer && q.wasQuestion && q.preceding == q.refersTo &&
    q.particle == "hi") .high

def HiSpec (q : Dialogue) :=
  q.kind = .answer ∧ q.wasQuestion = true ∧ q.preceding = q.refersTo ∧
  q.particle = "hi" ∧ LastOrSame q.span .high

private def answer : Dialogue :=
  {kind := .answer,preceding := 2,refersTo := 2,wasQuestion := true,particle := "hi",span := one .i}

-- coverage: 8.2.93 | exactHi | Allow hi to have high pluta or its original realization when answering a question.
-- reading: 8.2.93 | exactHi | Kāśikā and Nyāsa require a response to what was asked, excluding unrelated rejoinders. | Discourse act and antecedent, particle identity and complete particle span. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.93.htm
theorem exactHi : RuleExact "8.2.93" hi HiSpec := by
  refine ⟨?_,⟨answer,by decide⟩,⟨{answer with wasQuestion := false},by decide⟩⟩
  intro q
  simp [hi,HiSpec,optional_iff,and_assoc]

def challenge (q : Dialogue) :=
  optional q.span (q.kind == .challenge && q.refutedByReason && q.preceding == q.refersTo) .high

def ChallengeSpec (q : Dialogue) :=
  q.kind = .challenge ∧ q.refutedByReason = true ∧ q.preceding = q.refersTo ∧
  LastOrSame q.span .high

private def objection : Dialogue :=
  {kind := .challenge,preceding := 3,refersTo := 3,wasQuestion := false,refutedByReason := true,
   span := ⟨[low .aa,low .a],[low .aa,low .a]⟩}

-- coverage: 8.2.94 | exactChallenge | Optional high pluta at the end of a challenge recalling a thesis after dislodging it.
-- reading: 8.2.94 | exactChallenge | Kāśikā distinguishes the prior rational refutation and the subsequent pointed inquiry about that same view. | Speech act, antecedent and challenged thesis, history of refutation and response sentence nuclei. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactChallenge : RuleExact "8.2.94" challenge ChallengeSpec := by
  refine ⟨?_,⟨objection,by decide⟩,⟨{objection with refersTo := 4},by decide⟩⟩
  intro q
  simp [challenge,ChallengeSpec,optional_iff,and_assoc]

inductive Attitude where
  | threat | envy | approval | anger | disparagement | misconduct | wish | order | other
  deriving DecidableEq

structure Repeated where
  initial : Bool := true
  vocative : Bool := true
  firstId : Nat := 0
  secondCopiedFrom : Option Nat := some 0
  between : List Nat := []
  use : Attitude
  first : Span
  second : Span

def doubled (q : Repeated) :=
  q.initial && q.vocative && q.secondCopiedFrom == some q.firstId && q.between.isEmpty

def DoubledSpec (q : Repeated) :=
  q.initial = true ∧ q.vocative = true ∧ q.secondCopiedFrom = some q.firstId ∧ q.between = []

theorem doubled_iff (q : Repeated) : doubled q = true ↔ DoubledSpec q := by
  simp [doubled,DoubledSpec,and_assoc]

def threat (q : Repeated) :=
  doubled q && q.use == .threat &&
  ((required q.first true .high && q.second.out == q.second.input) ||
   (q.first.out == q.first.input && required q.second true .high))

def ThreatSpec (q : Repeated) :=
  DoubledSpec q ∧ q.use = .threat ∧
  ((Last q.first .high ∧ q.second.out = q.second.input) ∨
    (q.first.out = q.first.input ∧ Last q.second .high))

private def caura : Span := ⟨[low .au,low .a],[low .au,highThree .a]⟩
private def rebuke : Repeated :=
  {use := .threat,first := ⟨caura.input,caura.input⟩,second := caura}

-- coverage: 8.2.95 | exactThreat | Prolong a threatening doubled initial vocative with high tone on either member in turn, leaving the other unchanged.
-- reading: 8.2.95 | exactThreat | Kāśikā with the paryāyeṇa supplement on the repetition of 8.1.8. | Sentence position, address, ordered copy provenance, use and both complete vowel spans. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.95.htm
theorem exactThreat : RuleExact "8.2.95" threat ThreatSpec := by
  refine ⟨?_,⟨rebuke,by decide⟩,⟨{rebuke with first := caura},by decide⟩⟩
  intro q
  simp [threat,ThreatSpec,doubled_iff,required_iff,and_assoc]

/-- Expects is the list of still pending forward dependencies of the
word, not just a count of the words that happen to come after it. -/
structure PredicateSite where
  finite : Bool
  expects : List Nat
  particles : List String
  use : Attitude
  span : Span

def expectant (q : PredicateSite) := q.finite && !q.expects.isEmpty
def ExpectantSpec (q : PredicateSite) := q.finite = true ∧ q.expects ≠ []

theorem expectant_iff (q : PredicateSite) : expectant q = true ↔ ExpectantSpec q := by
  simp [expectant,ExpectantSpec]

def urging (q : PredicateSite) :=
  required q.span (q.use == .threat && q.particles.contains "aṅga" && expectant q) .high

def UrgingSpec (q : PredicateSite) :=
  q.use = .threat ∧ "aṅga" ∈ q.particles ∧ ExpectantSpec q ∧ Last q.span .high

private def kuja : PredicateSite :=
  ⟨true,[1],["aṅga"],.threat,⟨[low .uu,low .a],[low .uu,highThree .a]⟩⟩

-- coverage: 8.2.96 | exactUrging | Prolong the last vowel of an expectant finite verb with high tone in a threat using aṅga.
-- reading: 8.2.96 | exactUrging | Kāśikā excludes a complete imperative and an unrelated or nonthreatening use of the particle. | Verbal category, pending forward dependencies, associated particles, intent and verb span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactUrging : RuleExact "8.2.96" urging UrgingSpec := by
  refine ⟨?_,⟨kuja,by decide⟩,⟨{kuja with expects := []},by decide⟩⟩
  intro q
  simp [urging,UrgingSpec,required_iff,expectant_iff,ExpectantSpec,and_assoc]


/-! ## Sentences under consideration and other responses
The span in 97–99 and 101–102 is a whole sentence. Each examined
alternative has its own sentence. The order in 98 is order of actual
presentation, not a ranking by likelihood. -/
structure Deliberation where
  vedic : Bool
  examinedByEvidence : Bool
  earlierAlternatives : List Nat
  span : Span

def examine (q : Deliberation) :=
  required q.span (q.vedic && q.examinedByEvidence) .high

def ExamineSpec (q : Deliberation) :=
  q.vedic = true ∧ q.examinedByEvidence = true ∧ Last q.span .high

private def alternatives : Deliberation := ⟨true,true,[0],one .e⟩

-- coverage: 8.2.97 | exactExamine | Assign high pluta at the end of any Vedic sentence whose proposition is under examination.
-- reading: 8.2.97 | exactExamine | Kāśikā infers the Vedic scope from bhāṣā in 98 and interprets vicāra as examination by evidence. | Register, status of the current proposition and complete sentence nucleus sequence. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactExamine : RuleExact "8.2.97" examine ExamineSpec := by
  refine ⟨?_,⟨alternatives,by decide⟩,⟨{alternatives with vedic := false},by decide⟩⟩
  intro q
  simp [examine,ExamineSpec,required_iff,and_assoc]

def firstExamined (q : Deliberation) :=
  required q.span (!q.vedic && q.examinedByEvidence && q.earlierAlternatives.isEmpty) .high

def FirstExaminedSpec (q : Deliberation) :=
  q.vedic = false ∧ q.examinedByEvidence = true ∧ q.earlierAlternatives = [] ∧ Last q.span .high

private def snake : Deliberation :=
  ⟨false,true,[],⟨[low .a,low .i,low .u],[low .a,low .i,highThree .u]⟩⟩

-- coverage: 8.2.98 | exactFirstExamined | Restrict the corresponding high pluta in ordinary speech to the first alternative spoken.
-- reading: 8.2.98 | exactFirstExamined | Kāśikā reads pūrva relative to utterance order in the deliberation. | Ordinary or Vedic register, evidence-based inquiry, preceding alternatives and current sentence span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactFirstExamined : RuleExact "8.2.98" firstExamined FirstExaminedSpec := by
  refine ⟨?_,⟨snake,by decide⟩,⟨{snake with earlierAlternatives := [0]},by decide⟩⟩
  intro q
  simp [firstExamined,FirstExaminedSpec,required_iff,and_assoc]

inductive Response where | assent | undertaking | attention | other
  deriving DecidableEq

structure Reply where
  function : Response
  span : Span

def acknowledge (q : Reply) :=
  required q.span ([Response.assent,.undertaking,.attention].contains q.function) .high

def AcknowledgeSpec (q : Reply) :=
  (q.function = .assent ∨ q.function = .undertaking ∨ q.function = .attention) ∧
  Last q.span .high

-- coverage: 8.2.99 | exactAcknowledge | Apply high pluta at sentence end for assent, an undertaking or readiness to listen.
-- reading: 8.2.99 | exactAcknowledge | Kāśikā recognizes all three meanings of pratiśravaṇa. | Pragmatic classification and nuclei of the reply. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactAcknowledge : RuleExact "8.2.99" acknowledge AcknowledgeSpec := by
  refine ⟨?_,⟨⟨.attention,one .a⟩,by decide⟩,⟨⟨.other,one .a⟩,by decide⟩⟩
  intro q
  simp [acknowledge,AcknowledgeSpec,required_iff]

/-- In 100 and 105 the unit is the focused pada, with the list of
padas following it in this sentence. 100 and 105 both apply to the
last word of a question and generate distinct pitch proposals. -/
inductive Mode where | question | narration | other
  deriving DecidableEq

structure SpokenWord where
  mode : Mode
  later : List String := []
  praise : Bool := false
  span : Span

def lowFinal (q : SpokenWord) :=
  required q.span (q.later.isEmpty && (q.mode == .question || q.praise)) .low

def LowFinalSpec (q : SpokenWord) :=
  q.later = [] ∧ (q.mode = .question ∨ q.praise = true) ∧ Last q.span .low

private def questionEnd : SpokenWord :=
  {mode := .question,span := ⟨[low .a,low .o],[low .a,⟨.o,.low,true⟩]⟩}

-- coverage: 8.2.100 | exactLowFinal | Assign low pluta at question end or in the final word of an expression of praise.
-- reading: 8.2.100 | exactLowFinal | Kāśikā uses the last position for 100. The competing svarita proposal for a question belongs to 105. | Utterance type, praise use, following padas of this sentence and current word span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactLowFinal : RuleExact "8.2.100" lowFinal LowFinalSpec := by
  refine ⟨?_,⟨questionEnd,by decide⟩,⟨{questionEnd with later := ["bhoḥ"]},by decide⟩⟩
  intro q
  simp [lowFinal,LowFinalSpec,required_iff,and_assoc]

inductive Function where | simile | other
  deriving DecidableEq

structure Sentence where
  words : List String
  overtParticles : List (String × Function)
  span : Span

def comparison (q : Sentence) :=
  required q.span (q.overtParticles.any (fun t => t.1 == "cid" && t.2 == .simile)) .low

def ComparisonSpec (q : Sentence) :=
  ("cid",Function.simile) ∈ q.overtParticles ∧ Last q.span .low

private def bhayat : Sentence :=
  ⟨["agni","cid","bhāyāt"],[("cid",.simile)],⟨[low .a,low .i,low .i,low .aa,low .aa],
    [low .a,low .i,low .i,low .aa,⟨.aa,.low,true⟩]⟩⟩

-- coverage: 8.2.101 | exactComparison | Give the sentence-final nucleus low pluta when an overt cid expresses a simile.
-- reading: 8.2.101 | exactComparison | Kāśikā requires the expressed particle in that meaning and prescribes both quantity and pitch. | Occurrence list of pronounced particles with lexical identities and senses, and sentence nuclei. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactComparison : RuleExact "8.2.101" comparison ComparisonSpec := by
  refine ⟨?_,⟨bhayat,by decide⟩,
    ⟨{bhayat with overtParticles := [("cid",.other)]},by decide⟩⟩
  intro q
  simp [comparison,ComparisonSpec,required_iff,List.any_eq_true]

def above (q : Sentence) :=
  required q.span (q.words == ["upari","svid","āsīt"]) .low

def AboveSpec (q : Sentence) :=
  q.words = ["upari","svid","āsīt"] ∧ Last q.span .low

private def upari : Sentence :=
  ⟨["upari","svid","āsīt"],[("svid",.other)],
    ⟨[low .u,low .a,low .i,low .i,low .aa,low .ii],
     [low .u,low .a,low .i,low .i,low .aa,⟨.ii,.low,true⟩]⟩⟩

-- coverage: 8.2.102 | exactAbove | Prescribe low pluta on the final vowel of upari svid āsīt.
-- reading: 8.2.102 | exactAbove | Kāśikā distinguishes the otherwise parallel adhaḥ svid āsīt, which takes the ordinary deliberative accent. | Complete normalized lexical sequence before external sandhi and sentence nucleus span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactAbove : RuleExact "8.2.102" above AboveSpec := by
  refine ⟨?_,⟨upari,by decide⟩,⟨{upari with words := ["adhaḥ","svid","āsīt"]},by decide⟩⟩
  intro q
  simp [above,AboveSpec,required_iff]


def expressive (q : Repeated) :=
  optional q.first (doubled q &&
    [Attitude.envy,.approval,.anger,.disparagement].contains q.use &&
    q.second.out == q.second.input) .svarita

def ExpressiveSpec (q : Repeated) :=
  DoubledSpec q ∧
  (q.use = .envy ∨ q.use = .approval ∨ q.use = .anger ∨ q.use = .disparagement) ∧
  q.second.out = q.second.input ∧ LastOrSame q.first .svarita

private def angry : Repeated :=
  {use := .anger,first := ⟨[low .au,low .a],[low .au,⟨.a,.svarita,true⟩]⟩,
   second := ⟨caura.input,caura.input⟩}

-- coverage: 8.2.103 | exactExpressive | Allow svarita pluta on the first of two initial vocatives in envy, approval, anger or disparagement, or neither change.
-- reading: 8.2.103 | exactExpressive | Kāśikā reads āmreḍite as before the copy, with the explicit optionality supplement. Threatening repetition follows 95. | Vocative position and copy trace per 8.1.8, intent and both full nucleus spans. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactExpressive : RuleExact "8.2.103" expressive ExpressiveSpec := by
  refine ⟨?_,⟨angry,by decide⟩,⟨{angry with use := .threat},by decide⟩⟩
  intro q
  simp [expressive,ExpressiveSpec,optional_iff,doubled_iff,and_assoc]

def unfinished (q : PredicateSite) := required q.span
  (expectant q && [Attitude.misconduct,.wish,.order].contains q.use) .svarita

def UnfinishedSpec (q : PredicateSite) :=
  ExpectantSpec q ∧ (q.use = .misconduct ∨ q.use = .wish ∨ q.use = .order) ∧
  Last q.span .svarita

private def kuru : PredicateSite :=
  ⟨true,[1],[],.order,⟨[low .u,low .u],[low .u,⟨.u,.svarita,true⟩]⟩⟩

-- coverage: 8.2.104 | exactUnfinished | Prescribe svarita pluta at the end of an expectant finite verb in kṣiyā, a blessing or a directive.
-- reading: 8.2.104 | exactUnfinished | Kāśikā takes kṣiyā as conduct contrary to custom, āśīs as the special wish and praiṣa as directing action by speech. | Category and forward syntactic dependencies, intent and complete verb nuclei. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactUnfinished : RuleExact "8.2.104" unfinished UnfinishedSpec := by
  refine ⟨?_,⟨kuru,by decide⟩,⟨{kuru with expects := []},by decide⟩⟩
  intro q
  simp [unfinished,UnfinishedSpec,required_iff,expectant_iff,ExpectantSpec,and_assoc]

def eachWord (q : SpokenWord) :=
  required q.span ([Mode.question,.narration].contains q.mode) .svarita

def EachWordSpec (q : SpokenWord) :=
  (q.mode = .question ∨ q.mode = .narration) ∧ Last q.span .svarita

private def withSvarita : SpokenWord :=
  {mode := .question,span := ⟨[low .a,low .o],[low .a,⟨.o,.svarita,true⟩]⟩}

-- coverage: 8.2.105 | exactEachWord | Propose svarita pluta on each word's final vowel in a question or narration, including nonterminal words.
-- reading: 8.2.105 | exactEachWord | Kāśikā takes api inclusively. The last word of a question also has a low alternative by 100. | Utterance class, word nucleus span and remaining words, with no position restriction here. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactEachWord : RuleExact "8.2.105" eachWord EachWordSpec := by
  refine ⟨?_,⟨{withSvarita with later := ["bhoḥ"]},by decide⟩,
    ⟨{withSvarita with mode := .other},by decide⟩⟩
  intro q
  simp [eachWord,EachWordSpec,required_iff]

theorem questionPitch (q : SpokenWord) (h : q.mode = .question) :
    (lowFinal q || eachWord q) = true ↔
      (q.later = [] ∧ Last q.span .low) ∨ Last q.span .svarita := by
  simp [Bool.or_eq_true,exactLowFinal.iff_spec,exactEachWord.iff_spec,
    LowFinalSpec,EachWordSpec,h]


/-! ## Realizing a diphthong assigned pluta
The previous instructions mark the nucleus and its pitch. We now
distinguish a three-mora realization of the whole of ai or au (106)
from the more specific split with a first component itself of three
morae (107). In 108 the derivation of the split is checked, so the
mere presence of a high i or u cannot trigger that rule.
-/

structure Timed where
  tone : Tone
  components : List (Vocalic × Nat)
  deriving DecidableEq

structure Aic where
  input : Nucleus
  out : Timed

def aiOrAu : Vocalic → Option Vocalic
  | .ai => some .i
  | .au => some .u
  | _ => none

def weight (q : Aic) :=
  q.input.pluta && (aiOrAu q.input.vowel).any (fun x =>
    q.out == ⟨q.input.tone,[(.a,1),(x,1+1)]⟩)

def WeightSpec (q : Aic) :=
  q.input.pluta = true ∧
  ((q.input.vowel = .ai ∧ q.out = ⟨q.input.tone,[(.a,1),(.i,2)]⟩) ∨
   (q.input.vowel = .au ∧ q.out = ⟨q.input.tone,[(.a,1),(.u,2)]⟩))

private def aiThree : Aic :=
  ⟨highThree .ai,⟨.high,[(.a,1),(.i,2)]⟩⟩

-- coverage: 8.2.106 | exactWeight | Give the i or u component of pluta ai or au two morae, preserving the first mora and overall accent.
-- reading: 8.2.106 | exactWeight | Kāśikā's equal division and three-mora total, before 107. Neither the half-mora analysis nor the four-mora Bhāṣya reading is assumed. | Nucleus with prior pitch and pluta decision, proposed timed realization in morae. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.106.htm
theorem exactWeight : RuleExact "8.2.106" weight WeightSpec := by
  refine ⟨?_,⟨aiThree,by decide⟩,
    ⟨{aiThree with out := ⟨.high,[(.a,2),(.i,1)]⟩},by decide⟩⟩
  intro q
  cases h : q.input.vowel <;> simp [weight,WeightSpec,aiOrAu,h]

inductive Occasion where
  | questionEnd | praise | deliberation | returnedGreeting | yajyanta | other
  deriving DecidableEq

structure Split where
  input : Nucleus
  coda : List Sound := []
  protectedVowel : Bool := false
  distantAddress : Bool := false
  occasion : Occasion
  vedic : Bool := false
  vocative : Bool := false
  out : Nucleus × Nucleus

def contexts (q : Split) :=
  [Occasion.questionEnd,.praise,.deliberation,.returnedGreeting,.yajyanta].contains q.occasion ||
    (q.vedic && q.vocative)

def ContextsSpec (q : Split) :=
  q.occasion = .questionEnd ∨ q.occasion = .praise ∨ q.occasion = .deliberation ∨
  q.occasion = .returnedGreeting ∨ q.occasion = .yajyanta ∨
  (q.vedic = true ∧ q.vocative = true)

def secondPart : Vocalic → Option Vocalic
  | .e => some .i
  | .o => some .u
  | x => aiOrAu x

def broken (q : Split) := q.input.pluta && q.coda.isEmpty &&
  !q.protectedVowel && !q.distantAddress && contexts q &&
  (secondPart q.input.vowel).any (fun x =>
    q.out == ({q.input with vowel := .a},⟨x,.high,false⟩))

def BrokenSpec (q : Split) :=
  q.input.pluta = true ∧ q.coda = [] ∧ q.protectedVowel = false ∧
  q.distantAddress = false ∧ ContextsSpec q ∧
  (((q.input.vowel = .e ∨ q.input.vowel = .ai) ∧
      q.out = (⟨.a,q.input.tone,true⟩,⟨.i,.high,false⟩)) ∨
   ((q.input.vowel = .o ∨ q.input.vowel = .au) ∧
      q.out = (⟨.a,q.input.tone,true⟩,⟨.u,.high,false⟩)))

private def pato : Split :=
  {input := ⟨.o,.low,true⟩,occasion := .questionEnd,out := (⟨.a,.low,true⟩,⟨.u,.high,false⟩)}

-- coverage: 8.2.107 | exactSplit | Split word-final non-pragṛhya pluta ec outside distant address into pluta a retaining pitch plus short high i or u in the enumerated settings.
-- reading: 8.2.107 | exactSplit | Kāśikā's five contexts with the Vedic vocative supplement. The diphthong itself must be final, excluding e.g. a following visarga. | Last nucleus with assigned pitch, word coda, pragṛhya, speech situation and register, proposed ordered pair. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.107.htm
theorem exactSplit : RuleExact "8.2.107" broken BrokenSpec := by
  refine ⟨?_,⟨pato,by decide⟩,⟨{pato with protectedVowel := true},by decide⟩⟩
  intro q
  have hc : contexts q = true ↔ ContextsSpec q := by
    simp [contexts,ContextsSpec,or_assoc]
  cases h : q.input.pluta <;> cases k : q.input.vowel <;>
    simp [broken,BrokenSpec,h,k,hc,secondPart,aiOrAu,and_assoc]

/-- The following phone is projected to ordinary quantity for vowel
membership. Its accent, any extra duration and the rest of the second
word are outside the replaced pair. -/
structure Glide where
  origin : Split
  connected : Bool
  next : Option Phone
  out : Nucleus × Sound

def glideOf : Vocalic → Option Sound
  | .i => some .y
  | .u => some .v
  | _ => none

def reconnect (q : Glide) :=
  broken q.origin && q.connected && q.next.any Phone.vowel &&
  (glideOf q.origin.out.2.vowel).any (fun x => q.out == (q.origin.out.1,x))

def ReconnectSpec (q : Glide) :=
  BrokenSpec q.origin ∧ q.connected = true ∧
  (∃ x, q.next = some x ∧ Vowel x) ∧
  ((q.origin.out.2.vowel = .i ∧ q.out = (q.origin.out.1,.y)) ∨
   (q.origin.out.2.vowel = .u ∧ q.out = (q.origin.out.1,.v)))

private def pataVa : Glide := ⟨pato,true,some .aa,(⟨.a,.low,true⟩,.v)⟩

-- coverage: 8.2.108 | exactReconnect | Change exactly the i or u produced by 107 to y or v before a vowel in saṃhitā, preserving the preceding pluta a.
-- reading: 8.2.108 | exactReconnect | Kāśikā and Nyāsa restrict tayor to the preceding split, including like vowels. The continuing saṃhitā heading is separate. | Full derivational evidence for 107, following phone or absence, continuity and proposed replacement pair. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.108.htm
theorem exactReconnect : RuleExact "8.2.108" reconnect ReconnectSpec := by
  refine ⟨?_,⟨pataVa,by decide⟩,⟨{pataVa with connected := false},by decide⟩⟩
  intro q
  cases h : q.origin.out.2.vowel <;>
    simp [reconnect,ReconnectSpec,exactSplit.iff_spec,h,glideOf,onset_iff,and_assoc]

theorem inheritedRestrictions :
    reconnect {pataVa with next := some (.p .u)} = true ∧
    reconnect {pataVa with next := some (.p .r)} = false ∧
    reconnect {pataVa with origin := {pato with distantAddress := true}} = false ∧
    reconnect {pataVa with origin := {pato with protectedVowel := true}} = false ∧
    reconnect {pataVa with origin := {pato with coda := [.s]}} = false := by decide


/-! ## Cross-rule checks -/

/-- Vedic asthan first licenses vat by 9. The same lexical stem
and that changed suffix then license n-vat, not v-n-at or n-mat. -/
theorem vatThenNut :
    maVat {asthan with form := [.p .m,.p .a,.p .t],out := asthan.form} = true ∧
    nutMat asthan = true ∧
    nutMat {asthan with out := [.p .v,.p .n,.p .a,.p .t]} = false ∧
    nutMat {asthan with out := [.p .n,.p .m,.p .a,.p .t]} = false := by decide

theorem vedicVariation :
    hymnVat hari = true ∧ hymnVat {hari with out := hari.form} = true ∧
    hymnVat {hari with extraYava := ["hari"]} = false := by decide

def withDayOutput (q : Day) (x : Final) : Day := {q with site := {q.site with out := x}}

/-- At any real day-stem site exactly one of the two sources of r
succeeds, independently of what output was originally proposed. -/
theorem dayPartition (q : Day) (hp : q.site.pada = true)
    (hk : q.site.key = "ahan") (hn : q.site.sound = .n) :
    dayRu (withDayOutput q .ru) = !(dayR (withDayOutput q (.plain .r))) := by
  have h (x : Final) : dayRuContext (withDayOutput q x) = dayRuContext q := rfl
  simp [dayRu,dayR,finish,h]
  simp [dayEnd,withDayOutput,hp,hk,hn]

end Panini.Certified.WordEndings
