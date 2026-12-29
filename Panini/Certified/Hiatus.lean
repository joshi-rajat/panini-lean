import Panini.RuleExact
import Panini.Batch.B126

/-!
# Preserving a vowel in contact and other local operations

The readings are from the [Kāśikā on 6.1](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/),
with the pinned numbering. Each test asks for one clause's own operation
on an analysed contact, before any separate operation or optional variant
unless stated otherwise. A protected pair keeps two independent positions.
A released pair is available for ordinary sandhi. These decisions differ
even when the two strings are identical at this step.

The ordinary phones include long vowels. A pluta bears a flag on its vowel
of origin. Other signs outside the table occupy a position with no phone.
Quantities, syllable tones and nasality are retained when protecting.
Inputs are the analysed phones and their actual grammatical histories, not
a parser for deriving such histories from an unsegmented string.
-/
namespace Panini.Certified.Hiatus

open Batch.B126 (Phone)

inductive Tone where | high | low | svarita | unspecified
  deriving DecidableEq

structure Letter where
  value : Option Phone
  pluta : Bool := false
  nasal : Bool := false
  tone : Tone := .unspecified
  deriving DecidableEq

def lit (sym : Sound) : Letter := {value := some (.p sym)}
def longA : Letter := {value := some .aa}
def longI : Letter := {value := some .ii}
def third (x : Letter) : Letter := {x with pluta := true}

def base (x : Letter) := x.value.map Phone.radical
def ac (x : Letter) := (base x).any (decode .a 4).contains
def atShort (x : Letter) := x.value == some (.p .a) && !x.pluta
def en (x : Letter) := (base x).any (decode .e 3).contains

def Vowel (x : Letter) : Prop :=
  ∃ p, x.value = some p ∧ p.radical ∈ [Sound.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au]
def ShortA (x : Letter) := x.value = some (.p .a) ∧ x.pluta = false
def En (x : Letter) := x.value = some (.p .e) ∨ x.value = some (.p .o)

private theorem ac_iff (x : Letter) : ac x = true ↔ Vowel x := by
  have h : decode .a 4 = [.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au] := by decide
  cases v : x.value <;> simp [ac,base,Vowel,v,h]

private theorem at_iff (x : Letter) : atShort x = true ↔ ShortA x := by
  simp [atShort, ShortA]

private theorem en_iff (x : Letter) : en x = true ↔ En x := by
  have h : decode .e 3 = [.e,.o] := by decide
  cases v : x.value with
  | none => simp [en,base,En,v]
  | some p => cases p <;> simp [en,base,En,v,h,Phone.radical]

inductive Edit where
  | protect (x y : Letter)
  | release (x y : Letter)
  | replace (xs : List Letter)
  deriving DecidableEq

structure Contact where
  x : Letter
  y : Letter
  connected : Bool := true
  out : Edit

def test (c : Contact) (b : Bool) (options : List Edit) :=
  c.connected && b && options.contains c.out

theorem test_iff (c : Contact) (b : Bool) (xs : List Edit) :
    test c b xs = true ↔ c.connected = true ∧ b = true ∧ c.out ∈ xs := by
  simp [test,and_assoc]

def preserve (c : Contact) := c.out = .protect c.x c.y
def release (c : Contact) := c.out = .release c.x c.y
def hold (x y : Letter) : Contact := {x,y,out := .protect x y}

/-!
## When pluta and pragṛhya overlap

For the repeated ac in 6.1.125 see also the
[Nyāsa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.125.htm).
An upstream proposed substitution has a conditioning position in the source.
For the candidate protected vowel x, the condition must be the following y.
In jānu + u + asya, the coalescence of the two u's is conditioned by
the second u itself, not by the still later a. An inherited designation
on their common replacement does not change that source index.
The pinned text puts nityam at 125, the Kāśikā at 124 carrying into 125.

For 129 we apply aplutavat to the **effect** of pluta. The underlying
sound is untouched even when independently protected. For 130 the two
branches at ī3 apply both with and without an inserted quotation marker.
We follow the literal ī3 clause before the separately proposed extension
to other vowels in the comment. Quotation analysis concerns the inserted
iti used to isolate a word, not every occurrence of the particle.
-/
inductive Use where | quote | ordinary | other
  deriving DecidableEq

structure Site where
  c : Contact
  position : Nat := 0
  cause : Nat := 1
  pragrhya : Bool := false
  next : String := ""
  use : Use := .other
  authoredInVeda : Bool := false

def eligible (s : Site) :=
  ac s.c.x && ac s.c.y && s.cause == s.position + 1

def AtTrigger (s : Site) :=
  s.c.connected = true ∧ Vowel s.c.x ∧ Vowel s.c.y ∧ s.cause = s.position.succ

def normal (s : Site) := Edit.protect s.c.x s.c.y
def asOrdinary (s : Site) :=
  if s.pragrhya then normal s else Edit.release s.c.x s.c.y

def NoPlutaEffect (s : Site) :=
  (s.pragrhya = true ∧ preserve s.c) ∨ (s.pragrhya = false ∧ release s.c)

def protection (s : Site) :=
  test s.c (eligible s && (s.pragrhya || s.c.x.pluta)) [normal s]

def ProtectionSpec (s : Site) :=
  AtTrigger s ∧ (s.pragrhya = true ∨ s.c.x.pluta = true) ∧ preserve s.c

private def agni : Site :=
  {c := hold (third longI) (lit .i), pragrhya := true, next := "iti", use := .quote}

private def janu : Site :=
  {c := hold (lit .u) (lit .a), position := 4, cause := 4, pragrhya := true}

-- coverage: 6.1.125 | exactProtection | Force unshortened hiatus for pluta or pragṛhya before the conditioning vowel.
-- reading: 6.1.125 | exactProtection | Kāśikā with repeated ac restricting the trigger and nityam excluding shortening, before 129–130. | Source indices of the protected sound and the trigger of the pending substitution, phones, designation and saṃhitā. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactProtection : RuleExact "6.1.125" protection ProtectionSpec := by
  refine ⟨?_,⟨agni,by decide⟩,⟨janu,by decide⟩⟩
  intro s
  simp [protection,ProtectionSpec,test_iff,eligible,AtTrigger,ac_iff,normal,preserve,and_assoc]

def quoted (s : Site) :=
  s.next == "iti" && s.use == .quote && !s.authoredInVeda && s.c.y.value == some (.p .i)

def quotation (s : Site) :=
  test s.c (eligible s && s.c.x.pluta && quoted s) [asOrdinary s]

def QuoteSpec (s : Site) :=
  AtTrigger s ∧ s.c.x.pluta = true ∧ s.next = "iti" ∧ s.use = .quote ∧
  s.authoredInVeda = false ∧ s.c.y.value = some (.p .i) ∧ NoPlutaEffect s

private theorem ordinary_iff (s : Site) :
    s.c.out = asOrdinary s ↔ NoPlutaEffect s := by
  cases h : s.pragrhya <;> simp [asOrdinary,h,normal,NoPlutaEffect,preserve,release]

-- coverage: 6.1.129 | exactQuotation | Remove just the pluta ground for protection before an inserted non-Vedic quotative iti, preserving independent pragṛhya.
-- reading: 6.1.129 | exactQuotation | Kāśikā aplutavat as suppression of the effect before the optional ī3 exception. | Trigger indices, quotation purpose, textual provenance of iti, phones and pragṛhya. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactQuotation : RuleExact "6.1.129" quotation QuoteSpec := by
  refine ⟨?_,⟨agni,by decide⟩,⟨{agni with pragrhya := false},by decide⟩⟩
  intro s
  simp [quotation,QuoteSpec,quoted,test_iff,eligible,AtTrigger,ac_iff,ordinary_iff,and_assoc]

def cakra (s : Site) :=
  test s.c (eligible s && s.c.x.pluta && base s.c.x == some .i)
    [normal s,asOrdinary s]

def CakraSpec (s : Site) :=
  AtTrigger s ∧ s.c.x.pluta = true ∧
  (s.c.x.value = some (.p .i) ∨ s.c.x.value = some .ii) ∧
  (preserve s.c ∨ NoPlutaEffect s)

private theorem i_iff (x : Letter) :
    base x = some .i ↔ x.value = some (.p .i) ∨ x.value = some .ii := by
  cases v : x.value with
  | none => simp [base,v]
  | some p => cases p <;> simp [base,v,Phone.radical]

-- coverage: 6.1.130 | exactCakra | Offer both ordinary and pluta treatment for ī3 before vowels, also before quotative iti.
-- reading: 6.1.130 | exactCakra | Kāśikā on Cākravarmaṇa's literal ī3 rule and two-sided optionality, before the proposed wider supplement. | Vowel class underlying the pluta, independent pragṛhya and the conditioning position. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactCakra : RuleExact "6.1.130" cakra CakraSpec := by
  refine ⟨?_,⟨{agni with pragrhya := false},by decide⟩,
    ⟨{c := hold (third longA) (lit .a)},by decide⟩⟩
  intro s
  simp [cakra,CakraSpec,test_iff,eligible,AtTrigger,ac_iff,i_iff,ordinary_iff,
    normal,preserve,and_assoc]

/-- The cause and form are unchanged when both justifications coincide. -/
theorem independent (s : Site) (hp : s.pragrhya = true) :
    asOrdinary s = normal s := by simp [asOrdinary,hp]

structure Ang where
  c : Contact
  lemma : String
  vedic : Bool

def nasalA (x : Letter) : Letter := {x with nasal := true}
def angRun (q : Ang) :=
  test q.c (q.vedic && q.lemma == "āṅ" && q.c.x.value == some .aa && ac q.c.y)
    [.protect (nasalA q.c.x) q.c.y]

def AngSpec (q : Ang) :=
  q.c.connected = true ∧ q.vedic = true ∧ q.lemma = "āṅ" ∧
  q.c.x.value = some .aa ∧ Vowel q.c.y ∧
  ∃ z, q.c.out = .protect z q.c.y ∧ z.value = q.c.x.value ∧
    z.pluta = q.c.x.pluta ∧ z.nasal = true ∧ z.tone = q.c.x.tone

private theorem nasal_iff (x y : Letter) (e : Edit) :
    e = .protect (nasalA x) y ↔
    ∃ z, e = .protect z y ∧ z.value = x.value ∧ z.pluta = x.pluta ∧
    z.nasal = true ∧ z.tone = x.tone := by
  constructor
  · intro h
    exact ⟨_,h,rfl,rfl,rfl,rfl⟩
  · rintro ⟨⟨v,p,n,t⟩,rfl,rfl,rfl,rfl,rfl⟩
    rfl

-- coverage: 6.1.126 | exactAng | Nasalize āṅ and protect it in Vedic saṃhitā before a vowel, preserving quantity, tone and the neighbor.
-- reading: 6.1.126 | exactAng | Kāśikā main obligatory reading, distinct from the alternative bahulam text. | Lexical identity of āṅ, register and the adjacent sounds. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactAng : RuleExact "6.1.126" angRun AngSpec := by
  let c : Contact := {x := longA,y := lit .a,out := .protect (nasalA longA) (lit .a)}
  refine ⟨?_,⟨⟨c,"āṅ",true⟩,by decide⟩,⟨⟨c,"āṅ",false⟩,by decide⟩⟩
  intro q
  simp [angRun,AngSpec,test_iff,ac_iff,nasal_iff,and_assoc]


/-!
## Exceptional preservation of e and o

The two metrical addresses are the identifiers of the ṛc quarters
containing the two positions. A śloka quarter alone yields none.
These are separate from the Yajus classification, which does not require
any quarter. `afterA` identifies the next sound after the right initial.
Lexical references here are resolved in a segmented text. Keys denote
the cited forms, with avrata and avasyu standing for stems even when
inflected (avratāḥ, avasyavaḥ), aṅga for the word including its locative,
and uras for the s-stem underlying uro. The separate vocative uru reading
is not taken. For the three adjacent vocatives the local keys are exactly
ambe, ambāle, ambike as transmitted, and the following keys are in order.
-/
structure Verse where
  c : Contact
  padaEnd : Bool := true
  left : String := ""
  right : String := ""
  rest : List String := []
  rqX : Option Nat := none
  rqY : Option Nat := none
  yajus : Bool := false
  afterA : Option Sound := none

def env (v : Verse) := v.padaEnd && en v.c.x && atShort v.c.y
def Context (v : Verse) :=
  v.c.connected = true ∧ v.padaEnd = true ∧ En v.c.x ∧ ShortA v.c.y

def keepIf (b : Verse → Bool) (v : Verse) :=
  test v.c (env v && b v) [.protect v.c.x v.c.y]

theorem keep_iff (b : Verse → Bool) (v : Verse) :
    keepIf b v = true ↔ Context v ∧ b v = true ∧ preserve v.c := by
  simp [keepIf,test_iff,env,Context,preserve,en_iff,at_iff,and_assoc]

def inside (v : Verse) := v.rqX.isSome && v.rqY == v.rqX
def Within (v : Verse) := ∃ i, v.rqX = some i ∧ v.rqY = some i

private theorem inside_iff (v : Verse) : inside v = true ↔ Within v := by
  cases h : v.rqX <;> simp [inside,Within,h]

def line (v : Verse) :=
  inside v && ![some Sound.v,some Sound.y].contains v.afterA

def LineSpec (v : Verse) :=
  Context v ∧ Within v ∧ v.afterA ≠ some .v ∧ v.afterA ≠ some .y ∧ preserve v.c

private def te : Verse :=
  {c := hold (lit .e) (lit .a),rqX := some 1,rqY := some 1,afterA := some .g}

-- coverage: 6.1.115 | exactLine | Preserve final e or o before short a inside the same ṛc quarter unless v or y follows a.
-- reading: 6.1.115 | exactLine | Kāśikā positive prakṛtyā text, excluding mere śloka quarters, before the following exceptions. | Separate ṛc quarter addresses, saṃhitā, word edge, adjacent phones and sound following a. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactLine : RuleExact "6.1.115" (keepIf line) LineSpec := by
  refine ⟨?_,⟨te,by decide⟩,⟨{te with rqY := some 2},by decide⟩⟩
  intro v
  simp [keep_iff,line,inside_iff,LineSpec,not_or,and_assoc]

def seven (v : Verse) := inside v &&
  ["avyāt","avadyāt","avakramuḥ","avrata","ayam","avantu","avasyu"].contains v.right

def SevenSpec (v : Verse) :=
  Context v ∧ Within v ∧
  (v.right = "avyāt" ∨ v.right = "avadyāt" ∨ v.right = "avakramuḥ" ∨
   v.right = "avrata" ∨ v.right = "ayam" ∨ v.right = "avantu" ∨ v.right = "avasyu") ∧
  preserve v.c

-- coverage: 6.1.116 | exactSeven | Restore hiatus for all seven named right entries within one ṛc quarter, including the v and y sequences.
-- reading: 6.1.116 | exactSeven | Kāśikā with avrata and avasyu by lexical identity so their inflected examples are included. | Resolved right lexical entry or cited form, two quarter addresses and word contact. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSeven : RuleExact "6.1.116" (keepIf seven) SevenSpec := by
  refine ⟨?_,⟨{te with right := "ayam",afterA := some .y},by decide⟩,
    ⟨{te with right := "avadan",afterA := some .v},by decide⟩⟩
  intro v
  simp [keep_iff,seven,inside_iff,SevenSpec,and_assoc]

def chest (v : Verse) := v.yajus && v.left == "uras"
def ChestSpec (v : Verse) :=
  Context v ∧ v.yajus = true ∧ v.left = "uras" ∧ preserve v.c

private def uro : Verse :=
  {c := hold (lit .o) (lit .a),yajus := true,left := "uras",right := "antarikṣam"}

-- coverage: 6.1.117 | exactChest | Preserve the eṅ ending of uras before short a in Yajus even outside verse quarters.
-- reading: 6.1.117 | exactChest | Kāśikā main uras analysis rather than the alternative vocative uru. | Source lexeme under surface uro, Yajus status and the actual sounds. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactChest : RuleExact "6.1.117" (keepIf chest) ChestSpec := by
  refine ⟨?_,⟨uro,by decide⟩,⟨{uro with left := "uru"},by decide⟩⟩
  intro v
  simp [keep_iff,chest,ChestSpec,and_assoc]

def litany (v : Verse) :=
  v.yajus && (["āpo","juṣāṇo","vṛṣṇo","varṣiṣṭhe"].contains v.left ||
    (v.left == "ambe" && ["ambāle","ambike"].isPrefixOf (v.right :: v.rest)) ||
    (v.left == "ambāle" && v.right == "ambike"))

def LitanySpec (v : Verse) :=
  Context v ∧ v.yajus = true ∧
  ((v.left = "āpo" ∨ v.left = "juṣāṇo" ∨ v.left = "vṛṣṇo" ∨ v.left = "varṣiṣṭhe") ∨
    (v.left = "ambe" ∧ "ambāle" = v.right ∧ ∃ r, "ambike" :: r = v.rest) ∨
    (v.left = "ambāle" ∧ v.right = "ambike")) ∧ preserve v.c

private def ambe : Verse :=
  {c := hold (lit .e) (lit .a),yajus := true,left := "ambe",right := "ambāle",rest := ["ambike"]}

-- coverage: 6.1.118 | exactLitany | Preserve four Yajus forms before short a and both contacts preceding ambike in the specified recitation.
-- reading: 6.1.118 | exactLitany | Kāśikā with the transmitted unshortened vocatives and the ambike restriction only on ambe and ambāle. | Resolved text forms in order, including the following word after ambāle, and phones at the contact. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactLitany : RuleExact "6.1.118" (keepIf litany) LitanySpec := by
  refine ⟨?_,⟨ambe,by decide⟩,⟨{ambe with rest := []},by decide⟩⟩
  intro v
  simp [keep_iff,litany,LitanySpec,List.IsPrefix,or_assoc,and_assoc]

def limb (v : Verse) := v.yajus && [v.left,v.right].contains "aṅga"
def LimbSpec (v : Verse) :=
  Context v ∧ v.yajus = true ∧ ("aṅga" = v.left ∨ "aṅga" = v.right) ∧ preserve v.c

-- coverage: 6.1.119 | exactLimb | Preserve both types of Yajus contact with aṅga, at its final eṅ or immediately before its initial a.
-- reading: 6.1.119 | exactLimb | Kāśikā taking iti ādau to add the left contact of aṅga itself. | Lexical identity on both sides of a Yajus word boundary and their sounds. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactLimb : RuleExact "6.1.119" (keepIf limb) LimbSpec := by
  refine ⟨?_,⟨{uro with left := "prāṇo",right := "aṅga"},by decide⟩,
    ⟨{te with right := "aṅga"},by decide⟩⟩
  intro v
  simp [keep_iff,limb,LimbSpec,and_assoc]

def kuDha (v : Verse) := v.yajus && v.c.y.tone == .low &&
  v.afterA.any (fun letter => [Sound.k,.kh,.g,.gh,.«ṅ»,.dh].contains letter)

def KuDhaSpec (v : Verse) :=
  Context v ∧ v.yajus = true ∧ v.c.y.tone = .low ∧
  (v.afterA = some .k ∨ v.afterA = some .kh ∨ v.afterA = some .g ∨
   v.afterA = some .gh ∨ v.afterA = some .«ṅ» ∨ v.afterA = some .dh) ∧ preserve v.c

private def agniLow : Verse :=
  {c := hold (lit .o) {lit .a with tone := .low},yajus := true,afterA := some .g}

-- coverage: 6.1.120 | exactKuDha | Keep final e or o before low short a in Yajus when a guttural stop or nasal or dh follows a.
-- reading: 6.1.120 | exactKuDha | Kāśikā ku as the five velars, with dh separately, restricting anudātta to the right vowel. | The two vowels with accent, register and the following sound if any. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactKuDha : RuleExact "6.1.120" (keepIf kuDha) KuDhaSpec := by
  refine ⟨?_,⟨agniLow,by decide⟩,⟨{agniLow with afterA := some .d},by decide⟩⟩
  intro v
  cases h : v.afterA <;> simp [keep_iff,kuDha,KuDhaSpec,h,and_assoc]

def scatter (v : Verse) := v.yajus && v.c.y.tone == .low && v.right == "avapathāḥ"
def ScatterSpec (v : Verse) :=
  Context v ∧ v.yajus = true ∧ v.c.y.tone = .low ∧ v.right = "avapathāḥ" ∧ preserve v.c

-- coverage: 6.1.121 | exactScatter | Preserve the Yajus contact before avapathāḥ with anudātta initial a, without needing a velar or dh.
-- reading: 6.1.121 | exactScatter | Kāśikā carrying the accent test from 120 and distinguishing the accented verb. | Resolved verb form, register, word edge and actual vowel including accent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactScatter : RuleExact "6.1.121" (keepIf scatter) ScatterSpec := by
  refine ⟨?_,⟨{agniLow with right := "avapathāḥ",afterA := some .v},by decide⟩,
    ⟨{uro with right := "avapathāḥ",afterA := some .v},by decide⟩⟩
  intro v
  simp [keep_iff,scatter,ScatterSpec,and_assoc]



/-!
## Go

The local optional grant at 122 precedes the separate avaṅ prescriptions.
A released pair permits further processing, not a determination of its
final sandhi. Thus this test does not resolve restricted usage such as
gavākṣa at 123. We certify the unconditional Indra clause separately.
For 124 only the last sound of go is replaced (1.1.53), by ava with
initial acute before any compound reaccentuation. The result still
contains the following i before guṇa produces gavendra.
-/
def go (v : Verse) := v.left == "go" && v.c.x.value == some (.p .o)
def Go (v : Verse) := v.left = "go" ∧ v.c.x.value = some (.p .o)

def choice (v : Verse) :=
  test v.c (env v && go v) [.protect v.c.x v.c.y,.release v.c.x v.c.y]

def ChoiceSpec (v : Verse) :=
  Context v ∧ Go v ∧ (release v.c ∨ preserve v.c)

private def goA : Verse := {c := hold (lit .o) (lit .a),left := "go"}

-- coverage: 6.1.122 | exactGo | Allow either protecting or releasing final go before short a independently of register and metre.
-- reading: 6.1.122 | exactGo | Kāśikā sarvatra under the inherited word-edge condition, as a local option before restricted avaṅ. | Identity of go at the pada edge, sound pair, saṃhitā and the proposed decision. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactGo : RuleExact "6.1.122" choice ChoiceSpec := by
  refine ⟨?_,⟨goA,by decide⟩,⟨{goA with padaEnd := false},by decide⟩⟩
  intro v
  simp [choice,ChoiceSpec,test_iff,env,go,Context,Go,en_iff,at_iff,release,preserve,and_assoc,or_comm]

def ava : List Letter := [{lit .a with tone := .high},lit .v,{lit .a with tone := .low}]

def indra (v : Verse) :=
  test v.c (v.padaEnd && go v && v.right == "indra" && v.c.y.value == some (.p .i))
    [.replace (ava ++ [v.c.y])]

def IndraSpec (v : Verse) :=
  v.c.connected = true ∧ v.padaEnd = true ∧ Go v ∧
  v.right = "indra" ∧ v.c.y.value = some (.p .i) ∧
  v.c.out = .replace [{value := some (.p .a),tone := .high},lit .v,
    {value := some (.p .a),tone := .low},v.c.y]

private def gavendra : Verse :=
  {left := "go",right := "indra",c := {x := lit .o,y := lit .i,out := .replace (ava ++ [lit .i])}}

-- coverage: 6.1.124 | exactIndra | Require initial-accented ava replacing final o of go immediately before Indra, retaining the right vowel.
-- reading: 6.1.124 | exactIndra | Kāśikā obligatory reading with nityam at 124, also carried to 125. The pinned 124 lacks the word nityam. | Word boundary, both lexical identities and contact phonemes before later guṇa and accent rules. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactIndra : RuleExact "6.1.124" indra IndraSpec := by
  refine ⟨?_,⟨gavendra,by decide⟩,⟨{gavendra with right := "iṣṭa"},by decide⟩⟩
  intro v
  simp [indra,IndraSpec,go,Go,test_iff,ava,lit,and_assoc]


/-!
## Short u from ru and in the two singular endings

At 113 and 114 the focus is the pronounced r with its following
neighbor. The preceding a is separately represented. The provenance
tag records whether the r is the one from ru, even though its marker
is no longer pronounced. The output u at this segmental step has no
new tone assignment. Guṇa and pūrvarūpa are further operations.

At 112 the history is the actual material before yaṇ, ending in the
sequence modified by that operation. The left y is its result, before
later independent consonant changes. Compare the long ī examples in
the Kāśikā. We substitute for the right vowel alone.
-/
inductive Origin where | ru | lexical | other
  deriving DecidableEq

structure RSite where
  before : Letter
  c : Contact
  origin : Origin

def fromRu (q : RSite) := atShort q.before && q.origin == .ru && q.c.x.value == some (.p .r)
def substitute (b : Letter → Bool) (q : RSite) :=
  test q.c (fromRu q && b q.c.y) [.replace [lit .u,q.c.y]]

def RuSpec (q : RSite) :=
  q.c.connected = true ∧ ShortA q.before ∧ q.origin = .ru ∧
  q.c.x.value = some (.p .r) ∧ q.c.out = .replace [lit .u,q.c.y]

theorem sub_iff (b : Letter → Bool) (q : RSite) :
    substitute b q = true ↔ RuSpec q ∧ b q.c.y = true := by
  simp [substitute,RuSpec,test_iff,fromRu,at_iff,and_assoc,and_left_comm,and_comm]

private def ru (y : Letter) : RSite :=
  ⟨lit .a,{x := lit .r,y,out := .replace [lit .u,y]},.ru⟩

def RuA (q : RSite) := RuSpec q ∧ ShortA q.c.y

-- coverage: 6.1.113 | exactRuA | Replace r from ru by u between two short non-pluta a vowels and keep the following vowel.
-- reading: 6.1.113 | exactRuA | Kāśikā requiring ru provenance, short quantity and both apluta restrictions. | Origin of the middle r, three adjacent sounds and saṃhitā before subsequent grade changes. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactRuA : RuleExact "6.1.113" (substitute atShort) RuA := by
  refine ⟨?_,⟨ru (lit .a),by decide⟩,⟨ru (third (lit .a)),by decide⟩⟩
  intro q
  rw [sub_iff,at_iff]
  rfl

def hash (x : Letter) := (base x).any (decode .h 10).contains

def Hash (x : Letter) :=
  ∃ p, x.value = some p ∧ p.radical ∈
    [Sound.h,.y,.v,.r,.l,.«ñ»,.m,.«ṅ»,.«ṇ»,.n,.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d]

def RuHash (q : RSite) := RuSpec q ∧ Hash q.c.y

theorem hash_iff (x : Letter) : hash x = true ↔ Hash x := by
  have h : decode .h 10 =
      [.h,.y,.v,.r,.l,.«ñ»,.m,.«ṅ»,.«ṇ»,.n,.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d] := by decide
  cases v : x.value <;> simp [hash,base,Hash,h,v]

-- coverage: 6.1.114 | exactRuHash | Replace r from ru after short non-pluta a by u before each of the twenty haś consonants.
-- reading: 6.1.114 | exactRuHash | Kāśikā haś in place of the right a condition only, with ru and the preceding quantity retained. | Origin of r, saṃhitā and three sounds. The executable extracts haś from the Śivasūtras. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactRuHash : RuleExact "6.1.114" (substitute hash) RuHash := by
  refine ⟨?_,⟨ru (lit .h),by decide⟩,⟨{ru (lit .h) with origin := .lexical},by decide⟩⟩
  intro q
  rw [sub_iff,hash_iff]
  rfl

inductive Sup where | ngasi | ngas | su | other
  deriving DecidableEq

structure Yan where
  c : Contact
  before : List Phone
  ending : Sup
  throughYan : Bool

def fromKhi (q : Yan) :=
  q.throughYan && q.c.x.value == some (.p .y) &&
  [[Phone.p .kh,.p .i],[.p .kh,.ii],[.p .t,.p .i],[.p .t,.ii]].any
    (fun xs => xs.isSuffixOf q.before)

def afterYan (q : Yan) :=
  test q.c (fromKhi q && [Sup.ngasi,.ngas].contains q.ending && atShort q.c.y)
    [.replace [q.c.x,{q.c.y with value := some (.p .u)}]]

def YanSpec (q : Yan) :=
  q.c.connected = true ∧ q.throughYan = true ∧ q.c.x.value = some (.p .y) ∧
  (∃ pre z i, (z = Sound.kh ∨ z = .t) ∧ (i = Phone.p .i ∨ i = .ii) ∧
     pre ++ [.p z,i] = q.before) ∧
  (q.ending = .ngasi ∨ q.ending = .ngas) ∧ ShortA q.c.y ∧
  q.c.out = .replace [q.c.x,{q.c.y with value := some (.p .u)}]

private def sakhi : Yan :=
  ⟨{x := lit .y,y := lit .a,out := .replace [lit .y,lit .u]},
    [.p .s,.p .a,.p .kh,.p .i],.ngas,true⟩

private theorem suffixes (xs : List Phone) :
    ([[Phone.p .kh,.p .i],[.p .kh,.ii],[.p .t,.p .i],[.p .t,.ii]].any
      (fun tail => tail.isSuffixOf xs)) = true ↔
    ∃ pre z i, (z = Sound.kh ∨ z = .t) ∧ (i = Phone.p .i ∨ i = .ii) ∧
      pre ++ [.p z,i] = xs := by
  simp [List.IsSuffix,or_and_right,exists_or,or_assoc]

-- coverage: 6.1.112 | exactYan | Replace only the short a of ṅasi or ṅas with u after yaṇ from terminal khi, khī, ti or tī.
-- reading: 6.1.112 | exactYan | Kāśikā taking khy and ty as transformed citations and including the two long ī sources. | Complete stem immediately before yaṇ, actual history and contact, suffix identity and saṃhitā. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactYan : RuleExact "6.1.112" afterYan YanSpec := by
  refine ⟨?_,⟨sakhi,by decide⟩,⟨{sakhi with throughYan := false},by decide⟩⟩
  intro q
  simp only [afterYan,test_iff,fromKhi,Bool.and_eq_true,beq_iff_eq,suffixes,at_iff,
    List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,YanSpec,and_assoc]


/-!
## Śākalya in the presence of earlier protection

The input below is the same actual vowel contact. Shortening is an
option only on a route left open by 125, 129 and the literal 130.
`prior_iff` recovers such a route from the executable guard. We use
the pada-final interpretation of both rules. For 127 the Kāśikā records
the sit and nityasamāsa restrictions. The distinct Vedic supplement
concerning īṣā akṣa etc. grants **bare** hiatus separately and is not a
branch of either shortening. At 128 the Bālamanoramā explicitly permits
compounds, e.g. sapta ṛṣīṇām, and drops the asavarṇa condition.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.127.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.128.htm
* https://www.sanskritam.world/vyakaranam/sutraani/1/1/9?tab=vyakhya
  (the proposal pairing ṛ and ḷ as savarṇa, adopted here).

A release here is permission to proceed with other sandhi, not itself
a rule prescribing yaṇ or guṇa. The shortening branch retains the two
vowels separately. It also applies to an already short first vowel.
-/
def unmarked (s : Site) : Site :=
  {s with c := {s.c with out := .release s.c.x s.c.y}}

def available (s : Site) :=
  !s.pragrhya && (!s.c.x.pluta || quoted s || base s.c.x == some .i)

def Prior (s : Site) :=
  (s.pragrhya = false ∧ s.c.x.pluta = false) ∨
  quotation (unmarked s) = true ∨ cakra (unmarked s) = true

theorem prior_iff (s : Site) (h : AtTrigger s) : available s = true ↔ Prior s := by
  rcases h with ⟨hc,hx,hy,hi⟩
  have e : eligible s = true := by simp [eligible,ac_iff,hx,hy,hi]
  unfold Prior
  have he : eligible (unmarked s) = true := e
  have hq : quoted (unmarked s) = quoted s := rfl
  simp only [quotation,cakra,test_iff,he,hq]
  cases pg : s.pragrhya <;> cases pl : s.c.x.pluta <;>
    simp [unmarked,normal,asOrdinary,available,hc,pg,pl]

structure Sakala where
  s : Site
  padaEnd : Bool := true
  rightMarkers : List Sound := []
  fixedCompound : Bool := false

def shorten (x : Letter) :=
  {x with value := (base x).map Phone.p, pluta := false}

def pairChoices (s : Site) :=
  [Edit.protect (shorten s.c.x) s.c.y,.release s.c.x s.c.y]

def Options (s : Site) :=
  (∃ z : Letter, s.c.out = .protect z s.c.y ∧ z.value = (base s.c.x).map Phone.p ∧
    z.pluta = false ∧ z.nasal = s.c.x.nasal ∧ z.tone = s.c.x.tone) ∨ release s.c

theorem options_iff (s : Site) : s.c.out ∈ pairChoices s ↔ Options s := by
  simp only [pairChoices,List.mem_cons,List.not_mem_nil,or_false,Options,release]
  apply or_congr _ Iff.rfl
  constructor
  · intro h
    exact ⟨_,h,rfl,rfl,rfl,rfl⟩
  · rintro ⟨⟨v,p,n,t⟩,he,hv,hp,hn,ht⟩
    simp only at hv hp hn ht
    rw [he,hv,hp,hn,ht]
    rfl

def route (q : Sakala) (guard : Bool) :=
  test q.s.c (eligible q.s && q.padaEnd && available q.s && guard) (pairChoices q.s)

def OnRoute (q : Sakala) := AtTrigger q.s ∧ q.padaEnd = true ∧ Prior q.s

theorem route_iff (q : Sakala) (b : Bool) :
    route q b = true ↔ OnRoute q ∧ b = true ∧ Options q.s := by
  have h : q.s.c.connected = true ∧ eligible q.s = true ↔ AtTrigger q.s := by
    simp [eligible,AtTrigger,ac_iff,and_assoc]
  simp only [route,test_iff,Bool.and_eq_true,options_iff,OnRoute]
  rw [← and_assoc,← and_assoc,← and_assoc,← and_assoc,h]
  by_cases ht : AtTrigger q.s
  · rw [prior_iff q.s ht]
    simp [and_assoc]
  · simp [ht]

def simple (x : Letter) := (base x).any (decode .a 2).contains
def ik (x : Letter) := (base x).any (decode .i 2).contains

def Same (x y : Letter) :=
  base x = base y ∨
    ((base x = some .«ṛ» ∨ base x = some .«ḷ») ∧
      (base y = some .«ṛ» ∨ base y = some .«ḷ»))

def same (x y : Letter) :=
  let liquids := [some Sound.«ṛ»,some .«ḷ»]
  base x == base y || (liquids.contains (base x) && liquids.contains (base y))

def Ak (x : Letter) :=
  base x = some .a ∨ base x = some .i ∨ base x = some .u ∨
  base x = some .«ṛ» ∨ base x = some .«ḷ»

def Ik (x : Letter) :=
  base x = some .i ∨ base x = some .u ∨
  base x = some .«ṛ» ∨ base x = some .«ḷ»

private theorem simple_iff (x : Letter) : simple x = true ↔ Ak x := by
  have h : decode .a 2 = [.a,.i,.u,.«ṛ»,.«ḷ»] := by decide
  unfold simple Ak
  cases base x <;> simp [h]

private theorem ik_iff (x : Letter) : ik x = true ↔ Ik x := by
  have h : decode .i 2 = [.i,.u,.«ṛ»,.«ḷ»] := by decide
  unfold ik Ik
  cases base x <;> simp [h]

def different (q : Sakala) :=
  route q (ik q.s.c.x && !same q.s.c.x q.s.c.y &&
    !q.rightMarkers.contains .s && !q.fixedCompound)

def DifferentSpec (q : Sakala) :=
  OnRoute q ∧ Ik q.s.c.x ∧ ¬ Same q.s.c.x q.s.c.y ∧
  Sound.s ∉ q.rightMarkers ∧ q.fixedCompound = false ∧ Options q.s

private def kumari : Sakala :=
  {s := {c := {x := longI,y := lit .a,out := .protect (lit .i) (lit .a)}}}

-- coverage: 6.1.127 | exactDifferent | Offer shortened hiatus for final ik before a dissimilar vowel on an open route, excluding sit and obligatory compounds.
-- reading: 6.1.127 | exactDifferent | Kāśikā with sit and nityasamāsa exclusions, pada-final reading and joint ṛ and ḷ class. Prior 125 protection prevails. | Vowel contact and source indices, pragṛhya, iti analysis, pada status, markers and compound type. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactDifferent : RuleExact "6.1.127" different DifferentSpec := by
  refine ⟨?_,⟨kumari,by decide⟩,
    ⟨{kumari with s := {kumari.s with pragrhya := true}},by decide⟩⟩
  intro q
  have hs : (same q.s.c.x q.s.c.y = true) ↔ Same q.s.c.x q.s.c.y := by
    simp [same,Same]
  simp only [different,DifferentSpec,route_iff,Bool.and_eq_true,ik_iff,Bool.not_eq_true',
    ← Bool.not_eq_true,hs,List.contains_iff_mem,and_assoc]

/- The [Laghuśabdenduśekhara](https://sa.wikisource.org/wiki/लघुशब्देन्दुशेखरः)
on the pairing of ṛ and ḷ applies ṛty akaḥ to ā plus ḷvarṇa.
The t of ṛti fixes short duration even under this savarṇa extension.
This local grant is prior to resolving the separate preverb plus root
vṛddhi exception of [6.1.91](https://sanskritvidya.com/panini/6/1/91). -/
def beforeR (q : Sakala) :=
  route q (simple q.s.c.x &&
    [some (Phone.p .«ṛ»),some (.p .«ḷ»)].contains q.s.c.y.value && !q.s.c.y.pluta)

def BeforeRSpec (q : Sakala) :=
  OnRoute q ∧ Ak q.s.c.x ∧ (q.s.c.y.value = some (.p .«ṛ») ∨ q.s.c.y.value = some (.p .«ḷ»)) ∧
  q.s.c.y.pluta = false ∧ Options q.s

-- coverage: 6.1.128 | exactBeforeR | Offer shortened hiatus for final ak before short ṛ or ḷ even with homogeneous vowels and in compounds, before resolving 6.1.91.
-- reading: 6.1.128 | exactBeforeR | Kāśikā including a and homogeneous contacts, Bālamanoramā on compounds, Laghuśabdenduśekhara including short ḷ. | Same protected-contact analysis as 127 and the actual right quantity. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.128.htm
theorem exactBeforeR : RuleExact "6.1.128" beforeR BeforeRSpec := by
  let q : Sakala := {s := {c := hold (lit .«ṛ») (lit .«ṛ»)},fixedCompound := true}
  refine ⟨?_,⟨q,by decide⟩,⟨{q with padaEnd := false},by decide⟩⟩
  intro z
  simp [beforeR,BeforeRSpec,route_iff,simple_iff,and_assoc]

private def liquidTest (y : Letter) : Sakala :=
  {s := {c := {x := longA,y,out := .protect (lit .a) y}}}

theorem shortLiquid :
    beforeR (liquidTest (lit .«ḷ»)) = true ∧
    beforeR (liquidTest (third (lit .«ḷ»))) = false ∧
    beforeR (liquidTest {value := some .rr}) = false := by decide

theorem protected_blocks (q : Sakala) (hp : q.s.pragrhya = true) :
    different q = false ∧ beforeR q = false := by
  simp [different,beforeR,route,test,available,hp]



/-!
## Nominal replacements

In 131 the nominal constituent at the very end of the pada is identified
by its lexical record. The changed string ends in di-u. The later change
of i to y yielding dyu is a different operation. No new condition on
the following consonant is imposed. The analysis concerns the final
part of a pada regardless of preceding compound members.

In 132 the owner of the number designated by su matters. It can be a
pronoun inside a compound. `host` is just that pronoun's current sound
sequence, including internal additions. A k in some other member thus
does not constitute the exception. The visible exponent of su is s.
-/
structure Div where
  nominal : Bool
  lexical : String
  padaEnd : Bool
  stem : List Phone
  out : List Phone

def divRun (q : Div) :=
  q.nominal && q.lexical == "div" && q.padaEnd &&
    [Phone.p .d,.p .i,.p .v].isSuffixOf q.stem &&
    q.out == q.stem.dropLast ++ [.p .u]

def DivSpec (q : Div) :=
  q.nominal = true ∧ q.lexical = "div" ∧ q.padaEnd = true ∧
  ∃ pre, pre ++ [Phone.p .d,.p .i,.p .v] = q.stem ∧ q.out = pre ++ [Phone.p .d,.p .i,.p .u]

-- coverage: 6.1.131 | exactDiv | Substitute short u just for final v of pada-final nominal div, including in compounds.
-- reading: 6.1.131 | exactDiv | Kāśikā carrying pada, excluding the marked verbal root and selecting short u over ūṭh. | Complete segmented stem, category and identity of the final lexical item and pada status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactDiv : RuleExact "6.1.131" divRun DivSpec := by
  let ex : Div := ⟨true,"div",true,[.p .d,.p .i,.p .v],[.p .d,.p .i,.p .u]⟩
  refine ⟨?_,⟨ex,by decide⟩,⟨{ex with nominal := false},by decide⟩⟩
  intro q
  simp only [divRun,DivSpec,Bool.and_eq_true,beq_iff_eq,List.isSuffixOf_iff_suffix,
    List.IsSuffix,and_assoc]
  have change (pre : List Phone) :
      (pre ++ [Phone.p .d,.p .i,.p .v]).dropLast ++ [.p .u] = pre ++ [Phone.p .d,.p .i,.p .u] := by
    rw [List.dropLast_append_of_ne_nil (by decide),List.append_assoc]
    rfl
  constructor
  · rintro ⟨n,l,p,⟨pre,h⟩,ho⟩
    exact ⟨n,l,p,pre,h,by rw [ho,← h,change]⟩
  · rintro ⟨n,l,p,pre,h,ho⟩
    exact ⟨n,l,p,⟨pre,h⟩,by rw [ho,← h,change]⟩

structure Pronoun where
  c : Contact
  source : String
  host : List Phone
  owner : Nat
  numberOf : Nat
  ending : Sup
  negativeCompound : Bool

def consonant (x : Letter) := (base x).any (decode .h 14).contains

def pronounRun (q : Pronoun) :=
  test q.c (["etad","tad"].contains q.source && !q.host.contains (.p .k) &&
    q.owner == q.numberOf && !q.negativeCompound && q.ending == .su &&
    q.c.x.value == some (.p .s) && consonant q.c.y) [.replace [q.c.y]]

def PronounSpec (q : Pronoun) :=
  q.c.connected = true ∧ (q.source = "etad" ∨ q.source = "tad") ∧
  Phone.p .k ∉ q.host ∧ q.owner = q.numberOf ∧ q.negativeCompound = false ∧
  q.ending = .su ∧ q.c.x.value = some (.p .s) ∧ (∃ p, q.c.y.value = some p) ∧
  ¬ Vowel q.c.y ∧ q.c.out = .replace [q.c.y]

private theorem consonant_iff (x : Letter) :
    consonant x = true ↔ (∃ p, x.value = some p) ∧ ¬ Vowel x := by
  rw [← ac_iff]
  cases v : x.value with
  | none => simp [ac,consonant,base,v]
  | some x0 =>
    simp [ac,consonant,base,v]
    cases x0.radical <;> decide

private def sa : Pronoun :=
  ⟨{x := lit .s,y := lit .d,out := .replace [lit .d]},"tad",[.p .s,.p .a],3,3,.su,false⟩

-- coverage: 6.1.132 | exactPronoun | Delete the s of su before a consonant for etad or tad when it marks their number, excluding k-bearing forms and nañ compounds.
-- reading: 6.1.132 | exactPronoun | Kāśikā with semantic association, including affirmative compounds and testing for k inside the pronoun. | Current pronoun sounds, source and referent indices, compound analysis, ending and contact. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactPronoun : RuleExact "6.1.132" pronounRun PronounSpec := by
  refine ⟨?_,⟨sa,by decide⟩,⟨{sa with host := [.p .s,.p .a,.p .k,.p .a]},by decide⟩⟩
  intro q
  simp [pronounRun,PronounSpec,test_iff,consonant_iff,← Bool.not_eq_true,and_assoc]




/-!
## Suṭ between a preverb and a root

The prefix field identifies the governing preverb. Its surface material
and every intervening unit are retained. The augment is placed just before
the root-initial k, even after aṭ or an abhyāsa (135–136). Its position
is recorded separately, counted from zero, as it belongs to neither
neighbor. The emitted s is prior to any ṣatva or changes to sam.

The following clauses concern distinct uses of kṛ 'do' and kṝ 'scatter'
identified by their actual verb entries. Readings of 137 concern ornament,
not the supplementary extension to e.g. saṃskṛtam annam independently
inferred from 4.2.16 and discussed by the Nyāsa. At 140 harvesting is the
context of scattering. The Nyāsa treats the licensing of ṇamul as a
separate matter. At 142 we adopt the recorded restriction to delight,
livelihood and shelter. Reports of senses can overlap.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.137.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.140.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.142.htm
-/
inductive Verb where | karoti | kirati | other
  deriving DecidableEq

inductive Intervening where
  | augA
  | redup (copy : List Phone)
  | other (phones : List Phone)
  deriving DecidableEq

def Intervening.sounds : Intervening → List Phone
  | .augA => [.p .a]
  | .redup xs | .other xs => xs

inductive Sense where
  | ornament | aggregate | improve | maintain | modify | supplyOmission
  | harvesting | harm | scratching | other
  deriving DecidableEq

inductive Actor where | quadruped | bird | other
  deriving DecidableEq
inductive Purpose where | delight | livelihood | shelter | other
  deriving DecidableEq

structure Sut where
  preverb : Option String
  pre : List Phone
  gap : List Intervening := []
  verb : Verb
  root : List Phone
  senses : List Sense
  actor : Actor := .other
  purpose : Purpose := .other
  connected : Bool := true
  pos : Nat
  out : List Phone

def transparent : Intervening → Bool
  | .augA | .redup _ => true
  | .other _ => false

def beforeK (q : Sut) := q.pre ++ q.gap.flatMap Intervening.sounds

def insertion (q : Sut) :=
  (beforeK q).length == q.pos && beforeK q ++ (.p .s :: q.root) == q.out

def suit (q : Sut) (verb : Verb) (prefixes : List String) (uses : List Sense) :=
  q.connected && q.verb == verb && q.preverb.any prefixes.contains &&
  uses.any q.senses.contains && q.gap.all transparent &&
  q.root.head? == some (.p .k) && insertion q

def Inserts (q : Sut) (v : Verb) :=
  q.connected = true ∧ q.verb = v ∧
  (∀ g ∈ q.gap, g = .augA ∨ ∃ ys, g = .redup ys) ∧
  ∃ tail, q.root = Phone.p .k :: tail ∧
    q.pos = q.pre.length + (q.gap.flatMap Intervening.sounds).length ∧
    q.out = q.pre ++ q.gap.flatMap Intervening.sounds ++ [.p .s,.p .k] ++ tail

private theorem gap_iff (g : Intervening) :
    transparent g = true ↔ g = .augA ∨ ∃ ys, g = .redup ys := by
  cases g <;> simp [transparent]

theorem suit_iff (q : Sut) (v : Verb) (ps : List String) (xs : List Sense) :
    suit q v ps xs = true ↔
    (∃ p ∈ ps, q.preverb = some p) ∧ (∃ m ∈ xs, m ∈ q.senses) ∧ Inserts q v := by
  have p : q.preverb.any ps.contains = true ↔ ∃ i ∈ ps, q.preverb = some i := by
    cases h : q.preverb <;> simp
  have ins : (q.root.head? == some (.p .k)) = true ∧ insertion q = true ↔
      ∃ tail, q.root = Phone.p .k :: tail ∧
        q.pos = q.pre.length + (q.gap.flatMap Intervening.sounds).length ∧
        q.out = q.pre ++ q.gap.flatMap Intervening.sounds ++ [.p .s,.p .k] ++ tail := by
    cases hr : q.root with
    | nil => simp
    | cons first tail =>
      by_cases h : first = .p .k
      · subst first
        simp [insertion,beforeK,hr,List.append_assoc]
        exact and_congr eq_comm eq_comm
      · simp [h,Ne.symm h]
  simp only [suit,Bool.and_eq_true,p,List.any_eq_true,List.contains_iff_mem,
    List.all_eq_true,gap_iff,beq_iff_eq]
  rw [beq_iff_eq] at ins
  rw [Inserts,← ins]
  simp only [and_assoc,and_left_comm,and_comm]

def three := ["sam","pari","upa"]
def Three (q : Sut) :=
  q.preverb = some "sam" ∨ q.preverb = some "pari" ∨ q.preverb = some "upa"

def ornament (q : Sut) := suit q .karoti three [.ornament]
def OrnamentSpec (q : Sut) := Three q ∧ Sense.ornament ∈ q.senses ∧ Inserts q .karoti

private def samskaroti : Sut :=
  {preverb := some "sam",pre := [.p .s,.p .a,.p .m],verb := .karoti,
    root := [.p .k,.p .a,.p .r,.p .o,.p .t,.p .i],senses := [.ornament],pos := 3,
    out := [.p .s,.p .a,.p .m,.p .s,.p .k,.p .a,.p .r,.p .o,.p .t,.p .i]}

-- coverage: 6.1.137 | exactOrnament | Insert independent suṭ before k of karoti in ornamentation with sam, pari or upa, also across aṭ or reduplication.
-- reading: 6.1.137 | exactOrnament | Kāśikā on the ornament clause, before the distinct inferred food extension. | Governing preverb, intervening units, actual root and use, saṃhitā, proposed position and word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactOrnament : RuleExact "6.1.137" ornament OrnamentSpec := by
  refine ⟨?_,⟨samskaroti,by decide⟩,⟨{samskaroti with pos := 2},by decide⟩⟩
  intro q
  simp [ornament,suit_iff,OrnamentSpec,Three,three,or_and_right,exists_or]

def gather (q : Sut) := suit q .karoti three [.aggregate]
def GatherSpec (q : Sut) := Three q ∧ Sense.aggregate ∈ q.senses ∧ Inserts q .karoti

-- coverage: 6.1.138 | exactGather | Insert suṭ before k of karoti with the same three prefixes for collection into an aggregate.
-- reading: 6.1.138 | exactGather | Kāśikā samavāya as samudāya with all of sam, pari and upa carried over. | Lexical identities, sense, intervention history, saṃhitā and complete insertion with position. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactGather : RuleExact "6.1.138" gather GatherSpec := by
  refine ⟨?_,⟨{samskaroti with senses := [.aggregate]},by decide⟩,⟨samskaroti,by decide⟩⟩
  intro q
  simp [gather,suit_iff,GatherSpec,Three,three,or_and_right,exists_or]

def effort (q : Sut) :=
  suit q .karoti ["upa"] [.improve,.maintain,.modify,.supplyOmission]

def EffortSpec (q : Sut) :=
  q.preverb = some "upa" ∧
  (Sense.improve ∈ q.senses ∨ Sense.maintain ∈ q.senses ∨ Sense.modify ∈ q.senses ∨
    Sense.supplyOmission ∈ q.senses) ∧ Inserts q .karoti

private def upa : Sut :=
  {preverb := some "upa",pre := [.p .u,.p .p,.p .a],verb := .karoti,
    root := [.p .k,.p .«ṛ»,.p .t,.p .a,.p .m],senses := [.modify],pos := 3,
    out := [.p .u,.p .p,.p .a,.p .s,.p .k,.p .«ṛ»,.p .t,.p .a,.p .m]}

-- coverage: 6.1.139 | exactEffort | Insert suṭ before k of upa plus karoti for improvement, upkeep, modification or explicitly supplying omitted wording.
-- reading: 6.1.139 | exactEffort | Kāśikā taking both improvement and preserving an existing quality as pratiyatna. | Prefix and verb, intended sense, gap analysis, saṃhitā, proposed whole result and position. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactEffort : RuleExact "6.1.139" effort EffortSpec := by
  refine ⟨?_,⟨upa,by decide⟩,⟨{upa with senses := [.other]},by decide⟩⟩
  intro q
  simp [effort,suit_iff,EffortSpec,or_and_right,exists_or]

def reap (q : Sut) := suit q .kirati ["upa"] [.harvesting]
def ReapSpec (q : Sut) :=
  q.preverb = some "upa" ∧ Sense.harvesting ∈ q.senses ∧ Inserts q .kirati

private def upaskaram : Sut :=
  {upa with
    verb := .kirati,senses := [.harvesting],
    root := [.p .k,.aa,.p .r,.p .a,.p .m],
    out := [.p .u,.p .p,.p .a,.p .s,.p .k,.aa,.p .r,.p .a,.p .m]}

-- coverage: 6.1.140 | exactReap | Insert suṭ in upa plus kirati in the setting of reaping.
-- reading: 6.1.140 | exactReap | Kāśikā and Nyāsa on scattering in a harvesting context, distinct from the separate ṇamul prescription. | Verb, governing prefix, harvesting context, interveners, saṃhitā and proposed insertion. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.140.htm
theorem exactReap : RuleExact "6.1.140" reap ReapSpec := by
  refine ⟨?_,⟨upaskaram,by decide⟩,⟨{upaskaram with senses := [.other]},by decide⟩⟩
  intro q
  simp [reap,suit_iff,ReapSpec]

def harm (q : Sut) := suit q .kirati ["upa","prati"] [.harm]
def HarmSpec (q : Sut) :=
  (q.preverb = some "upa" ∨ q.preverb = some "prati") ∧
    Sense.harm ∈ q.senses ∧ Inserts q .kirati

private def upaskirna : Sut :=
  {upa with
    verb := .kirati,senses := [.harm],root := [.p .k,.ii,.p .r,.p .«ṇ»,.p .a,.p .m],
    out := [.p .u,.p .p,.p .a,.p .s,.p .k,.ii,.p .r,.p .«ṇ»,.p .a,.p .m]}

-- coverage: 6.1.141 | exactHarm | Insert suṭ for injurious scattering with either the newly added prati or inherited upa.
-- reading: 6.1.141 | exactHarm | Kāśikā interpreting ca cumulatively for the kirati branch. | Lexical analysis, harm sense, intervention history, saṃhitā, output segment and position. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactHarm : RuleExact "6.1.141" harm HarmSpec := by
  refine ⟨?_,⟨upaskirna,by decide⟩,⟨upaskaram,by decide⟩⟩
  intro q
  simp [harm,suit_iff,HarmSpec,or_and_right,exists_or]

def scratch (q : Sut) :=
  suit q .kirati ["apa"] [.scratching] &&
  [Actor.quadruped,.bird].contains q.actor &&
  [Purpose.delight,.livelihood,.shelter].contains q.purpose

def ScratchSpec (q : Sut) :=
  q.preverb = some "apa" ∧ Sense.scratching ∈ q.senses ∧ Inserts q .kirati ∧
  (q.actor = .quadruped ∨ q.actor = .bird) ∧
  (q.purpose = .delight ∨ q.purpose = .livelihood ∨ q.purpose = .shelter)

private def rooster : Sut :=
  {preverb := some "apa",pre := [.p .a,.p .p,.p .a],verb := .kirati,
    root := [.p .k,.p .i,.p .r,.p .a,.p .t,.p .e],senses := [.scratching],pos := 3,
    out := [.p .a,.p .p,.p .a,.p .s,.p .k,.p .i,.p .r,.p .a,.p .t,.p .e],
    actor := .bird,purpose := .livelihood}

-- coverage: 6.1.142 | exactScratch | Insert suṭ for apa plus kirati in scratching by a quadruped or bird for delight, subsistence or shelter.
-- reading: 6.1.142 | exactScratch | Kāśikā including the recorded harṣa, jīvikā and kulāyakaraṇa restriction. | Verb, prefix, agent, activity and purpose, intervening elements, saṃhitā and candidate edit. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactScratch : RuleExact "6.1.142" scratch ScratchSpec := by
  refine ⟨?_,⟨rooster,by decide⟩,⟨{rooster with purpose := .other},by decide⟩⟩
  intro q
  simp [scratch,suit_iff,ScratchSpec,and_assoc]


end Panini.Certified.Hiatus
