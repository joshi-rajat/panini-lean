import Panini.RuleExact
import Panini.Batch.B152

/-!
# Aṅga changes, optional outcomes and suffix history in 6.4

Our readings use the Kāśikā in the Puṣpā edition,
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/ .
References follow the words of the rules in the pinned pāṭha.

A query tests one prescription on its input aṅga. The caller identifies
the grammatical unit and resolves the visible material as of that step.
This includes the shared-condition opacity of 6.4.22. Each operation
delivers its full local output. Later sandhi, grading, doubling and
inflection are separate unless explicitly included. Where a prescription
has exceptions we check the general grant first and the modifying
prescriptions separately, unless the individual reading states otherwise.
A prohibition tests the preserved form where the displaced rule would
act. Failure of a test asserts silence on this particular ground.

The notation is SLP1, preserving n before palatalization and anusvāra.
A lexical name denotes its entry, distinguishing homonyms and derived
stems. An external preverb is outside the tested root. A suffix analysis
includes its identity, effective markers (also transferred or inhibited
markers), current sound sequence after any augment visible here, and
morphological class. The presence of iṭ is separate from a lexical i.
-/

namespace Panini.Certified.StemChanges
open Batch
abbrev Text := List Char

inductive Tag where
  | sap | ghan | ktva | cin | ang | hi | kvip | lyap | ktic | vit | vanip
  | san | syan | yak | kta | ktavatu | trc | amPerfect | anta | alu | ayya
  | itnu | isnu | yat | ling | am | sas | itEnding | other
  deriving DecidableEq

structure Affix where
  tag : Tag
  sounds : Text
  marks : Text := []
  secondary : Bool := false
  it : Bool := false

def Affix.kn (a : Affix) := a.marks.any (fun m => m == 'k' || m == 'N')
def Marked (a : Affix) := 'k' ∈ a.marks ∨ 'N' ∈ a.marks
theorem kn_iff (a : Affix) : a.kn ↔ Marked a := by
  simp [Affix.kn, Marked, List.any_eq_true, and_or_left, exists_or]

def vowels := "aAiIuUfFxeEoO".toList
def stops := "kKgGcCjJwWqQtTdDpPbB".toList
def nasals := "NYRnm".toList
def Jhal (c : Char) := c ∈ stops ∨ c ∈ ['S','z','s','h']
def Hal (c : Char) := Jhal c ∨ c ∈ nasals ∨ c ∈ ['y','l','r','v']

private theorem jhal_iff (c : Char) : B152.jhal c ↔ Jhal c := by
  change (stops ++ ['S','z','s','h']).contains c ↔ _
  simp [Jhal]

private theorem hal_iff (c : Char) : B152.hal c ↔ Hal c := by
  change (B152.jhal c || (nasals ++ ['y','l','r','v']).contains c) ↔ _
  simp [Hal, jhal_iff]

private def onset (p : Char → Bool) (a : Affix) := a.sounds.head?.any p
def Begins (p : Char → Prop) (a : Affix) := ∃ c cs, a.sounds = c :: cs ∧ p c

private theorem onset_iff {b : Char → Bool} {p : Char → Prop}
    (h : ∀ c, b c = true ↔ p c) (a : Affix) : onset b a ↔ Begins p a := by
  cases e : a.sounds <;> simp [onset,Begins,e,h]

def kta : Affix := {tag := .kta,sounds := ['t','a'],marks := ['k'],secondary := true}
def ktva : Affix := {kta with tag := .ktva,sounds := "tvA".toList}
def lyap : Affix := {kta with tag := .lyap,sounds := ['y','a']}
def ghan : Affix := {tag := .ghan,sounds := ['a'],marks := ['Y'],secondary := true}
def sap : Affix := {tag := .sap,sounds := ['a'],marks := ['S','p']}

/-! ## Penultimate and post-infix n

Under 23 śna denotes śnam alone. In 24 the root marker i is
distinguished from any following suffix marker. We test the base rule
before the separately reported upasaṃkhyānas for laṅg, kamp and rañj.
For 30 and 32 see also the Nyāsa on the original dental n of añc
and the position of num under 7.1.60.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.30.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.32.htm
-/

structure NaBoundary where
  left : Text
  origin : B152.NaSource
  right : Text
  out : Text

def joinNa (x : NaBoundary) :=
  let old := x.left ++ ['n','a'] ++ x.right
  let new := B152.joinNa x.origin x.left x.right
  old != new && x.out == new

def PostInfix (x : NaBoundary) := x.origin = .snam ∧
  ∃ rest, x.right = 'n' :: rest ∧ x.out = x.left ++ 'n' :: 'a' :: rest

-- coverage: 6.4.23 | exactInfix | Delete n immediately after śnam, preserving the inserted na and the rest of the stem.
-- reading: 6.4.23 | exactInfix | Kāśikā takes śna as the particular class infix, excluding coincident na. | Infix boundary, identity of na, surrounding sounds and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactInfix : RuleExact "6.4.23" joinNa PostInfix := by
  refine ⟨?_,⟨⟨['a'],.snam,['n','j'],"anaj".toList⟩,by decide⟩,
    ⟨⟨['a'],.lexical,['n','j'],"anaj".toList⟩,by decide⟩⟩
  rintro ⟨l,k,r,o⟩
  cases k with
  | lexical => cases r <;> simp [joinNa,B152.joinNa,PostInfix]
  | snam =>
    cases r with
    | nil => simp [joinNa,B152.joinNa,PostInfix]
    | cons c xs =>
      by_cases h : c = 'n'
      · have ne : 'n' :: xs ≠ xs := by
          intro he
          have := congrArg List.length he
          simp at this
        simp [joinNa,B152.joinNa,PostInfix,h,ne]
      · simp [joinNa,B152.joinNa,PostInfix,h]

local instance : LawfulBEq B152.Sense where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | contradiction
  rfl := by intro a; cases a <;> rfl

private theorem ghan_iff (s : B152.Suffix) : (s == .ghan) = true ↔ s = .ghan := by
  cases s <;> constructor <;> intro h <;> first | rfl | contradiction
private theorem man_iff (s : B152.Suffix) : (s == .man) = true ↔ s = .man := by
  cases s <;> constructor <;> intro h <;> first | rfl | contradiction

structure Middle where
  left : Text
  penult : Char
  last : Char
  following : Affix
  idit : Bool := false
  sense : B152.Sense := .ordinary
  out : Text

def Middle.old (x : Middle) := x.left ++ [x.penult,x.last]

def Middle.applicable (x : Middle) := !x.idit && x.following.kn
def General (x : Middle) := x.idit = false ∧ Marked x.following

private theorem applicable_iff (x : Middle) : x.applicable ↔ General x := by
  simp [Middle.applicable,General,kn_iff]

def edit (gate : Middle → Bool) (op : B152.Choice) (x : Middle) :=
  gate x && x.penult == 'n' && B152.hal x.last &&
    (B152.editN x.old op).contains x.out

def Loss (x : Middle) := x.out = x.left ++ [x.last]
def Retain (x : Middle) := x.out = x.left ++ ['n',x.last]

def Outcome (x : Middle) : B152.Choice → Prop
  | .drop => Loss x
  | .keep => Retain x
  | .both => Loss x ∨ Retain x

private theorem edit_iff (f : Middle → Bool) (op : B152.Choice) (x : Middle) :
    edit f op x ↔ f x ∧ x.penult = 'n' ∧ Hal x.last ∧ Outcome x op := by
  by_cases h : x.penult = 'n'
  · by_cases k : B152.hal x.last = true
    · have hc := (hal_iff _).mp k
      cases op <;> simp [edit,h,k,Middle.old,B152.editN_local _ _ _ k,hc,
        Outcome,B152.Choice.outputs,Loss,Retain]
    · have hc := mt (hal_iff x.last).mpr k
      simp [edit,k,hc]
  · simp [edit,h]

def RegularN (x : Middle) :=
  General x ∧ x.penult = 'n' ∧ Hal x.last ∧ Loss x

private def fallN : Middle :=
  {left := "sra".toList,penult := 'n',last := 's',following := kta,out := "sras".toList}

-- coverage: 6.4.24 | exactRegularN | Delete the penultimate n of any consonant-final anidit aṅga before a kit or ṅit suffix.
-- reading: 6.4.24 | exactRegularN | Kāśikā general operation before supplements, lexical exceptions and prohibitions. | Entire stem divided at its last two sounds, root marker history, suffix markers and proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactRegularN : RuleExact "6.4.24" (edit Middle.applicable .drop) RegularN := by
  refine ⟨?_,⟨fallN,by decide⟩,⟨{fallN with idit := true},by decide⟩⟩
  intro x
  simp only [RegularN,edit_iff,applicable_iff,Outcome]

private def parts (x : Middle) := (x.left,x.last)
def At (x : Middle) (l : String) (c : Char) := x.left = l.toList ∧ x.last = c

def threeSap (x : Middle) :=
  x.following.tag == .sap &&
  [("da".toList,'S'),("sa".toList,'j'),("sva".toList,'j')].contains (parts x)

def ThreeSap (x : Middle) :=
  x.following.tag = .sap ∧ (At x "da" 'S' ∨ At x "sa" 'j' ∨ At x "sva" 'j') ∧
  x.penult = 'n' ∧ Hal x.last ∧ Loss x

private def paint : Middle :=
  {left := "ra".toList,penult := 'n',last := 'j',following := sap,out := "raj".toList}

-- coverage: 6.4.25 | exactThree | Delete n in daṃś, sañj and svañj before śap.
-- reading: 6.4.25 | exactThree | Kāśikā extends deletion to the named roots under śap without requiring a kit or ṅit suffix. | Root spelling with underlying n, suffix identity and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactThree : RuleExact "6.4.25" (edit threeSap .drop) ThreeSap := by
  refine ⟨?_,⟨{paint with left := "sa".toList,out := "saj".toList},by decide⟩,
    ⟨paint,by decide⟩⟩
  intro x
  simp [ThreeSap,edit_iff,threeSap,parts,At,Outcome,and_assoc]

def colorSap (x : Middle) :=
  x.following.tag == .sap && parts x == ("ra".toList,'j')

def ColorSap (x : Middle) :=
  x.following.tag = .sap ∧ At x "ra" 'j' ∧ x.penult = 'n' ∧ Hal x.last ∧ Loss x

-- coverage: 6.4.26 | exactColor | Extend śap-conditioned n deletion to rañj.
-- reading: 6.4.26 | exactColor | Kāśikā separates this root for continuation in 27. | Root spelling, suffix identity and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactColor : RuleExact "6.4.26" (edit colorSap .drop) ColorSap := by
  refine ⟨?_,⟨paint,by decide⟩,⟨{paint with following := ghan},by decide⟩⟩
  intro x
  simp [ColorSap,edit_iff,colorSap,parts,At,Outcome,and_assoc]

def colorGhan (x : Middle) :=
  x.following.tag == .ghan && parts x == ("ra".toList,'j') &&
    [B152.Sense.action,.instrument].contains x.sense

def ColorGhan (x : Middle) :=
  x.following.tag = .ghan ∧ At x "ra" 'j' ∧
    (x.sense = .action ∨ x.sense = .instrument) ∧ x.penult = 'n' ∧ Hal x.last ∧ Loss x

-- coverage: 6.4.27 | exactGhan | Drop n of rañj before ghañ denoting the act or the instrument.
-- reading: 6.4.27 | exactGhan | Kāśikā contrasts the locus reading of raṅga. Subsequent grading is separate. | Root, suffix identity, denotation of the affix and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactGhan : RuleExact "6.4.27" (edit colorGhan .drop) ColorGhan := by
  refine ⟨?_,⟨{paint with following := ghan,sense := .instrument},by decide⟩,
    ⟨{paint with following := ghan,sense := .location},by decide⟩⟩
  intro x
  simp [ColorGhan,edit_iff,colorGhan,parts,At,Outcome,and_assoc]

/-- 28–29 are fixed nominal formations. The result here includes
the exponent and the joining of any prescribed preceding member.
A larger compound such as go-syada supplies an external member. -/
structure Fixed where
  prior : String
  root : String
  suffix : B152.Suffix
  sense : B152.Sense
  result : String

def swiftness (x : Fixed) :=
  x.prior == "" && x.root == "syand" && x.suffix == .ghan && x.sense == .speed &&
  (B152.irregularNoun x.prior x.root x.suffix x.sense).contains x.result

def Swiftness (x : Fixed) :=
  x.prior = "" ∧ x.root = "syand" ∧ x.suffix = .ghan ∧ x.sense = .speed ∧ x.result = "syada"

-- coverage: 6.4.28 | exactSpeed | Produce syada by n loss without vṛddhi in the speed use of ghañ.
-- reading: 6.4.28 | exactSpeed | Kāśikā fixed stem, excluding the flow of liquids as such. | The inner formation, lexical root, ghañ meaning and proposed uninflected noun. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactSpeed : RuleExact "6.4.28" swiftness Swiftness := by
  refine ⟨?_,⟨⟨"","syand",.ghan,.speed,"syada"⟩,by decide⟩,
    ⟨⟨"","syand",.ghan,.speed,"syAda"⟩,by decide⟩⟩
  intro x
  have witness : B152.irregularNoun "" "syand" .ghan .speed = ["syada"] := by decide
  simp only [swiftness,Swiftness,Bool.and_eq_true,beq_iff_eq,ghan_iff,and_assoc]
  apply and_congr_right; intro p
  apply and_congr_right; intro r
  apply and_congr_right; intro f
  apply and_congr_right; intro s
  simp [p,r,f,s,witness]

def special (x : Fixed) :=
  B152.listed x.prior x.root x.suffix &&
    (B152.irregularNoun x.prior x.root x.suffix).contains x.result

def Special (x : Fixed) :=
  (x.prior = "ava" ∧ x.root = "und" ∧ x.suffix = .ghan ∧ x.result = "avoda") ∨
  (x.prior = "" ∧ x.root = "inD" ∧ x.suffix = .ghan ∧ x.result = "eDa") ∨
  (x.prior = "" ∧ x.root = "und" ∧ x.suffix = .man ∧ x.result = "odma") ∨
  (x.prior = "pra" ∧ x.root = "SranT" ∧ x.suffix = .ghan ∧ x.result = "praSraTa") ∨
  (x.prior = "hima" ∧ x.root = "SranT" ∧ x.suffix = .ghan ∧ x.result = "himaSraTa")

-- coverage: 6.4.29 | exactFive | Build avoda, edha, odma, praśratha and himaśratha with the specified grading and n loss.
-- reading: 6.4.29 | exactFive | Kāśikā and Nyāsa distinguishing Uṇādi man from ghañ and respecting each preceding member. | Root, immediate preceding member if any, affix and resulting uninflected stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactFive : RuleExact "6.4.29" special Special := by
  refine ⟨?_,⟨⟨"","und",.man,.ordinary,"odma"⟩,by decide⟩,
    ⟨⟨"","und",.ghan,.ordinary,"odma"⟩,by decide⟩⟩
  intro x
  simp only [special,B152.listed,Special,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,ghan_iff,man_iff,or_assoc]
  constructor
  · rintro ⟨(⟨t,(⟨p,r⟩|⟨p,r⟩|⟨(p|p),r⟩)⟩|⟨⟨t,p⟩,r⟩),h⟩ <;>
      rw [p,r,t] at h ⊢ <;> simp [List.contains_iff_mem] at h ⊢ <;>
      exact List.mem_singleton.mp h
  · rintro (⟨p,r,t,o⟩|⟨p,r,t,o⟩|⟨p,r,t,o⟩|⟨p,r,t,o⟩|⟨p,r,t,o⟩) <;>
      rw [p,r,t,o] <;> decide

def worship (x : Middle) :=
  x.applicable && parts x == (['a'],'c') && x.sense == .worship

def Worship (x : Middle) :=
  General x ∧ At x "a" 'c' ∧ x.sense = .worship ∧ x.penult = 'n' ∧ Hal x.last ∧ Retain x

private def honor : Middle :=
  {left := ['a'],penult := 'n',last := 'c',following := {kta with it := true,sounds := "ita".toList},
   sense := .worship,out := "anc".toList}

-- coverage: 6.4.30 | exactHonor | Preserve the n of añc in reverence where 24 would delete it.
-- reading: 6.4.30 | exactHonor | Kāśikā with Nyāsa on the displaced kit or ṅit operation, independently of the insertion of iṭ. | Root, intended meaning, marker history and unchanged stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactHonor : RuleExact "6.4.30" (edit worship .keep) Worship := by
  refine ⟨?_,⟨honor,by decide⟩,⟨{honor with sense := .ordinary},by decide⟩⟩
  intro x
  simp [Worship,edit_iff,worship,applicable_iff,parts,At,Outcome,and_assoc]

def gerund (x : Middle) := x.following.tag == .ktva && x.applicable

def Gerund (x : Middle) := x.following.tag = .ktva ∧ General x

def twoGerunds (x : Middle) :=
  gerund x && [("ska".toList,'d'),("sya".toList,'d')].contains (parts x)

def TwoGerunds (x : Middle) :=
  Gerund x ∧ (At x "ska" 'd' ∨ At x "sya" 'd') ∧
    x.penult = 'n' ∧ Hal x.last ∧ Retain x

private def flow : Middle :=
  {left := "sya".toList,penult := 'n',last := 'd',following := ktva,out := "syand".toList}

-- coverage: 6.4.31 | exactGerunds | Block active n loss in skand and syand before ktvā.
-- reading: 6.4.31 | exactGerunds | Kāśikā distinguishes seṭ ktvā whose kit property 1.2.18 has already removed. | Root, suffix identity and effective markers, proposed stem before further consonant changes. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactGerunds : RuleExact "6.4.31" (edit twoGerunds .keep) TwoGerunds := by
  refine ⟨?_,⟨flow,by decide⟩,⟨{flow with following := kta},by decide⟩⟩
  intro x
  simp [TwoGerunds,Gerund,edit_iff,twoGerunds,gerund,applicable_iff,parts,At,Outcome,and_assoc]

def optionalGerund (x : Middle) := gerund x && (x.last == 'j' || parts x == ("na".toList,'S'))

def OptionalGerund (x : Middle) :=
  Gerund x ∧ (x.last = 'j' ∨ At x "na" 'S') ∧ x.penult = 'n' ∧ Hal x.last ∧
  (Retain x ∨ Loss x)

-- coverage: 6.4.32 | exactOptionalGerund | Allow either retention or deletion of penultimate n before ktvā for j-final forms and naś.
-- reading: 6.4.32 | exactOptionalGerund | Kāśikā and Nyāsa with num of naś visible and the general deletion otherwise applicable. | Unbounded aṅga with underlying nasal, suffix identity and effective markers, whole proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactOptionalGerund : RuleExact "6.4.32" (edit optionalGerund .both) OptionalGerund := by
  refine ⟨?_,⟨{paint with following := ktva,out := "ranj".toList},by decide⟩,
    ⟨{flow with out := "syad".toList},by decide⟩⟩
  intro x
  simp [OptionalGerund,Gerund,edit_iff,optionalGerund,gerund,applicable_iff,parts,At,Outcome,
    and_assoc,or_comm]

def breakCin (x : Middle) := x.following.tag == .cin && parts x == ("Ba".toList,'j')

def BreakCin (x : Middle) :=
  x.following.tag = .cin ∧ At x "Ba" 'j' ∧ x.penult = 'n' ∧ Hal x.last ∧
    (Loss x ∨ Retain x)

-- coverage: 6.4.33 | exactBreak | Before ciṇ allow bhañj with or without its n.
-- reading: 6.4.33 | exactBreak | Kāśikā grants optional loss even though ciṇ does not trigger the ordinary deletion. | Current root, affix identity and stem result before grading. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactBreak : RuleExact "6.4.33" (edit breakCin .both) BreakCin := by
  let b := {paint with left := "Ba".toList,following := {tag := .cin,sounds := ['i']},out := "Baj".toList}
  refine ⟨?_,⟨b,by rfl⟩,⟨paint,by decide⟩⟩
  intro x
  simp [BreakCin,edit_iff,breakCin,parts,At,Outcome,and_assoc]

/-! ## Two whole-root instructions and a penultimate change

The two śās entries are separated in 34. The kvip extension is the
one reported in Kāśikā for both verbs. The hi of 35 need not be ṅit,
including Vedic pit. The lexical han of 36 excludes the yaṅ-luk stem
discussed in Nyāsa at the end of 35.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.34.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.35.htm
-/

inductive Verb where
  | instruct | wish | han | hanIntensive | elsewhere
  deriving DecidableEq

structure Command where
  verb : Verb
  following : Affix
  out : Text

def shift (x : Command) :=
  let a := x.following
  let inContext := if a.tag == .kvip then [Verb.instruct,.wish].contains x.verb
    else x.verb == .instruct && (a.tag == .ang || (a.kn && onset B152.hal a))
  inContext && x.out == ("SAs".toList.set 1 'i')

def Shift (x : Command) :=
  ((x.following.tag = .kvip ∧ (x.verb = .instruct ∨ x.verb = .wish)) ∨
    (x.following.tag ≠ .kvip ∧ x.verb = .instruct ∧
      (x.following.tag = .ang ∨ (Marked x.following ∧ Begins Hal x.following)))) ∧
  x.out = ['S','i','s']

-- coverage: 6.4.34 | exactShift | Replace ā of śās by short i before aṅ or consonant-initial kit or ṅit, with the kvip extensions.
-- reading: 6.4.34 | exactShift | Kāśikā includes both entries before kvip but only the instructional root in the general grant, before the separate hi replacement. | Lexical root, following affix and its audible onset and effective markers, stem before retroflexion. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactShift : RuleExact "6.4.34" shift Shift := by
  refine ⟨?_,⟨⟨.instruct,kta,"Sis".toList⟩,by decide⟩,
    ⟨⟨.wish,kta,"Sis".toList⟩,by decide⟩⟩
  intro x
  have h : "SAs".toList.set 1 'i' = ['S','i','s'] := rfl
  by_cases k : x.following.tag = .kvip <;>
    simp [shift,Shift,h,k,kn_iff,onset_iff hal_iff,and_assoc]

private def command (v : Verb) (new : Text) (x : Command) :=
  (x.verb,x.following.tag) == (v,Tag.hi) && x.out == new

def Teacher (x : Command) := x.following.tag = .hi ∧ x.verb = .instruct ∧ x.out = ['S','A']
def Strike (x : Command) := x.following.tag = .hi ∧ x.verb = .han ∧ x.out = ['j','a']

private def hi : Affix := {tag := .hi,sounds := ['h','i'],marks := ['N']}

-- coverage: 6.4.35 | exactTeacher | Replace all of instructional śās by śā before hi, including pit hi.
-- reading: 6.4.35 | exactTeacher | Kāśikā and Nyāsa drop both the penultimate and marker conditions. | Root identity and visible imperative suffix before the later dh substitution. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactTeacher : RuleExact "6.4.35" (command .instruct "SA".toList) Teacher := by
  refine ⟨?_,⟨⟨.instruct,{hi with marks := ['p']},"SA".toList⟩,by decide⟩,
    ⟨⟨.instruct,hi,"Sis".toList⟩,by decide⟩⟩
  intro x
  have h : "SA".toList = ['S','A'] := rfl
  simp [command,Teacher,h,and_comm,and_left_comm,and_assoc]

-- coverage: 6.4.36 | exactStrike | Replace han by ja before hi.
-- reading: 6.4.36 | exactStrike | Kāśikā continuation of hi with Nyāsa excluding the intensive at the end of 35. | Lexical root versus derived base, suffix identity and replacement before any later ending operation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactStrike : RuleExact "6.4.36" (command .han "ja".toList) Strike := by
  refine ⟨?_,⟨⟨.han,hi,"ja".toList⟩,by decide⟩,
    ⟨⟨.hanIntensive,hi,"ja".toList⟩,by decide⟩⟩
  intro x
  have h : "ja".toList = ['j','a'] := rfl
  simp [command,Strike,h,and_comm,and_left_comm,and_assoc]

/-! ## Final nasals

The teaching accent, lexical vanati and membership of the tanādi
class are dhātupāṭha analyses. They are independent of the suffix and
current form. Thus an entry remains anudātta in upadeśa even if a
derived form is accented otherwise. In 38 only final m allows both
outcomes. In 39 the unchanged output witnesses the prohibition of
both loss and lengthening, before the special treatment of san in 45.
In 41–45 ā is the replacement of the nasal alone. Adjacent vowels
are still separate, as in the treatment of jan in Bālamanoramā at 41.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.41.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.43.htm
-/

inductive Class where
  | tanadi | other
  deriving DecidableEq

inductive Dhatu where
  | vanati | gam | jan | sanoti | khan | tanoti | other
  deriving DecidableEq

structure Final where
  left : Text
  last : Char
  following : Affix
  unaccentedTeaching : Bool := false
  group : Class := .other
  verb : Dhatu := .other
  out : Text

def Final.old (x : Final) := x.left ++ [x.last]

def nasal (x : Final) := nasals.contains x.last
def Nasal (x : Final) := x.last = 'N' ∨ x.last = 'Y' ∨ x.last = 'R' ∨ x.last = 'n' ∨ x.last = 'm'
private theorem nasal_iff (x : Final) : nasal x ↔ Nasal x := by
  change ['N','Y','R','n','m'].contains x.last ↔ _
  simp [Nasal]

def classes (x : Final) :=
  nasal x && (x.unaccentedTeaching || x.verb == .vanati || x.group == .tanadi)
def Classes (x : Final) :=
  Nasal x ∧ (x.unaccentedTeaching ∨ x.verb = .vanati ∨ x.group = .tanadi)
private theorem classes_iff (x : Final) : classes x ↔ Classes x := by
  simp [classes,Classes,nasal_iff,or_assoc]

inductive LastEdit where
  | keep | omit | longA

def realizeLast (x : Final) : LastEdit → Text
  | .keep => x.old
  | .omit => x.old.dropLast
  | .longA => x.old.dropLast ++ ['A']

def LastResult (x : Final) : LastEdit → Prop
  | .keep => x.out = x.left ++ [x.last]
  | .omit => x.out = x.left
  | .longA => x.out = x.left ++ ['A']

def lastRun (guard : Final → Bool) (ops : List LastEdit) (x : Final) :=
  guard x && (ops.map (realizeLast x)).contains x.out

private theorem last_iff (f : Final → Bool) (ops : List LastEdit) (x : Final) :
    lastRun f ops x ↔ f x ∧ ∃ op ∈ ops, LastResult x op := by
  have end_iff (op : LastEdit) : realizeLast x op = x.out ↔ LastResult x op := by
    cases op <;> simp [realizeLast,Final.old,LastResult,eq_comm]
  simp [lastRun,List.mem_map,end_iff]

private def ending (t : Tag) (s : String) : Affix :=
  {tag := t,sounds := s.toList,marks := ['k'],secondary := true}

private def travel : Final :=
  {left := "ga".toList,last := 'm',following := kta,unaccentedTeaching := true,
   verb := .gam,out := "ga".toList}
private def stretch : Final :=
  {left := "ta".toList,last := 'n',following := kta,group := .tanadi,
   verb := .tanoti,out := "ta".toList}

def standard (x : Final) := classes x && onset B152.jhal x.following && x.following.kn

def Standard (x : Final) :=
  Classes x ∧ Begins Jhal x.following ∧ Marked x.following ∧ x.out = x.left

-- coverage: 6.4.37 | exactStandard | Delete the final nasal in the unaccented teaching group, vanati and tanādi before marked jhal.
-- reading: 6.4.37 | exactStandard | Kāśikā on original accent, with lexical exceptions and restrictions evaluated separately. | Aṅga segmented at its final, teaching accent, lexical group, actual onset, kit or ṅit analysis and result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactStandard : RuleExact "6.4.37" (lastRun standard [.omit]) Standard := by
  refine ⟨?_,⟨travel,by decide⟩,⟨{travel with following := lyap},by decide⟩⟩
  intro x
  simp [last_iff,standard,Standard,classes_iff,onset_iff jhal_iff,kn_iff,LastResult,and_assoc]

def withLyap (x : Final) :=
  lastRun (fun r => classes r && r.following.tag == .lyap)
    (if x.last == 'm' then [.keep,.omit] else [.omit]) x

def WithLyap (x : Final) :=
  Classes x ∧ x.following.tag = .lyap ∧
    (x.out = x.left ∨ (x.last = 'm' ∧ x.out = x.left ++ ['m']))

-- coverage: 6.4.38 | exactLyap | Apply the same group restriction to lyap, granting retention only with final m.
-- reading: 6.4.38 | exactLyap | Kāśikā vyavasthitavibhāṣā requires deletion in all remaining eligible cases. | Current final, root accent and class, lexical entry, lyap identity and result before tuk. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactLyap : RuleExact "6.4.38" withLyap WithLyap := by
  refine ⟨?_,⟨{travel with following := lyap,out := "gam".toList},by decide⟩,
    ⟨{stretch with following := lyap,out := "tan".toList},by decide⟩⟩
  intro x
  by_cases h : x.last = 'm' <;>
    simp [withLyap,WithLyap,h,last_iff,classes_iff,LastResult,and_assoc,or_comm]

def kticBlock (x : Final) := classes x && x.following.tag == .ktic
def KticBlock (x : Final) :=
  Classes x ∧ x.following.tag = .ktic ∧ x.out = x.left ++ [x.last]

-- coverage: 6.4.39 | exactKtic | Before ktic keep the final nasal and the unlengthened penult of the inherited class.
-- reading: 6.4.39 | exactKtic | Kāśikā with Nyāsa on blocking both 37 and 6.4.15 before the particular prescription of 45. | Stem, teaching accent, root and class, ktic distinguished from ktin, entire proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactKtic : RuleExact "6.4.39" (lastRun kticBlock [.keep]) KticBlock := by
  refine ⟨?_,⟨{stretch with following := ending .ktic "ti",out := "tan".toList},by decide⟩,
    ⟨{stretch with following := ending .ktic "ti",out := "tAn".toList},by decide⟩⟩
  intro x
  simp [last_iff,kticBlock,KticBlock,classes_iff,LastResult,and_assoc]

/-- This is the gam prescription of the sūtra, before the two
separate extensions to gamādi and ū reported in the commentary. -/
def inKvi (x : Final) :=
  x.verb == .gam && x.old == "gam".toList && x.following.tag == .kvip
def InKvi (x : Final) :=
  x.verb = .gam ∧ x.left = ['g','a'] ∧ x.last = 'm' ∧
    x.following.tag = .kvip ∧ x.out = ['g','a']

-- coverage: 6.4.40 | exactGam | Drop m of gam before kvip, before the independent insertion of tuk.
-- reading: 6.4.40 | exactGam | Kāśikā's primary gam rule, with supplementary gamādi prescriptions kept distinct. | Lexical root and its current segments, kvip identity and result before further processing. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactGam : RuleExact "6.4.40" (lastRun inKvi [.omit]) InKvi := by
  refine ⟨?_,⟨{travel with following := ending .kvip ""},by decide⟩,⟨travel,by decide⟩⟩
  intro x
  have h : "gam".toList = ['g','a'] ++ ['m'] := rfl
  have shape : x.old = "gam".toList ↔ x.left = ['g','a'] ∧ x.last = 'm' := by
    rw [h,Final.old]
    constructor
    · intro e
      exact ⟨by simpa using congrArg List.dropLast e,by simpa using congrArg List.getLast? e⟩
    · rintro ⟨e,f⟩; rw [e,f]
  simp only [last_iff,inKvi,InKvi,Bool.and_eq_true,beq_iff_eq,shape,and_assoc]
  simp [LastResult,and_assoc]
  intro _ eq _ _
  rw [eq]

def beforeVit (x : Final) :=
  nasal x && [Tag.vit,.vanip].contains x.following.tag

def BeforeVit (x : Final) :=
  Nasal x ∧ (x.following.tag = .vit ∨ x.following.tag = .vanip) ∧ x.out = x.left ++ ['A']

private def born : Final :=
  {left := "ja".toList,last := 'n',following := {tag := .vanip,sounds := "van".toList},
   verb := .jan,out := "jaA".toList}

-- coverage: 6.4.41 | exactVit | Replace any final nasal by ā before viṭ or vanip.
-- reading: 6.4.41 | exactVit | Kāśikā restarts the nasal domain, dropping the class restriction of 37. | Licensed suffix identity, complete stem and replacement before vowel junction. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactVit : RuleExact "6.4.41" (lastRun beforeVit [.longA]) BeforeVit := by
  refine ⟨?_,⟨born,by decide⟩,⟨{born with following := kta},by decide⟩⟩
  intro x
  simp [last_iff,beforeVit,BeforeVit,nasal_iff,LastResult,and_assoc]


private def nRoots (x : Final) :=
  x.last == 'n' && [Dhatu.jan,.sanoti,.khan].contains x.verb

def NRoots (x : Final) :=
  x.last = 'n' ∧ (x.verb = .jan ∨ x.verb = .sanoti ∨ x.verb = .khan)

private theorem roots_iff (x : Final) : nRoots x ↔ NRoots x := by simp [nRoots,NRoots]

def beforeSan (x : Final) :=
  nRoots x && onset B152.jhal x.following &&
    (x.following.tag == .san || x.following.kn)

def BeforeSan (x : Final) :=
  NRoots x ∧ Begins Jhal x.following ∧
    (x.following.tag = .san ∨ Marked x.following) ∧ x.out = x.left ++ ['A']

private def giving : Final :=
  {left := "sa".toList,last := 'n',verb := .sanoti,group := .tanadi,
   following := {tag := .san,sounds := ['s','a'],marks := ['n'],secondary := true},
   out := "saA".toList}

-- coverage: 6.4.42 | exactSan | Replace final n of jan, san or khan by ā before jhal-initial san or jhal-initial kit or ṅit.
-- reading: 6.4.42 | exactSan | Kāśikā continues the onset requirement even on san and gives ā priority over the competing nasal loss. | Lexical base, current final, suffix identity and actual onset after iṭ, effective markers and stem result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactSan : RuleExact "6.4.42" (lastRun beforeSan [.longA]) BeforeSan := by
  refine ⟨?_,⟨giving,by decide⟩,
    ⟨{giving with following := {giving.following with sounds := "isa".toList,it := true}},by decide⟩⟩
  intro x
  simp [last_iff,beforeSan,BeforeSan,roots_iff,onset_iff jhal_iff,kn_iff,LastResult,and_assoc]

def beforeY (x : Final) :=
  nRoots x && x.following.kn && x.following.sounds.head? == some 'y' &&
    !(x.verb == .jan && x.following.tag == .syan)

def BeforeY (x : Final) :=
  NRoots x ∧ Marked x.following ∧ (∃ tail, x.following.sounds = 'y' :: tail) ∧
    (x.verb = .jan → x.following.tag ≠ .syan) ∧
    (x.out = x.left ++ ['n'] ∨ x.out = x.left ++ ['A'])

private def yak : Affix := ending .yak "ya"

-- coverage: 6.4.43 | exactY | Allow retention of n or its replacement by ā in jan, san and khan before y-initial kit or ṅit, excluding jan with śyan.
-- reading: 6.4.43 | exactY | Kāśikā and Nyāsa leave jan with śyan to mandatory 7.3.79. | Lexical root and current final, actual suffix onset, identity and effective markers, whole stem result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactY : RuleExact "6.4.43" (lastRun beforeY [.keep,.longA]) BeforeY := by
  refine ⟨?_,⟨{born with following := yak},by decide⟩,
    ⟨{born with following := {yak with tag := .syan,marks := ['N']}},by decide⟩⟩
  intro x
  by_cases h : x.last = 'n' <;> by_cases v : x.verb = .jan <;>
    simp [last_iff,beforeY,BeforeY,roots_iff,NRoots,h,v,List.head?_eq_some_iff,
      kn_iff,LastResult,and_assoc]

def stretchYak (x : Final) := x.verb == .tanoti && x.last == 'n' && x.following.tag == .yak

def StretchYak (x : Final) :=
  x.verb = .tanoti ∧ x.last = 'n' ∧ x.following.tag = .yak ∧
    (x.out = x.left ++ ['A'] ∨ x.out = x.left ++ ['n'])

-- coverage: 6.4.44 | exactStretch | With passive yak allow tan to retain n or receive ā.
-- reading: 6.4.44 | exactStretch | Kāśikā carries optional ā and limits the extension to yak rather than any y onset. | Tanoti entry, stem segmentation and specific following affix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactStretch : RuleExact "6.4.44" (lastRun stretchYak [.longA,.keep]) StretchYak := by
  refine ⟨?_,⟨{stretch with following := yak,out := "taA".toList},by decide⟩,
    ⟨{stretch with following := lyap,out := "tan".toList},by decide⟩⟩
  intro x
  by_cases h : x.last = 'n' <;> simp [last_iff,stretchYak,StretchYak,h,LastResult,and_assoc]

def specialKtic (x : Final) := x.verb == .sanoti && x.last == 'n' && x.following.tag == .ktic
def SpecialKtic (x : Final) :=
  x.verb = .sanoti ∧ x.last = 'n' ∧ x.following.tag = .ktic ∧
    (x.out = x.left ++ ['A'] ∨ x.out = x.left ++ ['n'] ∨ x.out = x.left)

-- coverage: 6.4.45 | exactThreeWays | Before ktic grant ā, retention and loss of final n in san.
-- reading: 6.4.45 | exactThreeWays | Kāśikā with Nyāsa attaches loss to the root, preserving ktic in all three outcomes. | Lexical entry, current final and suffix identity, proposed root before sandhi. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactThreeWays :
    RuleExact "6.4.45" (lastRun specialKtic [.longA,.keep,.omit]) SpecialKtic := by
  refine ⟨?_,⟨{giving with following := ending .ktic "ti",out := "sa".toList},by decide⟩,
    ⟨{giving with following := ending .ktic "ti",out := "sAn".toList},by decide⟩⟩
  intro x
  by_cases h : x.last = 'n' <;>
    simp [last_iff,specialKtic,SpecialKtic,h,LastResult,and_assoc]

theorem threeWays :
    let q := {giving with following := ending .ktic "ti"}
    ["saA","san","sa"].map (fun v => lastRun specialKtic [.longA,.keep,.omit]
      {q with out := v.toList}) = [true,true,true] := by decide

/-! ## Before an ārdhadhātuka

The field Affix.secondary records the traditional ārdhadhātuka
classification in 6.4.46. The 49 operation targets a meaningful
whole ya. Following Kāśikā's first interpretation, a spelling ending
in y, or mere ya as the end of a larger morpheme, does not suffice.
For 50 we show both branches together with the effect of 48 on the
retained ya. Thus the actual contrast before the next suffix is
between a y and its absence.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.50.htm
-/

def shortA (x : Final) := x.following.secondary && x.last == 'a'
def ShortA (x : Final) := x.following.secondary ∧ x.last = 'a' ∧ x.out = x.left

private def attempt : Final :=
  {left := "cikIrz".toList,last := 'a',following := {ending .trc "itf" with it := true},
   out := "cikIrz".toList}

-- coverage: 6.4.48 | exactShortA | Remove the final short a before an ārdhadhātuka, leaving the rest of the aṅga intact.
-- reading: 6.4.48 | exactShortA | Kāśikā takes t to exclude ā and places this deletion before competing length and vṛddhi. | Current aṅga and suffix classification, whole stem output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactShortA : RuleExact "6.4.48" (lastRun shortA [.omit]) ShortA := by
  refine ⟨?_,⟨attempt,by decide⟩,⟨{attempt with last := 'A'},by decide⟩⟩
  intro x
  simp [last_iff,shortA,ShortA,LastResult,and_assoc]

inductive YaSource where
  | kyac | kyan | otherYa | part
  deriving DecidableEq

structure YaSite where
  before : Text
  unit : Text
  source : YaSource
  following : Affix
  out : Text

def yaFrame (x : YaSite) :=
  x.following.secondary && x.unit == ['y','a'] && x.before.getLast?.any B152.hal

def YaFrame (x : YaSite) :=
  x.following.secondary ∧ x.unit = ['y','a'] ∧
    ∃ rest c, x.before = rest ++ [c] ∧ Hal c

private theorem final_iff (w : Text) (p : Char → Bool) :
    w.getLast?.any p ↔ ∃ rest c, w = rest ++ [c] ∧ p c := by
  have h (o : Option Char) : o.any p ↔ ∃ c, o = some c ∧ p c := by cases o <;> simp
  simp only [h,List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨c,⟨rest,e⟩,k⟩; exact ⟨rest,c,e,k⟩
  · rintro ⟨rest,c,e,k⟩; exact ⟨c,⟨rest,e⟩,k⟩

private theorem yaFrame_iff (x : YaSite) : yaFrame x ↔ YaFrame x := by
  simp [yaFrame,YaFrame,final_iff,hal_iff,and_assoc]

def removeYa (x : YaSite) :=
  yaFrame x && x.source != .part &&
    x.out == (x.before ++ x.unit).take x.before.length

def RemoveYa (x : YaSite) := YaFrame x ∧
  (x.source = .kyac ∨ x.source = .kyan ∨ x.source = .otherYa) ∧ x.out = x.before

private def wood : YaSite :=
  {before := "samiD".toList,unit := ['y','a'],source := .kyac,
   following := attempt.following,out := "samiD".toList}

-- coverage: 6.4.49 | exactYa | Delete the whole ya unit after a consonant before an ārdhadhātuka.
-- reading: 6.4.49 | exactYa | Kāśikā aggregate reading, with Tattvabodhinī excluding a mere substring and the ky option considered next. | Immediate unit, its morpheme boundaries, preceding sounds and suffix class. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactYa : RuleExact "6.4.49" removeYa RemoveYa := by
  refine ⟨?_,⟨wood,by decide⟩,⟨{wood with source := .part},by decide⟩⟩
  intro x
  cases h : x.source <;> simp [removeYa,RemoveYa,h,yaFrame_iff]

def chooseYa (x : YaSite) :=
  yaFrame x && [YaSource.kyac,.kyan].contains x.source &&
    [x.before,(x.before ++ x.unit).dropLast].contains x.out

def ChooseYa (x : YaSite) :=
  YaFrame x ∧ (x.source = .kyac ∨ x.source = .kyan) ∧
    (x.out = x.before ∨ x.out = x.before ++ ['y'])

-- coverage: 6.4.50 | exactKy | With kyac or kyaṅ after a consonant allow full ya loss or only final a loss.
-- reading: 6.4.50 | exactKy | Kāśikā with Nyāsa on both ky affixes, showing the result including independent 48 on the other branch. | Segmented ya, provenance and preceding sounds, class of following affix and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactKy : RuleExact "6.4.50" chooseYa ChooseYa := by
  refine ⟨?_,⟨{wood with out := "samiDy".toList},by decide⟩,
    ⟨{wood with source := .otherYa},by decide⟩⟩
  intro x
  by_cases h : x.unit = ['y','a'] <;>
    simp [chooseYa,ChooseYa,yaFrame_iff,YaFrame,h,and_assoc]


/-! ## Ṇi

At 51 we use the first analysis in Kāśikā 52. Aniṭ niṣṭhā is not
rescued by 51. For the remaining affixes we first compute 51, before
ay can displace it. Ṇi covers both ṇic and ṇiṅ. The syllable of
interest in 56 is the vowel just before the segment preceding ṇi.
In this context exactly one segment intervenes before the vowel i.
An immediately preceding short vowel at this distance is laghu.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.51.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.52.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.53.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.56.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.57.htm
-/

inductive ISource where
  | nic | nin | other
  deriving DecidableEq

inductive NiBase where
  | apAttain | apObtain | inReplacement | jan | sham | other
  deriving DecidableEq

structure NiSite where
  before : Text
  source : ISource
  following : Affix
  root : NiBase := .other
  mantra : Bool := false
  sacrifice : Bool := false
  out : Text

def ninit (x : NiSite) :=
  x.following.secondary && x.source != .other

def Ni (x : NiSite) :=
  x.following.secondary ∧ (x.source = .nic ∨ x.source = .nin)

private theorem ni_iff (x : NiSite) : ninit x ↔ Ni x := by
  cases h : x.source <;> simp [ninit,Ni,h]

private def nistha (a : Affix) := [Tag.kta,.ktavatu].contains a.tag
def Nistha (a : Affix) := a.tag = .kta ∨ a.tag = .ktavatu

private theorem nistha_iff (a : Affix) : nistha a ↔ Nistha a := by simp [nistha,Nistha]

def niRun (test : NiSite → Bool) (tails : List Text) (x : NiSite) :=
  ninit x && test x && (tails.map (x.before ++ ·)).contains x.out

private theorem niRun_iff (gate : NiSite → Bool) (tails : List Text) (x : NiSite) :
    niRun gate tails x ↔ Ni x ∧ gate x ∧ ∃ t ∈ tails, x.out = x.before ++ t := by
  simp only [niRun, Bool.and_eq_true, ni_iff, List.contains_iff_mem, List.mem_map, and_assoc]
  apply and_congr_right'; apply and_congr_right'
  exact exists_congr fun _ => and_congr_right' eq_comm

private def plainNi (x : NiSite) := !x.following.it && !nistha x.following
def PlainNi (x : NiSite) :=
  Ni x ∧ x.following.it = false ∧ ¬Nistha x.following ∧ x.out = x.before

private def work : NiSite :=
  {before := "kAr".toList,source := .nic,following := yak,out := "kAr".toList}

-- coverage: 6.4.51 | exactNi | Delete final ṇi before aniṭ ārdhadhātuka outside niṣṭhā.
-- reading: 6.4.51 | exactNi | Kāśikā with Nyāsa on ṇic and ṇiṅ, first restriction of 52 applied, before later ay exceptions. | Aṅga split before final i, source of i, suffix identity, classification and iṭ history. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactNi : RuleExact "6.4.51" (niRun plainNi [[]]) PlainNi := by
  refine ⟨?_,⟨work,by decide⟩,⟨{work with following := kta},by decide⟩⟩
  intro x
  simp [niRun_iff,plainNi,PlainNi,nistha,Nistha,and_assoc]

private def participle (x : NiSite) := nistha x.following && x.following.it
def Participle (x : NiSite) :=
  Ni x ∧ Nistha x.following ∧ x.following.it ∧ x.out = x.before

-- coverage: 6.4.52 | exactParticiple | Remove ṇi before kta or ktavatu with iṭ present.
-- reading: 6.4.52 | exactParticiple | Kāśikā first interpretation distinguishing the aniṭ niṣṭhā of saṃjñapita. | Segmented aṅga, source of i, suffix identity, class and actual iṭ, proposed stem before attachment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactParticiple : RuleExact "6.4.52" (niRun participle [[]]) Participle := by
  refine ⟨?_,⟨{work with following := {kta with it := true,sounds := "ita".toList}},by decide⟩,
    ⟨{work with following := kta},by decide⟩⟩
  intro x
  simp [niRun_iff,participle,Participle,nistha_iff,and_assoc]

/-- In 53 and 54 the input already shows the short a. The fixed
derivation returns the entire tṛc stem before nominal endings. -/
private def agent (key : NiBase) (stem : Text) (context : NiSite → Bool) (x : NiSite) :=
  niRun (fun r => (r.root,r.before) == (key,stem) && context r &&
    r.following.tag == .trc && r.following.it && r.following.sounds == "itf".toList)
    [x.following.sounds] x

private theorem agent_iff (b : NiBase) (w : Text) (p : NiSite → Bool) (x : NiSite) :
    agent b w p x ↔ Ni x ∧ x.root = b ∧ x.before = w ∧ p x ∧
      x.following.tag = .trc ∧ x.following.it ∧ x.following.sounds = "itf".toList ∧
      x.out = w ++ "itf".toList := by
  simp [agent,niRun_iff,and_assoc]
  intro _ _ h _ _ _ e
  rw [h,e]

def Begetter (x : NiSite) :=
  Ni x ∧ x.root = .jan ∧ x.before = "jan".toList ∧ x.mantra ∧
    x.following.tag = .trc ∧ x.following.it ∧ x.following.sounds = "itf".toList ∧
      x.out = "janitf".toList
def Priest (x : NiSite) :=
  Ni x ∧ x.root = .sham ∧ x.before = "Sam".toList ∧ x.sacrifice ∧
    x.following.tag = .trc ∧ x.following.it ∧ x.following.sounds = "itf".toList ∧
      x.out = "Samitf".toList

private def father : NiSite :=
  {before := "jan".toList,source := .nic,root := .jan,following := attempt.following,
   mantra := true,out := "janitf".toList}
private def rite : NiSite :=
  {before := "Sam".toList,source := .nic,root := .sham,following := attempt.following,
   sacrifice := true,out := "Samitf".toList}

-- coverage: 6.4.53 | exactBegetter | In mantra delete ṇi of jan before iṭ-bearing tṛc, yielding janitṛ.
-- reading: 6.4.53 | exactBegetter | Kāśikā with Nyāsa on tṛc and the independent shortening of a. | Current short base, lexical source, ṇi analysis, affix, mantra context and noun stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactBegetter :
    RuleExact "6.4.53" (agent .jan "jan".toList NiSite.mantra) Begetter := by
  refine ⟨?_,⟨father,by decide⟩,⟨{father with mantra := false},by decide⟩⟩
  intro x
  rw [agent_iff]
  rfl

-- coverage: 6.4.54 | exactPriest | In sacrificial action remove ṇi of śam before iṭ-bearing tṛc, yielding śamitṛ.
-- reading: 6.4.54 | exactPriest | Kāśikā uses the sacrifice condition and cites the vocative of the agent stem. | Root, short base, ṇi, actual affix and sacrificial use. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactPriest :
    RuleExact "6.4.54" (agent .sham "Sam".toList NiSite.sacrifice) Priest := by
  refine ⟨?_,⟨rite,by decide⟩,⟨{rite with sacrifice := false},by decide⟩⟩
  intro x
  rw [agent_iff]
  rfl

/-- The six tags refer to the affixes cited in the rule, including
anta from the Uṇādi jhac analysis and ālu of āluc. -/
private def six (x : NiSite) :=
  [Tag.amPerfect,.anta,.alu,.ayya,.itnu,.isnu].contains x.following.tag
def Six (x : NiSite) :=
  Ni x ∧ (x.following.tag = .amPerfect ∨ x.following.tag = .anta ∨
    x.following.tag = .alu ∨ x.following.tag = .ayya ∨ x.following.tag = .itnu ∨
    x.following.tag = .isnu) ∧ x.out = x.before ++ ['a','y']

-- coverage: 6.4.55 | exactSix | Replace ṇi by ay before ām, anta, ālu, āyya, itnu or iṣṇu.
-- reading: 6.4.55 | exactSix | Kāśikā enumerates six following affixes and prescribes positive ay substitution. | Current ṇi source and prior material, ārdhadhātuka classification, affix identity and proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactSix : RuleExact "6.4.55" (niRun six [['a','y']]) Six := by
  refine ⟨?_,⟨{work with following := {tag := .amPerfect,sounds := "Am".toList,secondary := true},
                           out := "kAray".toList},by decide⟩,⟨work,by decide⟩⟩
  intro x
  simp [niRun_iff,six,Six]

private def light (x : NiSite) :=
  x.following.tag == .lyap &&
  x.before.reverse[1]?.any (fun c => "aiufx".toList.contains c)
def Light (x : NiSite) :=
  Ni x ∧ x.following.tag = .lyap ∧
    (∃ rest v c, x.before = rest ++ [v,c] ∧ v ∈ ['a','i','u','f','x']) ∧
    x.out = x.before ++ ['a','y']

private theorem fromEnd (xs : Text) (p : Char → Bool) :
    xs.reverse[1]?.any p ↔ ∃ rest v c, xs = rest ++ [v,c] ∧ p v := by
  constructor
  · match h : xs.reverse with
    | [] | [_] => simp
    | c :: v :: tail =>
      intro k
      exact ⟨tail.reverse,v,c,by simpa using congrArg List.reverse h,k⟩
  · rintro ⟨rest,v,c,rfl,h⟩
    simpa using h

private def bend : NiSite :=
  {work with before := "nam".toList,following := lyap,out := "namay".toList}

-- coverage: 6.4.56 | exactLight | Replace ṇi by ay before lyap if a light vowel precedes the segment before ṇi.
-- reading: 6.4.56 | exactLight | Kāśikā with Nyāsa on the single intervening segment, testing after visible shortening and deletion at a distinct condition. | Aṅga before ṇi, its origin, lyap and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactLight : RuleExact "6.4.56" (niRun light [['a','y']]) Light := by
  refine ⟨?_,⟨bend,by decide⟩,⟨{work with following := lyap,out := "kAray".toList},by decide⟩⟩
  intro x
  have k : "aiufx".toList = ['a','i','u','f','x'] := rfl
  simp [niRun_iff,light,Light,fromEnd,k,and_assoc]

def reach (x : NiSite) :=
  x.following.tag == .lyap && [NiBase.apAttain,.apObtain].contains x.root &&
    x.before == "Ap".toList
def Reach (x : NiSite) :=
  Ni x ∧ x.following.tag = .lyap ∧ (x.root = .apAttain ∨ x.root = .apObtain) ∧
    x.before = "Ap".toList ∧ (x.out = "Apay".toList ∨ x.out = "Ap".toList)

private def obtainRoot : NiSite :=
  {bend with before := "Ap".toList,root := .apAttain,out := "Apay".toList}

-- coverage: 6.4.57 | exactReach | Both lexical āp entries allow ay or ordinary ṇi deletion before lyap.
-- reading: 6.4.57 | exactReach | Kāśikā with Nyāsa on svādi and curādi āp, excluding the apparent āp of iṅ and puk. | Pre-ṇi base without external preverb, lexical source, lyap and stem result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactReach : RuleExact "6.4.57" (niRun reach [['a','y'],[]]) Reach := by
  refine ⟨?_,⟨obtainRoot,by decide⟩,⟨{obtainRoot with root := .inReplacement},by decide⟩⟩
  intro x
  simp [niRun_iff,reach,Reach,and_assoc]
  intro _ _ _ h
  rw [h]
  rfl


/-! ## Length before lyap and niṣṭhā

The Nyāsa distinguishes yu miśraṇe from other entries and includes
both unmarked kṣi roots in 59. Long ī produced on the niṣṭhā branch
is prior to 8.2.46. Here anger directed at another (ākrośa) and
expressed wretchedness (dainya) are features of the utterance.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.58.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.60.htm
-/

structure Edge where
  left : Text
  last : Char
  following : Affix
  out : Text

def Edge.allows (x : Edge) (tails : List Text) :=
  (tails.map (x.left ++ ·)).contains x.out

private theorem allows_iff (x : Edge) (tails : List Text) :
    x.allows tails ↔ ∃ e ∈ tails, x.out = x.left ++ e := by
  simp [Edge.allows,List.mem_map,eq_comm]

inductive ShortRoot where
  | yuMix | pluMove | ksiDecay | ksiDwell | ksisHarm | other
  deriving DecidableEq
inductive Meaning where
  | agent | locus | bhava | karman | other
  deriving DecidableEq
inductive Expression where
  | akrosa | dainya | plain
  deriving DecidableEq

structure LengthSite extends Edge where
  root : ShortRoot
  vedic : Bool := false
  meaning : Meaning := .agent
  expression : Expression := .plain

def yu (x : LengthSite) :=
  x.following.secondary && x.following.tag == .lyap && x.vedic &&
    [ShortRoot.yuMix,.pluMove].contains x.root && x.last == 'u' && x.allows [['U']]
def Yu (x : LengthSite) :=
  x.following.secondary ∧ x.following.tag = .lyap ∧ x.vedic ∧
  (x.root = .yuMix ∨ x.root = .pluMove) ∧ x.last = 'u' ∧ x.out = x.left ++ ['U']

private def mix : LengthSite :=
  {left := ['y'],last := 'u',following := lyap,out := ['y','U'],root := .yuMix,vedic := true}

-- coverage: 6.4.58 | exactYu | Vedic yu and plu lengthen final u before lyap.
-- reading: 6.4.58 | exactYu | Kāśikā with Nyāsa on yu miśraṇe and pluṅ gatau before any tuk. | Current stem, lexical identity, register, lyap analysis and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactYu : RuleExact "6.4.58" yu Yu := by
  refine ⟨?_,⟨mix,by decide⟩,⟨{mix with vedic := false},by decide⟩⟩
  intro x
  simp [yu,Yu,allows_iff,and_assoc]

def kshi (x : LengthSite) :=
  x.following.secondary && [ShortRoot.ksiDecay,.ksiDwell].contains x.root && x.last == 'i'
def Kshi (x : LengthSite) :=
  x.following.secondary ∧ (x.root = .ksiDecay ∨ x.root = .ksiDwell) ∧ x.last = 'i'
private theorem kshi_iff (x : LengthSite) : kshi x ↔ Kshi x := by
  simp [kshi,Kshi,and_assoc]

private def decay : LengthSite :=
  {left := ['k','z'],last := 'i',following := lyap,out := "kzI".toList,root := .ksiDecay}

def decayGerund (x : LengthSite) :=
  kshi x && x.following.tag == .lyap && x.allows [['I']]
def DecayGerund (x : LengthSite) :=
  Kshi x ∧ x.following.tag = .lyap ∧ x.out = x.left ++ ['I']

-- coverage: 6.4.59 | exactDecayGerund | Lengthen i of the two unmarked kṣi roots before lyap.
-- reading: 6.4.59 | exactDecayGerund | Kāśikā with Nyāsa ends the Vedic restriction and excludes the marked violence root. | Lexical source, current stem, analyzed affix and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactDecayGerund : RuleExact "6.4.59" decayGerund DecayGerund := by
  refine ⟨?_,⟨decay,by decide⟩,⟨{decay with root := .ksisHarm},by decide⟩⟩
  intro x
  simp [decayGerund,DecayGerund,kshi_iff,allows_iff,and_assoc]

def decayPart (x : LengthSite) :=
  kshi x && nistha x.following && ![Meaning.bhava,.karman].contains x.meaning
def DecayPart (x : LengthSite) :=
  Kshi x ∧ Nistha x.following ∧ x.meaning ≠ .bhava ∧ x.meaning ≠ .karman
private theorem decayPart_iff (x : LengthSite) : decayPart x ↔ DecayPart x := by
  simp [decayPart,DecayPart,kshi_iff,nistha_iff,and_assoc]

def normalPart (x : LengthSite) := decayPart x && x.allows [['I']]
def NormalPart (x : LengthSite) := DecayPart x ∧ x.out = x.left ++ ['I']

private def exhausted : LengthSite := {decay with following := kta}

-- coverage: 6.4.60 | exactNormalPart | Lengthen kṣi before niṣṭhā outside the action and object senses.
-- reading: 6.4.60 | exactNormalPart | Kāśikā takes the senses of ṇyat as bhāva and karman, affirming agent and locus uses. Base prescription before 6.4.61. | Lexical source, stem, affix and its licensed semantic use. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactNormalPart : RuleExact "6.4.60" normalPart NormalPart := by
  refine ⟨?_,⟨exhausted,by decide⟩,⟨{exhausted with meaning := .karman},by decide⟩⟩
  intro x
  simp [normalPart,NormalPart,decayPart_iff,allows_iff]

def expressive (x : LengthSite) :=
  decayPart x && x.expression != .plain && x.allows [['I'],['i']]
def Expressive (x : LengthSite) :=
  DecayPart x ∧ (x.expression = .akrosa ∨ x.expression = .dainya) ∧
  (x.out = x.left ++ ['I'] ∨ x.out = x.left ++ ['i'])

private def curse : LengthSite :=
  {exhausted with expression := .akrosa,out := "kzi".toList}

-- coverage: 6.4.61 | exactExpressive | Both short and long kṣi are licensed under the preceding niṣṭhā conditions in ākrośa or dainya.
-- reading: 6.4.61 | exactExpressive | Kāśikā permits lengthening or its omission in these two discourse contexts only. | Current root, licensed sense of niṣṭhā, utterance context and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactExpressive : RuleExact "6.4.61" expressive Expressive := by
  refine ⟨?_,⟨curse,by decide⟩,⟨{curse with meaning := .bhava},by decide⟩⟩
  intro x
  cases h : x.expression <;>
    simp [expressive,Expressive,decayPart_iff,h,allows_iff,and_assoc]


/-! ## Vowel-initial suffixes, yuṭ, and final ā

For dīṅ the fifth case selects the following affix as the recipient
of yuṭ. The output records a boundary so the y is visibly on that
affix even in didī-ye. In 64, iṭ covers the augment in papitha.
We keep track of the first singular middle ending too, following the
Nyāsa on the two negative cases vyatyare and dāsīya. The latter
has a preceding sīyuṭ in the affix, destroying its vowel onset.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.63.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.64.htm
-/

private def ac (c : Char) := vowels.contains c
private theorem ac_iff (c : Char) : ac c ↔ c ∈ vowels := by simp [ac]

inductive DSource where
  | dingDecay | other
  deriving DecidableEq

structure YuT where
  root : DSource
  stem : Text
  following : Affix
  out : Text × Text

def augmentY (x : YuT) :=
  x.root == .dingDecay && x.following.secondary && x.following.kn &&
    onset ac x.following && x.out == (x.stem,'y' :: x.following.sounds)
def AugmentY (x : YuT) :=
  x.root = .dingDecay ∧ x.following.secondary ∧ Marked x.following ∧
  ∃ c cs, x.following.sounds = c :: cs ∧ c ∈ vowels ∧
    x.out = (x.stem,'y' :: c :: cs)

private def didi : YuT :=
  ⟨.dingDecay,"didI".toList,ending .other "e",("didI".toList,['y','e'])⟩

-- coverage: 6.4.63 | exactYut | Insert y as the first sound of a vowel-initial marked ārdhadhātuka following dīṅ.
-- reading: 6.4.63 | exactYut | Kāśikā takes dīṅaḥ as ablative and locates yuṭ on the k or ṅ marked suffix, visible to subsequent yaṇ. | Final root identity, current aṅga, analyzed affix and proposed boundary. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactYut : RuleExact "6.4.63" augmentY AugmentY := by
  refine ⟨?_,⟨didi,by decide⟩,⟨{didi with out := ("didIy".toList,['e'])},by decide⟩⟩
  intro x
  cases h : x.following.sounds <;>
    simp [augmentY,AugmentY,kn_iff,onset,h,ac_iff,and_assoc]

def aLopa (x : Edge) :=
  x.last == 'A' && x.following.secondary && onset ac x.following &&
  (x.following.kn || x.following.it || x.following.tag == .itEnding) && x.allows [[]]
def ALopa (x : Edge) :=
  x.last = 'A' ∧ x.following.secondary ∧ Begins (· ∈ vowels) x.following ∧
    (Marked x.following ∨ x.following.it ∨ x.following.tag = .itEnding) ∧ x.out = x.left

private def drinkIt : Edge :=
  ⟨"pap".toList,'A',{tag := .other,sounds := "iTa".toList,it := true,secondary := true},
    "pap".toList⟩

-- coverage: 6.4.64 | exactALopa | Drop final ā before a vowel-initial ārdhadhātuka in the k or ṅ marked and iṭ environments.
-- reading: 6.4.64 | exactALopa | Kāśikā with Nyāsa requires both onset and ārdhadhātuka for each branch. | Current final, affix including visible augments, analysis of iṭ and markers, proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactALopa : RuleExact "6.4.64" aLopa ALopa := by
  refine ⟨?_,⟨drinkIt,by decide⟩,
    ⟨⟨['d'],'A',{tag := .itEnding,sounds := "sIya".toList,secondary := true},['d']⟩,by decide⟩⟩
  intro x
  simp [aLopa,ALopa,allows_iff,onset_iff ac_iff,kn_iff,or_assoc,and_assoc]

def beforeYat (x : Edge) :=
  x.last == 'A' && x.following.secondary && x.following.tag == .yat && x.allows [['I']]
def BeforeYat (x : Edge) :=
  x.last = 'A' ∧ x.following.secondary ∧ x.following.tag = .yat ∧ x.out = x.left ++ ['I']

-- coverage: 6.4.65 | exactYat | Substitute ī for final ā before yat.
-- reading: 6.4.65 | exactYat | Kāśikā gives the substitution before the later guṇa in deya, dheya and other forms. | Current stem, identity and classification of affix, proposed pre-guṇa stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactYat : RuleExact "6.4.65" beforeYat BeforeYat := by
  refine ⟨?_,⟨⟨['d'],'A',{tag := .yat,sounds := ['y','a'],secondary := true},['d','I']⟩,
    by decide⟩,⟨⟨['d'],'A',lyap,['d','I']⟩,by decide⟩⟩
  intro x
  simp [beforeYat,BeforeYat,allows_iff,and_assoc]

/-! ## The ghvādi selection

The Nyāsa on 66 describes three competing extensions of mā. We take
the third, attributed there to the vṛttikāra. All three are included,
and all six sources enumerated there for gā are admitted subject to
the affix and marker conditions. A source tag identifies the final
root even in a reduplicated stem. The caller supplies ghu under the
independent definition in 1.1.20. The liṅ test uses inherited
k/ṅ marking on an ārdhadhātuka, effectively k on the licensed
benedictive active. Unmarked middle liṅ is excluded. Under 69 and
70 the suffix is lyap, which is already ārdhadhātuka. For 70 it need
not be preceded by apa specifically.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.70.htm
-/

inductive LongEntry where
  | ma | mang | meng | stha | gang | gai | gaPraise | gaIn | gaIk | gangIng
  | paDrink | paProtect | jahati | jihite | soEnd | other
  deriving DecidableEq
structure LongSite extends Edge where
  entry : LongEntry
  ghu : Bool := false

def group (x : LongSite) :=
  x.ghu || [LongEntry.ma,.mang,.meng,.stha,.gang,.gai,.gaPraise,.gaIn,
    .gaIk,.gangIng,.paDrink,.jahati,.soEnd].contains x.entry

def Group (x : LongSite) :=
  x.ghu ∨ x.entry = .ma ∨ x.entry = .mang ∨ x.entry = .meng ∨ x.entry = .stha ∨
  x.entry = .gang ∨ x.entry = .gai ∨ x.entry = .gaPraise ∨ x.entry = .gaIn ∨
  x.entry = .gaIk ∨ x.entry = .gangIng ∨ x.entry = .paDrink ∨
  x.entry = .jahati ∨ x.entry = .soEnd

private theorem group_iff (x : LongSite) : group x ↔ Group x := by simp [group,Group]

def longDomain (x : LongSite) :=
  x.last == 'A' && x.following.secondary && x.following.kn && onset B152.hal x.following
def LongDomain (x : LongSite) :=
  x.last = 'A' ∧ x.following.secondary ∧ Marked x.following ∧ Begins Hal x.following
private theorem long_iff (x : LongSite) : longDomain x ↔ LongDomain x := by
  simp [longDomain,LongDomain,onset_iff hal_iff,kn_iff,and_assoc]

def ghuI (x : LongSite) := longDomain x && group x && x.allows [['I']]
def GhuI (x : LongSite) := LongDomain x ∧ Group x ∧ x.out = x.left ++ ['I']

private def drinking : LongSite :=
  {left := ['p'],last := 'A',entry := .paDrink,following := yak,out := ['p','I']}

-- coverage: 6.4.66 | exactGhuI | Replace ā by ī for ghu, mā, sthā, gā, drinking pā, jahāti and sā before consonant-initial k or ṅ marked ārdhadhātuka.
-- reading: 6.4.66 | exactGhuI | Kāśikā with the inclusive Nyāsa reading of mā and gā, excluding protecting pā and jihīte. General grant before liṅ and lyap exceptions. | Current final, lexical source, ghu status, effective suffix analysis and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactGhuI : RuleExact "6.4.66" ghuI GhuI := by
  refine ⟨?_,⟨drinking,by decide⟩,⟨{drinking with entry := .paProtect},by decide⟩⟩
  intro x
  simp [ghuI,GhuI,group_iff,long_iff,allows_iff,and_assoc]

def ghuE (x : LongSite) :=
  longDomain x && x.following.tag == .ling && group x && x.allows [['e']]
def GhuE (x : LongSite) :=
  LongDomain x ∧ x.following.tag = .ling ∧ Group x ∧ x.out = x.left ++ ['e']

private def bless : Affix := ending .ling "yAt"
private def stand : LongSite :=
  {left := ['s','T'],last := 'A',entry := .stha,following := bless,out := "sTe".toList}

-- coverage: 6.4.67 | exactGhuE | Marked ārdhadhātuka liṅ gives e for final ā of ghvādi.
-- reading: 6.4.67 | exactGhuE | Kāśikā replaces the ī prescription under liṅ and excludes the unmarked middle as in dāsīṣṭa. | Aṅga with lexical identity and ghu status, affix identity, onset, effective markers and result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactGhuE : RuleExact "6.4.67" ghuE GhuE := by
  refine ⟨?_,⟨stand,by decide⟩,
    ⟨{stand with following := {bless with sounds := "sIzwa".toList,marks := []}},by decide⟩⟩
  intro x
  simp [ghuE,GhuE,long_iff,group_iff,allows_iff,and_assoc]

private def cluster : Text → Bool
  | c :: d :: _ => B152.hal c && B152.hal d
  | _ => false
def Cluster (l : Text) := ∃ c d cs, l = c :: d :: cs ∧ Hal c ∧ Hal d

private theorem cluster_iff (l : Text) : cluster l ↔ Cluster l := by
  match l with
  | [] | [_] | _ :: _ :: _ => simp [cluster,Cluster,hal_iff,and_assoc]

def otherE (x : LongSite) :=
  longDomain x && x.following.tag == .ling && !group x && cluster x.left &&
    x.allows [['e'],['A']]
def OtherE (x : LongSite) :=
  LongDomain x ∧ x.following.tag = .ling ∧ ¬ Group x ∧ Cluster x.left ∧
    (x.out = x.left ++ ['e'] ∨ x.out = x.left ++ ['A'])

private def tire : LongSite :=
  {stand with left := ['g','l'],entry := .other,out := "glA".toList}

-- coverage: 6.4.68 | exactOtherE | Non-ghvādi ā-stems with initial cluster admit e or ā before marked ārdhadhātuka liṅ.
-- reading: 6.4.68 | exactOtherE | Kāśikā tests the cluster on the aṅga alone, excluding e.g. nir plus vā. | Stem without external preverb, lexical and ghu analysis, liṅ onset and classification, proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactOtherE : RuleExact "6.4.68" otherE OtherE := by
  refine ⟨?_,⟨tire,by decide⟩,⟨stand,by decide⟩⟩
  intro x
  simp [otherE,OtherE,long_iff,← group_iff,cluster_iff,allows_iff,and_assoc]

def ghuRetain (x : LongSite) :=
  longDomain x && group x && x.following.tag == .lyap && x.allows [['A']]
def GhuRetain (x : LongSite) :=
  LongDomain x ∧ Group x ∧ x.following.tag = .lyap ∧ x.out = x.left ++ ['A']

private def transfer : LongSite :=
  {left := ['m'],last := 'A',entry := .meng,following := lyap,out := ['m','A']}

-- coverage: 6.4.69 | exactGhuRetain | Lyap blocks the ghvādi change and preserves final ā.
-- reading: 6.4.69 | exactGhuRetain | Kāśikā tests the prohibition at a site of the displaced 6.4.66, before the separate option for meṅ. | Lexical root, ghu status, stem and analyzed lyap with inherited effective markers. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactGhuRetain : RuleExact "6.4.69" ghuRetain GhuRetain := by
  refine ⟨?_,⟨transfer,by decide⟩,⟨{transfer with out := ['m','I']},by decide⟩⟩
  intro x
  simp [ghuRetain,GhuRetain,long_iff,group_iff,allows_iff,and_assoc]

def transferI (x : LongSite) :=
  x.last == 'A' && x.entry == .meng && x.following.tag == .lyap && x.allows [['i'],['A']]
def TransferI (x : LongSite) :=
  x.last = 'A' ∧ x.entry = .meng ∧ x.following.tag = .lyap ∧
    (x.out = x.left ++ ['i'] ∨ x.out = x.left ++ ['A'])

-- coverage: 6.4.70 | exactTransferI | For meṅ before lyap either short i replaces ā or ā remains.
-- reading: 6.4.70 | exactTransferI | Kāśikā with Nyāsa on meṅ praṇidāne, allowing preverbs besides apa, prior to tuk. | Current stem and lexical source, identity of lyap with its formation supplied upstream. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactTransferI : RuleExact "6.4.70" transferI TransferI := by
  refine ⟨?_,⟨{transfer with out := ['m','i']},by decide⟩,
    ⟨{transfer with out := ['m','i'],entry := .mang},by decide⟩⟩
  intro x
  simp [transferI,TransferI,allows_iff,and_assoc]


/-! ## The high augment of three lakāras

The returned pair consists of the actual augmented aṅga (before
vowel coalescence) and the index of the newly accented segment if
any. Insertion is inside any preverb. Previously assigned accents
are outside the question of which new accent this rule contributes.

The three rules give the base prescription, its special case and the
prohibition. They are tested individually, before the separate Vedic
usage rules 73 and 75. A māṅ link is syntactic, as seen where bhavān
or sma intervenes. It is not the presence of an adjacent syllable mā.
-/

inductive Tense where
  | lung | lang | lrng | other
  deriving DecidableEq

inductive Link where
  | prohibitiveMang | other
  deriving DecidableEq

structure Past where
  tense : Tense
  link : Link
  first : Char
  tail : Text
  out : Text × Option Nat

def selectPast (x : Past) := x.tense != .other
def PastDomain (x : Past) := x.tense = .lung ∨ x.tense = .lang ∨ x.tense = .lrng
private theorem past_iff (x : Past) : selectPast x ↔ PastDomain x := by
  cases h : x.tense <;> simp [selectPast,PastDomain,h]

def addPast (c : Char) (x : Past) :=
  selectPast x && x.out == (c :: x.first :: x.tail,some 0)
def AddPast (c : Char) (x : Past) :=
  PastDomain x ∧ x.out.1 = c :: x.first :: x.tail ∧ x.out.2 = some 0
private theorem addPast_iff (c : Char) (x : Past) : addPast c x ↔ AddPast c x := by
  simp [addPast,AddPast,past_iff,Prod.ext_iff]

private def did : Past := ⟨.lang,.other,'k',"aro".toList,("akaro".toList,some 0)⟩

-- coverage: 6.4.71 | exactPast | Prepend udātta a to the aṅga for luṅ, laṅ and lṛṅ.
-- reading: 6.4.71 | exactPast | Kāśikā default aṭ grant before vowel-initial substitution and prohibitive or Vedic qualifications. | Lakāra history, current nonempty stem, proposed stem and location of added high accent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactPast : RuleExact "6.4.71" (addPast 'a') (AddPast 'a') := by
  exact ⟨addPast_iff 'a',⟨did,by decide⟩,⟨{did with out := ("akaro".toList,none)},by decide⟩⟩

def longPast (x : Past) := ac x.first && addPast 'A' x
def LongPast (x : Past) :=
  PastDomain x ∧ x.first ∈ vowels ∧ x.out.1 = 'A' :: x.first :: x.tail ∧ x.out.2 = some 0

private def saw : Past := ⟨.lang,.other,'I',"kza".toList,("AIkza".toList,some 0)⟩

-- coverage: 6.4.72 | exactLongPast | Prepend udātta ā to a vowel-initial aṅga for luṅ, laṅ and lṛṅ.
-- reading: 6.4.72 | exactLongPast | Kāśikā tests the current aṅga after any prior samprasāraṇa, before later coalescence, māṅ and Vedic qualifications. | Historical lakāra, current stem, proposed stem and added accent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactLongPast : RuleExact "6.4.72" longPast LongPast := by
  refine ⟨?_,⟨saw,by decide⟩,⟨{did with out := ("Akaro".toList,some 0)},by decide⟩⟩
  intro x
  simp [longPast,LongPast,ac_iff,addPast_iff,AddPast,and_left_comm]

def forbidPast (x : Past) :=
  selectPast x && x.link == .prohibitiveMang && x.out == (x.first :: x.tail,none)
def ForbidPast (x : Past) :=
  PastDomain x ∧ x.link = .prohibitiveMang ∧ x.out.1 = x.first :: x.tail ∧ x.out.2 = none

-- coverage: 6.4.74 | exactForbidPast | Preserve the unaugmented stem and introduce no accent under prohibitive māṅ for all three lakāras.
-- reading: 6.4.74 | exactForbidPast | Kāśikā blocks aṭ and āṭ even with intervening words. Separate Vedic bahulam of 6.4.75 is subsequent. | Lakāra history, syntactic relation to māṅ, current stem and proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactForbidPast : RuleExact "6.4.74" forbidPast ForbidPast := by
  refine ⟨?_,⟨{saw with link := .prohibitiveMang,out := ("Ikza".toList,none)},by decide⟩,
    ⟨{did with link := .prohibitiveMang},by decide⟩⟩
  intro x
  simp [forbidPast,ForbidPast,past_iff,Prod.ext_iff,and_assoc]


/-! ## Iyaṅ, uvaṅ and their competitors

Source tags describe the final unit, and thus also allow compounds
and reduplicated stems. The suffix onset is after any preceding
augmentation. In 78 the next sound is simply the actual next sound,
not necessarily in a suffix. The homorganic classes relevant here
are i/ī and u/ū. We model the basic 77 prescription, separate from
the supplemental Vedic tanvādi cases reported in the commentary.

In 79 strī is the lexical word, not feminine reference or a
feminizing suffix. Shortened final stri in a compound is admitted
under the same identity, as in the Bālamanoramā under 80. In 81
we take the Nyāsa reading of iṇ as the root, not the sound class,
and distinguish ik and iṅ, prior to any separate extension to ik.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.78.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.79.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.80.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.81.htm
-/

def iClass (c : Char) := ['i','I'].contains c
def uClass (c : Char) := ['u','U'].contains c
def IClass (c : Char) := c = 'i' ∨ c = 'I'
def UClass (c : Char) := c = 'u' ∨ c = 'U'
private theorem iClass_iff (c : Char) : iClass c ↔ IClass c := by simp [iClass,IClass]
private theorem uClass_iff (c : Char) : uClass c ↔ UClass c := by simp [uClass,UClass]

inductive LastUnit where
  | snu | root | inGo | ik | ing | bhru | stri | other
  deriving DecidableEq
structure Simple extends Edge where
  source : LastUnit

def dhatu (s : LastUnit) :=
  [LastUnit.root,.inGo,.ik,.ing].contains s
def IsDhatu (s : LastUnit) :=
  s = .root ∨ s = .inGo ∨ s = .ik ∨ s = .ing
private theorem dhatu_iff (s : LastUnit) : dhatu s ↔ IsDhatu s := by simp [dhatu,IsDhatu]

def extended (x : Simple) :=
  onset ac x.following &&
    ((dhatu x.source && iClass x.last && x.allows [['i','y']]) ||
     ((dhatu x.source || [LastUnit.snu,.bhru].contains x.source) &&
       uClass x.last && x.allows [['u','v']]))
def Extended (x : Simple) :=
  Begins (· ∈ vowels) x.following ∧
  ((IsDhatu x.source ∧ IClass x.last ∧ x.out = x.left ++ ['i','y']) ∨
   ((IsDhatu x.source ∨ x.source = .snu ∨ x.source = .bhru) ∧
      UClass x.last ∧ x.out = x.left ++ ['u','v']))

private def anti : Affix := {tag := .other,sounds := "anti".toList}
private def succeed : Simple :=
  {left := "Apn".toList,last := 'u',source := .snu,following := anti,out := "Apnuv".toList}

-- coverage: 6.4.77 | exactExtended | Replace final i or ī by iy and u or ū by uv in the domain of śnu, a dhātu or bhrū before a vowel-initial affix.
-- reading: 6.4.77 | exactExtended | Kāśikā general prescription before yaṇ exceptions and competing grade rules. Vedic tanvādi supplementation separate. | Final unit, actual aṅga and suffix onset, proposed complete stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactExtended : RuleExact "6.4.77" extended Extended := by
  refine ⟨?_,⟨succeed,by decide⟩,⟨{succeed with source := .other},by decide⟩⟩
  intro x
  simp [extended,Extended,onset_iff ac_iff,dhatu_iff,iClass_iff,uClass_iff,allows_iff,and_assoc]

inductive Part where
  | abhyasa | other
  deriving DecidableEq
structure CopyBoundary where
  part : Part
  left : Text
  last : Char
  next : Char
  out : Text

def expansion (x : CopyBoundary) :=
  x.part == .abhyasa && ac x.next &&
    ((iClass x.last && !iClass x.next && x.out == x.left ++ ['i','y']) ||
     (uClass x.last && !uClass x.next && x.out == x.left ++ ['u','v']))
def Expansion (x : CopyBoundary) :=
  x.part = .abhyasa ∧ x.next ∈ vowels ∧
    ((IClass x.last ∧ x.next ≠ 'i' ∧ x.next ≠ 'I' ∧ x.out = x.left ++ ['i','y']) ∨
     (UClass x.last ∧ x.next ≠ 'u' ∧ x.next ≠ 'U' ∧ x.out = x.left ++ ['u','v']))

-- coverage: 6.4.78 | exactExpansion | Expand abhyāsa-final i or u classes to iy or uv before a dissimilar vowel.
-- reading: 6.4.78 | exactExpansion | Kāśikā uses the following sound, with no requirement that it start a suffix. Both lengths of the same class block. | Current reduplicative segment, its identity, immediately following sound and proposed result for the segment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactExpansion : RuleExact "6.4.78" expansion Expansion := by
  refine ⟨?_,⟨⟨.abhyasa,[],'i','e',['i','y']⟩,by decide⟩,
    ⟨⟨.abhyasa,[],'u','U',['u','v']⟩,by decide⟩⟩
  intro x
  simp [expansion,Expansion,ac_iff,iClass,uClass,IClass,UClass,and_assoc]

def woman (x : Simple) :=
  x.source == .stri && iClass x.last && onset ac x.following
def Woman (x : Simple) :=
  x.source = .stri ∧ IClass x.last ∧ Begins (· ∈ vowels) x.following
private theorem woman_iff (x : Simple) : woman x ↔ Woman x := by
  simp [woman,Woman,iClass_iff,onset_iff ac_iff,and_assoc]

def feminineIy (x : Simple) := woman x && x.allows [['i','y']]
def FeminineIy (x : Simple) := Woman x ∧ x.out = x.left ++ ['i','y']

private def women : Simple :=
  {left := "str".toList,last := 'I',source := .stri,
   following := {tag := .other,sounds := ['O']},out := "striy".toList}

-- coverage: 6.4.79 | exactFeminineIy | Substitute iy for the final vowel of lexical strī before a vowel-initial suffix.
-- reading: 6.4.79 | exactFeminineIy | Kāśikā with Nyāsa on word identity and the n-initial genitive plural after nuṭ. Base grant before 6.4.80. | Final lexical unit including shortened compound form, current onset and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactFeminineIy : RuleExact "6.4.79" feminineIy FeminineIy := by
  refine ⟨?_,⟨women,by decide⟩,
    ⟨{women with following := {tag := .other,sounds := "nAm".toList}},by decide⟩⟩
  intro x
  simp [feminineIy,FeminineIy,woman_iff,allows_iff]

def accusative (x : Simple) :=
  woman x && [Tag.am,.sas].contains x.following.tag && x.allows [['i','y'],[x.last]]
def Accusative (x : Simple) :=
  Woman x ∧ (x.following.tag = .am ∨ x.following.tag = .sas) ∧
    (x.out = x.left ++ ['i','y'] ∨ x.out = x.left ++ [x.last])

private def directObject : Simple :=
  {women with following := {tag := .am,sounds := "am".toList},out := "strI".toList}

-- coverage: 6.4.80 | exactAccusative | Permit iy or preservation of the final vowel of strī before am and śas.
-- reading: 6.4.80 | exactAccusative | Kāśikā takes the strī substitution as optional for these two endings, prior to vowel coalescence. | Final lexical unit, am or śas distinguished from homophonous sounds, current onset and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactAccusative : RuleExact "6.4.80" accusative Accusative := by
  refine ⟨?_,⟨directObject,by decide⟩,⟨women,by decide⟩⟩
  intro x
  simp [accusative,Accusative,woman_iff,allows_iff,and_assoc]

theorem bothAccusatives :
    accusative directObject ∧ accusative {directObject with out := "striy".toList} := by decide

def goY (x : Simple) :=
  x.source == .inGo && iClass x.last && onset ac x.following && x.allows [['y']]
def GoY (x : Simple) :=
  x.source = .inGo ∧ IClass x.last ∧ Begins (· ∈ vowels) x.following ∧ x.out = x.left ++ ['y']

private def go : Simple := {left := [],last := 'i',source := .inGo,following := anti,out := ['y']}

-- coverage: 6.4.81 | exactGoY | Substitute y for the i vowel of iṇ before a vowel-initial affix.
-- reading: 6.4.81 | exactGoY | Kāśikā and Nyāsa take the root iṇ as an exception to iyaṅ, prior to competition from guṇa or vṛddhi. No blanket extension to ik. | Lexical identity, visible final vowel, following affix onset and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactGoY : RuleExact "6.4.81" goY GoY := by
  refine ⟨?_,⟨go,by decide⟩,⟨{go with source := .ing},by decide⟩⟩
  intro x
  simp [goY,GoY,iClass_iff,onset_iff ac_iff,allows_iff,and_assoc]

theorem goAgainstIy :
    goY go ∧ ¬ extended go ∧ extended {go with out := ['i','y']} ∧
    ¬ goY {go with out := ['i','y']} := by decide


/-! ## Non-single-vowel aṅgas

A separate cut identifies the material of the final dhātu. A cluster
crossing that cut is not a cluster of the root. In a compound the
relation of the prior member to this root distinguishes gati and
kāraka from e.g. the attributive parama. The restriction excludes
other prior members. It does not demand a preceding compound member
in a simple or reduplicated aṅga.

As in the Kāśikā and Bālamanoramā, we test these two yaṇ grants
before the subsequent exclusions for bhū and sudhī, etc.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.83.htm
-/

inductive Prior where
  | noMember | gati | karaka | other
  deriving DecidableEq

structure Many where
  source : LastUnit
  prior : Prior
  outside : Text
  internal : Text
  last : Char
  affix : Affix
  sup : Bool
  out : Text

private def beforeLast (x : Many) := x.outside ++ x.internal

def manySite (x : Many) :=
  dhatu x.source && x.prior != .other && (beforeLast x).any ac &&
    !cluster x.internal.reverse && onset ac x.affix

def InternalPair (s : Text) := ∃ t c d, s = t ++ [c,d] ∧ Hal c ∧ Hal d
def ManySite (x : Many) :=
  IsDhatu x.source ∧ (x.prior = .noMember ∨ x.prior = .gati ∨ x.prior = .karaka) ∧
  (∃ v ∈ x.outside ++ x.internal, v ∈ vowels) ∧ ¬InternalPair x.internal ∧
  Begins (· ∈ vowels) x.affix

private theorem internal_iff (s : Text) : cluster s.reverse ↔ InternalPair s := by
  rw [cluster_iff]
  constructor
  · rintro ⟨d,c,t,h,hd,hc⟩
    exact ⟨t.reverse,c,d,by simpa using congrArg List.reverse h,hc,hd⟩
  · rintro ⟨t,c,d,rfl,hc,hd⟩
    exact ⟨d,c,t.reverse,by simp,hd,hc⟩

private theorem prior_iff (p : Prior) :
    (p != .other) ↔ p = .noMember ∨ p = .gati ∨ p = .karaka := by
  cases p <;> decide

private theorem many_iff (x : Many) : manySite x ↔ ManySite x := by
  have h : (!cluster x.internal.reverse) ↔ ¬ InternalPair x.internal := by
    simp [← internal_iff]
  simp only [manySite,ManySite,Bool.and_eq_true,h,dhatu_iff,prior_iff,
    onset_iff ac_iff,List.any_eq_true,ac_iff,beforeLast,and_assoc]

def manyY (x : Many) :=
  manySite x && iClass x.last && x.out == beforeLast x ++ ['y']
def ManyY (x : Many) :=
  ManySite x ∧ IClass x.last ∧ x.out = x.outside ++ x.internal ++ ['y']

private def unni : Many :=
  ⟨.root,.gati,"un".toList,['n'],'I',{tag := .other,sounds := ['O']},true,"unny".toList⟩
private def barley : Many :=
  {unni with prior := .karaka,outside := "yava".toList,internal := ['k','r'],
             out := "yavakry".toList}

-- coverage: 6.4.82 | exactManyY | Replace final root i or ī by y before a vowel-initial suffix in an aṅga with another vowel and no immediately preceding root-internal cluster.
-- reading: 6.4.82 | exactManyY | Kāśikā with gati or kāraka restriction on preceding members, distinguishing un-nī and yava-krī. Before later lexical restrictions. | Current root boundary, identity, prior member relation, suffix onset and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactManyY : RuleExact "6.4.82" manyY ManyY := by
  refine ⟨?_,⟨unni,by decide⟩,⟨barley,by decide⟩⟩
  intro x
  simp [manyY,ManyY,many_iff,iClass_iff,beforeLast,and_assoc]

def manyV (x : Many) :=
  x.sup && manySite x && uClass x.last && x.out == beforeLast x ++ ['v']
def ManyV (x : Many) :=
  x.sup ∧ ManySite x ∧ UClass x.last ∧ x.out = x.outside ++ x.internal ++ ['v']

private def thresh : Many :=
  ⟨.root,.karaka,"Kala".toList,['p'],'U',{tag := .other,sounds := ['O']},true,
    "Kalapv".toList⟩
private def cut : Many :=
  ⟨.root,.noMember,"lu".toList,['l'],'U',ending .other "atus",false,"lulv".toList⟩

-- coverage: 6.4.83 | exactManyV | Replace final root u or ū by v in the same multi-vowel domain specifically before vowel-initial sup.
-- reading: 6.4.83 | exactManyV | Kāśikā retains the preceding-member and root-internal cluster restrictions and excludes verbal endings, before later lexical exceptions. | Aṅga with root boundary, member relation, sup identity, current suffix and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
theorem exactManyV : RuleExact "6.4.83" manyV ManyV := by
  refine ⟨?_,⟨thresh,by decide⟩,⟨cut,by decide⟩⟩
  intro x
  simp [manyV,ManyV,many_iff,uClass_iff,beforeLast,and_assoc]

theorem boundaryMatters :
    manyY unni ∧ ¬ manyY {unni with outside := ['u'],internal := ['n','n']} ∧
    ¬ manyY {unni with prior := .other} ∧
    manyV thresh ∧ ¬ manyV {thresh with sup := false} := by decide

end Panini.Certified.StemChanges

