import Panini.RuleExact
import Panini.Certified.WordEndings
import Panini.Certified.Consonants

/-!
# Local form, visibility and substitutions in the Tripādī

Readings follow the [Puṣpā Kāśikā on 8.2](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/)
and [8.4](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/).
The queries concern individual contributions before later rules
or specific exceptions, except where their composition is indicated.
A local edit takes grammatical analysis, boundaries, lexical identities
and the current visible segments as inputs. It returns the replacement
at the specified locus. All material outside the edit is unchanged.
IAST keys denote grammatical individuals through changes of spelling.
-/

namespace Panini.Certified.ConsonantChoice

/-! ## Which side of an edit is visible?

Use the zero-based positions in the 3,983-entry text. There are
108 + 119 + 68 entries from 8.2.1 to the end. The address of a
principle invoked at the time of an operation is the effective
address of its use (kāryakāla). The observer of a competing rule
is the operation under consideration, not the early citation of
the conflict principle. Specialization is a relation between rules
supplied by the parse of their scopes. The specific exception can
defeat its general rule even when later. Independent visibility
exceptions are distinct operations on this default relation.

The carrier records the entire stretch affected by one rule
application. A result includes *which* side is read, even when
their sound projections coincide. There is no claim to schedule
all applications automatically.
-/

abbrev PlaceInText := Fin 3983
def tripadi : PlaceInText := ⟨3688,by decide⟩
def nLopa : PlaceInText := ⟨3694,by decide⟩
def mu : PlaceInText := ⟨3767,by decide⟩
def na : PlaceInText := ⟨3516,by decide⟩

inductive Seen where | old | new
  deriving DecidableEq

structure Inspection where
  observer : PlaceInText
  producer : PlaceInText
  generalizations : List PlaceInText := []
  old : List Sound
  new : List Sound
  out : Seen × List Sound

def readForm (q : Inspection) (hidden : Bool) :=
  q.out == if hidden then (.old,q.old) else (.new,q.new)

def Reading (q : Inspection) (p : Prop) :=
  (p ∧ q.out = (.old,q.old)) ∨ (¬p ∧ q.out = (.new,q.new))

theorem read_iff (q : Inspection) (b : Bool) (p : Prop) (h : b = true ↔ p) :
    readForm q b = true ↔ Reading q p := by
  cases b <;> simp_all [readForm,Reading]

def obscures (q : Inspection) :=
  q.producer.val >= 3983 - (108 + 119 + 68) &&
    q.observer.val < q.producer.val && !q.generalizations.contains q.observer

def Prior (q : Inspection) :=
  tripadi ≤ q.producer ∧ q.observer < q.producer ∧ q.observer ∉ q.generalizations

theorem obscures_iff (q : Inspection) : obscures q = true ↔ Prior q := by
  simp [obscures,Prior,tripadi,Fin.le_def,Fin.lt_def,and_assoc]
  exact fun _ _ => Iff.rfl

def inspect (q : Inspection) := readForm q (obscures q)
def InspectSpec (q : Inspection) := Reading q (Prior q)

private def rajabhi : Inspection :=
  {observer := ⟨3184,by decide⟩,producer := nLopa,old := [.a,.n],new := [.a],out := (.old,[.a,.n])}

-- coverage: 8.2.1 | exactPrior | Make a later Tripādī edit invisible to an earlier operation except to its own general rule, restoring the prior form.
-- reading: 8.2.1 | exactPrior | Kāśikā on both earlier sections and earlier Tripādī rules, using effective positions and the apavāda exception before specific visibility overrides. | Effective text positions, general rules specialized by the producer, both sides of one edit and the returned reading. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactPrior : RuleExact "8.2.1" inspect InspectSpec := by
  refine ⟨?_,⟨rajabhi,by decide⟩,⟨{rajabhi with out := (.new,[.a])},by decide⟩⟩
  intro q
  exact read_iff _ _ _ (obscures_iff q)

example : inspect {observer := ⟨3718,by decide⟩,producer := ⟨3719,by decide⟩,generalizations := [⟨3718,by decide⟩],old := [.h],new := [.gh],out := (.new,[.gh])} := by decide

inductive Operation where
  | replaceSup | beforeSup | pitch | designation | tuk | other
  deriving DecidableEq

structure NView where
  step : Inspection
  acts : List Operation
  nextKrt : Bool := false

def relevant (q : NView) := q.acts.any fun x =>
  match x with
  | .replaceSup | .beforeSup | .pitch | .designation => true
  | .tuk => q.nextKrt
  | _ => false

def Relevant (q : NView) :=
  Operation.replaceSup ∈ q.acts ∨ Operation.beforeSup ∈ q.acts ∨
  Operation.pitch ∈ q.acts ∨ Operation.designation ∈ q.acts ∨
  (Operation.tuk ∈ q.acts ∧ q.nextKrt = true)

theorem relevant_iff (q : NView) : relevant q = true ↔ Relevant q := by
  unfold relevant Relevant
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x,h,e⟩
    cases x <;> simp_all
  · rintro (h|h|h|h|⟨h,e⟩)
    · exact ⟨_,h,rfl⟩
    · exact ⟨_,h,rfl⟩
    · exact ⟨_,h,rfl⟩
    · exact ⟨_,h,rfl⟩
    · exact ⟨_,h,e⟩

def inspectN (q : NView) :=
  q.step.producer == nLopa && readForm q.step (obscures q.step && relevant q)
def InspectNSpec (q : NView) :=
  q.step.producer = nLopa ∧ Reading q.step (Prior q.step ∧ Relevant q)

-- coverage: 8.2.2 | exactNView | Narrow earlier invisibility of nominal n-deletion to both kinds of sup operation, accent, designation and tuk before kṛt.
-- reading: 8.2.2 | exactNView | Kāśikā niyama includes operations on sup and before sup, with kṛt qualifying tuk alone. | An actual 8.2.7 edit, effective positions, observer actions, suffix class and proposed reading. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactNView : RuleExact "8.2.2" inspectN InspectNSpec := by
  refine ⟨?_,⟨⟨rajabhi,[.replaceSup],false⟩,by decide⟩,
    ⟨⟨rajabhi,[.tuk],false⟩,by decide⟩⟩
  intro q
  simp only [inspectN,InspectNSpec,Bool.and_eq_true,beq_iff_eq]
  exact and_congr_right fun _ => read_iff _ _ _ (by simp [obscures_iff,relevant_iff])

def inspectMu (q : Inspection) :=
  q.producer == mu && q.observer == na && readForm q false

def InspectMuSpec (q : Inspection) :=
  q.producer = mu ∧ q.observer = na ∧ q.out = (.new,q.new)

private def amu : Inspection :=
  {producer := mu,observer := na,old := [.a,.d,.a],new := [.a,.m,.u],out := (.new,[.a,.m,.u])}

-- coverage: 8.2.3 | exactMuView | Make the actual result of the 8.2.80 mu substitution visible when applying 7.3.120 nā.
-- reading: 8.2.3 | exactMuView | Kāśikā first interpretation, leaving further length inhibition to the independent sannipāta principle. | Observer and producer positions and an actual edit with its input, result and proposed reading. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactMuView : RuleExact "8.2.3" inspectMu InspectMuSpec := by
  refine ⟨?_,⟨amu,by decide⟩,⟨{amu with out := (.old,amu.old)},by decide⟩⟩
  intro q
  simp [inspectMu,InspectMuSpec,readForm,and_assoc]

example : inspectMu amu = true ∧ inspect amu = false := by decide



/-! ## Contacts

Only the output of the focused substitution is listed. An empty
right context means pause. A pada boundary can also occur with a
nonempty right context. The suffix or following word must be in
contact. The bare Sound projection suffices because these tests
never distinguish lengths or accents. A root key is supplied if
and only if the focused sound ends the root.

Use the plain jhal environment of the Kāśikā. For kruñc follow
its last explanation at 30. The visible segment before c at
that stage is n, since the anusvāra and subsequent ñ have yet
to become visible. The proposal of 30 precedes the exceptions
for particular roots.
-/

open Batch.B200 (Place stop varga nasal)

structure Contact where
  x : Sound
  right : List Sound := []
  padaEnd : Bool := true
  root : Option String := none
  affixes : List String := []
  out : Sound

def jhal (sym : Sound) := (decode .jh 14).contains sym
def Jhal (sym : Sound) :=
  sym ∈ [Sound.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d,.kh,.ph,.ch,.«ṭh»,.th,
       .c,.«ṭ»,.t,.k,.p,.«ś»,.«ṣ»,.s,.h]

theorem jhal_iff (x : Sound) : jhal x = true ↔ Jhal x := by
  have h : decode .jh 14 = [Sound.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d,.kh,.ph,
      .ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p,.«ś»,.«ṣ»,.s,.h] := by decide
  simp only [jhal,Jhal,h,List.contains_iff_mem]

def contact (q : Contact) := q.padaEnd || q.right.head?.any jhal
def ContactSpec (q : Contact) :=
  q.padaEnd = true ∨ ∃ dest ys, q.right = dest :: ys ∧ Jhal dest

theorem contact_iff (q : Contact) : contact q = true ↔ ContactSpec q := by
  cases h : q.right <;> simp [contact,ContactSpec,h,jhal_iff]

def velarize : Sound → Option Sound
  | .c => some .k | .ch => some .kh | .j => some .g | .jh => some .gh
  | .«ñ» => some .«ṅ» | _ => none

def ToVelar (x dest : Sound) :=
  (∃ item a, x = stop .palatal item a ∧ dest = stop .velar item a) ∨
    (x = nasal .palatal ∧ dest = nasal .velar)

theorem velarize_iff (x dest : Sound) : velarize x = some dest ↔ ToVelar x dest := by
  cases x <;> simp [velarize,ToVelar,Bool.exists_bool,stop,nasal,eq_comm]

def cu (q : Contact) := contact q && velarize q.x == some q.out
def CuSpec (q : Contact) := ContactSpec q ∧ ToVelar q.x q.out

private def pak : Contact := {x := .c,padaEnd := false,right := [.t,.a],out := .k}

-- coverage: 8.2.30 | exactCu | Change any of the five palatals to its corresponding velar before jhal or at pada end.
-- reading: 8.2.30 | exactCu | Kāśikā general rule with the final kruñc explanation, before the special ṣ prescription. | Visible segment, following context, grammatical boundary and proposed replacement. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactCu : RuleExact "8.2.30" cu CuSpec := by
  refine ⟨?_,⟨pak,by decide⟩,⟨{pak with right := [.a]},by decide⟩⟩
  intro q
  simp [cu,CuSpec,contact_iff,velarize_iff]

def special (q : Contact) := q.root.any fun r =>
  (r == "vraśc" && q.x == .c) ||
  (["bhrasj","sṛj","mṛj","yaj","rāj","bhrāj"].contains r && q.x == .j) ||
  [Sound.ch,.«ś»].contains q.x

def Special (q : Contact) :=
  ∃ r, q.root = some r ∧
    ((r = "vraśc" ∧ q.x = .c) ∨
    ((r = "bhrasj" ∨ r = "sṛj" ∨ r = "mṛj" ∨ r = "yaj" ∨ r = "rāj" ∨ r = "bhrāj") ∧
      q.x = .j) ∨ q.x = .ch ∨ q.x = .«ś»)

theorem special_iff (q : Contact) : special q = true ↔ Special q := by
  cases h : q.root <;> simp [special,Special,h,or_assoc]

def turn (q : Contact) := contact q && special q && q.out == .«ṣ»
def TurnSpec (q : Contact) := ContactSpec q ∧ Special q ∧ q.out = .«ṣ»

private def samraj : Contact := {x := .j,root := some "rāj",out := .«ṣ»}

-- coverage: 8.2.36 | exactTurn | Give ṣ for the seven cited roots and roots ending in ch or ś at pada end or before jhal.
-- reading: 8.2.36 | exactTurn | Kāśikā sūtra proper, before jaś and without the separate pari-vraj supplement. The key vraśc covers the root also cited as vrasc. | Final root identity and visible last consonant, syllabically adjoining sounds, boundary and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactTurn : RuleExact "8.2.36" turn TurnSpec := by
  refine ⟨?_,⟨samraj,by decide⟩,⟨{samraj with root := some "bhaj"},by decide⟩⟩
  intro q
  simp [turn,TurnSpec,contact_iff,special_iff,and_assoc]

/-! ### Aspiration transferred to a baś

The input identifies the extent of the root containing the focused
consonant. For 37 a monosyllabic final portion can be inside a
longer root. Such a portion containing the focus exists exactly
when at most one vowel remains to its right and at least one vowel
is available overall. If it lies to the left, one can start the
portion at the last such vowel. This covers the d of gardabh after
final a-loss as well as intensive examples. For 38 use the actual
reduplicated dadh of dhā after deletion, excluding lexical dadh.
-/

structure Shift where
  earlier : List Sound := []
  x : Sound
  rest : List Sound
  right : List Sound := []
  padaEnd : Bool := false
  underlyingRoot : String
  doubled : Bool := false
  out : Sound

def vowel (sym : Sound) := (decode .a 4).contains sym
def Vowel (sym : Sound) := sym ∈ [Sound.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au]

theorem vowel_iff (x : Sound) : vowel x = true ↔ Vowel x := by
  have e : decode .a 4 = [.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au] := by decide
  simp only [vowel,Vowel,e,List.contains_iff_mem]

def breath (sym : Sound) :=
  if (decode .b 10).contains sym then (varga sym).map (stop · true true) else none

def Breath (x dest : Sound) :=
  (x = .b ∧ dest = .bh) ∨ (x = .g ∧ dest = .gh) ∨
  (x = .«ḍ» ∧ dest = .«ḍh») ∨ (x = .d ∧ dest = .dh)

theorem breath_iff (x dest : Sound) : breath x = some dest ↔ Breath x dest := by
  have e : decode .b 10 = [.b,.g,.«ḍ»,.d] := by decide
  cases x <;> simp [breath,Breath,e,varga,stop,eq_comm]

def endsJhas (xs : List Sound) := xs.reverse.head?.any (decode .jh 9).contains
def EndsJhas (xs : List Sound) :=
  ∃ z zs, xs.reverse = z :: zs ∧ z ∈ [Sound.jh,.bh,.gh,.«ḍh»,.dh]

theorem endsJhas_iff (xs : List Sound) : endsJhas xs = true ↔ EndsJhas xs := by
  have e : decode .jh 9 = [.jh,.bh,.gh,.«ḍh»,.dh] := by decide
  cases h : xs.reverse <;> simp [endsJhas,EndsJhas,h,e]

def beforeS (xs : List Sound) :=
  xs.head? == some .s || (xs.head? == some .dh && xs.tail.head? == some .v)
def BeforeS (xs : List Sound) := (∃ ys, xs = .s :: ys) ∨ ∃ ys, xs = .dh :: .v :: ys

theorem beforeS_iff (xs : List Sound) : beforeS xs = true ↔ BeforeS xs := by
  cases xs with
  | nil => simp [beforeS,BeforeS]
  | cons x xs => cases xs <;> simp [beforeS,BeforeS]

def oneVowel (q : Shift) :=
  let xs := q.rest.filter vowel
  xs.length == 1 || (xs.isEmpty && q.earlier.any vowel)

def OneVowel (q : Shift) :=
  (∃ item, q.rest.filter vowel = [item]) ∨
  (q.rest.filter vowel = [] ∧ ∃ item ∈ q.earlier, Vowel item)

theorem oneVowel_iff (q : Shift) : oneVowel q = true ↔ OneVowel q := by
  cases h : q.rest.filter vowel with
  | nil => simp [oneVowel,OneVowel,h,vowel_iff]
  | cons x xs => cases xs <;> simp [oneVowel,OneVowel,h]

def aspire (q : Shift) :=
  endsJhas q.rest && (q.padaEnd || beforeS q.right) && oneVowel q &&
    breath q.x == some q.out

def AspireSpec (q : Shift) :=
  EndsJhas q.rest ∧ (q.padaEnd = true ∨ BeforeS q.right) ∧ OneVowel q ∧ Breath q.x q.out

private def budh : Shift :=
  {x := .b,rest := [.o,.dh],right := [.s,.y,.a],underlyingRoot := "budh",out := .bh}

-- coverage: 8.2.37 | exactAspire | Aspirate the homorganic baś of a one-vowel ending portion of a jhaṣ-final root at pada end or before s or dhv.
-- reading: 8.2.37 | exactAspire | Kāśikā dhātor avayava reading includes a portion of a larger or intensive root and excludes bare dh. | Visible extent of the root split around the candidate, current ending, right context and proposed substitute. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactAspire : RuleExact "8.2.37" aspire AspireSpec := by
  refine ⟨?_,⟨budh,by decide⟩,⟨{budh with right := [.dh,.i]},by decide⟩⟩
  intro q
  simp [aspire,AspireSpec,endsJhas_iff,beforeS_iff,oneVowel_iff,breath_iff,and_assoc]

def doubledDha (q : Shift) :=
  q.doubled && q.underlyingRoot == "dhā" && q.earlier.isEmpty && q.x == .d &&
  q.rest == [Sound.a,.dh] &&
  (beforeS q.right || q.right.head?.any [Sound.t,.th].contains) &&
  breath q.x == some q.out

def DoubledDhaSpec (q : Shift) :=
  q.doubled = true ∧ q.underlyingRoot = "dhā" ∧ q.earlier = [] ∧
  q.x = .d ∧ q.rest = [.a,.dh] ∧
  (BeforeS q.right ∨ ∃ x xs, q.right = x :: xs ∧ (x = .t ∨ x = .th)) ∧ q.out = .dh

private def dadh : Shift :=
  {x := .d,rest := [.a,.dh],right := [.t],underlyingRoot := "dhā",doubled := true,out := .dh}

-- coverage: 8.2.38 | exactDoubledDha | In reduplicated dadh of dhā aspirate the copy d before t, th, s or dhv following the root.
-- reading: 8.2.38 | exactDoubledDha | Kāśikā adds t and th and preserves s and dhv, requiring the jhaṣ-final form rather than dadhā. | Root identity, reduplication, current root extent, following sequence and proposed substitution. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactDoubledDha : RuleExact "8.2.38" doubledDha DoubledDhaSpec := by
  refine ⟨?_,⟨dadh,by decide⟩,⟨{dadh with doubled := false,underlyingRoot := "dadh"},by decide⟩⟩
  intro q
  by_cases e : q.x = .d <;> cases h : q.right <;>
    simp [doubledDha,DoubledDhaSpec,breath_iff,Breath,beforeS_iff,e,h,and_assoc]


/-! ### Voice at a word end, in a contact and at pause

Use the formal jaś correspondences by place, including the
sibilants and h. See [the detailed table at 8.2.39](https://sanskritvidya.com/panini/8/2/39).
An entry for h does not assert that h survives 8.2.31. Likewise
a pada-final s with a special prescription of ru uses that separate
prescription. These operations express local proposals.

At the car step h has already been treated before a jhal and at
pada end. The three sibilants remain themselves in car. See
[the commentary on 8.4.55](https://www.ashtadhyayi.com/sutraani/sk121).
At pause the choice is against the current sound, normally the
result of earlier jaś, not against the original spelling.
-/

def placeOf (x : Sound) : Option Place :=
  match x with
  | .h => some .velar
  | .«ś» => some .palatal
  | .«ṣ» => some .retroflex
  | .s => some .dental
  | _ => varga x

def voice (x : Sound) :=
  if jhal x then (placeOf x).map (stop · true false) else none

def Voice (x z : Sound) :=
  (x ∈ [Sound.k,.kh,.g,.gh,.h] ∧ z = .g) ∨
  (x ∈ [Sound.c,.ch,.j,.jh,.«ś»] ∧ z = .j) ∨
  (x ∈ [Sound.«ṭ»,.«ṭh»,.«ḍ»,.«ḍh»,.«ṣ»] ∧ z = .«ḍ») ∨
  (x ∈ [Sound.t,.th,.d,.dh,.s] ∧ z = .d) ∨
  (x ∈ [Sound.p,.ph,.b,.bh] ∧ z = .b)

theorem voice_iff (x z : Sound) : voice x = some z ↔ Voice x z := by
  have h : decode .jh 14 = [Sound.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d,.kh,.ph,
      .ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p,.«ś»,.«ṣ»,.s,.h] := by decide
  cases x <;> simp [voice,jhal,h,Voice,placeOf,varga,stop,eq_comm]

def finalVoiced (q : Contact) := q.padaEnd && voice q.x == some q.out
def FinalVoicedSpec (q : Contact) := q.padaEnd = true ∧ Voice q.x q.out

-- coverage: 8.2.39 | exactFinalVoiced | Take any jhal to its same-place jaś at pada end without a condition on what follows.
-- reading: 8.2.39 | exactFinalVoiced | Kāśikā and the formal jaś table before separate exceptions, including the ru prescription. | Current consonant, pada boundary, adjoining sounds if any and proposed local replacement. | https://sanskritvidya.com/panini/8/2/39
theorem exactFinalVoiced : RuleExact "8.2.39" finalVoiced FinalVoicedSpec := by
  refine ⟨?_,⟨{x := .«ṣ»,out := .«ḍ»},by decide⟩,
    ⟨{x := .s,right := [.t],padaEnd := false,out := .d},by decide⟩⟩
  intro q
  simp [finalVoiced,FinalVoicedSpec,voice_iff]

def beforeVoiced (q : Contact) :=
  q.right.head?.any (decode .jh 10).contains && voice q.x == some q.out

def BeforeVoicedSpec (q : Contact) :=
  (∃ z zs, q.right = z :: zs ∧ z ∈ [Sound.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d]) ∧
  Voice q.x q.out

private def labdha : Contact := {x := .bh,right := [.dh,.a],padaEnd := false,out := .b}

-- coverage: 8.4.53 | exactBeforeVoiced | A jhal takes its jaś before any of the ten jhaś sounds, including inside a word.
-- reading: 8.4.53 | exactBeforeVoiced | Kāśikā with the full place correspondences used for 8.2.39, without inheriting the finality condition. | Consonant, immediately following visible sounds in contact and proposed replacement. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactBeforeVoiced : RuleExact "8.4.53" beforeVoiced BeforeVoicedSpec := by
  refine ⟨?_,⟨labdha,by decide⟩,⟨{labdha with right := [.m]},by decide⟩⟩
  intro q
  have e : decode .jh 10 = [.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d] := by decide
  cases h : q.right <;> simp [beforeVoiced,BeforeVoicedSpec,voice_iff,h,e]

def car (x : Sound) : Option Sound :=
  if jhal x && x != .h then
    if (decode .«ś» 13).contains x then some x else (varga x).map (stop · false false)
  else none

def Car (x z : Sound) :=
  (x ∈ [Sound.k,.kh,.g,.gh] ∧ z = .k) ∨ (x ∈ [Sound.c,.ch,.j,.jh] ∧ z = .c) ∨
  (x ∈ [Sound.«ṭ»,.«ṭh»,.«ḍ»,.«ḍh»] ∧ z = .«ṭ») ∨ (x ∈ [Sound.t,.th,.d,.dh] ∧ z = .t) ∨
  (x ∈ [Sound.p,.ph,.b,.bh] ∧ z = .p) ∨ ((x = .«ś» ∨ x = .«ṣ» ∨ x = .s) ∧ z = x)

private def byArticulation : Sound → Option Sound
  | .k | .kh | .g | .gh => some .k
  | .c | .ch | .j | .jh => some .c
  | .«ṭ» | .«ṭh» | .«ḍ» | .«ḍh» => some .«ṭ»
  | .t | .th | .d | .dh => some .t
  | .p | .ph | .b | .bh => some .p
  | .s => some .s | .«ṣ» => some .«ṣ» | .«ś» => some .«ś»
  | _ => none

private theorem car_table (x : Sound) : car x = byArticulation x := by
  cases x <;> rfl

theorem car_iff (x z : Sound) : car x = some z ↔ Car x z := by
  rw [car_table]
  cases x <;> simp [byArticulation,Car,eq_comm]

def hardContact (q : Contact) :=
  q.right.head?.any (decode .kh 13).contains && car q.x == some q.out

def HardContactSpec (q : Contact) :=
  (∃ z zs, q.right = z :: zs ∧
    z ∈ [Sound.kh,.ph,.ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p,.«ś»,.«ṣ»,.s]) ∧ Car q.x q.out

-- coverage: 8.4.55 | exactHard | Take a current jhal to car before khar, preserving sibilants and removing both stop voice and aspiration.
-- reading: 8.4.55 | exactHard | Kāśikā with the explicit car correspondences and prior treatment of h under 8.2.31. | Current post-h-treatment consonant, complete right context in contact and proposed substitute. | https://www.ashtadhyayi.com/sutraani/sk121
theorem exactHard : RuleExact "8.4.55" hardContact HardContactSpec := by
  refine ⟨?_,⟨{x := .dh,right := [.s],padaEnd := false,out := .t},by decide⟩,
    ⟨{x := .dh,right := [.s],out := .d},by decide⟩⟩
  intro q
  have e : decode .kh 13 = [.kh,.ph,.ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p,.«ś»,.«ṣ»,.s] := by decide
  cases h : q.right <;> simp [hardContact,HardContactSpec,car_iff,h,e]

def pause (q : Contact) :=
  q.padaEnd && q.right.isEmpty && (car q.x).any (fun z => [z,q.x].contains q.out)

def PauseSpec (q : Contact) :=
  q.padaEnd = true ∧ q.right = [] ∧ ∃ z, Car q.x z ∧ (q.out = q.x ∨ q.out = z)

private def vag : Contact := {x := .g,out := .g}

-- coverage: 8.4.56 | exactPause | At pause offer the car or the unchanged current consonant of the final jhal.
-- reading: 8.4.56 | exactPause | Kāśikā with Nyāsa retaining the previous jaś on the other branch, after earlier treatment of h. | Current word-final segment, pause determined by empty right context and proposed output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactPause : RuleExact "8.4.56" pause PauseSpec := by
  refine ⟨?_,⟨vag,by decide⟩,⟨{vag with right := [.a]},by decide⟩⟩
  intro q
  simp only [pause,PauseSpec,← car_iff]
  cases car q.x <;> simp [or_comm,and_assoc]

example : finalVoiced {x := .k,out := .g} ∧ pause vag ∧ pause {vag with out := .k} := by
  decide




/-! ## Special pada-final sources

For 62 the relevant property belongs to the root. The input
affixes list contains the suffixes prescribed for that root by the
grammatical inventory, independently of the suffix of this particular
form. Thus dṛś can qualify even in a kvip derivation. Use Kāśikā's
general reading, including its noted consequence for rajjusṛj.
For the actual ku substitute use the place transfer of a stop,
ṅ for a nasal, kh for ś (Nyāsa) and gh for h. This is before any jaś.
For uṣṇih, follow the Bālamanoramā on the Kaumudī's halanta feminine
paradigm. The override of 8.2.31 there parallels that of 8.2.36 for
dṛś. Jaś and car subsequently account for uṣṇig and uṣṇik.
https://sa.wikisource.org/wiki/पृष्ठम्:सिद्धान्तकौमुदी_(बालमनोरमा_पूर्व_१-२).djvu/११९
In particular, the surviving n of añc after cluster loss must
not be confused with an oral stop.
-/

def shiftToKu (x : Sound) : Option Sound :=
  if (decode .«ñ» 7).contains x then some .«ṅ»
  else if (decode .«ś» 13).contains x then some .kh
  else if x == .h then some .gh
  else if (decode .jh 12).contains x then
    some (stop .velar ((decode .jh 10).contains x)
      ([Sound.kh,.ch,.«ṭh»,.th,.ph,.gh,.jh,.«ḍh»,.dh,.bh].contains x))
  else none

def Ku (x z : Sound) :=
  (x ∈ [Sound.k,.c,.«ṭ»,.t,.p] ∧ z = .k) ∨
  (x ∈ [Sound.g,.j,.«ḍ»,.d,.b] ∧ z = .g) ∨
  (x ∈ [Sound.kh,.ch,.«ṭh»,.th,.ph,.«ś»,.«ṣ»,.s] ∧ z = .kh) ∨
  (x ∈ [Sound.gh,.jh,.«ḍh»,.dh,.bh,.h] ∧ z = .gh) ∨
  (x ∈ [Sound.«ṅ»,.«ñ»,.«ṇ»,.n,.m] ∧ z = .«ṅ»)

private def kuColumn : Sound → Option Sound
  | .k | .c | .«ṭ» | .t | .p => some .k
  | .g | .j | .«ḍ» | .d | .b => some .g
  | .kh | .ch | .«ṭh» | .th | .ph | .«ś» | .«ṣ» | .s => some .kh
  | .gh | .jh | .«ḍh» | .dh | .bh | .h => some .gh
  | .«ṅ» | .«ñ» | .«ṇ» | .n | .m => some .«ṅ»
  | _ => none

theorem ku_iff (x z : Sound) : shiftToKu x = some z ↔ Ku x z := by
  have col : shiftToKu x = kuColumn x := by cases x <;> rfl
  rw [col]
  cases x <;> simp [kuColumn,Ku,eq_comm]

def kvin (q : Contact) := q.padaEnd && q.root.isSome &&
  q.affixes.contains "kvin" && shiftToKu q.x == some q.out

def KvinSpec (q : Contact) :=
  q.padaEnd = true ∧ (∃ r, q.root = some r) ∧ "kvin" ∈ q.affixes ∧ Ku q.x q.out

private def drs : Contact :=
  {x := .«ś»,root := some "dṛś",affixes := ["kvip","kvin"],out := .kh}

-- coverage: 8.2.62 | exactKvin | Substitute ku at the end of a pada from a root licensed for kvin, even in a different derivation.
-- reading: 8.2.62 | exactKvin | Kāśikā bahuvrīhi reading with immediate kh for ś per Nyāsa and gh for h per Bālamanoramā, before jaś. | Root ending at the focus, suffix inventory governing that root, available final, pada boundary and replacement. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/nyAsaH/13/
theorem exactKvin : RuleExact "8.2.62" kvin KvinSpec := by
  refine ⟨?_,⟨drs,by decide⟩,⟨{drs with padaEnd := false,right := [.a]},by decide⟩⟩
  intro q
  cases h : q.root <;> simp [kvin,KvinSpec,h,ku_iff,and_assoc]

private def usnih : Contact :=
  {x := .h,root := some "snih",affixes := ["kvin"],out := .gh}

example : kvin usnih ∧ ¬kvin {usnih with out := .«ḍh»} ∧
    ¬kvin {usnih with out := .g} ∧
    ¬kvin {usnih with padaEnd := false, right := [.au]} ∧
    finalVoiced {x := .gh,out := .g} ∧ pause vag ∧ pause {vag with out := .k} := by
  decide

def disappear (q : Contact) := q.padaEnd && q.root == some "naś" && q.x == .«ś» &&
  (shiftToKu q.x == some q.out || turn q)

def DisappearSpec (q : Contact) :=
  q.padaEnd = true ∧ q.root = some "naś" ∧ q.x = .«ś» ∧ (q.out = .kh ∨ q.out = .«ṣ»)

private def nas : Contact := {x := .«ś»,root := some "naś",out := .«ṣ»}

-- coverage: 8.2.63 | exactDisappear | Allow the ku substitution or the ṣ of 36 on the pada-final ś of naś.
-- reading: 8.2.63 | exactDisappear | Kāśikā ṣatve prāpte reading, returning the local alternatives before jaś and car. | Identity of the root ending here, pada boundary, focused segment and result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactDisappear : RuleExact "8.2.63" disappear DisappearSpec := by
  refine ⟨?_,⟨nas,by decide⟩,⟨{nas with out := .«ś»},by decide⟩⟩
  intro q
  simp only [disappear,DisappearSpec,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,and_assoc]
  refine and_congr_right fun pe => and_congr_right fun ra => and_congr_right fun he => ?_
  have t : shiftToKu .«ś» = some .kh := rfl
  have u : turn q = true ↔ q.out = .«ṣ» := by simp [turn,contact,special,pe,ra,he]
  rw [he,t,u,Option.some.injEq,eq_comm (a := Sound.kh)]

example : disappear {nas with out := .kh} ∧
    finalVoiced {x := .kh,out := .g} ∧ finalVoiced {x := .«ṣ»,out := .«ḍ»} := by decide
example : kvin {x := .n,root := some "añc",affixes := ["kvin"],out := .«ṅ»} := by decide

def rootM (q : Contact) (b : Bool) :=
  q.root.isSome && q.x == .m && b && q.out == .n
def RootM (q : Contact) (p : Prop) :=
  (∃ r, q.root = some r) ∧ q.x = .m ∧ p ∧ q.out = .n

theorem rootM_iff (q : Contact) (b : Bool) (p : Prop) (h : b = true ↔ p) :
    rootM q b = true ↔ RootM q p := by
  cases e : q.root <;> simp [rootM,RootM,e,h,and_assoc]

def endM (q : Contact) := rootM q q.padaEnd
def EndMSpec (q : Contact) := RootM q (q.padaEnd = true)

private def sam : Contact := {x := .m,root := some "śam",out := .n}

-- coverage: 8.2.64 | exactEndM | Replace m with n where both a root and a pada end.
-- reading: 8.2.64 | exactEndM | Kāśikā includes zero derivatives and excludes a mere nominal final m, before any further processes. | Root ending at focus or none, pada boundary and segment pair. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactEndM : RuleExact "8.2.64" endM EndMSpec := by
  exact ⟨fun q => rootM_iff _ _ _ Iff.rfl,⟨sam,by decide⟩,
    ⟨{sam with root := none},by decide⟩⟩

def internalM (q : Contact) := rootM q (q.right.head?.any [Sound.m,.v].contains)
def InternalMSpec (q : Contact) :=
  RootM q (∃ z zs, q.right = z :: zs ∧ (z = .m ∨ z = .v))

private def agan : Contact := {x := .m,root := some "gam",padaEnd := false,right := [.v,.a],out := .n}

-- coverage: 8.2.65 | exactInternalM | Replace root-final m with n immediately before m or v without requiring pada finality.
-- reading: 8.2.65 | exactInternalM | Kāśikā extends 64 to internal contacts including gam with no intervening iṭ. | Immediate following sounds, root-final analysis and source and result consonants. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactInternalM : RuleExact "8.2.65" internalM InternalMSpec := by
  refine ⟨?_,⟨agan,by decide⟩,⟨{agan with right := [.i,.v,.a]},by decide⟩⟩
  intro q
  apply rootM_iff
  cases q.right <;> simp




/-! ## Niṣṭhā and lexical exceptions

For lvādi use the explicit vṛt boundary in the
[accented Dhātupāṭha](https://sanskritdocuments.org/doc_z_misc_major_works/dhatupatha_svara.html)
of Sanskrit Documents, class 9, entries 16–39 inclusive. This
edition gives the alternative recitations their own numbers.
Its vrī (9.40) follows vṛt and is outside the group. We take the
Kāśikā's vṛtkaraṇa as decisive rather than including the sentinel.
We treat supplements for ktin, du, gu, pūñ, si independently
of the sūtra itself.
-/

inductive Ending where | kta | ktavatu | other
  deriving DecidableEq

structure Entry where
  gana : Nat
  number : Nat
  ending : Ending
  between : List Sound := []
  initial : Sound := .t
  out : Sound

def lvadi (q : Entry) :=
  q.gana == 9 && (List.range' 16 24).contains q.number &&
  q.ending != .other && q.between.isEmpty && q.initial == .t && q.out == .n

def LvadiSpec (q : Entry) :=
  q.gana = 9 ∧ 16 ≤ q.number ∧ q.number ≤ 39 ∧
  (q.ending = .kta ∨ q.ending = .ktavatu) ∧ q.between = [] ∧ q.initial = .t ∧ q.out = .n

private def lu : Entry := {gana := 9,number := 16,ending := .ktavatu,out := .n}

-- coverage: 8.2.44 | exactLvadi | Change niṣṭhā t to n immediately after any lvādi root from lūñ through the end marker.
-- reading: 8.2.44 | exactLvadi | Kāśikā vṛt-delimited class as indexed in the cited Dhātupāṭha, before specific prohibitions. | Class and entry number in that edition, suffix identity, intervening material, actual initial and replacement. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactLvadi : RuleExact "8.2.44" lvadi LvadiSpec := by
  refine ⟨?_,⟨lu,by decide⟩,⟨{lu with number := 40},by decide⟩⟩
  intro q
  have h : q.number ∈ List.range' 16 24 ↔ 16 ≤ q.number ∧ q.number ≤ 39 := by
    rw [List.mem_range'_1]
    omega
  cases e : q.ending <;> simp only [lvadi,LvadiSpec,Bool.and_eq_true,
    List.contains_iff_mem,h,e] <;> simp [and_assoc]

/-- The preverbs here are those attached to this very root.
Independent particles and material outside the lexical unit are
untouched. A result of a nipātana is the whole citation stem.
For phulla the active participle has the stem phullavat. For
kṣība, kṛśa and ullāgha use kta only, with loss of t and no iṭ.
Lāgh takes just ud, excluding any additional preverb. -/
inductive Radical where
  | phal | ksib | krs | lagh | rMotion | rAttain | sad | und | tvar | turvi | sr | guri | other
  deriving DecidableEq

structure Lexical where
  root : Radical
  preverbs : List String := []
  negative : Bool := false
  ending : Ending := .kta
  vedic : Bool := false
  deferredDebt : Bool := false
  out : String

def fixed (q : Lexical) :=
  (match q.root, q.ending with
   | .phal,.kta => q.preverbs.isEmpty && q.out == "phulla"
   | .phal,.ktavatu => q.preverbs.isEmpty && q.out == "phullavat"
   | .ksib,.kta => q.preverbs.isEmpty && q.out == "kṣība"
   | .krs,.kta => q.preverbs.isEmpty && q.out == "kṛśa"
   | .lagh,.kta => q.preverbs == ["ud"] && q.out == "ullāgha"
   | _,_ => false)

def FixedSpec (q : Lexical) :=
  (q.preverbs = [] ∧
    ((q.root = .phal ∧ ((q.ending = .kta ∧ q.out = "phulla") ∨
                        (q.ending = .ktavatu ∧ q.out = "phullavat"))) ∨
      (q.ending = .kta ∧ ((q.root = .ksib ∧ q.out = "kṣība") ∨
                           (q.root = .krs ∧ q.out = "kṛśa"))))) ∨
  (q.preverbs = ["ud"] ∧ q.root = .lagh ∧ q.ending = .kta ∧ q.out = "ullāgha")

private def healthy : Lexical := {root := .lagh,preverbs := ["ud"],out := "ullāgha"}

-- coverage: 8.2.55 | exactFixed | Form phulla and phullavat, kṣība, kṛśa and ullāgha under the respective preverb and participle constraints.
-- reading: 8.2.55 | exactFixed | Kāśikā nipātana with the stated ktavatu extension for phal. Utphulla and samphulla belong to a separate supplement. | Root phal in the dispersal sense or other root identity, governing preverbs, participial ending and entire proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactFixed : RuleExact "8.2.55" fixed FixedSpec := by
  refine ⟨?_,⟨healthy,by decide⟩,⟨{healthy with preverbs := ["pra","ud"]},by decide⟩⟩
  intro q
  cases h : q.root <;> cases e : q.ending <;> simp [fixed,FixedSpec,h,e]

/-- Ṛṇa is the lexical noun resulting from kta. Use the citation
stem, leaving any surrounding compound or case ending outside.
Both ṛ roots given by the Nyāsa count. The deferred exchange
can be described from the creditor's or the debtor's perspective.
-/
def debt (q : Lexical) :=
  [Radical.rMotion,.rAttain].contains q.root && q.ending == .kta &&
  q.deferredDebt && q.out == "ṛṇa"

def DebtSpec (q : Lexical) :=
  (q.root = .rMotion ∨ q.root = .rAttain) ∧ q.ending = .kta ∧
    q.deferredDebt = true ∧ q.out = "ṛṇa"

private def owed : Lexical := {root := .rMotion,deferredDebt := true,out := "ṛṇa"}

-- coverage: 8.2.60 | exactDebt | Prescribe the lexical stem ṛṇa from ṛ in a transaction repayable later.
-- reading: 8.2.60 | exactDebt | Kāśikā including the creditor example and Nyāsa admitting both ṛ gatau and ṛ gatiprāpaṇayoḥ. | Root of the participial noun, kta history, intended exchange and stem before external inflection. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.60.htm
theorem exactDebt : RuleExact "8.2.60" debt DebtSpec := by
  refine ⟨?_,⟨owed,by decide⟩,⟨{owed with deferredDebt := false},by decide⟩⟩
  intro q
  simp [debt,DebtSpec,and_assoc]

/-- For 61 the local form includes any indicated nañ or preverb.
The negative field records the nañ of this expression, not
sentence negation. For the two derivations of pratūrta, turvi
is the technical root designation turvī. Similarly guri is gūrī. -/
def vedicForms (q : Lexical) : Option String :=
  match q.root with
  | .sad => if q.negative && q.preverbs.isEmpty then some "nasatta"
            else if !q.negative && q.preverbs == ["ni"] then some "niṣatta" else none
  | .und => if q.negative && q.preverbs.isEmpty then some "anutta" else none
  | .tvar | .turvi => if !q.negative && q.preverbs == ["pra"] then some "pratūrta" else none
  | .sr => if !q.negative && q.preverbs.isEmpty then some "sūrta" else none
  | .guri => if !q.negative && q.preverbs.isEmpty then some "gūrta" else none
  | _ => none

def vedic (q : Lexical) := q.vedic && q.ending == .kta && vedicForms q == some q.out
def VedicSpec (q : Lexical) :=
  q.vedic = true ∧ q.ending = .kta ∧
  ((q.negative = true ∧ q.preverbs = [] ∧
       ((q.root = .sad ∧ q.out = "nasatta") ∨ (q.root = .und ∧ q.out = "anutta"))) ∨
   (q.negative = false ∧
     ((q.root = .sad ∧ q.preverbs = ["ni"] ∧ q.out = "niṣatta") ∨
      ((q.root = .tvar ∨ q.root = .turvi) ∧ q.preverbs = ["pra"] ∧ q.out = "pratūrta") ∨
      (q.root = .sr ∧ q.preverbs = [] ∧ q.out = "sūrta") ∨
      (q.root = .guri ∧ q.preverbs = [] ∧ q.out = "gūrta"))))

private def swift : Lexical :=
  {root := .tvar,preverbs := ["pra"],vedic := true,out := "pratūrta"}

-- coverage: 8.2.61 | exactVedic | Return each of the six listed Vedic kta stems with its specified lexical derivation.
-- reading: 8.2.61 | exactVedic | Kāśikā, including both tvar and turvī for pratūrta, nañ with sad or und and ni with sad. | Vedic register, participial affix, root and the nañ or preverb constituents of the fixed expression, proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactVedic : RuleExact "8.2.61" vedic VedicSpec := by
  refine ⟨?_,⟨swift,by decide⟩,⟨{swift with vedic := false},by decide⟩⟩
  intro q
  have pick (P : Prop) [Decidable P] (x z : String) :
      (if P then some x else none) = some z ↔ P ∧ z = x := by
    by_cases h : P <;> simp [h,eq_comm]
  cases h : q.root <;> cases e : q.negative <;>
    simp [vedic,VedicSpec,vedicForms,h,e,and_assoc,pick]



/-! ## Length and the position of r or v

Use the 13 ordinary Sanskrit vowel distinctions before any pluta.
Vowel length is edited in place without changing pitch or nasality.
The long member of the joint ṛ-ḷ class is ṝ, as in 6.1.101.
The root extent has already been resolved for the current operation,
including any applicable sthānivad or asiddha analysis. Thus an
unavailable glide of rir-yatuḥ is not supplied as a visible consonant.
The list after the focused vowel runs exactly to the end of that
root. For 79 the relevant bha designation is that of the
r- or v-final base itself, not of a longer containing form.
-/

open WordEndings (Vocalic)

def rv (x : Sound) := x == .r || x == .v
def RV (x : Sound) := x = .r ∨ x = .v
def hal (x : Sound) := (decode .h 14).contains x
def Hal (x : Sound) := ¬Vowel x

theorem hal_iff (x : Sound) : hal x = true ↔ Hal x := by
  unfold Hal Vowel
  cases x <;> decide

def longer : Vocalic → Option Vocalic
  | .i | .ii => some .ii
  | .u | .uu => some .uu
  | .r | .rr | .l => some .rr
  | _ => none

def Longer (x z : Vocalic) :=
  ((x = .i ∨ x = .ii) ∧ z = .ii) ∨ ((x = .u ∨ x = .uu) ∧ z = .uu) ∨
  ((x = .r ∨ x = .rr ∨ x = .l) ∧ z = .rr)

theorem longer_iff (x z : Vocalic) : longer x = some z ↔ Longer x z := by
  cases x <;> simp [longer,Longer,eq_comm]

structure LengthSite where
  isRoot : Bool := true
  earlier : List Sound := []
  focus : Vocalic
  remaining : List Sound
  padaEnd : Bool := false
  right : List Sound := []
  bha : Bool := false
  out : Vocalic

def atRV (q : LengthSite) :=
  q.isRoot && q.remaining.head?.any rv && q.remaining.length == 1

def AtRV (q : LengthSite) :=
  q.isRoot = true ∧ (q.remaining = [.r] ∨ q.remaining = [.v])

theorem atRV_iff (q : LengthSite) : atRV q = true ↔ AtRV q := by
  cases h : q.remaining with
  | nil => simp [atRV,AtRV,h]
  | cons x xs => cases xs <;> simp [atRV,AtRV,h,rv]

def longEnd (q : LengthSite) :=
  atRV q && q.padaEnd && longer q.focus == some q.out

def LongEndSpec (q : LengthSite) :=
  AtRV q ∧ q.padaEnd = true ∧ Longer q.focus q.out

private def gir : LengthSite := {earlier := [.g],focus := .i,remaining := [.r],padaEnd := true,out := .ii}

-- coverage: 8.2.76 | exactLongEnd | Lengthen the penultimate ik of a pada-final root ending in r or v.
-- reading: 8.2.76 | exactLongEnd | Kāśikā includes v formally and requires a dhātu rather than a bare nominal. | Analyzed root extent at the vowel, pada status of its end and complete vowel replacement. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactLongEnd : RuleExact "8.2.76" longEnd LongEndSpec := by
  refine ⟨?_,⟨gir,by decide⟩,⟨{gir with padaEnd := false,right := [.a]},by decide⟩⟩
  intro q
  simp [longEnd,LongEndSpec,atRV_iff,longer_iff,and_assoc]

def longContact (q : LengthSite) :=
  atRV q && q.right.head?.any hal && longer q.focus == some q.out

def ContactLength (q : LengthSite) :=
  AtRV q ∧ ∃ z zs, q.right = z :: zs ∧ Hal z

def LongContactSpec (q : LengthSite) :=
  ContactLength q ∧ Longer q.focus q.out

theorem contactLength_iff (q : LengthSite) :
    (atRV q && q.right.head?.any hal) = true ↔ ContactLength q := by
  cases h : q.right <;> simp [h,ContactLength,hal_iff,atRV_iff]

private def div : LengthSite := {earlier := [.d],focus := .i,remaining := [.v],right := [.y,.a],out := .ii}

-- coverage: 8.2.77 | exactLongContact | Lengthen penultimate ik of an r- or v-final root when a consonant follows.
-- reading: 8.2.77 | exactLongContact | Kāśikā extension to nonfinal positions before the veto of 79. | Dhātu status, visible root ending, next sound and proposed vowel. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactLongContact : RuleExact "8.2.77" longContact LongContactSpec := by
  refine ⟨?_,⟨div,by decide⟩,⟨{div with isRoot := false},by decide⟩⟩
  intro q
  unfold longContact LongContactSpec
  rw [Bool.and_eq_true,contactLength_iff,beq_iff_eq,longer_iff]

def internalRV (q : LengthSite) :=
  q.isRoot && q.remaining.length == 2 && q.remaining.head?.any rv &&
  q.remaining.tail.head?.any hal && longer q.focus == some q.out

def InternalRVSpec (q : LengthSite) :=
  q.isRoot = true ∧ (∃ z w, q.remaining = [z,w] ∧ RV z ∧ Hal w) ∧ Longer q.focus q.out

private def murch : LengthSite := {earlier := [.m],focus := .u,remaining := [.r,.ch],out := .uu}

-- coverage: 8.2.78 | exactInternalRV | Lengthen ik immediately before penultimate r or v of the root only with a consonantal last segment.
-- reading: 8.2.78 | exactInternalRV | Kāśikā reads hali within the root and applies the current visibility of glides and deletions. | Focus and remainder through the visible root end, after applicable visibility decisions and before vowel lengthening. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactInternalRV : RuleExact "8.2.78" internalRV InternalRVSpec := by
  refine ⟨?_,⟨murch,by decide⟩,
    ⟨{murch with remaining := [.r,.i]},by decide⟩⟩
  intro q
  cases h : q.remaining with
  | nil => simp [internalRV,InternalRVSpec,h]
  | cons x xs =>
    cases xs with
    | nil => simp [internalRV,InternalRVSpec,h]
    | cons z tail =>
      cases tail <;> simp [internalRV,InternalRVSpec,h,hal_iff,longer_iff,rv,RV,and_assoc]

def exceptionRV (q : LengthSite) :=
  q.bha || (q.focus == .u && q.remaining == [Sound.r] &&
    [[Sound.k],[Sound.ch]].contains q.earlier)

def ExceptionRV (q : LengthSite) :=
  q.bha = true ∨ q.focus = .u ∧ q.remaining = [.r] ∧
  (q.earlier = [.k] ∨ q.earlier = [.ch])

def inhibitLength (q : LengthSite) :=
  (atRV q && q.right.head?.any hal) && (longer q.focus).isSome &&
  exceptionRV q && q.out == q.focus

def InhibitLengthSpec (q : LengthSite) :=
  ContactLength q ∧ (∃ z, Longer q.focus z) ∧ ExceptionRV q ∧ q.out = q.focus

private def kur : LengthSite := {earlier := [.k],focus := .u,remaining := [.r],right := [.y],out := .u}

-- coverage: 8.2.79 | exactInhibitLength | Return the original ik instead of the lengthening of 77 on bha bases ending in r or v, and on kur and chur.
-- reading: 8.2.79 | exactInhibitLength | Kāśikā distinguishes the bha boundary, Nyāsa identifies the proposal of 77. Kur and chur are the full current units after removing preverbs. | Analyzed root, exact shape and boundary, bha status of this unit, consonant following and proposed output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.79.htm
theorem exactInhibitLength : RuleExact "8.2.79" inhibitLength InhibitLengthSpec := by
  refine ⟨?_,⟨kur,by decide⟩,⟨{kur with earlier := [.g]},by decide⟩⟩
  intro q
  have e : (longer q.focus).isSome = true ↔ ∃ z, Longer q.focus z := by
    simp only [← longer_iff]
    cases longer q.focus <;> simp
  simp only [inhibitLength,InhibitLengthSpec,exceptionRV,ExceptionRV,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,e,← contactLength_iff]
  simp [and_assoc]

example : longContact {kur with out := .uu} ∧ inhibitLength kur ∧
    ¬inhibitLength {kur with out := .uu} := by decide

/-! ## The two edits in adas

Use the Kāśikā's stated interpretation confining 80 to the
tyadādi change of final s to a (including its subsequent changes).
Consequently the special adrya forms do not enter by 80. The
vowel immediately after d, even if no longer the final vowel, is
replaced with one of the same quantity. 81 is the separate plural
override for e. Plurality belongs to what is denoted even when
no overt plural suffix remains.
-/

structure Demonstrative where
  lexeme : String := "adas"
  d : Sound := .d
  following : Vocalic
  fromTyad : Bool := true
  denoted : Nat := 1
  out : Sound × Vocalic

def uGrade : Vocalic → Vocalic
  | .a | .i | .u | .r | .l => .u
  | _ => .uu

def SameTimeU (x z : Vocalic) :=
  (x ∈ [Vocalic.a,.i,.u,.r,.l] ∧ z = .u) ∨
    (x ∈ [Vocalic.aa,.ii,.uu,.rr,.e,.o,.ai,.au] ∧ z = .uu)

theorem uGrade_iff (x z : Vocalic) : z = uGrade x ↔ SameTimeU x z := by
  cases x <;> simp [uGrade,SameTimeU]

def generalMu (q : Demonstrative) :=
  q.lexeme == "adas" && q.fromTyad && q.d == .d && q.out == (Sound.m,uGrade q.following)

def GeneralMuSpec (q : Demonstrative) :=
  q.lexeme = "adas" ∧ q.fromTyad = true ∧ q.d = .d ∧ q.out.1 = .m ∧ SameTimeU q.following q.out.2

private def amuna : Demonstrative := {following := .a,out := (.m,.u)}

-- coverage: 8.2.80 | exactGeneralMu | In adas after the tyadādi operation change d to m and the following vowel to u or ū of equal duration.
-- reading: 8.2.80 | exactGeneralMu | Kāśikā tyadādi interpretation, excluding the adrya case and before the plural e override. | Lexical identity, history of the s substitution, d and immediately following ordinary vowel and paired result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactGeneralMu : RuleExact "8.2.80" generalMu GeneralMuSpec := by
  refine ⟨?_,⟨amuna,by decide⟩,⟨{amuna with fromTyad := false},by decide⟩⟩
  intro q
  cases h : q.out <;> simp [generalMu,GeneralMuSpec,h,uGrade_iff,and_assoc]

def pluralMi (q : Demonstrative) :=
  q.lexeme == "adas" && (q.d,q.following) == (Sound.d,Vocalic.e) &&
  q.denoted >= 3 && q.out == (Sound.m,Vocalic.ii)

def PluralMiSpec (q : Demonstrative) :=
  q.lexeme = "adas" ∧ q.d = .d ∧ q.following = .e ∧ 2 < q.denoted ∧
    q.out.1 = .m ∧ q.out.2 = .ii

private def ami : Demonstrative := {following := .e,denoted := 3,out := (.m,.ii)}

-- coverage: 8.2.81 | exactPluralMi | Substitute m and long ī for d and e of adas when a plurality is denoted.
-- reading: 8.2.81 | exactPluralMi | Kāśikā semantic bahuvacana rather than an overt ending, including amī. | Lexical source, adjacent d and e, number of referents and paired replacement. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactPluralMi : RuleExact "8.2.81" pluralMi PluralMiSpec := by
  refine ⟨?_,⟨ami,by decide⟩,⟨{ami with denoted := 2},by decide⟩⟩
  intro q
  cases h : q.out <;> simp [pluralMi,PluralMiSpec,h,and_assoc]
  exact fun _ _ _ _ _ => Iff.rfl

example : generalMu {ami with out := (.m,.uu)} ∧
    ¬pluralMi {ami with out := (.m,.uu)} ∧ pluralMi ami := by decide



/-! ## The default prolongation and replies

Use the complete nucleus sequence of the sentence. Accents and
lengths suffice. A final consonantal coda is unchanged. At 82
we formalize the inherited instruction, not an independent reason
to prolong every utterance. Its parameters are the default locus,
duration and pitch conveyed to the later rules, before an individual
rule narrows or overrides them.

The social categories below represent the historical formula
described by the commentator. For 83 the speaker being greeted
returns a blessing. A repeated identity has to be the name or
gotra from that very greeting. Use the Kāśikā's qualifications
including its alternative for the particle bhos and for rājanya
and viś. On its explanation, a known hostile addressee does not
elicit such a blessing to begin with. The separate general option
discussed at 86 is not applied at 83.
-/

open WordEndings (Nucleus Span Last LastOrSame required optional required_iff optional_iff prolong)

structure Inherited where
  observer : PlaceInText
  sentence : Span

def defaultPitch (q : Inherited) :=
  required q.sentence ((List.range' (3688 + 82) 26).contains q.observer.val) .high

def DefaultPitchSpec (q : Inherited) :=
  3770 ≤ q.observer.val ∧ q.observer.val ≤ 3795 ∧ Last q.sentence .high

private def answer : Span := ⟨[⟨.i,.low,false⟩],[⟨.i,.high,true⟩]⟩

-- coverage: 8.2.82 | exactDefaultPitch | Pass the sentence-final ṭi instruction for high three-mora pitch to the rest of 8.2, editing the last vowel even before a coda.
-- reading: 8.2.82 | exactDefaultPitch | Kāśikā threefold adhikāra through the end of the pāda before local overrides of position, tone or operation. | Text position receiving the inherited default and entire input and output nucleus sequences of the sentence. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactDefaultPitch : RuleExact "8.2.82" defaultPitch DefaultPitchSpec := by
  refine ⟨?_,⟨⟨⟨3770,by decide⟩,answer⟩,by decide⟩,
    ⟨⟨⟨3796,by decide⟩,answer⟩,by decide⟩⟩
  intro q
  have h : q.observer.val ∈ List.range' (3688 + 82) 26 ↔
      3770 ≤ q.observer.val ∧ q.observer.val ≤ 3795 := by rw [List.mem_range'_1]; omega
  simp only [defaultPitch,required_iff,List.contains_iff_mem,h,DefaultPitchSpec,and_assoc]

inductive Address where | name (id : String) | lineage (id : String) | bhos | other
  deriving DecidableEq

inductive Social where | sudra | rajanya | vis | other
  deriving DecidableEq

structure Greeting where
  cited : List Address
  terminal : Address
  blessing : Bool := true
  responseToGreeting : Bool := true
  female : Bool := false
  category : Social := .other

def identityTerm (g : Greeting) :=
  g.terminal != .other && g.terminal != .bhos && g.cited.contains g.terminal

def IdentityTerm (g : Greeting) :=
  g.terminal ∈ g.cited ∧
  ((∃ id, g.terminal = .name id) ∨ (∃ id, g.terminal = .lineage id))

theorem identityTerm_iff (g : Greeting) : identityTerm g = true ↔ IdentityTerm g := by
  cases e : g.terminal <;> simp [identityTerm,IdentityTerm,e]

def exchange (g : Greeting) :=
  g.blessing && g.responseToGreeting && !g.female && g.category != .sudra

def Exchange (g : Greeting) :=
  g.blessing = true ∧ g.responseToGreeting = true ∧ g.female = false ∧ g.category ≠ .sudra

theorem exchange_iff (g : Greeting) : exchange g = true ↔ Exchange g := by
  simp [exchange,Exchange,and_assoc]

def flexible (g : Greeting) :=
  g.terminal == .bhos || [Social.rajanya,.vis].contains g.category
def Flexible (g : Greeting) :=
  g.terminal = .bhos ∨ g.category = .rajanya ∨ g.category = .vis

theorem flexible_iff (g : Greeting) : flexible g = true ↔ Flexible g := by
  simp [flexible,Flexible]

structure Reply where
  greeting : Greeting
  sentence : Span

def returnPitch (q : Reply) :=
  let g := q.greeting
  let ok := exchange g && (identityTerm g || g.terminal == .bhos)
  if flexible g then optional q.sentence ok .high else required q.sentence ok .high

def ReturnSpec (q : Reply) :=
  Exchange q.greeting ∧ (IdentityTerm q.greeting ∨ q.greeting.terminal = .bhos) ∧
  (Last q.sentence .high ∨
    (Flexible q.greeting ∧ q.sentence.input ≠ [] ∧ q.sentence.out = q.sentence.input))

private def greeting : Greeting :=
  {cited := [.name "devadatta",.bhos],terminal := .name "devadatta"}

-- coverage: 8.2.83 | exactReturnPitch | Prolong the final name or gotra echoed in a blessing in reply, with the stated exclusions and optional bhos, rājanya and viś treatments.
-- reading: 8.2.83 | exactReturnPitch | Kāśikā including its female exclusion and optional supplement, treating a refusal to reply as outside the formula. | Historical greeting categories, speech acts, address terms in the original and at the end of the reply, whole nucleus sequences. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
theorem exactReturnPitch : RuleExact "8.2.83" returnPitch ReturnSpec := by
  refine ⟨?_,⟨⟨greeting,⟨[⟨.a,.low,false⟩],[⟨.a,.high,true⟩]⟩⟩,by decide⟩,
    ⟨⟨{greeting with terminal := .lineage "gārgya"},answer⟩,by decide⟩⟩
  intro q
  by_cases e : Flexible q.greeting <;> simp [returnPitch,ReturnSpec,flexible_iff,e,
    required_iff,optional_iff,LastOrSame,exchange_iff,identityTerm_iff,and_assoc]


/-! ### One prolonged vowel at a time

For 86 an address that falls under 83 or 84 is considered. Use
the final vowel even when light, or any nonfinal guru other than
the t-delimited short ṛ class (including savarṇa ḷ). Count a short
syllable as heavy before a cluster and long vowels as heavy by
length. This is the one-word nuclear projection before pluta,
so every intervocalic list is represented by its number of adjacent
consonants. The focal decomposition ranges over every position in
the address. The output must copy every other vowel. The optional
decline is the completely untouched word.

See the [Mahābhāṣya on 86](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/mahA-bhAShyam/sarva-prastutiH/8/02/)
on light final ṭi and the prohibition of simultaneous lengthenings.
-/

inductive AddressSource where
  | reply (g : Greeting)
  | distant (vocative effort : Bool) (earlier : List String) (word : String) (later : List String)

def addressSite : AddressSource → Bool
  | .reply g => exchange g && (identityTerm g || g.terminal == .bhos)
  | .distant voc effort earlier word later =>
    voc && effort && later.isEmpty && !WordEndings.calls word &&
      !earlier.contains "hai" && !earlier.contains "he"

def AddressSite : AddressSource → Prop
  | .reply g => Exchange g ∧ (IdentityTerm g ∨ g.terminal = .bhos)
  | .distant voc effort earlier word later =>
    voc = true ∧ effort = true ∧ later = [] ∧ word ≠ "hai" ∧ word ≠ "he" ∧
      "hai" ∉ earlier ∧ "he" ∉ earlier

theorem addressSite_iff (src : AddressSource) : addressSite src = true ↔ AddressSite src := by
  cases src <;> simp [addressSite,AddressSite,exchange_iff,identityTerm_iff,WordEndings.calls,and_assoc]

structure Protraction where
  source : AddressSource
  left : List Nucleus
  focus : Nucleus
  intervening : Nat
  right : List Nucleus
  out : List Nucleus

def highPlace (q : Protraction) :=
  q.right.isEmpty || (![Vocalic.r,.l].contains q.focus.vowel &&
    (![Vocalic.a,.i,.u,.r,.l].contains q.focus.vowel || q.intervening >= 2))

def HighPlace (q : Protraction) :=
  q.right = [] ∨ q.focus.vowel ≠ .r ∧ q.focus.vowel ≠ .l ∧
    (q.focus.vowel ∈ [Vocalic.aa,.ii,.uu,.rr,.e,.o,.ai,.au] ∨ 1 < q.intervening)

theorem highPlace_iff (q : Protraction) : highPlace q = true ↔ HighPlace q := by
  have e : 2 ≤ q.intervening ↔ 1 < q.intervening := Iff.rfl
  cases h : q.focus.vowel <;> simp [highPlace,HighPlace,h,e]

def single (q : Protraction) :=
  addressSite q.source && highPlace q &&
    [q.focus,prolong .high q.focus].any (fun z => q.out == q.left ++ z :: q.right)

def SingleSpec (q : Protraction) :=
  AddressSite q.source ∧ HighPlace q ∧
  (q.out = q.left ++ q.focus :: q.right ∨
   q.out = q.left ++ ⟨q.focus.vowel,.high,true⟩ :: q.right)

private def light : Nucleus := ⟨.a,.low,false⟩
private def firstThree : Protraction :=
  {source := .reply greeting,left := [],focus := ⟨.e,.low,false⟩,intervening := 1,
   right := [light,light,light],out := [⟨.e,.high,true⟩,light,light,light]}

-- coverage: 8.2.86 | exactSingle | In address under 83 or 84 allow one high pluta on final ṭi or a nonfinal heavy vowel outside short ṛ, or keep the word.
-- reading: 8.2.86 | exactSingle | Kāśikā eastern alternatives with final even when light, t-limited ṛ including savarṇa ḷ, no simultaneous plutas. | Greeting or distant call analysis, complete address split at any one candidate, intervocalic consonant count and output word. | https://sanskritvidya.com/panini/8/2/86
theorem exactSingle : RuleExact "8.2.86" single SingleSpec := by
  refine ⟨?_,⟨firstThree,by decide⟩,
    ⟨{firstThree with out := [⟨.e,.high,true⟩,light,⟨.a,.high,true⟩,light]},by decide⟩⟩
  intro q
  simp [single,SingleSpec,addressSite_iff,highPlace_iff,prolong,and_assoc]

example : single {firstThree with focus := light,intervening := 2,out := [⟨.a,.high,true⟩,light,light,light]} := by decide
example : single {firstThree with focus := light,intervening := 1,out := [⟨.a,.high,true⟩,light,light,light]} = false := by decide


/-! ## A following nasal

The input to the nasal rule belongs to the samhitā stage. A
following class nasal, nasalized glide or nasalized vowel counts,
not a mere anusvāra. Among yar sounds a partner has to agree in
place and internal effort. This excludes r and sibilants. Glides
y, v, l retain their identity and receive nasalization. See
[the table of replacements](https://ashtadhyayi.com/sutraani/plsk33).

Include the Kāśikā's compulsory branch before a nasal-initial
suffix in ordinary language. The lexical exception kakud-mat is
from Bālamanoramā. For matup the boundary itself comes from the
analysis including 1.4.19. No final status is inferred from the
mere presence of matup.
-/

open Batch.B200 (Segment followingNasal)

inductive Subsequent where
  | plain (sym : Sound)
  | nasalVowel (x : Vocalic)
  | nasalGlide (sym : Sound)
  | other

def isNasal : Subsequent → Bool
  | .plain x => (decode .«ñ» 7).contains x
  | .nasalVowel _ => true
  | .nasalGlide x => [Sound.y,.v,.l].contains x
  | .other => false

def Nasal : Subsequent → Prop
  | .plain x => x = .«ṅ» ∨ x = .«ñ» ∨ x = .«ṇ» ∨ x = .n ∨ x = .m
  | .nasalVowel _ => True
  | .nasalGlide x => x = .y ∨ x = .v ∨ x = .l
  | .other => False

theorem isNasal_iff (x : Subsequent) : isNasal x = true ↔ Nasal x := by
  have e : decode .«ñ» 7 = [.«ñ»,.m,.«ṅ»,.«ṇ»,.n] := by decide
  cases x <;> simp [isNasal,Nasal,e,or_assoc,or_comm,or_left_comm]

structure Nasalization where
  input : Segment
  next : Subsequent
  endPada : Bool := true
  joined : Bool := true
  vedic : Bool := false
  lexeme : String := ""
  suffix : Option String := none
  out : Segment

def partner : Segment → Option Segment
  | .bare x => followingNasal x
  | .nasalGlide x =>
    if [Sound.y,.v,.l].contains x then some (.nasalGlide x) else none
  | .anusvara => none

def Partner (src dest : Segment) :=
  match src with
  | .bare x => Consonants.NasalPartner x dest
  | .nasalGlide x => (x = Sound.y ∨ x = Sound.v ∨ x = Sound.l) ∧ dest = src
  | .anusvara => False

theorem partner_iff (src dest : Segment) :
    partner src = some dest ↔ Partner src dest := by
  cases src with
  | bare x =>
    cases x <;> simp [partner,Partner,followingNasal,varga,nasal,Consonants.NasalPartner,eq_comm]
  | nasalGlide x =>
    by_cases h : x = .y ∨ x = .v ∨ x = .l <;> simp [partner,Partner,h,eq_comm]
  | anusvara => simp [partner,Partner]

def assimilate (q : Nasalization) :=
  q.joined && q.endPada && isNasal q.next &&
  !(q.lexeme == "kakud" && q.suffix == some "matup") &&
  (partner q.input).any (fun z =>
    q.out == z || ((q.vedic || q.suffix.isNone) && q.out == q.input))

def AssimilateSpec (q : Nasalization) :=
  q.joined = true ∧ q.endPada = true ∧ Nasal q.next ∧
  (q.lexeme ≠ "kakud" ∨ q.suffix ≠ some "matup") ∧
  ∃ z, Partner q.input z ∧
    (q.out = z ∨ (q.vedic = true ∨ q.suffix = none) ∧ q.out = q.input)

private def vagnayati : Nasalization := {input := .bare .g,next := .plain .n,out := .bare .g}

-- coverage: 8.4.45 | exactNasal | At a pada end before a nasal allow the homorganic nasal or retention, requiring the nasal in ordinary language before a suffix except fixed kakud-mat.
-- reading: 8.4.45 | exactNasal | Kāśikā with the suffix supplement and Bālamanoramā on r and kakud-mat. The lexical exception is outside the nasal grant. | Actual consonant and nasality, next sound, connected boundary, suffix, register, lexical identity and proposed segment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.45.htm
theorem exactNasal : RuleExact "8.4.45" assimilate AssimilateSpec := by
  refine ⟨?_,⟨vagnayati,by decide⟩,
    ⟨{vagnayati with next := .plain .m,suffix := some "mayaṭ"},by decide⟩⟩
  intro q
  simp only [assimilate,AssimilateSpec,← partner_iff]
  cases partner q.input <;> simp [isNasal_iff,and_assoc]

example : assimilate {vagnayati with next := .plain .m,suffix := some "mayaṭ",out := .bare .«ṅ»} := by decide
example : assimilate {vagnayati with input := .bare .l,out := .nasalGlide .l} := by decide


/-! ## Loss at the other edge of a cluster

Inspect any proposed span within a pada, after resolving visibility,
including the external glide issue discussed for vāsyartham. We do
not presuppose that the span is a cluster. The adjacent jhal, when
it licenses deletion, is outside the span. Following the Nyāsa,
we do not adopt the saṅ supplement. The carrier includes all of
the span and right context, so even a long cluster loses only its
initial s or k in one operation.
-/

structure SpanLoss where
  initial : Sound
  remaining : List Sound
  earlier : List Sound := []
  right : List Sound := []
  padaBoundary : Bool := false
  out : List Sound

def loseInitial (q : SpanLoss) :=
  [Sound.s,.k].contains q.initial && !q.remaining.isEmpty && q.remaining.all hal &&
  (q.padaBoundary || q.right.head?.any jhal) && q.out == q.earlier ++ q.remaining ++ q.right

def LoseInitialSpec (q : SpanLoss) :=
  (q.initial = .s ∨ q.initial = .k) ∧ (∃ z zs, q.remaining = z :: zs) ∧
  (∀ z ∈ q.remaining, ¬ Vowel z) ∧
  (q.padaBoundary = true ∨ ∃ x xs, q.right = x :: xs ∧ Jhal x) ∧
  q.out = q.earlier ++ (q.remaining ++ q.right)

private def taks : SpanLoss :=
  {initial := .k,remaining := [.«ṣ»],earlier := [.t,.a],right := [.t,.a],out := [.t,.a,.«ṣ»,.t,.a]}

-- coverage: 8.2.29 | exactLoseInitial | Delete the first sound of a consonant cluster when it is s or k and the cluster is pada-final or followed by jhal.
-- reading: 8.2.29 | exactLoseInitial | Kāśikā with Nyāsa declining the saṅ supplement. The qualifying jhal is external to the chosen cluster. | Visible span, surrounding sounds including the following position, boundary at span end and full returned sequence. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.29.htm
theorem exactLoseInitial : RuleExact "8.2.29" loseInitial LoseInitialSpec := by
  refine ⟨?_,⟨taks,by decide⟩,
    ⟨{taks with right := [.i,.t,.a],out := [.t,.a,.«ṣ»,.i,.t,.a]},by decide⟩⟩
  intro q
  have ne : ¬q.remaining.isEmpty = true ↔ ∃ z zs, q.remaining = z :: zs := by
    cases q.remaining <;> simp
  have h : q.remaining.isEmpty = false ↔ ∃ z zs, q.remaining = z :: zs := by
    simpa using ne
  cases e : q.right <;>
    simp [loseInitial,LoseInitialSpec,e,h,List.all_eq_true,hal_iff,Hal,jhal_iff,and_assoc]

end Panini.Certified.ConsonantChoice
