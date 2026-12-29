import Panini.RuleExact
import Panini.Batch.B161
import Panini.Batch.B163

/-!
# Affix operations and nasal augments, 7.1

We model the options licensed *at a single site*. An option permits
nonapplication there, leaving other rules free to act. Nothing asserts
that a particular Vedic verse can be rewritten with every option.
A query supplies the grammatical analysis before the operation.
A live affix is identified morphologically, even where another one
has the same sounds. The output is the entire edited constituent,
before external sandhi, nasal assimilation or later grade changes.

Numbering follows tools/sutras.tsv, interpretation primarily the Kāśikā.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
-/

namespace Panini.Certified.Augments

open Batch.B163
open Sound
open Phone
local instance : Coe Sound Phone := ⟨Phone.listed⟩

inductive Register where
  | ordinary | vedic | rkFinal
  deriving DecidableEq, Repr

def Register.veda : Register → Bool
  | .ordinary => false
  | _ => true

theorem Register.veda_iff (r : Register) : r.veda = true ↔ r ≠ .ordinary := by
  cases r <;> decide

/-!
## Additional Vedic choices through 7.1.50

The output records technical identity and the resulting sounds.
Nonapplication retains exactly the input. A substitute retains its
markers in the identity column only. In particular tap and tanap are
still identifiable as pit for subsequent grammatical work, even though
tanap and tana have the same audible part. The two rules for imperative
ta contribute separate alternatives. ktvā is an actual surviving ktvā
whether or not in a compound. An asuk added to jas is part of jas
itself, before the question of replacing jas with śī can recur.
-/

inductive Affix where
  | amFromMip | dhvam | taLotSecondPlural | mas | ktva | jas
  | other (visible : Stem)
  deriving DecidableEq, Repr

def Affix.sounds : Affix → Stem
  | .amFromMip => [a, m]
  | .dhvam => [dh, v, a, m]
  | .taLotSecondPlural => [t, a]
  | .mas => [m, a, s]
  | .ktva => [t, v, aa]
  | .jas => [a, s]
  | .other w => w

inductive Act where
  | retain | substitute (name : String) | extend (name : String)
  deriving DecidableEq, Repr

abbrev Result := Act × Stem

structure AffixSite where
  register : Register
  body : Stem
  affix : Affix
  result : Result

inductive VedicRule where | mash | dhvat | tat | taps | masi | yak | asuk
  deriving DecidableEq

def host : VedicRule → Affix
  | .mash => .amFromMip
  | .dhvat => .dhvam
  | .tat | .taps => .taLotSecondPlural
  | .masi => .mas
  | .yak => .ktva
  | .asuk => .jas

/-- A technical spelling after removing pronunciation-only vowels,
still including any final it. The unmarked t of dhvāt and tāt survives. -/
structure Instruction where
  act : Act
  spelling : Stem
  hasFinalIt : Bool

def offers : VedicRule → List Instruction
  | .mash => [⟨.substitute "maś", [m, «ś»], true⟩]
  | .dhvat => [⟨.substitute "dhvāt", [dh, v, aa, t], false⟩]
  | .tat => [⟨.substitute "tāt", [t, aa, t], false⟩]
  | .taps => [⟨.substitute "tap", [t, a, p], true⟩,
              ⟨.substitute "tanap", [t, a, n, a, p], true⟩,
              ⟨.substitute "tana", [t, a, n, a], false⟩,
              ⟨.substitute "thana", [th, a, n, a], false⟩]
  | .masi => [⟨.extend "i", [i], false⟩]
  | .yak => [⟨.extend "yak", [y, a, k], true⟩]
  | .asuk => [⟨.extend "asuk", [a, s, k], true⟩]

def realize (w : Stem) (x : Instruction) : Result :=
  let audible := if x.hasFinalIt then x.spelling.dropLast else x.spelling
  match x.act with
  | .extend _ => (x.act, w ++ audible)
  | _ => (x.act, audible)

def vedicRun (op : VedicRule) (q : AffixSite) : Bool :=
  q.register.veda && q.affix == host op &&
    (op != .asuk || endsInA q.body) &&
    ((.retain, q.affix.sounds) :: (offers op).map (realize q.affix.sounds)).contains q.result

def VedicSite (q : AffixSite) (e : Affix) : Prop :=
  q.register ≠ .ordinary ∧ q.affix = e

abbrev Chosen (q : AffixSite) (x : Result) : Prop := q.result = x

def Mash (q : AffixSite) : Prop :=
  VedicSite q .amFromMip ∧
  (Chosen q (.retain, [a,m]) ∨ Chosen q (.substitute "maś", [m]))

def Dhvat (q : AffixSite) : Prop :=
  VedicSite q .dhvam ∧
  (Chosen q (.retain, [dh,v,a,m]) ∨ Chosen q (.substitute "dhvāt", [dh,v,aa,t]))

def Tat (q : AffixSite) : Prop :=
  VedicSite q .taLotSecondPlural ∧
  (Chosen q (.retain, [t,a]) ∨ Chosen q (.substitute "tāt", [t,aa,t]))

def ExtraTa (q : AffixSite) : Prop :=
  VedicSite q .taLotSecondPlural ∧
  (Chosen q (.retain, [t,a]) ∨ Chosen q (.substitute "tap", [t,a]) ∨
    Chosen q (.substitute "tanap", [t,a,n,a]) ∨
    Chosen q (.substitute "tana", [t,a,n,a]) ∨
    Chosen q (.substitute "thana", [th,a,n,a]))

def Masi (q : AffixSite) : Prop :=
  VedicSite q .mas ∧
  (Chosen q (.retain, [m,a,s]) ∨ Chosen q (.extend "i", [m,a,s,i]))

def Yak (q : AffixSite) : Prop :=
  VedicSite q .ktva ∧
  (Chosen q (.retain, [t,v,aa]) ∨ Chosen q (.extend "yak", [t,v,aa,y,a]))

def AFinal (w : Stem) : Prop :=
  w.getLast? = some (.listed .a) ∨ w.getLast? = some .aa

private theorem finalA_ok (w : Stem) : endsInA w = true ↔ AFinal w := by
  unfold endsInA AFinal
  cases w.getLast? with
  | none => decide
  | some x =>
    cases x with
    | listed sym => cases sym <;> decide
    | _ => decide

def Asuk (q : AffixSite) : Prop :=
  VedicSite q .jas ∧ AFinal q.body ∧
  (Chosen q (.retain, [a,s]) ∨ Chosen q (.extend "asuk", [a,s,a,s]))

private theorem vedic_ok (op : VedicRule) (q : AffixSite) :
    vedicRun op q = true ↔ VedicSite q (host op) ∧
      (op ≠ .asuk ∨ AFinal q.body) ∧
      q.result ∈ (.retain, (host op).sounds) :: (offers op).map (realize (host op).sounds) := by
  by_cases h : q.affix = host op
  · simp [vedicRun, VedicSite, h, Register.veda_iff, List.contains_iff_mem, finalA_ok, and_assoc]
  · simp [vedicRun, VedicSite, h]

-- coverage: 7.1.40 | exactMash | Vedic maś replaces the whole verbal am from mip by m, alongside retention.
-- reading: 7.1.40 | exactMash | Kāśikā and Nyāsa, carrying api and excluding accusative am. | Register and current affix with its derivational provenance. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.40.htm
theorem exactMash : RuleExact "7.1.40" (vedicRun .mash) Mash := by
  refine ⟨?_, ⟨⟨.vedic, [v,a,dh,ii], .amFromMip, .substitute "maś", [m]⟩, rfl⟩,
    ⟨⟨.vedic, [n,a,r], .other [a,m], .substitute "maś", [m]⟩, rfl⟩⟩
  intro q
  rw [vedic_ok]
  simp [Mash, host, Affix.sounds, offers, realize, Chosen]

-- coverage: 7.1.42 | exactDhvat | Vedic dhvam admits whole replacement by dhvāt.
-- reading: 7.1.42 | exactDhvat | Kāśikā with api, the ordinary dhvam and the dhvāt option at the suffix site. | Register and current suffix identity. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactDhvat : RuleExact "7.1.42" (vedicRun .dhvat) Dhvat := by
  refine ⟨?_, ⟨⟨.vedic, [v,aa,r,a,y,a], .dhvam, .substitute "dhvāt", [dh,v,aa,t]⟩, rfl⟩,
    ⟨⟨.ordinary, [v,aa,r,a,y,a], .dhvam, .substitute "dhvāt", [dh,v,aa,t]⟩, rfl⟩⟩
  intro q
  rw [vedic_ok]
  simp [Dhvat, host, Affix.sounds, offers, realize, Chosen]

-- coverage: 7.1.44 | exactTat | The Vedic second plural imperative ta can be replaced by tāt.
-- reading: 7.1.44 | exactTat | Kāśikā restriction to the specified loṭ ending, with api. | Register and grammatical slot of ta, including mood, person and number. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactTat : RuleExact "7.1.44" (vedicRun .tat) Tat := by
  refine ⟨?_, ⟨⟨.vedic, [kh,a,n,a], .taLotSecondPlural, .substitute "tāt", [t,aa,t]⟩, rfl⟩,
    ⟨⟨.vedic, [kh,a,n,a], .other [t,a], .substitute "tāt", [t,aa,t]⟩, rfl⟩⟩
  intro q
  rw [vedic_ok]
  simp [Tat, host, Affix.sounds, offers, realize, Chosen]

-- coverage: 7.1.45 | exactExtraTa | The same Vedic imperative ta has four additional substitutes with pit identity preserved.
-- reading: 7.1.45 | exactExtraTa | Kāśikā carries ta from 44, allowing tap, tanap, tana and thana in addition to nonapplication. | Register and grammatical slot, before further pit effects. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactExtraTa : RuleExact "7.1.45" (vedicRun .taps) ExtraTa := by
  refine ⟨?_, ⟨⟨.vedic, [d,a,dh,aa], .taLotSecondPlural, .substitute "tanap", [t,a,n,a]⟩, rfl⟩,
    ⟨⟨.vedic, [d,a,dh,aa], .taLotSecondPlural, .substitute "tanap", [t,a,n,a,p]⟩, rfl⟩⟩
  intro q
  rw [vedic_ok]
  simp [ExtraTa, host, Affix.sounds, offers, realize, Chosen]

-- coverage: 7.1.46 | exactMasi | Vedic mas admits a final i within the ending, yielding masi.
-- reading: 7.1.46 | exactMasi | Kāśikā, final augmentation of s-final mas, with api. | Register and current grammatical ending before final sandhi. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactMasi : RuleExact "7.1.46" (vedicRun .masi) Masi := by
  refine ⟨?_, ⟨⟨.vedic, [v,a,s,aa], .mas, .extend "i", [m,a,s,i]⟩, rfl⟩,
    ⟨⟨.vedic, [v,a,s,aa], .mas, .extend "i", [m,a,i]⟩, rfl⟩⟩
  intro q
  rw [vedic_ok]
  simp [Masi, host, Affix.sounds, offers, realize, Chosen]

-- coverage: 7.1.47 | exactYak | Vedic ktvā can take final yak, giving tvāya, without a compound restriction.
-- reading: 7.1.47 | exactYak | Kāśikā and Nyāsa, api applies but samāsa does not carry. | Register and live suffix after any substitution for ktvā. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.47.htm
theorem exactYak : RuleExact "7.1.47" (vedicRun .yak) Yak := by
  refine ⟨?_, ⟨⟨.vedic, [d,a,t], .ktva, .extend "yak", [t,v,aa,y,a]⟩, rfl⟩,
    ⟨⟨.vedic, [d,a,t], .other [y,a], .extend "yak", [t,v,aa,y,a]⟩, rfl⟩⟩
  intro q
  rw [vedic_ok]
  simp [Yak, host, Affix.sounds, offers, realize, Chosen]

-- coverage: 7.1.50 | exactAsuk | In Vedic usage jas after either a or ā admits asuk, yielding as-as before sandhi.
-- reading: 7.1.50 | exactAsuk | Kāśikā avarṇa, considering the asuk branch before any competing śī substitution. | Register, full aṅga and underlying jas identity. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactAsuk : RuleExact "7.1.50" (vedicRun .asuk) Asuk := by
  refine ⟨?_, ⟨⟨.vedic, [p,uu,r,v,a], .jas, .extend "asuk", [a,s,a,s]⟩, rfl⟩,
    ⟨⟨.vedic, [a,g,n,i], .jas, .extend "asuk", [a,s,a,s]⟩, rfl⟩⟩
  intro q
  rw [vedic_ok]
  simp [Asuk, host, Affix.sounds, offers, realize, Chosen]

/- A focus inside the active ending lets t be in any position,
including in an expanded middle ending like the reflex of jha. -/
inductive Domain where | middle | active | other
  deriving DecidableEq

structure Focus where
  reg : Register
  kind : Domain
  before : Stem
  center : Phone
  after : Stem
  output : Stem

def omitT (q : Focus) : Bool :=
  q.reg.veda && q.kind == .middle && q.center == (.listed .t) &&
    ([[], [q.center]].map (fun mid => q.before ++ mid ++ q.after)).contains q.output

def OptionalLoss (q : Focus) : Prop :=
  q.reg ≠ .ordinary ∧ q.kind = .middle ∧ q.center = .listed .t ∧
    (q.output = q.before ++ q.after ∨ q.output = q.before ++ q.center :: q.after)

-- coverage: 7.1.41 | exactMiddleT | A focused dental t in any Vedic middle ending admits deletion, preserving both flanks.
-- reading: 7.1.41 | exactMiddleT | Kāśikā on t in ātmanepada including expanded endings, with retention under api. | Register, grammatical ownership and selected position inside the affix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.41.htm
theorem exactMiddleT : RuleExact "7.1.41" omitT OptionalLoss := by
  refine ⟨?_, ⟨⟨.vedic, .middle, [], t, [e], [e]⟩, rfl⟩,
    ⟨⟨.vedic, .active, [n], t, [i], [n,i]⟩, rfl⟩⟩
  intro q
  simp [omitT, OptionalLoss, Register.veda_iff, List.contains_iff_mem, and_assoc]

/-!
## Placement of num in the root

A grammatical num has n as its visible part. We compare the recursive
algorithm with a relational description by cutting the input at a vowel
followed by an entirely nonvocalic tail. A site without a vowel cannot
license this operation. The special treatment of masj comes separately.
-/

abbrev Ac (x : Phone) : Prop :=
  x.base ∈ [a,i,u,«ṛ»,«ḷ»,e,o,ai,au]

abbrev Jhal (x : Phone) : Prop :=
  x.base ∈ [k,kh,g,gh,c,ch,j,jh,«ṭ»,«ṭh»,«ḍ»,«ḍh»,t,th,d,dh,p,ph,b,bh,«ś»,«ṣ»,s,h]

private theorem vowel_ok (x : Phone) : vowel x = true ↔ Ac x := by
  cases x with
  | listed sym => cases sym <;> decide
  | _ => decide

private theorem jhal_ok (x : Phone) : jhal x = true ↔ Jhal x := by
  cases x with
  | listed sym => cases sym <;> decide
  | _ => decide

def Augmented (w out : Stem) : Prop :=
  ∃ pre x post, w = pre ++ x :: post ∧ Ac x ∧
    (∀ z ∈ post, ¬ Ac z) ∧ out = pre ++ x :: (.listed .n) :: post

private theorem split_vowel (w : Stem) (hw : w.any vowel = true) :
    ∃ pre x post, w = pre ++ x :: post ∧ vowel x = true ∧ post.any vowel = false := by
  induction w with
  | nil => simp at hw
  | cons x xs ih =>
    cases hs : xs.any vowel with
    | false => exact ⟨[], x, xs, rfl, by simpa [hs] using hw, hs⟩
    | true =>
      obtain ⟨pre, z, post, hsplit, hz, hp⟩ := ih hs
      exact ⟨x :: pre, z, post, by rw [hsplit]; rfl, hz, hp⟩

theorem num_ok (w out : Stem) :
    (w.any vowel = true ∧ num w = out) ↔ Augmented w out := by
  constructor
  · rintro ⟨hw,rfl⟩
    obtain ⟨pre,x,post,rfl,hx,hp⟩ := split_vowel w hw
    refine ⟨pre,x,post,rfl,(vowel_ok _).mp hx,?_,num_at_last_vowel _ _ _ hx hp⟩
    simpa [← Bool.not_eq_true, List.any_eq_true, vowel_ok] using hp
  · rintro ⟨pre,x,post,rfl,hx,hp,rfl⟩
    have hx' := (vowel_ok x).mpr hx
    have hp' : post.any vowel = false := by
      simpa [← Bool.not_eq_true, List.any_eq_true, vowel_ok] using hp
    exact ⟨by simp [List.any_append,hx'], num_at_last_vowel _ _ _ hx' hp'⟩

/-- The marker analysis distinguishes short i-it, long ī-it and the
single complex it ir. Pronunciation-only i carries no i-it marker. -/
inductive Upadesa where | root | suffix | nominal
  deriving DecidableEq

structure Citation where
  classOf : Upadesa
  body : Stem
  markers : List String
  output : Stem

def iditRun (q : Citation) : Bool :=
  q.classOf == .root && q.markers.contains "i" &&
    q.body.any vowel && num q.body == q.output

def IdIt (q : Citation) : Prop :=
  q.classOf = .root ∧ "i" ∈ q.markers ∧ Augmented q.body q.output

-- coverage: 7.1.58 | exactIdit | Insert n after the last vowel of an i-it root at citation, independently of any suffix.
-- reading: 7.1.58 | exactIdit | Kāśikā at dhātūpadeśa with ir treated as one marker and pronunciation-only i excluded. | Citation class, root sounds and segmented it inventory. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactIdit : RuleExact "7.1.58" iditRun IdIt := by
  refine ⟨?_, ⟨⟨.root, [k,u,«ḍ»], ["i"], [k,u,n,«ḍ»]⟩, rfl⟩,
    ⟨⟨.root, [bh,i,d], ["ir"], [bh,i,n,d]⟩, rfl⟩⟩
  intro q
  simp only [iditRun, IdIt, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq, and_assoc, num_ok]

/-!
## Root-specific num, 7.1.59–69

The tags denote *lexical entries*. The first eight are the tudādi
roots mucḷ, lupḷ, vidḷ, lip, sic, kṛtī, khid and piś of the Kāśikā,
excluding homonyms. The optional extra teaching on tṛmphādi is a
separate vārttika. We do use the stated exceptional placement within
masj before its final j, permitting subsequent loss of the s.

The current aṅga may already have changed since citation. In particular
it need not equal the citation spelling of its root. Affix identity and
affix onset are distinct. We prepend actual iṭ before checking the
onset, so a vowel i without iṭ behaves differently. For 65 and 66 the
onset is that of the prospective suffix, before the choice of yat
versus ṇyat. The preverb list is nearest first and contains *only*
upasargas. Thus ati as a karmapravacanīya does not count in 68.

In 64 the default labh branch is evaluated outside the special
khal/ghañ and ciṇ/ṇamul domains, which have their own distributions.
For 67 we include the negative force of the niyama without a preverb,
and reserve lone su or dur for the actual prohibition of 68. For 69
the Kāśikā explicitly restricts the optionality to unprefixed labh.
As elsewhere the outputs stop at the immediate num step. A further
anusaṅga loss, e.g. in Vedic ālabhya under the second explanation
ad 65, is not part of this step.
-/

inductive Root where
  | muc | lup | vid | lip | sic | krt | khid | pish
  | masj | nash | radh | jabh | rabh | labh | other
  deriving DecidableEq, Repr

inductive Suffix where
  | sha | shap | lit | khal | ghan | cin | namul | other
  deriving DecidableEq, Repr

inductive Prior where
  | ang | upa | su | dur | other
  deriving DecidableEq, Repr

structure Site where
  root : Root
  body : Stem
  suffix : Suffix
  sounds : Stem
  it : Bool := false
  upasargas : List Prior := []
  praise : Bool := false
  output : Stem
  deriving Repr

def Site.following (q : Site) : Stem :=
  if q.it then i :: q.sounds else q.sounds

def initialV (q : Site) := q.following.head?.any vowel
def initialJ (q : Site) := q.following.head?.any jhal
def initialY (q : Site) := q.following.head? == some (listed y)

def Starts (f : Phone → Prop) (q : Site) : Prop :=
  ∃ x rest, q.following = x :: rest ∧ f x

private theorem ac_ok (q : Site) : initialV q = true ↔ Starts Ac q := by
  unfold initialV Starts
  cases q.following <;> simp [vowel_ok]

private theorem onset_ok (q : Site) : initialJ q = true ↔ Starts Jhal q := by
  unfold initialJ Starts
  cases q.following <;> simp [jhal_ok]

private theorem y_ok (q : Site) :
    initialY q = true ↔ ∃ rest, q.following = (listed y) :: rest := by
  unfold initialY
  cases q.following <;> simp

def insert (q : Site) := q.body.any vowel && num q.body == q.output
def keep (q : Site) := q.body == q.output

private theorem insert_ok (q : Site) : insert q = true ↔ Augmented q.body q.output := by
  rw [insert, Bool.and_eq_true, beq_iff_eq, num_ok]

private theorem keep_ok (q : Site) : keep q = true ↔ q.output = q.body := by
  rw [keep, beq_iff_eq, eq_comm]

def mucGroup : Root → Bool
  | .muc | .lup | .vid | .lip | .sic | .krt | .khid | .pish => true
  | _ => false

abbrev Mucadi (root : Root) : Prop :=
  root ∈ [Root.muc,.lup,.vid,.lip,.sic,.krt,.khid,.pish]

def shaRun (q : Site) :=
  q.suffix == .sha && mucGroup q.root && insert q

def ShaNum (q : Site) : Prop :=
  Mucadi q.root ∧ q.suffix = .sha ∧ Augmented q.body q.output

-- coverage: 7.1.59 | exactMucadi | The eight mucādi entries take num in front of śa, distinguished from śap.
-- reading: 7.1.59 | exactMucadi | Kāśikā enumeration in the sūtra proper, before the supplementary tṛmphādi extension. | Tudādi lexical identity, current aṅga and grammatical suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactMucadi : RuleExact "7.1.59" shaRun ShaNum := by
  refine ⟨?_, ⟨{root := .muc, body := [m,u,c], suffix := .sha, sounds := [a], output := [m,u,n,c]}, rfl⟩, ⟨{root := .other, body := [t,u,d], suffix := .sha, sounds := [a], output := [t,u,n,d]}, rfl⟩⟩
  intro q
  have hm : ∀ x : Root, mucGroup x = true ↔ Mucadi x := by intro x; cases x <;> decide
  simp only [shaRun, ShaNum, Bool.and_eq_true, beq_iff_eq, hm, insert_ok, and_assoc]
  exact and_left_comm

def masjRun (q : Site) := initialJ q &&
  match q.root with
  | .masj => q.body.getLast?.any fun last =>
      (q.body.dropLast ++ [listed n,last]) == q.output
  | .nash => insert q
  | _ => false

def MasjNash (q : Site) : Prop :=
  Starts Jhal q ∧
   ((q.root = .masj ∧ ∃ pre last, q.body = pre ++ [last] ∧
                                  q.output = pre ++ [listed n,last]) ∨
    (q.root = .nash ∧ Augmented q.body q.output))

private theorem before_last (w out : Stem) :
    (w.getLast?.any fun last => (w.dropLast ++ [listed n,last]) == out) = true ↔
      ∃ pre last, w = pre ++ [last] ∧ out = pre ++ [listed n,last] := by
  constructor
  · intro h
    cases hx : w.getLast? with
    | none => simp [hx] at h
    | some last =>
      obtain ⟨pre,rfl⟩ := List.getLast?_eq_some_iff.mp hx
      exact ⟨pre,last,rfl,by symm; simpa using h⟩
  · rintro ⟨pre,last,rfl,rfl⟩
    simp

-- coverage: 7.1.60 | exactMasj | A jhal-initial suffix licenses num before the final of masj but after the last vowel of naś.
-- reading: 7.1.60 | exactMasj | Kāśikā with the prefinal placement vārttika on masj. | Root identity and actual stem, suffix sounds including any iṭ. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactMasj : RuleExact "7.1.60" masjRun MasjNash := by
  refine ⟨?_, ⟨{root := .masj, body := [m,a,s,j], suffix := .other, sounds := [t,a], output := [m,a,s,n,j]}, rfl⟩, ⟨{root := .masj, body := [m,a,s,j], suffix := .other, sounds := [t,a], output := [m,a,n,s,j]}, rfl⟩⟩
  intro q
  cases hr : q.root <;> simp [masjRun, MasjNash, onset_ok, hr, before_last, insert_ok]

def vetoRadh (q : Site) := q.root == .radh && q.it && q.suffix != .lit

def pairRun (q : Site) :=
  initialV q && [Root.radh,.jabh].contains q.root && !vetoRadh q && insert q

def RadhJabh (q : Site) : Prop :=
  Starts Ac q ∧
    (q.root = .jabh ∨ (q.root = .radh ∧ (q.it = false ∨ q.suffix = .lit))) ∧
    Augmented q.body q.output

def vetoRun (q : Site) := vetoRadh q && keep q

def RadhVeto (q : Site) : Prop :=
  q.root = .radh ∧ q.suffix ≠ .lit ∧ q.it = true ∧
    Starts Ac q ∧ q.output = q.body

private def radhSite : Site :=
  {root := .radh, body := [r,a,dh], suffix := .other, sounds := [a,k,a],
   output := [r,a,n,dh]}

-- coverage: 7.1.61 | exactRadhJabh | Vowel-initial affixes induce num in radh and jabh, subject to the iṭ veto for radh.
-- reading: 7.1.61 | exactRadhJabh | Kāśikā on 61–62, including iṭ of liṭ and the absence of a jabh exception. | Root, current body, affix sounds and liṭ and iṭ analyses. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactRadhJabh : RuleExact "7.1.61" pairRun RadhJabh := by
  refine ⟨?_, ⟨radhSite, rfl⟩, ⟨{radhSite with it := true}, rfl⟩⟩
  intro q
  simp only [pairRun, RadhJabh, Bool.and_eq_true, ac_ok, insert_ok, and_assoc]
  apply and_congr_right
  intro _
  by_cases hr : q.root = .radh
  · cases ht : q.it <;> simp [vetoRadh, hr, ht, List.contains_iff_mem]
  · simp [vetoRadh, hr, List.contains_iff_mem]

-- coverage: 7.1.62 | exactRadhVeto | Preserve radh without num before iṭ outside the perfect.
-- reading: 7.1.62 | exactRadhVeto | Kāśikā prohibition in the vowel environment, excluding liṭ, with iṭ distinguished from lexical i. | Root, actual body and following suffix with augment provenance. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactRadhVeto : RuleExact "7.1.62" vetoRun RadhVeto := by
  refine ⟨?_, ⟨{radhSite with it := true, output := radhSite.body}, rfl⟩,
    ⟨{radhSite with it := true, suffix := .lit, output := radhSite.body}, rfl⟩⟩
  intro q
  cases ht : q.it
  · simp [vetoRun,vetoRadh,RadhVeto,ht]
  · have h : Starts Ac q := ⟨i,q.sounds,by simp [Site.following,ht],by decide⟩
    simp [vetoRun,vetoRadh,RadhVeto,ht,h,keep_ok,and_assoc]

def ordinaryAc (q : Site) :=
  initialV q && ![Suffix.shap,.lit].contains q.suffix

def rabRun (q : Site) := q.root == .rabh && ordinaryAc q && insert q

def RabhNum (q : Site) : Prop :=
  q.root = .rabh ∧ Starts Ac q ∧ q.suffix ≠ .shap ∧ q.suffix ≠ .lit ∧
    Augmented q.body q.output

private theorem ordinaryAc_ok (q : Site) : ordinaryAc q = true ↔
    Starts Ac q ∧ q.suffix ≠ .shap ∧ q.suffix ≠ .lit := by
  simp [ordinaryAc, ac_ok, ← Bool.not_eq_true, List.contains_iff_mem]

-- coverage: 7.1.63 | exactRabh | Insert num in rabh before a vowel-initial affix except śap and liṭ.
-- reading: 7.1.63 | exactRabh | Kāśikā, with ac carried and the two excluded affix classes. | Root identity, aṅga, affix identity and onset with any iṭ. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactRabh : RuleExact "7.1.63" rabRun RabhNum := by
  refine ⟨?_, ⟨{radhSite with root := .rabh, body := [r,a,bh], output := [r,a,n,bh]},rfl⟩,
    ⟨{radhSite with root := .rabh, body := [r,a,bh], output := [r,a,n,bh], suffix := .shap, sounds := [a]},rfl⟩⟩
  intro q
  simp [rabRun, RabhNum, ordinaryAc_ok, insert_ok, and_assoc]

def labhBase (q : Site) :=
  q.root == .labh && ordinaryAc q &&
    ![Suffix.khal,.ghan,.cin,.namul].contains q.suffix && insert q

def LabhDefault (q : Site) : Prop :=
  q.root = .labh ∧ Starts Ac q ∧ q.suffix ≠ .shap ∧ q.suffix ≠ .lit ∧
    q.suffix ≠ .khal ∧ q.suffix ≠ .ghan ∧ q.suffix ≠ .cin ∧ q.suffix ≠ .namul ∧
    Augmented q.body q.output

private def labhSite : Site :=
  {root := .labh, body := labh, suffix := .other, sounds := [a,k,a], output := [l,a,n,bh]}

-- coverage: 7.1.64 | exactLabhDefault | Apply the rabh conditions to labh outside the specialized khal, ghañ, ciṇ and ṇamul branches.
-- reading: 7.1.64 | exactLabhDefault | Kāśikā 64–69, general vowel branch with śap and liṭ excluded and the four specifically governed suffixes routed separately. | Root and current stem, affix identity and onset. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactLabhDefault : RuleExact "7.1.64" labhBase LabhDefault := by
  refine ⟨?_, ⟨labhSite,rfl⟩, ⟨{labhSite with sounds := [t,aa]},rfl⟩⟩
  intro q
  simp [labhBase,LabhDefault,ordinaryAc_ok,insert_ok,← Bool.not_eq_true,
    List.contains_iff_mem,and_assoc]

def prospective (q : Site) (ps : Prior) :=
  q.root == .labh && q.upasargas.head? == some ps && initialY q && insert q

def angRun (q : Site) := prospective q .ang
def upaRun (q : Site) := q.praise && prospective q .upa

def FromPrefix (q : Site) (ps : Prior) : Prop :=
  q.root = .labh ∧ (∃ rest, q.upasargas = ps :: rest) ∧
    (∃ tail, q.following = listed y :: tail) ∧ Augmented q.body q.output

def AngNum (q : Site) := FromPrefix q .ang
def UpaNum (q : Site) := q.praise = true ∧ FromPrefix q .upa

private theorem prospective_ok (q : Site) (ps : Prior) :
    prospective q ps = true ↔ FromPrefix q ps := by
  cases hp : q.upasargas <;> simp [prospective,FromPrefix,hp,y_ok,insert_ok,and_assoc]

-- coverage: 7.1.65 | exactAng | Augment labh after āṅ in the domain of a prospective y-initial suffix.
-- reading: 7.1.65 | exactAng | Kāśikā before affix selection, following its second account of Vedic ālabhya by subsequent loss. | Root body, ordered upasargas and prospective onset. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactAng : RuleExact "7.1.65" angRun AngNum := by
  exact ⟨fun q => prospective_ok q .ang,
    ⟨{labhSite with sounds := [y,a], upasargas := [.ang]},rfl⟩,
    ⟨{labhSite with sounds := [y,a], upasargas := [.other,.ang]},rfl⟩⟩

-- coverage: 7.1.66 | exactUpa | Augment upa-labh before prospective y only in the sense of praise.
-- reading: 7.1.66 | exactUpa | Kāśikā, carrying prospective y and labh, before yat or ṇyat selection. | Lexical root and stem, prefix sequence, prospective onset and semantic analysis of praise. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactUpa : RuleExact "7.1.66" upaRun UpaNum := by
  refine ⟨?_, ⟨{labhSite with sounds := [y,a], upasargas := [.upa], praise := true},rfl⟩,
    ⟨{labhSite with sounds := [y,a], upasargas := [.upa]},rfl⟩⟩
  intro q
  simp [upaRun, UpaNum, prospective_ok]

def khalGhan (q : Site) := q.root == .labh && [Suffix.khal,.ghan].contains q.suffix

def single (q : Site) : Bool :=
  match q.upasargas with
  | [.su] | [.dur] => true
  | _ => false

def restrictRun (q : Site) :=
  khalGhan q && !single q && (if q.upasargas.isEmpty then keep q else insert q)

def singleRun (q : Site) := khalGhan q && single q && keep q

def gradedRun (q : Site) :=
  q.root == .labh && [Suffix.cin,.namul].contains q.suffix &&
    (insert q || (q.upasargas.isEmpty && keep q))

def IsKhalGhan (q : Site) :=
  q.root = .labh ∧ (q.suffix = .khal ∨ q.suffix = .ghan)

def Restricted (q : Site) :=
  IsKhalGhan q ∧
   ((q.upasargas = [] ∧ q.output = q.body) ∨
    (q.upasargas ≠ [] ∧ q.upasargas ≠ [.su] ∧ q.upasargas ≠ [.dur] ∧
      Augmented q.body q.output))

def LoneVeto (q : Site) :=
  IsKhalGhan q ∧ (q.upasargas = [.su] ∨ q.upasargas = [.dur]) ∧ q.output = q.body

def CinNamul (q : Site) :=
  q.root = .labh ∧ (q.suffix = .cin ∨ q.suffix = .namul) ∧
    (Augmented q.body q.output ∨ (q.upasargas = [] ∧ q.output = q.body))

private theorem single_ok (q : Site) :
    single q = true ↔ q.upasargas = [.su] ∨ q.upasargas = [.dur] := by
  unfold single
  cases q.upasargas with
  | nil => simp
  | cons ps rest => cases rest <;> cases ps <;> simp

private theorem khalGhan_ok (q : Site) :
    khalGhan q = true ↔ IsKhalGhan q := by
  simp [khalGhan,IsKhalGhan,List.contains_iff_mem]

-- coverage: 7.1.67 | exactKhalGhan | Require an upasarga for num of labh before khal or ghañ, assigning the lone su and dur cases to 68.
-- reading: 7.1.67 | exactKhalGhan | Kāśikā niyama, retaining unprefixed labh and augmenting prefixed labh outside the following prohibition. | Root and current aṅga, affix identity and list of syntactic upasargas. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactKhalGhan : RuleExact "7.1.67" restrictRun Restricted := by
  refine ⟨?_, ⟨{labhSite with suffix := .khal, sounds := [a], upasargas := [.other,.su]},rfl⟩,
    ⟨{labhSite with suffix := .khal, sounds := [a]},rfl⟩⟩
  intro q
  by_cases hp : q.upasargas = []
  · simp [restrictRun,Restricted,khalGhan_ok,keep_ok,single,hp]
  · simp [restrictRun,Restricted,khalGhan_ok,insert_ok,← Bool.not_eq_true,
      single_ok,hp,and_assoc]

-- coverage: 7.1.68 | exactSuDur | The lone preverb su or dur blocks num for labh with khal and ghañ.
-- reading: 7.1.68 | exactSuDur | Kāśikā on kevala, with a distinct result for additional upasargas and for mere karmapravacanīyas. | Lexical root, actual stem, suffix and all prior upasargas with non-upasargas filtered upstream. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactSuDur : RuleExact "7.1.68" singleRun LoneVeto := by
  refine ⟨?_, ⟨{labhSite with suffix := .khal, sounds := [a], upasargas := [.su], output := labh},rfl⟩,
    ⟨{labhSite with suffix := .khal, sounds := [a], upasargas := [.su,.other], output := labh},rfl⟩⟩
  intro q
  simp [singleRun,LoneVeto,khalGhan_ok,keep_ok,single_ok,and_assoc]

-- coverage: 7.1.69 | exactCinNamul | Labh with ciṇ or ṇamul accepts num, permitting retention only when unprefixed.
-- reading: 7.1.69 | exactCinNamul | Kāśikā vyavasthitavibhāṣā, mandatory with any upasarga even where 68 would block a different affix. | Current aṅga and root analysis, affix identity and upasarga sequence. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactCinNamul : RuleExact "7.1.69" gradedRun CinNamul := by
  refine ⟨?_, ⟨{labhSite with suffix := .cin, sounds := [i], output := labh},rfl⟩,
    ⟨{labhSite with suffix := .cin, sounds := [i], upasargas := [.su], output := labh},rfl⟩⟩
  intro q
  simp [gradedRun,CinNamul,insert_ok,keep_ok,List.contains_iff_mem,and_assoc]

/-- The restriction and its exception resolve every khal/ghañ site.
No choice of extra external material can disguise a second upasarga. -/
theorem khalPartition (q : Site) :
    (restrictRun q || singleRun q) = true ↔ IsKhalGhan q ∧
      (if q.upasargas = [] ∨ q.upasargas = [.su] ∨ q.upasargas = [.dur]
       then q.output = q.body else Augmented q.body q.output) := by
  by_cases hp : q.upasargas = []
  · simp [restrictRun,singleRun,single,hp,khalGhan_ok,keep_ok]
  · by_cases hs : q.upasargas = [.su] ∨ q.upasargas = [.dur]
    · have he := (single_ok q).mpr hs
      simp [restrictRun,singleRun,khalGhan_ok,keep_ok,he,hp,hs]
    · have he : single q = false := by simpa [← Bool.not_eq_true,single_ok] using hs
      simp [restrictRun,singleRun,khalGhan_ok,insert_ok,he,hp,hs]

/-!
## Initial augments of the ending ām

These are operations on a live, as yet unaugmented ending. A position
is a suP slot or a non-suP source, so locative ām and perfect ām
cannot masquerade as the genitive plural. The support is the stem at
this step, after any replacement such as tri → traya. No ā-lengthening,
ṣatva or ṇatva is performed here. We retain a/ā for the pronominal
exception even when ā is the feminine suffix. A designation such as
nadī, sarvanāman or ṣaṭ refers to its status in this analysis, not to
a list of typical words.

For 55, being final in a compound does not suffice. The numeral must
be principal as in parama-catur, unlike priya-catur. For 56 the final
lexeme matters also in a longer expression, illustrated in the Kāśikā
by sūta-grāmaṇī. The prescriptive reading of 56 makes the augment
independent of the choice of nadī for śrī. In contrast 57 explicitly
illustrates both alternatives even at the end of a ṛc quarter.
-/

open Batch.B161 (Case Count)

inductive Head where
  | catur | shri | gramani | go | other
  deriving DecidableEq

structure Nominal where
  slot : Option (Case × Count)
  body : Stem
  reg : Register := .ordinary
  finalLexeme : Head := .other
  sarvanaman : Bool := false
  nadi : Bool := false
  ap : Bool := false
  sat : Bool := false
  subordinate : Bool := false
  result : Stem

def genitive (q : Nominal) :=
  q.slot.any (fun pos => Batch.B161.source pos.1 pos.2 == .Am)

def GenPl (q : Nominal) : Prop := q.slot = some (Case.gen,Count.pl)

private theorem gen_ok (q : Nominal) : genitive q = true ↔ GenPl q := by
  unfold genitive GenPl
  cases q.slot with
  | none => decide
  | some pos =>
    obtain ⟨cas,ct⟩ := pos
    cases cas <;> cases ct <;> decide

def ending (q : Nominal) (front : Stem) := front ++ [aa, listed m] == q.result

def nut (q : Nominal) := ending q [n]
def sut (q : Nominal) := ending q [s]

private theorem nut_ok (q : Nominal) : nut q = true ↔ q.result = [listed n,aa,listed m] := by
  rw [nut,ending,beq_iff_eq,eq_comm]
  rfl

private theorem sut_ok (q : Nominal) : sut q = true ↔ q.result = [listed s,aa,listed m] := by
  rw [sut,ending,beq_iff_eq,eq_comm]
  rfl

def pronominal (q : Nominal) := q.sarvanaman && endsInA q.body

def sutRun (q : Nominal) := genitive q && pronominal q && sut q

def SutAm (q : Nominal) :=
  GenPl q ∧ q.sarvanaman = true ∧ AFinal q.body ∧ q.result = [listed s,aa,listed m]

private def sarva : Nominal :=
  {slot := some (.gen,.pl), body := [s,a,r,v,a], sarvanaman := true, result := [s,aa,m]}

-- coverage: 7.1.52 | exactSut | Prefix s to genitive plural ām after an a- or ā-final sarvanāman.
-- reading: 7.1.52 | exactSut | Kāśikā avarṇa carried from 50, restricting ām to the original genitive plural ending. | Source of the live ending, current stem and sarvanāman status. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactSut : RuleExact "7.1.52" sutRun SutAm := by
  refine ⟨?_, ⟨sarva,rfl⟩, ⟨{sarva with slot := some (.loc,.sg)},rfl⟩⟩
  intro q
  simp [sutRun,SutAm,gen_ok,pronominal,finalA_ok,sut_ok,and_assoc]

def shortList : Stem := [a,i,u,«ṛ»,«ḷ»]
def shortFinal (w : Stem) := w.getLast?.any shortList.contains

def Hrasva (w : Stem) : Prop :=
  ∃ front x, w = front ++ [listed x] ∧ x ∈ [a,i,u,«ṛ»,«ḷ»]

private theorem short_ok (w : Stem) : shortFinal w = true ↔ Hrasva w := by
  have hx (z : Phone) : shortList.contains z = true ↔
      ∃ x, z = listed x ∧ x ∈ [a,i,u,«ṛ»,«ḷ»] := by
    cases z <;> simp [shortList,List.contains_iff_mem]
  constructor
  · intro h
    unfold shortFinal at h
    cases he : w.getLast? with
    | none => simp [he] at h
    | some z =>
      obtain ⟨front,rfl⟩ := List.getLast?_eq_some_iff.mp he
      obtain ⟨x,rfl,hx'⟩ := (hx z).mp (by simpa using h)
      exact ⟨front,x,rfl,hx'⟩
  · rintro ⟨front,x,rfl,hx'⟩
    simpa [shortFinal] using (hx (listed x)).mpr ⟨x,rfl,hx'⟩

def basicRun (q : Nominal) :=
  genitive q && !pronominal q && (shortFinal q.body || q.nadi || q.ap) && nut q

def BasicNut (q : Nominal) :=
  GenPl q ∧ ¬ (q.sarvanaman = true ∧ AFinal q.body) ∧
    (Hrasva q.body ∨ q.nadi = true ∨ q.ap = true) ∧ q.result = [listed n,aa,listed m]

-- coverage: 7.1.54 | exactBasicNut | After a short vowel, nadī or feminine āp insert n before genitive plural ām, respecting pronominal suṭ.
-- reading: 7.1.54 | exactBasicNut | Kāśikā on 52 and 54, all three environments after the more specific suṭ case. | Live suffix source, current stem sounds, nadī, āp and sarvanāman analyses. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactBasicNut : RuleExact "7.1.54" basicRun BasicNut := by
  refine ⟨?_, ⟨{slot := some (.gen,.pl), body := [a,g,n,i], result := [n,aa,m]},rfl⟩,
    ⟨{sarva with result := [n,aa,m]},rfl⟩⟩
  intro q
  cases hs : q.sarvanaman <;>
    simp [basicRun,BasicNut,gen_ok,pronominal,hs,finalA_ok,short_ok,nut_ok,
      ← Bool.not_eq_true,and_assoc,or_assoc]

def numeralRun (q : Nominal) :=
  genitive q && (q.sat || q.finalLexeme == .catur) && !q.subordinate && nut q

def NumeralNut (q : Nominal) :=
  GenPl q ∧ (q.sat = true ∨ q.finalLexeme = .catur) ∧ q.subordinate = false ∧
    q.result = [listed n,aa,listed m]

private def catur : Nominal :=
  {slot := some (.gen,.pl), body := [c,a,t,u,r], finalLexeme := .catur, result := [n,aa,m]}

-- coverage: 7.1.55 | exactNumeralNut | Prefix n to genitive plural ām of principal ṣaṭ-class numerals or catur.
-- reading: 7.1.55 | exactNumeralNut | Kāśikā includes numeral-headed compounds and excludes subordinated numerals, distinguishing catur from ṣaṭ. | Source slot, final lexical identity, technical ṣaṭ designation and subordination. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactNumeralNut : RuleExact "7.1.55" numeralRun NumeralNut := by
  refine ⟨?_, ⟨catur,rfl⟩, ⟨{catur with body := [p,r,i,y,a,c,a,t,u,r], subordinate := true},rfl⟩⟩
  intro q
  simp [numeralRun,NumeralNut,gen_ok,nut_ok,and_assoc]

def vedicNutRun (q : Nominal) :=
  genitive q && q.reg.veda && [Head.shri,.gramani].contains q.finalLexeme && nut q

def VedicNut (q : Nominal) :=
  GenPl q ∧ q.reg ≠ .ordinary ∧
    (q.finalLexeme = .shri ∨ q.finalLexeme = .gramani) ∧
    q.result = [listed n,aa,listed m]

private def shri : Nominal :=
  {slot := some (.gen,.pl), reg := .vedic, body := [«ś»,r,ii], finalLexeme := .shri,
   result := [n,aa,m]}

-- coverage: 7.1.56 | exactVedicNut | Vedic śrī and grāmaṇī take nuṭ in genitive plural ām even without nadī designation.
-- reading: 7.1.56 | exactVedicNut | Kāśikā nityārtha reading including final grāmaṇī in sūta-grāmaṇī. | Register, live suffix source and current final lexeme. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactVedicNut : RuleExact "7.1.56" vedicNutRun VedicNut := by
  refine ⟨?_, ⟨shri,rfl⟩, ⟨{shri with reg := .ordinary},rfl⟩⟩
  intro q
  simp [vedicNutRun,VedicNut,gen_ok,Register.veda_iff,List.contains_iff_mem,nut_ok,and_assoc]

def goRun (q : Nominal) :=
  genitive q && q.reg == .rkFinal && q.finalLexeme == .go && (nut q || ending q [])

def GoAlternation (q : Nominal) :=
  GenPl q ∧ q.reg = .rkFinal ∧ q.finalLexeme = .go ∧
    (q.result = [listed n,aa,listed m] ∨ q.result = [aa,listed m])

private def go : Nominal :=
  {slot := some (.gen,.pl), reg := .rkFinal, body := [g,o], finalLexeme := .go,
   result := [n,aa,m]}

-- coverage: 7.1.57 | exactGo | Admit both nuṭ and plain genitive plural ām with go at the end of a ṛc quarter.
-- reading: 7.1.57 | exactGo | Kāśikā examples with and without nuṭ even at pāda end, before any subsequent change of go. | Source slot, final lexical identity and Vedic metrical position. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactGo : RuleExact "7.1.57" goRun GoAlternation := by
  refine ⟨?_, ⟨{go with result := [aa,m]},rfl⟩, ⟨{go with reg := .vedic},rfl⟩⟩
  intro q
  have he : ending q [] = true ↔ q.result = [aa,listed m] := by
    rw [ending,beq_iff_eq,eq_comm]
    rfl
  simp only [goRun, GoAlternation, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    gen_ok, nut_ok, he, and_assoc]
end Panini.Certified.Augments
