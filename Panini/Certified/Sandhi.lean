import Panini.RuleExact
import Panini.Batch.B126

/-!
# Individual saṃhitā operations

The local question is which edits an individual prescription contributes
to an analysed junction, under the Kāśikā reading at its own heading.
The numbers follow tools/sutras.tsv. Context and examples are from
[the Kāśikā, 6.1](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/).

A window gives two successive positions, their saṃhitā relation (6.1.72)
and the proposed **whole replacement** of those positions. All surrounding
material is preserved. Each positive test checks the changed sounds,
including any surviving right neighbor. An option for nonapplication
retains the two sources at this step, and does not assert that they can
survive later operations unchanged. When a rule is inapplicable it
licenses no edits. Cases of compulsory nonapplication are tested by
identity, so mere ineligibility is distinguishable from an active veto.

Phonemes project away accent and nasality. An ordinary letter includes
the written long vowels. A pluta is separately tagged by its vowel
class. An accessory outside the table is represented separately. Neither
an accessory nor a pluta is an ordinary long vowel. These are single
local rule decisions. Independent prakṛtibhāva prescriptions, later
rules, competition across distinct prescriptions and global ordering
are outside the decision except where the interaction is stated.
-/

namespace Panini.Certified.Sandhi

open Batch.B126 (Phone)

inductive Letter where
  | ordinary (x : Phone)
  | pluta (base : Sound)
  | accessory
  deriving DecidableEq

def basic (x : Sound) : Letter := .ordinary (.p x)
def aa : Letter := .ordinary .aa
def ii : Letter := .ordinary .ii
def uu : Letter := .ordinary .uu
def rr : Letter := .ordinary .rr

def Letter.base : Letter → Option Sound
  | .ordinary x => some x.radical
  | .pluta sym => some sym
  | .accessory => none

def short : Letter → Bool
  | .ordinary x => x.short
  | _ => false

def long : Letter → Bool
  | .ordinary x => x.long
  | _ => false

def ac (x : Letter) := x.base.any (decode .a 4).contains

abbrev Short (x : Letter) := x ∈ [basic .a,basic .i,basic .u,basic .«ṛ»,basic .«ḷ»]
abbrev Long (x : Letter) := x ∈ [aa,ii,uu,rr,basic .e,basic .o,basic .ai,basic .au]
abbrev Ac (x : Letter) :=
  Short x ∨ Long x ∨ ∃ sym ∈ [Sound.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au], x = .pluta sym

private theorem classes (x : Letter) :
    (short x = true ↔ Short x) ∧ (long x = true ↔ Long x) ∧ (ac x = true ↔ Ac x) := by
  cases x with
  | ordinary p =>
    cases p with
    | p sym => cases sym <;> simp [Ac] <;> decide
    | _ => simp [Ac] <;> decide
  | pluta sym =>
    cases sym <;> simp [Ac] <;> decide
  | accessory => simp [Ac] <;> decide

structure Window where
  x : Letter
  y : Letter
  connected : Bool
  out : List Letter

def Window.same (w : Window) := [w.x,w.y]

def test (w : Window) (gate : Bool) (forms : List (List Letter)) :=
  w.connected && gate && forms.contains w.out

private theorem test_iff (w : Window) (b : Bool) (xs : List (List Letter)) :
    test w b xs = true ↔ w.connected = true ∧ b = true ∧ w.out ∈ xs := by
  simp [test,and_assoc]

/-!
## Tuk before ch

The output retains the augment t on its own host, before subsequent
palatalization. In 73 the host is the vowel itself, including within a
reduplicative syllable. The additional Vedic viśvajana proposal under
76 is a distinct vārttika for shorts. For 75 we state its positive
instruction before 76 relaxes it. The latter applies only to ordinary
pada-final longs outside the two compulsory exceptions in 74.
-/

inductive Use where
  | slight | action | exclusiveLimit | inclusiveLimit | prohibition | other
  deriving DecidableEq

inductive Entry where | ang | mang | other
  deriving DecidableEq

structure Tuk where
  site : Window
  padaEnd : Bool
  entry : Entry
  use : Use

def insertT (w : Window) := [w.x,basic .t,w.y]

def tukShort (w : Window) := test w (short w.x && w.y == basic .ch) [insertT w]

def TukShort (w : Window) :=
  w.connected = true ∧ Short w.x ∧ w.y = basic .ch ∧ w.out = [w.x,basic .t,basic .ch]

-- coverage: 6.1.73 | exactShort | Every short vowel itself receives t immediately before ch in saṃhitā.
-- reading: 6.1.73 | exactShort | Kāśikā hrasva as the host, independent of root and suffix, before separate Vedic supplements. | Two pronounced positions, saṃhitā and the proposed sound string at the contact. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactShort : RuleExact "6.1.73" tukShort TukShort := by
  refine ⟨?_,⟨⟨basic .i,basic .ch,true,[basic .i,basic .t,basic .ch]⟩,rfl⟩,
    ⟨⟨basic .i,basic .ch,false,[basic .i,basic .t,basic .ch]⟩,rfl⟩⟩
  intro w
  by_cases hy : w.y = basic .ch <;>
    simp [tukShort,TukShort,test_iff,insertT,(classes w.x).1,hy,and_assoc]

def fixed (q : Tuk) :=
  q.site.x == aa && match q.entry with
    | .ang => [Use.slight,.action,.exclusiveLimit,.inclusiveLimit].contains q.use
    | .mang => q.use == .prohibition
    | .other => false

def Special (q : Tuk) :=
  q.site.x = aa ∧
   ((q.entry = .ang ∧ (q.use = .slight ∨ q.use = .action ∨
      q.use = .exclusiveLimit ∨ q.use = .inclusiveLimit)) ∨
    (q.entry = .mang ∧ q.use = .prohibition))

private theorem fixed_iff (q : Tuk) : fixed q = true ↔ Special q := by
  cases he : q.entry <;> simp [he,fixed,Special]

def specialT (q : Tuk) :=
  test q.site (fixed q && q.site.y == basic .ch) [insertT q.site]

def SpecialT (q : Tuk) :=
  q.site.connected = true ∧ Special q ∧ q.site.y = basic .ch ∧
    q.site.out = [aa,basic .t,basic .ch]

-- coverage: 6.1.74 | exactSpecial | Āṅ in four uses and prohibitive māṅ require t before ch even at a word boundary.
-- reading: 6.1.74 | exactSpecial | Kāśikā ṅ-marked particles as compulsory exceptions to the long-vowel option. | Actual ā, lexical entry including its marker, interpretation, adjacency and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSpecial : RuleExact "6.1.74" specialT SpecialT := by
  let w : Window := ⟨aa,basic .ch,true,[aa,basic .t,basic .ch]⟩
  refine ⟨?_,⟨⟨w,true,.mang,.prohibition⟩,by decide⟩,
    ⟨⟨w,true,.mang,.other⟩,by decide⟩⟩
  intro q
  by_cases hx : q.site.x = aa <;> by_cases hy : q.site.y = basic .ch <;>
    simp [specialT,SpecialT,test_iff,insertT,fixed_iff,Special,hx,hy,and_assoc]

def longT (w : Window) := test w (long w.x && w.y == basic .ch) [insertT w]

def LongT (w : Window) :=
  w.connected = true ∧ Long w.x ∧ w.y = basic .ch ∧ w.out = [w.x,basic .t,basic .ch]

-- coverage: 6.1.75 | exactLong | Long vowels including the four diphthongs receive t before ch.
-- reading: 6.1.75 | exactLong | Kāśikā positive instruction before the following optionality rule. | Contiguous sounds and proposed result with quantity preserved. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactLong : RuleExact "6.1.75" longT LongT := by
  let w : Window := ⟨basic .e,basic .ch,true,[basic .e,basic .t,basic .ch]⟩
  refine ⟨?_,⟨w,by decide⟩,⟨{w with x := .pluta .e},by decide⟩⟩
  intro w
  by_cases hy : w.y = basic .ch <;>
    simp [longT,LongT,test_iff,insertT,(classes w.x).2.1,hy,and_assoc]

def finalT (q : Tuk) :=
  let w := q.site
  test w (long w.x && w.y == basic .ch && q.padaEnd && !fixed q) [w.same,insertT w]

def FinalT (q : Tuk) :=
  let w := q.site
  w.connected = true ∧ Long w.x ∧ w.y = basic .ch ∧ q.padaEnd = true ∧
   ¬ Special q ∧ (w.out = [w.x,basic .ch] ∨ w.out = [w.x,basic .t,basic .ch])

-- coverage: 6.1.76 | exactFinal | A pada-final long before ch outside 74 permits either t or retention.
-- reading: 6.1.76 | exactFinal | Kāśikā optional relaxation of 75, separate from the viśvajana vārttika. | Sound quantity, juncture, pada boundary, particle identity and sense. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactFinal : RuleExact "6.1.76" finalT FinalT := by
  let w : Window := ⟨aa,basic .ch,true,[aa,basic .ch]⟩
  refine ⟨?_,⟨⟨w,true,.other,.other⟩,by decide⟩,
    ⟨⟨w,true,.ang,.slight⟩,by decide⟩⟩
  intro q
  by_cases hy : q.site.y = basic .ch <;>
    simp [finalT,FinalT,test_iff,insertT,Window.same,(classes q.site.x).2.1,hy,
      ← Bool.not_eq_true,fixed_iff,and_assoc]


/-!
## Substitution at the first position

Rules 77 and 78 give the defaults before the later joint-replacement
exceptions. They are tested here as instructions at this stage, not as
a claim that e.g. the yaṇ candidate wins over savarṇadīrgha. The
pratyāhāra tests work on the letter class. The original second vowel,
including quantity, survives verbatim.
-/

abbrev Table := List (Sound × List Letter)

def replaceFirst (w : Window) (gate : Bool) (f : Sound → Option (List Letter)) :=
  test w gate (((w.x.base.bind f).toList).map fun z => z ++ [w.y])

def MapsTo (w : Window) (rows : Table) : Prop :=
  ∃ src mid, w.x.base = some src ∧ (src,mid) ∈ rows ∧ w.out = mid ++ [w.y]

private theorem replace_iff {f : Sound → Option (List Letter)} {rows : Table}
    (ok : ∀ x z, f x = some z ↔ (x,z) ∈ rows) (w : Window) (g : Bool) :
    replaceFirst w g f = true ↔ w.connected = true ∧ g = true ∧ MapsTo w rows := by
  rw [replaceFirst,test_iff,MapsTo]
  cases hx : w.x.base with
  | none => simp
  | some src =>
    simp only [List.mem_map,Option.mem_toList,Option.bind_some,← ok]
    simp
    intro _ _
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm

def yan (sym : Sound) : Option (List Letter) :=
  if sym ∈ decode .i 2 then
    some ((Batch.B126.beforeVowel (.p sym)).map Letter.ordinary)
  else none

def yanRows : Table :=
  [(.i,[basic .y]),(.u,[basic .v]),(.«ṛ»,[basic .r]),(.«ḷ»,[basic .l])]

private theorem yan_ok (x : Sound) (z : List Letter) :
    yan x = some z ↔ (x,z) ∈ yanRows := by
  have h : decode .i 2 = [Sound.i,.u,.«ṛ»,.«ḷ»] := by decide
  cases x <;> simp [yan,h,Batch.B126.beforeVowel,yanRows,basic] <;> exact eq_comm

def ec (x : Sound) : Option (List Letter) :=
  let ys := Batch.B126.ecExpansion x
  if ys.isEmpty then none else some (ys.map Letter.ordinary)

def ecRows : Table :=
  [(.e,[basic .a,basic .y]),(.o,[basic .a,basic .v]),
   (.ai,[aa,basic .y]),(.au,[aa,basic .v])]

private theorem ec_ok (x : Sound) (z : List Letter) :
    ec x = some z ↔ (x,z) ∈ ecRows := by
  cases x <;> simp [ec,Batch.B126.ecExpansion,ecRows,basic,aa,eq_comm]

def beforeVowel (f : Sound → Option (List Letter)) (w : Window) :=
  replaceFirst w (ac w.y) f

def BeforeVowel (rows : Table) (w : Window) :=
  w.connected = true ∧ Ac w.y ∧ MapsTo w rows

-- coverage: 6.1.77 | exactGlide | At a joined vowel contact the default ik substitution replaces the first position by y, v, r or l in order.
-- reading: 6.1.77 | exactGlide | Kāśikā positive yaṇ instruction, before replacement by later specific rules, including 101. | Input sound classes at the step, saṃhitā and the proposed output pair. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactGlide : RuleExact "6.1.77" (beforeVowel yan) (BeforeVowel yanRows) := by
  refine ⟨?_,⟨⟨rr,basic .a,true,[basic .r,basic .a]⟩,by decide⟩,
    ⟨⟨rr,basic .k,true,[basic .r,basic .k]⟩,by decide⟩⟩
  intro w
  rw [beforeVowel,replace_iff yan_ok,(classes w.y).2.2,BeforeVowel]

-- coverage: 6.1.78 | exactExpansion | The four ec classes expand respectively to ay, av, āy and āv and leave the following vowel intact.
-- reading: 6.1.78 | exactExpansion | Kāśikā yathāsaṅkhya substitution at the default step, prior to later pūrvarūpa exceptions. | Joined contact, both sound classes with quantities and the proposed replacement. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactExpansion : RuleExact "6.1.78" (beforeVowel ec) (BeforeVowel ecRows) := by
  refine ⟨?_,⟨⟨basic .au,ii,true,[aa,basic .v,ii]⟩,by decide⟩,
    ⟨⟨basic .au,ii,true,[basic .a,basic .v,ii]⟩,by decide⟩⟩
  intro w
  rw [beforeVowel,replace_iff ec_ok,(classes w.y).2.2,BeforeVowel]

/-!
The test for a v-ending replacement uses the result of 78. For 79
and 80 the suffix ID belongs to the affix beginning at the right of
this very contact. The root's cause records which affix conditioned
its vowel. An independently present o or au in a nominal is permitted.
The supplementary proposals for go followed by yūti are separate.
-/

def vant (x : Sound) :=
  (ec x).filter fun ys => ys.getLast? == some (basic .v)

def vantRows : Table := [(.o,[basic .a,basic .v]),(.au,[aa,basic .v])]

private theorem vant_ok (x : Sound) (z : List Letter) :
    vant x = some z ↔ (x,z) ∈ vantRows := by
  cases x <;> simp [vant,ec,Batch.B126.ecExpansion,vantRows,basic,aa,Option.filter] <;> exact eq_comm

open Batch.B126 (VowelOrigin)

structure AffixSite where
  w : Window
  origin : VowelOrigin
  affix : Option Nat

def matchesAffix (q : AffixSite) :=
  Batch.B126.Contact.affixMatches ⟨.internal,q.origin,q.affix⟩

def Cause (q : AffixSite) :=
  ∃ id, q.affix = some id ∧ (q.origin = .nominal ∨ q.origin = .root (some id))

private theorem match_iff (q : AffixSite) : matchesAffix q = true ↔ Cause q := by
  cases ho : q.origin <;> cases hf : q.affix <;>
    simp [matchesAffix,Batch.B126.Contact.affixMatches,Cause,ho,hf]

def beforeY (q : AffixSite) :=
  replaceFirst q.w (q.w.y == basic .y && matchesAffix q) vant

def BeforeY (q : AffixSite) :=
  q.w.connected = true ∧ q.w.y = basic .y ∧ Cause q ∧ MapsTo q.w vantRows

private def gavy : AffixSite := ⟨⟨basic .o,basic .y,true,[basic .a,basic .v,basic .y]⟩,
  .nominal,some 6⟩

-- coverage: 6.1.79 | exactVant | Only the v-final expansions av and āv apply before suffixal y, including the 80 restriction for roots.
-- reading: 6.1.79 | exactVant | Kāśikā on 79 and 80, excluding the separate yūti supplements. | Phoneme pair, suffix occurrence, root or nominal source and any conditioning affix ID. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactVant : RuleExact "6.1.79" beforeY BeforeY := by
  refine ⟨?_,⟨gavy,by decide⟩,⟨{gavy with affix := none},by decide⟩⟩
  intro q
  simp [beforeY,replace_iff vant_ok,BeforeY,match_iff,and_assoc]

def rootRestriction (q : AffixSite) :=
  match q.origin with
  | .nominal => false
  | .root _ =>
    if matchesAffix q then beforeY q
    else test q.w (q.affix.isSome && q.w.y == basic .y &&
      (q.w.x.base.bind vant).isSome) [q.w.same]

def RootRestriction (q : AffixSite) :=
  q.w.connected = true ∧ q.w.y = basic .y ∧
    ∃ cause id, q.origin = .root cause ∧ q.affix = some id ∧
      ((cause = some id ∧ MapsTo q.w vantRows) ∨
       (cause ≠ some id ∧ (q.w.x.base = some .o ∨ q.w.x.base = some .au) ∧
        q.w.out = [q.w.x,q.w.y]))

private theorem canV (x : Letter) :
    (x.base.bind vant).isSome = true ↔ x.base = some .o ∨ x.base = some .au := by
  cases x.base with
  | none => decide
  | some z => cases z <;> decide

-- coverage: 6.1.80 | exactRootCause | For root o or au before suffixal y, apply the v expansion precisely if that suffix caused the vowel and retain it otherwise.
-- reading: 6.1.80 | exactRootCause | Kāśikā niyama confined to the root domain, with an explicit negative effect for atannimitta. | Root vowel, optional ID of its cause and identity of the affix now beginning with y. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactRootCause : RuleExact "6.1.80" rootRestriction RootRestriction := by
  let q := {gavy with origin := .root (some 5)}
  refine ⟨?_,⟨{q with w := {q.w with out := q.w.same}},by decide⟩,⟨q,by decide⟩⟩
  intro q
  cases ho : q.origin with
  | nominal => simp [rootRestriction,RootRestriction,ho]
  | root cause =>
    cases hf : q.affix with
    | none => simp [rootRestriction,RootRestriction,ho,match_iff,Cause,hf,test_iff]
    | some id =>
      by_cases h : cause = some id <;>
        simp [rootRestriction,RootRestriction,ho,match_iff,Cause,hf,test_iff,
          exactVant.iff_spec,BeforeY,h,canV,Window.same,and_assoc]



/-!
## Yat after root e

The affix must actually be yat, beginning here at y. The contact is
the final e of the prepared stem plus that y. The substitute ay
contributes a second y to the resulting string, as in kṣay-ya and
kray-ya. Any untouched base material, remaining affix and prospective
feminine ending are outside this contact. In 83 we require the source
of fear interpretation for bhī and feminine use for pra-vī. The extra
proposal on hradayyā āpaḥ is distinct.
-/

inductive Root where | ksi | ji | kri | bhi | vi | other
  deriving DecidableEq
inductive YatSense where | possible | forSale | sourceOfFear | other
  deriving DecidableEq
inductive Suffix where | yat | other
  deriving DecidableEq
inductive Prefix where | pra | other
  deriving DecidableEq

structure Yat where
  w : Window
  root : Root
  suffix : Suffix
  meaning : YatSense
  vedic : Bool := false
  feminine : Bool := false
  preverbs : List Prefix := []

def yResult := [basic .a,basic .y,basic .y]

def yatRun (f : Yat → Bool) (q : Yat) :=
  test q.w (q.suffix == .yat && q.w.x == basic .e && q.w.y == basic .y && f q)
    [(Batch.B126.ecExpansion .e).map Letter.ordinary ++ [q.w.y]]

def YatSpec (p : Yat → Prop) (q : Yat) :=
  q.w.connected = true ∧ q.suffix = .yat ∧ q.w.x = basic .e ∧ q.w.y = basic .y ∧
    p q ∧ q.w.out = yResult

private theorem yat_iff {f : Yat → Bool} {p : Yat → Prop}
    (hf : ∀ q, f q = true ↔ p q) (q : Yat) :
    yatRun f q = true ↔ YatSpec p q := by
  by_cases h : q.w.y = basic .y <;>
    simp [yatRun,YatSpec,test_iff,hf,h,Batch.B126.ecExpansion,and_assoc]
  intro _ _ _ _
  rfl

def possible (q : Yat) := [Root.ksi,.ji].contains q.root && q.meaning == .possible
def Possible (q : Yat) := (q.root = .ksi ∨ q.root = .ji) ∧ q.meaning = .possible

private def yatSite (root : Root) (s : YatSense) : Yat :=
  {w := ⟨basic .e,basic .y,true,yResult⟩, root, suffix := .yat, meaning := s}

-- coverage: 6.1.81 | exactPossible | Kṣi and ji have ay before yat in the possibility use, yielding kṣayya and jayya.
-- reading: 6.1.81 | exactPossible | Kāśikā stipulation of ay for prepared e, with śakyārtha. | Root, affix identity, interpretation and the actual joined e-y contact. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactPossible : RuleExact "6.1.81" (yatRun possible) (YatSpec Possible) := by
  refine ⟨yat_iff ?_,⟨yatSite .ksi .possible,by decide⟩,⟨yatSite .ji .other,by decide⟩⟩
  intro q
  simp [possible,Possible]

def sale (q : Yat) := q.root == .kri && q.meaning == .forSale
def Sale (q : Yat) := q.meaning = .forSale ∧ q.root = .kri

-- coverage: 6.1.82 | exactSale | Krī has ay before yat for goods offered for sale, yielding krayya.
-- reading: 6.1.82 | exactSale | Kāśikā distinguishes displayed goods from what one needs to buy. | Root and affix identity, offered-for-sale sense and joined e-y contact. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSale : RuleExact "6.1.82" (yatRun sale) (YatSpec Sale) := by
  refine ⟨yat_iff ?_,⟨yatSite .kri .forSale,by decide⟩,⟨yatSite .kri .other,by decide⟩⟩
  intro q
  simp [sale,Sale,and_comm]

def specialYat (q : Yat) :=
  q.vedic && match q.root with
    | .bhi => q.meaning == .sourceOfFear
    | .vi => q.feminine && q.preverbs.head? == some .pra
    | _ => false

def SpecialYat (q : Yat) :=
  q.vedic = true ∧
   ((q.root = .bhi ∧ q.meaning = .sourceOfFear) ∨
    (q.root = .vi ∧ q.feminine = true ∧ ∃ tail, q.preverbs = .pra :: tail))

-- coverage: 6.1.83 | exactVedicYat | Vedic ay before yat in bhayya for a source of fear and in feminine pravayyā.
-- reading: 6.1.83 | exactVedicYat | Kāśikā apādāna for bhī and feminine-only use of pra-vī, apart from the hradayyā supplement. | Joined e-y contact, Vedic register, nearest preverb first, root, affix, sense and gender. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactVedicYat : RuleExact "6.1.83" (yatRun specialYat) (YatSpec SpecialYat) := by
  let q := {yatSite .vi .other with vedic := true,preverbs := [.pra]}
  refine ⟨yat_iff ?_,⟨{q with feminine := true},by decide⟩,⟨q,by decide⟩⟩
  intro q
  cases hr : q.root <;> cases hp : q.preverbs <;>
    simp [specialYat,SpecialYat,hr,hp]



/-!
## Joint grading

One replacement span takes the place of both sounds under 6.1.84.
A liquid following the grading vowel belongs to this span. In this
section 87 is tested after assigning ec to 88 and a-vowels to the
homogeneous class of 101. The remaining general guṇa branch covers
the entire ik domain, including ḷ. These two default grading routes
precede the special lexical and morphological prescriptions. The
subsequent tests for 89–97 are individual rules, with specific
interactions indicated in their readings.
-/

def avarna (x : Letter) := x.base == some Sound.a
def A (x : Letter) := x.base = some Sound.a

def grade (strong : Bool) : Sound → Option (List Letter)
  | .a => if strong then some [aa] else none
  | .i => some [basic (if strong then .ai else .e)]
  | .u => some [basic (if strong then .au else .o)]
  | .«ṛ» => some [if strong then aa else basic .a,basic .r]
  | .«ḷ» => some [if strong then aa else basic .a,basic .l]
  | .e | .ai => if strong then some [basic .ai] else none
  | .o | .au => if strong then some [basic .au] else none
  | _ => none

def gunaRows : Table :=
  [(.i,[basic .e]),(.u,[basic .o]),(.«ṛ»,[basic .a,basic .r]),(.«ḷ»,[basic .a,basic .l])]

def vrddhiRows : Table :=
  [(.a,[aa]),(.i,[basic .ai]),(.u,[basic .au]),(.«ṛ»,[aa,basic .r]),(.«ḷ»,[aa,basic .l]),
   (.e,[basic .ai]),(.o,[basic .au]),(.ai,[basic .ai]),(.au,[basic .au])]

def tableFor (strong : Bool) := if strong then vrddhiRows else gunaRows

private theorem grade_iff (strength : Bool) (x : Sound) (out : List Letter) :
    grade strength x = some out ↔ (x,out) ∈ tableFor strength := by
  cases strength <;> cases x <;>
    simp [grade,tableFor,vrddhiRows,gunaRows] <;> exact eq_comm

def joint (w : Window) (gate strong : Bool) :=
  test w gate (w.y.base.bind (grade strong)).toList

def Graded (w : Window) (rows : Table) :=
  ∃ src, w.y.base = some src ∧ (src,w.out) ∈ rows

private theorem joint_iff (w : Window) (gate strong : Bool) :
    joint w gate strong = true ↔
      w.connected = true ∧ gate = true ∧ Graded w (tableFor strong) := by
  rw [joint,test_iff]
  cases h : w.y.base <;> simp [Graded,h,grade_iff]

def basicGuna (w : Window) := joint w (avarna w.x) false
def Guna (w : Window) := w.connected = true ∧ A w.x ∧ Graded w gunaRows

-- coverage: 6.1.87 | exactGuna | The guṇa route after class exceptions maps a-vowel plus ik to e, o, ar or al in one span.
-- reading: 6.1.87 | exactGuna | Kāśikā with l after ḷ, taking 88 on ec and 101 on a-vowels before special morphological rules. | Vowel classes and quantities, saṃhitā and proposed joint span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactGuna : RuleExact "6.1.87" basicGuna Guna := by
  refine ⟨?_,⟨⟨aa,basic .«ḷ»,true,[basic .a,basic .l]⟩,by decide⟩,
    ⟨⟨aa,basic .«ḷ»,true,[basic .a,basic .r]⟩,by decide⟩⟩
  intro w
  simp [basicGuna,Guna,joint_iff,tableFor,avarna,A]

def isEc (x : Letter) := x.base.any (decode .e 4).contains

def Ec (x : Letter) := x.base ∈ [some Sound.e,some .o,some .ai,some .au]

private theorem ec_iff (x : Letter) : isEc x = true ↔ Ec x := by
  have h : decode .e 4 = [Sound.e,.o,.ai,.au] := by decide
  unfold isEc Ec
  cases x.base <;> simp [h]

def elevated (w : Window) := joint w (avarna w.x && isEc w.y) true

def Elevated (w : Window) :=
  w.connected = true ∧ A w.x ∧ Ec w.y ∧ Graded w vrddhiRows

-- coverage: 6.1.88 | exactVrddhi | An a-vowel with any ec vowel has ai or au as the joint vṛddhi substitute.
-- reading: 6.1.88 | exactVrddhi | Kāśikā exception to guṇa in the full ec class before later special prescriptions. | Contact classes, saṃhitā and proposed replacement. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactVrddhi : RuleExact "6.1.88" elevated Elevated := by
  refine ⟨?_,⟨⟨aa,basic .o,true,[basic .au]⟩,by decide⟩,
    ⟨⟨aa,basic .o,true,[basic .o]⟩,by decide⟩⟩
  intro w
  simp [elevated,Elevated,joint_iff,tableFor,avarna,A,ec_iff,and_assoc]

/-!
In 89 ec modifies iṇ 'go'. For edh 'grow' both its original e and
the ai arising from āṭ before it count. See the two steps of upaidhata
in https://sanskritvidya.com/panini/6/1/89. The augment āṭ is distinct
from the prefix āṅ. The ū of ūṭ is identified separately.
The oṃ and āṅ route of 95 has precedence here,
in contrast with 90. The 89 supplements concerning akṣa etc. are not
part of this sūtra. An āṅ origin includes a current joint vowel of
which that prefix is the first source, as in adya + oḍhā.
-/

inductive Head where | go | grow | ut | other
  deriving DecidableEq
inductive Initial where | om | ang | other
  deriving DecidableEq

structure Trigger where
  w : Window
  head : Head
  initial : Initial := .other

def specialGrade (q : Trigger) :=
  joint q.w (avarna q.w.x && q.initial == .other &&
    match q.head with
    | .go => isEc q.w.y
    | .grow => [some Sound.e,some .ai].contains q.w.y.base
    | .ut => q.w.y == uu
    | .other => false) true

def SpecialGrade (q : Trigger) :=
  q.w.connected = true ∧ A q.w.x ∧ q.initial = .other ∧
    ((q.head = .go ∧ Ec q.w.y) ∨ (q.head = .grow ∧ (q.w.y.base = some .e ∨ q.w.y.base = some .ai)) ∨
      (q.head = .ut ∧ q.w.y = uu)) ∧ Graded q.w vrddhiRows

-- coverage: 6.1.89 | exactThree | An a-vowel gives joint vṛddhi with ec-initial iṇ, edh with e or ai and ūṭ while leaving the 95 route intact.
-- reading: 6.1.89 | exactThree | Kāśikā on ety-edhaty-ūṭ, with ec restricted to iṇ, edh including its āṭ contraction, and the separate supplements excluded. | Identified right root or substitute, possible om or āṅ origin, sounds and saṃhitā. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactThree : RuleExact "6.1.89" specialGrade SpecialGrade := by
  let w : Window := ⟨basic .a,basic .e,true,[basic .ai]⟩
  refine ⟨?_,⟨⟨w,.go,.other⟩,by decide⟩,⟨⟨w,.go,.ang⟩,by decide⟩⟩
  intro q
  cases h : q.head <;>
    simp [specialGrade,SpecialGrade,h,joint_iff,tableFor,avarna,A,ec_iff,and_assoc]

inductive LeftSource where | augmentAt | preverb | other
  deriving DecidableEq
structure Augment where
  w : Window
  source : LeftSource

def augment (q : Augment) :=
  joint q.w (q.source == .augmentAt && q.w.x == aa) true

def AugmentGrade (q : Augment) :=
  q.w.connected = true ∧ q.source = .augmentAt ∧ q.w.x = aa ∧ Graded q.w vrddhiRows

-- coverage: 6.1.90 | exactAt | Āṭ and any following vowel have one vṛddhi substitute, including a liquid follower for ṛ or ḷ.
-- reading: 6.1.90 | exactAt | Kāśikā drops the ec restriction and lets the augment override the pararūpa prescriptions. | Identification of āṭ independently of its sound, actual contact and proposed replacement. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactAt : RuleExact "6.1.90" augment AugmentGrade := by
  let w : Window := ⟨aa,ii,true,[basic .ai]⟩
  refine ⟨?_,⟨⟨w,.augmentAt⟩,by decide⟩,⟨⟨w,.preverb⟩,by decide⟩⟩
  intro q
  simp [augment,AugmentGrade,joint_iff,tableFor,and_assoc]

/-- The first junction is āṭ + e of edh. Its output provides the
right source of the second junction with the a of upa. -/
theorem upaidhata (middle : Letter) (out : List Letter) :
    (augment ⟨⟨aa,basic .e,true,[middle]⟩,.augmentAt⟩ = true ∧
     specialGrade ⟨⟨basic .a,middle,true,out⟩,.grow,.other⟩ = true) ↔
    middle = basic .ai ∧ out = [basic .ai] := by
  have first : augment ⟨⟨aa,basic .e,true,[middle]⟩,.augmentAt⟩ = true ↔
      middle = basic .ai := by
    simp [augment,joint,test,grade,basic,Letter.base,Phone.radical] <;> exact eq_comm
  rw [first]
  by_cases h : middle = basic .ai
  · subst middle
    simp [specialGrade,joint,avarna,test,grade,basic,Letter.base,Phone.radical] <;> exact eq_comm
  · simp [h]

inductive Dhatu where
  | simple (node : Nat)
  | fromSubanta (node : Nat)
  | absent
  deriving DecidableEq

structure Verbal where
  w : Window
  root : Dhatu
  preverbTargets : List Nat

def governs (q : Verbal) := match q.root with
  | .simple node | .fromSubanta node => q.preverbTargets.contains node
  | .absent => false

def Governs (q : Verbal) :=
  ∃ node ∈ q.preverbTargets, q.root = .simple node ∨ q.root = .fromSubanta node

private theorem governs_iff (q : Verbal) : governs q = true ↔ Governs q := by
  cases h : q.root <;> simp [governs,Governs,h]

def rStart (q : Verbal) :=
  avarna q.w.x && governs q && [basic .«ṛ»,basic .«ḷ»].contains q.w.y

def RStart (q : Verbal) :=
  A q.w.x ∧ Governs q ∧ (q.w.y = basic .«ṛ» ∨ q.w.y = basic .«ḷ»)

private theorem rstart_iff (q : Verbal) : rStart q = true ↔ RStart q := by
  simp [rStart,RStart,avarna,A,governs_iff,and_assoc]

def rootR (q : Verbal) := joint q.w (rStart q) true
def RootR (q : Verbal) := q.w.connected = true ∧ RStart q ∧ Graded q.w vrddhiRows

-- coverage: 6.1.91 | exactRootR | An a-final upasarga governing a root beginning in short ṛ or ḷ gives ār or āl.
-- reading: 6.1.91 | exactRootR | Kāśikā positive rule before the option in 92, including ṛ and ḷ sāvarṇya but excluding long ṝ. | Root occurrence and list of verbal targets of the left preverb, contact sounds and claimed span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactRootR : RuleExact "6.1.91" rootR RootR := by
  let w : Window := ⟨basic .a,basic .«ṛ»,true,[aa,basic .r]⟩
  refine ⟨?_,⟨⟨w,.simple 7,[7]⟩,by decide⟩,⟨⟨w,.simple 7,[8]⟩,by decide⟩⟩
  intro q
  simp [rootR,RootR,joint_iff,tableFor,rstart_iff]

def derivedR (q : Verbal) :=
  match q.root with
  | .fromSubanta _ => rootR q || joint q.w (rStart q) false
  | _ => false

def DerivedR (q : Verbal) :=
  (∃ id, q.root = .fromSubanta id) ∧ q.w.connected = true ∧ RStart q ∧
    (Graded q.w vrddhiRows ∨ Graded q.w gunaRows)

-- coverage: 6.1.92 | exactDerivedR | Both vṛddhi and guṇa are licensed in the short ṛ or ḷ environment when the verbal base is nominally derived.
-- reading: 6.1.92 | exactDerivedR | Kāśikā on Āpiśali, taking the name as honorific and the two alternatives as generally available. | Denominative analysis, actual preverb dependencies, vowel quantities and proposed joint span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactDerivedR : RuleExact "6.1.92" derivedR DerivedR := by
  let w : Window := ⟨basic .a,basic .«ḷ»,true,[basic .a,basic .l]⟩
  refine ⟨?_,⟨⟨w,.fromSubanta 7,[7]⟩,by decide⟩,⟨⟨w,.simple 7,[7]⟩,by decide⟩⟩
  intro q
  cases h : q.root <;>
    simp [derivedR,DerivedR,h,rootR,joint_iff,tableFor,rstart_iff,← and_or_left]


/-!
## Accusative ā and the pararūpa group

An ending label is the current sup ending, not an arbitrary sequence
of homophonous sounds. The rule for o before am and śas is independent
of the verbal preverb context of its neighbors.

For 94 use the main Kāśikā analysis. It separately reports another view
extending the option from 92 to nominal roots. The 89 exceptions stand
apart. For 96 we look at the literal two sounds us, not just the
suffix jus. This is the conclusion of the
[Nyāsa on 96](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.96.htm).
-/

inductive Sup where
  | am | shas | jas | ngasi | ngas | other
  deriving DecidableEq

structure Nominal where
  w : Window
  ending : Sup
  vedic : Bool := false

def accO (q : Nominal) :=
  test q.w (q.w.x == basic .o && q.w.y == basic .a && [Sup.am,.shas].contains q.ending) [[aa]]

def AccO (q : Nominal) :=
  q.w.connected = true ∧ q.w.x = basic .o ∧ q.w.y = basic .a ∧
    (q.ending = .am ∨ q.ending = .shas) ∧ q.w.out = [aa]

-- coverage: 6.1.93 | exactAccusativeO | O with the onset of accusative am or śas has ā as its single substitute.
-- reading: 6.1.93 | exactAccusativeO | Kāśikā treats o by sound and restricts am to the nominal ending, excluding verbal am. | Actual sup identity, both contact sounds, connection and proposed joint replacement. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactAccusativeO : RuleExact "6.1.93" accO AccO := by
  let w : Window := ⟨basic .o,basic .a,true,[aa]⟩
  refine ⟨?_,⟨⟨w,.am,false⟩,by decide⟩,⟨⟨w,.other,false⟩,by decide⟩⟩
  intro q
  simp [accO,AccO,test_iff,and_assoc]

def eng (x : Letter) := x.base.any (decode .e 3).contains
def Eng (x : Letter) := x.base = some .e ∨ x.base = some .o

private theorem eng_iff (x : Letter) : eng x = true ↔ Eng x := by
  have h : decode .e 3 = [Sound.e,.o] := by decide
  unfold eng Eng
  cases x.base <;> simp [h]

structure EngVerb where
  verb : Verbal
  identity : Head

def engRoot (q : EngVerb) :=
  let w := q.verb.w
  test w (avarna w.x && governs q.verb && eng w.y &&
    ![Head.go,.grow].contains q.identity) [[w.y]]

def EngRoot (q : EngVerb) :=
  let w := q.verb.w
  w.connected = true ∧ A w.x ∧ Governs q.verb ∧ Eng w.y ∧
    q.identity ≠ .go ∧ q.identity ≠ .grow ∧ w.out = [w.y]

-- coverage: 6.1.94 | exactEngRoot | An a-final preverb before e or o of the governed verb takes the right vowel except with iṇ and edh.
-- reading: 6.1.94 | exactEngRoot | Main Kāśikā analysis without carrying the separate denominative option from 92, respecting 89. | Preverb dependencies, actual dhātu entry and its onset, connected sounds and candidate span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactEngRoot : RuleExact "6.1.94" engRoot EngRoot := by
  let q : Verbal := ⟨⟨basic .a,basic .e,true,[basic .e]⟩,.simple 3,[3]⟩
  refine ⟨?_,⟨⟨q,.other⟩,by decide⟩,⟨⟨q,.go⟩,by decide⟩⟩
  intro q
  simp [engRoot,EngRoot,test_iff,avarna,A,eng_iff,governs_iff,← Bool.not_eq_true,and_assoc]

structure Context where
  w : Window
  padaEnd : Bool := false
  origin : LeftSource := .other
  right : Initial := .other
  tail : List Letter := []

def followingOm (q : Context) :=
  test q.w (avarna q.w.x && q.origin != .augmentAt &&
    match q.right with
    | .om => q.w.y.base == some Sound.o
    | .ang => ac q.w.y
    | .other => false) [[q.w.y]]

def FollowingOm (q : Context) :=
  q.w.connected = true ∧ A q.w.x ∧ q.origin ≠ .augmentAt ∧
   ((q.right = .om ∧ q.w.y.base = some .o) ∨ (q.right = .ang ∧ Ac q.w.y)) ∧
   q.w.out = [q.w.y]

-- coverage: 6.1.95 | exactOm | An a-vowel takes the right vowel with om or āṅ, including a current vowel representing āṅ, except after āṭ.
-- reading: 6.1.95 | exactOm | Kāśikā including the prior merger in oḍhā and the priority of 90. | Left origin, right lexical identity or constituent origin, current linked sounds and result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactOm : RuleExact "6.1.95" followingOm FollowingOm := by
  let q : Context := {w := ⟨aa,basic .o,true,[basic .o]⟩,padaEnd := true,right := .om}
  refine ⟨?_,⟨q,by decide⟩,⟨{q with origin := .augmentAt},by decide⟩⟩
  intro q
  cases h : q.right <;>
    simp [followingOm,FollowingOm,h,test_iff,avarna,A,(classes q.w.y).2.2,and_assoc]

def us (q : Context) :=
  test q.w (avarna q.w.x && !q.padaEnd && q.origin != .augmentAt &&
    q.w.y == basic .u && q.tail.head? == some (basic .s)) [[q.w.y]]

def Us (q : Context) :=
  q.w.connected = true ∧ A q.w.x ∧ q.padaEnd = false ∧ q.origin ≠ .augmentAt ∧
    q.w.y = basic .u ∧ (∃ rest, q.tail = basic .s :: rest) ∧ q.w.out = [basic .u]

-- coverage: 6.1.96 | exactUs | A nonfinal a-vowel before us yields u in place of the two vowels, retaining the subsequent s outside the cut.
-- reading: 6.1.96 | exactUs | Kāśikā and Nyāsa literal us regardless of morphology, with 90 taking precedence for āṭ. | Pada status, left constituent source, actual vowel contact and following sounds. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactUs : RuleExact "6.1.96" us Us := by
  let q : Context := {w := ⟨aa,basic .u,true,[basic .u]⟩,tail := [basic .s]}
  refine ⟨?_,⟨q,by decide⟩,⟨{q with padaEnd := true},by decide⟩⟩
  intro q
  by_cases hy : q.w.y = basic .u <;> cases ht : q.tail <;>
    simp [us,Us,test_iff,avarna,A,hy,ht,and_assoc]

def internal (q : Context) :=
  test q.w (!q.padaEnd && q.w.x == basic .a &&
    [basic .a,basic .e,basic .o].contains q.w.y) [[q.w.y]]

def Internal (q : Context) :=
  q.w.connected = true ∧ q.padaEnd = false ∧ q.w.x = basic .a ∧
    (q.w.y = basic .a ∨ q.w.y = basic .e ∨ q.w.y = basic .o) ∧ q.w.out = [q.w.y]

-- coverage: 6.1.97 | exactInternal | Only internal short a takes the shape of the following guṇa vowel a, e or o.
-- reading: 6.1.97 | exactInternal | Kāśikā pararūpa before the more specific first-two-case prescription of 102. | Actual phonemes with quantities, pada status and saṃhitā. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactInternal : RuleExact "6.1.97" internal Internal := by
  let q : Context := {w := ⟨basic .a,basic .a,true,[basic .a]⟩}
  refine ⟨?_,⟨q,by decide⟩,⟨{q with w := {q.w with x := aa}},by decide⟩⟩
  intro q
  simp [internal,Internal,test_iff,and_assoc]


/-!
## Homogeneous vowels

At 101 we implement the sūtra's long substitute, including the
Kāśikā's interpretation of ṛ and ḷ as savarṇa. There is no long ḷ.
The additional statements authorizing a short liquid in certain
cases are separate vārttikas. This is the homogeneous operation,
before independent decisions for a particular affix, a special
preverb construction or protected hiatus.
-/

def longKey (x : Letter) : Option Letter :=
  match x.base with
  | some .a => some aa
  | some .i => some ii
  | some .u => some uu
  | some .«ṛ» | some .«ḷ» => some rr
  | _ => none

def Family (x : Letter) (z : Letter) :=
  (x.base = some .a ∧ z = aa) ∨ (x.base = some .i ∧ z = ii) ∨
  (x.base = some .u ∧ z = uu) ∨ ((x.base = some .«ṛ» ∨ x.base = some .«ḷ») ∧ z = rr)

private theorem key_iff (x z : Letter) :
    longKey x = some z ↔ Family x z := by
  unfold longKey Family
  cases x.base with
  | none => simp
  | some sym => cases sym <;> simp <;> exact eq_comm

def homogeneous (w : Window) :=
  test w (longKey w.x == longKey w.y) ((longKey w.x).toList.map fun z => [z])

def Homogeneous (w : Window) :=
  w.connected = true ∧ ∃ z, Family w.x z ∧ Family w.y z ∧ w.out = [z]

-- coverage: 6.1.101 | exactHomogeneous | A pair from one ak family contracts to that family's long vowel, with ṝ for the full ṛ and ḷ family.
-- reading: 6.1.101 | exactHomogeneous | Kāśikā long prescription with liquid sāvarṇya, separate from supplementary short-liquid options. | Surface vowel representatives and their quantities, saṃhitā and proposed span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactHomogeneous : RuleExact "6.1.101" homogeneous Homogeneous := by
  refine ⟨?_,⟨⟨basic .«ṛ»,basic .«ḷ»,true,[rr]⟩,by decide⟩,
    ⟨⟨basic .e,basic .e,true,[basic .e]⟩,by decide⟩⟩
  intro w
  simp only [homogeneous,Homogeneous,test_iff,← key_iff]
  cases longKey w.x <;> cases longKey w.y <;> simp
  exact fun _ _ => eq_comm

/-!
## Pūrvarūpa

For 107 and 108 the Kāśikā carries the Vedic option of 106. The
unchanged alternative withholds this particular contraction and leaves
the contact available to subsequent treatment. The surviving left
letter is exact, including its quantity. At 108 an original glide
and formation stage distinguish an actual saṃprasāraṇa contact from
a later external encounter or an ordinary ik.

In 109 we test the general pada-final rule before special protection
and Vedic recitation rules. At 110 the two endings are recognized
irrespective of a pada boundary. The final s is outside the window.
-/

def previous (w : Window) (g vedic : Bool) :=
  test w g (if vedic then [[w.x],w.same] else [[w.x]])

def Previous (w : Window) (v : Bool) :=
  w.out = [w.x] ∨ (v = true ∧ w.out = [w.x,w.y])

private theorem prev_iff (w : Window) (g v : Bool) :
    previous w g v = true ↔ w.connected = true ∧ g = true ∧ Previous w v := by
  cases v <;> simp [previous,test_iff,Previous,Window.same]

def Ak (x : Letter) :=
  x.base ∈ [some Sound.a,some .i,some .u,some .«ṛ»,some .«ḷ»]

private theorem ak_iff (x : Letter) : (longKey x).isSome = true ↔ Ak x := by
  unfold longKey Ak
  cases x.base with
  | none => decide
  | some sym => cases sym <;> decide

def accusative (q : Nominal) :=
  previous q.w ((longKey q.w.x).isSome && q.ending == .am && q.w.y == basic .a) q.vedic

def Accusative (q : Nominal) :=
  q.w.connected = true ∧ Ak q.w.x ∧ q.ending = .am ∧ q.w.y = basic .a ∧ Previous q.w q.vedic

-- coverage: 6.1.107 | exactAm | Before accusative am any ak vowel remains exactly itself in place of both, with nonapplication allowed in Vedic speech.
-- reading: 6.1.107 | exactAm | Kāśikā continues vā chandasi from 106, without converting the first vowel to a long counterpart. | Actual sup identity and vowel contact, register and local result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactAm : RuleExact "6.1.107" accusative Accusative := by
  let w : Window := ⟨ii,basic .a,true,[ii,basic .a]⟩
  refine ⟨?_,⟨⟨w,.am,true⟩,by decide⟩,⟨⟨w,.am,false⟩,by decide⟩⟩
  intro q
  simp [accusative,Accusative,prev_iff,ak_iff,and_assoc]

inductive Meeting where | atVocalization | later
  deriving DecidableEq

structure Samprasarana where
  w : Window
  former : Option Sound
  meeting : Meeting
  vedic : Bool

def wasGlide (q : Samprasarana) :=
  q.former.any fun x => (q.w.x.base.bind yan) == some [basic x]

def WasGlide (q : Samprasarana) :=
  (q.former = some .y ∧ q.w.x.base = some .i) ∨
  (q.former = some .v ∧ q.w.x.base = some .u) ∨
  (q.former = some .r ∧ q.w.x.base = some .«ṛ») ∨
  (q.former = some .l ∧ q.w.x.base = some .«ḷ»)

private theorem former_iff (q : Samprasarana) : wasGlide q = true ↔ WasGlide q := by
  unfold wasGlide WasGlide
  cases q.former with
  | none => simp
  | some sym =>
    cases q.w.x.base <;> simp [yan_ok,yanRows,basic,and_comm]

def vocalized (q : Samprasarana) :=
  previous q.w (wasGlide q && q.meeting == .atVocalization && ac q.w.y) q.vedic

def Vocalized (q : Samprasarana) :=
  q.w.connected = true ∧ WasGlide q ∧ q.meeting = .atVocalization ∧
    Ac q.w.y ∧ Previous q.w q.vedic

-- coverage: 6.1.108 | exactVocalized | A saṃprasāraṇa vowel absorbs the following vowel present at formation, with a Vedic option and exclusion of later contacts.
-- reading: 6.1.108 | exactVocalized | Kāśikā internal contact and vā chandasi. The source glide is checked against the current vowel family. | Former letter, current contact, stage when the neighbors met, saṃhitā and register. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactVocalized : RuleExact "6.1.108" vocalized Vocalized := by
  let w : Window := ⟨basic .i,basic .a,true,[basic .i]⟩
  refine ⟨?_,⟨⟨w,some .y,.atVocalization,false⟩,by decide⟩,
    ⟨⟨w,some .y,.later,false⟩,by decide⟩⟩
  intro q
  simp [vocalized,Vocalized,prev_iff,former_iff,(classes q.w.y).2.2,and_assoc]

def endEng (q : Context) :=
  previous q.w (eng q.w.x && q.padaEnd && q.w.y == basic .a) false

def EndEng (q : Context) :=
  q.w.connected = true ∧ Eng q.w.x ∧ q.padaEnd = true ∧ q.w.y = basic .a ∧ q.w.out = [q.w.x]

-- coverage: 6.1.109 | exactEndEng | Pada-final e or o immediately before short a has the first vowel as its joint substitute.
-- reading: 6.1.109 | exactEndEng | Kāśikā default exception to ay and av, before later special hiatus and recitation prescriptions. | Actual contact, finality of the first position, quantities and local output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactEndEng : RuleExact "6.1.109" endEng EndEng := by
  let q : Context := {w := ⟨basic .e,basic .a,true,[basic .e]⟩,padaEnd := true}
  refine ⟨?_,⟨q,by decide⟩,⟨{q with w := {q.w with y := aa}},by decide⟩⟩
  intro q
  simp [endEng,EndEng,prev_iff,Previous,eng_iff,and_assoc]

def obliqueEng (q : Nominal) :=
  previous q.w (eng q.w.x && q.w.y == basic .a && [Sup.ngasi,.ngas].contains q.ending) false

def ObliqueEng (q : Nominal) :=
  q.w.connected = true ∧ Eng q.w.x ∧ q.w.y = basic .a ∧
   (q.ending = .ngasi ∨ q.ending = .ngas) ∧ q.w.out = [q.w.x]

-- coverage: 6.1.110 | exactObliqueEng | E or o absorbs the short a of ṅasi or ṅas even without a pada boundary.
-- reading: 6.1.110 | exactObliqueEng | Kāśikā carries eṅ and short a but allows a non-pada-final first member. | Current case ending, both sound positions, saṃhitā and candidate result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactObliqueEng : RuleExact "6.1.110" obliqueEng ObliqueEng := by
  let w : Window := ⟨basic .o,basic .a,true,[basic .o]⟩
  refine ⟨?_,⟨⟨w,.ngasi,false⟩,by decide⟩,⟨⟨w,.jas,false⟩,by decide⟩⟩
  intro q
  simp [obliqueEng,ObliqueEng,prev_iff,Previous,eng_iff,and_assoc]


end Panini.Certified.Sandhi
