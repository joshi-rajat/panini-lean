import Panini.Table

/-!
# Local iṭ decisions in 7.2.42–61

The pinned text is [rows 3321–3340](https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt).
The readings below follow the Kāśikā on each corresponding sūtra. In particular
the repeated iṭ in 47 and 52 restores obligatory insertion, while vā continues
into 48. The restrictions on the sense and the identity of a homonym are input
to this analysis. An unqualified spelling selects the particular dhātu of
the commentary, excluding its homonyms unless explicitly distinguished here.

We assume an eligible ārdhadhātuka environment and a monosyllabic root in
its taught shape after stripping markers, before prefix sandhi, insertion
of suṭ, reduplication, grade changes or assimilation. We decide **presence**
of iṭ, abstracting from later lengthening. Only the named affix environments
are sampled. Pada is supplied for overt endings in the same word. No rule
generates the root, selects the affix, or licenses a pada here. The output
`none` means this fragment gives no answer, even where another rule would.
-/

namespace Panini.Batch.B167

inductive License where
  | optional | required | blocked
  deriving DecidableEq, Repr

/-- Possible suffix beginnings after deciding iṭ. The supplied material can
be just the first part of the affix, before later phonological changes. -/
def attach (d : Option License) (xs : List Sound) : List (List Sound) :=
  match d with
  | none => []
  | some .blocked => [xs]
  | some .required => [.i :: xs]
  | some .optional => [xs, .i :: xs]

theorem attach_sound (d : Option License) (xs ys : List Sound)
    (h : ys ∈ attach d xs) : ys = xs ∨ ys = .i :: xs := by
  cases d with
  | none => simp [attach] at h
  | some mode => cases mode <;> simp [attach] at h <;> simp [h]

theorem both_iff (d : Option License) (xs : List Sound) :
    xs ∈ attach d xs ∧ .i :: xs ∈ attach d xs ↔ d = some .optional := by
  have h : xs ≠ .i :: xs := by
    intro e
    have := congrArg List.length e
    simp at this
  cases d with
  | none => simp [attach]
  | some mode => cases mode <;> simp [attach, h, Ne.symm h]

/-- Vowel length matters in 42–43. Onsets and codas are lists of single
consonants from the shared table. Thus e.g. dh counts as one sound. -/
inductive Nucleus where
  | a | aa | i | ii | u | uu | shortR | longR | syllabicL | e | o | ai | au
  deriving DecidableEq, Repr

structure Shape where
  onset : List Sound
  nucleus : Nucleus
  coda : List Sound
  deriving DecidableEq, Repr

inductive ItMark where
  | shortU | longU | ng | ny | other
  deriving DecidableEq, Repr

inductive Sense where
  | ordinary | desire | motion | dwell | worship | confuse
  deriving DecidableEq, Repr

/-- Only the nearest preverb is relevant for 46–47. The class number
is needed only for selected homonyms. Markers ṅ and ñ are `ng` and `ny`. -/
structure Root where
  form : Shape
  mark : ItMark := .other
  gana : Nat := 0
  sense : Sense := .ordinary
  preverb : Option String := none
  deriving Repr

def plain (f : Shape) : Root := { form := f }

inductive Pada where
  | parasmai | atmane
  deriving DecidableEq, Repr

inductive TForm where
  | trc | tumun | tavya
  deriving DecidableEq, Repr

inductive KForm where
  | ktva | kta | ktavat
  deriving DecidableEq, Repr

inductive SForm where
  | san | sya
  deriving DecidableEq, Repr

/-- sic is kept apart from the other sampled s-initial affixes, so 57
cannot act there. The benedictive is the āśīr-liṅ. -/
inductive Site where
  | benedictive (p : Pada)
  | sic (p : Pada)
  | dental (t : TForm)
  | participleOrGerund (k : KForm)
  | sInitial (s : SForm) (p : Pada)
  | tas (p : Pada)
  | thal
  deriving DecidableEq, Repr

/-!
[7.2.42](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.42.htm)
and [7.2.43](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.43.htm).
The short-ṛ cluster restriction is evaluated in upadeśa. The outer preverb
does not contribute a sound to the onset. The two vṛ roots are separate.
-/
def initialCluster : List Sound → Bool
  | first :: second :: _ => decide (first ∈ decode .h 14 ∧ second ∈ decode .h 14)
  | _ => false

def middleOption (r : Root) : Option License :=
  if r.form.coda = [] ∧
     (r.form.nucleus = .longR ∨
      (r.form.nucleus = .shortR ∧
        (initialCluster r.form.onset = true ∨
         (r.form.onset = [.v] ∧ r.mark ∈ [.ng, .ny])))) then
    some .optional
  else none

/-!
T-initial derivatives, with the eight-member radh group in the order of
the Laghu-siddhānta-kaumudī, and iṣu in the sense 'desire' as in the Kāśikā.
[44](https://sanskritvidya.com/panini/7/2/44),
[45](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.45.htm),
[46](https://sanskritvidya.com/panini/7/2/46),
[47](https://sanskritvidya.com/panini/7/2/47),
[48](https://avg-sanskrit.org/sutras/7-2-48.html).
-/
def radhGroup : List Shape :=
  [⟨[.r], .a, [.dh]⟩, ⟨[.n], .a, [.«ś»]⟩, ⟨[.t], .shortR, [.p]⟩,
   ⟨[.d], .shortR, [.p]⟩, ⟨[.d, .r], .u, [.h]⟩, ⟨[.m], .u, [.h]⟩,
   ⟨[.s, .n], .u, [.h]⟩, ⟨[.s, .n], .i, [.h]⟩]

def svr : Shape := ⟨[.s, .v], .shortR, []⟩
def dhu : Shape := ⟨[.dh], .uu, []⟩
def kus : Shape := ⟨[.k], .u, [.«ṣ»]⟩
def isRoot : Shape := ⟨[], .i, [.«ṣ»]⟩
def lubh : Shape := ⟨[.l], .u, [.bh]⟩

def dentalDecision (r : Root) : Option License :=
  if r.mark = .longU ∨ r.form = svr ∨
     (r.form = ⟨[.s], .uu, []⟩ ∧ r.gana ∈ [2, 4]) ∨
     (r.form = dhu ∧ r.mark = .ny) ∨ r.form ∈ radhGroup ∨
     (r.form = kus ∧ r.preverb = some "nir") ∨
     (r.form = isRoot ∧ r.sense = .desire) ∨
     r.form ∈ [⟨[.s], .a, [.h]⟩, lubh, ⟨[.r], .u, [.«ṣ»]⟩, ⟨[.r], .i, [.«ṣ»]⟩] then
    some .optional
  else if r.form = isRoot ∧ r.sense = .motion then some .required
  else none

/-!
The K forms include both niṣṭhā affixes. 47 and 50–55 take precedence over
the ordinary optional sources for ktvā. For non-worship añc and ordinary
lubh the niṣṭhā prohibition uses 7.2.15 as explained at 53–54.
[50](https://sanskritvidya.com/panini/7/2/50),
[51](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.51.htm),
[52](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.52.htm),
[53](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.53.htm),
[54](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.54.htm),
[55](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.55.htm),
[56](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.56.htm).
-/
def klis : Shape := ⟨[.k, .l], .i, [.«ś»]⟩
def pu : Shape := ⟨[.p], .uu, []⟩
def vas : Shape := ⟨[.v], .a, [.s]⟩
def ksudh : Shape := ⟨[.k, .«ṣ»], .u, [.dh]⟩
def anc : Shape := ⟨[], .a, [.«ñ», .c]⟩
def vrasc : Shape := ⟨[.v, .r], .a, [.«ś», .c]⟩

def kDecision (r : Root) (k : KForm) : Option License :=
  if r.form = kus ∧ r.preverb = some "nir" ∧ k ≠ .ktva then some .required
  else if r.form = klis ∨ (r.form = pu ∧ r.mark = .ng) then some .optional
  else if (r.form = vas ∧ r.sense = .dwell) ∨ r.form = ksudh ∨
      (r.form = anc ∧ r.sense = .worship) ∨
      (r.form = lubh ∧ r.sense = .confuse) then some .required
  else if k = .ktva then
    if (r.form = ⟨[.j], .longR, []⟩ ∧ r.gana = 9) ∨ r.form = vrasc then some .required
    else if r.mark = .shortU ∨ r.form = lubh then some .optional
    else none
  else if r.form = anc ∨ r.form = lubh then some .blocked
  else none

/-!
The san branch samples iv-final roots and the named monosyllables of
[49](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.49.htm).
For the remaining s environments only san and sya are considered.
[57](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.57.htm),
[58](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.58.htm),
[59](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.59.htm),
[60](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.60.htm).
-/
def sanOption (r : Root) : Prop :=
  (r.form.nucleus = .i ∧ r.form.coda = [.v]) ∨
  r.form ∈ [⟨[], .shortR, [.dh]⟩, ⟨[.bh, .r], .a, [.s, .j]⟩,
    ⟨[.d], .a, [.m, .bh]⟩, ⟨[.«ś», .r], .i, []⟩, svr, ⟨[.y], .u, []⟩,
    ⟨[.s], .a, [.n]⟩] ∨
  (r.form = ⟨[.bh], .shortR, []⟩ ∧ r.gana = 1)

instance (r : Root) : Decidable (sanOption r) := by unfold sanOption; infer_instance

def five : List Shape :=
  [⟨[.k], .shortR, [.t]⟩, ⟨[.c], .shortR, [.t]⟩,
   ⟨[.ch], .shortR, [.d]⟩, ⟨[.t], .shortR, [.d]⟩, ⟨[.n], .shortR, [.t]⟩]

def gam : Shape := ⟨[.g], .a, [.m]⟩
def syand : Shape := ⟨[.s, .y], .a, [.n, .d]⟩
def klp : Shape := ⟨[.k], .syllabicL, [.p]⟩
def four : List Shape :=
  [⟨[.v], .shortR, [.t]⟩, ⟨[.v], .shortR, [.dh]⟩, ⟨[.«ś»], .shortR, [.dh]⟩, syand]

def sDecision (r : Root) (s : SForm) (p : Pada) : Option License :=
  if r.form ∈ five ∨ (s = .san ∧ sanOption r) then some .optional
  else if p = .parasmai then
    if r.form = gam then some .required
    else if r.form ∈ four ∨ r.form = klp then some .blocked
    else none
  else none

/-!
[61](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.61.htm)
compares an actual invariably aniṭ tās environment. The small comparison
lexicon comes from its Kāśikā examples and gam at 58. An unavailable or
variable tās does not qualify. Only the 61 inference is made at thal,
without subsequent rules 62 ff. or the alternative school analyses.
-/
def tasDecision (r : Root) (p : Pada) : Option License :=
  if p = .parasmai then
    if r.form = klp ∨ r.form ∈ [gam, ⟨[.y], .aa, []⟩, ⟨[.c], .i, []⟩,
      ⟨[.n], .ii, []⟩, ⟨[.h], .u, []⟩, ⟨[.bh], .i, [.d]⟩] then some .blocked
    else if r.form = dhu ∧ r.mark = .ny then some .optional
    else none
  else none

def choose (r : Root) : Site → Option License
  | .benedictive .atmane | .sic .atmane => middleOption r
  | .benedictive .parasmai | .sic .parasmai => none
  | .dental _ => dentalDecision r
  | .participleOrGerund k => kDecision r k
  | .sInitial s p => sDecision r s p
  | .tas p => tasDecision r p
  | .thal =>
    if r.form.coda = [] ∧ tasDecision r .parasmai = some .blocked then some .blocked
    else none

/-! ### Coverage and boundary checks -/

-- coverage: 7.2.42 | longRAndVr | Middle benedictive and sic after final ṝ or the two marked vṛ roots
theorem longRAndVr (onset : List Sound) :
    let r := plain ⟨onset, .longR, []⟩
    choose r (.benedictive .atmane) = some .optional ∧
    choose r (.sic .atmane) = some .optional ∧
    choose r (.sic .parasmai) = none ∧
    choose { form := ⟨[.v], .shortR, []⟩, mark := .ng } (.sic .atmane) = some .optional ∧
    choose { form := ⟨[.v], .shortR, []⟩, mark := .ny } (.benedictive .atmane) =
      some .optional := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 7.2.43 | shortRCluster | Short ṛ after an original consonant cluster in middle liṅ and sic
theorem shortRCluster (first second : Sound) (rest : List Sound) (pv : Option String)
    (hf : first ∈ decode .h 14) (hs : second ∈ decode .h 14) :
    let r : Root := { form := ⟨first :: second :: rest, .shortR, []⟩, preverb := pv }
    choose r (.benedictive .atmane) = some .optional ∧
    choose r (.sic .atmane) = some .optional ∧
    choose { form := ⟨[.k], .shortR, []⟩, preverb := pv } (.sic .atmane) = none := by
  simp [choose, middleOption, initialCluster, hf, hs]

theorem clusterControls :
    choose (plain ⟨[.s, .m], .shortR, []⟩) (.sic .atmane) = some .optional ∧
    choose (plain ⟨[.dh], .shortR, []⟩) (.sic .atmane) = none ∧
    choose (plain ⟨[.s, .m], .shortR, [.t]⟩) (.sic .atmane) = none ∧
    initialCluster [.a, .m] = false := by decide

-- coverage: 7.2.44 | longUMarker | Long ū marker in tṛc, tumun and tavya, with homonym controls
theorem longUMarker (f : Shape) (t : TForm) :
    choose { form := f, mark := .longU } (.dental t) = some .optional ∧
    choose { form := dhu, mark := .ny } (.dental t) = some .optional ∧
    choose (plain dhu) (.dental t) = none ∧
    choose { form := ⟨[.s], .uu, []⟩, gana := 2 } (.dental t) = some .optional ∧
    choose { form := ⟨[.s], .uu, []⟩, gana := 4 } (.dental t) = some .optional ∧
    choose { form := ⟨[.s], .uu, []⟩, gana := 6 } (.dental t) = none ∧
    choose (plain svr) (.dental t) = some .optional := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 7.2.45 | radhAlternatives | Both affix beginnings for each of the eight radh roots before the sampled t derivatives
theorem radhAlternatives (r : Root) (h : r.form ∈ radhGroup) (t : TForm) (xs : List Sound) :
    let d := choose r (.dental t)
    xs ∈ attach d xs ∧ .i :: xs ∈ attach d xs := by
  apply (both_iff _ _).mpr
  change dentalDecision r = some .optional
  simp [dentalDecision, h]

def nirKus : Root := { form := kus, preverb := some "nir" }

-- coverage: 7.2.46 | nirRestriction | nir conditions the kuṣ option before the sampled t derivatives
theorem nirRestriction (t : TForm) (pv : Option String) :
    choose { form := kus, preverb := pv } (.dental t) = some .optional ↔
      pv = some "nir" := by
  by_cases h : pv = some "nir"
  · subst pv
    exact iff_of_true rfl rfl
  · have hn : choose { form := kus, preverb := pv } (.dental t) = none := by
      change dentalDecision _ = none
      unfold dentalDecision
      simp only [h, and_false, false_or]
      rfl
    simp [hn, h]

-- coverage: 7.2.47 | nisthaOverrides | Both niṣṭhā affixes require iṭ after nir-kuṣ in contrast to tumun
theorem nisthaOverrides :
    attach (choose nirKus (.participleOrGerund .kta)) [.t, .a] = [[.i, .t, .a]] ∧
    choose nirKus (.participleOrGerund .ktavat) = some .required ∧
    attach (choose nirKus (.dental .tumun)) [.t, .u, .m] =
      [[.t, .u, .m], [.i, .t, .u, .m]] := by decide

-- coverage: 7.2.48 | isDesire | t derivatives of iṣ in desire versus movement and the four other named roots
theorem isDesire (t : TForm) :
    choose { form := isRoot, sense := .desire } (.dental t) = some .optional ∧
    choose { form := isRoot, sense := .motion } (.dental t) = some .required ∧
    choose { form := isRoot, sense := .desire } (.sInitial .sya .parasmai) = none ∧
    choose (plain ⟨[.s], .a, [.h]⟩) (.dental t) = some .optional ∧
    choose (plain lubh) (.dental t) = some .optional ∧
    choose (plain ⟨[.r], .u, [.«ṣ»]⟩) (.dental t) = some .optional ∧
    choose (plain ⟨[.r], .i, [.«ṣ»]⟩) (.dental t) = some .optional := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 7.2.49 | ivSan | Monosyllabic iv-final roots before san, and a śri contrast with sya
theorem ivSan (onset : List Sound) (p : Pada) :
    choose (plain ⟨onset, .i, [.v]⟩) (.sInitial .san p) = some .optional ∧
    choose (plain ⟨[.«ś», .r], .i, []⟩) (.sInitial .san p) = some .optional ∧
    choose (plain ⟨[.«ś», .r], .i, []⟩) (.sInitial .sya p) = none := by
  constructor
  · change sDecision _ .san p = _
    simp [sDecision, sanOption, plain]
  · cases p <;> decide

-- coverage: 7.2.50 | klisOptions | ktvā, kta and ktavat after both unmarked and ū-marked kliś
theorem klisOptions (k : KForm) (mark : ItMark) :
    choose { form := klis, mark := mark } (.participleOrGerund k) = some .optional := by
  rfl

-- coverage: 7.2.51 | puDiscrimination | Optional iṭ in the three K environments for pūṅ, excluding pūñ
theorem puDiscrimination (k : KForm) :
    choose { form := pu, mark := .ng } (.participleOrGerund k) = some .optional ∧
    choose { form := pu, mark := .ny } (.participleOrGerund k) = none := by
  cases k <;> decide

-- coverage: 7.2.52 | obligatoryK | Required insertion for vas in the sense of dwelling and for kṣudh
theorem obligatoryK (k : KForm) (xs : List Sound) :
    attach (choose { form := vas, sense := .dwell } (.participleOrGerund k)) xs = [.i :: xs] ∧
    attach (choose (plain ksudh) (.participleOrGerund k)) xs = [.i :: xs] := by
  exact ⟨rfl, rfl⟩

def ancRoot (s : Sense) : Root := { form := anc, mark := .shortU, sense := s }

-- coverage: 7.2.53 | ancWorship | Worship overrides the ordinary u-marked ktvā option and niṣṭhā prohibition
theorem ancWorship (k : KForm) :
    choose (ancRoot .worship) (.participleOrGerund k) = some .required ∧
    choose (ancRoot .ordinary) (.participleOrGerund k) =
      some (if k = .ktva then .optional else .blocked) := by
  cases k <;> decide

-- coverage: 7.2.54 | lubhConfusion | In the vimohana sense lubh requires iṭ in ktvā and niṣṭhā only within the comparison
theorem lubhConfusion (k : KForm) :
    let r : Root := { form := lubh, sense := .confuse }
    choose r (.participleOrGerund k) = some .required ∧
    choose r (.dental .trc) = some .optional ∧
    choose (plain lubh) (.participleOrGerund k) =
      some (if k = .ktva then .optional else .blocked) := by
  cases k <;> decide

-- coverage: 7.2.55 | gerundRestriction | ktvā after ninth-class jṝ and u-marked vraśc, without extending 55 to niṣṭhā
theorem gerundRestriction (k : KForm) :
    let jr : Root := { form := ⟨[.j], .longR, []⟩, gana := 9 }
    let vr : Root := { form := vrasc, mark := .shortU }
    (choose jr (.participleOrGerund k) = some .required ↔ k = .ktva) ∧
    (choose vr (.participleOrGerund k) = some .required ↔ k = .ktva) := by
  cases k <;> decide

-- coverage: 7.2.56 | uGerund | Short u marker gives both ktvā paths for śam, tam and dam
theorem uGerund (initial : Sound) (h : initial ∈ [.«ś», .t, .d]) (xs : List Sound) :
    let r : Root := { form := ⟨[initial], .a, [.m]⟩, mark := .shortU }
    attach (choose r (.participleOrGerund .ktva)) xs = [xs, .i :: xs] ∧
    choose r (.participleOrGerund .kta) = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

-- coverage: 7.2.57 | nonSic | Both sya and san after kṛt, cṛt, chṛd, tṛd and nṛt, with a sic control
theorem nonSic (r : Root) (h : r.form ∈ five) (s : SForm) (p : Pada) :
    choose r (.sInitial s p) = some .optional ∧ choose r (.sic p) = none := by
  refine ⟨by simp [choose, sDecision, h], ?_⟩
  cases p with
  | parasmai => rfl
  | atmane =>
    simp only [five, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with eq | eq | eq | eq | eq <;> simp [choose, middleOption, eq]

-- coverage: 7.2.58 | gamParasmai | Obligatory iṭ after gam in parasmaipada sya and san contrasted with tās
theorem gamParasmai (s : SForm) (p : Pada) :
    (choose (plain gam) (.sInitial s p) = some .required ↔ p = .parasmai) ∧
    choose (plain gam) (.tas .parasmai) = some .blocked := by
  cases s <;> cases p <;> decide

-- coverage: 7.2.59 | fourBlocked | The four vṛt roots prohibit iṭ in parasmaipada sya and san, including ū-marked syand
theorem fourBlocked (s : SForm) (p : Pada) :
    let r : Root := { form := syand, mark := .longU }
    (choose r (.sInitial s p) = some .blocked ↔ p = .parasmai) ∧
    choose r (.dental .trc) = some .optional ∧
    choose (plain ⟨[.v], .shortR, [.t]⟩) (.sInitial s .parasmai) = some .blocked ∧
    choose (plain ⟨[.v], .shortR, [.dh]⟩) (.sInitial s .parasmai) = some .blocked ∧
    choose (plain ⟨[.«ś»], .shortR, [.dh]⟩) (.sInitial s .parasmai) = some .blocked := by
  cases s <;> cases p <;> decide

-- coverage: 7.2.60 | klpExtension | Parasmaipada prohibition after kḷp includes tās as well as sya and san
theorem klpExtension (s : SForm) (p : Pada) :
    let r : Root := { form := klp, mark := .longU }
    (choose r (.sInitial s p) = some .blocked ↔ p = .parasmai) ∧
    (choose r (.tas p) = some .blocked ↔ p = .parasmai) := by
  cases s <;> cases p <;> decide

-- coverage: 7.2.61 | thalComparison | Vowel-final root and a positive comparison with invariably aniṭ tās are both necessary for the local prohibition
theorem thalComparison (r : Root) :
    choose r .thal = some .blocked ↔
      r.form.coda = [] ∧ choose r (.tas .parasmai) = some .blocked := by
  simp [choose]

theorem thalControls :
    choose (plain ⟨[.y], .aa, []⟩) .thal = some .blocked ∧
    choose (plain ⟨[.n], .ii, []⟩) .thal = some .blocked ∧
    choose (plain ⟨[.bh], .i, [.d]⟩) .thal = none ∧
    choose { form := dhu, mark := .ny } .thal = none ∧
    choose (plain ⟨[.l], .uu, []⟩) .thal = none := by decide

end Panini.Batch.B167
