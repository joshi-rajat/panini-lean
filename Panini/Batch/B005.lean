import Panini.Table

/-!
# Local kit attribution in Aṣṭādhyāyī 1.2.6–25

Inputs are analysed **monosyllabic** roots with consonantal onset and coda,
before reduplication, nasal deletion, samprasāraṇa or grade substitution.
The two consonant lists are supplied by the caller. The vowel inventory is
deliberately small. Each spelling in a lexical list denotes the named root
only, excluding homonyms. In particular dā and dhā below are ghu, vid is
'know', vas is 'dwell', and pū is pūṅ. We do not generate the environment,
choose a pada, license iṭ or decide which combinations occur. The outputs
describe only the marker effects in this window, with the liṭ default from
1.2.5. Other options such as 1.2.26 and additional vārttikas are outside it.

Text and inherited terms follow the pinned data, rows 81–100.
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
The sections cite the Kāśikā and S. C. Vasu's commentary for the readings used.
-/

namespace Panini.Batch.B005

inductive Vowel where
  | a | «ā» | i | «ī» | u | «ū» | «ṛ»
  deriving DecidableEq, Repr

def Vowel.base : Vowel → Sound
  | .a | .«ā» => .a
  | .i | .«ī» => .i
  | .u | .«ū» => .u
  | .«ṛ» => .«ṛ»

structure Root where
  onset : List Sound
  vowel : Vowel
  coda : List Sound
  deriving DecidableEq, Repr

inductive Status where
  | kit | akit | either
  deriving DecidableEq, Repr

/-- Enumerate effective k-markings, putting the unmarked spelling second. -/
def Status.paths : Status → List Bool
  | .kit => [true]
  | .akit => [false]
  | .either => [true, false]

theorem optional_iff (k : Status) :
    k = .either ↔ true ∈ k.paths ∧ false ∈ k.paths := by cases k <;> decide

/-!
The Kāśikā distinguishes the final cluster in indh and the pit ending
for bhū. The direct liṭ of indh here is the Vedic example.
https://sanskritvidya.com/panini/1/2/6
-/

def indh : Root := ⟨[], .i, [.n, .dh]⟩
def bhu : Root := ⟨[.bh], .«ū», []⟩

def lit (r : Root) (pit : Bool) : Status :=
  if (pit = false ∧ r.coda.length < 2) ∨ r ∈ [indh, bhu] then .kit else .akit

-- coverage: 1.2.6 | exceptionalPerfect | Direct liṭ after indh and bhū outside the two conditions of 1.2.5
theorem exceptionalPerfect (r : Root) (pit : Bool)
    (h : pit = true ∨ 2 ≤ r.coda.length) :
    lit r pit = .kit ↔ r = indh ∨ r = bhu := by
  have excluded : ¬ (pit = false ∧ r.coda.length < 2) := by
    rintro ⟨hp, hc⟩
    rcases h with h | h
    · simp [hp] at h
    · exact Nat.not_lt_of_ge h hc
  simp [lit, excluded]
  by_cases hi : r = indh <;> simp [hi]

theorem perfectWitnesses :
    lit indh false = .kit ∧ lit bhu true = .kit ∧
    lit ⟨[.k], .«ṛ», []⟩ true = .akit ∧ lit ⟨[.k], .«ṛ», []⟩ false = .kit := by decide

/-!
For ktvā the named lists in 1.2.7–8 have priority over the general loss
in 1.2.18. The second list also licenses san without the jhaL condition.
For 1.2.10 the Kāśikā takes haL collectively, allowing a consonant cluster.
https://sanskritvidya.com/panini/1/2/7
https://sanskritvidya.com/panini/1/2/8
https://sanskritvidya.com/panini/1/2/9
https://sanskritvidya.com/panini/1/2/10
-/

/-- mṛḍ, mṛd, gudh, kuṣ, kliś, vad, vas. -/
def mrdGroup : List Root :=
  [⟨[.m], .«ṛ», [.«ḍ»]⟩, ⟨[.m], .«ṛ», [.d]⟩, ⟨[.g], .u, [.dh]⟩,
   ⟨[.k], .u, [.«ṣ»]⟩, ⟨[.k, .l], .i, [.«ś»]⟩,
   ⟨[.v], .a, [.d]⟩, ⟨[.v], .a, [.s]⟩]

/-- rud, vid, muṣ, grah, svap, pracch. -/
def rudGroup : List Root :=
  [⟨[.r], .u, [.d]⟩, ⟨[.v], .i, [.d]⟩, ⟨[.m], .u, [.«ṣ»]⟩,
   ⟨[.g, .r], .a, [.h]⟩, ⟨[.s, .v], .a, [.p]⟩, ⟨[.p, .r], .a, [.c, .ch]⟩]

/-- The supplied initial belongs to the suffix including any augment. -/
def san (r : Root) (initial : Sound) : Status :=
  if r ∈ rudGroup ∨ (r.vowel.base ∈ decode .i 2 ∧ initial ∈ decode .jh 14)
  then .kit else .akit

-- coverage: 1.2.9 | sanVowel | Open monosyllables require an iK vowel and a jhaL onset of san
theorem sanVowel (o : List Sound) (v : Vowel) (x : Sound) :
    san ⟨o, v, []⟩ x = .kit ↔ v.base ∈ decode .i 2 ∧ x ∈ decode .jh 14 := by
  simp [san, rudGroup]

-- coverage: 1.2.10 | sanClosed | Nonempty consonantal codas, including clusters, with the lexical exception from 1.2.8
theorem sanClosed (o : List Sound) (v : Vowel) (cons x : Sound) (cs : List Sound) :
    san ⟨o, v, cons :: cs⟩ x = .kit ↔ ⟨o, v, cons :: cs⟩ ∈ rudGroup ∨
      ((v = .i ∨ v = .«ī» ∨ v = .u ∨ v = .«ū» ∨ v = .«ṛ») ∧ x ∈ decode .jh 14) := by
  have hv : v.base ∈ decode .i 2 ↔ v = .i ∨ v = .«ī» ∨ v = .u ∨ v = .«ū» ∨ v = .«ṛ» := by
    cases v <;> decide
  simp only [san, hv]
  split <;> simp_all

theorem sanControls :
    san ⟨[.c], .i, []⟩ .s = .kit ∧ san ⟨[.p], .«ā», []⟩ .s = .akit ∧
    san ⟨[.bh], .i, [.d]⟩ .s = .kit ∧ san ⟨[.y], .a, [.j]⟩ .s = .akit ∧
    san ⟨[.v], .«ṛ», [.t]⟩ .i = .akit ∧ san ⟨[.r], .u, [.d]⟩ .i = .kit := by decide

/-!
In 1.2.11–13 the liṅ use represented is the benedictive. The middle
condition constrains liṅ itself or the ending after sic. The jhaL
condition drops out at 1.2.14, where liṅ also ceases to be inherited.
For 1.2.16 we follow the explanation and marriage examples under Vasu's
gloss. The ā → i action in 1.2.17 is confined to sthā, dā and dhā.
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.11/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.12/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.13/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.14/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.15/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.16/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.17/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.20/
-/

inductive Form where
  | ling | sic
  deriving DecidableEq, Repr

inductive YamSense where
  | disclose | marry | other
  deriving DecidableEq, Repr

def gam : Root := ⟨[.g], .a, [.m]⟩
def han : Root := ⟨[.h], .a, [.n]⟩
def yam : Root := ⟨[.y], .a, [.m]⟩
def sthaGroup : List Root := [⟨[.s, .th], .«ā», []⟩, ⟨[.d], .«ā», []⟩, ⟨[.dh], .«ā», []⟩]

def finite (r : Root) (f : Form) (middle : Bool) (initial : Sound) (sense : YamSense) :
    Root × Status :=
  if !middle then (r, .akit)
  else if (r.coda ≠ [] ∧ r.vowel.base ∈ decode .i 2) ∨
          (r.coda = [] ∧ r.vowel = .«ṛ») then
    (r, if initial ∈ decode .jh 14 then .kit else .akit)
  else if r = gam then (r, if initial ∈ decode .jh 14 then .either else .akit)
  else if f = .ling then (r, .akit)
  else if r = han then (r, .kit)
  else if r = yam then
    (r, match sense with
        | .disclose => .kit
        | .marry => .either
        | .other => .akit)
  else if r ∈ sthaGroup then ({ r with vowel := .i }, .kit)
  else (r, .akit)

-- coverage: 1.2.11 | finiteClosed | An iK nucleus with consonantal coda in liṅ or sic requires both middle and jhaL
theorem finiteClosed (o : List Sound) (v : Vowel) (cons : Sound) (cs : List Sound)
    (hv : v.base ∈ decode .i 2) (f : Form) (middle : Bool) (x : Sound) (s : YamSense) :
    finite ⟨o, v, cons :: cs⟩ f middle x s =
      (⟨o, v, cons :: cs⟩, if middle = true ∧ x ∈ decode .jh 14 then .kit else .akit) := by
  cases middle <;> simp [finite, hv]

-- coverage: 1.2.12 | finiteR | Final short ṛ passes the same two guards without a consonantal coda
theorem finiteR (o : List Sound) (f : Form) (middle : Bool) (x : Sound) (s : YamSense) :
    finite ⟨o, .«ṛ», []⟩ f middle x s =
      (⟨o, .«ṛ», []⟩, if middle = true ∧ x ∈ decode .jh 14 then .kit else .akit) := by
  cases middle <;> simp [finite]

-- coverage: 1.2.13 | gamOptions | Exactly two markings for gam precisely with middle and jhaL in the two forms
theorem gamOptions (f : Form) (middle : Bool) (x : Sound) (s : YamSense) :
    (finite gam f middle x s).2 = .either ↔ middle = true ∧ x ∈ decode .jh 14 := by
  cases middle <;> simp [finite, gam, Vowel.base, decode_iK]

-- coverage: 1.2.14 | hanOnlySic | Restriction to sic in the middle after han
theorem hanOnlySic (f : Form) (middle : Bool) (x : Sound) (s : YamSense) :
    (finite han f middle x s).2 = .kit ↔ f = .sic ∧ middle = true := by
  cases f <;> cases middle <;> simp [finite, han, gam, Vowel.base, decode_iK]

-- coverage: 1.2.15 | yamDisclosure | Sic after yam in the disclosure sense contrasted with other non-marital uses
theorem yamDisclosure (x : Sound) :
    finite yam .sic true x .disclose = (yam, .kit) ∧
    finite yam .sic true x .other = (yam, .akit) ∧
    finite yam .ling true x .disclose = (yam, .akit) := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 1.2.16 | yamMarriage | The marriage sense alone gives two markings for middle sic after yam
theorem yamMarriage (f : Form) (middle : Bool) (x : Sound) (s : YamSense) :
    (finite yam f middle x s).2.paths = [true, false] ↔
      f = .sic ∧ middle = true ∧ s = .marry := by
  cases f <;> cases middle <;> cases s <;> simp [finite, yam, gam, han, Vowel.base,
    decode_iK, Status.paths]

-- coverage: 1.2.17 | sthaAndGhu | Middle sic both marks the suffix and replaces ā in sthā and the ghu roots dā and dhā
theorem sthaAndGhu (r : Root) (hr : r ∈ sthaGroup) (x : Sound) (s : YamSense) :
    finite r .sic true x s = ({ r with vowel := .i }, .kit) ∧
    finite r .ling true x s = (r, .akit) ∧ finite r .sic false x s = (r, .akit) := by
  simp only [sthaGroup, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem finiteControls :
    finite ⟨[.c], .i, []⟩ .sic true .s .other = (⟨[.c], .i, []⟩, .akit) ∧
    (finite ⟨[.v], .«ṛ», [.t]⟩ .ling true .i .other).2 = .akit ∧
    (finite ⟨[.bh], .i, [.d]⟩ .ling true .s .other).2 = .kit ∧
    (finite gam .sic true .s .other).2.paths = [true, false] := by decide

/-- On a closed iK root, middle liṅ and sic agree with san except when
the lexical licence for san survives a non-jhaL initial. -/
theorem sharedClosed (o : List Sound) (v : Vowel) (cons : Sound) (cs : List Sound)
    (hv : v.base ∈ decode .i 2) (f : Form) (x : Sound) (s : YamSense) :
    (finite ⟨o, v, cons :: cs⟩ f true x s).2 = san ⟨o, v, cons :: cs⟩ x ↔
      x ∈ decode .jh 14 ∨ ⟨o, v, cons :: cs⟩ ∉ rudGroup := by
  rw [finiteClosed _ _ _ _ hv]
  by_cases hx : x ∈ decode .jh 14 <;> simp [san, hv, hx]
  split <;> simp_all

/-- Exhaust the two sources of optionality across 1.2.11–17, even
when the same semantic tag is supplied to a root other than yam. -/
theorem finiteOptional (r : Root) (f : Form) (middle : Bool) (x : Sound) (s : YamSense) :
    (finite r f middle x s).2 = .either ↔
      (r = gam ∧ middle = true ∧ x ∈ decode .jh 14) ∨
      (r = yam ∧ f = .sic ∧ middle = true ∧ s = .marry) := by
  by_cases hg : r = gam
  · subst r
    have ne : gam ≠ yam := by decide
    simp [gamOptions, ne]
  by_cases hy : r = yam
  · subst r
    have both (k : Status) : k = .either ↔ k.paths = [true, false] := by
      cases k <;> decide
    rw [both, yamMarriage]
    simp [hg]
  simp only [hg, hy, false_and, or_false, iff_false]
  unfold finite
  simp only [hg, hy, if_false]
  repeat' split
  all_goals simp

/-- This computation changes the root exactly in the 1.2.17 branch. -/
theorem finiteChangesRoot (r : Root) (f : Form) (middle : Bool) (x : Sound) (s : YamSense) :
    (finite r f middle x s).1 ≠ r ↔ f = .sic ∧ middle = true ∧ r ∈ sthaGroup := by
  by_cases hr : r ∈ sthaGroup
  · have long : ∀ t ∈ sthaGroup, t.vowel = .«ā» := by decide
    have changed : {r with vowel := .i} ≠ r := by
      intro he
      have wrong : Vowel.i = .«ā» := (congrArg Root.vowel he).trans (long r hr)
      contradiction
    have active (form : Form) : finite r form false x s = (r, .akit) := rfl
    obtain ⟨hsic, hling, _⟩ := sthaAndGhu r hr x s
    cases f <;> cases middle <;> simp [active, hling, hsic, hr, changed]
  · have same : (finite r f middle x s).1 = r := by
      unfold finite
      simp only [hr, if_false]
      repeat' first | rfl | split
    simp [same, hr]

/-!
### Ktvā with and without iṭ

1.2.18 is a default. In 1.2.23 we use the underlying n in gunph
as in Nyāsa, before assimilation. The next rule takes the root ṛt
itself. The option attributed to Kāśyapa in 1.2.25 continues vā
from 1.2.23. For mṛṣ see the Nyāsa under 1.2.25.

https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.18/
https://sanskritvidya.com/panini/1/2/23
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.24/
https://sanskritvidya.com/panini/1/2/25
-/

def nasalTail (cs : List Sound) : Bool :=
  match cs.reverse with
  | .th :: .n :: _ | .ph :: .n :: _ => true
  | _ => false

theorem nasalTail_iff (cs : List Sound) :
    nasalTail cs = true ↔
      ∃ left last, cs = left ++ [.n, last] ∧ (last = .th ∨ last = .ph) := by
  constructor
  · intro yes
    unfold nasalTail at yes
    split at yes
    · rename_i left he
      exact ⟨left.reverse, .th, by simpa using congrArg List.reverse he, .inl rfl⟩
    · rename_i left he
      exact ⟨left.reverse, .ph, by simpa using congrArg List.reverse he, .inr rfl⟩
    · contradiction
  · rintro ⟨left, last, rfl, rfl | rfl⟩ <;> simp [nasalTail]

/-- vañc, luñc, ṛt. -/
def vancGroup : List Root :=
  [⟨[.v], .a, [.«ñ», .c]⟩, ⟨[.l], .u, [.«ñ», .c]⟩, ⟨[], .«ṛ», [.t]⟩]

def mrsh : Root := ⟨[.m], .«ṛ», [.«ṣ»]⟩

/-- tṛṣ, mṛṣ, kṛś. -/
def kasyapaGroup : List Root :=
  [⟨[.t], .«ṛ», [.«ṣ»]⟩, mrsh, ⟨[.k], .«ṛ», [.«ś»]⟩]

def ktva (r : Root) (hasIt : Bool) : Status :=
  if !hasIt then .kit
  else if r ∈ mrdGroup ++ rudGroup then .kit
  else if nasalTail r.coda ∨ r ∈ vancGroup ++ kasyapaGroup then .either
  else .akit

-- coverage: 1.2.7 | fixedKtva | The two lexical lists exactly characterize obligatory kit for seṭ ktvā in this window
theorem fixedKtva (r : Root) :
    (ktva r true).paths = [true] ↔ r ∈ mrdGroup ∨ r ∈ rudGroup := by
  by_cases h : r ∈ mrdGroup ++ rudGroup
  · simp only [ktva, h, if_true, Bool.not_true, Bool.false_eq_true, if_false]
    exact iff_of_true rfl (List.mem_append.mp h)
  · rw [← List.mem_append]
    simp only [ktva, h, if_false, Bool.not_true, Bool.false_eq_true]
    split <;> decide

-- coverage: 1.2.8 | sharedLicence | The rud list retains kit for both seṭ ktvā and iṭ-initial san
theorem sharedLicence (r : Root) :
    (ktva r true = .kit ∧ san r .i = .kit) ↔ r ∈ rudGroup := by
  have outside : Sound.i ∉ decode .jh 14 := by decide
  constructor
  · rintro ⟨_, hs⟩
    simpa [san, outside] using hs
  · intro hr
    have h : r ∈ mrdGroup ++ rudGroup := List.mem_append.mpr (.inr hr)
    simp [ktva, h, hr, san]

-- coverage: 1.2.18 | ktvaLoss | Complete loss of kit needs iṭ and exclusion of the mandatory and optional exceptions
theorem ktvaLoss (r : Root) (hasIt : Bool) :
    ktva r hasIt = .akit ↔ hasIt = true ∧ r ∉ mrdGroup ++ rudGroup ∧
      nasalTail r.coda = false ∧ r ∉ vancGroup ++ kasyapaGroup := by
  cases hasIt
  · simp [ktva]
  · by_cases h : r ∈ mrdGroup ++ rudGroup
    · simp only [ktva, h, not_true_eq_false, Bool.not_true, Bool.false_eq_true,
        if_false, if_true, and_false, false_and, reduceCtorEq]
    · simp only [ktva, h, Bool.not_true, Bool.false_eq_true, if_false]
      split <;> simp_all
      rename_i choices
      intro hn hv
      simpa [hn, hv] using choices

-- coverage: 1.2.23 | nasalKtva | Underlying penultimate n plus final th or ph makes ktvā optional exactly when augmented
theorem nasalKtva (r : Root) (hasIt : Bool) (left : List Sound) (last : Sound)
    (shape : r.coda = left ++ [.n, last]) (stop : last = .th ∨ last = .ph) :
    ktva r hasIt = (if hasIt then .either else .kit) := by
  have hn := (nasalTail_iff r.coda).mpr ⟨left, last, shape, stop⟩
  have disjoint : ∀ t ∈ mrdGroup ++ rudGroup, nasalTail t.coda = false := by decide
  have hr : r ∉ mrdGroup ++ rudGroup := fun hr => by
    rw [disjoint r hr] at hn
    contradiction
  cases hasIt <;> simp only [ktva, hn, hr] <;> rfl

-- coverage: 1.2.24 | vancOptions | Seṭ ktvā has both paths for vañc, luñc and the bare root ṛt
theorem vancOptions (r : Root) (hr : r ∈ vancGroup) :
    (ktva r true).paths = [true, false] ∧ (ktva r false).paths = [true] := by
  simp only [vancGroup, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> decide

theorem nasalControls :
    ktva ⟨[.g, .r], .a, [.n, .th]⟩ true = .either ∧
    ktva ⟨[.g], .u, [.n, .ph]⟩ true = .either ∧
    ktva ⟨[.g], .u, [.ph]⟩ true = .akit ∧
    ktva ⟨[.dh, .v], .a, [.n, .s]⟩ true = .akit ∧
    ktva ⟨[.v], .«ṛ», [.t]⟩ true = .akit := by decide

/-!
### Niṣṭhā, i.e. kta or ktavatu

The two niṣṭhā affixes have the same local marker computation. We use
the spelling dhṛṣ from the sūtra in 1.2.19. The restriction to roots
with śap for 1.2.21 follows the Kāśikā. Option does not carry into
1.2.22, and niṣṭhā does not carry into 1.2.23.
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.26/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.19/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.20/
https://sanskritvidya.com/panini/1/2/21
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.2.22/
-/

/-- śīṅ, svid, mid, kṣvid, dhṛṣ. -/
def shiGroup : List Root :=
  [⟨[.«ś»], .«ī», []⟩, ⟨[.s, .v], .i, [.d]⟩, ⟨[.m], .i, [.d]⟩,
   ⟨[.k, .«ṣ», .v], .i, [.d]⟩, ⟨[.dh], .«ṛ», [.«ṣ»]⟩]

def pung : Root := ⟨[.p], .«ū», []⟩

inductive Use where
  | bhava | adikarman | other
  deriving DecidableEq, Repr

structure Context where
  hasIt : Bool
  forbear : Bool := false
  shap : Bool := false
  use : Use := .other
  deriving DecidableEq, Repr

def nistha (r : Root) (ctx : Context) : Status :=
  if !ctx.hasIt then .kit
  else if r ∈ shiGroup ∨ r = pung ∨ (r = mrsh ∧ ctx.forbear) then .akit
  else if r.vowel = .u ∧ r.coda.length = 1 ∧ ctx.shap ∧ ctx.use ≠ .other then .either
  else .kit

-- coverage: 1.2.19 | nisthaLoss | Loss of kit for the five roots with seṭ niṣṭhā and the two additional lexical exceptions
theorem nisthaLoss (r : Root) (ctx : Context) :
    nistha r ctx = .akit ↔ ctx.hasIt = true ∧
      (r ∈ shiGroup ∨ r = pung ∨ r = mrsh ∧ ctx.forbear = true) := by
  unfold nistha
  split
  · simp_all
  · split
    · simp_all
    · split <;> simp_all

-- coverage: 1.2.20 | mrshForbearance | Contrast the two senses of mṛṣ for niṣṭhā with the ktvā option
theorem mrshForbearance (ctx : Context) :
    nistha mrsh ctx = (if ctx.hasIt ∧ ctx.forbear then .akit else .kit) ∧
    ktva mrsh true = .either := by
  refine ⟨?_, by decide⟩
  cases hi : ctx.hasIt <;> cases hf : ctx.forbear <;>
    simp [nistha, hi, hf, mrsh, shiGroup, pung]

-- coverage: 1.2.21 | optionalNistha | Penultimate short u, śap, iṭ and the two licensed uses jointly characterize the option
theorem optionalNistha (r : Root) (ctx : Context) :
    nistha r ctx = .either ↔
      ctx.hasIt = true ∧ r.vowel = .u ∧ (∃ last, r.coda = [last]) ∧ ctx.shap = true ∧
        (ctx.use = .bhava ∨ ctx.use = .adikarman) := by
  have uses : ctx.use ≠ .other ↔ ctx.use = .bhava ∨ ctx.use = .adikarman := by
    cases ctx.use <;> decide
  have single : r.coda.length = 1 ↔ ∃ last, r.coda = [last] := by
    cases r.coda <;> simp
  have excl : r ∈ shiGroup ∨ r = pung ∨ (r = mrsh ∧ ctx.forbear = true) → r.vowel ≠ .u := by
    have five : ∀ t ∈ shiGroup, t.vowel ≠ .u := by decide
    rintro (h | rfl | ⟨rfl, _⟩)
    · exact five r h
    · decide
    · decide
  unfold nistha
  split
  · simp_all
  · split
    · rename_i h
      simp [excl h]
    · cases hu : ctx.use <;> simp_all

-- coverage: 1.2.22 | pungBoth | Augmented ktvā and niṣṭhā are both obligatorily akit after pūṅ
theorem pungBoth (ctx : Context) (hi : ctx.hasIt = true) :
    ktva pung ctx.hasIt = .akit ∧ nistha pung ctx = .akit := by
  exact ⟨by rw [hi]; decide, (nisthaLoss _ _).mpr ⟨hi, .inr (.inl rfl)⟩⟩

theorem nisthaControls :
    nistha ⟨[.d, .y], .u, [.t]⟩ {hasIt := true, shap := true, use := .bhava} = .either ∧
    nistha ⟨[.g], .u, [.dh]⟩ {hasIt := true, use := .bhava} = .kit ∧
    nistha ⟨[.r], .u, [.c]⟩ {hasIt := true, shap := true} = .kit ∧
    nistha ⟨[.s, .v], .i, [.d]⟩ {hasIt := false} = .kit ∧
    nistha ⟨[.s, .v], .i, [.d]⟩ {hasIt := true, use := .bhava} = .akit := by decide

/-!
### Observable effect on a supplied guṇa request

Only the short i, u and ṛ nuclei are supported here. We assume an
otherwise licensed guṇa request with no other blockers. The output
stops at the root, before joining the suffix. These calculations use
the k-marker prohibition and the following r of ar.
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.5/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.51/
https://sanskritvidya.com/panini/1/2/25
-/

def gradeStems (r : Root) (k : Status) : List (List Sound) :=
  let realize (strong : List Sound) :=
    k.paths.map fun marked =>
      r.onset ++ (if marked then [r.vowel.base] else strong) ++ r.coda
  match r.vowel with
  | .i => realize [.e]
  | .u => realize [.o]
  | .«ṛ» => realize [.a, .r]
  | _ => []

/-- When the request applies, either marking is observable at the stem. -/
theorem visibleAlternatives (r : Root) (k : Status)
    (short : r.vowel ∈ [Vowel.i, .u, .«ṛ»]) :
    (gradeStems r k).Nodup ∧ ((gradeStems r k).length = 2 ↔ k = .either) := by
  obtain ⟨front, v, back⟩ := r
  change v ∈ _ at short
  simp only [List.mem_cons, List.not_mem_nil, or_false] at short
  rcases short with rfl | rfl | rfl <;> cases k <;>
    simp [gradeStems, Status.paths, Vowel.base]

-- coverage: 1.2.25 | kasyapaGrades | Optional ktvā marking for tṛṣ, mṛṣ and kṛś gives both ṛ and ar under a guṇa request
theorem kasyapaGrades (r : Root) (hr : r ∈ kasyapaGroup) :
    (ktva r true).paths = [true, false] ∧
    gradeStems r (ktva r true) =
      [r.onset ++ .«ṛ» :: r.coda, r.onset ++ .a :: .r :: r.coda] := by
  simp only [kasyapaGroup, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> decide

theorem gradeControls :
    (let root : Root := ⟨[.m], .«ṛ», [.«ḍ»]⟩
     gradeStems root (ktva root true) = [[.m, .«ṛ», .«ḍ»]]) ∧
    (let root : Root := ⟨[.v], .«ṛ», [.t]⟩
     gradeStems root (ktva root true) = [[.v, .a, .r, .t]]) ∧
    (let root : Root := ⟨[.d, .y], .u, [.t]⟩
     gradeStems root (nistha root {hasIt := true, shap := true, use := .adikarman}) =
       [[.d, .y, .u, .t], [.d, .y, .o, .t]]) := by decide

end Panini.Batch.B005
