import Panini.Table

/-!
# The local s → ṣ operation in Aṣṭādhyāyī 8.3.55–73

Rule texts follow the pinned data of ashtadhyayi.com, 8.3.55–73.
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
Readings follow the Kāśikā, indexed at https://www.sanskritlibrary.org/kasika.html
(pp. 951–956), and Jinendrabuddhi's Nyāsa ad loc.
https://sa.wikisource.org/wiki/काशिकाविवरणपञ्जिका/अष्टमोऽध्यायः/तृतीयः_पादः

These are local operations on analysed inputs in saṃhitā. The target is one
already identified dental s. The right context ends at the current pada
boundary. Left contexts are in reverse order, nearest sound first. Vowel
length is folded into the corresponding table sound except for ā in sāḍ.
The caller supplies root identity, the function of affixes and interveners,
and grammatical attachment. No derivation of those inputs, no rules for dh,
no subsequent ṣṭutva, and no later blocking rules are included.
-/

namespace Panini.Batch.B194

inductive Phone where
  | sound (x : Sound)
  | longA | numAnusvara | otherAnusvara | visarga
  deriving DecidableEq, Repr

inductive Mode where
  | retain | replace | optional
  deriving DecidableEq, Repr

/-- The option flag has an effect precisely when both outcomes are licensed. -/
def Mode.pick (m : Mode) (takeOption : Bool) : Sound :=
  match m with
  | .retain => .s
  | .replace => .«ṣ»
  | .optional => if takeOption then .«ṣ» else .s

theorem genuineOption (m : Mode) :
    m.pick false ≠ m.pick true ↔ m = .optional := by cases m <;> decide

/-- A shared nonfinality guard on the s-site. -/
def writeS (left right : List Phone) (m : Mode) (takeOption : Bool) : List Phone :=
  let out := if right.isEmpty then Sound.s else m.pick takeOption
  left.reverse ++ .sound out :: right

-- coverage: 8.3.55 | nonfinalOnly | All three s policies preserve a pada-final s and act at the one internal site
theorem nonfinalOnly (l r : List Phone) (x : Phone) (m : Mode) (b : Bool) :
    writeS l [] m b = l.reverse ++ [.sound .s] ∧
    writeS l (x :: r) m b = l.reverse ++ .sound (m.pick b) :: x :: r :=
  ⟨rfl, rfl⟩

theorem sizeInvariant (l r : List Phone) (m : Mode) (b : Bool) :
    (writeS l r m b).length = l.length + 1 + r.length := by
  simp [writeS]
  omega

theorem distinctWrites (l r : List Phone) (m : Mode) :
    writeS l r m false ≠ writeS l r m true ↔ r ≠ [] ∧ m = .optional := by
  cases r <;> cases m <;> simp [writeS, Mode.pick]

/-!
The second Ṇ of the table closes iṇ. Only the anusvāra from num is
transparent. The three kinds of intervention apply singly, as in the
Nyāsa on 8.3.58, which contrasts the double obstruction in niṃsse.
On the distinction between an s substitute and an s *within* a larger
substitute see also https://sanskritvidya.com/panini/8/3/59 .
-/

def velars : List Sound := [.k, .kh, .g, .gh, .«ṅ»]

def trigger : Phone → Bool
  | .sound x => decide (x ∈ decode .i 6 ++ velars)
  | _ => false

def transparent : Phone → Bool
  | .numAnusvara | .visarga => true
  | .sound x => decide (x ∈ decode .«ś» 13)
  | _ => false

def follows : List Phone → Bool
  | [] => false
  | [a] => trigger a
  | a :: b :: _ => trigger a || (transparent a && trigger b)

inductive Source where
  | sah | substituteS | insideSubstitute | affix
  | shas | vas | ghas | substitutedGhas | ordinary
  deriving DecidableEq, Repr

/-- The sāḍ rule precedes the iṇ/ku heading. Both the root and
the shape of the allomorph must match. -/
def internal (src : Source) (left right : List Phone) : Mode :=
  match src with
  | .sah =>
    match right with
    | .longA :: .sound .«ḍ» :: _ => .replace
    | _ => .retain
  | .substituteS | .affix | .shas | .vas | .ghas | .substitutedGhas =>
    if follows left then .replace else .retain
  | _ => .retain

def inflect (src : Source) (left right : List Phone) : List Phone :=
  writeS left right (internal src left right) false

-- coverage: 8.3.56 | sahAllomorph | Initial s of sah as sāḍ changes independently of the preceding sound, with shape and origin controls
theorem sahAllomorph (l r : List Phone) :
    inflect .sah l (.longA :: .sound .«ḍ» :: r) =
      l.reverse ++ .sound .«ṣ» :: .longA :: .sound .«ḍ» :: r ∧
    inflect .ordinary l (.longA :: .sound .«ḍ» :: r) =
      l.reverse ++ .sound .s :: .longA :: .sound .«ḍ» :: r ∧
    inflect .sah l (.longA :: .sound .h :: r) =
      l.reverse ++ .sound .s :: .longA :: .sound .h :: r :=
  ⟨rfl, rfl, rfl⟩

-- coverage: 8.3.57 | immediateTrigger | Exact adjacent left sound inventory for affixal s using the second Ṇ and the five velars
theorem immediateTrigger (x : Sound) (r : List Phone) :
    internal .affix [.sound x] r = .replace ↔
      x ∈ decode .i 6 ∨ x ∈ velars := by
  by_cases hi : x ∈ decode .i 6 <;> simp [internal, follows, trigger, hi]

theorem longRangeOfIN :
    decode .i 6 = [.i, .u, .«ṛ», .«ḷ», .e, .o, .ai, .au, .h, .y, .v, .r, .l] ∧
    decode .«ś» 13 = [.«ś», .«ṣ», .s] ∧
    inflect .affix [.sound .k] [.sound .u] = [.sound .k, .sound .«ṣ», .sound .u] ∧
    inflect .affix [.longA] [.sound .y] = [.longA, .sound .s, .sound .y] := by decide

-- coverage: 8.3.58 | oneIntervener | Single num-derived anusvāra, visarga or śar is transparent, unrelated anusvāra and num plus s block
theorem oneIntervener (x : Phone) (l : List Phone) :
    follows (.numAnusvara :: x :: l) = trigger x ∧
    follows (.visarga :: x :: l) = trigger x ∧
    follows (.sound .«ś» :: x :: l) = trigger x ∧
    follows (.sound .«ṣ» :: x :: l) = trigger x ∧
    follows (.sound .s :: x :: l) = trigger x ∧
    follows (.otherAnusvara :: x :: l) = false ∧
    follows (.sound .s :: .numAnusvara :: x :: l) = false := by
  have h : ∀ sib ∈ [Sound.«ś», .«ṣ», .s],
      trigger (.sound sib) = false ∧ transparent (.sound sib) = true := by decide
  obtain ⟨h₁, h₂⟩ := h .«ś» (by decide)
  obtain ⟨h₃, h₄⟩ := h .«ṣ» (by decide)
  obtain ⟨h₅, h₆⟩ := h .s (by decide)
  simp only [follows, h₁, h₂, h₃, h₄, h₅, h₆]
  simp [trigger, transparent]

-- coverage: 8.3.59 | affixAndSubstitute | A substituted s or an affix member responds to the trigger, an ordinary member of a larger substitution does not
theorem affixAndSubstitute (l r : List Phone) :
    (internal .substituteS l r = .replace ↔ follows l = true) ∧
    internal .affix l r = internal .substituteS l r ∧
    internal .insideSubstitute l r = .retain ∧ internal .ordinary l r = .retain := by
  simp [internal]

-- coverage: 8.3.60 | threeRootExtension | The s of śās, vas and ghas including substituted ghas shares the affix trigger
theorem threeRootExtension (l r : List Phone) :
    internal .shas l r = internal .affix l r ∧
    internal .vas l r = internal .affix l r ∧
    internal .ghas l r = internal .affix l r ∧
    internal .substitutedGhas l r = internal .affix l r ∧
    internal .vas [.sound .a] r = .retain ∧
    internal .vas [.sound .u] r = .replace ∧
    internal .substitutedGhas [.sound .gh] r = .replace :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-!
8.3.61–62, Nyāsa on sisikṣati, siṣecayiṣati and sisvedayiṣati.
The target is now a root-initial s already obtained by substitution.
The input distinguishes the abhyāsa from the end of the stem before san.
In the perfect there is no san. In a desiderative we compute whether the
*affix* has ṣ before restricting the separate *root* substitution.
-/

inductive RedRoot where
  | stu | sic | su | svap | svid | svad | sah
  deriving DecidableEq, Repr

inductive Formation where
  | perfect
  | desiderative (causative : Bool) (beforeSan : List Phone)
  deriving DecidableEq, Repr

def afterCopy (r : RedRoot) (copy : List Phone) (f : Formation) : Mode :=
  let base := internal .substituteS copy []
  match f with
  | .perfect => base
  | .desiderative causative ending =>
    if internal .affix ending [.sound .a] = .replace then
      if r ∈ [RedRoot.svid, .svad, .sah] then .retain
      else if r = .stu ∨ causative = true then base else .retain
    else base

-- coverage: 8.3.61 | sanRestriction | Retroflexed san restricts post-copy s to stu or the causative in the sic contrast, absent in the perfect
theorem sanRestriction (copy ending : List Phone) (h : follows ending = true) :
    afterCopy .stu copy (.desiderative false ending) = afterCopy .stu copy .perfect ∧
    afterCopy .sic copy (.desiderative false ending) = .retain ∧
    afterCopy .sic copy (.desiderative true ending) = afterCopy .sic copy .perfect ∧
    afterCopy .svap copy (.desiderative false [.sound .p]) = afterCopy .svap copy .perfect := by
  have hp : follows [.sound .p] = false := by decide
  simp [afterCopy, internal, h, hp]

-- coverage: 8.3.62 | causativeExclusions | Svid, svad and sah keep dental s after the copy even in a causative desiderative where sic changes
theorem causativeExclusions (copy : List Phone) (h : follows copy = true) :
    let f := Formation.desiderative true [.sound .i]
    afterCopy .svid copy f = .retain ∧ afterCopy .svad copy f = .retain ∧
    afterCopy .sah copy f = .retain ∧ afterCopy .sic copy f = .replace := by
  have hi : follows [.sound .i] = true := by decide
  simp [afterCopy, internal, h, hi]

/-!
8.3.63–71. The reach of aṭ stops *inside* the list of 8.3.70 at
sita exclusive. The second mention of stu and svañj matters across aṭ.
See Kāśikā and Nyāsa at
https://sanskritvidya.com/panini/8/3/63
https://sanskritvidya.com/panini/8/3/64
https://sanskritvidya.com/panini/8/3/70
https://sanskritvidya.com/panini/8/3/71

Only these nine preverbs in their upasarga function are considered.
They are represented before vowel sandhi with the augment. The caller
selects the verbal senses of 8.3.65, including suvati 'impel' and a
non-motion use of sedh. The distinct nominal inputs sita and saya and
the augment suṭ are supplied as such. This model does not generate them.
-/

inductive Preverb where
  | abhi | anu | pari | ni | vi | prati | ava | pra | upa
  deriving DecidableEq, Repr

def Preverb.lastSound : Preverb → Sound
  | .abhi | .pari | .ni | .vi | .prati => .i
  | .anu => .u
  | .ava | .pra | .upa => .a

def Preverb.inThree (p : Preverb) : Bool := decide (p ∈ [Preverb.pari, .ni, .vi])

inductive Verb where
  | sunoti | suvati | syati | stu | stubh
  | stha | senaya | sedh | sic | sanj | svanj
  deriving DecidableEq, Repr

inductive StambhSense where
  | support | notDistant | other
  deriving DecidableEq, Repr

inductive Agent where
  | animate | inanimate
  deriving DecidableEq, Repr

inductive Krt where
  | trc | kta | ktavatu
  deriving DecidableEq, Repr

inductive Stem where
  | verb (x : Verb)
  | sad | stambh (meaning : StambhSense) | svan (eating : Bool)
  | sev | sita | saya | siv | sah | sut
  | syand (agent : Agent) | skand (affix : Krt)
  deriving DecidableEq, Repr

/-- Conditions before the mention of sita. Aprateḥ belongs to sad
alone. Ava ends in a, so its two special licenses cannot come from iṇ. -/
def beforeSita (p : Preverb) (x : Stem) : Bool :=
  let usual := trigger (.sound p.lastSound)
  match x with
  | .verb _ => usual
  | .sad => usual && decide (p ≠ .prati)
  | .stambh sense => usual || decide (p = .ava ∧ sense ≠ .other)
  | .svan meal => meal && decide (p = .vi ∨ p = .ava)
  | .sev => p.inThree
  | _ => false

/-- The five items beginning at siv in the list of 8.3.70. -/
def sivadi : Stem → Bool
  | .siv | .sah | .sut | .verb .stu | .verb .svanj => true
  | _ => false

/-!
Optional rules 8.3.72–73 follow Siddhāntakaumudī 2349 and 2398.
https://www.premabase.com/siddhanta-kaumudi/p44/textbook/index.html
The first is limited here to an unmixed agent and the second to three
kṛt affixes, avoiding the disputed finite-verb case. Only adjacency
is examined for these two rules. Pari with skand belongs to 8.3.74,
outside this batch.
-/

def lateOption (p : Preverb) : Stem → Bool
  | .syand .inanimate => decide (p ∈ [Preverb.anu, .vi, .pari, .abhi, .ni])
  | .skand .trc => decide (p = .vi)
  | _ => false

inductive Gap where
  | adjacent | augmentA | unrelated
  deriving DecidableEq, Repr

/-- Policies for initial s, before any later exceptions. The direct
branch of 8.3.70 omits the redundant witnesses stu and svañj already
included under 8.3.65. The augment branch checks 8.3.71 first. -/
def prefixed (p : Preverb) (x : Stem) : Gap → Mode
  | .adjacent =>
    if beforeSita p x || (p.inThree && decide (x ∈ [Stem.sita, .saya, .siv, .sah, .sut]))
    then .replace
    else if lateOption p x then .optional else .retain
  | .augmentA =>
    if p.inThree && sivadi x then .optional
    else if beforeSita p x then .replace else .retain
  | .unrelated => .retain

-- coverage: 8.3.63 | augmentBoundary | Sev retains its direct license through aṭ, which terminates before sita in the same list
theorem augmentBoundary (p : Preverb) :
    prefixed p .sev .augmentA = prefixed p .sev .adjacent ∧
    prefixed p .sita .augmentA = .retain ∧
    (prefixed p .sev .augmentA = .replace ↔ p ∈ [Preverb.pari, .ni, .vi]) ∧
    (prefixed p .sita .adjacent = .replace ↔ p ∈ [Preverb.pari, .ni, .vi]) := by
  cases p <;> decide

/-- For the 8.3.65 verbs, apply the prefix effect across the copy
only from sthā onwards. The first component tracks the onset of the
copy, which can be a dental stop rather than an sibilant. The second
tracks root s, falling back to the independent internal operation. -/
def throughCopy (p : Preverb) (v : Verb) (onset : Sound) (localRule : Mode) : Sound × Sound :=
  let fromPrefix := beforeSita p (.verb v) &&
    decide (v ∈ [Verb.stha, .senaya, .sedh, .sic, .sanj, .svanj])
  if fromPrefix then (if onset = .s then .«ṣ» else onset, .«ṣ»)
  else (onset, localRule.pick false)

/-- The ta of abhi-ta-ṣṭhau is preserved. The root-initial s changes
despite a at the end of ta. Retroflexion of th is a later operation. -/
theorem sthaPerfect :
    let localRule := internal .substituteS [.sound .a, .sound .t] []
    localRule = .retain ∧
    throughCopy .abhi .stha .t localRule = (.t, .«ṣ») ∧
    throughCopy .upa .stha .t localRule = (.t, .s) := by decide

/-- Two desideratives with an s-initial abhyāsa. Sic belongs to the
series starting with sthā. Suvati precedes the beginning of this series.
Both have retroflexed san. The pair returned is the sibilant of the
copy followed by the sibilant of the root. -/
inductive Desiderative where
  | sic | suvati
  deriving DecidableEq, Repr

def copiedPair (p : Preverb) (x : Desiderative) : Sound × Sound :=
  let (v, r, vowel, endSound) := match x with
    | .sic => (Verb.sic, RedRoot.sic, Sound.i, Sound.k)
    | .suvati => (Verb.suvati, RedRoot.su, Sound.u, Sound.u)
  let localRule := afterCopy r [.sound vowel, .sound .s] (.desiderative false [.sound endSound])
  throughCopy p v .s localRule

-- coverage: 8.3.64 | abhyasaContrast | In the desideratives of sic and suvati only sic admits the prefix effect on both copy and root, overcoming 8.3.61
theorem abhyasaContrast (p : Preverb) :
    copiedPair p .sic =
      (if p.lastSound = .a then (.s, .s) else (.«ṣ», .«ṣ»)) ∧
    copiedPair p .suvati = (.s, .s) ∧
    afterCopy .sic [.sound .i, .sound .s] (.desiderative false [.sound .k]) = .retain := by
  cases p <;> decide

-- coverage: 8.3.65 | directVerbs | Eleven named verbal inputs in direct contact with nine preverbs require a qualifying final sound
theorem directVerbs (p : Preverb) (v : Verb) :
    (prefixed p (.verb v) .adjacent = .replace ↔ p.lastSound ≠ .a) ∧
    prefixed p (.verb v) .unrelated = .retain := by
  have h : trigger (.sound p.lastSound) = true ↔ p.lastSound ≠ .a := by
    cases p <;> decide
  simp [prefixed, beforeSita, lateOption, h]

-- coverage: 8.3.66 | exceptionForSad | Sad excludes prati even though its final i qualifies under the general preverb condition
theorem exceptionForSad (p : Preverb) :
    (prefixed p .sad .adjacent = .replace ↔ p.lastSound ≠ .a ∧ p ≠ .prati) ∧
    prefixed p .sad .augmentA = prefixed p .sad .adjacent := by
  cases p <;> decide

-- coverage: 8.3.67 | pratiRestored | In direct contact the exclusion of prati for sad does not extend to stambh
theorem pratiRestored (s : StambhSense) :
    prefixed .prati .sad .adjacent = .retain ∧
    prefixed .prati (.stambh s) .adjacent = .replace ∧
    prefixed .ni (.stambh s) .adjacent = .replace := by
  cases s <;> decide

-- coverage: 8.3.68 | avaMeanings | Ava licenses stambh for support and non-remoteness only in the three-sense model
theorem avaMeanings (s : StambhSense) :
    (prefixed .ava (.stambh s) .adjacent = .replace ↔ s = .support ∨ s = .notDistant) ∧
    prefixed .upa (.stambh s) .adjacent = .retain := by
  cases s <;> decide

-- coverage: 8.3.69 | mealRestriction | Svan changes after vi or ava in the eating sense, excluding sound alone
theorem mealRestriction (p : Preverb) (eating : Bool) :
    prefixed p (.svan eating) .adjacent = .replace ↔
    eating = true ∧ (p = .vi ∨ p = .ava) := by
  cases p <;> cases eating <;> decide

-- coverage: 8.3.70 | threePreverbs | Direct contact licenses sev through suṭ exactly for pari, ni and vi in the sampled preverbs
theorem threePreverbs (p : Preverb) :
    (∀ x ∈ [Stem.sev, .sita, .saya, .siv, .sah, .sut],
      prefixed p x .adjacent = .replace ↔ p ∈ [Preverb.pari, .ni, .vi]) := by
  cases p <;> decide

-- coverage: 8.3.71 | optionsAcrossAugment | Across aṭ the same five items allow both realizations under three preverbs, including the overlap with 8.3.65
theorem optionsAcrossAugment (p : Preverb) :
    ∀ x ∈ [Stem.siv, .sah, .sut, .verb .stu, .verb .svanj],
      ((prefixed p x .augmentA).pick false ≠ (prefixed p x .augmentA).pick true ↔
        p ∈ [Preverb.pari, .ni, .vi]) := by
  cases p <;> decide

theorem optionsInWord (p : Preverb) (x : Stem)
    (hx : x ∈ [Stem.siv, .sah, .sut, .verb .stu, .verb .svanj]) (l r : List Phone) :
    writeS l r (prefixed p x .augmentA) false ≠ writeS l r (prefixed p x .augmentA) true ↔
      r ≠ [] ∧ p ∈ [Preverb.pari, .ni, .vi] := by
  rw [distinctWrites, ← genuineOption, optionsAcrossAugment p x hx]

/-- Kāśikā 8.3.70, paryasahata and paryaṣahata. The already combined
pari + aṭ is supplied with its glide, the target alone is rewritten. -/
theorem pariSah :
    let l := [Sound.a, .y, .r, .a, .p].map Phone.sound
    let r := [Sound.a, .h, .a, .t, .a].map Phone.sound
    writeS l r (prefixed .pari .sah .augmentA) false =
      [Sound.p, .a, .r, .y, .a, .s, .a, .h, .a, .t, .a].map Phone.sound ∧
    writeS l r (prefixed .pari .sah .augmentA) true =
      [Sound.p, .a, .r, .y, .a, .«ṣ», .a, .h, .a, .t, .a].map Phone.sound := by decide

theorem overlapControl :
    prefixed .prati (.verb .svanj) .augmentA = .replace ∧
    prefixed .pari (.verb .svanj) .augmentA = .optional ∧
    prefixed .pari (.verb .svanj) .adjacent = .replace ∧
    prefixed .prati .sah .augmentA = .retain ∧
    prefixed .pari .sah .augmentA = .optional := by decide

-- coverage: 8.3.72 | agentContrast | For adjacent syand the five specified preverbs permit both outcomes with a solely inanimate agent
theorem agentContrast (p : Preverb) :
    (prefixed p (.syand .inanimate) .adjacent = .optional ↔
      p ∈ [Preverb.anu, .vi, .pari, .abhi, .ni]) ∧
    prefixed p (.syand .animate) .adjacent = .retain := by
  cases p <;> decide

-- coverage: 8.3.73 | nisthaContrast | In vi plus skand, tṛc admits both outputs while kta and ktavatu do not
theorem nisthaContrast (a : Krt) :
    let m := prefixed .vi (.skand a) .adjacent
    m.pick false = .s ∧ (m.pick true = .«ṣ» ↔ a ≠ .kta ∧ a ≠ .ktavatu) := by
  cases a <;> decide

end Panini.Batch.B194
