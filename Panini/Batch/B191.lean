import Std

/-!
# Pāṇini 8.2.106–108 and 8.3.1–16, local operations

Readings follow the Kāśikā and, for the optional reading of 8.3.10, the
Laghu-siddhānta-kaumudī. The commentaries are indexed by rule at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/
(e.g. 8.2.106.htm, 8.2.107.htm, 8.2.108.htm, 8.3.1.htm through 8.3.16.htm).
For the sound classes see also https://www.premabase.com/laghu-siddhanta-kaumudi/p03/s0094/
and https://ashtadhyayi.com/sutraani/8/3/3 .

All operations concern a single selected site. Earlier derivation, accents,
the selection of a pluta site, affix analysis, and metrical and lexical
annotation are external. No spelling normalization or full derivation to
surface Sanskrit is intended. In particular, ru denotes an r still tagged
with its source, after loss of the marker. The tag matters in 8.3.16.
-/
namespace Panini.Batch.B191

inductive Vowel where
  | a | aa | i | ii | u | uu | vocalicR | longR | vocalicL | e | o | ai | au
  deriving DecidableEq

def Vowel.isLong : Vowel → Bool
  | .a | .i | .u | .vocalicR | .vocalicL => false
  | _ => true

inductive Place where
  | velar | palatal | retroflex | dental | labial
  deriving DecidableEq

inductive Phone where
  | vowel (quality : Vowel)
  | unvoiced (place : Place) (aspirated : Bool)
  | voiced (place : Place) (aspirated : Bool)
  | nasal (place : Place)
  | h | y | v | r | l | sh | ss | s
  | nasalVowel (quality : Vowel)
  | anusvara | ru | visarga
  deriving DecidableEq

abbrev Sounds := List Phone
abbrev ka : Phone := .unvoiced .velar false
abbrev ta : Phone := .unvoiced .dental false
abbrev pa : Phone := .unvoiced .labial false
abbrev ddha : Phone := .voiced .retroflex true
abbrev na : Phone := .nasal .dental
abbrev ma : Phone := .nasal .labial

def Phone.ac : Phone → Bool
  | .vowel _ | .nasalVowel _ => true
  | _ => false

def Phone.atClass : Phone → Bool
  | .h | .y | .v | .r | .ru => true
  | x => x.ac

def Phone.am : Phone → Bool
  | .l | .nasal _ => true
  | x => x.atClass

def Phone.khay : Phone → Bool
  | .unvoiced _ _ => true
  | _ => false

def Phone.chav : Phone → Bool
  | .unvoiced .palatal _ | .unvoiced .retroflex _ | .unvoiced .dental _ => true
  | _ => false

def Phone.khar : Phone → Bool
  | .sh | .ss | .s => true
  | x => x.khay

def startsWithClass (test : Phone → Bool) : Sounds → Bool
  | x :: _ => test x
  | [] => false

/-! ## 8.2.106–108

The distant call uses the Kāśikā's equal-division, three-mora analysis
of ai/au. Its two pieces describe *one* diphthong. Other timing analyses
in the same commentary are outside this model. For 8.2.107 the non-call
cases are the five occasions in its vārttika. The output of that split
has an a of three morae followed by short i/u. Only that second part
can become y/v by 8.2.108. Zero records no vowel mora for a glide.
-/

inductive High where | i | u
  deriving DecidableEq

def High.short : High → Phone
  | .i => .vowel .i
  | .u => .vowel .u

def High.glide : High → Phone
  | .i => .y
  | .u => .v

/-- e/o and ai/au, with the second component made explicit. -/
inductive Ec where
  | guna (tail : High)
  | aic (tail : High)
  deriving DecidableEq

def Ec.lastPart : Ec → High
  | .guna t | .aic t => t

inductive Occasion where
  | distantCall | questionEnd | praise | deliberation | greetingReply | yajyaaEnd
  deriving DecidableEq

inductive Prolongation where
  | whole (sound : Vowel)
  | prolongTail (tail : High)
  | split (tail : High)

def prolong (sound : Ec) (occasion : Occasion) (pragrhya : Bool) : Prolongation :=
  if occasion ≠ .distantCall ∧ pragrhya = false then .split sound.lastPart
  else match sound with
    | .guna .i => .whole .e
    | .guna .u => .whole .o
    | .aic t => .prolongTail t

abbrev Timed := List (Phone × Nat)

def pronounce (joined : Bool) (right : Sounds) : Prolongation → Timed
  | .whole v => [(.vowel v, 3)]
  | .prolongTail t => [(.vowel .a, 1), (t.short, 2)]
  | .split t =>
    if joined && startsWithClass Phone.ac right then [(.vowel .a, 3), (t.glide, 0)]
    else [(.vowel .a, 3), (t.short, 1)]

-- coverage: 8.2.106 | distantAic | Equal initial division of ai and au in distant calls with three total morae and an extended second component
theorem distantAic (t : High) (pg joined : Bool) (right : Sounds) :
    let sounds := pronounce joined right (prolong (.aic t) .distantCall pg)
    sounds = [(.vowel .a, 1), (t.short, 2)] ∧ (sounds.map Prod.snd).sum = 3 := by
  simp [prolong, pronounce]

-- coverage: 8.2.107 | splitEc | Five non-call occasions produce a three-mora a plus short i or u in isolation, with pragrhya excluded from splitting
theorem splitEc (e : Ec) (why : Occasion) (h : why ≠ .distantCall) :
    pronounce false [] (prolong e why false) =
      [(.vowel .a, 3), (e.lastPart.short, 1)] ∧
    prolong e why true = prolong e .distantCall true := by
  simp [prolong, h, pronounce]

-- coverage: 8.2.108 | glideExactly | The second component introduced by 8.2.107 becomes y or v exactly in continuous speech before a vowel
theorem glideExactly (e : Ec) (why : Occasion) (h : why ≠ .distantCall)
    (joined : Bool) (x : Phone) (xs : Sounds) :
    pronounce joined (x :: xs) (prolong e why false) =
      [(.vowel .a, 3), (e.lastPart.glide, 0)] ↔ joined = true ∧ x.ac = true := by
  simp [prolong, h, pronounce, startsWithClass]

example : pronounce true [.vowel .aa] (prolong (.guna .u) .questionEnd false) =
    [(.vowel .a, 3), (.v, 0)] := by decide

example : pronounce false [.vowel .i] (prolong (.guna .i) .praise false) =
    [(.vowel .a, 3), (.vowel .i, 1)] := by decide

/-! ## 8.3.1

The target at this stage is n after the preceding cluster reductions.
The inflectional analysis is supplied. This operation does not invoke
the nasalization alternatives of the subsequent adhikāra, 8.3.2.
Exceptional extensions to other suffixes and individual words are omitted.
-/

inductive Formation where | matup | kvasu | other
  deriving DecidableEq

inductive Register where | ordinary | otherVedic | rc
  deriving DecidableEq

def vocativeStep (formation : Formation) (reg : Register) (vocativeSg : Bool)
    (stem : Sounds) (last : Phone) : Sounds :=
  if reg ≠ .ordinary ∧ vocativeSg = true ∧ formation ≠ .other ∧ last = na
    then stem ++ [.ru]
    else stem ++ [last]

-- coverage: 8.3.1 | vocativeN | Post-cluster-loss n of ordinary matup and kvasu formations in continuous Vedic singular address
theorem vocativeN (f : Formation) (reg : Register) (voc : Bool) (stem : Sounds) :
    vocativeStep f reg voc stem na = stem ++ [.ru] ↔
      reg ≠ .ordinary ∧ voc = true ∧ (f = .matup ∨ f = .kvasu) := by
  cases f <;> simp [vocativeStep, na]

example : vocativeStep .matup .ordinary true [.voiced .velar false, .vowel .o, ma,
    .vowel .a] na = [.voiced .velar false, .vowel .o, ma, .vowel .a, na] := by decide

/-! ## 8.3.2–4

The restricted input is an already identified pada ending in an oral
vowel and a nasal stop. An output separates its last phone so that a
later step may change or delete that phone without scanning the stem.
The list of alternatives denotes permissible outputs, in no priority
order. These nasal choices apply only when a rule in 8.3.5–12 supplies ru.
-/

structure NasalWord where
  body : Sounds
  preceding : Vowel
  place : Place
  deriving DecidableEq

structure Form where
  before : Sounds
  last : Phone
  deriving DecidableEq

def Form.sounds (f : Form) : Sounds := f.before ++ [f.last]

def NasalWord.kept (w : NasalWord) : Form :=
  ⟨w.body ++ [.vowel w.preceding], .nasal w.place⟩

def NasalWord.nasalized (w : NasalWord) : Form :=
  ⟨w.body ++ [.nasalVowel w.preceding], .ru⟩

def NasalWord.augmented (w : NasalWord) : Form :=
  ⟨w.body ++ [.vowel w.preceding, .anusvara], .ru⟩

def markRu (w : NasalWord) (right : Sounds) : List Form :=
  if w.preceding = .aa ∧ startsWithClass Phone.atClass right = true
  then [w.nasalized] else [w.nasalized, w.augmented]

theorem marksDiffer (w : NasalWord) : w.nasalized ≠ w.augmented := by
  simp [NasalWord.nasalized, NasalWord.augmented]

-- coverage: 8.3.2 | twoNasalChoices | A ru substitution in this section before a non-at onset admits two distinct outputs, one nasalizing the preceding vowel
theorem twoNasalChoices (w : NasalWord) (x : Phone) (tail : Sounds)
    (hx : x.atClass = false) :
    markRu w (x :: tail) = [w.nasalized, w.augmented] ∧ w.nasalized ≠ w.augmented := by
  simp [markRu, startsWithClass, hx, marksDiffer]

-- coverage: 8.3.3 | obligatoryNasalization | Given ru in this section, the single nasalized output occurs exactly for long a before an at onset
theorem obligatoryNasalization (w : NasalWord) (x : Phone) (xs : Sounds) :
    markRu w (x :: xs) = [w.nasalized] ↔ w.preceding = .aa ∧ x.atClass = true := by
  simp [markRu, startsWithClass]

-- coverage: 8.3.4 | oralRuHasAnusvara | Every non-nasalized alternative retains the preceding oral vowel and inserts one anusvara immediately before ru
theorem oralRuHasAnusvara (w : NasalWord) (right : Sounds) (f : Form)
    (hf : f ∈ markRu w right) (hn : f ≠ w.nasalized) :
    f.sounds = w.body ++ [.vowel w.preceding, .anusvara, .ru] ∧
    f.sounds.length = w.kept.sounds.length + 1 := by
  unfold markRu at hf
  split at hf
  · simp [hn] at hf
  · simp [hn] at hf
    subst f
    simp [NasalWord.augmented, NasalWord.kept, Form.sounds]

/-! ## 8.3.5–12

The right side is the next phonological word or the augmented verbal
form, given as sounds. Its annotation distinguishes suṭ from a lexical s,
āmreḍita from accidental repetition, and the khyāñ exception to 8.3.6
(see https://ashtadhyayi.com/sutraani/8/3/6). The pāyu input of 8.3.11 is
the exact lexical base before inflection. The register rc means ṛc verse,
with a separate flag for membership of the same metrical pāda.

Here 8.3.9 inherits optionality. For 8.3.10 the optional interpretation is
explicit in Laghu-siddhānta-kaumudī 97, also reported by the Kāśikā.
8.3.11 is confined here to the Vedic collocation. In 8.3.5 and 8.3.12 we
follow the ru analysis rather than the alternative direct s substitution.
No subsequent transformations of visarga to sibilants are included.
-/

def sam : NasalWord := ⟨[.s], .a, .labial⟩
def pum : NasalWord := ⟨[pa], .u, .labial⟩
def prashaan : NasalWord := ⟨[pa, .r, .vowel .a, .sh], .aa, .dental⟩
def nrrn : NasalWord := ⟨[na], .longR, .dental⟩
def svatavaan : NasalWord := ⟨[.s, .v, .vowel .a, ta, .vowel .a, .v], .aa, .dental⟩
def paayu : Sounds := [pa, .vowel .aa, .y, .vowel .u]
def kaan : NasalWord := ⟨[ka], .aa, .dental⟩

inductive Role where | ordinary | sut | amredita | khyaan
  deriving DecidableEq

structure Context where
  right : Sounds
  role : Role := .ordinary
  register : Register := .ordinary
  sameFoot : Bool := false
  joined : Bool := true

/-- Require both a first phone of the specified class and a second phone in am. -/
def followedByAm (test : Phone → Bool) : Sounds → Bool
  | x :: next :: _ => test x && next.am
  | _ => false

def afterM (w : NasalWord) (c : Context) : List Form :=
  if (w = sam ∧ c.role = .sut ∧ c.right.head? = some .s) ∨
     (w = pum ∧ c.role ≠ .khyaan ∧ followedByAm Phone.khay c.right = true)
  then markRu w c.right else [w.kept]

def afterN (w : NasalWord) (c : Context) : List Form :=
  if followedByAm Phone.chav c.right then
    if w = prashaan then [w.kept]
    else if c.register = .rc then w.kept :: markRu w c.right
    else markRu w c.right
  else if startsWithClass Phone.atClass c.right then
    if c.register = .rc ∧ c.sameFoot = true ∧ w.preceding.isLong = true
    then w.kept :: markRu w c.right else [w.kept]
  else if w = nrrn ∧ c.right.head? = some pa then w.kept :: markRu w c.right
  else if w = svatavaan ∧ c.register ≠ .ordinary ∧ c.right = paayu then markRu w c.right
  else if w = kaan ∧ c.role = .amredita ∧ c.right = kaan.kept.sounds then markRu w c.right
  else [w.kept]

def ruStep (w : NasalWord) (c : Context) : List Form :=
  if c.joined then
    match w.place with
    | .labial => afterM w c
    | .dental => afterN w c
    | _ => [w.kept]
  else [w.kept]

theorem noRuAcrossBreak (w : NasalWord) (c : Context) :
    ruStep w { c with joined := false } = [w.kept] := by rfl

-- coverage: 8.3.5 | samSut | Before an initial s, sam substitutes ru only for the morphologically identified sut augment
theorem samSut (rest : Sounds) (role : Role) :
    ruStep sam { right := .s :: rest, role := role } =
      if role = .sut then [sam.nasalized, sam.augmented] else [sam.kept] := by
  simp [ruStep, afterM, sam, pum, markRu]

-- coverage: 8.3.6 | pumBeforeKhay | For pum the first right sound must be khay and the second am, excluding the khyan designation
theorem pumBeforeKhay (x next : Phone) (rest : Sounds) (role : Role) :
    ruStep pum { right := x :: next :: rest, role := role } =
      if role ≠ .khyaan ∧ x.khay = true ∧ next.am = true
      then [pum.nasalized, pum.augmented] else [pum.kept] := by
  simp [ruStep, afterM, sam, pum, markRu, followedByAm]

theorem chavProperties (x : Phone) (h : x.chav = true) :
    x.atClass = false ∧ x.khar = true := by
  cases x <;> simp_all [Phone.chav, Phone.atClass, Phone.khar, Phone.khay, Phone.ac]

-- coverage: 8.3.7 | nBeforeChav | Ordinary n-final words before chav followed by am take ru, with the exact prashan exception
theorem nBeforeChav (w : NasalWord) (hn : w.place = .dental)
    (x next : Phone) (rest : Sounds) (hx : x.chav = true) (hy : next.am = true) :
    ruStep w { right := x :: next :: rest } =
      if w = prashaan then [w.kept] else [w.nasalized, w.augmented] := by
  simp [ruStep, hn, afterN, followedByAm, hx, hy,
    (twoNasalChoices w x (next :: rest) (chavProperties x hx).1).1]

-- coverage: 8.3.8 | verseBeforeChav | In an rc before chav plus am, the unchanged n form is additionally available outside the prashan exclusion
theorem verseBeforeChav (w : NasalWord) (hn : w.place = .dental)
    (hne : w ≠ prashaan) (x next : Phone) (rest : Sounds) (same : Bool)
    (hx : x.chav = true) (hy : next.am = true) :
    ruStep w { right := x :: next :: rest, register := .rc, sameFoot := same } =
      w.kept :: ruStep w { right := x :: next :: rest } := by
  simp [ruStep, hn, afterN, followedByAm, hx, hy, hne]

theorem atExcludesChav (x : Phone) (hx : x.atClass = true) (tail : Sounds) :
    followedByAm Phone.chav (x :: tail) = false := by
  have h : x.chav = false := by
    cases hv : x.chav
    · rfl
    · rw [(chavProperties x hv).1] at hx
      contradiction
  cases tail <;> simp [followedByAm, h]

-- coverage: 8.3.9 | verseAt | In an rc with n before an at sound, optional ru requires a long preceding vowel and the same metrical foot
theorem verseAt (w : NasalWord) (hn : w.place = .dental) (x : Phone)
    (tail : Sounds) (hx : x.atClass = true) (same : Bool) :
    ruStep w { right := x :: tail, register := .rc, sameFoot := same } =
      if same = true ∧ w.preceding.isLong = true then w.kept :: markRu w (x :: tail)
      else [w.kept] := by
  simp [ruStep, hn, afterN, atExcludesChav x hx tail, startsWithClass, hx]

-- coverage: 8.3.10 | nrrnBeforeP | Optional ru of nrrn before p, independent of the sound following p
theorem nrrnBeforeP (rest : Sounds) :
    ruStep nrrn { right := pa :: rest } = [nrrn.kept, nrrn.nasalized, nrrn.augmented] := by
  cases rest <;> rfl

-- coverage: 8.3.11 | svatavaanBeforePaayu | In the Vedic lexical pair svatavan plus payu, replace n with ru, retaining both nasal choices
theorem svatavaanBeforePaayu (reg : Register) (h : reg ≠ .ordinary) :
    ruStep svatavaan { right := paayu, register := reg } =
      [svatavaan.nasalized, svatavaan.augmented] := by
  cases reg <;> first | contradiction | rfl

-- coverage: 8.3.12 | kaanRepetition | Repeated kan takes ru only with the amredita annotation on the second copy
theorem kaanRepetition (role : Role) :
    ruStep kaan { right := kaan.kept.sounds, role := role } =
      if role = .amredita then [kaan.nasalized, kaan.augmented] else [kaan.kept] := by
  cases role <;> rfl

/-- In the same ṛc pāda before aṭ, substitution for n after ā is optional
while nasalization in the substituted branch is compulsory (8.3.9 + 8.3.3). -/
theorem verseLongA (body tail : Sounds) (x : Phone) (hx : x.atClass = true) :
    ruStep ⟨body, .aa, .dental⟩
        { right := x :: tail, register := .rc, sameFoot := true } =
      [⟨body ++ [.vowel .aa], na⟩, ⟨body ++ [.nasalVowel .aa], .ru⟩] := by
  rw [verseAt _ rfl x tail hx true]
  simp [Vowel.isLong, markRu, startsWithClass, hx, NasalWord.kept,
    NasalWord.nasalized, na]

example : ruStep sam { right := [.s, ka, .vowel .a] } = [sam.kept] := by decide
example : ruStep pum { right := [ka, .ss, .vowel .a] } = [pum.kept] := by decide
example : ruStep pum { right := [ka] } = [pum.kept] := by decide
example : ruStep pum
    { right := [.unvoiced .velar true, .y, .vowel .aa], role := .khyaan } =
    [pum.kept] := by decide
example : ruStep prashaan { right := [ta, .vowel .i] } = [prashaan.kept] := by decide
example : ruStep nrrn { right := [.voiced .labial true, .vowel .o] } = [nrrn.kept] := by
  decide
example : ruStep svatavaan
    { right := [pa, .vowel .aa, .h, .vowel .i], register := .rc } =
    [svatavaan.kept] := by decide
example : ruStep kaan { right := kaan.kept.sounds } = [kaan.kept] := by decide

/-! ## 8.3.13–16

These operations act on the last phone of the left context only.
The right phone is preserved. A word-internal ḍh-ḍh pair must already
be available, as in the Kāśikā on 8.3.13. Word-final voicing and the
compensatory lengthening of 6.3.111 are separate operations. Rule 8.3.14
applies also internally. A word boundary here is in continuous speech.
The locative plural su is distinguished from other s onsets, since
8.3.16 restricts 8.3.15 in just this environment.
-/

inductive Site where
  | within (next : Phone)
  | across (next : Phone)
  | pause
  | locativeSu
  deriving DecidableEq

def Phone.isR : Phone → Bool
  | .r | .ru => true
  | _ => false

def Site.nextR : Site → Bool
  | .within x | .across x => x.isR
  | _ => false

def Site.permitsVisarga (last : Phone) : Site → Bool
  | .within _ => false
  | .across x => x.khar
  | .pause => true
  | .locativeSu => decide (last = .ru)

/-- A replacement of length zero is deletion. A surviving ru keeps its
origin tag for possible later rules. -/
def replaceLast (last : Phone) (site : Site) : Sounds :=
  if last = ddha ∧ site = .within ddha then []
  else if last.isR then
    if site.nextR then []
    else if site.permitsVisarga last then [.visarga]
    else [last]
  else [last]

def finish (site : Site) (f : Form) : Sounds :=
  f.before ++ replaceLast f.last site

-- coverage: 8.3.13 | internalDha | Contract internal retroflex aspirated voiced stop pairs by deleting the first, leaving an unaspirated predecessor untouched
theorem internalDha (body tail : Sounds) :
    finish (.within ddha) ⟨body, ddha⟩ ++ (ddha :: tail) = body ++ (ddha :: tail) ∧
    finish (.within ddha) ⟨body, .voiced .retroflex false⟩ =
      body ++ [.voiced .retroflex false] := by
  simp [finish, replaceLast, ddha, Phone.isR]

-- coverage: 8.3.14 | adjacentRs | Delete the first r of an adjacent pair regardless of ru origin, internally or across a joined word boundary
theorem adjacentRs (left right : Phone) (body tail : Sounds)
    (hl : left.isR = true) (hr : right.isR = true) :
    finish (.within right) ⟨body, left⟩ ++ (right :: tail) = body ++ (right :: tail) ∧
    finish (.across right) ⟨body, left⟩ ++ (right :: tail) = body ++ (right :: tail) := by
  have hd : left ≠ ddha := by
    intro h
    rw [h] at hl
    contradiction
  simp [finish, replaceLast, Site.nextR, hl, hr, hd]

-- coverage: 8.3.15 | visargaAtBoundary | Both kinds of final r yield visarga at a pause and exactly before khar at ordinary joined word boundaries
theorem visargaAtBoundary (last x : Phone) (hl : last.isR = true) :
    replaceLast last .pause = [.visarga] ∧
    (replaceLast last (.across x) = [.visarga] ↔ x.khar = true) := by
  have hne : last ≠ .visarga := by
    intro h
    rw [h] at hl
    contradiction
  simp only [replaceLast, hl, if_true]
  cases x <;> simp [Site.nextR, Site.permitsVisarga, Phone.isR, Phone.khar, Phone.khay, hne]

-- coverage: 8.3.16 | suRestriction | Locative plural su restricts visarga to ru-derived r, unlike a regular s onset
theorem suRestriction (body : Sounds) :
    finish .locativeSu ⟨body, .ru⟩ = body ++ [.visarga] ∧
    finish .locativeSu ⟨body, .r⟩ = body ++ [.r] ∧
    finish (.across .s) ⟨body, .r⟩ = body ++ [.visarga] := by
  exact ⟨rfl, rfl, rfl⟩

/-- Compose 8.3.7, the two nasal treatments of 8.3.2/4, and 8.3.15.
The resulting visarga is an intermediate form before 8.3.34. -/
theorem nThroughVisarga (w : NasalWord) (hn : w.place = .dental)
    (hne : w ≠ prashaan) (x next : Phone) (rest : Sounds)
    (hx : x.chav = true) (hy : next.am = true) :
    (ruStep w { right := x :: next :: rest }).map (finish (.across x)) =
      [w.body ++ [.nasalVowel w.preceding, .visarga],
       w.body ++ [.vowel w.preceding, .anusvara, .visarga]] := by
  rw [nBeforeChav w hn x next rest hx hy, if_neg hne]
  have hv := (visargaAtBoundary .ru x rfl).2.mpr (chavProperties x hx).2
  simp [finish, NasalWord.nasalized, NasalWord.augmented, hv]

example : replaceLast .r (.within .s) = [.r] := by decide
example : replaceLast .ru (.across .h) = [.ru] := by decide
example : replaceLast na .pause = [na] := by decide

end Panini.Batch.B191
