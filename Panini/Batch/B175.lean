import Panini.Table

/-!
# Aṅga and affix at one boundary, Aṣṭādhyāyī 7.3.84–103

The inputs are already segmented and analysed. A spelling denotes the specified
root or stem, excluding homonyms. The visible affix is nonempty, after removal
of indicatory letters. Its grammatical class, markers, relevant identity and
the history of the stem come from the caller. We test local changes, including
the effect of an inserted vowel on the next operation. We do not infer a tense,
produce the history, license every input pair or supply a whole word grammar.

Sources:
* Text, rows 3481–3500 of the pinned data
  https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
* Kāśikāvṛtti on 7.3.84–103, especially the contrasting examples for each
  inherited condition
  https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/तृतीयः_पादः
* Individual commentaries and the English rendering of S. C. Vasu linked at
  https://sanskritvidya.com/panini/7/3

SLP1 represents one segment per character. In particular A I U F are long,
f is ṛ, x is ḷ, e/o are guṇa and E/O are ai/au. Doubled or aspirated
consonant spellings from other transliterations cannot be used as input.
-/

namespace Panini.Batch.B175

abbrev Phones := List Char

/-- The short representatives and consonants of the project's Śivasūtra table. -/
def code : Sound → Char
  | .a => 'a' | .i => 'i' | .u => 'u' | .«ṛ» => 'f' | .«ḷ» => 'x'
  | .e => 'e' | .o => 'o' | .ai => 'E' | .au => 'O'
  | .h => 'h' | .y => 'y' | .v => 'v' | .r => 'r' | .l => 'l'
  | .«ñ» => 'Y' | .m => 'm' | .«ṅ» => 'N' | .«ṇ» => 'R' | .n => 'n'
  | .jh => 'J' | .bh => 'B' | .gh => 'G' | .«ḍh» => 'Q' | .dh => 'D'
  | .j => 'j' | .b => 'b' | .g => 'g' | .«ḍ» => 'q' | .d => 'd'
  | .kh => 'K' | .ph => 'P' | .ch => 'C' | .«ṭh» => 'W' | .th => 'T'
  | .c => 'c' | .«ṭ» => 'w' | .t => 't' | .k => 'k' | .p => 'p'
  | .«ś» => 'S' | .«ṣ» => 'z' | .s => 's'

def yanj := "yvrlYmNRnJB".toList
def jhal := "JBGQDjbgqdKPCWTcwtkpSzsh".toList
def consonants := "hyvrlYmNRnJBGQDjbgqdKPCWTcwtkpSzsh".toList
def shortIk := "iufx".toList
def vowels := "aiufxeoEOAIUF".toList

theorem inventory :
    yanj = (decode .y 8).map code ∧ jhal = (decode .jh 14).map code ∧
    consonants = (decode .h 14).map code ∧ shortIk = (decode .i 2).map code ∧
    vowels = (decode .a 4).map code ++ "AIUF".toList := by decide

inductive Number where
  | sg | du | pl
  deriving DecidableEq, Repr

inductive Kind where
  | sarvaTin | sarvaOther | ardha | sup (n : Number) | other
  deriving DecidableEq, Repr

inductive ItMark where
  | free | kit | git | ngit
  deriving DecidableEq, Repr

inductive NameTag where
  | ordinary | vi | cin | nal
  deriving DecidableEq, Repr

structure Affix where
  kind : Kind
  first : Char
  rest : Phones := []
  pit : Bool := false
  mark : ItMark := .free
  tag : NameTag := .ordinary
  deriving DecidableEq, Repr

def Affix.text (a : Affix) : Phones := a.first :: a.rest

def Affix.sarva (a : Affix) : Bool :=
  decide (a.kind = .sarvaTin ∨ a.kind = .sarvaOther)

def Affix.verbal (a : Affix) : Bool := a.sarva || decide (a.kind = .ardha)
def Affix.hal (a : Affix) : Bool := consonants.contains a.first
def Affix.pitHal (a : Affix) : Bool := a.sarva && a.pit && a.hal

/-- Here non-pit sārvadhātukas get the ordinary ṅit treatment of 1.2.4.
The model omits special cases overriding that treatment. -/
def Affix.ngit (a : Affix) : Bool :=
  decide (a.mark = .ngit) || (a.sarva && !a.pit)

def Affix.openGrade (a : Affix) : Bool :=
  a.verbal && decide (a.mark = .free) && !a.ngit

def ti : Affix := { kind := .sarvaTin, first := 't', rest := ['i'], pit := true }
def tEnd : Affix := { ti with rest := [] }
def sEnd : Affix := {tEnd with first := 's'}
def tas : Affix := { ti with rest := ['a','s'], pit := false }
def amEnd : Affix := { ti with first := 'a', rest := ['m'] }
def sap : Affix := { kind := .sarvaOther, first := 'a', pit := true }
def trc : Affix := { kind := .ardha, first := 't', rest := ['f'] }

inductive History where
  | simple | puk | repeated | vikLuk | yanLuk | sic
  deriving DecidableEq, Repr

def History.abhyasta (h : History) : Bool := decide (h = .repeated ∨ h = .yanLuk)

/-!
## Guṇa of ik and the penultimate position

The regular operation is applied before any subsequent vowel sandhi.
We include the r/l continuation of vocalic ṛ/ḷ in the output. A short ik
immediately before the one final consonant qualifies as light here. An
initial consonant in the next affix does not change that computation.
See the Kāśikā on 7.3.86, https://sanskritvidya.com/panini/7/3/86 .
-/

def guna : Char → Phones
  | 'i' | 'I' => ['e']
  | 'u' | 'U' => ['o']
  | 'f' | 'F' => ['a','r']
  | 'x' => ['a','l']
  | c => [c]

/-- The additional jāgṛ license is independent of the ordinary obstacle
for kit. Its exclusions remove only this license. Compare jāgarita and
jāgṛtaḥ, and the caution about other rules in the Kāśikā on 7.3.85.
https://sanskritvidya.com/panini/7/3/85 -/
def jagrLicense (p : Phones) (a : Affix) : Bool :=
  p == "jAgf".toList && a.verbal && !a.ngit && decide (a.tag = .ordinary)

/-- Here the puk marker records an actual p augment. The abhyasta
prohibition concerns the light penultimate, not final ik. -/
def internalSite (h : History) (a : Affix) (v c : Char) : Bool :=
  (decide (h = .puk) && c == 'p') ||
    (shortIk.contains v && !(h.abhyasta && a.sarva && a.pit && vowels.contains a.first))

def regular (p : Phones) (h : History) (a : Affix) : Phones :=
  if a.openGrade || jagrLicense p a then
    match p.reverse with
    | [] => []
    | c :: xs =>
      if consonants.contains c then
        match xs with
        | [] => p
        | v :: ys =>
          if internalSite h a v c then ys.reverse ++ guna v ++ [c] else p
      else xs.reverse ++ guna c
  else p

-- coverage: 7.3.84 | regularFinal | Unblocked verbal affixes grade the final vowel of any stem before lexical restrictions
theorem regularFinal (xs : Phones) (v : Char) (h : History) (a : Affix)
    (allowed : a.openGrade = true) (vocalic : consonants.contains v = false) :
    regular (xs ++ [v]) h a = xs ++ guna v := by
  simp at vocalic
  simp [regular, allowed, vocalic]

theorem finalExamples :
    regular "nI".toList .simple trc = "ne".toList ∧
    regular "kf".toList .simple trc = "kar".toList ∧
    regular "BU".toList .simple sap = "Bo".toList ∧
    regular "BU".toList .simple {trc with mark := .kit} = "BU".toList ∧
    regular "agni".toList .simple {trc with kind := .other} = "agni".toList := by
  decide

-- coverage: 7.3.85 | jagrKit | The special jāgṛ license grades before an ordinary kit ārdhadhātuka but excludes vi, ciṇ, ṇal and ṅit
theorem jagrKit (c : Char) (xs : Phones) :
    let a : Affix := {kind := .ardha, first := c, rest := xs, mark := .kit}
    regular "jAgf".toList .simple a = "jAgar".toList ∧
    regular "kf".toList .simple a = "kf".toList ∧
    jagrLicense "jAgf".toList {a with tag := .vi} = false ∧
    jagrLicense "jAgf".toList {a with tag := .cin} = false ∧
    jagrLicense "jAgf".toList {a with tag := .nal} = false ∧
    jagrLicense "jAgf".toList {a with mark := .ngit} = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 7.3.86 | lightAndPuk | Guṇa at a short ik before one consonant and at long ī before a marked puk
theorem lightAndPuk (xs : Phones) (v c : Char) (a : Affix)
    (allowed : a.openGrade = true) (short : shortIk.contains v = true)
    (finalC : consonants.contains c = true) :
    regular (xs ++ [v,c]) .simple a = xs ++ guna v ++ [c] ∧
    regular (xs ++ ['I','p']) .puk a = xs ++ ['e','p'] ∧
    regular (xs ++ ['I','p']) .simple a = xs ++ ['I','p'] := by
  have hp : consonants.contains 'p' = true := by decide
  have hl : shortIk.contains 'I' = false := by decide
  simp at hp hl finalC short
  simp [regular, allowed, finalC, internalSite, short, History.abhyasta, hp, hl, guna]

theorem penultimateExamples :
    regular "Bid".toList .simple trc = "Bed".toList ∧
    regular "hrIp".toList .puk {trc with first := 'i', rest := []} = "hrep".toList ∧
    regular "Bind".toList .simple trc = "Bind".toList := by decide

-- coverage: 7.3.87 | reduplicatedLight | The abhyasta block on penultimate guṇa before a vowel-initial pit sārvadhātuka
theorem reduplicatedLight (xs : Phones) (v c : Char) (a : Affix)
    (sa : a.sarva = true) (pit : a.pit = true) (ac : vowels.contains a.first = true)
    (finalC : consonants.contains c = true) :
    regular (xs ++ [v,c]) .repeated a = xs ++ [v,c] := by
  simp at finalC ac
  simp [regular, finalC, internalSite, History.abhyasta, sa, pit, ac]

theorem reduplicationContrasts :
    regular "nenij".toList .repeated amEnd = "nenij".toList ∧
    regular "nenij".toList .repeated ti = "nenej".toList ∧
    regular "vid".toList .simple amEnd = "ved".toList ∧
    regular "juhu".toList .repeated amEnd = "juho".toList := by decide

/-!
## The direct tiṅ prohibition and the u rules

BU and sU denote simple bhū and the adādi sū with a directly following
ending, excluding homonyms and prefixed or intensive forms. The non-repeated
vikaraṇa-luk history is distinct from yaṅ-luk. For ūrṇu we model the direct
boundary without the optional preverb. See Kāśikā on 7.3.88–91.
-/

def grade (p : Phones) (h : History) (a : Affix) : List Phones :=
  let base := regular p h a
  if decide (a.kind = .sarvaTin) && (p == "BU".toList || p == "sU".toList) then [p]
  else
    match p.reverse with
    | 'u' :: xs =>
      if decide (h = .vikLuk) && a.pitHal then
        if p == "UrRu".toList then
          if a.rest.isEmpty then [xs.reverse ++ ['o']]
          else [xs.reverse ++ ['O'], xs.reverse ++ ['o']]
        else [xs.reverse ++ ['O']]
      else [base]
    | _ => [base]

-- coverage: 7.3.88 | directTin | Direct sārvadhātuka tiṅ blocks guṇa of bhū and adādi sū even in a strong position
theorem directTin (a : Affix) (ht : a.kind = .sarvaTin) :
    grade "BU".toList .simple a = ["BU".toList] ∧
    grade "sU".toList .vikLuk a = ["sU".toList] := by
  simp [grade, ht]

theorem interveningSap :
    grade "BU".toList .simple sap = ["Bo".toList] ∧
    regular "BU".toList .simple tEnd = "Bo".toList ∧
    grade "BU".toList .simple tEnd = ["BU".toList] := by decide

-- coverage: 7.3.89 | lukVrddhi | Short u with non-repeated vikaraṇa-luk before a consonant-initial pit sārvadhātuka outside ūrṇu
theorem lukVrddhi (xs : Phones) (a : Affix) (hit : a.pitHal = true)
    (notUrnu : (xs ++ ['u'] == "UrRu".toList) = false) :
    grade (xs ++ ['u']) .vikLuk a = [xs ++ ['O']] := by
  have n1 : (xs ++ ['u'] == "BU".toList) = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    have same := congrArg List.reverse (eq_of_beq e)
    change (xs ++ ['u']).reverse = ['U','B'] at same
    simp at same
  have n2 : (xs ++ ['u'] == "sU".toList) = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    have same := congrArg List.reverse (eq_of_beq e)
    change (xs ++ ['u']).reverse = ['U','s'] at same
    simp at same
  simp at n1 n2 notUrnu
  simp [grade, n1, n2, hit, notUrnu]

theorem lukContrasts :
    grade "yu".toList .vikLuk ti = ["yO".toList] ∧
    grade "sunu".toList .simple ti = ["suno".toList] ∧
    grade "yu".toList .vikLuk tas = ["yu".toList] ∧
    grade "yu".toList .vikLuk amEnd = ["yo".toList] ∧
    grade "roru".toList .yanLuk ti = ["roro".toList] := by decide

-- coverage: 7.3.90 | urnuChoices | Both au and o for ūrṇu before a longer consonant-initial pit sārvadhātuka
theorem urnuChoices (a : Affix) (hit : a.pitHal = true) (long : a.rest ≠ []) :
    grade "UrRu".toList .vikLuk a = ["UrRO".toList, "UrRo".toList] := by
  change grade ['U','r','R','u'] .vikLuk a = _
  have h : a.rest.isEmpty = false := by simp [long]
  simp [grade, hit, h]
  <;> rfl

-- coverage: 7.3.91 | urnuSingle | A single consonant with the same markers restricts ūrṇu to o
theorem urnuSingle (a : Affix) (hit : a.pitHal = true) (single : a.rest = []) :
    grade "UrRu".toList .vikLuk a = ["UrRo".toList] := by
  change grade ['U','r','R','u'] .vikLuk a = _
  simp [grade, hit, single]
  <;> rfl

/-!
## Stem im and affix īṭ/aṭ

The im input is tṛṇah after śnam. The output is prior to contraction of
a + i. For īṭ and aṭ we restrict attention to directly attached
sārvadhātuka tiṅ, with apr̥kta tested on the visible ending itself.
The īṭ alternative of 7.3.95 for śam/am requires Vedic vikaraṇa-luk in
this fragment. The fourth rudādi entry is the lexical an 'breathe',
represented with pra in its normalized form prāṇ. The Vedic bahulam
branch gives a set of candidates, without predicting the reading of a
particular line. See Kāśikā on 7.3.92–100, especially
https://sanskritvidya.com/panini/7/3/95 and
https://avg-sanskrit.org/sutras/7-3-100.html .
-/

def im (p : Phones) (a : Affix) : Phones :=
  if p == "tfRah".toList && a.pitHal then
    match p.reverse with
    | c :: xs => xs.reverse ++ ['i', c]
    | [] => []
  else p

-- coverage: 7.3.92 | imPlacement | Insert i after the last vowel of tṛṇah before a consonant-initial pit sārvadhātuka
theorem imPlacement (a : Affix) :
    im "tfRah".toList a = if a.pitHal then "tfRaih".toList else "tfRah".toList := by
  cases hit : a.pitHal <;> simp [im, hit] <;> rfl

theorem imContrasts :
    im "tfRah".toList ti = "tfRaih".toList ∧ im "tfRah".toList tas = "tfRah".toList ∧
    im "tfRah".toList amEnd = "tfRah".toList ∧ im "tfh".toList ti = "tfh".toList := by
  decide

inductive Register where
  | ordinary | vedic
  deriving DecidableEq, Repr

inductive Teacher where
  | usual | gargya | galava
  deriving DecidableEq, Repr

def Affix.prepend (a : Affix) (c : Char) : Affix :=
  {a with first := c, rest := a.text}

theorem prependText (a : Affix) (c : Char) :
    (a.prepend c).text = c :: a.text ∧ (a.prepend c).pit = a.pit ∧
    (a.prepend c).kind = a.kind := by exact ⟨rfl, rfl, rfl⟩

def rudadi : List Phones :=
  ["rud".toList, "svap".toList, "Svas".toList, "prAR".toList, "jakz".toList]

def optionalRoots (p : Phones) (h : History) (r : Register) : Bool :=
  ["tu".toList, "ru".toList, "stu".toList].contains p ||
    (decide (r = .vedic ∧ h = .vikLuk) && ["Sam".toList,"am".toList].contains p)

/-- Enumerate rewritten affixes. A siC or yaṅ-luk history takes precedence
over a reading of the spelling as an independently attached lexical root. -/
def endings (p : Phones) (h : History) (r : Register) (t : Teacher) (a : Affix) :
    List Affix :=
  let ii := a.prepend 'I'
  if a.kind ≠ .sarvaTin ∨ a.hal = false then [a]
  else if h = .yanLuk then
    if a.pit then [ii, a] else [a]
  else if h = .sic ∨ p = "as".toList then
    if a.rest = [] then
      if r = .vedic then [ii, a] else [ii]
    else [a]
  else if p = "brU".toList then
    if a.pit then [ii] else [a]
  else if optionalRoots p h r then [ii, a]
  else if a.rest = [] then
    if p = "ad".toList then [a.prepend 'a']
    else if a.pit && rudadi.contains p then
      if t = .usual then [ii] else [a.prepend 'a']
    else [a]
  else [a]

theorem outsideAugments (p : Phones) (h : History) (r : Register) (t : Teacher) (a : Affix)
    (outside : a.kind ≠ .sarvaTin ∨ a.hal = false) :
    endings p h r t a = [a] := by
  simp only [endings, if_pos outside]

-- coverage: 7.3.93 | bruPrefix | Attach ī before all sounds of a consonant-initial pit sārvadhātuka tiṅ after brū
theorem bruPrefix (a : Affix) (ht : a.kind = .sarvaTin) (hc : a.hal = true)
    (hp : a.pit = true) (r : Register) (t : Teacher) :
    (endings "brU".toList .vikLuk r t a).map Affix.text = ['I' :: a.text] := by
  have hn : "brU".toList ≠ "as".toList := by decide
  simp [endings, ht, hc, hp, hn, Affix.prepend, Affix.text]

-- coverage: 7.3.94 | intensiveOption | Optional ī for yaṅ-luk with a consonant-initial pit sārvadhātuka tiṅ
theorem intensiveOption (p : Phones) (a : Affix) (ht : a.kind = .sarvaTin)
    (hc : a.hal = true) (r : Register) (t : Teacher) :
    endings p .yanLuk r t a = if a.pit then [a.prepend 'I', a] else [a] := by
  simp [endings, ht, hc]

-- coverage: 7.3.95 | fiveOptional | The three u roots and Vedic śam/am with vikaraṇa-luk allow ī even for non-pit dhvam
theorem fiveOptional :
    let dhvam : Affix := { kind := .sarvaTin, first := 'D', rest := "vam".toList }
    (∀ p ∈ ["tu".toList,"ru".toList,"stu".toList],
      endings p .vikLuk .ordinary .usual ti = [ti.prepend 'I', ti]) ∧
    (∀ p ∈ ["Sam".toList,"am".toList],
      endings p .vikLuk .vedic .usual dhvam = [dhvam.prepend 'I', dhvam] ∧
      endings p .vikLuk .ordinary .usual dhvam = [dhvam]) ∧
    endings "brU".toList .vikLuk .ordinary .usual tas = [tas] ∧
    endings "brU".toList .vikLuk .ordinary .usual amEnd = [amEnd] := by
  decide

-- coverage: 7.3.96 | singleAfterAsSic | A single consonantal sārvadhātuka tiṅ after as or a sic stem receives ī in the ordinary register
theorem singleAfterAsSic (p : Phones) (a : Affix) (t : Teacher) (ht : a.kind = .sarvaTin)
    (hc : a.hal = true) (one : a.rest = []) :
    endings "as".toList .simple .ordinary t a = [a.prepend 'I'] ∧
    endings p .sic .ordinary t a = [a.prepend 'I'] := by
  simp [endings, ht, hc, one]

-- coverage: 7.3.97 | vedicDistribution | A candidate set allowing retention and omission of ī in the Vedic as and sic environments
theorem vedicDistribution (p : Phones) (a : Affix) (t : Teacher) (ht : a.kind = .sarvaTin)
    (hc : a.hal = true) (one : a.rest = []) :
    endings "as".toList .simple .vedic t a = [a.prepend 'I', a] ∧
    endings p .sic .vedic t a = [a.prepend 'I', a] := by
  simp [endings, ht, hc, one]

theorem longerAfterAsSic (p : Phones) (r : Register) (t : Teacher) :
    endings "as".toList .simple r t ti = [ti] ∧ endings p .sic r t ti = [ti] := by
  exact ⟨rfl, rfl⟩

-- coverage: 7.3.98 | fiveSingle | The five normalized rudādi bases take ī before t and s in the default account, excluding longer ti
theorem fiveSingle :
    ∀ p ∈ rudadi,
      endings p .vikLuk .ordinary .usual tEnd = [tEnd.prepend 'I'] ∧
      endings p .vikLuk .ordinary .usual sEnd = [sEnd.prepend 'I'] ∧
      endings p .vikLuk .ordinary .usual ti = [ti] := by
  decide

-- coverage: 7.3.99 | fiveTeachers | Gārgya and Gālava give a instead of ī for the same five bases before single t
theorem fiveTeachers :
    ∀ p ∈ rudadi, ∀ t ∈ [Teacher.gargya, Teacher.galava],
      endings p .vikLuk .ordinary t tEnd = [tEnd.prepend 'a'] ∧
      endings p .vikLuk .ordinary t tEnd ≠ endings p .vikLuk .ordinary .usual tEnd := by
  decide

-- coverage: 7.3.100 | adConsensus | All three readings insert a before a single consonant after ad, leaving longer ti alone
theorem adConsensus (t : Teacher) (a : Affix) (ht : a.kind = .sarvaTin)
    (hc : a.hal = true) (one : a.rest = []) :
    endings "ad".toList .vikLuk .ordinary t a = [a.prepend 'a'] ∧
    endings "ad".toList .vikLuk .ordinary t ti = [ti] := by
  have n1 : "ad".toList ≠ "as".toList := by decide
  have n2 : "ad".toList ≠ "brU".toList := by decide
  have n3 : optionalRoots "ad".toList .vikLuk .ordinary = false := by decide
  constructor
  · simp [endings, ht, hc, one, n1, n2]
    exact n3
  · rfl

/-- A small composition test. For these examples we need only the o → av
branch of 6.1.78 before a vowel. No other sandhi is asserted. -/
def joinO (p : Phones) (a : Affix) : Phones :=
  match p.reverse with
  | 'o' :: xs =>
    if vowels.contains a.first then xs.reverse ++ ['a','v'] ++ a.text
    else p ++ a.text
  | _ => p ++ a.text

def forms (p : Phones) (h : History) (a : Affix) : List Phones :=
  (endings p h .ordinary .usual a).flatMap fun b =>
    (grade p h b).map fun q => joinO q b

/-- Inserting ī changes the initial of the affix seen by 7.3.89.
Kāśikā gives the pair with upa in 7.3.95. The preverb is omitted here. -/
theorem augmentBeforeGrade :
    forms "stu".toList .vikLuk ti = ["stavIti".toList, "stOti".toList] ∧
    forms "brU".toList .vikLuk ti = ["bravIti".toList] ∧
    forms "boBU".toList .yanLuk ti = ["boBavIti".toList, "boBoti".toList] := by
  decide

/-!
## Final short a with yañ and plural jhal

We use the visible initial, so that dative ya is already substituted.
The final sound is rewritten once. The plural jhal case takes precedence
at the overlap with yañ, as in vṛkṣa + bhyas vs vṛkṣa + bhyām.
Compare the Kāśikā examples for 7.3.101–103 and the worked conflict at
https://ashtadhyayi-lite.github.io/sutra/1.4.2.html .
No subsequent ṣatva, visarga, or further sup changes are computed.
-/

def Kind.nominal : Kind → Bool
  | .sup _ => true
  | _ => false

def aReplacement (a : Affix) : Char :=
  if decide (a.kind = .sup .pl) && jhal.contains a.first then 'e'
  else if (a.sarva || a.kind.nominal) && yanj.contains a.first then 'A'
  else 'a'

def aStem (p : Phones) (a : Affix) : Phones :=
  match p.reverse with
  | 'a' :: xs => xs.reverse ++ [aReplacement a]
  | _ => p

theorem preserveOther (xs : Phones) (v : Char) (hv : v ≠ 'a') (a : Affix) :
    aStem (xs ++ [v]) a = xs ++ [v] := by
  simp [aStem]
  split
  · simp_all
  · rfl

-- coverage: 7.3.101 | verbalLength | Any short-a stem lengthens before a yañ-initial sārvadhātuka
theorem verbalLength (xs : Phones) (a : Affix) (sa : a.sarva = true)
    (start : a.first ∈ yanj) :
    aStem (xs ++ ['a']) a = xs ++ ['A'] := by
  have hn : a.kind ≠ .sup .pl := by
    simp [Affix.sarva] at sa
    rcases sa with h | h <;> simp [h]
  simp [aStem, aReplacement, sa, start, hn]

-- coverage: 7.3.102 | nominalLength | The same lengthening applies to yañ-initial singular and dual sup
theorem nominalLength (xs : Phones) (a : Affix) (n : Number) (hn : n ≠ .pl)
    (sup : a.kind = .sup n) (start : a.first ∈ yanj) :
    aStem (xs ++ ['a']) a = xs ++ ['A'] := by
  simp [aStem, aReplacement, sup, Kind.nominal, start, hn]

-- coverage: 7.3.103 | pluralJhal | Final a becomes e before any plural jhal-initial sup including the competing yañ case
theorem pluralJhal (xs : Phones) (a : Affix) (sup : a.kind = .sup .pl)
    (start : a.first ∈ jhal) :
    aStem (xs ++ ['a']) a = xs ++ ['e'] := by
  simp [aStem, aReplacement, sup, start]

theorem overlap : yanj.filter (fun c => jhal.contains c) = ['J','B'] := by decide

def withEnding (p : Phones) (a : Affix) : Phones := aStem p a ++ a.text

theorem shortAContrasts :
    let mi : Affix := { ti with first := 'm' }
    let bhyam : Affix := { kind := .sup .du, first := 'B', rest := "yAm".toList }
    let bhyas : Affix := { kind := .sup .pl, first := 'B', rest := "yas".toList }
    let su : Affix := { kind := .sup .pl, first := 's', rest := ['u'] }
    withEnding "paca".toList mi = "pacAmi".toList ∧
    withEnding "paca".toList tas = "pacatas".toList ∧
    withEnding "vfkza".toList bhyam = "vfkzAByAm".toList ∧
    withEnding "vfkza".toList bhyas = "vfkzeByas".toList ∧
    withEnding "vfkza".toList su = "vfkzesu".toList ∧
    withEnding "agni".toList bhyam = "agniByAm".toList ∧
    aStem "paca".toList {kind := .sarvaTin, first := 'D', rest := "vam".toList} =
      "paca".toList := by decide

end Panini.Batch.B175
