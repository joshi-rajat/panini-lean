import Std

/-!
# Action nouns and non-agent names, Aṣṭādhyāyī 3.3.44–63

Rows 1001–1020 of
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

Readings and example pairs are from the Kāśikāvṛtti on 3.3.18–19, 22–28,
35 and 44–64, including the glosses of vaṇijām and raśmi:
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
The Nyāsa explains the two different starting points for the options
under 3.3.50 and the accent-sensitive distinction between ac and ap:
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.50.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.58.htm
For vṛñ versus vṛṅ at 3.3.54 see the Nyāsa, 3.3.54:
https://sa.wikisource.org/wiki/काशिकाविवरणपञ्जिका/तृतीयोऽध्यायः/तृतीयः_पादः

This is a local selection procedure. A caller supplies a lexical root, at
most one preverb and a single intended reading, with no further special
context. The list gives alternatives *among the suffixes modelled here*.
Its order has no linguistic significance. Only a few neighbouring rules
needed for contrast are included. There is no general treatment of
competing rules, Vedic usage, other affixes (including lyuṭ at 3.3.44),
or the acceptability of arbitrary combinations of input features.
-/

namespace Panini.Batch.B051

/-- vrNy and vrNg are vṛñ and vṛṅ. gRR is gṝ, dr is dṛṅ.
The unmarked yu is the root of yauti. -/
inductive Root where
  | grah | vrNy | vrNg | shri | yu | puu | dru | ru | plu | bhuu
  | ji | nii | gRR | kr | dr | ci | gam | ad | vyadh | jap | svan | has | yam
  deriving DecidableEq, Repr

inductive Preverb where
  | bare | ava | ni | pra | pari | ud | aa | nis | sam | upa | vi | other
  deriving DecidableEq, Repr

/-- The consonant-final roots in this lexicon all have penultimate a. -/
inductive Rime where
  | i | ii | u | uu | shortR | longR | medialA (coda : String)
  deriving DecidableEq, Repr

def shape : Root → String × Rime
  | .grah => ("gr", .medialA "h")
  | .vrNy | .vrNg => ("v", .shortR)
  | .shri => ("śr", .i)
  | .yu => ("y", .u)
  | .puu => ("p", .uu)
  | .dru => ("dr", .u)
  | .ru => ("r", .u)
  | .plu => ("pl", .u)
  | .bhuu => ("bh", .uu)
  | .ji => ("j", .i)
  | .nii => ("n", .ii)
  | .gRR => ("g", .longR)
  | .kr => ("k", .shortR)
  | .dr => ("d", .shortR)
  | .ci => ("c", .i)
  | .gam => ("g", .medialA "m")
  | .ad => ("", .medialA "d")
  | .vyadh => ("vy", .medialA "dh")
  | .jap => ("j", .medialA "p")
  | .svan => ("sv", .medialA "n")
  | .has => ("h", .medialA "s")
  | .yam => ("y", .medialA "m")

inductive CordUse where
  | suspendBalance | controlHorses | other
  deriving DecidableEq, Repr

inductive Sense where
  | ordinary | curse | desireToObtain | sacrifice | wildRice | otherGrain
  | rain (due fell : Bool)
  | cord (use : CordUse) (userIsMerchant : Bool)
  | lightRay | cloak | contempt
  deriving DecidableEq, Repr

/-- ghan, na, inun denote ghañ, ṇa and inuṇ respectively. -/
inductive Affix where
  | ghan | ac | ap | na | inun
  deriving DecidableEq, Repr

/-- The three possible defaults before optionality and the 3.3.44 gate. -/
inductive Base where
  | ghan | ac | ap
  deriving DecidableEq, Repr

def Base.affix : Base → Affix
  | .ghan => .ghan
  | .ac => .ac
  | .ap => .ap

/-- 3.3.56–57 against the inherited ghañ. Short ṛ is distinct from ṝ. -/
def byEnding : Rime → Base
  | .i | .ii => .ac
  | .longR | .u | .uu => .ap
  | _ => .ghan

/-- Lexical ap under 3.3.58–59 and 61. The nis of niś-ci is a preverb. -/
def defaultOf (r : Root) (p : Preverb) : Base :=
  match r, p with
  | .grah, _ | .vrNy, _ | .vrNg, _ | .dr, _ | .ci, .nis | .gam, _ => .ap
  | .ad, q => if q = .bare then .ghan else .ap
  | .vyadh, .bare | .jap, .bare => .ap
  | _, _ => byEnding (shape r).2

/-- Interactions with 3.3.22–24, 26–28 and 35. In particular prefixed
ru starts with ghañ, while plu starts with ap. -/
def prior (r : Root) (p : Preverb) : Base :=
  match r, p with
  | .ru, q => if q = .bare then .ap else .ghan
  | .yu, .sam | .dru, .sam | .dru, .pra | .puu, .nis
  | .shri, .bare | .nii, .bare | .bhuu, .bare
  | .nii, .ava | .nii, .ud | .grah, .ud => .ghan
  | _, _ => defaultOf r p

inductive Change where
  | keep | forceGhan | addGhan | addAp | addNa
  deriving DecidableEq, Repr

/-- For 3.3.49 only simple ud is tested. The commentarial discussion
of sam-ud-śri is outside the single-preverb fragment. The ni + svan
case of 3.3.64 is included to avoid a false generalization of 3.3.62. -/
def change : Root → Preverb → Sense → Change
  | .grah, .ava, .curse | .grah, .ni, .curse
  | .grah, .pra, .desireToObtain | .grah, .pari, .sacrifice
  | .vrNy, .ni, .wildRice | .vrNg, .ni, .wildRice
  | .shri, .ud, _ | .yu, .ud, _ | .puu, .ud, _ | .dru, .ud, _ => .forceGhan
  | .ru, .aa, _ => .addAp
  | .plu, .aa, _
  | .grah, .ava, .rain true false
  | .grah, .pra, .cord .suspendBalance _
  | .grah, .pra, .cord .controlHorses _
  | .vrNy, .pra, .cloak | .bhuu, .pari, .contempt => .addGhan
  | .ad, .ni, _ => .addNa
  | .svan, .bare, _ | .has, .bare, _ | .svan, .ni, _
  | .yam, .bare, _ | .yam, .sam, _ | .yam, .upa, _
  | .yam, .ni, _ | .yam, .vi, _ => .addAp
  | _, _, _ => .keep

def extend (b : Base) (x : Affix) : List Affix :=
  if b.affix = x then [x] else [b.affix, x]

def combine (b : Base) : Change → List Affix
  | .keep => [b.affix]
  | .forceGhan => [.ghan]
  | .addGhan => extend b .ghan
  | .addAp => extend b .ap
  | .addNa => extend b .na

/-- Ordinary bhāva or a conventional non-agent name, without abhividhi. -/
def choices (r : Root) (p : Preverb) (s : Sense) : List Affix :=
  combine (prior r p) (change r p s)

theorem choices_sound (r : Root) (p : Preverb) (s : Sense) :
    let xs := choices r p s
    xs ≠ [] ∧ xs.Nodup ∧ xs.length ≤ 2 ∧ Affix.inun ∉ xs := by
  unfold choices
  generalize prior r p = b
  generalize change r p s = c
  cases b <;> cases c <;> decide

/-- A finite interpretation of pervasion. Each Boolean says whether the
action or quality extends to one part of the relevant whole. An empty
survey makes no assertion of totality. Role inputs separately distinguish
agency from the status of being a conventional name. -/
inductive Use where
  | action (parts : List Bool)
  | role (agent conventional : Bool)
  deriving DecidableEq, Repr

def select (r : Root) (p : Preverb) (s : Sense) : Use → List Affix
  | .action xs =>
    if xs ≠ [] ∧ false ∉ xs then [.inun] else choices r p s
  | .role false true => choices r p s
  | .role _ _ => []

-- coverage: 3.3.44 | pervasion_iff | In a finite nonempty whole, complete action coverage selects inuṇ and blocks ghañ among the modelled affixes.
theorem pervasion_iff (r : Root) (p : Preverb) (s : Sense) (xs : List Bool) :
    Affix.inun ∈ select r p s (.action xs) ↔ xs ≠ [] ∧ false ∉ xs := by
  have h := (choices_sound r p s).2.2.2
  simp only [select]
  split <;> simp_all

theorem complete_blocks_ghan (r : Root) (p : Preverb) (s : Sense)
    (n : Nat) :
    select r p s (.action (List.replicate (n + 1) true)) = [.inun] := by
  simp [select, List.replicate_succ]

theorem roles (r : Root) (p : Preverb) (s : Sense) (a c : Bool) :
    Affix.inun ∉ select r p s (.role a c) ∧
    (select r p s (.role a c) ≠ [] ↔ a = false ∧ c = true) := by
  have h := choices_sound r p s
  cases a <;> cases c <;> simp [select, h.1, h.2.2.2]

example : select .ru .sam .ordinary (.action [true, false]) = [.ghan] ∧
    select .ru .sam .ordinary (.action [true, true]) = [.inun] := by decide

/-!
## Checking the consequences of a suffix choice

A small IAST renderer checks the contrast between an a-grade and an
ā-grade in the Kāśikā's examples. It gives only the root plus the visible
a, omitting the preverb, boundary changes, inflection and accent. The
special stem ghas before ghañ and ap follows 2.4.38:
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.38.htm
The renderer has no rule for inuṇ. The suffix selector remains primary,
since ac and ap can give the same unaccented spelling.
-/

def postVocalic : Rime → String
  | .i | .ii => "y"
  | .u | .uu => "v"
  | .shortR | .longR => "r"
  | .medialA c => c

def render (r : Root) (a : Affix) : Option String :=
  if a = .inun then none else
  let parts := match r, a with
    | .ad, .ap | .ad, .ghan => ("gh", Rime.medialA "s")
    | _, _ => shape r
  let grade := if a = .ghan ∨ a = .na then "ā" else "a"
  some (parts.1 ++ grade ++ postVocalic parts.2 ++ "a")

def stems (r : Root) (p : Preverb) (s : Sense) : List String :=
  (choices r p s).filterMap (render r)

-- coverage: 3.3.45 | curses | For ava and ni with grah a curse replaces the ordinary ap by ghañ and lengthens the stem vowel.
theorem curses (p : Preverb) (h : p = .ava ∨ p = .ni) :
    choices .grah p .curse = [.ghan] ∧
    stems .grah p .curse = ["grāha"] ∧
    choices .grah p .ordinary = [.ap] ∧
    stems .grah p .ordinary = ["graha"] := by
  rcases h with rfl | rfl <;> decide

-- coverage: 3.3.46 | wishingToObtain | Desire to obtain forces ghañ for pra plus grah, unlike an ordinary reading or a sacrifice.
theorem wishingToObtain :
    choices .grah .pra .desireToObtain = [.ghan] ∧
    choices .grah .pra .ordinary = [.ap] ∧
    choices .grah .pra .sacrifice = [.ap] ∧
    stems .grah .pra .desireToObtain = ["grāha"] := by decide

-- coverage: 3.3.47 | sacrificialGrah | A sacrificial reading selects ghañ with pari plus grah, with ap in the ordinary control.
theorem sacrificialGrah :
    choices .grah .pari .sacrifice = [.ghan] ∧
    choices .grah .pari .ordinary = [.ap] ∧
    choices .grah .pari .desireToObtain = [.ap] ∧
    stems .grah .pari .sacrifice = ["grāha"] := by decide

-- coverage: 3.3.48 | wildRice | Both vṛ roots under ni take ghañ for wild rice, retaining ap for the ordinary reading.
theorem wildRice (r : Root) (h : r = .vrNy ∨ r = .vrNg) :
    choices r .ni .wildRice = [.ghan] ∧
    stems r .ni .wildRice = ["vāra"] ∧
    stems r .ni .ordinary = ["vara"] ∧
    choices r .ni .otherGrain = [.ap] := by
  rcases h with rfl | rfl <;> decide

-- coverage: 3.3.49 | simpleUd | With simple ud, śri, yu, pū and dru receive ghañ in place of ac or ap.
theorem simpleUd :
    (List.map (fun r => defaultOf r .ud) [.shri, .yu, .puu, .dru]) =
      [.ac, .ap, .ap, .ap] ∧
    (List.map (fun r => choices r .ud .ordinary) [.shri, .yu, .puu, .dru]) =
      [[.ghan], [.ghan], [.ghan], [.ghan]] ∧
    (List.map (fun r => stems r .ud .ordinary) [.shri, .yu, .puu, .dru]) =
      [["śrāya"], ["yāva"], ["pāva"], ["drāva"]] ∧
    choices .shri .pra .ordinary = [.ac] := by decide

-- coverage: 3.3.50 | aaAlternation | Ā yields both ghañ and ap for ru and plu despite opposite defaults.
theorem aaAlternation :
    prior .ru .aa = .ghan ∧ prior .plu .aa = .ap ∧
    choices .ru .aa .ordinary = [.ghan, .ap] ∧
    choices .plu .aa .ordinary = [.ap, .ghan] ∧
    stems .ru .aa .ordinary = ["rāva", "rava"] ∧
    stems .plu .aa .ordinary = ["plava", "plāva"] ∧
    choices .ru .upa .ordinary = [.ghan] ∧
    choices .plu .upa .ordinary = [.ap] := by decide

-- coverage: 3.3.51 | expectedRain | With ava plus grah, optional ghañ in the rain readings requires absent rain that was due.
theorem expectedRain (due fell : Bool) :
    choices .grah .ava (.rain due fell) =
      (if due = true ∧ fell = false then [.ap, .ghan] else [.ap]) ∧
    choices .grah .ni (.rain due fell) = [.ap] := by
  cases due <;> cases fell <;> decide

-- coverage: 3.3.52 | balanceCord | For pra plus grah the balance cord licenses both suffixes independently of its user's trade.
theorem balanceCord (merchant : Bool) :
    choices .grah .pra (.cord .suspendBalance merchant) = [.ap, .ghan] ∧
    choices .grah .pra (.cord .other merchant) = [.ap] ∧
    choices .grah .ava (.cord .suspendBalance merchant) = [.ap] := by
  cases merchant <;> decide

-- coverage: 3.3.53 | rein | Pra plus grah has the same option for a rein as for a balance cord, excluding a ray of light.
theorem rein (merchant : Bool) :
    choices .grah .pra (.cord .controlHorses merchant) = [.ap, .ghan] ∧
    stems .grah .pra (.cord .controlHorses merchant) = ["graha", "grāha"] ∧
    choices .grah .pra .lightRay = [.ap] := by
  cases merchant <;> decide

-- coverage: 3.3.54 | cloak | Pra plus vṛñ offers ghañ beside ap for the cloak sense, distinguishing vṛṅ.
theorem cloak :
    choices .vrNy .pra .cloak = [.ap, .ghan] ∧
    stems .vrNy .pra .cloak = ["vara", "vāra"] ∧
    choices .vrNy .pra .ordinary = [.ap] ∧
    choices .vrNg .pra .cloak = [.ap] ∧
    choices .vrNy .ni .cloak = [.ap] := by decide

-- coverage: 3.3.55 | contempt | Pari plus bhū in the sense of contempt admits both grades, with the ordinary reading restricted to ap.
theorem contempt :
    choices .bhuu .pari .contempt = [.ap, .ghan] ∧
    stems .bhuu .pari .contempt = ["bhava", "bhāva"] ∧
    choices .bhuu .pari .ordinary = [.ap] ∧
    choices .bhuu .pra .contempt = [.ap] := by decide

-- coverage: 3.3.56 | iClass | The regular ac default is exactly the short or long i class, before lexical and contextual exceptions.
theorem iClass (v : Rime) :
    byEnding v = .ac ↔ v = .i ∨ v = .ii := by
  cases v <;> simp [byEnding]

example : choices .ji .bare .ordinary = [.ac] ∧
    choices .nii .pra .ordinary = [.ac] ∧
    stems .ji .bare .ordinary = ["jaya"] ∧
    stems .nii .pra .ordinary = ["naya"] := by decide

-- coverage: 3.3.57 | uOrLongR | Regular ap takes both lengths of u and long ṝ, excluding short ṛ before lexical exceptions.
theorem uOrLongR (v : Rime) :
    byEnding v = .ap ↔ v = .u ∨ v = .uu ∨ v = .longR := by
  cases v <;> simp [byEnding]

example : stems .yu .bare .ordinary = ["yava"] ∧
    stems .puu .bare .ordinary = ["pava"] ∧
    stems .gRR .bare .ordinary = ["gara"] ∧
    choices .kr .bare .ordinary = [.ghan] := by decide

-- coverage: 3.3.58 | lexicalAp | Bare grah, both vṛ roots, dṛ and gam select ap. Nis plus ci overrides ac even with the same unaccented root part.
theorem lexicalAp (p : Preverb) :
    (List.map (fun r => choices r .bare .ordinary) [.grah, .vrNy, .vrNg, .dr, .gam]) =
      [[.ap], [.ap], [.ap], [.ap], [.ap]] ∧
    choices .ci p .ordinary = (if p = .nis then [.ap] else [.ac]) ∧
    stems .ci p .ordinary = ["caya"] := by
  constructor
  · decide
  · cases p <;> decide

-- coverage: 3.3.59 | prefixedAd | For ordinary ad every preverb supplies ap, including ni. Bare ad instead has ghañ.
theorem prefixedAd (p : Preverb) :
    (Affix.ap ∈ choices .ad p .ordinary ↔ p ≠ .bare) ∧
    (Affix.ghan ∈ choices .ad p .ordinary ↔ p = .bare) := by
  cases p <;> decide

example : stems .ad .vi .ordinary = ["ghasa"] ∧
    stems .ad .pra .ordinary = ["ghasa"] ∧
    stems .ad .bare .ordinary = ["ghāsa"] := by decide

-- coverage: 3.3.60 | niAd | Among single preverbs of ad only ni adds ṇa, preserving ap and giving two different root allomorphs.
theorem niAd (p : Preverb) :
    (Affix.na ∈ choices .ad p .ordinary ↔ p = .ni) ∧
    choices .ad .ni .ordinary = [.ap, .na] ∧
    stems .ad .ni .ordinary = ["ghasa", "āda"] := by
  constructor
  · cases p <;> decide
  · decide

-- coverage: 3.3.61 | bareVyadhJap | The ordinary vyadh and jap contrast replaces ghañ by ap precisely without a preverb.
theorem bareVyadhJap (r : Root) (p : Preverb) (h : r = .vyadh ∨ r = .jap) :
    choices r p .ordinary = (if p = .bare then [.ap] else [.ghan]) := by
  rcases h with rfl | rfl <;> cases p <;> decide

example : stems .vyadh .bare .ordinary = ["vyadha"] ∧
    stems .vyadh .aa .ordinary = ["vyādha"] ∧
    stems .jap .bare .ordinary = ["japa"] ∧
    stems .jap .upa .ordinary = ["jāpa"] := by decide

-- coverage: 3.3.62 | bareSvanHas | Bare svan and has have optional ap with ghañ retained, unlike the pra controls.
theorem bareSvanHas (r : Root) (h : r = .svan ∨ r = .has) :
    choices r .bare .ordinary = [.ghan, .ap] ∧
    choices r .pra .ordinary = [.ghan] ∧
    stems r .bare .ordinary = [((shape r).1 ++ "ā" ++ postVocalic (shape r).2 ++ "a"),
      ((shape r).1 ++ "a" ++ postVocalic (shape r).2 ++ "a")] := by
  rcases h with rfl | rfl <;> decide

example : stems .svan .bare .ordinary = ["svāna", "svana"] ∧
    stems .has .bare .ordinary = ["hāsa", "hasa"] ∧
    stems .svan .ni .ordinary = ["svāna", "svana"] := by decide

-- coverage: 3.3.63 | yamOptions | Yam retains the bare option and extends optional ap to sam, upa, ni and vi in the single-preverb model.
theorem yamOptions (p : Preverb) :
    let eligible := p ∈ [Preverb.bare, .sam, .upa, .ni, .vi]
    choices .yam p .ordinary = (if eligible then [.ghan, .ap] else [.ghan]) ∧
    stems .yam p .ordinary = (if eligible then ["yāma", "yama"] else ["yāma"]) := by
  cases p <;> decide

/-- For every root and sense an optional operation keeps the prior suffix.
Only the forcing operation may remove it. -/
theorem optional_preserves (r : Root) (p : Preverb) (s : Sense)
    (h : change r p s ≠ .forceGhan) :
    (prior r p).affix ∈ choices r p s := by
  unfold choices
  generalize prior r p = b
  generalize change r p s = c at *
  cases c <;> cases b <;> first | contradiction | decide

end Panini.Batch.B051
