import Std

/-!
# Possessive yus and the first prāgdiśīya derivatives

These are the analyses of 5.2.140 and 5.3.1–19 in the Kāśikā-vṛtti.
The input provides an analysed lexeme, case and interpretation. A list gives
the derived alternatives in this fragment only. The optional retention of the
original inflected word, accents, and paradigms are outside the model.
An empty list need not mean ungrammatical Sanskrit. For instance, the temporal
branch only collects additions of 5.3.15–19, before the extensions in 20–21.

Sources (Kāśikā, with Nyāsa and the Kaumudī notes on the same pages)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.140.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.1.htm
  through https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.19.htm
* Supporting pronoun stem rules 7.2.102–105, especially
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.104.htm
* Numbering from rows 2161–2180 of
  https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

Surface strings are unaccented IAST. The cited forms of yus are masculine
nominative singular. Final s of tas appears as ḥ at pause. No general sandhi
algorithm or underlying derivation of marker deletion is claimed.
-/

namespace Panini.Batch.B109

/-- A small lexicon distinguishing homophones by sense. The two readings
of aham and of bahu follow the Kāśikā on 5.2.140 and 5.3.2 respectively. -/
inductive Base where
  | ego | speaker | shubham
  | sarva | eka | anya | yad | tad | idam | etad | dvi | kim
  | bahuCount | bahuMass | tree | pari | abhi
  deriving DecidableEq, Repr

def Base.text : Base → String
  | .ego | .speaker => "aham"
  | .shubham => "śubham"
  | .sarva => "sarva"
  | .eka => "eka"
  | .anya => "anya"
  | .yad => "yad"
  | .tad => "tad"
  | .idam => "idam"
  | .etad => "etad"
  | .dvi => "dvi"
  | .kim => "kim"
  | .bahuCount | .bahuMass => "bahu"
  | .tree => "vṛkṣa"
  | .pari => "pari"
  | .abhi => "abhi"

/-- Sample of the sarvādi list. The input speaker is the inflected
first-person aham, not the prātipadika asmad. -/
def Base.sarvanama (b : Base) : Bool :=
  b ∈ [Base.sarva, .eka, .anya, .yad, .tad, .idam, .etad, .dvi, .kim]

/-- kim is separately named because the dv(y)ādi exclusion would catch it. -/
def eligible (b : Base) : Bool :=
  b == .kim || b == .bahuCount ||
    (b.sarvanama && !(b == .dvi || b == .kim))

inductive Affix where
  | yus | tasil | tral | ha | atSuffix | da | rhil | dhuna | danim
  | thamu | astati | tasi
  deriving DecidableEq, Repr

/-- Pāda and first pertinent rule in adhyāya 5. thamu supplies the
th-initial environment in 5.3.4. astāti and tasi test the limits of 5.3.1. -/
def Affix.origin : Affix → Nat × Nat
  | .yus => (2, 140)
  | .tasil => (3, 7)
  | .tral => (3, 10)
  | .ha => (3, 11)
  | .atSuffix => (3, 12)
  | .da => (3, 15)
  | .rhil => (3, 16)
  | .dhuna => (3, 17)
  | .danim => (3, 18)
  | .thamu => (3, 24)
  | .astati => (3, 27)
  | .tasi => (4, 44)

def Affix.vibhakti (a : Affix) : Bool :=
  a.origin.1 == 3 && a.origin.2 < 27

/-- Segmenting the visible part distinguishes th from t and dh from d. -/
def Affix.sounds : Affix → List String
  | .yus => ["y", "u", "ḥ"]
  | .tasil | .tasi => ["t", "a", "ḥ"]
  | .tral => ["t", "r", "a"]
  | .ha => ["h", "a"]
  | .atSuffix => ["a"]
  | .da => ["d", "ā"]
  | .rhil => ["r", "h", "i"]
  | .dhuna => ["dh", "u", "n", "ā"]
  | .danim => ["d", "ā", "n", "ī", "m"]
  | .thamu => ["th", "a", "m"]
  | .astati => ["a", "s", "t", "ā", "t"]

/-- 5.3.8 is an operation on a pre-existing affix. For tasi the caller
supplies the result of 5.4.44 or 45, whose conditions are external. -/
def replaceTasi (b : Base) (a : Affix) : Affix :=
  if a == .tasi && eligible b then .tasil else a

/-- Apply the prāgdiśīya substitutions to an already chosen affix.
For adhunā we use the Kāśikā's exceptional a + dhunā analysis (5.3.17).
For etad the r/th extension follows the Kāśikā's yogavibhāga at 5.3.5.
The pinned 5.3.5 reads एतदोऽन्, the Kāśikā एतदोऽश्. We test the
visible a in ataḥ and atra without deciding the marker reading. -/
def stems (b : Base) (a : Affix) : List String :=
  if !a.vibhakti then [b.text] else
    let first := a.sounds.headD ""
    match b with
    | .idam | .etad =>
        if first = "r" then ["eta"]
        else if first = "th" then ["it"]
        else if b = .etad ∨ a = .dhuna then ["a"]
        else ["i"]
    | .sarva => if first = "d" then [b.text, "sa"] else [b.text]
    | .kim =>
        if a = .atSuffix then ["kva"]
        else if first = "t" ∨ first = "h" then ["ku"]
        else ["ka"]
    | .tad => ["ta"]
    | .yad => ["ya"]
    | _ => [b.text]

/-- Render a final m as anusvāra before yus. -/
def beforeYus (s : String) : String :=
  match s.toList.reverse with
  | 'm' :: rest => String.mk (rest.reverse ++ ['ṃ'])
  | _ => s

/-- The local junctions needed for kva + a and final m before yus. -/
def joinForm (a : Affix) (stem : String) : String :=
  if a = .atSuffix ∧ stem = "kva" then stem
  else
    let left := if a = .yus then beforeYus stem else stem
    left ++ String.join a.sounds

/-- Rendering is separate from licensing. For example, thamu can be
supplied here to test the substitution rule without adding 5.3.24. -/
def render (b : Base) (input : Affix) : List String :=
  let a := replaceTasi b input
  (stems b a).map (joinForm a)

inductive Register where
  | ordinary | vedic
  deriving DecidableEq, Repr

inductive Extent where
  | allSides | bothSides | other
  deriving DecidableEq, Repr

inductive OtherCase where
  | nominative | accusative | instrumental | dative
  deriving DecidableEq, Repr

inductive Use where
  | possession
  | ablative
  | particle (extent : Extent)
  | place (register : Register)
  | other (c : OtherCase) (withBhavat : Bool)
  | time
  deriving DecidableEq, Repr

/-- Locative of place. For kim we adopt the reading that also admits
tral, discussed in the Kāśikā and Laghu-siddhānta-kaumudī at 5.3.12.
The Vedic extension of 5.3.13 is additive. -/
def localAffixes (b : Base) (r : Register) : List Affix :=
  if !eligible b then [] else
  if b = .idam then [.ha]
  else if b = .kim then [.atSuffix, .tral] ++ (if r = .vedic then [.ha] else [])
  else [.tral]

/-- Only locatives of time reach this branch. The dā of 5.3.19
already occurs under 5.3.15 and is collected once. -/
def temporalAffixes (b : Base) : List Affix :=
  let basic : List Affix :=
    if b ∈ [Base.sarva, .eka, .anya, .kim, .yad, .tad] then [.da] else []
  let nowForms : List Affix := if b = .idam then [.rhil, .dhuna] else []
  let extended : List Affix := if b = .idam ∨ b = .tad then [.danim] else []
  basic ++ nowForms ++ extended

/-- Nonlocal cases are deliberately confined to tad with bhavat
(5.3.14). The four case values determine the companion's inflection. -/
def choose (b : Base) : Use → List Affix
  | .possession => if b = .ego ∨ b = .shubham then [.yus] else []
  | .ablative => if eligible b then [.tasil] else []
  | .particle e =>
      if (b = .pari ∧ e = .allSides) ∨ (b = .abhi ∧ e = .bothSides)
      then [.tasil] else []
  | .place r => localAffixes b r
  | .other _ withBhavat => if b == .tad && withBhavat then [.tasil, .tral] else []
  | .time => temporalAffixes b

def forms (b : Base) (u : Use) : List String :=
  (choose b u).flatMap (render b)

def OtherCase.bhavat : OtherCase → String
  | .nominative => "bhavān"
  | .accusative => "bhavantam"
  | .instrumental => "bhavatā"
  | .dative => "bhavate"

/-- In just these phrases, tataḥ before bh- surfaces as tato. -/
def honorific (c : OtherCase) : List String :=
  (forms .tad (.other c true)).map fun s =>
    (if s = "tataḥ" then "tato" else s) ++ " " ++ c.bhavat

/-! ## Checks of lexical gating, classification and substitution -/

/-- A witness for each output consists of a licensed input affix and
one of the stems for the affix after any tasi replacement. -/
theorem derivationWitness (b : Base) (u : Use) (word : String) :
    word ∈ forms b u ↔ ∃ a ∈ choose b u, ∃ s ∈ stems b (replaceTasi b a),
      joinForm (replaceTasi b a) s = word := by
  simp [forms, render]

theorem stemsNonempty (b : Base) (a : Affix) : stems b a ≠ [] := by
  unfold stems
  split
  · simp
  · cases b <;> simp <;> repeat' first | split | simp

/-- An empty set of results is entirely explained at the affix-selection
stage. No allomorph or junction in the renderer discards a selection. -/
theorem noSilentLoss (b : Base) (u : Use) :
    forms b u = [] ↔ choose b u = [] := by
  unfold forms
  cases choose b u with
  | nil => simp
  | cons a more => simp [render, stemsNonempty]

-- coverage: 5.2.140 | possessiveYus | Possessive readings of aham and śubham in the masculine nominative singular, excluding personal aham
theorem possessiveYus (b : Base) :
    (forms b .possession ≠ [] ↔ b = .ego ∨ b = .shubham) ∧
    forms .ego .possession = ["ahaṃyuḥ"] ∧
    forms .shubham .possession = ["śubhaṃyuḥ"] ∧
    Base.ego.text = Base.speaker.text ∧ forms .speaker .possession = [] := by
  constructor
  · cases b <;> decide
  · decide

-- coverage: 5.3.1 | vibhaktiWindow | The section before astāti in this affix inventory licenses pronoun stem changes, with boundary controls
theorem vibhaktiWindow (a : Affix) :
    (a.vibhakti = true ↔ a ≠ .yus ∧ a ≠ .astati ∧ a ≠ .tasi) ∧
    (stems .kim a ≠ [Base.kim.text] ↔ a.vibhakti = true) := by
  cases a <;> decide

-- coverage: 5.3.2 | sharedEligibility | Ablative and spatial locative agree on the same sample, including counted bahu, kim and the dvi exclusion
theorem sharedEligibility (b : Base) (r : Register) :
    let accepted := b ∈ [Base.sarva, .eka, .anya, .yad, .tad, .idam, .etad, .kim, .bahuCount]
    (forms b .ablative ≠ [] ↔ accepted) ∧
    (forms b (.place r) ≠ [] ↔ accepted) := by
  simp only [ne_eq, noSilentLoss]
  cases b <;> cases r <;> decide

theorem homophoneControl :
    Base.bahuCount.text = Base.bahuMass.text ∧
    forms .bahuCount .ablative = ["bahutaḥ"] ∧
    forms .bahuMass .ablative = [] ∧
    forms .dvi (.place .ordinary) = [] ∧ forms .tree .ablative = [] := by decide

-- coverage: 5.3.3 | idamDefault | Whole-stem i before tasil, ha and dānīm, with classified exceptions in the finite inventory
theorem idamDefault (a : Affix) (h : a.vibhakti = true)
    (hr : a ≠ .rhil) (ht : a ≠ .thamu) (hd : a ≠ .dhuna) :
    stems .idam a = ["i"] := by
  cases a <;> first | rfl | contradiction | cases h

-- coverage: 5.3.4 | orderedReplacements | The r and th onsets of rhil and thamu override i in opposite ways
theorem orderedReplacements :
    render .idam .rhil = ["etarhi"] ∧ render .idam .thamu = ["ittham"] ∧
    render .idam .tasil = ["itaḥ"] := by decide

-- coverage: 5.3.5 | etadOutputs | Visible replacement a in the ablative and spatial locative without a choice of marker reading
theorem etadOutputs (r : Register) :
    forms .etad .ablative = ["ataḥ"] ∧ forms .etad (.place r) = ["atra"] ∧
    forms .etad .ablative ≠ forms .idam .ablative := by
  cases r <;> decide

-- coverage: 5.3.6 | optionalSarva | Both sarva and sa before temporal dā, with unchanged sarva before tral and tasil
theorem optionalSarva :
    forms .sarva .time = ["sarvadā", "sadā"] ∧
    forms .sarva (.place .ordinary) = ["sarvatra"] ∧
    forms .sarva .ablative = ["sarvataḥ"] := by decide

/-! ## Case, interpretation and register -/

-- coverage: 5.3.7 | ablativeTasil | Each eligible ablative has exactly one taddhita option tasil in this fragment
theorem ablativeTasil (b : Base) (h : eligible b = true) :
    choose b .ablative = [.tasil] ∧ forms b .ablative = render b .tasil := by
  simp [forms, choose, h]

-- coverage: 5.3.8 | reclassifyTasi | Prelicensed tasi keeps its visible sounds and gains vibhakti status exactly on eligible bases
theorem reclassifyTasi (b : Base) :
    (replaceTasi b .tasi).sounds = Affix.tasi.sounds ∧
    (replaceTasi b .tasi).vibhakti = eligible b ∧
    (eligible b = true → render b .tasi = forms b .ablative) := by
  cases b <;> decide

theorem pronounAfterReplacement :
    stems .kim .tasi = ["kim"] ∧ render .kim .tasi = ["kutaḥ"] ∧
    render .yad .tasi = ["yataḥ"] ∧ render .tad .tasi = ["tataḥ"] ∧
    replaceTasi .tree .tasi = .tasi := by decide

-- coverage: 5.3.9 | sidedParticles | Pari in the all-sides sense and abhi in the both-sides sense alone yield the two particle forms
theorem sidedParticles (e : Extent) :
    (forms .pari (.particle e) = ["paritaḥ"] ↔ e = .allSides) ∧
    (forms .abhi (.particle e) = ["abhitaḥ"] ↔ e = .bothSides) ∧
    forms .pari .ablative = [] ∧ forms .abhi .ablative = [] := by
  cases e <;> decide

-- coverage: 5.3.10 | spatialTral | Spatial tral available on the sampled eligible bases except idam, including kim on the optional reading
theorem spatialTral (b : Base) (r : Register) :
    .tral ∈ choose b (.place r) ↔ eligible b = true ∧ b ≠ .idam := by
  cases b <;> cases r <;> decide

-- coverage: 5.3.11 | spatialIdam | Ha displaces tral in the spatial locative of idam
theorem spatialIdam (r : Register) :
    choose .idam (.place r) = [.ha] ∧ forms .idam (.place r) = ["iha"] ∧
    .tral ∉ choose .idam (.place r) := by
  cases r <;> decide

-- coverage: 5.3.12 | spatialKim | Kva by at alongside kutra in the ordinary spatial locative on the Kaumudī reading
theorem spatialKim :
    choose .kim (.place .ordinary) = [.atSuffix, .tral] ∧
    forms .kim (.place .ordinary) = ["kva", "kutra"] ∧
    forms .kim .ablative = ["kutaḥ"] := by decide

-- coverage: 5.3.13 | vedicHa | The extra Vedic spatial option is kuha for kim, preserving the ordinary choices
theorem vedicHa (b : Base) :
    forms b (.place .vedic) =
      forms b (.place .ordinary) ++ (if b = .kim then ["kuha"] else []) := by
  cases b <;> decide

-- coverage: 5.3.14 | otherCaseBhavat | Tato and tatra with four inflections of bhavat, blocked in the plain other-case branch
theorem otherCaseBhavat (c : OtherCase) :
    honorific c = ["tato " ++ c.bhavat, "tatra " ++ c.bhavat] ∧
    forms .tad (.other c false) = [] ∧
    .da ∉ choose .tad (.other c true) := by
  cases c <;> decide

/-! ## The temporal locative through 5.3.19 -/

-- coverage: 5.3.15 | temporalDa | Exact six temporal dā bases in the sample with displacement of spatial tral and at
theorem temporalDa (b : Base) :
    (.da ∈ choose b .time ↔ b = .sarva ∨ b = .eka ∨ b = .anya ∨
      b = .kim ∨ b = .yad ∨ b = .tad) ∧
    .da ∉ choose b (.place .ordinary) ∧
    .tral ∉ choose b .time ∧ .atSuffix ∉ choose b .time := by
  cases b <;> decide

theorem temporalOutputs :
    forms .eka .time = ["ekadā"] ∧ forms .anya .time = ["anyadā"] ∧
    forms .kim .time = ["kadā"] ∧ forms .yad .time = ["yadā"] := by decide

-- coverage: 5.3.16 | temporalRhil | In this temporal fragment rhil yields etarhi for idam and displaces spatial ha
theorem temporalRhil (b : Base) :
    ("etarhi" ∈ forms b .time ↔ b = .idam) ∧
    .ha ∉ choose b .time ∧ .rhil ∉ choose b (.place .ordinary) := by
  cases b <;> decide

-- coverage: 5.3.17 | exceptionalAdhuna | Kāśikā analysis a plus dhunā in the temporal idam branch, excluding the regular i stem
theorem exceptionalAdhuna (b : Base) :
    ("adhunā" ∈ forms b .time ↔ b = .idam) ∧ "idhunā" ∉ forms b .time := by
  cases b <;> decide

-- coverage: 5.3.18 | additionalDanim | Dānīm on regular i adds idānīm without suppressing either earlier temporal alternative
theorem additionalDanim :
    forms .idam .time = ["etarhi", "adhunā", "idānīm"] ∧
    "idānīm" ∉ forms .idam (.place .ordinary) := by decide

-- coverage: 5.3.19 | tadAlternatives | Temporal tad adds dānīm and retains dā once, without extending idam-specific dhunā
theorem tadAlternatives :
    choose .tad .time = [.da, .danim] ∧
    forms .tad .time = ["tadā", "tadānīm"] ∧
    forms .tad (.place .ordinary) = ["tatra"] ∧
    .dhuna ∉ choose .tad .time := by decide

end Panini.Batch.B109
