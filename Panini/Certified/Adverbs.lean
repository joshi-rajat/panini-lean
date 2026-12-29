import Panini.RuleExact
import Panini.Batch.B008
import Panini.Batch.B084
import Panini.Batch.B109
import Panini.Batch.B110

/-!
# Local derivations before the direction section

A query asks whether the named rule contributes a proposed output. A negative
answer can leave another rule applicable to exactly the same input. In
particular the option of using the analytic phrase (4.1.82, Kāśikā on
5.3.1) is external to a query for a derived form. General provisions are
identified as defaults before exceptions. Word results are unaccented
citation forms at pause, with the local junctions of B109 and B110.

The host type extends the finite lexicon of B109 to the full partition
relevant to 5.3.2. A named pronoun represents its sarvanāman use. Any use
without the relevant designation is distinguished upstream. The remaining
sarvanāman stems are partitioned by membership in the dvyādi group.
The residual class includes every other lexeme. The two senses of bahu
follow the numerical restriction in the commentary.
-/

namespace Panini.Certified.Adverbs

open Batch
open B084 (Case)
open B109 (Base Affix Register Extent)

structure Query (X Y : Type) where
  input : X
  proposed : Y

variable {X Y : Type}

def test [DecidableEq Y] (f : X → List Y) (q : Query X Y) : Bool :=
  decide (q.proposed ∈ f q.input)

theorem test_iff [DecidableEq Y] (f : X → List Y) (q : Query X Y) :
    test f q = true ↔ q.proposed ∈ f q.input := by simp [test]

def gate (b : Bool) (ys : List Y) : List Y := if b then ys else []

theorem mem_gate {y : Y} {b : Bool} {ys : List Y} :
    y ∈ gate b ys ↔ b = true ∧ y ∈ ys := by cases b <;> simp [gate]

inductive Host where
  | named (b : Base)
  | furtherDvyadi
  | furtherPronoun
  | residual
  deriving DecidableEq, Repr

def allowed : Host → Bool
  | .named b => B109.eligible b
  | .furtherPronoun => true
  | _ => false

def inherited (h : Host) : Prop :=
  h = .named .kim ∨ h = .named .bahuCount ∨
  h ∈ [.named .sarva, .named .eka, .named .anya, .named .yad, .named .tad,
       .named .idam, .named .etad, .furtherPronoun]

theorem allowed_iff (h : Host) : allowed h = true ↔ inherited h := by
  unfold inherited
  cases h with
  | named b => cases b <;> decide
  | _ => decide

/-! Scope and stem operations of the opening section.

For 5.3.1 the source of a proposed affix is distinct from its
phonological shape. An earlier tasi is outside the section, while the
tasil substituted for it is inside. Extend B109's inventory by the
two other manner endings and every suffix analysis discussed for
5.3.22. The latter are identified by their fixed formations, without
choosing a reading of each marker. The residual constructor covers
all remaining taddhita affixes elsewhere in the grammar. The
designation queried here concerns this prescription alone.

The general base restriction of 5.3.2 is an inherited condition
before the rules that name their own stems. The subsequent substitution
rules take an already identified following suffix as input. They test
the environment for that operation, independently of the separate
question of how to license the suffix. For example, 5.3.17 stipulates
a special combination as a whole. Its realization appears below.
-/

inductive FixedSeries where
  | sadyas | parut | parari | aisamas | paredyavi | adya | edyus
  deriving DecidableEq, Repr

inductive Tail where
  | known (a : Affix)
  | fixed (f : FixedSeries)
  | thaal | thaa
  | elsewhere
  deriving DecidableEq, Repr

def beforeDirection : Tail → Bool
  | .known a => a.vibhakti
  | .elsewhere => false
  | _ => true

def inSection : Tail → Prop
  | .known a => a ∈ [Affix.tasil, .tral, .ha, .atSuffix, .da, .rhil, .dhuna, .danim, .thamu]
  | .fixed _ | .thaal | .thaa => True
  | .elsewhere => False

theorem scope_iff (t : Tail) : beforeDirection t = true ↔ inSection t := by
  cases t with
  | known a => cases a <;> unfold inSection <;> decide
  | _ => simp [beforeDirection, inSection]

inductive Designation where
  | vibhakti | other
  deriving DecidableEq, Repr

def designate (t : Tail) : List Designation :=
  gate (beforeDirection t) [.vibhakti]

-- coverage: 5.3.1 | exactVibhakti | The vibhakti designation by this rule covers the complete affix series from tasil through Vedic thā
-- reading: 5.3.1 | exactVibhakti | Kāśikā, The limit is the mention of direction words in 5.3.27, with the suffix analyses of the fixed calendar forms in 5.3.22 | Identity and origin of a taddhita affix, including the distinction between an earlier tasi and substituted tasil | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactVibhakti : RuleExact "5.3.1" (test designate)
    (fun q => inSection q.input ∧ q.proposed = .vibhakti) := by
  refine ⟨?_, ⟨⟨.thaa, .vibhakti⟩, rfl⟩, ⟨⟨.known .astati, .vibhakti⟩, rfl⟩⟩
  intro q
  simp [test_iff, designate, mem_gate, scope_iff]

def inheritedGate (p : Host × Tail) : Bool :=
  beforeDirection p.2 && allowed p.1

-- coverage: 5.3.2 | exactBaseScope | The inherited base restriction covers kim, counting bahu and the sarvanāman class excluding dvyādi before the direction boundary
-- reading: 5.3.2 | exactBaseScope | Kāśikā, Kim is restored expressly, mass bahu is excluded, this is the general restriction before individual rules supply their own bases or senses | Analysed lexical identity, numerical sense, sarvanāman and dvyādi status and the taddhita suffix concerned | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactBaseScope : RuleExact "5.3.2" inheritedGate
    (fun p => inSection p.2 ∧ inherited p.1) := by
  refine ⟨?_, ⟨(.named .kim, .known .tasil), rfl⟩, ⟨(.named .bahuMass, .known .tral), rfl⟩⟩
  intro q
  simp [inheritedGate, scope_iff, allowed_iff]

/-- Initial segments are units, so dh is distinct from d.
The two manner additions begin with th, unlike tasil and tral. -/
def initial : Tail → String
  | .known a => a.sounds.headD ""
  | .thaal | .thaa => "th"
  | .fixed .sadyas | .fixed .adya => "d"
  | .fixed .aisamas => "s"
  | .fixed .parut => "u"
  | .fixed .parari => "ā"
  | .fixed .paredyavi | .fixed .edyus => "e"
  | .elsewhere => ""

def defaultStem (b : Base) (replacement : String) (p : Host × Tail) : List String :=
  gate (beforeDirection p.2 && p.1 == .named b) [replacement]

-- coverage: 5.3.3 | exactIdamDefault | Idam has the default whole-stem replacement i before the pre-direction series
-- reading: 5.3.3 | exactIdamDefault | Kāśikā, Iś before applying the r and th exceptions of 5.3.4 or any fixed formations | Identified lexical stem and following affix, output after marker removal | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactIdamDefault : RuleExact "5.3.3" (test (defaultStem .idam "i"))
    (fun q => q.input.1 = .named .idam ∧ inSection q.input.2 ∧ q.proposed = "i") := by
  refine ⟨?_, ⟨⟨(.named .idam, .known .ha), "i"⟩, rfl⟩,
    ⟨⟨(.named .idam, .known .astati), "i"⟩, rfl⟩⟩
  intro q
  simp [test_iff, defaultStem, mem_gate, scope_iff, and_assoc, and_left_comm]

def specialStem (p : Host × Tail) : List String :=
  let pairs := (B008.assign ["r", "th"] ["eta", "it"]).getD []
  gate (p.1 == .named .idam && beforeDirection p.2)
    ((pairs.filter (·.1 == initial p.2)).map Prod.snd)

def specialReading (q : Query (Host × Tail) String) : Prop :=
  q.input.1 = .named .idam ∧
    ((q.input.2 = .known .rhil ∧ q.proposed = "eta") ∨
     ((q.input.2 = .known .thamu ∨ q.input.2 = .thaal ∨ q.input.2 = .thaa) ∧
       q.proposed = "it"))

-- coverage: 5.3.4 | exactIdamSpecial | The r and th initials select eta and it respectively in place of regular i for idam
-- reading: 5.3.4 | exactIdamSpecial | Kāśikā, Ordered whole-stem substitutions restricted to the pre-direction affixes, conditioning separate from licensing the following suffix | Analysed base and following taddhita identity and initial segment, after marker removal | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
-- connects: Panini.Batch.B008 | Panini.Batch.B109 | exactIdamSpecial | Pairing the two initials with the replacements and looking up the initial of an analysed affix
theorem exactIdamSpecial : RuleExact "5.3.4" (test specialStem) specialReading := by
  refine ⟨?_, ⟨⟨(.named .idam, .known .rhil), "eta"⟩, rfl⟩,
    ⟨⟨(.named .idam, .known .tasil), "it"⟩, rfl⟩⟩
  rintro ⟨⟨h,t⟩,w⟩
  have pairs : (B008.assign ["r", "th"] ["eta", "it"]).getD [] =
      [("r", "eta"), ("th", "it")] := by rfl
  cases t with
  | known a =>
    cases a <;> simp [test_iff, specialStem, mem_gate, pairs, specialReading,
      beforeDirection, initial, Affix.sounds, Affix.vibhakti, Affix.origin]
  | fixed f =>
    cases f <;> simp [test_iff, specialStem, mem_gate, pairs, specialReading,
      beforeDirection, initial]
  | _ => simp [test_iff, specialStem, mem_gate, pairs, specialReading,
      beforeDirection, initial]

/- The pinned text reads an, while the Kāśikā has aś. Only the
shared visible substitute a is asserted. The supplementary splitting
of the rule to introduce the r and th exception for etad is separate
from this general prescription. -/
-- coverage: 5.3.5 | exactEtadDefault | Etad has the visible default replacement a before the pre-direction suffixes
-- reading: 5.3.5 | exactEtadDefault | Kāśikā, The aś reading agrees in the visible substitute with pinned an, before the supplementary r and th extension | Analysed base and following affix, output after marker removal | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactEtadDefault : RuleExact "5.3.5" (test (defaultStem .etad "a"))
    (fun q => q.input.1 = .named .etad ∧ inSection q.input.2 ∧ q.proposed = "a") := by
  refine ⟨?_, ⟨⟨(.named .etad, .known .tral), "a"⟩, rfl⟩,
    ⟨⟨(.named .idam, .known .tral), "a"⟩, rfl⟩⟩
  intro q
  simp [test_iff, defaultStem, mem_gate, scope_iff, and_assoc, and_left_comm]

def sarvaOptions (p : Host × Tail) : List String :=
  gate (p.1 == .named .sarva && beforeDirection p.2 && initial p.2 == "d")
    [Base.sarva.text, "sa"]

def sarvaReading (q : Query (Host × Tail) String) : Prop :=
  q.input.1 = .named .sarva ∧
    (q.input.2 = .known .da ∨ q.input.2 = .known .danim ∨
     q.input.2 = .fixed .sadyas ∨ q.input.2 = .fixed .adya) ∧
    (q.proposed = "sarva" ∨ q.proposed = "sa")

-- coverage: 5.3.6 | exactSarvaOption | Before a d-initial pre-direction suffix sarva admits both full sarva and reduced sa
-- reading: 5.3.6 | exactSarvaOption | Kāśikā, The condition is plain d and excludes dh, the option is a substitution environment and grants no affix to a new base | Identified stem and following affix with its initial, independent of upstream licensing of a particular combination | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactSarvaOption : RuleExact "5.3.6" (test sarvaOptions) sarvaReading := by
  refine ⟨?_, ⟨⟨(.named .sarva, .known .da), "sa"⟩, rfl⟩,
    ⟨⟨(.named .sarva, .known .dhuna), "sa"⟩, rfl⟩⟩
  intro q
  have cond (t : Tail) : (beforeDirection t = true ∧ initial t = "d") ↔
      t = .known .da ∨ t = .known .danim ∨ t = .fixed .sadyas ∨ t = .fixed .adya := by
    cases t with
    | known a => cases a <;> decide
    | fixed f => cases f <;> decide
    | _ => decide
  simp only [test_iff, sarvaOptions, mem_gate, Bool.and_eq_true, beq_iff_eq, sarvaReading]
  conv =>
    lhs
    lhs
    rw [and_assoc, cond]
  simp [Base.text, and_assoc]

def fromAblative (p : Host × Case) : List Affix :=
  gate (p.2 == .abl && allowed p.1) [.tasil]

def ablativeLicense (q : Query (Host × Case) Affix) : Prop :=
  inherited q.input.1 ∧ q.input.2 = .abl ∧ q.proposed = .tasil

-- coverage: 5.3.7 | exactAblative | Tasil from an ablative exactly on the inherited bases
-- reading: 5.3.7 | exactAblative | Kāśikā, 5.3.2 includes kim separately and count bahu only, here before other case extensions | Analysed case, lexeme, sarvanāman and dvyādi classes, numerical sense | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactAblative : RuleExact "5.3.7" (test fromAblative) ablativeLicense := by
  refine ⟨?_, ⟨⟨(.named .kim, .abl), .tasil⟩, rfl⟩, ⟨⟨(.named .bahuMass, .abl), .tasil⟩, rfl⟩⟩
  intro q
  rw [test_iff]
  simp [fromAblative, mem_gate, allowed_iff, ablativeLicense, and_assoc, and_left_comm]

/-- For replacement the question concerns the change itself. Other
incoming endings, including an already present tasil, cause no event. -/
def change (p : Host × Affix) : List Affix :=
  let after := match p.1 with
    | .named b => B109.replaceTasi b p.2
    | h => if p.2 == .tasi && allowed h then .tasil else p.2
  gate (after != p.2) [after]

def replacementEvent (p : Host × Tail) : List Tail :=
  match p.2 with
  | .known a => (change (p.1, a)).map Tail.known
  | _ => []

def replacement (q : Query (Host × Tail) Tail) : Prop :=
  inherited q.input.1 ∧ q.input.2 = .known .tasi ∧ q.proposed = .known .tasil

theorem change_eq (h : Host) (a : Affix) :
    change (h, a) = gate (allowed h && a == .tasi) [.tasil] := by
  cases h with
  | named b =>
    simp only [change, B109.replaceTasi, allowed]
    cases e : B109.eligible b <;> cases a <;> rfl
  | _ => cases a <;> rfl

-- coverage: 5.3.8 | exactTasi | Precisely the inherited bases license changing an existing tasi to tasil
-- reading: 5.3.8 | exactTasi | Kāśikā, The change distinguishes affixes even when the sounds agree, with no new ablative test | Upstream identification of tasi from 5.4.44 or 5.4.45, all other incoming affixes fall in the unchanged class, host classes as in 5.3.2 | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactTasi : RuleExact "5.3.8" (test replacementEvent) replacement := by
  refine ⟨?_, ⟨⟨(.furtherPronoun, .known .tasi), .known .tasil⟩, rfl⟩,
    ⟨⟨(.named .kim, .known .tasil), .known .tasil⟩, rfl⟩⟩
  rintro ⟨⟨h,a⟩,y⟩
  cases a <;> simp [test_iff, replacementEvent, change_eq, mem_gate, allowed_iff,
    replacement, and_assoc]
  exact fun _ _ => eq_comm

def particle (p : Host × Extent) : List String :=
  match p.1 with
  | .named b => B109.forms b (.particle p.2)
  | _ => []

def particleWord (q : Query (Host × Extent) String) : Prop :=
  (q.input = (.named .pari, .allSides) ∧ q.proposed = "paritaḥ") ∨
  (q.input = (.named .abhi, .bothSides) ∧ q.proposed = "abhitaḥ")

-- coverage: 5.3.9 | exactParticle | The two tasil derivatives paritaḥ and abhitaḥ require their respective extents
-- reading: 5.3.9 | exactParticle | Kāśikā, The particle extension pairs pari with all sides and abhi with both, without ablative inflection | Analysed particle identity and intended extent | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactParticle : RuleExact "5.3.9" (test particle) particleWord := by
  refine ⟨?_, ⟨⟨(.named .abhi, .bothSides), "abhitaḥ"⟩, rfl⟩,
    ⟨⟨(.named .abhi, .allSides), "abhitaḥ"⟩, rfl⟩⟩
  rintro ⟨⟨h,e⟩,y⟩
  rw [test_iff]
  cases h with
  | named b =>
    cases b <;> cases e <;> simp [particle, B109.forms, B109.choose, particleWord]
    · change y ∈ ["paritaḥ"] ↔ _
      simp
    · change y ∈ ["abhitaḥ"] ↔ _
      simp
  | _ => simp [particle, particleWord]


/-! Locative defaults. The first computation asks for the affix offered
by the general rule alone, before the narrower base and time rules.
For idam and kim, the next computation resolves the lexical exception
before the temporal section 5.3.15–22. Thus the intermediate results
say nothing about survival in that later section. -/

def fromLocative (p : Host × Case) : List Affix :=
  gate (allowed p.1 && p.2 == .loc) [.tral]

def locativeLicense (q : Query (Host × Case) Affix) : Prop :=
  q.proposed = .tral ∧ q.input.2 = .loc ∧ inherited q.input.1

-- coverage: 5.3.10 | exactLocative | The general tral provision covers locatives on exactly the inherited host classes
-- reading: 5.3.10 | exactLocative | Kāśikā, General provision of 5.3.10 before 5.3.11–13 and temporal overrides, 5.3.14 is a separate extension | Case, host analysis under 5.3.2 including pronoun status and sense of bahu | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactLocative : RuleExact "5.3.10" (test fromLocative) locativeLicense := by
  refine ⟨?_, ⟨⟨(.named .yad, .loc), .tral⟩, rfl⟩,
    ⟨⟨(.furtherDvyadi, .loc), .tral⟩, rfl⟩⟩
  intro q
  simp [test_iff, fromLocative, mem_gate, allowed_iff, locativeLicense,
    and_assoc, and_comm, and_left_comm]

inductive Span where
  | nonTemporal | outsideToday | otherTime
  deriving DecidableEq, Repr

structure Source where
  host : Host
  sourceCase : Case
  register : Register
  span : Span

/-- The ordinary list is common to both registers. The extension
uses the Vedic list and requires a Vedic source. -/
def locWords (b : Base) (layer : Register) (s : Source) : List String :=
  gate (s.host == .named b && s.sourceCase == .loc &&
    (layer == .ordinary || s.register == .vedic)) (B109.forms b (.place layer))

def proximal (q : Query Source String) : Prop :=
  q.input.sourceCase = .loc ∧ q.input.host = .named .idam ∧ q.proposed = "iha"

-- coverage: 5.3.11 | exactIdamHa | Ha displaces tral on locative idam and yields iha
-- reading: 5.3.11 | exactIdamHa | Kāśikā, Lexical locative stage in either register before 5.3.16 displaces ha in time | Analysed stem and case, local substitution i of 5.3.3 as implemented in B109 | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactIdamHa : RuleExact "5.3.11" (test (locWords .idam .ordinary)) proximal := by
  refine ⟨?_, ⟨⟨⟨.named .idam, .loc, .ordinary, .nonTemporal⟩, "iha"⟩, rfl⟩,
    ⟨⟨⟨.named .idam, .loc, .ordinary, .nonTemporal⟩, "itra"⟩, rfl⟩⟩
  intro q
  have w : B109.forms .idam (.place .ordinary) = ["iha"] := by rfl
  simp [test_iff, locWords, mem_gate, w, proximal, and_assoc, and_left_comm]

def question (q : Query Source String) : Prop :=
  q.input.sourceCase = .loc ∧ q.input.host = .named .kim ∧
    (q.proposed = "kva" ∨ q.proposed = "kutra")

-- coverage: 5.3.12 | exactKimAt | The locative kim alternatives at and tral yield exactly kva and kutra
-- reading: 5.3.12 | exactKimAt | Kāśikā, Reading which carries vā back from 5.3.13, before adding Vedic ha and before the temporal rules | Analysed stem and case, local kim replacements and junctions in B109 | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactKimAt : RuleExact "5.3.12" (test (locWords .kim .ordinary)) question := by
  refine ⟨?_, ⟨⟨⟨.named .kim, .loc, .ordinary, .nonTemporal⟩, "kva"⟩, rfl⟩,
    ⟨⟨⟨.named .kim, .abl, .ordinary, .nonTemporal⟩, "kutra"⟩, rfl⟩⟩
  intro q
  have w : B109.forms .kim (.place .ordinary) = ["kva", "kutra"] := by rfl
  simp [test_iff, locWords, mem_gate, w, question, and_assoc, and_left_comm]

def vedicQuestion (q : Query Source String) : Prop :=
  q.input.register = .vedic ∧ q.input.host = .named .kim ∧
    q.input.sourceCase = .loc ∧
    (q.proposed = "kva" ∨ q.proposed = "kutra" ∨ q.proposed = "kuha")

-- coverage: 5.3.13 | exactVedicHa | The Vedic extension on locative kim admits kuha while preserving both earlier forms
-- reading: 5.3.13 | exactVedicHa | Kāśikā, Optional ha with ca retaining at and tral, at the locative stage before time rules | Analysed stem, source case and register, kim replacements and junctions in B109 | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactVedicHa : RuleExact "5.3.13" (test (locWords .kim .vedic)) vedicQuestion := by
  refine ⟨?_, ⟨⟨⟨.named .kim, .loc, .vedic, .nonTemporal⟩, "kuha"⟩, rfl⟩,
    ⟨⟨⟨.named .kim, .loc, .ordinary, .nonTemporal⟩, "kuha"⟩, rfl⟩⟩
  intro q
  have w : B109.forms .kim (.place .vedic) = ["kva", "kutra", "kuha"] := by rfl
  simp [test_iff, locWords, mem_gate, w, vedicQuestion, and_assoc, and_comm, and_left_comm]


/-! Time. The temporal rules reintroduce the locative restriction.
They do not carry forward the case extension of 5.3.14. -/

def temporal (s : Source) : Bool :=
  s.sourceCase == .loc && s.span != .nonTemporal

def timeLocative (s : Source) : Prop :=
  s.sourceCase = .loc ∧ (s.span = .otherTime ∨ s.span = .outsideToday)

theorem temporal_iff (s : Source) : temporal s = true ↔ timeLocative s := by
  unfold timeLocative temporal
  cases s.span <;> simp

/-- Project the dā channel of the pre-Vedic inventory. For the other
pronouns and residual stems that inventory contributes no dā. -/
def initialDa (s : Source) : List String :=
  gate (temporal s) (match s.host with
    | .named b => ((B109.temporalAffixes b).filter (· == .da)).flatMap (B109.render b)
    | _ => [])

def daReading (h : Host) (w : String) : Prop :=
  (h = .named .sarva ∧ (w = "sarvadā" ∨ w = "sadā")) ∨
  (h = .named .eka ∧ w = "ekadā") ∨ (h = .named .anya ∧ w = "anyadā") ∨
  (h = .named .kim ∧ w = "kadā") ∨ (h = .named .yad ∧ w = "yadā") ∨
  (h = .named .tad ∧ w = "tadā")

def ordinaryDa (q : Query Source String) : Prop :=
  timeLocative q.input ∧ daReading q.input.host q.proposed

-- coverage: 5.3.15 | exactTemporalDa | Locative time dā on the six listed stems generates precisely seven words including both sarva variants
-- reading: 5.3.15 | exactTemporalDa | Kāśikā, Dā supersedes tral here, the ordinary inventory includes the option of 5.3.6 and precedes 5.3.20 | Analysed stem, case and time sense, local realization in B109 | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactTemporalDa : RuleExact "5.3.15" (test initialDa) ordinaryDa := by
  refine ⟨?_, ⟨⟨⟨.named .sarva, .loc, .ordinary, .otherTime⟩, "sadā"⟩, rfl⟩,
    ⟨⟨⟨.named .sarva, .loc, .ordinary, .nonTemporal⟩, "sadā"⟩, rfl⟩⟩
  intro q
  simp only [test_iff, initialDa, mem_gate, temporal_iff, ordinaryDa]
  apply and_congr_right
  intro _
  cases q.input.host with
  | named b =>
    cases b <;> simp [B109.temporalAffixes, daReading]
    · change _ ∈ ["sarvadā", "sadā"] ↔ _
      simp
    · change _ ∈ ["ekadā"] ↔ _
      simp
    · change _ ∈ ["anyadā"] ↔ _
      simp
    · change _ ∈ ["yadā"] ↔ _
      simp
    · change _ ∈ ["tadā"] ↔ _
      simp
    · change _ ∈ ["kadā"] ↔ _
      simp
  | _ => simp [daReading]

/-- Recover the contribution of a particular suffix by filtering the
ordinary inventory before the B109 surface computation. This keeps
the suffix as well as the word, even for the exceptional adhunā. -/
def timePairs (b : Base) (as : List Affix) : List (Affix × String) :=
  as.flatMap fun a => (B109.render b a).map fun w => (a, w)

def proximalChannel (a : Affix) (s : Source) : List (Affix × String) :=
  gate (temporal s && s.host == .named .idam)
    (timePairs .idam ((B109.temporalAffixes .idam).filter (· == a)))

def thisTime (q : Query Source (Affix × String)) : Prop :=
  timeLocative q.input ∧ q.input.host = .named .idam


-- coverage: 5.3.16 | exactIdamRhil | Rhil supplies etarhi from temporal locative idam
-- reading: 5.3.16 | exactIdamRhil | Kāśikā, Rhil displaces ha in time, tested as the rhil contribution before collecting its coexisting alternatives | Analysed stem, case and time sense, eta before r by 5.3.4 | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactIdamRhil : RuleExact "5.3.16" (test (proximalChannel .rhil))
    (fun q => thisTime q ∧ q.proposed = (.rhil, "etarhi")) := by
  refine ⟨?_, ⟨⟨⟨.named .idam, .loc, .ordinary, .otherTime⟩, (.rhil, "etarhi")⟩, rfl⟩,
    ⟨⟨⟨.named .idam, .loc, .ordinary, .otherTime⟩, (.rhil, "iha")⟩, rfl⟩⟩
  intro q
  have w : timePairs .idam ((B109.temporalAffixes .idam).filter (· == .rhil)) =
      [(.rhil, "etarhi")] := by rfl
  simp [test_iff, proximalChannel, mem_gate, w, temporal_iff, thisTime]

-- coverage: 5.3.17 | exactAdhuna | The fixed adhunā is exactly the dhunā formation on temporal locative idam
-- reading: 5.3.17 | exactAdhuna | Kāśikā, Exceptional replacement by a with dhunā overrides regular i, a whole stipulated word | Analysed stem, case and time sense, the exceptional decomposition implemented in B109 | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactAdhuna : RuleExact "5.3.17" (test (proximalChannel .dhuna))
    (fun q => thisTime q ∧ q.proposed = (.dhuna, "adhunā")) := by
  refine ⟨?_, ⟨⟨⟨.named .idam, .loc, .ordinary, .otherTime⟩, (.dhuna, "adhunā")⟩, rfl⟩,
    ⟨⟨⟨.named .idam, .loc, .ordinary, .otherTime⟩, (.dhuna, "idhunā")⟩, rfl⟩⟩
  intro q
  have w : timePairs .idam ((B109.temporalAffixes .idam).filter (· == .dhuna)) =
      [(.dhuna, "adhunā")] := by rfl
  simp [test_iff, proximalChannel, mem_gate, w, temporal_iff, thisTime]

-- coverage: 5.3.18 | exactIdamDanim | Dānīm adds idānīm to the temporal locative idam inventory
-- reading: 5.3.18 | exactIdamDanim | Kāśikā, The dānīm contribution is additive, leaving the separate rhil and dhunā choices intact | Analysed stem, case and time sense, i from 5.3.3 | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactIdamDanim : RuleExact "5.3.18" (test (proximalChannel .danim))
    (fun q => thisTime q ∧ q.proposed = (.danim, "idānīm")) := by
  refine ⟨?_, ⟨⟨⟨.named .idam, .loc, .ordinary, .otherTime⟩, (.danim, "idānīm")⟩, rfl⟩,
    ⟨⟨⟨.named .idam, .loc, .ordinary, .otherTime⟩, (.danim, "tadānīm")⟩, rfl⟩⟩
  intro q
  have w : timePairs .idam ((B109.temporalAffixes .idam).filter (· == .danim)) =
      [(.danim, "idānīm")] := by rfl
  simp [test_iff, proximalChannel, mem_gate, w, temporal_iff, thisTime]

def distalTime (s : Source) : List (Affix × String) :=
  gate (temporal s && s.host == .named .tad)
    (timePairs .tad (B109.temporalAffixes .tad))

def thenReading (q : Query Source (Affix × String)) : Prop :=
  timeLocative q.input ∧ q.input.host = .named .tad ∧
    (q.proposed = (.da, "tadā") ∨ q.proposed = (.danim, "tadānīm"))

-- coverage: 5.3.19 | exactTadTime | The two ordinary temporal locative tad outputs are dā with tadā and dānīm with tadānīm
-- reading: 5.3.19 | exactTadTime | Kāśikā, Ca carries dānīm alongside dā, the already available dā of 5.3.15 is counted once, before 5.3.20–21 | Analysed host, case, time sense and B109 local realization of tad | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactTadTime : RuleExact "5.3.19" (test distalTime) thenReading := by
  refine ⟨?_, ⟨⟨⟨.named .tad, .loc, .ordinary, .otherTime⟩, (.danim, "tadānīm")⟩, rfl⟩,
    ⟨⟨⟨.named .tad, .gen, .ordinary, .otherTime⟩, (.da, "tadā")⟩, rfl⟩⟩
  intro q
  have w : timePairs .tad (B109.temporalAffixes .tad) =
      [(.da, "tadā"), (.danim, "tadānīm")] := by rfl
  simp [test_iff, distalTime, mem_gate, w, temporal_iff, thenReading, and_assoc]


/-- Pair the two stems with the two new affixes by 1.3.10, then
extend each stem's existing inventory. The choice of a source stem
is a lookup on the resulting pairs. -/
def additions : List (Base × Affix) :=
  (B008.assign [Base.idam, .tad] [Affix.da, .rhil]).getD []

def augment (h : Host) : List (Affix × String) :=
  additions.flatMap fun p =>
    gate (h == .named p.1) (timePairs p.1 (B109.temporalAffixes p.1 ++ [p.2]))

def vedicTime (s : Source) : List (Affix × String) :=
  gate (temporal s && s.register == .vedic) (augment s.host)

def vedicAlternatives (q : Query Source (Affix × String)) : Prop :=
  (timeLocative q.input ∧ q.input.register = .vedic) ∧
    ((q.input.host = .named .idam ∧
      (q.proposed = (.rhil, "etarhi") ∨ q.proposed = (.dhuna, "adhunā") ∨
       q.proposed = (.danim, "idānīm") ∨ q.proposed = (.da, "idā"))) ∨
     (q.input.host = .named .tad ∧
      (q.proposed = (.da, "tadā") ∨ q.proposed = (.danim, "tadānīm") ∨
       q.proposed = (.rhil, "tarhi"))))

-- coverage: 5.3.20 | exactVedicTime | The Vedic time rule pairs idam with dā and tad with rhil while retaining all five earlier outcomes
-- reading: 5.3.20 | exactVedicTime | Kāśikā, Ordered correspondence with ca preserving the choices for these two stems from 5.3.15–19, before 5.3.21 | Analysed host, case, time sense and register, citation forms from the local replacements of B109 | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
-- connects: Panini.Batch.B008 | Panini.Batch.B109 | exactVedicTime | Ordered assignment supplies the new suffix for each of the two existing temporal menus before rendering
theorem exactVedicTime : RuleExact "5.3.20" (test vedicTime) vedicAlternatives := by
  refine ⟨?_, ⟨⟨⟨.named .tad, .loc, .vedic, .otherTime⟩, (.rhil, "tarhi")⟩, rfl⟩,
    ⟨⟨⟨.named .tad, .loc, .ordinary, .otherTime⟩, (.rhil, "tarhi")⟩, rfl⟩⟩
  intro q
  have pairs : additions = [(.idam, .da), (.tad, .rhil)] := by rfl
  have first : timePairs .idam (B109.temporalAffixes .idam ++ [.da]) =
      [(.rhil, "etarhi"), (.dhuna, "adhunā"), (.danim, "idānīm"), (.da, "idā")] := by rfl
  have second : timePairs .tad (B109.temporalAffixes .tad ++ [.rhil]) =
      [(.da, "tadā"), (.danim, "tadānīm"), (.rhil, "tarhi")] := by rfl
  simp [test_iff, vedicTime, temporal_iff, augment, pairs, mem_gate, first, second,
    vedicAlternatives]

/-- An optional step has two events. Here none means to leave
the prior derivation undisturbed. An empty list means that this
particular option never arose. -/
def nonToday (s : Source) : List (Option Affix) :=
  gate (temporal s && allowed s.host && s.span == .outsideToday)
    [none, some .rhil]

def outsideReading (q : Query Source (Option Affix)) : Prop :=
  q.input.sourceCase = .loc ∧ q.input.span = .outsideToday ∧ inherited q.input.host ∧
    (q.proposed = none ∨ q.proposed = some .rhil)

-- coverage: 5.3.21 | exactNonToday | All and only inherited bases in a locative of time outside today may add rhil or decline that addition
-- reading: 5.3.21 | exactNonToday | Kāśikā, The Vedic restriction lapses, optionality leaves any independently available choice intact | Analysed host classes under 5.3.2, case and temporal relation to today, either register | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactNonToday : RuleExact "5.3.21" (test nonToday) outsideReading := by
  refine ⟨?_, ⟨⟨⟨.named .kim, .loc, .ordinary, .outsideToday⟩, some .rhil⟩, rfl⟩,
    ⟨⟨⟨.named .dvi, .loc, .vedic, .outsideToday⟩, none⟩, rfl⟩⟩
  intro q
  unfold outsideReading nonToday
  rw [test_iff]
  cases e : q.input.span <;>
    simp [e, temporal, mem_gate, allowed_iff, and_assoc, and_comm, and_left_comm]


/-! The fourteen fixed calendar forms. The stem and unit options each
have a residual value for all other inputs. The eight edyus forms
are computed compositionally in B110. The specification gives their
citation forms. We take aiṣamaḥ from the sūtra, parāri with final
short i as in the gloss, and keep the separate prescription of
ubhayadyuḥ in the vārttika outside the sūtra. -/

open B110 (Period CalendarStem)

structure CalendarSource where
  stem : Option CalendarStem
  period : Option Period
  sourceCase : Case

def calendarRun (s : CalendarSource) : List String :=
  gate (s.sourceCase == .loc) ((do
    let u ← s.period
    let b ← s.stem
    B110.calendar .loc u b).toList)

def yearForm (b : Option CalendarStem) (w : String) : Prop :=
  (b = some .puurva ∧ w = "parut") ∨ (b = some .puurvatara ∧ w = "parāri") ∨
  (b = some .idam ∧ w = "aiṣamaḥ")

def dayForm (b : Option CalendarStem) (w : String) : Prop :=
  (b = some .samaana ∧ w = "sadyaḥ") ∨ (b = some .para ∧ w = "paredyavi") ∨
  (b = some .idam ∧ w = "adya") ∨ (b = some .puurva ∧ w = "pūrvedyuḥ") ∨
  (b = some .anya ∧ w = "anyedyuḥ") ∨ (b = some .anyatara ∧ w = "anyataredyuḥ") ∨
  (b = some .itara ∧ w = "itaredyuḥ") ∨ (b = some .apara ∧ w = "aparedyuḥ") ∨
  (b = some .adhara ∧ w = "adharedyuḥ") ∨ (b = some .ubhaya ∧ w = "ubhayedyuḥ") ∨
  (b = some .uttara ∧ w = "uttaredyuḥ")

def calendarReading (q : Query CalendarSource String) : Prop :=
  q.input.sourceCase = .loc ∧
  ((q.input.period = some .year ∧ yearForm q.input.stem q.proposed) ∨
   (q.input.period = some .day ∧ dayForm q.input.stem q.proposed))

-- coverage: 5.3.22 | exactCalendar | The fourteen fixed locative calendar forms distinguish year and day, including the two shared stems
-- reading: 5.3.22 | exactCalendar | Kāśikā, Day and year construals of the sūtra alone, aiṣamaḥ as in the sūtra and parāri as in the gloss, excluding the added vārttika on ubhaya | Analysed stem, case and intended period, other stems and periods included as residual classes | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactCalendar : RuleExact "5.3.22" (test calendarRun) calendarReading := by
  refine ⟨?_, ⟨⟨⟨some .idam, some .year, .loc⟩, "aiṣamaḥ"⟩, rfl⟩,
    ⟨⟨⟨some .idam, some .day, .loc⟩, "aiṣamaḥ"⟩, rfl⟩⟩
  rintro ⟨⟨b,u,c⟩,w⟩
  simp only [test_iff, calendarRun, calendarReading, mem_gate, beq_iff_eq]
  apply and_congr_right
  intro _
  cases u with
  | none => simp
  | some p =>
    cases b with
    | none => simp [yearForm, dayForm]
    | some t =>
      cases p <;> cases t <;>
        simp [B110.calendar, B110.edyusBase, yearForm, dayForm] <;> rfl


/-! Manner. At 5.3.23 neither the temporal nor the locative
restriction is active. The manner is itself denoted, as distinct
from a bearer of the quality (5.3.69). The sūtra exceptions name
idam and kim. The separate proposed extension of thamu to etad in
the commentary on 5.3.5 is outside these sūtra readings. -/

open B110 (ModalSuffix Reading)

structure Mode where
  host : Host
  reading : Reading
  register : B110.Register

def manner (s : Mode) : List ModalSuffix :=
  gate (allowed s.host && s.reading == .manner) [.thaal]

def pureManner (q : Query Mode ModalSuffix) : Prop :=
  inherited q.input.host ∧ q.input.reading = .manner ∧ q.proposed = .thaal

-- coverage: 5.3.23 | exactManner | Thāl is the general provision for the manner itself on the unrestricted 5.3.2 inventory
-- reading: 5.3.23 | exactManner | Kāśikā, Before the named exceptions 5.3.24–25, neither the time nor the locative restriction continues | Host classes of 5.3.2 and sense, a quality bearer falls outside the pure manner reading | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactManner : RuleExact "5.3.23" (test manner) pureManner := by
  refine ⟨?_, ⟨⟨⟨.furtherPronoun, .manner, .ordinary⟩, .thaal⟩, rfl⟩,
    ⟨⟨⟨.named .bahuMass, .manner, .ordinary⟩, .thaal⟩, rfl⟩⟩
  intro q
  simp [test_iff, manner, pureManner, mem_gate, allowed_iff, and_assoc]

/-- Keep a suffix and its realization together. The exception
layer can add a Vedic option to a base whose ordinary manner
derivative still survives. -/
def modeForms (p : B110.Pronoun) (a : ModalSuffix) (s : Mode) :
    List (ModalSuffix × String) :=
  let pairs := (B110.modal s.register p s.reading).zip
    (B110.modalWords s.register p s.reading)
  let b : Base := match p with
    | .idam => .idam | .kim => .kim | .tad => .tad | .yad => .yad | .dvi => .dvi
  gate (s.host == .named b) (pairs.filter (·.1 == a))

def mannerException (b : Base) (w : String) (q : Query Mode (ModalSuffix × String)) : Prop :=
  q.input.host = .named b ∧ q.input.reading = .manner ∧ q.proposed = (.thamu, w)

-- coverage: 5.3.24 | exactIttham | The thamu exception to thāl produces ittham exactly from idam denoting manner
-- reading: 5.3.24 | exactIttham | Kāśikā, The named idam exception in both registers, no extension to cause or to etad here | Stem identity, sense, register and the local it replacement implemented by B110 | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactIttham : RuleExact "5.3.24" (test (modeForms .idam .thamu))
    (mannerException .idam "ittham") := by
  refine ⟨?_, ⟨⟨⟨.named .idam, .manner, .vedic⟩, (.thamu, "ittham")⟩, rfl⟩,
    ⟨⟨⟨.named .idam, .cause, .vedic⟩, (.thamu, "ittham")⟩, rfl⟩⟩
  rintro ⟨⟨h,m,r⟩,p⟩
  cases m <;> cases r <;>
    simp [test_iff, modeForms, mem_gate, B110.modalWords, B110.modal,
      mannerException] <;> exact fun _ => Iff.rfl

-- coverage: 5.3.25 | exactKatham | Kim receives thamu yielding katham in manner alone in both registers
-- reading: 5.3.25 | exactKatham | Kāśikā, Thamu displaces thāl, the Vedic addition of thā has its own event | Stem identity, sense, register and the local realization of kim in B110 | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactKatham : RuleExact "5.3.25" (test (modeForms .kim .thamu))
    (mannerException .kim "katham") := by
  refine ⟨?_, ⟨⟨⟨.named .kim, .manner, .ordinary⟩, (.thamu, "katham")⟩, rfl⟩,
    ⟨⟨⟨.named .kim, .cause, .vedic⟩, (.thamu, "katham")⟩, rfl⟩⟩
  rintro ⟨⟨h,m,r⟩,p⟩
  cases m <;> cases r <;>
    simp [test_iff, modeForms, mem_gate, B110.modalWords, B110.modal,
      mannerException] <;> exact fun _ => Iff.rfl

def vedicMode (q : Query Mode (ModalSuffix × String)) : Prop :=
  q.input.host = .named .kim ∧ q.input.register = .vedic ∧
    (q.input.reading = .cause ∨ q.input.reading = .manner) ∧
    q.proposed = (.thaa, "kathā")

-- coverage: 5.3.26 | exactVedicKatha | Only Vedic kim in cause or manner receives thā with the form kathā
-- reading: 5.3.26 | exactVedicKatha | Kāśikā, Ca includes manner as well as cause, the separate rule for katham remains available for manner | Stem identity, sense and register, local realization of kim in B110 | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactVedicKatha : RuleExact "5.3.26" (test (modeForms .kim .thaa))
    vedicMode := by
  refine ⟨?_, ⟨⟨⟨.named .kim, .cause, .vedic⟩, (.thaa, "kathā")⟩, rfl⟩,
    ⟨⟨⟨.named .kim, .cause, .ordinary⟩, (.thaa, "kathā")⟩, rfl⟩⟩
  rintro ⟨⟨h,m,r⟩,p⟩
  cases m <;> cases r <;>
    simp [test_iff, modeForms, mem_gate, B110.modalWords, B110.modal,
      vedicMode] <;> exact fun _ => Iff.rfl


/-! The direction section. Primary direction terms include an open
class of añc formations and a residual class of other direction words.
A non-primary expression such as aindrī may denote a direction without
belonging to either class. The three cases and three senses vary
independently. The time use of dakṣiṇa is specifically denied at 5.3.28.
Elsewhere the supplied sense is a genuine lexical reading of the stem.
An unmarked distance is distinct from a positive near or far relation.
-/

open B110 (Axis Distance Ending Piece Sense)

inductive Point where
  | axis (a : Axis)
  | para | avara | apara | urdhva | ancFinal | otherPrimary | nonPrimary
  deriving DecidableEq, Repr

structure Bearing where
  stem : Point
  sourceCase : Case
  sense : Sense
  distance : Option Distance
  register : B110.Register

def caseTag : Case → B110.SourceCase
  | .nom => .nom
  | .loc => .loc
  | .abl => .abl
  | _ => .other

def directional (s : Bearing) : Bool :=
  caseTag s.sourceCase != .other && s.stem != .nonPrimary && s.sense != .other &&
    !(s.sense == .time && s.stem == .axis .dakshina)

def field (s : Bearing) : Prop :=
  (s.sourceCase = .nom ∨ s.sourceCase = .abl ∨ s.sourceCase = .loc) ∧
  s.stem ≠ .nonPrimary ∧
  (s.sense = .direction ∨ s.sense = .place ∨
    (s.sense = .time ∧ s.stem ≠ .axis .dakshina))

theorem directional_iff (s : Bearing) : directional s = true ↔ field s := by
  have tag (c : Case) : caseTag c ≠ .other ↔ c = .nom ∨ c = .abl ∨ c = .loc := by
    cases c <;> decide
  unfold directional field
  cases s.sense <;> simp [tag, and_assoc]

def defaultDirection (s : Bearing) : List Ending := gate (directional s) [.astaati]

-- coverage: 5.3.27 | exactAstati | The default astāti requires a primary direction term in one of three cases and three meanings
-- reading: 5.3.27 | exactAstati | Kāśikā, No ordered pairing of cases and senses, before 5.3.28ff, with the time restriction on dakṣiṇa from 5.3.28 | Primary direction-word status, analysed stem, source case and meaning, genuine lexical readings supplied upstream | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactAstati : RuleExact "5.3.27" (test defaultDirection)
    (fun q => field q.input ∧ q.proposed = .astaati) := by
  refine ⟨?_, ⟨⟨⟨.otherPrimary, .abl, .place, none, .ordinary⟩, .astaati⟩, rfl⟩,
    ⟨⟨⟨.nonPrimary, .loc, .direction, none, .ordinary⟩, .astaati⟩, rfl⟩⟩
  intro q
  simp [test_iff, defaultDirection, mem_gate, directional_iff]

/-- The two sets of stems differ in whether the inherited astāti
is kept alongside atasuc. No later alternatives are included here. -/
def changeEnding (keep : Bool) (s : Bearing) : List Ending :=
  let stems := if keep then [Point.para, .avara] else [.axis .dakshina, .axis .uttara]
  gate (stems.contains s.stem && directional s)
    ([.atasuc] ++ if keep then defaultDirection s else [])

def axesAtasuc (q : Query Bearing Ending) : Prop :=
  field q.input ∧ (q.input.stem = .axis .uttara ∨ q.input.stem = .axis .dakshina) ∧
  q.proposed = .atasuc

-- coverage: 5.3.28 | exactAxesAtasuc | Dakṣiṇa and uttara displace astāti with atasuc, excluding dakṣiṇa in time
-- reading: 5.3.28 | exactAxesAtasuc | Kāśikā, The three cases of 5.3.27 continue, later additional suffixes are separate events | Primary direction-word status, analysed stem, source case and meaning, genuine lexical readings supplied upstream | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactAxesAtasuc : RuleExact "5.3.28" (test (changeEnding false)) axesAtasuc := by
  refine ⟨?_, ⟨⟨⟨.axis .uttara, .nom, .time, none, .ordinary⟩, .atasuc⟩, rfl⟩,
    ⟨⟨⟨.axis .dakshina, .nom, .time, none, .ordinary⟩, .atasuc⟩, rfl⟩⟩
  intro q
  simp [test_iff, changeEnding, mem_gate, directional_iff, axesAtasuc,
    or_comm, and_assoc, and_left_comm]

def optionalAtasuc (q : Query Bearing Ending) : Prop :=
  field q.input ∧ (q.input.stem = .para ∨ q.input.stem = .avara) ∧
    (q.proposed = .atasuc ∨ q.proposed = .astaati)

-- coverage: 5.3.29 | exactParaAvara | Para and avara retain astāti as an alternative to atasuc
-- reading: 5.3.29 | exactParaAvara | Kāśikā, Vibhāṣā applies to the replacement of the 5.3.27 affix, before 5.3.39 | Primary direction-word status, analysed stem, source case and meaning, genuine lexical readings supplied upstream | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactParaAvara : RuleExact "5.3.29" (test (changeEnding true)) optionalAtasuc := by
  refine ⟨?_, ⟨⟨⟨.avara, .nom, .place, none, .ordinary⟩, .astaati⟩, rfl⟩,
    ⟨⟨⟨.apara, .nom, .place, none, .ordinary⟩, .atasuc⟩, rfl⟩⟩
  intro q
  by_cases h : directional q.input = true <;>
    simp [test_iff, changeEnding, mem_gate, defaultDirection, optionalAtasuc,
      ← directional_iff, h]

def ancDeletion (p : Bearing × Ending) : List Ending :=
  gate (p.1.stem == .ancFinal && p.2 ∈ defaultDirection p.1) [.luk]

def ancReading (q : Query (Bearing × Ending) Ending) : Prop :=
  field q.input.1 ∧ q.input.1.stem = .ancFinal ∧ q.input.2 = .astaati ∧ q.proposed = .luk

-- coverage: 5.3.30 | exactAncLuk | Only astāti following a qualifying añc-final direction term undergoes this luk
-- reading: 5.3.30 | exactAncLuk | Kāśikā, Local deletion of the taddhita affix, the further loss of a feminine ending by 1.2.49 is external | Analysed final añc, direction-word status, source case, sense and incoming ending | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactAncLuk : RuleExact "5.3.30" (test ancDeletion) ancReading := by
  refine ⟨?_, ⟨⟨(⟨.ancFinal, .abl, .place, none, .ordinary⟩, .astaati), .luk⟩, rfl⟩,
    ⟨⟨(⟨.ancFinal, .abl, .place, none, .ordinary⟩, .atasuc), .luk⟩, rfl⟩⟩
  intro q
  simp [test_iff, ancDeletion, mem_gate, defaultDirection, directional_iff, ancReading,
    and_assoc, and_comm, and_left_comm]


/-- Stipulated allomorph and ending on the ordinary and Vedic
layers. The Vedic list for apara preserves paścāt by construction. -/
def withBase (b : String) (as : List Ending) : List (Ending × String) :=
  as.map fun a => (a, Piece.word ⟨b,a⟩)

def fixedForms (p : Point) (r : B110.Register) (s : Bearing) : List (Ending × String) :=
  let pairs := match p with
    | .urdhva => withBase "upa" [.ril, .rishtaatil]
    | .apara => withBase "paśc" ([.aati] ++ if r == .vedic then [.shortA, .longA] else [])
    | _ => []
  gate (directional s && s.stem == p && (r == .ordinary || r == s.register)) pairs

def above (q : Query Bearing (Ending × String)) : Prop :=
  field q.input ∧ q.input.stem = .urdhva ∧
    (q.proposed = (.ril, "upari") ∨ q.proposed = (.rishtaatil, "upariṣṭāt"))

-- coverage: 5.3.31 | exactAbove | Ūrdhva gives precisely upari and upariṣṭāt under the conditions of astāti
-- reading: 5.3.31 | exactAbove | Kāśikā, The fixed words substitute upa and take ril and riṣṭātil respectively | Primary direction-word status, analysed stem, source case and meaning, genuine lexical readings supplied upstream | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactAbove : RuleExact "5.3.31" (test (fixedForms .urdhva .ordinary)) above := by
  refine ⟨?_, ⟨⟨⟨.urdhva, .abl, .direction, none, .ordinary⟩, (.ril, "upari")⟩, rfl⟩,
    ⟨⟨⟨.urdhva, .acc, .direction, none, .ordinary⟩, (.ril, "upari")⟩, rfl⟩⟩
  intro q
  have forms : withBase "upa" [.ril, .rishtaatil] =
      [(.ril, "upari"), (.rishtaatil, "upariṣṭāt")] := by rfl
  simp [test_iff, fixedForms, mem_gate, directional_iff, forms, above, and_assoc]

def behind (q : Query Bearing (Ending × String)) : Prop :=
  field q.input ∧ q.input.stem = .apara ∧ q.proposed = (.aati, "paścāt")

-- coverage: 5.3.32 | exactBehind | Apara gives paścāt with āti in the domain of astāti
-- reading: 5.3.32 | exactBehind | Kāśikā, Common form prior to 5.3.33, separate vārttika additions for compounds are outside the sūtra | Primary direction-word status, analysed stem, source case and meaning, genuine lexical readings supplied upstream | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactBehind : RuleExact "5.3.32" (test (fixedForms .apara .ordinary)) behind := by
  refine ⟨?_, ⟨⟨⟨.apara, .nom, .time, none, .ordinary⟩, (.aati, "paścāt")⟩, rfl⟩,
    ⟨⟨⟨.para, .nom, .time, none, .ordinary⟩, (.aati, "paścāt")⟩, rfl⟩⟩
  intro q
  have forms : withBase "paśc" [.aati] = [(.aati, "paścāt")] := by rfl
  simp [test_iff, fixedForms, mem_gate, directional_iff, forms, behind, and_assoc]

def vedicBehind (q : Query Bearing (Ending × String)) : Prop :=
  field q.input ∧ q.input.stem = .apara ∧ q.input.register = .vedic ∧
    (q.proposed = (.aati, "paścāt") ∨ q.proposed = (.shortA, "paśca") ∨
      q.proposed = (.longA, "paścā"))

-- coverage: 5.3.33 | exactVedicBehind | Vedic apara adds paśca and paścā while preserving paścāt
-- reading: 5.3.33 | exactVedicBehind | Kāśikā, Ca retains 5.3.32 beside the short and long vowel endings on paśc | Analysed apara as a primary direction term, source case, meaning and register | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactVedicBehind : RuleExact "5.3.33" (test (fixedForms .apara .vedic))
    vedicBehind := by
  refine ⟨?_, ⟨⟨⟨.apara, .loc, .place, none, .vedic⟩, (.shortA, "paśca")⟩, rfl⟩,
    ⟨⟨⟨.apara, .loc, .place, none, .ordinary⟩, (.shortA, "paśca")⟩, rfl⟩⟩
  intro q
  have forms : withBase "paśc" [.aati, .shortA, .longA] =
      [(.aati, "paścāt"), (.shortA, "paśca"), (.longA, "paścā")] := by rfl
  simp [test_iff, fixedForms, mem_gate, directional_iff, forms, vedicBehind, and_assoc,
    show ∀ r : B110.Register, .vedic = r ↔ r = .vedic from fun _ => eq_comm]

/-- Axial words in the domain of astāti. An occurrence following
apara in 5.3.32 has a separate source. -/
def axisAti (s : Bearing) : List (Ending × String) :=
  gate (directional s) (match s.stem with
    | .axis a => withBase a.base [.aati]
    | _ => [])

def axisForms (q : Query Bearing (Ending × String)) : Prop :=
  field q.input ∧
    ((q.input.stem = .axis .uttara ∧ q.proposed = (.aati, "uttarāt")) ∨
     (q.input.stem = .axis .adhara ∧ q.proposed = (.aati, "adharāt")) ∨
     (q.input.stem = .axis .dakshina ∧ q.proposed = (.aati, "dakṣiṇāt")))

-- coverage: 5.3.34 | exactAxialAti | The āti contribution gives uttarāt, adharāt or dakṣiṇāt with the matching source stem
-- reading: 5.3.34 | exactAxialAti | Kāśikā, All three cases continue, an independent addition compatible with the alternatives illustrated at 5.3.35 | Primary direction-word status, analysed stem, source case and meaning, genuine lexical readings supplied upstream | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactAxialAti : RuleExact "5.3.34" (test axisAti) axisForms := by
  refine ⟨?_, ⟨⟨⟨.axis .adhara, .abl, .place, none, .ordinary⟩, (.aati, "adharāt")⟩, rfl⟩,
    ⟨⟨⟨.axis .adhara, .abl, .place, none, .ordinary⟩, (.aati, "uttarāt")⟩, rfl⟩⟩
  intro q
  simp only [test_iff, axisAti, mem_gate, directional_iff, axisForms]
  apply and_congr_right
  intro _
  cases q.input.stem with
  | axis a => cases a <;> simp [withBase] <;> rfl
  | _ => simp


/-! Distance. The distance inventory is projected to a contribution
by affix identity. For unmarked distance the intersection of the
near and far lists retains just the distance-independent choices. -/

def distanceList (a : Axis) (c : Case) (d : Option Distance) : List Ending :=
  let f := B110.distanceEndings a (caseTag c)
  match d with
  | some relation => f relation
  | none => (f .near).filter (fun e => e ∈ f .far)

def additional (p : Point) (c : Case) (d : Option Distance) : List Ending :=
  match p with
  | .axis a => distanceList a c d
  | _ => []

def nearOption (s : Bearing) : List (Option Ending) :=
  gate (directional s && (additional s.stem s.sourceCase s.distance).contains .enap)
    [none, some .enap]

def nearReading (q : Query Bearing (Option Ending)) : Prop :=
  field q.input ∧ (q.input.sourceCase = .nom ∨ q.input.sourceCase = .loc) ∧
    q.input.distance = some .near ∧
    (q.input.stem = .axis .uttara ∨ q.input.stem = .axis .adhara ∨
     q.input.stem = .axis .dakshina) ∧
    (q.proposed = none ∨ q.proposed = some .enap)

theorem enap_iff (p : Point) (c : Case) (d : Option Distance) :
    .enap ∈ additional p c d ↔ (c = .nom ∨ c = .loc) ∧ d = some .near ∧
    (p = .axis .uttara ∨ p = .axis .adhara ∨ p = .axis .dakshina) := by
  cases p with
  | axis a =>
    cases d with
    | none => cases a <;> cases c <;> decide
    | some x => cases x <;> cases a <;> cases c <;> decide
  | _ => simp [additional]

-- coverage: 5.3.35 | exactNear | The option of enap or declining it arises precisely for a near relation on the three axes in nominative or locative
-- reading: 5.3.35 | exactNear | Kāśikā, The interpretation retaining uttara, adhara and dakṣiṇa from 5.3.34, excluding the wider proposal for all direction words | Analysed stem, case and meaning, distance from the reference point, declining leaves prior alternatives intact | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactNear : RuleExact "5.3.35" (test nearOption) nearReading := by
  refine ⟨?_, ⟨⟨⟨.axis .adhara, .nom, .place, some .near, .ordinary⟩, some .enap⟩, rfl⟩,
    ⟨⟨⟨.axis .adhara, .abl, .place, some .near, .ordinary⟩, some .enap⟩, rfl⟩⟩
  intro q
  simp [test_iff, nearOption, mem_gate, directional_iff, enap_iff, nearReading, and_assoc]

def southAc (s : Bearing) : List (Ending × String) :=
  gate (directional s && s.stem == .axis .dakshina &&
    (distanceList .dakshina s.sourceCase s.distance).contains .aac)
    (withBase Axis.dakshina.base [.aac])

def southReading (q : Query Bearing (Ending × String)) : Prop :=
  field q.input ∧ q.input.stem = .axis .dakshina ∧
    (q.input.sourceCase = .nom ∨ q.input.sourceCase = .loc) ∧
    q.proposed = (.aac, "dakṣiṇā")

-- coverage: 5.3.36 | exactSouthAc | Dakṣiṇa gives dakṣiṇā with āc in nominative or locative without a distance restriction
-- reading: 5.3.36 | exactSouthAc | Kāśikā, The exclusion of ablative persists but the condition of nearness lapses, dakṣiṇa has no time use | Analysed stem, case and meaning, distance may also be unmarked | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactSouthAc : RuleExact "5.3.36" (test southAc) southReading := by
  refine ⟨?_, ⟨⟨⟨.axis .dakshina, .nom, .direction, none, .ordinary⟩, (.aac, "dakṣiṇā")⟩, rfl⟩,
    ⟨⟨⟨.axis .dakshina, .abl, .direction, some .far, .ordinary⟩, (.aac, "dakṣiṇā")⟩, rfl⟩⟩
  intro q
  have cond (c : Case) (d : Option Distance) :
      .aac ∈ distanceList .dakshina c d ↔ c = .nom ∨ c = .loc := by
    cases d with
    | none => cases c <;> decide
    | some x => cases x <;> cases c <;> decide
  have word : withBase Axis.dakshina.base [.aac] = [(.aac, "dakṣiṇā")] := by rfl
  simp [test_iff, southAc, mem_gate, directional_iff, cond, word, southReading, and_assoc]

/-- The two final rules collect the entire pair when āhi is available.
The independent āc of rule 36 alone does not trigger this event. -/
def withAhi (a : Axis) (c : Case) (d : Option Distance) : List (Ending × String) :=
  let es := distanceList a c d
  gate (es.contains .aahi) (withBase a.base es)

def farForms (a : Axis) (s : Bearing) : List (Ending × String) :=
  gate (directional s && s.stem == .axis a) (withAhi a s.sourceCase s.distance)

def remote (a : Axis) (s : Bearing) : Prop :=
  field s ∧ s.stem = .axis a ∧ (s.sourceCase = .nom ∨ s.sourceCase = .loc) ∧
    s.distance = some .far


-- coverage: 5.3.37 | exactSouthFar | At a distance dakṣiṇa allows both dakṣiṇāhi and dakṣiṇā in nominative or locative
-- reading: 5.3.37 | exactSouthFar | Kāśikā, Dūre and the continuing ablative exclusion govern this pair, ca retains āc alongside āhi | Analysed stem, case and meaning, distance from the reference point | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactSouthFar : RuleExact "5.3.37" (test (farForms .dakshina))
    (fun q => remote .dakshina q.input ∧
      (q.proposed = (.aac, "dakṣiṇā") ∨ q.proposed = (.aahi, "dakṣiṇāhi"))) := by
  refine ⟨?_, ⟨⟨⟨.axis .dakshina, .loc, .direction, some .far, .ordinary⟩,
    (.aahi, "dakṣiṇāhi")⟩, rfl⟩,
    ⟨⟨⟨.axis .dakshina, .loc, .direction, some .near, .ordinary⟩, (.aahi, "dakṣiṇāhi")⟩, rfl⟩⟩
  intro q
  have forms (c : Case) (d : Option Distance) :
      withAhi .dakshina c d = gate ((c == .nom || c == .loc) && d == some .far)
        [(.aac, "dakṣiṇā"), (.aahi, "dakṣiṇāhi")] := by
    cases d with
    | none => cases c <;> rfl
    | some x => cases x <;> cases c <;> rfl
  simp [test_iff, farForms, mem_gate, directional_iff, forms, remote, and_assoc]

-- coverage: 5.3.38 | exactNorthFar | The far relation licenses both uttarāhi and uttarā on uttara in nominative or locative
-- reading: 5.3.38 | exactNorthFar | Kāśikā, Both āc and āhi carry forward with the distance restriction and exclusion of the ablative | Analysed stem, case and meaning, distance from the reference point | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
theorem exactNorthFar : RuleExact "5.3.38" (test (farForms .uttara))
    (fun q => remote .uttara q.input ∧
      (q.proposed = (.aac, "uttarā") ∨ q.proposed = (.aahi, "uttarāhi"))) := by
  refine ⟨?_, ⟨⟨⟨.axis .uttara, .loc, .direction, some .far, .ordinary⟩,
    (.aahi, "uttarāhi")⟩, rfl⟩,
    ⟨⟨⟨.axis .uttara, .loc, .direction, some .near, .ordinary⟩, (.aahi, "uttarāhi")⟩, rfl⟩⟩
  intro q
  have forms (c : Case) (d : Option Distance) :
      withAhi .uttara c d = gate ((c == .nom || c == .loc) && d == some .far)
        [(.aac, "uttarā"), (.aahi, "uttarāhi")] := by
    cases d with
    | none => cases c <;> rfl
    | some x => cases x <;> cases c <;> rfl
  simp [test_iff, farForms, mem_gate, directional_iff, forms, remote, and_assoc]


end Panini.Certified.Adverbs
