import Std

/-!
# A 5.1.16–35, local taddhita selection

Inputs are already analysed. The output records choices once the speaker
has elected derivation. It omits accent, subsequent phonology, gender,
inflection, and the alternative of using an analytic expression.
Numbering follows ashtadhyayi-com/data, revision
1ad4bfdf66bf73763e4be689d37382e46288bfe4, rows 1901–1920.

Sources for the readings below are the Kāśikāvṛtti on the corresponding
rules and the Siddhāntakaumudī, especially SK 1681–1700. See
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.17.htm
* https://www.premabase.com/siddhanta-kaumudi/p34/textbook/index.html
-/

namespace Panini.Batch.B096

/-- Schematic affix identities, with a separate iṭ flag on kan.
In particular ṭhak, ṭhañ and ṭhan are distinct even where all give -ika. -/
inductive Affix where
  | cha | dhanj | thanj | thak | than | yat | kan (withIt : Bool)
  | dvun | tithan | anj | an | kha | ikan
  deriving DecidableEq, Repr

inductive Project where
  | prakara | prasada | parikha
  deriving DecidableEq

inductive CaseRole where
  | nominative | genitive | locative | other
  deriving DecidableEq

/-- The intended relation matters. Actual possession, a prospective
acquisition, and material purpose alone do not express this suitability. -/
inductive Reading where
  | possibleByFitness | possession | prospectiveAcquisition | materialPurpose
  deriving DecidableEq

def potential (b : Project) (source target : CaseRole) (r : Reading) : Option Affix :=
  if source = .nominative ∧ r = .possibleByFitness then
    match target with
    | .genitive | .locative => some (if b = .parikha then .dhanj else .cha)
    | _ => none
  else none

-- coverage: 5.1.16 | potential_domain | Nominative project and either target relation in the suitability reading for three stems
theorem potential_domain (b : Project) (s t : CaseRole) (r : Reading) :
    (potential b s t r).isSome = true ↔
      s = .nominative ∧ (t = .genitive ∨ t = .locative) ∧ r = .possibleByFitness := by
  cases t <;> simp [potential]

-- coverage: 5.1.17 | parikha_exception | The ḍhañ exception to cha in both inherited readings on this vocabulary
theorem parikha_exception (b : Project) (s t : CaseRole) (r : Reading) :
    potential b s t r = some .dhanj ↔
      b = .parikha ∧ (potential b s t r).isSome = true := by
  unfold potential
  split <;> cases t <;> cases b <;> decide

theorem cha_iff (b : Project) (s t : CaseRole) (r : Reading) :
    potential b s t r = some .cha ↔
      b ≠ .parikha ∧ s = .nominative ∧
        (t = .genitive ∨ t = .locative) ∧ r = .possibleByFitness := by
  rw [← potential_domain b s t r]
  unfold potential
  split <;> cases t <;> cases b <;> decide

theorem project_examples :
    potential .prakara .nominative .genitive .possibleByFitness = some .cha ∧
    potential .parikha .nominative .locative .possibleByFitness = some .dhanj ∧
    potential .prasada .nominative .genitive .prospectiveAcquisition = none := by decide

/-! ## Headings and lexical exceptions

The index is the local sūtra number within 5.1. These are inherited defaults
at a position, before any narrower prescriptions. The ṭhak scope includes
tad arhati (63). The ṭhañ scope stops before vati (115). For a concrete
ārhīya context we take the defaults at tena krītam (37).

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.20.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.21.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.22.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.24.htm
-/

inductive Class where
  | gopuccha | numeral | measure | ordinary
  deriving DecidableEq

def heading (i : Nat) (c : Class) : List Affix :=
  if 18 ≤ i ∧ i < 115 then
    if 19 ≤ i ∧ i ≤ 63 ∧ c = .ordinary then [.thak] else [.thanj]
  else []

theorem heading_scope (i : Nat) (c : Class) :
    (.thanj ∈ heading i c ∨ .thak ∈ heading i c) ↔ 18 ≤ i ∧ i < 115 := by
  unfold heading
  split
  · rename_i h
    split <;> simp [h]
  · rename_i h
    simp [h]

-- coverage: 5.1.18 | thanj_iff | Exact inherited ṭhañ range after the inner default and before lexical exceptions
theorem thanj_iff (i : Nat) (c : Class) :
    .thanj ∈ heading i c ↔
      18 ≤ i ∧ i < 115 ∧ (i < 19 ∨ 63 < i ∨ c ≠ .ordinary) := by
  cases c <;> simp [heading]
  by_cases h : 19 ≤ i ∧ i ≤ 63 <;> simp [h] <;> omega

-- coverage: 5.1.19 | thak_iff | Inclusive arha boundary and the three excluded classes before lexical exceptions
theorem thak_iff (i : Nat) (c : Class) :
    .thak ∈ heading i c ↔
      19 ≤ i ∧ i ≤ 63 ∧ c ≠ .gopuccha ∧ c ≠ .numeral ∧ c ≠ .measure := by
  cases c <;> simp [heading]
  by_cases h : 19 ≤ i ∧ i ≤ 63
  · simp [h]
    omega
  · simp [h]

theorem heading_boundaries :
    heading 17 .ordinary = [] ∧ heading 18 .ordinary = [.thanj] ∧
    heading 63 .ordinary = [.thak] ∧ heading 64 .ordinary = [.thanj] ∧
    heading 114 .ordinary = [.thanj] ∧ heading 115 .ordinary = [] := by decide

/-- The seven niṣkādi entries as given in the Kāśikā on 5.1.20. -/
inductive Niskadi where
  | niska | pana | pada | masa | vaha | drona | sasti
  deriving DecidableEq

inductive Numeral where
  | panca | bahu | kati | tavat | yavat | vimsati | trimsat
  | catvarimsat | saptati | sata | dvisata | sahasra
  deriving DecidableEq

/-- The endings are morphological. The apparent -ti in kati is from ḍati
and does not exclude kan (Kāśikā on 5.1.22). -/
inductive Ending where
  | ti | sat | vatu | other
  deriving DecidableEq

def ending : Numeral → Ending
  | .vimsati | .saptati => .ti
  | .trimsat | .catvarimsat => .sat
  | .tavat | .yavat => .vatu
  | _ => .other

def regularNumeral (n : Numeral) : List Affix :=
  match ending n with
  | .ti | .sat => heading 37 .numeral
  | .vatu => [.kan false, .kan true]
  | .other => [.kan false]

inductive Base where
  | general (c : Class)
  | niskadi (w : Niskadi) (compound : Bool)
  | number (n : Numeral)
  | kamsa | surpa | satamana | vimsatika | vasana
  deriving DecidableEq

/-- Context of an ārhīya derivation without further sense-specific rules.
The śata test concerns identity of the denoted hundred. A different
hundred does not block the rule. The saṃjñā test is on the result. -/
structure Sense where
  sameHundred : Bool := false
  named : Bool := false

/-- Select a suffix before the compound rules. The numeral dviśata here
is an existing compound, distinct from forming a fresh dvigu below.
For 5.1.24 we follow the Kāśikā's yogavibhāga reading. -/
def select (s : Sense) : Base → List Affix
  | .general c => heading 37 c
  | .niskadi _ compound => if compound then [.thanj] else [.thak]
  | .number .sata => if s.sameHundred then regularNumeral .sata else [.than, .yat]
  | .number .vimsati | .number .trimsat => if s.named then [.kan false] else [.dvun]
  | .kamsa => [.tithan]
  | .surpa => .anj :: heading 37 .measure
  | .satamana | .vimsatika | .number .sahasra | .vasana => [.an]
  | .number n => regularNumeral n

-- coverage: 5.1.20 | niskadi_split | Compound status determines the pre-luk choice on the seven niṣkādi words
theorem niskadi_split (s : Sense) (w : Niskadi) (c : Bool) :
    (.thak ∈ select s (.niskadi w c) ↔ c = false) ∧
    (.thanj ∈ select s (.niskadi w c) ↔ c = true) := by
  cases c <;> simp [select]

-- coverage: 5.1.21 | sata_split | Ṭhan and yat compete with kan on simple śata with a compound control
theorem sata_split (s : Sense) :
    (select s (.number .sata) = [.than, .yat] ↔ s.sameHundred = false) ∧
    (select s (.number .sata) = [.kan false] ↔ s.sameHundred = true) ∧
    select s (.number .dvisata) = [.kan false] := by
  cases s with
  | mk same named => cases same <;> cases named <;> decide

-- coverage: 5.1.22 | regular_kan_iff | Ending exclusions before special rules on twelve numerals including kati
theorem regular_kan_iff (n : Numeral) :
    .kan false ∈ regularNumeral n ↔
      n ≠ .vimsati ∧ n ≠ .saptati ∧ n ≠ .trimsat ∧ n ≠ .catvarimsat := by
  cases n <;> decide

-- coverage: 5.1.23 | optional_it_iff | Augmented and plain kan are both available exactly on the two sampled vatu formations
theorem optional_it_iff (s : Sense) (n : Numeral) :
    (.kan true ∈ select s (.number n) ∧ .kan false ∈ select s (.number n)) ↔
    n = .tavat ∨ n = .yavat := by
  rcases s with ⟨h, m⟩
  cases n <;> cases h <;> cases m <;> decide

-- coverage: 5.1.24 | twenty_thirty | The non-name ḍvun override and name kan for twenty and thirty despite both ending exclusions
theorem twenty_thirty (s : Sense) (n : Numeral) (hn : n = .vimsati ∨ n = .trimsat) :
    regularNumeral n = [.thanj] ∧
    (select s (.number n) = [.dvun] ↔ s.named = false) ∧
    (select s (.number n) = [.kan false] ↔ s.named = true) := by
  rcases s with ⟨h, m⟩
  rcases hn with rfl | rfl <;> cases m <;> cases h <;> decide

-- coverage: 5.1.25 | kamsa_iff | Kaṃsa alone among these bases replaces the inherited measure suffix with ṭiṭhan
theorem kamsa_iff (s : Sense) (b : Base) :
    .tithan ∈ select s b ↔ b = .kamsa := by
  cases b with
  | general c => cases c <;> simp [select, heading]
  | niskadi w c => cases c <;> simp [select]
  | number n =>
    rcases s with ⟨h, m⟩
    cases n <;> cases h <;> cases m <;> decide
  | _ => simp [select, heading]

-- coverage: 5.1.26 | surpa_alternatives | Optional añ retains the inherited ṭhañ alternative on śūrpa
theorem surpa_alternatives (s : Sense) (a : Affix) :
    a ∈ select s .surpa ↔ a = .anj ∨ a = .thanj := by
  simp [select, heading]

-- coverage: 5.1.27 | an_iff | The four lexical aṇ overrides including sahasra against regular numeral kan
theorem an_iff (s : Sense) (b : Base) :
    .an ∈ select s b ↔ b = .satamana ∨ b = .vimsatika ∨ b = .number .sahasra ∨
      b = .vasana := by
  cases b with
  | general c => cases c <;> simp [select, heading]
  | niskadi w c => cases c <;> simp [select]
  | number n =>
    rcases s with ⟨h, m⟩
    cases n <;> cases h <;> cases m <;> decide
  | _ => simp [select, heading]

theorem numeral_controls :
    select {} (.number .kati) = [.kan false] ∧
    select {} (.number .saptati) = [.thanj] ∧
    select {} (.number .catvarimsat) = [.thanj] ∧
    regularNumeral .sahasra = [.kan false] ∧
    select {} (.number .sahasra) = [.an] := by decide

/-! ## Compound formation

We distinguish an affix responsible for the current adhyardha- formation
or taddhita-meaning dvigu from one applied to an existing compound.
This follows the Kāśikā on 5.1.20 and the commentators on SK 1693.
The caller supplies the affix choices available before this step and
the final member in its monetary, numeric or measuring sense. The four
initial members sampled here exclude the vārttika extension to bahu.
For a name the test concerns only the blocking of 5.1.28, leaving the
supplied choices untouched. We apply 5.1.29–35 only to non-names.
We follow the sūtra text on śata without the extra option in the gloss
on 5.1.35. The śāṇa alternatives are those through 5.1.35, before
5.1.36 can add aṇ after dvi or tri. No prati substitution is performed.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.29.htm
* https://sanskritvidya.com/panini/5/1/30
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.34.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.35.htm
-/

inductive First where
  | adhyardha | dvi | tri | panca
  deriving DecidableEq

inductive FinalMember where
  | kamsa | surpa | karsapana | sahasra | niska | bista
  | vimsatika | khari | pana | pada | masa | sata | sana
  deriving DecidableEq

inductive Formation where
  | fresh (p : First)
  | existing
  | unrelated
  deriving DecidableEq

/-- Each list entry is a possible outcome. An entry of none indicates
luk. An empty list means no candidate derivation reached this step. -/
def compound (o : Formation) (named : Bool) (w : FinalMember)
    (prior : List Affix) : List (Option Affix) :=
  match o, named, prior with
  | .fresh p, false, _ :: _ =>
    match w with
    | .karsapana | .sahasra => none :: prior.map some
    | .niska | .bista =>
      if p = .dvi ∨ p = .tri then none :: prior.map some else [none]
    | .vimsatika => [some .kha]
    | .khari => [some .ikan]
    | .pana | .pada | .masa | .sata => [some .yat]
    | .sana => [none, some .yat]
    | .kamsa | .surpa => [none]
  | _, _, _ => prior.map some

theorem no_derivation_from_empty (o : Formation) (n : Bool) (w : FinalMember) :
    compound o n w [] = [] := by
  cases o <;> cases n <;> rfl

theorem named_unchanged (o : Formation) (w : FinalMember) (xs : List Affix) :
    compound o true w xs = xs.map some := by
  cases o <;> rfl

-- coverage: 5.1.28 | luk_iff | Exact domain for an available luk branch across the sampled formations and final members through 5.1.35
theorem luk_iff (o : Formation) (named : Bool) (w : FinalMember)
    (a : Affix) (xs : List Affix) :
    none ∈ compound o named w (a :: xs) ↔
      (∃ p, o = .fresh p) ∧ named = false ∧
      (w = .kamsa ∨ w = .surpa ∨ w = .karsapana ∨ w = .sahasra ∨
       w = .niska ∨ w = .bista ∨ w = .sana) := by
  cases o with
  | fresh p =>
    cases named <;> cases w <;> simp [compound] <;> split <;> simp
  | _ => simp [compound]

/-- Compare dviśūrpam to a subsequent derivation on the already formed
dviśūrpa. In the latter the caller supplies ṭhañ without the añ option. -/
theorem surpa_stages :
    compound (.fresh .dvi) false .surpa (select {} .surpa) = [none] ∧
    compound .existing false .surpa (heading 37 .measure) = [some .thanj] ∧
    compound (.fresh .adhyardha) false .kamsa (select {} .kamsa) = [none] := by decide

-- coverage: 5.1.29 | optional_pair | Both retained and elided branches for sahasra and for the unsubstituted kārṣāpaṇa path
theorem optional_pair (p : First) :
    compound (.fresh p) false .sahasra (select {} (.number .sahasra)) =
      [none, some .an] ∧
    compound (.fresh p) false .karsapana [.tithan] = [none, some .tithan] := by
  exact ⟨rfl, rfl⟩

-- coverage: 5.1.30 | niska_retention | Only dvi and tri allow retention of the compound ṭhañ alongside luk for niṣka in the sample
theorem niska_retention (p : First) :
    let options := compound (.fresh p) false .niska (select {} (.niskadi .niska true))
    none ∈ options ∧ (some .thanj ∈ options ↔ p = .dvi ∨ p = .tri) ∧
      some .thak ∉ options := by
  cases p <;> decide

-- coverage: 5.1.31 | bista_retention | The dvi and tri restriction extends to bista on the inherited ṭhañ branch
theorem bista_retention (p : First) :
    let options := compound (.fresh p) false .bista (heading 37 .measure)
    none ∈ options ∧ (some .thanj ∈ options ↔ p = .dvi ∨ p = .tri) := by
  cases p <;> decide

/-- Characterize every case of obligatory overt replacement, independently
of the number and identity of the incoming alternatives. -/
theorem obligatory_iff (p : First) (w : FinalMember) (a : Affix)
    (xs : List Affix) (f : Affix) :
    compound (.fresh p) false w (a :: xs) = [some f] ↔
      (w = .vimsatika ∧ f = .kha) ∨ (w = .khari ∧ f = .ikan) ∨
      ((w = .pana ∨ w = .pada ∨ w = .masa ∨ w = .sata) ∧ f = .yat) := by
  cases w <;> simp [compound] <;> first | exact eq_comm | split <;> simp

-- coverage: 5.1.32 | kha_iff | Kha displaces both aṇ and its luk on fresh viṃśatika compounds for all four initials
theorem kha_iff (p : First) (w : FinalMember) :
    compound (.fresh p) false w (select {} .vimsatika) = [some .kha] ↔
    w = .vimsatika := by
  change compound (.fresh p) false w [.an] = [some .kha] ↔ _
  simp [obligatory_iff]

-- coverage: 5.1.33 | ikan_iff | Obligatory īkan exactly on fresh khārī compounds in the sample
theorem ikan_iff (p : First) (w : FinalMember) (a : Affix) (xs : List Affix) :
    compound (.fresh p) false w (a :: xs) = [some .ikan] ↔ w = .khari := by
  simp [obligatory_iff]

-- coverage: 5.1.34 | yat_iff | Obligatory yat on four fresh compound finals before supplementary extensions
theorem yat_iff (p : First) (w : FinalMember) (a : Affix) (xs : List Affix) :
    compound (.fresh p) false w (a :: xs) = [some .yat] ↔
      w = .pana ∨ w = .pada ∨ w = .masa ∨ w = .sata := by
  simp [obligatory_iff]

-- coverage: 5.1.35 | optional_yat | Optional yat with a luk alternative for śāṇa through 5.1.35 on the ṭhañ path
theorem optional_yat (p : First) (w : FinalMember) :
    compound (.fresh p) false w [.thanj] = [none, some .yat] ↔ w = .sana := by
  cases p <;> cases w <;> decide

theorem compound_controls :
    compound (.fresh .panca) false .niska [.thanj] = [none] ∧
    compound .unrelated false .niska [.thanj] = [some .thanj] ∧
    compound (.fresh .tri) true .kamsa [.tithan] = [some .tithan] ∧
    compound (.fresh .adhyardha) false .sana [.thanj] = [none, some .yat] := by decide

end Panini.Batch.B096
