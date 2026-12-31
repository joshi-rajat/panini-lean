import Panini.Certified.SecondaryQualities
import Panini.Whole.Pass

/-!
# A price expression through the ārhīya prescriptions

We take an analysed supporting term, its case and role in a purchase,
the grammatical number of the support, independent evidence for the
number of units and the naming status of the product. The speaker has
chosen derivation. No affix, loss decision or rule address is supplied.
The output stores the actual marked affix, including iṭ, even under luk.

Source for the choices below is Kāśikāvṛtti on 5.1.18–37, especially
the two niṣka formations at 20 and 30, ḍati at 22, the scope of iṭ at
23, the two readings at 24, the protection from luk at 32, the three
śāṇa alternatives at 36 and the test of number evidence at 37.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/

A count uses the numeral inventory and morphological endings of B096.
Dviśata here is already a numeral, distinct from a fresh dvigu in
śata. The good bought for a hundred is distinct from that price.
Pāda and māṣa are measures. A fresh formation has adhyardha or a
dvigu in dvi, tri or pañcan. Naming suppresses ordinary loss, as in
Exchange. The parsed frame provides the evidence, including any lexical
evidence of number. We do not infer it from the spelling of a numeral.
We omit supplementary formations (including kārṣāpaṇa and alternate
śata), earlier luk on a base, nimitta 5.1.38–40, later phonology,
accent and inflection. The proofs concern the following closed lexicon.
-/

namespace Panini.Whole.CoinPrice

open Certified.Exchange
open Certified.SecondaryQualities.Defaults (carry exactThanj)
open Batch.B096 (Affix Numeral First Ending)
open Batch.B097 (Vibhakti PurchaseRole)

inductive Measure where
  | niska | pana | pada | masa | vaha | drona | bista | sana
  | prastha | kamsa | surpa | vimsatika
  deriving DecidableEq

def Measure.word : Measure → String
  | .niska => "niṣka" | .pana => "paṇa" | .pada => "pāda"
  | .masa => "māṣa" | .vaha => "vāha" | .drona => "droṇa"
  | .bista => "bista" | .sana => "śāṇa" | .prastha => "prastha"
  | .kamsa => "kaṃsa" | .surpa => "śūrpa" | .vimsatika => "viṃśatika"

def numeralWord : Numeral → String
  | .panca => "pañcan" | .bahu => "bahu" | .kati => "kati"
  | .tavat => "tāvat" | .yavat => "yāvat" | .vimsati => "viṃśati"
  | .trimsat => "triṃśat" | .catvarimsat => "catvāriṃśat"
  | .saptati => "saptati" | .sata | .dvisata => "śata" | .sahasra => "sahasra"

def fresh : First → Form
  | .adhyardha => .numerical "adhyardha"
  | .dvi => .dvigu "dvi"
  | .tri => .dvigu "tri"
  | .panca => .dvigu "pañcan"

inductive Stem where
  | count (n : Numeral)
  | unit (m : Measure) (first : Option First)
  | hundreds (first : First)
  | thousands (first : First)
  | khari (first : First)
  | mudga

structure Features where
  word : String
  form : Form
  kind : Batch.B096.Class
  numeral : Option Ending

def inspect : Stem → Features
  | .count n => ⟨numeralWord n, if n = .dvisata then .numerical "dvi" else .direct,
      .numeral, some (Batch.B096.ending n)⟩
  | .unit m first => ⟨m.word, (first.map fresh).getD .direct, .measure, none⟩
  | .hundreds p => ⟨"śata", fresh p, .numeral, some .other⟩
  | .thousands p => ⟨"sahasra", fresh p, .numeral, some .other⟩
  | .khari p => ⟨"khārī", fresh p, .measure, none⟩
  | .mudga => ⟨"mudga", .direct, .ordinary, none⟩

structure Input where
  stem : Stem
  naming : Bool := false
  source : Vibhakti := .ins
  role : PurchaseRole := .price
  number : Number := .singular
  evidence : Evidence := .none

def Input.info (x : Input) := inspect x.stem

def query (x : Input) (a : Affix) : Lexical :=
  { base := x.info.word, form := x.info.form, use := .purchase,
    number := x.info.numeral, naming := x.naming, proposal := a }

theorem purchaseScope : Arhiya .purchase := Or.inl rfl

/-! The competition is between sets of candidates. A weaker set supplies
a winner only in the absence of *any* stronger candidate. -/

def prefer {α : Type} (xs ys : List α) := if xs.isEmpty then ys else xs

def Wins {α : Type} (p q : α → Prop) (a : α) :=
  p a ∨ ((¬ ∃ b, p b) ∧ q a)

theorem prefer_iff {α : Type} {xs ys : List α} {p q : α → Prop}
    (hx : ∀ t, t ∈ xs ↔ p t) (hy : ∀ t, t ∈ ys ↔ q t) (a : α) :
    a ∈ prefer xs ys ↔ Wins p q a := by
  simp only [Wins, ← hx, ← hy]
  cases xs <;> simp [prefer]

theorem prefer_some {α : Type} (xs : List α) {ys : List α}
    (h : ∃ t, t ∈ ys) : ∃ t, t ∈ prefer xs ys := by
  cases xs with
  | nil => exact h
  | cons a l => exact ⟨a, by simp [prefer]⟩

/-- Try the inner heading, transmitting ṭhañ only outside its class. -/
def background (x : Input) :=
  [Affix.thak, .thanj].filter fun a =>
    if innerDefault (query x .thak, x.info.kind) then innerDefault (query x a, x.info.kind)
    else carry ⟨5,1,37,[],[a]⟩

def Background (x : Input) (a : Affix) :=
  (x.info.kind = .ordinary ∧ a = .thak) ∨ (x.info.kind ≠ .ordinary ∧ a = .thanj)

theorem background_iff (x : Input) (a : Affix) :
    a ∈ background x ↔ Background x a := by
  cases h : x.info.kind <;>
    simp [background, Background, exactInner.iff_spec, exactThanj.iff_spec,
      query, purchaseScope, h]

def numeric (x : Input) :=
  offer (licenses numberMenu (query x (.kan false))) [Affix.kan false]

def Numeric (x : Input) (a : Affix) :=
  (∃ e, x.info.numeral = some e ∧ e ≠ .ti ∧ e ≠ .sat) ∧ a = .kan false

theorem numeric_iff (x : Input) (a : Affix) :
    a ∈ numeric x ↔ Numeric x a := by
  simp [numeric, Numeric, offer_iff, exactNumber.iff_spec, Local, query, purchaseScope]

def inventory : List Affix :=
  [.thak, .than, .yat, .kan false, .dvun, .tithan, .anj, .thanj, .an]

def lexical (x : Input) :=
  inventory.filter fun a =>
    let q := query x a
    licenses coins q || licenses hundred q || licenses decades q ||
    licenses (namedMenu ["kaṃsa"] [.tithan]) q ||
    licenses (namedMenu ["śūrpa"] [.anj,.thanj]) q ||
    licenses (namedMenu ["śatamāna","viṃśatika","sahasra","vasana"] [.an]) q

def LexicalGrant (x : Input) (a : Affix) :=
  (x.info.form = .direct ∧ Niska x.info.word ∧ a = .thak) ∨
  (x.info.word = "śata" ∧ x.info.form = .direct ∧ (a = .than ∨ a = .yat)) ∨
  (Named x.info.form ∧ (x.info.word = "viṃśati" ∨ x.info.word = "triṃśat") ∧
    ((x.naming = false ∧ a = .dvun) ∨ (x.naming = true ∧ a = .kan false))) ∨
  (Named x.info.form ∧ x.info.word = "kaṃsa" ∧ a = .tithan) ∨
  (Named x.info.form ∧ x.info.word = "śūrpa" ∧ (a = .anj ∨ a = .thanj)) ∨
  (Named x.info.form ∧ (x.info.word = "śatamāna" ∨ x.info.word = "viṃśatika" ∨
    x.info.word = "sahasra" ∨ x.info.word = "vasana") ∧ a = .an)

theorem lexical_iff (x : Input) (a : Affix) : a ∈ lexical x ↔ LexicalGrant x a := by
  have bound : LexicalGrant x a → a ∈ inventory := by
    rintro (⟨_,_,rfl⟩ | ⟨_,_,rfl|rfl⟩ | ⟨_,_,⟨_,rfl⟩|⟨_,rfl⟩⟩ |
      ⟨_,_,rfl⟩ | ⟨_,_,rfl|rfl⟩ | ⟨_,_,rfl⟩) <;> simp [inventory]
  unfold lexical
  rw [List.mem_filter]
  simp only [Bool.or_eq_true, exactCoins.iff_spec, exactHundred.iff_spec,
    exactDecades.iff_spec, exactKamsa.iff_spec, exactBasket.iff_spec, exactFour.iff_spec,
    Local, query, purchaseScope, true_and, or_assoc]
  exact ⟨And.right, fun h => ⟨bound h,h⟩⟩

def ordinary (x : Input) := prefer (lexical x) (prefer (numeric x) (background x))

def Ordinary (x : Input) := Wins (LexicalGrant x) (Wins (Numeric x) (Background x))

theorem ordinary_iff (x : Input) (a : Affix) : a ∈ ordinary x ↔ Ordinary x a :=
  prefer_iff (lexical_iff x) (prefer_iff (numeric_iff x) (background_iff x)) a

theorem ordinary_some (x : Input) : ∃ a, a ∈ ordinary x := by
  apply prefer_some
  apply prefer_some
  by_cases h : x.info.kind = .ordinary
  · exact ⟨.thak, (background_iff _ _).mpr (.inl ⟨h,rfl⟩)⟩
  · exact ⟨.thanj, (background_iff _ _).mpr (.inr ⟨h,rfl⟩)⟩

/-! Compound-specific grants are audible. Viṃśatika, khārī and the
paṇa group replace the earlier award. Śāṇa adds alternatives while
leaving the earlier ṭhañ subject to the ordinary test for loss. -/

def replacements (x : Input) :=
  [Affix.kha, .ikan, .yat].filter fun a =>
    let q := query x a
    licenses (compoundChoice ["viṃśatika"] .kha) q ||
    licenses (compoundChoice ["khārī"] .ikan) q ||
    licenses (compoundChoice ["paṇa","pāda","māṣa","śata"] .yat) q

def Replacement (x : Input) (a : Affix) :=
  (Compound x.info.form ∧ x.info.word = "viṃśatika" ∧ a = .kha) ∨
  (Compound x.info.form ∧ x.info.word = "khārī" ∧ a = .ikan) ∨
  (Compound x.info.form ∧
    (x.info.word = "paṇa" ∨ x.info.word = "pāda" ∨ x.info.word = "māṣa" ∨
      x.info.word = "śata") ∧ a = .yat)

theorem replacements_iff (x : Input) (a : Affix) :
    a ∈ replacements x ↔ Replacement x a := by
  have bound : Replacement x a → a ∈ [Affix.kha, .ikan, .yat] := by
    rintro (⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩) <;> simp
  unfold replacements
  rw [List.mem_filter]
  simp only [Bool.or_eq_true, exactTwenty.iff_spec, exactKhari.iff_spec,
    exactCoinYat.iff_spec, Local, query, purchaseScope, true_and, or_assoc]
  exact ⟨And.right, fun h => ⟨bound h,h⟩⟩

def weight (x : Input) (a : Affix) : Weight :=
  ⟨.purchase, x.info.form, x.info.word, .visible a, x.naming⟩

def additions (x : Input) :=
  offer (weightRun false (weight x .yat)) [Affix.yat] ++
  offer (weightRun true (weight x .an)) [Affix.an]

def Addition (x : Input) (a : Affix) :=
  ((x.info.word = "śāṇa" ∧ Compound x.info.form) ∧ a = .yat) ∨
  ((x.info.word = "śāṇa" ∧ TwoThree x.info.form) ∧ a = .an)

theorem additions_iff (x : Input) (a : Affix) : a ∈ additions x ↔ Addition x a := by
  simp [additions, Addition, offer_iff, exactWeight.iff_spec, exactSmallWeight.iff_spec,
    weight, WeightChoices, purchaseScope]

inductive Plan where
  | audible (a : Affix)
  | regular (a : Affix)
  deriving DecidableEq

def select (x : Input) :=
  prefer ((replacements x).map Plan.audible)
    (((additions x).map Plan.audible) ++ ((ordinary x).map Plan.regular))

def Selected (x : Input) := Wins
  (fun p => ∃ a, Replacement x a ∧ Plan.audible a = p)
  (fun p => (∃ a, Addition x a ∧ Plan.audible a = p) ∨
            (∃ a, Ordinary x a ∧ Plan.regular a = p))

-- connects: Panini.Certified.SecondaryQualities | Panini.Certified.Exchange | selection | Resolve the two defaults, lexical and numerical overrides, protected compound awards and the additive śāṇa alternatives on a single price expression.
theorem selection (x : Input) (p : Plan) : p ∈ select x ↔ Selected x p := by
  apply prefer_iff
  · intro t
    simp only [List.mem_map, replacements_iff]
  · intro t
    simp only [List.mem_append, List.mem_map, additions_iff, ordinary_iff]

theorem selected_some (x : Input) : ∃ p, p ∈ select x := by
  obtain ⟨a,h⟩ := ordinary_some x
  apply prefer_some
  exact ⟨.regular a, List.mem_append_right _ (List.mem_map.mpr ⟨a,h,rfl⟩)⟩

/-! Editing a particular award. The optional augment is on kan alone,
and the local loss tests receive the citation of the actual affix. -/

def augment (x : Input) (a : Affix) :=
  a :: offer (a == .kan false && licenses itMenu (query x (.kan true))) [.kan true]

def Augmented (x : Input) (a b : Affix) :=
  b = a ∨ ((a = .kan false ∧ x.info.numeral = some .vatu) ∧ b = .kan true)

theorem augment_iff (x : Input) (a b : Affix) : b ∈ augment x a ↔ Augmented x a b := by
  simp [augment, Augmented, offer_iff, exactAugment.iff_spec, Local, query, purchaseScope]

def citation : Affix → String
  | .thak => "ṭhak" | .thanj => "ṭhañ" | .than => "ṭhan" | .an => "aṇ"
  | .kan false => "kan" | .kan true => "iṭ+kan" | .dvun => "ḍvun"
  | .yat => "yat" | .anj => "añ" | .tithan => "ṭiṭhan"
  | .kha => "kha" | .ikan => "īkan" | .cha => "cha" | .dhanj => "ḍhañ"

def lossQuery (x : Input) (a : Affix) (t : LossTrace) : Loss :=
  ⟨x.info.form, x.info.word, .purchase, citation a, t, x.naming⟩

def drops (x : Input) (a : Affix) :=
  processLoss (fun q => q.form.eligible) false (lossQuery x a (.luk (citation a)))

def retains (x : Input) (a : Affix) :=
  let q := lossQuery x a (.visible (citation a))
  processLoss coinLoss true q || processLoss (smallLoss "niṣka") true q ||
    processLoss (smallLoss "bista") true q

def Drops (x : Input) := x.naming = false ∧ Compound x.info.form

def Retains (x : Input) :=
  (Drops x ∧ (x.info.word = "kārṣāpaṇa" ∨ x.info.word = "sahasra")) ∨
  (x.naming = false ∧ TwoThree x.info.form ∧ x.info.word = "niṣka") ∨
  (x.naming = false ∧ TwoThree x.info.form ∧ x.info.word = "bista")

theorem drops_iff (x : Input) (a : Affix) : drops x a = true ↔ Drops x := by
  simp [drops, Drops, exactLoss.iff_spec, lossQuery, LossScope, purchaseScope]

theorem retains_iff (x : Input) (a : Affix) : retains x a = true ↔ Retains x := by
  simp [retains, Retains, Drops, exactCoinLoss.iff_spec, exactNiskaLoss.iff_spec,
    exactBistaLoss.iff_spec, lossQuery, LossScope, Certified.Exchange.Alternative, purchaseScope,
    and_assoc, or_assoc]

structure Result where
  affix : Affix
  elided : Bool
  deriving DecidableEq

def realize (x : Input) (a : Affix) : List Result :=
  if drops x a then ⟨a,true⟩ :: offer (retains x a) [⟨a,false⟩]
  else [⟨a,false⟩]

def Realization (x : Input) (a : Affix) (r : Result) :=
  (Drops x ∧ r = ⟨a,true⟩) ∨ ((¬ Drops x ∨ Retains x) ∧ r = ⟨a,false⟩)

theorem realize_iff (x : Input) (a : Affix) (r : Result) :
    r ∈ realize x a ↔ Realization x a r := by
  by_cases h : Drops x <;>
    simp [realize, Realization, drops_iff, retains_iff, offer_iff, h]

def edit (x : Input) : Plan → List Result
  | .audible a => [⟨a,false⟩]
  | .regular a => (augment x a).flatMap (realize x)

def Edited (x : Input) (p : Plan) (r : Result) : Prop :=
  match p with
  | .audible a => r = ⟨a,false⟩
  | .regular a => ∃ b, Augmented x a b ∧ Realization x b r

theorem edit_iff (x : Input) (p : Plan) (r : Result) :
    r ∈ edit x p ↔ Edited x p r := by
  cases p <;> simp [edit, Edited, List.mem_flatMap, augment_iff, realize_iff]

theorem edit_some (x : Input) (p : Plan) : ∃ r, Edited x p r := by
  cases p with
  | audible a => exact ⟨⟨a,false⟩,rfl⟩
  | regular a =>
    by_cases h : Drops x
    · exact ⟨⟨a,true⟩,a,.inl rfl,.inl ⟨h,rfl⟩⟩
    · exact ⟨⟨a,false⟩,a,.inl rfl,.inr ⟨.inl h,rfl⟩⟩

/-! The selected grammatical identity and its actual history are
transferred together into the instrumental construction. -/

def trade (x : Input) (r : Result) : Trade :=
  { base := x.info.word, form := x.info.form, classOf := x.info.kind,
    source := x.source, relation := .buys x.role, number := x.number,
    naming := x.naming, evidence := x.evidence, prior := .given r.affix r.elided,
    result := if r.elided then .luk r.affix else .visible r.affix }

def Supported (x : Input) :=
  x.source = .ins ∧ x.role = .price ∧
    (x.number = .singular ∨ x.evidence = .lexical ∨ x.evidence = .circumstantial)

theorem trade_iff (x : Input) (r : Result) :
    run purchase current (trade x r) = true ↔ Supported x := by
  cases h : r.elided <;>
    simp [exactPrice.iff_spec, Price, Inherited, Supported, trade, h]

def paths (x : Input) :=
  (select x).flatMap fun p =>
    ((edit x p).filter fun r => run purchase current (trade x r)).map (p, ·)

def Derivation (x : Input) (p : Plan) (r : Result) :=
  Supported x ∧ Selected x p ∧ Edited x p r

-- connects: Panini.Certified.SecondaryQualities | Panini.Certified.Exchange | path_iff | Each productive price analysis preserves the very affix that won, its iṭ history and the correct ordinary or protected fate through valuation.
theorem path_iff (x : Input) (p : Plan) (r : Result) :
    (p,r) ∈ paths x ↔ Derivation x p r := by
  simp only [paths, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq,
    selection, edit_iff, trade_iff, Derivation]
  constructor
  · rintro ⟨q,h,s,⟨k,g⟩,rfl,rfl⟩
    exact ⟨g,h,k⟩
  · rintro ⟨g,h,k⟩
    exact ⟨p,h,r,⟨k,g⟩,rfl,rfl⟩

theorem every_award (x : Input) (h : Supported x) (p : Plan) (k : Selected x p) :
    ∃ r, (p,r) ∈ paths x := by
  obtain ⟨r,t⟩ := edit_some x p
  exact ⟨r,(path_iff _ _ _).mpr ⟨h,k,t⟩⟩

def grammar : Pass Input Plan Result where
  accepts := Supported
  allows := Derivation
  run := paths
  checked := path_iff
  progress := by
    intro x
    constructor
    · intro h
      obtain ⟨p,k⟩ := selected_some x
      obtain ⟨r,t⟩ := edit_some x p
      exact ⟨p,r,h,(selection _ _).mp k,t⟩
    · rintro ⟨_,_,h,_⟩
      exact h

-- connects: Panini.Certified.Exchange | Panini.Whole.Pass | complete | Recover every supported price trace and reject every trace with no licensed selection and modification on the same input.
theorem complete (x : Input) (r : Result) :
    r ∈ grammar.outputs x ↔ Supported x ∧ ∃ p, Selected x p ∧ Edited x p r := by
  rw [grammar.realizes]
  exact exists_and_left

theorem progress (x : Input) : Supported x ↔ paths x ≠ [] := grammar.productive x

/-! Termination is structural. Each lexical scan is finite, each
winning award has a single edit stage and each edit goes through the
price test once. Erasing the price test on its domain lets us bound
the full trace list without enumerating cases, roles or evidence. -/

def pending (s : Stem) (named : Bool) :=
  let x : Input := { stem := s, naming := named }
  (select x).flatMap (edit x)

theorem delivered (x : Input) (h : Supported x) :
    grammar.outputs x = pending x.stem x.naming := by
  have keep (p : Plan) :
      ((edit x p).filter fun r => run purchase current (trade x r)) = edit x p :=
    List.filter_eq_self.mpr fun r _ => (trade_iff x r).mpr h
  simp [Pass.outputs, grammar, paths, List.map_flatMap, Function.comp_def, keep]
  rfl

theorem rejected (x : Input) (h : ¬ Supported x) : grammar.outputs x = [] := by
  have nil : paths x = [] := by
    exact Classical.byContradiction fun k => h ((progress x).mpr k)
  simp [Pass.outputs,grammar,nil]

set_option maxHeartbeats 1200000 in
theorem pending_bound (s : Stem) (n : Bool) :
    (pending s n).length ≤ 3 ∧ (pending s n).Nodup := by
  cases s with
  | count c => cases c <;> cases n <;> decide +kernel
  | unit m p =>
    cases p with
    | none => cases m <;> cases n <;> decide +kernel
    | some i => cases m <;> cases i <;> cases n <;> decide +kernel
  | hundreds p | thousands p | khari p => cases p <;> cases n <;> decide +kernel
  | mudga => cases n <;> decide +kernel

theorem bounded (x : Input) :
    (grammar.outputs x).length ≤ 3 ∧ (grammar.outputs x).Nodup := by
  by_cases h : Supported x
  · rw [delivered x h]
    exact pending_bound _ _
  · simp [rejected x h]

/-- The contrast between paying with one niṣka and the four fresh
formations. Analyzing the number of the supporting expression remains
independent of the number of coins expressed inside a compound. -/
theorem niska (x : Input) (h : Supported x) (p : Option First) :
    x.stem = .unit .niska p → grammar.outputs x = match p with
      | none => [⟨.thak,false⟩]
      | some i =>
        if x.naming then [⟨.thanj,false⟩]
        else if i = .dvi ∨ i = .tri then [⟨.thanj,true⟩,⟨.thanj,false⟩]
        else [⟨.thanj,true⟩] := by
  intro e
  rw [delivered x h, e]
  cases p with
  | none => cases x.naming <;> decide +kernel
  | some i => cases i <;> cases x.naming <;> decide +kernel

/-- Tāvat allows iṭ on the awarded kan. Kati has incidental ti and
saptati has the significant ending that prevents kan. -/
theorem numeral_controls :
    grammar.outputs { stem := .count .tavat } =
      [⟨.kan false,false⟩,⟨.kan true,false⟩] ∧
    grammar.outputs { stem := .count .kati } = [⟨.kan false,false⟩] ∧
    grammar.outputs { stem := .count .saptati } = [⟨.thanj,false⟩] ∧
    grammar.outputs { stem := .count .trimsat } = [⟨.dvun,false⟩] ∧
    grammar.outputs { stem := .count .trimsat, naming := true } = [⟨.kan false,false⟩] := by
  decide +kernel

/-- The upper bound is attained. Only the residual ṭhañ is lost.
A change in the numeral removes aṇ, and paṇa forces audible yat. -/
theorem weight_controls :
    grammar.outputs { stem := .unit .sana (some .dvi) } =
      [⟨.yat,false⟩,⟨.an,false⟩,⟨.thanj,true⟩] ∧
    grammar.outputs { stem := .unit .sana (some .panca) } =
      [⟨.yat,false⟩,⟨.thanj,true⟩] ∧
    grammar.outputs { stem := .unit .pana (some .dvi) } = [⟨.yat,false⟩] ∧
    grammar.outputs { stem := .unit .niska (some .dvi) } =
      [⟨.thanj,true⟩,⟨.thanj,false⟩] := by
  decide +kernel

theorem scope_controls :
    grammar.outputs { stem := .count .sata } = [⟨.than,false⟩,⟨.yat,false⟩] ∧
    grammar.outputs { stem := .count .dvisata } = [⟨.kan false,false⟩] ∧
    grammar.outputs { stem := .hundreds .dvi } = [⟨.yat,false⟩] ∧
    grammar.outputs { stem := .thousands .panca } = [⟨.an,true⟩,⟨.an,false⟩] ∧
    grammar.outputs { stem := .unit .surpa (some .tri) } = [⟨.anj,true⟩,⟨.thanj,true⟩] := by
  decide +kernel

theorem price_controls :
    grammar.outputs { stem := .unit .prastha none, number := .dual } = [] ∧
    grammar.outputs { stem := .mudga, number := .plural, evidence := .circumstantial } =
      [⟨.thak,false⟩] ∧
    grammar.outputs { stem := .mudga, number := .plural } = [] ∧
    grammar.outputs { stem := .count .panca, number := .plural, evidence := .lexical } =
      [⟨.kan false,false⟩] ∧
    grammar.outputs { stem := .unit .sana (some .dvi), role := .implement } = [] ∧
    grammar.outputs { stem := .unit .niska (some .dvi), role := .buyer } = [] ∧
    grammar.outputs { stem := .count .tavat, source := .gen } = [] := by
  decide +kernel

end Panini.Whole.CoinPrice
