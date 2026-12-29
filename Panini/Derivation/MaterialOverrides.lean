import Panini.Batch.B116
import Panini.Derivation.Material
import Panini.Derivation.Price
import Panini.Derivation.TaddhitaGrade
import Panini.Grammar.Paradigm
import Panini.Grammar.Phonemes

/-!
# Material derivatives, their exceptions, and measured quantities

We supply the intended sense, input case, lexical memberships and
conventional name status. We compare unaccented nominatives at pause.
An empty list means a route is unavailable in the indicated fragment.
No Sanskrit sentence parser, unrestricted inference of materials,
or inventory of all Vedic options is assumed.

Kāśikā on 4.3.145–156 and 5.4.29, including the second step on yāva
* https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/तृतीयः_पादः
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.145.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.146.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.147.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.160.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.29.htm
-/

namespace Panini.Derivation.MaterialOverrides

open Batch Grammar
open B097 (Vibhakti)
open B087 (Grain Gold)

def nominative (g : Paradigm.Gender) (w : String) (n : B063.Count := .sg) :=
  match w.toList.reverse with
  | 'a' :: front => Paradigm.forms (String.mk front.reverse) g .nom n
  | _ => []

def words (g : Paradigm.Gender) (stems : List String) :=
  stems.flatMap fun w => nominative g w

/-- Shared SLP spelling for aṇ, añ and mayaṭ. In particular this grades
the first vowel, tests for a vocalic suffix and performs the final edit. -/
def spell (base : String) (a : B087.Affix) : Option String := do
  let affix ← match a with
    | .«aṇ» => some Material.Suffix.an
    | .«añ» => some Material.Suffix.anj
    | .«mayaṭ» => some Material.Suffix.mayat
    | _ => none
  Phonemes.slpToIAST? (Material.render base affix)

/-! ## Belonging and modification

Only the dung example is licensed here in the belonging relation.
The separate derivation of gavya in 'cow's milk' is outside that
selector. A cow product or component instead uses the later yat rule.
-/

inductive CowReading where
  | belonging (r : B086.Referent) | material (s : B086.Sense)
  deriving DecidableEq, Repr

def cow (c : Vibhakti) (r : CowReading) : List String :=
  words .neuter <| match r with
  | .belonging x =>
    if c = .gen then (B086.belongedForms "go" x).filterMap Phonemes.slpToIAST? else []
  | .material s =>
    if B086.inScope .animate {genitive := c == .gen, sense := s}
    then B087.stems (.animal .go) (if s = .part then .part else .ordinary)
    else []

-- coverage: 4.3.145 | dung_only | Only the genitive belonging-to-a-cow reading with dung gives gomayam.
-- coverage: 4.3.160 | dung_only | Product and part readings of go give gavyam independently of the dung rule.
-- connects: Panini.Batch.B086 | Panini.Batch.B087 | dung_only | The genitive relation branches into belonging and the later material override on the same base.
theorem dung_only (c : Vibhakti) (r : CowReading) :
    (cow c r = ["gomayam"] ↔ c = .gen ∧ r = .belonging .dung) ∧
    (cow c r = ["gavyam"] ↔ c = .gen ∧ (r = .material .product ∨ r = .material .part)) := by
  by_cases h : c = .gen
  · subst c
    cases r with
    | belonging x => cases x <;> decide
    | material s => cases s <;> decide
  · have e : (c == .gen) = false := by simp [h]
    cases r <;> simp [cow, B086.inScope, h, e, words]

/-! ## Cereal products in ordinary speech

The rice cake is specifically a puroḍāśa. The naming test supplies
the conventional words for sesame oil, the barley preparation and the
flour cake. We take the examples' genders as given. A
svārtha continuation is explicitly requested for the named yāva
example. Named rice has no additional naming rule here.
-/

inductive Food where
  | flour | grain (g : Grain)
  deriving DecidableEq, Repr

def Food.kind : Food → B086.Kind
  | .flour => .other
  | .grain _ => .herb

def raw : Grain → String
  | .«vrīhi» => "vrIhi" | .tila => "tila" | .yava => "yava"

def first (b : Food) (cake named : Bool) : List String :=
  match b with
  | .flour =>
    (B086.forms B086.flour {conventionalName := named}).filterMap Phonemes.slpToIAST?
  | .grain g => (spell (raw g) (B087.grainSuffix g cake named)).toList

def food (b : Food) (c : Vibhakti) (cake named : Bool) : List String :=
  if B086.inScope b.kind {genitive := c == .gen, sense := .product} then
    let stems := first b cake named
    match b with
    | .grain .yava =>
      if named then words .masc (stems.flatMap fun w => B116.derivatives w .plain)
      else words .neuter stems
    | .grain .«vrīhi» => words (if cake then .masc else .neuter) stems
    | .grain .tila => words .neuter stems
    | .flour => words (if named then .masc else .neuter) stems
  else []

-- connects: Panini.Batch.B087 | Panini.Derivation.Material | grain_agreement | Independent marker-driven stem formation agrees with the prepared grain grades for all inputs.
theorem grain_agreement (g : Grain) (cake named : Bool) :
    first (.grain g) cake named = [B087.grainStem g cake named] := by
  cases g <;> cases cake <;> cases named <;> rfl

-- coverage: 4.3.146 | food_table | The unnamed flour derivative piṣṭamayam is made with obligatory mayaṭ.
-- coverage: 4.3.147 | food_table | Naming the flour preparation yields piṣṭakaḥ directly.
-- coverage: 4.3.148 | food_table | The rice cake takes mayaṭ, in contrast to aṇ on another rice product.
-- coverage: 4.3.149 | food_table | The non-name mayaṭ products contrast with named tailam and the initial yāva.
-- coverage: 5.4.29 | food_table | The generated yāva takes kan in a separate svārtha step.
-- connects: Panini.Batch.B087 | Panini.Batch.B116 | food_table | The naming decision changes the barley stem and hence its eligibility for a further kan.
theorem food_table (cake named : Bool) :
    food .flour .gen cake named = (if named then ["piṣṭakaḥ"] else ["piṣṭamayam"]) ∧
    food (.grain .«vrīhi») .gen cake named =
      (if cake then ["vrīhimayaḥ"] else ["vraiham"]) ∧
    food (.grain .tila) .gen cake named = (if named then ["tailam"] else ["tilamayam"]) ∧
    first (.grain .yava) cake named = (if named then ["yāva"] else ["yavamaya"]) ∧
    food (.grain .yava) .gen cake named = (if named then ["yāvakaḥ"] else ["yavamayam"]) := by
  cases cake <;> cases named <;> decide

theorem food_scope (b : Food) (c : Vibhakti) (cake named : Bool) :
    food b c cake named ≠ [] ↔ c = .gen := by
  by_cases h : c = .gen
  · subst c
    cases b with
    | flour => simp only [(food_table cake named).1]; split <;> decide
    | grain g =>
      cases g <;> simp only [(food_table cake named).2.1, (food_table cake named).2.2.1,
        (food_table cake named).2.2.2.2] <;> split <;> decide
  · simp [food, B086.inScope, h]


theorem food_information (b : Food) (cake named cake' named' : Bool) :
    food b .gen cake named = food b .gen cake' named' ↔
      if b = .grain .«vrīhi» then cake = cake' else named = named' := by
  cases b with
  | flour =>
    rw [(food_table cake named).1, (food_table cake' named').1]
    cases cake <;> cases cake' <;> cases named <;> cases named' <;> decide
  | grain g =>
    cases g <;>
      simp only [(food_table cake named).2.1, (food_table cake' named').2.1,
        (food_table cake named).2.2.1, (food_table cake' named').2.2.1,
        (food_table cake named).2.2.2.2, (food_table cake' named').2.2.2.2] <;>
      cases cake <;> cases cake' <;> cases named <;> cases named' <;> decide

/-! ## Register

For the general product and eligible part rules, excluding further lexical
overrides, share the scope and conventional speech choices with B086.
The Vedic provision is its own source of mayaṭ, including the garment
example. Its failure leaves the material suffixes of the earlier layer.
The lexical pitch for the examples below is supplied. It can affect
the history of an a suffix even where it does not affect the spelling.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.150.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.151.htm
-/

def registerChoices (b : B086.Source) (c : B086.Context) : List B086.Affix :=
  if B087.vedicChoice (c.register == .vedic) b.stem.toList = some .«mayaṭ» then
    if B086.inScope b.kind c then [.mayat] else []
  else B086.material b c

def registered (b : B086.Source) (c : B086.Context) (g : Paradigm.Gender)
    (n : B063.Count := .sg) :=
  (registerChoices b c).flatMap fun a =>
    (Phonemes.slpToIAST? (B086.spell b.stem a)).toList.flatMap fun w => nominative g w n

-- coverage: 4.3.150 | mayat_iff | Vedic two-vowel inputs require an eligible product or part. The speech use restriction is independent.
-- coverage: 4.3.151 | mayat_iff | The Vedic route excludes every occurrence of short u and the two named stems.
-- connects: Panini.Batch.B086 | Panini.Batch.B087 | mayat_iff | The same semantic gate controls the two separate grounds for mayaṭ in speech and verse.
theorem mayat_iff (b : B086.Source) (c : B086.Context) (h : b.stem ≠ "pizwa") :
    .mayat ∈ registerChoices b c ↔
      B086.inScope b.kind c = true ∧
      ((c.register = .speech ∧ c.useAs = .ordinary) ∨
       (c.register = .vedic ∧ B087.vowelCount b.stem.toList = 2 ∧
        'u' ∉ b.stem.toList ∧ b.stem.toList ≠ "varDra".toList ∧ b.stem.toList ≠ "bilva".toList)) := by
  have vedic := B087.vedicDvyac (c.register == .vedic) b.stem.toList
  simp only [beq_iff_eq] at vedic
  unfold registerChoices
  split
  · rename_i hv
    have yes := vedic.mp hv
    rw [iff_true_intro yes, or_true, and_true]
    cases B086.inScope b.kind c <;> decide
  · rename_i hv
    simpa only [iff_false_intro (mt vedic.mpr hv), or_false] using
      B086.mayatContext b c h

-- connects: Panini.Batch.B087 | Panini.Grammar.Paradigm | vedic_words | The excluded and surviving Vedic choices reach ordinary a-stem endings, including neuter plural dhūmamayāni.
theorem vedic_words :
    registered ⟨"darBa", .herb, .high⟩ {register := .vedic, useAs := .clothing}
      .neuter = ["darbhamayam"] ∧
    registered ⟨"darBa", .herb, .high⟩ {useAs := .clothing} .neuter = ["dārbham"] ∧
    registered ⟨"muYja", .herb, .high⟩ {register := .vedic} .neuter = ["mauñjam"] ∧
    registered ⟨"bilva", .tree, .low⟩ {register := .vedic} .masc = ["bailvaḥ"] ∧
    registered ⟨"DUma", .other, .high⟩ {register := .vedic} .neuter .pl =
      ["dhūmamayāni"] ∧
    registered ⟨"DUma", .other, .high⟩ {register := .vedic, sense := .part} .neuter = [] := by
  decide


/-! ## The priority of tālādi, gold and the marked continuation

Here the initial relation is always a genitively related product. A
measure means the resulting object, as in a gold coin. It is distinct
from the measure serving as the source below at 4.3.156.

The Nyāsa gives the non-mayaṭ prior of tapanīya and indrāyudha from
low initial pitch. For these two inputs B086's general menu also includes
optional mayaṭ in ordinary speech. Keep the whole menu when no special
rule fires. The other pitch values are immaterial to these comparisons.
For a second product use a fresh general derivation outside food,
clothing and names. We test just the vṛddha outputs of the first step.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.152.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.153.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.154.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.155.htm
-/

def source : B087.Material → B086.Source
  | .«tāla» => ⟨"tAla", .tree, .high⟩
  | .«śyāmāka» => ⟨"SyAmAka", .herb, .high⟩
  | .«indrāyudha» => ⟨"indrAyuDa", .other, .low⟩
  | .gold .«hāṭaka» => ⟨"hAwaka", .other, .high⟩
  | .gold .«jātarūpa» => ⟨"jAtarUpa", .other, .high⟩
  | .gold .«tapanīya» => ⟨"tapanIya", .other, .low⟩

def prior (m : B087.Material) :=
  ((B086.material (source m) {}).filterMap Material.read?).map Material.Suffix.late

def primary (m : B087.Material) (t : B087.Target) : List B087.Affix :=
  let chosen := B087.materialSuffix m t
  if t = .part then [] else if chosen = m.prior then prior m else [chosen]

def products (m : B087.Material) (t : B087.Target) :=
  words .neuter ((primary m t).filterMap (spell (source m).stem))

def gold (g : Gold) (coin : Bool) :=
  products (.gold g) (if coin then .measure else .ordinary)

-- connects: Panini.Batch.B086 | Panini.Batch.B087 | prior_agrees | The prior identified by the Nyāsa is always the last alternative of the independently built menu.
theorem prior_agrees (m : B087.Material) : (prior m).getLast? = some m.prior := by
  cases m with
  | gold g => cases g <;> decide
  | _ => decide

-- coverage: 4.3.152 | bow_and_list | Tāla changes from mayaṭ to aṇ for the bow. The two other examples displace the full earlier menu.
theorem bow_and_list :
    products .«tāla» .bow = ["tālam"] ∧
    products .«tāla» .ordinary = ["tālamayam"] ∧
    prior .«śyāmāka» = [.«mayaṭ»] ∧ products .«śyāmāka» .ordinary = ["śyāmākam"] ∧
    prior .«indrāyudha» = [.«mayaṭ», .«añ»] ∧
    products .«indrāyudha» .ordinary = ["aindrāyudham"] := by decide

-- coverage: 4.3.153 | gold_table | Three gold terms select aṇ for a measure, replacing either obligatory mayaṭ or the two prior alternatives.
-- connects: Panini.Batch.B087 | Panini.Derivation.Material | gold_table | The measure test feeds the marker and the actual gold stem to grade and final-vowel operations.
theorem gold_table (coin : Bool) :
    gold .«hāṭaka» coin = (if coin then ["hāṭakam"] else ["hāṭakamayam"]) ∧
    gold .«jātarūpa» coin = (if coin then ["jātarūpam"] else ["jātarūpamayam"]) ∧
    gold .«tapanīya» coin =
      (if coin then ["tāpanīyam"] else ["tapanīyamayam", "tāpanīyam"]) := by
  cases coin <;> decide

theorem gold_ambiguity (g : Gold) (w : String) :
    w ∈ gold g true ∧ w ∈ gold g false ↔ g = .«tapanīya» ∧ w = "tāpanīyam" := by
  cases g <;>
    simp [(gold_table true).1, (gold_table true).2.1, (gold_table true).2.2,
      (gold_table false).1, (gold_table false).2.1, (gold_table false).2.2] <;>
    rintro rfl <;> decide

/-- On a fresh ordinary product of a vṛddha derivative use the new
general default, except where the earlier ñit history intervenes. -/
def again (stem : String) (firstAffix : B087.Affix) : List B087.Affix :=
  if B004.initialGrade stem.data then
    if B087.nextSuffix .«vikāra» firstAffix = .«añ» then [.«añ»]
    else ((B086.generalChoices ⟨stem, .other, .high⟩ {}).filterMap Material.read?).map
      Material.Suffix.late
  else []

theorem again_eq (stem : String) (h : B004.initialGrade stem.data = true)
    (a : B087.Affix) :
    again stem a = [if a.«ñit» then .«añ» else .«mayaṭ»] := by
  rw [again, if_pos h, Material.default_mayat stem h]
  cases a <;> rfl

def continued (coin : Bool) : List (B087.Affix × String) :=
  let m := B087.Material.gold .«tapanīya»
  (primary m (if coin then .measure else .ordinary)).flatMap fun a =>
    let step := if a = .«aṇ» then Material.Suffix.an
      else if a = .«añ» then .anj else .mayat
    let firstStem := Material.render (source m).stem step
    let stems := (again firstStem a).filterMap (spell firstStem)
    (words .neuter stems).map (a, ·)

-- coverage: 4.3.155 | gold_continued | The ambiguous tāpanīya output preserves ñit history on the non-measure branch alone.
-- connects: Panini.Batch.B087 | Panini.Batch.B004 | gold_continued | The initial grade of the actual result gates the continuation that exposes the first suffix.
theorem gold_continued (coin : Bool) :
    continued coin =
      (if coin then [(.«aṇ», "tāpanīyamayam")] else [(.«añ», "tāpanīyam")]) := by
  cases coin <;> decide

theorem recover_measure (p q : Bool) :
    (continued p).map Prod.snd = (continued q).map Prod.snd ↔ p = q := by
  rw [gold_continued, gold_continued]
  cases p <;> cases q <;> decide


/-- The Nyāsa on 152 discusses a prior animal product, bārhiṇa.
For this very entry the tālādi exception defeats the usual continuation
from añ. Compare a metal of the rajatādi class. Both are restricted to
the initial añ branch and then a product, without the optional first
mayaṭ. The exceptional entry is lexical data supplied here. -/
inductive Origin where
  | peacock | silver | lead | iron
  deriving DecidableEq, Repr

def Origin.base : Origin → String
  | .peacock => "barhiRa" | .silver => "rajata" | .lead => "sIsa" | .iron => "loha"

def initial : Origin → List B087.Affix
  | .peacock =>
    ((B086.core ⟨"barhiRa", .animate, .high⟩).filterMap Material.read?).map Material.Suffix.late
  | .silver => B087.choices (.metal .rajata) .ordinary
  | .lead => B087.choices (.metal .«sīsa») .ordinary
  | .iron => B087.choices (.metal .loha) .ordinary

def further (b : Origin) : List (B087.Affix × String) :=
  (initial b).flatMap fun a =>
    let stem := Material.render b.base (if a = .«añ» then .anj else .an)
    let next := if stem = "bArhiRa" then [B087.Affix.«aṇ»] else again stem a
    next.flatMap fun s => (words .neuter (spell stem s).toList).map (s, ·)

-- coverage: 4.3.154 | peacock_priority | One animal and three metals initially select añ.
-- coverage: 4.3.155 | peacock_priority | The ordinary ñit continuation is defeated on the lexical bārhiṇa entry alone in the sample.
-- coverage: 4.3.152 | peacock_priority | The tālādi listing of bārhiṇa actually changes the second marker while hiding the difference in the segmental result.
-- connects: Panini.Batch.B086 | Panini.Batch.B087 | peacock_priority | The animal's first añ feeds the same continuation test as the metal suffixes.
theorem peacock_priority (b : Origin) :
    initial b = [.«añ»] ∧
    again (Material.render b.base .anj) .«añ» = [.«añ»] ∧
    (further b).map Prod.fst = [if b = .peacock then .«aṇ» else .«añ»] ∧
    (further b).map Prod.snd = words .neuter ((initial b).filterMap (spell b.base)) := by
  cases b <;> decide

theorem metal_words :
    further .peacock = [(.«aṇ», "bārhiṇam")] ∧
    further .silver = [(.«añ», "rājatam")] ∧
    further .lead = [(.«añ», "saisam")] ∧
    further .iron = [(.«añ», "lauham")] := by decide


/-! ## Purchase analogy, including compound luk

The source is a simple niṣka, śata (in the aśata use) or sahasra,
or a fresh non-name dvigu of two or three niṣkas or thousands.
Both the compound choice and the deletion option are transferred
to a genitive product. The purchase itself requires an instrumental
price. The two readings can share the gender of the item described.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.156.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.20.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.21.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.27.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.29.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.30.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.15.htm
-/

open TaddhitaGrade (Numeral)
open Elision (Slot Term)

inductive Quantity where
  | simple (p : B087.Price)
  | niskas (n : Numeral)
  | thousands (n : Numeral)
  deriving DecidableEq, Repr

def Quantity.parts : Quantity → String × String
  | .simple .«niṣka» => ("", "nizka")
  | .simple .«śata» => ("", "Sata")
  | .simple .sahasra => ("", "sahasra")
  | .niskas n => (n.stem, "nizka")
  | .thousands n => (n.stem, "sahasra")

def Quantity.base : Quantity → B096.Base
  | .simple .«niṣka» => .niskadi .niska false
  | .simple .«śata» => .number .sata
  | .simple .sahasra | .thousands _ => .number .sahasra
  | .niskas _ => .niskadi .niska true

def choices (q : Quantity) : List (Option B096.Affix) :=
  let base := B096.select {} q.base
  match q with
  | .simple _ => base.map some
  | .niskas n => B096.compound (.fresh n.first) false .niska base
  | .thousands n => B096.compound (.fresh n.first) false .sahasra base

/-- Only these five affixes arise. Ṭhan and ṭhak have different
grade behavior despite their identical overt sounds. -/
def term : B096.Affix → Option (Term String)
  | .thak => some TaddhitaGrade.Operation.thak.term
  | .thanj => some TaddhitaGrade.Operation.thanj.term
  | .an => some TaddhitaGrade.Operation.an.term
  | .yat => some TaddhitaGrade.Operation.yat.term
  | .than => some ⟨"Wan", ⟨.«ṭh», [.a]⟩⟩
  | _ => none

/-- A none in B096.compound records luk. It can only occur here after
a single earlier candidate, whose identity we preserve. -/
def slots (q : Quantity) : List (Slot String) :=
  (choices q).filterMap fun
    | some a => (term a).map Slot.overt
    | none =>
      match B096.select {} q.base with
      | [a] => (term a).map (Slot.elided (.named .luk))
      | _ => none

-- coverage: 5.1.29 | compound_slots | The numeral plus sahasra preserves aṇ in both the luk and overt histories.
-- coverage: 5.1.30 | compound_slots | A fresh dvi- or tri-niṣka compound retains ṭhañ in the corresponding histories.
-- connects: Panini.Batch.B096 | Panini.Elision | compound_slots | Recover the underlying candidate even on the silent branch and preserve its grade behavior.
theorem compound_slots (n : Numeral) :
    slots (.niskas n) = [.elided (.named .luk) TaddhitaGrade.Operation.thanj.term,
      .overt TaddhitaGrade.Operation.thanj.term] ∧
    slots (.thousands n) = [.elided (.named .luk) TaddhitaGrade.Operation.an.term,
      .overt TaddhitaGrade.Operation.an.term] := by
  cases n <;> decide

/-- B171's sampled numerals omit sahasra. We supply its numeral
designation here and apply 7.3.15 to the second member on that branch.
Niṣka comes directly from B171's measure list. -/
def prepared (q : Quantity) (s : Slot String) : String :=
  let a := (s.condition .anga).getD ""
  let (l, r) := q.parts
  match q with
  | .niskas _ =>
    let p := B171.compound l r a
    p.1 ++ p.2
  | .simple _ | .thousands _ => l ++ (if B171.marked a then B171.grade r else r)

def letter : Sound → Option Char
  | .«ṭh» => some 'W' | .a => some 'a' | .y => some 'y' | _ => none

def pricedStem (q : Quantity) (s : Slot String) : Option String := do
  let raw ← s.surface.mapM letter
  let b := prepared q s
  let ending := B173.thaSuffix b "" raw
  let bha := ending.head?.any (fun c => B158.vowel c || c == 'y')
  let before := if bha then B158.aiEdit (.tad .other) b.toList else b.toList
  Phonemes.slpToIAST? (String.mk (before ++ ending))

def inventory (q : Quantity) := (slots q).filterMap (pricedStem q)

inductive Relation where
  | purchase (r : B097.PurchaseRole)
  | material (s : B087.Sense)
  deriving DecidableEq, Repr

def allows (c : Vibhakti) : Relation → Bool
  | .purchase r => c == B097.governed (.purchase r) && r == .price
  | .material s => B086.inScope .other
      {genitive := c == .gen, sense := if s = .«vikāra» then .product
                                     else if s = .avayava then .part else .unrelated}

def measured (q : Quantity) (c : Vibhakti) (r : Relation) : List String :=
  if allows c r then inventory q else []

theorem allows_iff (c : Vibhakti) (r : Relation) :
    allows c r = true ↔
    (c = .ins ∧ r = .purchase .price) ∨ (c = .gen ∧ r = .material .«vikāra») := by
  cases r with
  | purchase p => cases p <;> cases c <;> decide
  | material s => cases s <;> cases c <;> decide

-- coverage: 4.3.156 | price_agreement | Actual purchase choices and segmental operations reproduce the three simple transferred menus only in the product reading.
-- connects: Panini.Batch.B087 | Panini.Batch.B096 | price_agreement | All three elementary measure outputs agree with the independent purchase selector and its spelling.
theorem price_agreement (p : B087.Price) (s : B087.Sense) :
    measured (.simple p) .gen (.material s) = B087.pricedStems s p := by
  cases p <;> cases s <;> decide

-- connects: Panini.Derivation.Price | Panini.Batch.B087 | purchase_control | Instrumental niṣka and sahasra in Price give the same stems as genitive products here.
theorem purchase_control :
    measured (.simple .«niṣka») .gen (.material .«vikāra») =
      Price.derive .ins (.bought .price) .niska ∧
    measured (.simple .sahasra) .gen (.material .«vikāra») =
      Price.derive .ins (.bought .price) .thousand := by decide

-- coverage: 4.3.156 | transfer_compounds | The transfer includes elision and both overt choices on each pair of fresh dvigus.
-- coverage: 7.3.15 | transfer_compounds | The overt aṇ branch on a numeral plus sahasra strengthens sahasra alone.
-- connects: Panini.Batch.B096 | Panini.Batch.B171 | transfer_compounds | Only the retained suffix licenses grade on the second member.
-- connects: Panini.Batch.B096 | Panini.Derivation.TaddhitaGrade | transfer_compounds | The new genitive derivation agrees with the existing instrumental purchase implementation for niṣkas.
theorem transfer_compounds (n : Numeral) :
    inventory (.niskas n) = [n.stem ++ "niṣka", n.stem ++ "naiṣkika"] ∧
    inventory (.thousands n) = [n.stem ++ "sahasra", n.stem ++ "sāhasra"] ∧
    words .neuter (measured (.niskas n) .gen (.material .«vikāra»)) =
      (TaddhitaGrade.derive (.counted n .niska) .ins .price).filterMap Phonemes.slpToIAST? := by
  cases n <;> decide


/-- Inverse at stem level. The source relation and case are intentionally
absent from the lookup key. The original affix and its deletion history
are both present in the returned slot. -/
abbrev Path := Quantity × Slot String

def quantities : List Quantity :=
  [.simple .«niṣka», .simple .«śata», .simple .sahasra,
   .niskas .two, .niskas .three, .thousands .two, .thousands .three]

def paths := quantities.flatMap fun q => (slots q).map (q, ·)

def observation (p : Path) := pricedStem p.1 p.2

def recover (w : String) : Option Path := paths.find? fun p => observation p == some w

theorem mem_paths (q : Quantity) (s : Slot String) :
    (q, s) ∈ paths ↔ s ∈ slots q := by
  have h : q ∈ quantities := by
    cases q with
    | simple p => cases p <;> decide
    | niskas n | thousands n => cases n <;> decide
  simp [paths, h]

theorem distinct :
    (paths.map observation).Nodup ∧ none ∉ paths.map observation ∧ paths.length = 12 := by
  decide +kernel

private theorem find_self {xs : List Path} (h : (xs.map observation).Nodup)
    {p : Path} (hp : p ∈ xs) :
    xs.find? (fun t => observation t == observation p) = some p := by
  induction xs with
  | nil => contradiction
  | cons t rest ih =>
    obtain ⟨hn, hr⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp
    · have ne : observation t ≠ observation p := fun eq =>
        hn (List.mem_map.mpr ⟨p, hmem, eq.symm⟩)
      rw [List.find?_cons_of_neg (by simpa using ne)]
      exact ih hr hmem

theorem recover_iff (q : Quantity) (s : Slot String) (w : String) :
    recover w = some (q,s) ↔ s ∈ slots q ∧ pricedStem q s = some w := by
  constructor
  · intro h
    unfold recover at h
    have hv := List.find?_some h
    exact ⟨(mem_paths q s).mp (List.mem_of_find?_eq_some h), eq_of_beq hv⟩
  · rintro ⟨hs,hw⟩
    have e : observation (q,s) = some w := hw
    rw [recover, ← e]
    exact find_self distinct.1 ((mem_paths q s).mpr hs)

theorem every_slot_realized (q : Quantity) (s : Slot String) (h : s ∈ slots q) :
    ∃ w, recover w = some (q,s) := by
  have hm := (mem_paths q s).mpr h
  cases he : observation (q,s) with
  | none => exact (distinct.2.1 (List.mem_map.mpr ⟨_, hm, he⟩)).elim
  | some w => exact ⟨w, (recover_iff ..).mpr ⟨h, he⟩⟩

/-- A single stem determines the measure and choice of suffix, yet the
same two source readings survive. Giving the source case resolves them. -/
theorem readings_iff (q : Quantity) (c : Vibhakti) (r : Relation) (w : String) :
    w ∈ measured q c r ↔
      (∃ s, recover w = some (q,s)) ∧
      ((c = .ins ∧ r = .purchase .price) ∨ (c = .gen ∧ r = .material .«vikāra»)) := by
  simp only [measured, ← allows_iff, recover_iff, inventory]
  cases allows c r <;> simp [List.mem_filterMap]

theorem quantity_unique {q q' : Quantity} {c c' : Vibhakti} {r r' : Relation}
    {w : String} (h : w ∈ measured q c r) (h' : w ∈ measured q' c' r') :
    q = q' ∧ (c = c' ↔ r = r') := by
  obtain ⟨⟨s,hs⟩, r₁⟩ := (readings_iff ..).mp h
  obtain ⟨⟨t,ht⟩, r₂⟩ := (readings_iff ..).mp h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
  refine ⟨rfl, ?_⟩
  rcases r₁ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases r₂ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem transfer_words :
    words .masc (measured (.simple .«śata») .gen (.material .«vikāra»)) =
      ["śatikaḥ", "śatyaḥ"] ∧
    words .neuter (measured (.simple .«śata») .ins (.purchase .price)) =
      ["śatikam", "śatyam"] ∧
    words .masc (measured (.niskas .two) .gen (.material .«vikāra»)) =
      ["dviniṣkaḥ", "dvinaiṣkikaḥ"] ∧
    words .masc (measured (.thousands .two) .gen (.material .«vikāra»)) =
      ["dvisahasraḥ", "dvisāhasraḥ"] ∧
    measured (.simple .«niṣka») .gen (.material .avayava) = [] ∧
    measured (.simple .«niṣka») .ins (.material .«vikāra») = [] ∧
    recover "dvaisahasra" = none := by decide +kernel

end Panini.Derivation.MaterialOverrides
