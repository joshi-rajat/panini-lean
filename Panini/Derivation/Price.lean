import Panini.Batch.B096
import Panini.Batch.B097
import Panini.Batch.B098

/-!
# Prices, payments and quantities in the ārhīya section

The input case is the case of the price or quantity in a paraphrase. The
output is an unaccented IAST stem, before agreement and declension. In
particular, "bought for five" and "having five as its price" have different
sources. A measure used as a simple purchase price denotes a single unit.
All compounds below are freshly formed non-name dvigus. There is no attempt
to infer units, roles, or compound status from orthography.

The five simple bases are a test lexicon. Empty output can mean that a
combination falls outside that lexicon. The two explicit extensions of
B097's payment and capacity samples are sahasra and kuḍava respectively.
The purchase branch uses B096 to include prices outside B097's word list.

References, Kāśikā unless specified otherwise
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.20.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.22.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.27.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.45.htm
* https://sanskritvidya.com/panini/5/1/47 (also Siddhāntakaumudī for sahasra)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.52.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.56.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.57.htm
-/

namespace Panini.Derivation.Price

open Panini.Batch

inductive Item where
  | five | thousand | prastha | kudava | niska
  deriving DecidableEq, Repr

def Item.earlier : Item → B096.Base
  | .five => .number .panca
  | .thousand => .number .sahasra
  | .prastha | .kudava => .general .measure
  | .niska => .niskadi .niska false

def Item.slp : Item → String
  | .five => "paYcan"
  | .thousand => "sahasra"
  | .prastha => "prasTa"
  | .kudava => "kuqava"
  | .niska => "nizka"

def Item.base : Item → B098.Base
  | .five => .word "pañcan"
  | .thousand => .word "sahasra"
  | .prastha => .unit "prastha"
  | .kudava => .unit "kuḍava"
  | .niska => .word "niṣka"

def fromEarlier : B096.Affix → Option B098.Choice
  | .kan false => some .kan
  | .an => some .an
  | .thanj => some .thanj
  | .thak => some .thak
  | _ => none

def fromOutcome : B097.Outcome → Option B098.Choice
  | .overt .kan => some .kan
  | .overt .aR => some .an
  | .overt .WaY => some .thanj
  | .overt .Wak => some .thak
  | _ => none

def defaults (i : Item) := (B096.select {} i.earlier).filterMap fromEarlier

inductive Frame where
  | bought (asRole : B097.PurchaseRole)
  | field (asRole : B097.SowingRole)
  | payment (kind : B097.Payment)
  | capacity (verb : B097.Use)
  | has (rel : B098.Relation)
  deriving Repr

def sup : B097.Vibhakti → B098.Sup
  | .nom => .nom
  | .acc => .acc
  | _ => .other

def byRole (c : B097.Vibhakti) (r : B097.Relation) (i : Item) :=
  (B097.derive c r (.word i.slp)).filterMap fromOutcome

def choose (c : B097.Vibhakti) (f : Frame) (i : Item) : List B098.Choice :=
  match f with
  | .bought p =>
    if c = B097.governed (.purchase p) ∧ p = .price then defaults i else []
  | .field p => byRole c (.field p) i
  | .payment k =>
    if i = .thousand then
      if c = B097.governed (.givenIn k) ∧ k ≠ .other then defaults i else []
    else byRole c (.givenIn k) i
  | .capacity v =>
    if i = .kudava then
      if c = B097.governed (.capacity v) then defaults i else []
    else byRole c (.capacity v) i
  | .has r => B098.select (sup c) .ordinary i.base (.ofIt r)

def derive (c : B097.Vibhakti) (f : Frame) (i : Item) :=
  (choose c f i).map (B098.render i.base)

/-- Independent specification of the input case, before the B098 projection. -/
def source : Frame → B097.Vibhakti
  | .bought _ => .ins
  | .field _ => .gen
  | .capacity _ => .acc
  | .payment _ | .has _ => .nom

/-- Lexical coverage and semantic role, independently of affix spelling. -/
def supported : Frame → Item → Bool
  | .bought .price, _ => true
  | .field .seed, .prastha => true
  | .payment k, .five | .payment k, .thousand => k != .other
  | .capacity _, .prastha | .capacity _, .kudava => true
  | .has .measure, .prastha | .has .measure, .kudava | .has .measure, .thousand => true
  | .has .share, .five | .has .price, .five | .has .wage, .five
  | .has .share, .thousand | .has .price, .thousand | .has .wage, .thousand => true
  | _, _ => false

-- coverage: 5.1.37 | purchase_agrees | The two simple prices shared with B097 use the instrumental and exclude buyer and implement.
-- connects: Panini.Batch.B096 | Panini.Batch.B097 | purchase_agrees | Affix identity agrees on prastha and niṣka after restricting by purchase role and case.
theorem purchase_agrees (c : B097.Vibhakti) (p : B097.PurchaseRole) (i : Item)
    (hi : i = .prastha ∨ i = .niska) :
    choose c (.bought p) i = byRole c (.purchase p) i := by
  rcases hi with rfl | rfl <;> cases c <;> cases p <;> decide

-- coverage: 5.1.45 | choices | Only seed quantity in the genitive gives a field derivative in the prastha sample.
-- coverage: 5.1.47 | choices | Five payment readings with nominative five or thousand inherit their respective numeral affixes.
-- coverage: 5.1.52 | choices | For the three capacity verbs, prastha and kuḍava require the accusative.
-- coverage: 5.1.56 | choices | Nominative five and thousand in the share, value and wage readings recover the earlier defaults.
-- coverage: 5.1.57 | choices | Nominative measures prastha, kuḍava and sahasra recover the earlier defaults.
-- connects: Panini.Batch.B096 | Panini.Batch.B098 | choices | The possessive readings return precisely the licensed earlier choices on the shared lexicon.
-- connects: Panini.Batch.B097 | Panini.Batch.B098 | choices | The projected case and semantic roles govern which choices reach the shared stem operation.
theorem choices (c : B097.Vibhakti) (f : Frame) (i : Item) :
    choose c f i = if c = source f ∧ supported f i then defaults i else [] := by
  cases f with
  | bought p => cases p <;> cases i <;> cases c <;> decide
  | field p => cases p <;> cases i <;> cases c <;> decide
  | payment k => cases k <;> cases i <;> cases c <;> decide
  | capacity v => cases v <;> cases i <;> cases c <;> decide
  | has r => cases r <;> cases i <;> cases c <;> decide

/-- Expected spellings, independent of the affix and grade algorithms. -/
def Item.form : Item → String
  | .five => "pañcaka"
  | .thousand => "sāhasra"
  | .prastha => "prāsthika"
  | .kudava => "kauḍavika"
  | .niska => "naiṣkika"

-- coverage: 5.1.20 | simple_forms | Simple niṣka uses ṭhak and gives naiṣkika.
-- coverage: 5.1.22 | simple_forms | Pañcan takes kan and gives pañcaka.
-- coverage: 5.1.27 | simple_forms | Sahasra takes aṇ and gives sāhasra.
-- connects: Panini.Batch.B096 | Panini.Batch.B098 | simple_forms | The earlier affix and the later spelling operation jointly predict all five stems.
theorem simple_forms (i : Item) :
    (defaults i).map (B098.render i.base) = [i.form] ∧
    defaults i = [match i with
      | .five => .kan
      | .thousand => .an
      | .niska => .thak
      | _ => .thanj] := by
  cases i <;> decide

theorem realizes (c : B097.Vibhakti) (f : Frame) (i : Item) :
    derive c f i = if c = source f ∧ supported f i then [i.form] else [] := by
  unfold derive
  rw [choices]
  split
  · exact (simple_forms i).1
  · rfl

theorem mem_derive (c : B097.Vibhakti) (f : Frame) (i : Item) (w : String) :
    w ∈ derive c f i ↔ c = source f ∧ supported f i ∧ w = i.form := by
  rw [realizes]
  split <;> simp_all

/-- In the shared price readings the same numeral has the same affix and
spelling. Even a perfect reading of the stem cannot select the source case. -/
-- connects: Panini.Batch.B097 | Panini.Batch.B098 | price_ambiguity | The purchase and value paraphrases require different source cases for the same numerical amount.
theorem price_ambiguity (c : B097.Vibhakti) (i : Item)
    (hi : i = .five ∨ i = .thousand) :
    (i.form ∈ derive c (.bought .price) i ↔ c = .ins) ∧
    (i.form ∈ derive c (.has .price) i ↔ c = .nom) ∧
    choose .ins (.bought .price) i = choose .nom (.has .price) i := by
  rcases hi with rfl | rfl <;> simp [mem_derive, choices, supported, source]

def frames : List Frame :=
  [.bought .price, .bought .buyer, .bought .implement,
   .field .seed, .field .sower,
   .capacity .holds, .capacity .removes, .capacity .cooks,
   .payment .interest, .payment .revenue, .payment .profit,
   .payment .duty, .payment .bribe, .payment .other,
   .has .share, .has .price, .has .wage, .has .measure, .has .other]

def items : List Item := [.five, .thousand, .prastha, .kudava, .niska]

theorem all_frames (f : Frame) : f ∈ frames := by
  cases f with
  | bought r => cases r <;> simp [frames]
  | field r => cases r <;> simp [frames]
  | payment k => cases k <;> simp [frames]
  | capacity v => cases v <;> simp [frames]
  | has r => cases r <;> simp [frames]

theorem all_items (i : Item) : i ∈ items := by
  cases i <;> decide

/-- Search over possible simple explanations, deriving each source case
instead of testing a redundant product of seven cases with all the frames. -/
def analyses (w : String) : List (Frame × Item) :=
  (frames.flatMap fun f => items.map fun i => (f, i)).filter fun p =>
    decide (w ∈ derive (source p.1) p.1 p.2)

theorem analyses_iff (c : B097.Vibhakti) (f : Frame) (i : Item) (w : String) :
    (f, i) ∈ analyses w ∧ c = source f ↔ w ∈ derive c f i := by
  have h : (f, i) ∈ frames.flatMap (fun g => items.map fun j => (g, j)) :=
    List.mem_flatMap.mpr ⟨f, all_frames f, List.mem_map.mpr ⟨i, all_items i, rfl⟩⟩
  simp [analyses, h, mem_derive, and_comm]

theorem unique_base {w : String} {f g : Frame} {i j : Item}
    (h : (f, i) ∈ analyses w) (k : (g, j) ∈ analyses w) : i = j := by
  have hi := (mem_derive _ _ _ _).mp ((analyses_iff _ _ _ _).mp ⟨h, rfl⟩)
  have hj := (mem_derive _ _ _ _).mp ((analyses_iff _ _ _ _).mp ⟨k, rfl⟩)
  have inj : i.form = j.form → i = j := by cases i <;> cases j <;> decide
  exact inj (hi.2.2.symm.trans hj.2.2)

example : ((analyses "prāsthika").map fun p => source p.1) =
    [.ins, .gen, .acc, .acc, .acc, .nom] := by decide

example : derive .nom (.payment .interest) .thousand = ["sāhasra"] ∧
    derive .nom (.payment .other) .thousand = [] ∧
    derive .ins (.bought .implement) .niska = [] ∧
    derive .gen (.field .sower) .prastha = [] ∧
    derive .acc (.capacity .cooks) .kudava = ["kauḍavika"] := by decide

/-!
## Price expressed by a fresh śāṇa compound

The Kāśikā gives precisely three shapes with dvi and tri, treating the
residual affix as ṭhañ with luk. We follow that reading and the numbering
of B096 and B097. The first syllable undergoes vṛddhi for aṇ here, as noted
under 5.1.36 in connection with the exception in 7.3.17.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.36.htm

The order of choices is for comparison only. B097 has a fourth-unit
control, catur, outside the two prefixes shared with B096 on this branch.
Only the two overlapping compounds are sent on to spelling.
-/

inductive Amount where
  | two | three
  deriving DecidableEq, Repr

def Amount.first : Amount → B096.First
  | .two => .dvi
  | .three => .tri

def Amount.count : Amount → B097.Count
  | .two => .dvi
  | .three => .tri

def Amount.compound : Amount → String
  | .two => "dviśāṇa"
  | .three => "triśāṇa"

/-- Recover the identity of the elided default on this specific branch. -/
def weightOutcome : Option B096.Affix → Option B097.Outcome
  | none => some (.luk .WaY)
  | some .yat => some (.overt .yat)
  | _ => none

def priorWeight (a : Amount) : List B097.Outcome :=
  let prior := B096.heading 37 .measure
  (B096.compound (.fresh a.first) false .sana prior).reverse.filterMap weightOutcome

def weightChoices (c : B097.Vibhakti) (p : B097.PurchaseRole) (n : B097.Count) :=
  B097.derive c (.purchase p) (.dvigu n "SARa")

-- coverage: 5.1.28 | extend_compound | Residual ṭhañ has luk on fresh non-name dviśāṇa and triśāṇa in this interpretation.
-- coverage: 5.1.35 | extend_compound | The earlier pair of luk and yat survives the addition of aṇ for both prices.
-- connects: Panini.Batch.B096 | Panini.Batch.B097 | extend_compound | Agreement of the fresh compound calculation with the purchase analysis after adding aṇ and reversing display order.
theorem extend_compound (c : B097.Vibhakti) (p : B097.PurchaseRole) (a : Amount) :
    priorWeight a = [.overt .yat, .luk .WaY] ∧
    weightChoices c p a.count =
      if c = .ins ∧ p = .price then .overt .aR :: priorWeight a else [] := by
  cases a <;> cases c <;> cases p <;> decide

-- coverage: 5.1.36 | extra_an | Aṇ for śāṇa in the instrumental price reading is restricted to two and three among the three counts.
theorem extra_an (c : B097.Vibhakti) (p : B097.PurchaseRole) (n : B097.Count) :
    .overt .aR ∈ weightChoices c p n ↔
      c = .ins ∧ p = .price ∧ (n = .dvi ∨ n = .tri) := by
  cases c <;> cases p <;> cases n <;> decide

def weightForm (a : Amount) : B097.Outcome → Option String
  | .overt .aR => some (B098.render (.word a.compound) .an)
  | .overt .yat => some (B098.render (.word a.compound) .yat)
  | .luk .WaY => some a.compound
  | _ => none

def amount? (n : Nat) : Option Amount :=
  if n = 2 then some .two else if n = 3 then some .three else none

def weights (c : B097.Vibhakti) (p : B097.PurchaseRole) (n : Nat) : List String :=
  match amount? n with
  | some a => (weightChoices c p a.count).filterMap (weightForm a)
  | none => []

def Amount.forms : Amount → List String
  | .two => ["dvaiśāṇa", "dviśāṇya", "dviśāṇa"]
  | .three => ["traiśāṇa", "triśāṇya", "triśāṇa"]

-- connects: Panini.Batch.B097 | Panini.Batch.B098 | weight_forms | The price selector produces three distinct stems with separate effects of aṇ, yat and luk.
theorem weight_forms (c : B097.Vibhakti) (p : B097.PurchaseRole) (a : Amount) :
    (weightChoices c p a.count).filterMap (weightForm a) =
      (if c = .ins ∧ p = .price then a.forms else []) ∧
    a.forms.Nodup ∧ a.forms.length = 3 := by
  obtain ⟨prior, choicesEq⟩ := extend_compound c p a
  rw [choicesEq, prior]
  split <;> cases a <;> decide

theorem weight_iff (c : B097.Vibhakti) (p : B097.PurchaseRole) (n : Nat) (w : String) :
    w ∈ weights c p n ↔ c = .ins ∧ p = .price ∧
      ((n = 2 ∧ w ∈ Amount.two.forms) ∨ (n = 3 ∧ w ∈ Amount.three.forms)) := by
  by_cases two : n = 2
  · subst n
    simp [weights, amount?, (weight_forms c p .two).1, and_assoc]
  by_cases three : n = 3
  · subst n
    simp [weights, amount?, (weight_forms c p .three).1, and_assoc]
  simp [weights, amount?, two, three]

example : weights .ins .price 3 = ["traiśāṇa", "triśāṇya", "triśāṇa"] ∧
    weights .ins .buyer 2 = [] ∧ weights .nom .price 3 = [] ∧
    weightChoices .ins .price .catur = [.overt .yat, .luk .WaY] := by decide

/-- Numerical amount in the paraphrase, with each simple unit price
counted once. The units can differ, so no monetary conversion is implied.
The Kāśikā on 5.1.37 explicitly excludes buying for a dual or plural of
prastha in this reading and allows numerals such as five. -/
def Item.amount : Item → Nat
  | .five => 5
  | .thousand => 1000
  | _ => 1

/-- All available purchase stems at a requested numerical amount. -/
def quotes (c : B097.Vibhakti) (p : B097.PurchaseRole) (n : Nat) : List String :=
  ((items.filter fun i => i.amount == n).flatMap fun i => derive c (.bought p) i)
    ++ weights c p n

-- coverage: 5.1.37 | quotes_iff | Simple measure prices are single units, with numerals and fresh śāṇa compounds treated separately.
-- connects: Panini.Batch.B096 | Panini.Batch.B097 | quotes_iff | The requested quantity selects between simple prices and compound alternatives, subject to the same role and case.
theorem quotes_iff (c : B097.Vibhakti) (p : B097.PurchaseRole) (n : Nat) (w : String) :
    w ∈ quotes c p n ↔ c = .ins ∧ p = .price ∧
      ((∃ i : Item, i.amount = n ∧ i.form = w) ∨
       (n = 2 ∧ w ∈ Amount.two.forms) ∨ (n = 3 ∧ w ∈ Amount.three.forms)) := by
  have buy (i : Item) : supported (.bought p) i = true ↔ p = .price := by
    cases p <;> cases i <;> decide
  simp only [quotes, List.mem_append, List.mem_flatMap, List.mem_filter, all_items,
    true_and, beq_iff_eq, mem_derive, buy, source, weight_iff]
  constructor
  · rintro (⟨i, hi, hc, hp, hw⟩ | ⟨hc, hp, h⟩)
    · exact ⟨hc, hp, .inl ⟨i, hi, hw.symm⟩⟩
    · exact ⟨hc, hp, .inr h⟩
  · rintro ⟨hc, hp, ⟨i, hi, hw⟩ | h⟩
    · exact .inl ⟨i, hi, hc, hp, hw.symm⟩
    · exact .inr ⟨hc, hp, h⟩

example : quotes .ins .price 1 = ["prāsthika", "kauḍavika", "naiṣkika"] ∧
    "prāsthika" ∉ quotes .ins .price 2 ∧
    "dviśāṇa" ∈ quotes .ins .price 2 ∧
    quotes .ins .price 5 = ["pañcaka"] ∧
    quotes .ins .price 1000 = ["sāhasra"] ∧
    quotes .ins .price 0 = [] := by decide

end Panini.Derivation.Price
