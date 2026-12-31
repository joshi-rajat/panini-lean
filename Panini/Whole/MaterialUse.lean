import Panini.Whole.Substances
import Panini.Whole.BenefitName
import Panini.Whole.CoinPrice
import Panini.Certified.RegionalDerivation

/-!
# Material formations from analysed sources and their subsequent use

This file treats the elected derivative in ordinary usage. The genitive
and its ordered support come from Materials.Frame. A form underived in
the relevant sense, a designation already derived for the benefit of
something, and a conventional unit or number have different histories.
No suffix, loss flag or sūtra number is supplied.

Kāśikā on 4.3.153–162,168 for the positive and competing grounds
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
Nyāsa for the displacement of mayaṭ on hāṭaka, the repeated material
reading (including both recasts), and transfer including compound luk
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.153.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.155.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.156.htm
For the earlier dative and elimination of just the last nominal suffix
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.168.htm

The result is a marked operation before phonology. We exclude fruit,
Vedic and supplementary readings, and do not claim that a missing
special derivation rules out every unrelated formation.
-/

namespace Panini.Whole.MaterialUse

open Certified Certified.Materials
open Certified.Exchange (offer offer_iff)
open Certified.RegionalDerivation (Parallel Transfer purchasing purchasingSpec exactTransfer
  Reuse Ending again againSpec exactAgain ProductOrPart)
open CoinPrice (prefer prefer_iff Wins)

/-! ## A product of an amount

The comparison and the material paraphrase are distinct constructions.
The former has an instrumental price. The latter requires a genitive
and a change of the material. The spelling of a compound key here is
structural, with + delimiting independently analysed members. The same
typed price input generates every comparison branch. No external
catalogue of affixes, prices or loss treatments is trusted.
-/

structure Amount where
  frame : Frame
  price : CoinPrice.Input

def key (p : CoinPrice.Input) : String :=
  match p.info.form with
  | .dvigu n | .numerical n => n ++ "+" ++ p.info.word
  | _ => p.info.word

def quantity (p : CoinPrice.Input) : RegionalDerivation.Quantity :=
  match p.info.kind with
  | .measure => .conventionalMeasure
  | .numeral => .numeral
  | _ => .other

def Comparable (x : Amount) :=
  Product x.frame ∧ x.frame.register = .ordinary ∧ x.frame.target = .other ∧
  x.frame.stem = key x.price ∧ x.frame.named = x.price.naming ∧
  (x.price.info.kind = .measure ∨ x.price.info.kind = .numeral)

abbrev Receipt := Nat × String × Exchange.Trace

def receipt (x : Amount) (r : CoinPrice.Result) : Receipt :=
  (x.frame.source, x.frame.stem, (CoinPrice.trade x.price r).result)

def comparison (x : Amount) (r : CoinPrice.Result) : Transfer :=
  ⟨x.frame, x.frame.source, quantity x.price,
   [⟨key x.price, x.frame.source, CoinPrice.trade x.price r⟩], receipt x r⟩

def takePrice (x : Amount) (r : CoinPrice.Result) :=
  x.frame.register == .ordinary && x.frame.target == .other &&
  x.frame.named == x.price.naming && purchasing (comparison x r)

theorem quantity_iff (p : CoinPrice.Input) :
    (quantity p = .conventionalMeasure ∨ quantity p = .numeral) ↔
      (p.info.kind = .measure ∨ p.info.kind = .numeral) := by
  cases h : p.info.kind <;> simp [quantity,h]

theorem takePrice_iff (x : Amount) (r : CoinPrice.Result) :
    takePrice x r = true ↔ Comparable x ∧ CoinPrice.Supported x.price := by
  have t := CoinPrice.trade_iff x.price r
  rw [Exchange.exactPrice.iff_spec] at t
  simp only [takePrice, Bool.and_eq_true, beq_iff_eq, exactTransfer.iff_spec,
    comparison, purchasingSpec, List.mem_singleton, exists_eq_left, quantity_iff,
    t, Comparable, receipt, Prod.mk.injEq, and_true, true_and]
  rw [eq_comm (a := key x.price)]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d,e,f,g⟩ => ⟨⟨d,a,b,f,c,e⟩,g⟩,
    fun ⟨⟨d,a,b,f,c,e⟩,g⟩ => ⟨⟨⟨a,b⟩,c⟩,d,e,f,g⟩⟩

def prices (x : Amount) :=
  (CoinPrice.grammar.outputs x.price).filter (takePrice x)

def Purchased (x : Amount) (r : CoinPrice.Result) :=
  Comparable x ∧ ∃ p, CoinPrice.Derivation x.price p r

theorem prices_iff (x : Amount) (r : CoinPrice.Result) :
    r ∈ prices x ↔ Purchased x r := by
  rw [prices, List.mem_filter, CoinPrice.complete, takePrice_iff]
  exact ⟨fun ⟨⟨h,p,s,e⟩,c,_⟩ => ⟨c,p,h,s,e⟩,
    fun ⟨c,p,h,s,e⟩ => ⟨⟨h,p,s,e⟩,c,h⟩⟩

def passPrice : Pass Amount CoinPrice.Result Receipt where
  accepts x := Comparable x ∧ CoinPrice.Supported x.price
  allows x r y := Purchased x r ∧ y = receipt x r
  run x := (prices x).map fun r => (r,receipt x r)
  checked := by
    intro x r y
    simp [prices_iff, eq_comm (a := y)]
    exact ⟨fun ⟨_,h,rfl,e⟩ => ⟨h,e⟩,fun ⟨h,e⟩ => ⟨r,h,rfl,e⟩⟩
  progress := by
    intro x
    constructor
    · rintro ⟨c,h⟩
      obtain ⟨p,r,d⟩ := (CoinPrice.grammar.progress x.price).mp h
      exact ⟨r,_,⟨c,p,d⟩,rfl⟩
    · rintro ⟨_,_,⟨c,_,d⟩,_⟩
      exact ⟨c,d.1⟩

-- connects: Panini.Whole.CoinPrice | Panini.Certified.RegionalDerivation | amount_complete | Transfer every winning purchase derivation with its actual augment and visible or elided suffix to the matching genitive product.
theorem amount_complete (x : Amount) (y : Receipt) :
    y ∈ passPrice.outputs x ↔ Comparable x ∧
      ∃ p r, CoinPrice.Derivation x.price p r ∧ y = receipt x r := by
  rw [passPrice.realizes]
  constructor
  · rintro ⟨r,⟨c,p,d⟩,e⟩
    exact ⟨c,p,r,d,e⟩
  · rintro ⟨c,p,r,d,e⟩
    exact ⟨r,⟨c,p,d⟩,e⟩

theorem amount_progress (x : Amount) :
    Comparable x ∧ CoinPrice.Supported x.price ↔ passPrice.run x ≠ [] :=
  passPrice.productive x

theorem amount_bound (x : Amount) : (passPrice.run x).length ≤ 3 := by
  simp only [passPrice, List.length_map, prices]
  exact Nat.le_trans (List.length_filter_le ..) (CoinPrice.bounded x.price).1

/-! ## Recasting a prior dative formation

The nominal key is an analysis of the earlier source, without a suffix
or a proposed elision. BenefitName derives the actual adjusted stem
and its suffix. Only an unaltered kaṃsa + cha or paraśu + yat is used.
The source of the new genitive must agree with the recorded formation.
-/

structure Earlier where
  base : String
  role : Batch.B097.Vibhakti := .dat

def earlier (b : Earlier) : BenefitName.Input :=
  {key := b.base, source := b.role, sense := .benefit}

def priorMark : Exchange.EarlyAffix → Mark
  | .cha => .cha
  | .yat => .yat
  | _ => .other 0

def replace (r : BenefitName.Result) :=
  Effect.replace r.1.1 (priorMark r.2) (if r.2 == .cha then .yanj else .anj)

def layer (f : Frame) (r : BenefitName.Result) : Layer :=
  ⟨⟨f, .perform f.source (replace r)⟩, r.1.1, priorMark r.2⟩

def applicable (f : Frame) (b : Earlier) (r : BenefitName.Result) :=
  r.1.1 == b.base && !r.1.2 && recast (layer f r)

def Paired (f : Frame) (b : Earlier) (r : BenefitName.Result) (e : Effect) :=
  Product f ∧ r.1.1 = b.base ∧
  ((f.stem = "kaṃsīya" ∧ r = (("kaṃsa",false),.cha) ∧ e = .replace "kaṃsa" .cha .yanj) ∨
   (f.stem = "paraśavya" ∧ r = (("paraśu",false),.yat) ∧ e = .replace "paraśu" .yat .anj))

theorem applicable_iff (f : Frame) (b : Earlier) (r : BenefitName.Result) (e : Effect) :
    applicable f b r = true ∧ e = replace r ↔ Paired f b r e := by
  rcases r with ⟨⟨w,t⟩,a⟩
  cases a <;>
    simp [applicable, exactRecast.iff_spec, recastReading, layer, Keep, Does, Paired,
      replace, priorMark, and_assoc, and_left_comm, and_comm]
  all_goals
    by_cases a : w = "kaṃsa" <;> by_cases b : w = "paraśu" <;>
      simp [a,b,and_comm,and_left_comm,and_assoc]

def retool (f : Frame) (b : Earlier) :=
  ((BenefitName.derive.outputs (earlier b)).filter (applicable f b)).map replace

def Recast (f : Frame) (b : Earlier) (e : Effect) :=
  ∃ r, BenefitName.Derives (earlier b) r ∧ Paired f b r e

-- connects: Panini.Whole.BenefitName | Panini.Certified.Materials | recast_complete | The earlier dative formation determines exactly the erased suffix and the new marked operation on the surviving nominal.
theorem recast_complete (f : Frame) (b : Earlier) (e : Effect) :
    e ∈ retool f b ↔ Recast f b e := by
  simp only [retool, List.mem_map, List.mem_filter, BenefitName.complete, Recast]
  refine exists_congr fun r => ?_
  rw [← applicable_iff, and_assoc, eq_comm (a := replace r)]

theorem recast_bound (f : Frame) (b : Earlier) : (retool f b).length ≤ 2 := by
  rw [retool, List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) (BenefitName.bound _)


def Recoverable (f : Frame) (b : Earlier) :=
  Product f ∧ b.role = .dat ∧
    ((f.stem = "kaṃsīya" ∧ b.base = "kaṃsa") ∨
     (f.stem = "paraśavya" ∧ b.base = "paraśu"))

theorem recast_progress (f : Frame) (b : Earlier) :
    Recoverable f b ↔ ∃ e, Recast f b e := by
  constructor
  · rcases b with ⟨w,t⟩
    change Product f ∧ t = .dat ∧
      ((f.stem = "kaṃsīya" ∧ w = "kaṃsa") ∨ (f.stem = "paraśavya" ∧ w = "paraśu")) → _
    rintro ⟨p,rfl,⟨h,rfl⟩ | ⟨h,rfl⟩⟩
    · refine ⟨_,(("kaṃsa",false),.cha),(BenefitName.complete _ _).mp ?_,p,rfl,
        Or.inl ⟨h,rfl,rfl⟩⟩
      exact List.mem_cons_self
    · refine ⟨_,(("paraśu",false),.yat),(BenefitName.complete _ _).mp ?_,p,rfl,
        Or.inr ⟨h,rfl,rfl⟩⟩
      exact List.mem_cons_self
  · rintro ⟨e,r,d,p,k,h⟩
    have t : b.role = .dat := by
      have g := d.1.2.2
      simpa [earlier,BenefitName.Scope,BenefitName.Hita,BenefitName.Matter,BenefitName.Apt]
        using g
    refine ⟨p,t,?_⟩
    rcases h with ⟨h,rfl,_⟩ | ⟨h,rfl,_⟩
    · exact Or.inl ⟨h,k.symm⟩
    · exact Or.inr ⟨h,k.symm⟩

/-! ## The material slot before a possible second change

We use Substances.Input as an analysed frame with pitch and intended
use. There is no fruit or controller reading here. The old agreement
and causal data play no role. The two accepted gold words have initial
ā and hence the vṛddha treatment outside the measure exception. The
restricted animal vocabulary avoids ambiguity with homonyms. For
fibre used in clothing the retained alternative must be the actual
background aṇ or añ of the pitch and spelling in Substances.prior_exact.
-/

abbrev Stock := Substances.Input

def beasts := ["uṣṭra","eṇa","eṇī","kapota","mayūra","go"]
def metals := ["rajata","sīsa","loha"]
def goldNames := ["hāṭaka","jātarūpa"]

def generalBase (f : Frame) :=
  (f.kind == .animal && beasts.contains f.stem) ||
    (f.kind == .other && metals.contains f.stem)

def General (f : Frame) :=
  Material f ∧ ((f.kind = .animal ∧ f.stem ∈ beasts) ∨
    (f.kind = .other ∧ f.stem ∈ metals))

theorem general_iff (f : Frame) :
    (generalBase f && animals (request f .anj)) = true ↔ General f := by
  simp only [generalBase, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    beq_iff_eq, exactAnimals.iff_spec, animalReading, request, Single, Takes, Does,
    or_true, and_true, General]
  constructor
  · exact fun ⟨a,m,_⟩ => ⟨m,a⟩
  · rintro ⟨m,k⟩
    refine ⟨k,m,?_⟩
    rcases k with ⟨a,_⟩ | ⟨_,u⟩
    · exact Or.inl a
    · simp [metals] at u
      exact Or.inr (u.elim Or.inl (fun h => Or.inr
        (h.elim Or.inl (fun e => Or.inr (Or.inl e)))))

def gold (s : Stock) :=
  goldNames.contains s.frame.stem && s.frame.kind == .other && s.use == .other

def Gold (s : Stock) :=
  s.frame.stem ∈ goldNames ∧ s.frame.kind = .other ∧ s.use = .other

theorem gold_iff (s : Stock) : gold s = true ↔ Gold s := by
  simp [gold, Gold, and_assoc]

def fixed (s : Stock) : Obligation :=
  ⟨⟨⟨request s.frame .mayat,[]⟩,s.use⟩,true,Substances.edges s⟩

def background (s : Stock) : List Mark :=
  let f := s.frame
  offer (generalBase f && animals (request f .anj)) [.anj] ++
  offer (f.kind == .tree && lex ["dru"] .yat (request f .yat)) [.yat] ++
  offer (gold s && obligatory (fixed s)) [.mayat]

def Wood (f : Frame) := f.kind = .tree ∧ Material f ∧ f.stem = "dru"

def Background (s : Stock) (m : Mark) :=
  (General s.frame ∧ m = .anj) ∨ (Wood s.frame ∧ m = .yat) ∨
    ((Gold s ∧ Ordinary s.frame s.use) ∧ m = .mayat)

theorem background_iff (s : Stock) (m : Mark) :
    m ∈ background s ↔ Background s m := by
  simp only [background, List.mem_append, offer_iff, List.mem_singleton,
    general_iff, Background]
  simp [Bool.and_eq_true, exactWood.iff_spec, woodReading, Wood, gold_iff,
    exactFixed.iff_spec, fixedReading, fixed, request, Single, Takes, Does,
    or_assoc, and_assoc]

def weave (s : Stock) :=
  let f := s.frame
  let a := Substances.affix s
  let stock := f.kind == .herb && f.stem == "umā" || f.kind == .other && f.stem == "ūrṇā"
  stock && s.use == .clothing && fibre (request f .vunj) && fibre (request f a)

def Woven (s : Stock) :=
  Material s.frame ∧ s.use = .clothing ∧
    ((s.frame.kind = .herb ∧ s.frame.stem = "umā" ∧ Substances.Prior s .an) ∨
     (s.frame.kind = .other ∧ s.frame.stem = "ūrṇā" ∧ Substances.Prior s .anj))

theorem weave_iff (s : Stock) : weave s = true ↔ Woven s := by
  by_cases h : Material s.frame
  · have ne : Substances.affix s ≠ .vunj := by
      unfold Substances.affix
      split
      · decide
      · split <;> decide
    simp only [Woven, ← Substances.prior_exact s h, weave, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, exactFibre.iff_spec, fibreReading, request, EitherMark, Single, Keep, Takes, Does]
    by_cases a : s.frame.stem = "umā" <;> by_cases b : s.frame.stem = "ūrṇā" <;>
      simp [a,b,h,ne,eq_comm (b := Substances.affix s), and_comm, and_left_comm, and_assoc]
  · simp [Woven, weave, exactFibre.iff_spec, fibreReading, request, h]

def special (s : Stock) : List Mark :=
  let f := s.frame
  offer (f.kind == .animal && lex ["uṣṭra"] .vunj (request f .vunj)) [.vunj] ++
  offer (f.kind == .animal && lex ["eṇī"] .dhanj (request f .dhanj)) [.dhanj] ++
  offer (((f.stem == "go" && f.kind == .animal) ||
          (f.stem == "payas" && f.kind == .other)) && bovine (request f .yat)) [.yat] ++
  offer (f.kind == .tree && woodMeasure (request f .vaya)) [.vaya] ++
  offer (gold s && weigh ⟨request f .an,.gold⟩) [.an]

def Camel (f : Frame) := f.kind = .animal ∧ Material f ∧ f.stem = "uṣṭra"
def Doe (f : Frame) := f.kind = .animal ∧ Material f ∧ f.stem = "eṇī"
def Cattle (f : Frame) := Material f ∧
  ((f.stem = "go" ∧ f.kind = .animal) ∨ (f.stem = "payas" ∧ f.kind = .other))
def WoodenMeasure (f : Frame) :=
  f.kind = .tree ∧ Product f ∧ f.stem = "dru" ∧ f.target = .measure
def GoldMeasure (s : Stock) := Gold s ∧ Product s.frame ∧ s.frame.target = .measure

def Special (s : Stock) (m : Mark) :=
  (Camel s.frame ∧ m = .vunj) ∨ (Doe s.frame ∧ m = .dhanj) ∨
  (Cattle s.frame ∧ m = .yat) ∨ (WoodenMeasure s.frame ∧ m = .vaya) ∨
  (GoldMeasure s ∧ m = .an)

theorem cattle_iff (f : Frame) :
    (((f.stem == "go" && f.kind == .animal) ||
      (f.stem == "payas" && f.kind == .other)) && bovine (request f .yat)) = true ↔
    Cattle f := by
  simp [Bool.and_eq_true, Bool.or_eq_true, exactBovine.iff_spec, bovineReading,
    Single, Takes, Does, request, Cattle]
  exact ⟨fun ⟨p,m,_⟩ => ⟨m,p⟩,fun ⟨m,p⟩ =>
    ⟨p,m,p.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩⟩

theorem special_iff (s : Stock) (m : Mark) :
    m ∈ special s ↔ Special s m := by
  simp only [special, List.mem_append, offer_iff, List.mem_singleton, cattle_iff, Special]
  simp [Bool.and_eq_true, exactCamel.iff_spec, exactDoe.iff_spec, exactWoodMeasure.iff_spec,
    gold_iff, exactGold.iff_spec, camelReading, doeReading, measureReading, goldReading,
    request, Single, Takes, Does, Camel, Doe, WoodenMeasure, GoldMeasure, or_assoc, and_assoc]

def marks (s : Stock) :=
  if weave s then [.vunj,Substances.affix s] else prefer (special s) (background s)

def Chosen (s : Stock) (m : Mark) :=
  (Woven s ∧ (m = .vunj ∨ Substances.Prior s m)) ∨
    (¬ Woven s ∧ Wins (Special s) (Background s) m)

-- connects: Panini.Whole.Substances | Panini.Certified.Materials | marks_iff | Retain the computed background only for licensed fibre alternatives and block weaker animal, wood and gold proposals on a competing specific grant.
theorem marks_iff (s : Stock) (m : Mark) :
    m ∈ marks s ↔ Chosen s m := by
  by_cases h : Woven s
  · simp [marks, weave_iff, h, Chosen, Substances.prior_exact _ h.1]
  · simp only [marks, weave_iff, h, if_false, Chosen, false_and, false_or, not_false_eq_true,
      true_and]
    exact prefer_iff (special_iff _) (background_iff _) _

def Available (s : Stock) :=
  Woven s ∨ Camel s.frame ∨ Doe s.frame ∨ Cattle s.frame ∨ WoodenMeasure s.frame ∨
  GoldMeasure s ∨ General s.frame ∨ Wood s.frame ∨ (Gold s ∧ Ordinary s.frame s.use)

theorem marks_progress (s : Stock) : Available s ↔ ∃ m, Chosen s m := by
  have high : (∃ m, Special s m) ↔
      Camel s.frame ∨ Doe s.frame ∨ Cattle s.frame ∨ WoodenMeasure s.frame ∨ GoldMeasure s := by
    simp [Special, exists_or]
  have low : (∃ m, Background s m) ↔ General s.frame ∨ Wood s.frame ∨
      (Gold s ∧ Ordinary s.frame s.use) := by
    simp [Background, exists_or]
  rw [show Available s ↔ Woven s ∨ (∃ m, Special s m) ∨ (∃ m, Background s m) by
    rw [high,low]; simp only [Available,or_assoc]]
  by_cases h : Woven s
  · exact iff_of_true (Or.inl h) ⟨.vunj,Or.inl ⟨h,Or.inl rfl⟩⟩
  · by_cases k : ∃ m, Special s m <;> simp [Chosen, Wins, h, k, exists_or]


private theorem atMostOne {α : Type} (b : Bool) (a : α) : (offer b [a]).length ≤ 1 := by
  cases b <;> simp [offer]

theorem marks_bound (s : Stock) : (marks s).length ≤ 5 := by
  simp only [marks, prefer]
  split
  · simp
  split
  · simp only [background,List.length_append]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (atMostOne _ _) (atMostOne _ _))
      (atMostOne _ _)) (by decide)
  · simp only [special,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (atMostOne _ _) (atMostOne _ _)) (atMostOne _ _))
        (atMostOne _ _)) (atMostOne _ _)

structure Input where
  stock : Stock
  history : Option Earlier := none

def Plain (f : Frame) :=
  f.register = .ordinary ∧ f.named = false ∧ (f.target = .other ∨ f.target = .measure)

def plain (f : Frame) :=
  f.register == .ordinary && !f.named && (f.target == .other || f.target == .measure)

theorem plain_iff (f : Frame) : plain f = true ↔ Plain f := by
  simp [plain, Plain, and_assoc]

def Scope (x : Input) :=
  Plain x.stock.frame ∧
    match x.history with
    | none => Available x.stock
    | some b => Recoverable x.stock.frame b

def First (x : Input) (e : Effect) :=
  Plain x.stock.frame ∧
    match x.history with
    | none => ∃ m, Chosen x.stock m ∧ e = .add x.stock.frame.stem m
    | some b => Recast x.stock.frame b e

def steps (x : Input) : List Effect :=
  if plain x.stock.frame then
    match x.history with
    | none => (marks x.stock).map (Effect.add x.stock.frame.stem)
    | some b => retool x.stock.frame b
  else []

theorem steps_iff (x : Input) (e : Effect) : e ∈ steps x ↔ First x e := by
  cases h : x.history <;> by_cases p : Plain x.stock.frame <;>
    simp [steps, First, plain_iff, h, p, recast_complete, marks_iff, eq_comm (b := e)]

theorem steps_bound (x : Input) : (steps x).length ≤ 5 := by
  unfold steps
  split
  · split
    · rw [List.length_map]
      exact marks_bound _
    · exact Nat.le_trans (recast_bound ..) (by decide)
  · simp

def first : Pass Input Effect Action where
  accepts := Scope
  allows x e a := First x e ∧ a = .perform x.stock.frame.source e
  run x := (steps x).map fun e => (e,.perform x.stock.frame.source e)
  checked := by
    intro x e a
    simp [steps_iff, eq_comm (a := a)]
    exact ⟨fun ⟨_,h,rfl,d⟩ => ⟨h,d⟩,fun ⟨h,d⟩ => ⟨e,h,rfl,d⟩⟩
  progress := by
    intro x
    cases h : x.history with
    | none =>
      simp only [Scope,First,h,marks_progress]
      exact ⟨fun ⟨g,m,c⟩ => ⟨_,_,⟨g,m,c,rfl⟩,rfl⟩,
        fun ⟨_,_,⟨g,m,c,_⟩,_⟩ => ⟨g,m,c⟩⟩
    | some b =>
      simp only [Scope,First,h,recast_progress]
      exact ⟨fun ⟨g,e,c⟩ => ⟨e,_,⟨g,c⟩,rfl⟩,
        fun ⟨e,_,⟨g,c⟩,_⟩ => ⟨g,e,c⟩⟩

theorem first_progress (x : Input) : Scope x ↔ first.run x ≠ [] :=
  first.productive x

/-! ## Further changes of state and portions

A new phrase supplies only its relation and dependency analysis. Its
supporting nominal is the previous result. The head it describes
becomes the next support. Tagged keys are structural, not phonetic
forms. Replacing a suffix keeps the earlier nominal, with the *new*
mark outermost. The caller cannot insert a free-standing ñ marker.

We use the Kāśikā/Nyāsa reading of 4.3.155, not the Bhāṣya objection.
The comparison-based amount pass above stops after transfer. No
4.3.155 analysis of transferred ārhīya suffixes is asserted here.
-/

structure Need where
  source : Nat
  head : Nat
  sense : Relation
  order : List Nat
  links : List (Nat × Nat)
  role : Case := .gen

structure State where
  head : Nat
  base : String
  mark : Mark
  sense : Relation

def install (f : Frame) : Effect → State
  | .add k m | .replace k _ m => ⟨f.head,k,m,f.sense⟩
  | .luk k _ | .lup k => ⟨f.head,k,.other 0,f.sense⟩

def tag : Mark → String × List Char
  | .an => ("aṇ",['ṇ'])
  | .anj => ("añ",['ñ'])
  | .yanj => ("yañ",['ñ'])
  | .vunj => ("vuñ",['ñ'])
  | .dhanj => ("ḍhañ",['ñ'])
  | .yat => ("yat",['t'])
  | .vaya => ("vaya",[])
  | .mayat => ("mayaṭ",['ṭ'])
  | _ => ("",[])

def name (s : State) := s.base ++ "+" ++ (tag s.mark).1

def nextFrame (s : State) (n : Need) : Frame :=
  { stem := name s, sense := n.sense, role := n.role,
    source := n.source, head := n.head, order := n.order, links := n.links }

def applyAgain (s : State) (n : Need) : Reuse :=
  ⟨request (nextFrame s n) .anj, some ⟨(tag s.mark).1,(tag s.mark).2,s.sense⟩⟩

def permit (s : State) (n : Need) := s.head == n.source && again (applyAgain s n)

def Marked (m : Mark) := m = .anj ∨ m = .yanj ∨ m = .vunj ∨ m = .dhanj

def Licensed (s : State) (n : Need) :=
  s.head = n.source ∧ Support .gen (nextFrame s n) ∧ ProductOrPart n.sense ∧
    Marked s.mark ∧ ProductOrPart s.sense

theorem permit_iff (s : State) (n : Need) :
    permit s n = true ↔ Licensed s n := by
  have h (m : Mark) : 'ñ' ∈ (tag m).2 ↔ Marked m := by
    cases m <;> simp [tag, Marked]
  simp [permit, exactAgain.iff_spec, againSpec, applyAgain, request,
    Single, Takes, Does, Licensed, h, nextFrame, and_assoc]

def advance (s : State) (n : Need) : State := ⟨n.head,name s,.anj,n.sense⟩

def roll : State → List Need → Option (List Action)
  | _,[] => some []
  | s,n::ns =>
    if permit s n then
      (roll (advance s n) ns).map fun rest => .perform n.source (.add (name s) .anj) :: rest
    else none

def Valid : State → List Need → Prop
  | _,[] => True
  | s,n::ns => Licensed s n ∧ Valid (advance s n) ns

def Course : State → List Need → List Action → Prop
  | _,[],rs => rs = []
  | s,n::ns,rs => Licensed s n ∧ ∃ rest, rs = .perform n.source (.add (name s) .anj) :: rest ∧
      Course (advance s n) ns rest

theorem roll_iff (s : State) (ns : List Need) (rs : List Action) :
    roll s ns = some rs ↔ Course s ns rs := by
  induction ns generalizing s rs with
  | nil => simp [roll, Course, eq_comm]
  | cons n ns ih =>
    by_cases h : Licensed s n
    · simp only [roll, permit_iff, h, if_true, Option.map_eq_some', ih, Course, true_and]
      exact exists_congr fun _ => and_comm.trans (and_congr eq_comm Iff.rfl)
    · simp [roll, permit_iff, h, Course]

theorem continues (s : State) (ns : List Need) :
    Valid s ns ↔ ∃ rs, Course s ns rs := by
  induction ns generalizing s with
  | nil => exact iff_of_true trivial ⟨[],rfl⟩
  | cons n ns ih =>
    rw [Valid,ih]
    exact ⟨fun ⟨h,rest,t⟩ => ⟨_,h,rest,rfl,t⟩,fun ⟨_,h,rest,_,t⟩ => ⟨h,rest,t⟩⟩

theorem course_length (s : State) (ns : List Need) (rs : List Action)
    (h : Course s ns rs) : rs.length = ns.length := by
  induction ns generalizing s rs with
  | nil => rw [show rs = [] from h]; rfl
  | cons n ns ih =>
    obtain ⟨_,rest,rfl,c⟩ := h
    simp only [List.length_cons,ih _ _ c]

abbrev History := Action × List Action

def derive (x : Input) (ns : List Need) : List History :=
  (first.run x).filterMap fun (e,a) =>
    (roll (install x.stock.frame e) ns).map (a,·)

def Derivation (x : Input) (ns : List Need) (y : History) :=
  ∃ e, First x e ∧ y.1 = .perform x.stock.frame.source e ∧
    Course (install x.stock.frame e) ns y.2

-- connects: Panini.Certified.Materials | Panini.Certified.RegionalDerivation | complete | Repeated material or portion formation sees the surviving outer marker at each linked occurrence, including after nominal luk.
theorem complete (x : Input) (ns : List Need) (y : History) :
    y ∈ derive x ns ↔ Derivation x ns y := by
  simp only [derive, List.mem_filterMap, Prod.exists, first.checked,
    Option.map_eq_some', roll_iff]
  constructor
  · rintro ⟨e,a,⟨h,rfl⟩,rs,c,rfl⟩
    exact ⟨e,h,rfl,c⟩
  · rintro ⟨e,h,d,c⟩
    exact ⟨e,y.1,⟨h,d⟩,y.2,c,rfl⟩

/-- Every eligible first branch with a supported continuation survives,
even if a sibling has a non-ñ suffix. -/
theorem progress (x : Input) (ns : List Need) (e : Effect) :
    First x e ∧ Valid (install x.stock.frame e) ns ↔
      ∃ rs, (.perform x.stock.frame.source e,rs) ∈ derive x ns := by
  simp only [complete, Derivation, Action.perform.injEq,true_and]
  rw [continues]
  exact ⟨fun ⟨h,rs,c⟩ => ⟨rs,e,h,rfl,c⟩,fun ⟨rs,_,h,rfl,c⟩ => ⟨h,rs,c⟩⟩

/-- The initial competition is finite. Thereafter roll descends on
the supplied list, checking each link once per surviving alternative.
No fixed fuel or depth cutoff is required. -/
theorem bounded (x : Input) (ns : List Need) :
    (derive x ns).length ≤ 5 ∧ ∀ y ∈ derive x ns, y.2.length = ns.length := by
  constructor
  · apply Nat.le_trans (List.length_filterMap_le ..)
    simp only [first, List.length_map]
    exact steps_bound _
  · intro y h
    obtain ⟨e,_,_,c⟩ := (complete x ns y).mp h
    exact course_length _ _ _ c

/-! ## Worked controls -/

private def stock (w : String) (k : Category) (t : Referent := .other)
    (u : Use := .other) (p : Pitch := .high) : Stock :=
  { frame := {stem := w,kind := k,target := t}, use := u, pitch := p,
    plant := (.neuter,.singular), food := (.neuter,.singular) }

private def part : Need := ⟨2,3,.component,[2,3],[(2,3)],.gen⟩
private def change : Need := ⟨3,4,.changed,[3,4],[(3,4)],.gen⟩

example : steps ⟨stock "hāṭaka" .other .measure,none⟩ = [.add "hāṭaka" .an] ∧
    steps ⟨stock "hāṭaka" .other,none⟩ = [.add "hāṭaka" .mayat] ∧
    steps ⟨stock "dru" .tree .measure,none⟩ = [.add "dru" .vaya] ∧
    steps ⟨stock "dru" .tree,none⟩ = [.add "dru" .yat] := ⟨rfl,rfl,rfl,rfl⟩

example : steps ⟨stock "eṇī" .animal,none⟩ = [.add "eṇī" .dhanj] ∧
    steps ⟨stock "eṇa" .animal,none⟩ = [.add "eṇa" .anj] ∧
    steps ⟨stock "go" .animal,none⟩ = [.add "go" .yat] ∧
    steps ⟨stock "payas" .other,none⟩ = [.add "payas" .yat] ∧
    steps ⟨stock "rajata" .other,none⟩ = [.add "rajata" .anj] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

private def flax : Input := ⟨stock "umā" .herb .other .clothing .high,none⟩
private def wool : Input := ⟨stock "ūrṇā" .other .other .clothing .low,none⟩

example : steps flax = [.add "umā" .vunj,.add "umā" .an] ∧
    steps wool = [.add "ūrṇā" .vunj,.add "ūrṇā" .anj] ∧
    derive flax [part] = [(.perform 1 (.add "umā" .vunj),[.perform 2 (.add "umā+vuñ" .anj)])] ∧
    (derive wool [part]).length = 2 := ⟨rfl,rfl,rfl,rfl⟩

private def camel : Input := ⟨stock "uṣṭra" .animal,none⟩

example : derive camel [part,change] = [(.perform 1 (.add "uṣṭra" .vunj),
    [.perform 2 (.add "uṣṭra+vuñ" .anj),.perform 3 (.add "uṣṭra+vuñ+añ" .anj)])] ∧
    derive camel [change] = [] ∧ derive camel [{part with role := .ins}] = [] ∧
    derive camel [{part with sense := .belonging}] = [] := ⟨rfl,rfl,rfl,rfl⟩

private def casting (w b : String) (c : Batch.B097.Vibhakti := .dat) : Input :=
  ⟨stock w .other,some ⟨b,c⟩⟩

example : derive (casting "kaṃsīya" "kaṃsa") [part] =
    [(.perform 1 (.replace "kaṃsa" .cha .yanj),[.perform 2 (.add "kaṃsa+yañ" .anj)])] ∧
    steps (casting "paraśavya" "paraśu") = [.replace "paraśu" .yat .anj] ∧
    steps (casting "kaṃsīya" "paraśu") = [] ∧
    steps (casting "kaṃsīya" "kaṃsa" .ins) = [] := ⟨rfl,rfl,rfl,rfl⟩

private def two : Amount :=
  ⟨{stem := "dvi+niṣka"},{stem := .unit .niska (some .dvi)}⟩

example : passPrice.outputs two =
    [(1,"dvi+niṣka",.luk .thanj),(1,"dvi+niṣka",.visible .thanj)] ∧
    passPrice.outputs {two with frame := {two.frame with sense := .component}} = [] ∧
    passPrice.outputs {two with frame := {two.frame with stem := "tri+niṣka"}} = [] ∧
    passPrice.outputs {two with price := {two.price with role := .buyer}} = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

end Panini.Whole.MaterialUse
