import Panini.Whole.Pass
import Panini.Certified.SecondaryQualities

/-!
# A measured amount under five different constructions

The starting point is an analyzed support in a connected paraphrase. The
speaker has chosen derivation. The question is which marked suffixes survive
and which undergo luk. No input supplies a suffix, loss decision or rule.
The same measure can name seed sown in a field, a payment, an amount handled,
a due or a standard of measurement. In particular, a fresh pātra dvigu can
lose the field ṣṭhan but retain the quantity ṣṭhan. A measure can restore the
very ṭhañ that a due would lose.

Scope follows the Kāśikā on 5.1.18–22, 28, 45–49, 52–58, including the
last-member analysis at 20, the protection in 54 and renewed grant in 57.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
For names under 58 use the second Bālamanoramā account as in Exchange.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.58.htm

Five capacity measures (simple or fresh dvigu), three simple cardinals
(payment, due, measure), two ordinals and two half-rūpaka expressions
(payment only). A supplied first member is already analyzed as a numeral
in a fresh dvigu, with no previous luk. A payment recipient construed as a
locus is locative. Unsupported lexical uses, including the nonmonetary
homonyms of the half units, return no answer in this fragment. Outside it
are 41–44, 50–51, independent supplements, other lexical or compound
overrides, inference of denotation, later gender, sound changes and accent.
-/

namespace Panini.Whole.FieldPrice

open Certified.Exchange
open Certified.SecondaryQualities.Defaults (carry exactThanj)
open Batch.B096 (Affix Class)
open Batch.B097 (Vibhakti SowingRole)

inductive Vessel where
  | prastha | adhaka | acita | patra | kulija

inductive Cardinal where
  | five | seven | eight

inductive Part where
  | second | third | ardha | bhaga

inductive Base where
  | unit (word : Vessel) (first : Option String)
  | count (word : Cardinal)
  | part (word : Part)

def Base.word : Base → String
  | .unit .prastha _ => "prastha"
  | .unit .adhaka _ => "āḍhaka"
  | .unit .acita _ => "ācita"
  | .unit .patra _ => "pātra"
  | .unit .kulija _ => "kulija"
  | .count .five => "pañcan"
  | .count .seven => "saptan"
  | .count .eight => "aṣṭan"
  | .part .second => "dvitīya"
  | .part .third => "tṛtīya"
  | .part .ardha => "ardha"
  | .part .bhaga => "bhāga"

def Base.kind : Base → Class
  | .unit .. => .measure
  | .count .. => .numeral
  | .part .. => .ordinary

def Base.form : Base → Form
  | .unit _ (some n) => .dvigu n
  | _ => .direct

def Base.ordinal : Base → Bool
  | .part .second | .part .third => true
  | _ => false

theorem Base.named (b : Base) : Named b.form := by
  cases b with
  | unit _ n => cases n <;> simp [form,Named]
  | _ => simp [form,Named]

theorem Base.compound (b : Base) : Compound b.form ↔ Dvigu b.form := by
  cases b with
  | unit _ n => cases n <;> simp [form,Compound]
  | _ => simp [form,Compound]

inductive Reading where
  | sow (role : SowingRole)
  | pay (what : Batch.B097.Payment) (target : Vibhakti)
  | handle (act : Act)
  | amount (what : Amount) (target : Vibhakti)

def Reading.relation : Reading → Relation
  | .sow r => .sown r
  | .pay p t => .pays p t
  | .handle v => .acts v
  | .amount p t => .has p t

def Reading.scope : Reading → Use
  | .sow _ => .field
  | .pay .. => .payment
  | .handle _ => .capacity
  | .amount p _ => if p = .measure then .measure else .sharePriceWage

theorem Reading.inside (r : Reading) : Arhiya r.scope := by
  rw [← inner_iff]
  cases r with
  | amount p _ => cases p <;> rfl
  | _ => rfl

/-- The address is computed only to check inheritance of the heading. -/
def Reading.site : Reading → Nat
  | .sow _ => 45
  | .pay .. => 47
  | .handle _ => 52
  | .amount p _ => if p = .measure then 57 else 56

structure Input where
  base : Base
  source : Vibhakti
  reading : Reading
  naming : Bool := false
  halfCoin : Bool := false
  object : Referent := .other
  units : UnitOfCount := .other

/-! ## From the heading to an actual pending suffix -/

inductive Stock where
  | thanj | kan | thak
  deriving DecidableEq

def Stock.affix : Stock → Affix
  | .thanj => .thanj
  | .kan => .kan false
  | .thak => .thak

def Stock.cite : Stock → String
  | .thanj => "ṭhañ"
  | .kan => "kan"
  | .thak => "ṭhak"

def lexical (x : Input) (a : Affix) : Lexical :=
  {base := x.base.word, form := x.base.form, use := x.reading.scope,
   proposal := a, naming := x.naming,
   number := if x.base.kind = .numeral then some .other else none}

def stack (x : Input) := carry ⟨5,1,x.reading.site,[],[.thanj]⟩

def grants (x : Input) : List Stock :=
  if licenses numberMenu (lexical x (.kan false)) then [.kan]
  else if innerDefault (lexical x .thak,x.base.kind) then [.thak]
  else offer (stack x) [.thanj]

def initial : Base → Stock
  | .unit .. => .thanj
  | .count .. => .kan
  | .part .. => .thak

theorem stack_ok (x : Input) : stack x = true := by
  apply (exactThanj.iff_spec _).mpr
  cases h : x.reading with
  | amount p t => cases p <;> simp [Reading.site]
  | _ => simp [Reading.site]

theorem grants_unique (x : Input) : grants x = [initial x.base] := by
  have k : licenses numberMenu (lexical x (.kan false)) = true ↔
      x.base.kind = .numeral := by
    rw [exactNumber.iff_spec]
    by_cases h : x.base.kind = .numeral <;> simp [Local,lexical,x.reading.inside,h]
  have t : innerDefault (lexical x .thak,x.base.kind) = true ↔
      x.base.kind = .ordinary := by
    rw [exactInner.iff_spec]
    cases h : x.base.kind <;> simp [lexical,x.reading.inside,h]
  simp only [grants,k,t,offer,stack_ok,if_true]
  cases x.base <;> rfl

def struck (x : Input) (c : String) :=
  processLoss (fun q => q.form.eligible) false
    ⟨x.base.form,x.base.word,x.reading.scope,c,.luk c,x.naming⟩

def Suppressed (x : Input) := x.naming = false ∧ Dvigu x.base.form

theorem struck_iff (x : Input) (c : String) : struck x c = true ↔ Suppressed x := by
  simp [struck,exactLoss.iff_spec,LossScope,Suppressed,x.reading.inside,x.base.compound]

structure Pending where
  stock : Stock
  lost : Bool
  deriving DecidableEq

def pending (x : Input) (a : Stock) : Pending := ⟨a,struck x a.cite⟩

def Grounded (x : Input) (s : Pending) :=
  s.stock = initial x.base ∧ (s.lost = true ↔ Suppressed x)

theorem grounded_iff (x : Input) (s : Pending) :
    Grounded x s ↔ s = pending x (initial x.base) := by
  cases s with
  | mk a b =>
    simp only [Grounded,pending,Pending.mk.injEq,← struck_iff x (initial x.base).cite]
    cases b <;> cases struck x (initial x.base).cite <;> simp

def before (s : Pending) : Trace :=
  if s.lost then .luk s.stock.affix else .visible s.stock.affix

def ask (x : Input) (s : Pending) (t : Trace) : Trade :=
  {base := x.base.word, source := x.source, relation := x.reading.relation,
   result := t, form := x.base.form, classOf := x.base.kind,
   prior := .given s.stock.affix s.lost, ordinal := x.base.ordinal,
   halfCoin := x.halfCoin, naming := x.naming}

theorem inherited (x : Input) (s : Pending) : Inherited (ask x s (before s)) := by
  cases h : s.lost <;> simp [Inherited,ask,before,h]

theorem restored (x : Input) (s : Pending) :
    Reissued (ask x s (renew (before s))) := by
  cases h : s.lost <;> simp [Reissued,ask,before,h,renew]

/-! ## Case, meaning and lexical scope, independent of the answer -/

def Sown (x : Input) :=
  x.source = .gen ∧ x.reading.relation = .sown .seed

def Paid (x : Input) :=
  x.source = .nom ∧
    (x.reading.relation = .pays .interest .loc ∨
     x.reading.relation = .pays .revenue .loc ∨
     x.reading.relation = .pays .profit .loc ∨
     x.reading.relation = .pays .duty .loc ∨
     x.reading.relation = .pays .bribe .loc)

def Handled (x : Input) :=
  x.source = .acc ∧
    (x.reading.relation = .acts .contain ∨
     x.reading.relation = .acts .remove ∨ x.reading.relation = .acts .cook)

def Owed (x : Input) :=
  x.source = .nom ∧
    (x.reading.relation = .has .share .gen ∨
     x.reading.relation = .has .price .gen ∨ x.reading.relation = .has .wage .gen)

def Standard (x : Input) := x.source = .nom ∧ x.reading.relation = .has .measure .gen

def Counting (x : Input) :=
  x.naming = true ∨
  (x.object = .livingAssociation ∧ x.units = .members) ∨
  (x.object = .sutraCorpus ∧ x.units = .chapters) ∨
  (x.object = .study ∧ x.units = .repetitions)

def Domain (x : Input) : Prop :=
  match x.reading with
  | .sow _ => x.base.kind = .measure ∧ Sown x
  | .pay .. => (x.base.kind ≠ .ordinary ∨ x.base.ordinal = true ∨ x.halfCoin = true) ∧ Paid x
  | .handle _ => x.base.kind = .measure ∧ Handled x
  | .amount p _ =>
    x.base.kind ≠ .ordinary ∧
      if p = .measure then Standard x ∧ (x.base.kind = .numeral → Counting x)
      else Owed x

def gate (x : Input) (s : Pending) : Bool :=
  let q := ask x s (before s)
  match x.reading with
  | .sow _ => x.base.kind == .measure && run sowing current q
  | .pay .. => (x.base.kind != .ordinary || x.base.ordinal || x.halfCoin) && run payment current q
  | .handle _ => x.base.kind == .measure && run quantity current q
  | .amount p _ =>
    x.base.kind != .ordinary &&
      if p = .measure then
        let r := ask x s (renew (before s))
        if x.base.kind = .numeral then countRun ⟨r,x.object,x.units⟩
        else run measure renewed r
      else run remuneration current q

theorem gate_iff (x : Input) (s : Pending) : gate x s = true ↔ Domain x := by
  unfold gate Domain
  cases h : x.reading with
  | sow r =>
    simp only [Bool.and_eq_true,beq_iff_eq,exactSowing.iff_spec,inherited,and_true]
    rfl
  | pay p t =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,exactPayment.iff_spec,
      inherited,and_true,or_assoc]
    rfl
  | handle v =>
    simp only [Bool.and_eq_true,beq_iff_eq,exactQuantity.iff_spec,inherited,and_true]
    rfl
  | amount p t =>
    by_cases hp : p = .measure
    · by_cases hc : x.base.kind = .numeral
      · simp only [hp,if_true,hc,Bool.and_eq_true,bne_iff_ne,exactCount.iff_spec,
          restored,and_true,true_implies]
        change _ ∧ x.base.kind = .numeral ∧ Counting x ∧ Standard x ↔
          _ ∧ Standard x ∧ Counting x
        simp only [hc,true_and,and_comm]
      · simp only [hp,if_true,hc,if_false,Bool.and_eq_true,bne_iff_ne,
          exactMeasure.iff_spec,restored,and_true,false_implies]
        rfl
    · simp only [hp,if_false,Bool.and_eq_true,bne_iff_ne,exactDue.iff_spec,inherited,and_true]
      rfl

/-! ## Resolution after actual inheritance

The evidence below describes outcomes directly in terms of the input.
Ordinary applies to a specific suffix citation. In a quantity construction
the extra choices are protected from the general loss. For kulija add a
retained ṭhañ only when it would otherwise be lost.
-/

def Ordinary (x : Input) (c : String) (y : LossTrace) :=
  (Suppressed x ∧ y = .luk c) ∨ (¬Suppressed x ∧ y = .visible c)

def HalfShare (x : Input) := x.halfCoin = true ∧ x.base.word = "bhāga"
def Fractional (x : Input) :=
  x.base.ordinal = true ∨ (x.halfCoin = true ∧ x.base.word = "ardha")

def FieldChoice (x : Input) (y : LossTrace) :=
  (x.base.word = "pātra" ∧ Ordinary x "ṣṭhan" y) ∨
  (x.base.word ≠ "pātra" ∧ Ordinary x (initial x.base).cite y)

def PaymentChoice (x : Input) (y : LossTrace) :=
  (HalfShare x ∧ (y = .visible "yat" ∨ y = .visible "ṭhan")) ∨
  (Fractional x ∧ y = .visible "ṭhan") ∨
  (¬HalfShare x ∧ ¬Fractional x ∧ Ordinary x (initial x.base).cite y)

def GroupKulija (x : Input) := Dvigu x.base.form ∧ x.base.word = "kulija"

def QuantityChoice (x : Input) (y : LossTrace) :=
  Ordinary x (initial x.base).cite y ∨
  ((UnitWord x.base.word ∨ GroupKulija x) ∧ y = .visible "kha") ∨
  (((Dvigu x.base.form ∧ UnitWord x.base.word) ∨ GroupKulija x) ∧ y = .visible "ṣṭhan") ∨
  ((x.naming = false ∧ GroupKulija x) ∧ y = .visible "ṭhañ")

def Authorized (x : Input) (y : LossTrace) : Prop :=
  match x.reading with
  | .sow _ => FieldChoice x y
  | .pay .. => PaymentChoice x y
  | .handle _ => QuantityChoice x y
  | .amount p _ =>
    if p = .measure then y = .visible (initial x.base).cite
    else Ordinary x (initial x.base).cite y

def render (b : Bool) (c : String) : LossTrace :=
  if b then .luk c else .visible c

theorem render_iff (x : Input) (b : Bool) (c : String) (y : LossTrace)
    (h : b = true ↔ Suppressed x) :
    y = render b c ↔ Ordinary x c y := by
  cases b <;> simp [Ordinary,render,← h]

def carryOver (s : Pending) := render s.lost s.stock.cite

theorem carryOver_iff (x : Input) (s : Pending) (y : LossTrace) (g : Grounded x s) :
    y = carryOver s ↔ Ordinary x (initial x.base).cite y := by
  unfold carryOver
  rw [g.1,render_iff x _ _ _ g.2]

def fields (x : Input) (s : Pending) : List LossTrace :=
  if run sowing vessel (ask x s .sthan) then
    [render (struck x "ṣṭhan") "ṣṭhan"]
  else [carryOver s]

theorem fields_iff (x : Input) (s : Pending) (y : LossTrace) (g : Grounded x s)
    (h : x.base.kind = .measure ∧ Sown x) : y ∈ fields x s ↔ FieldChoice x y := by
  have f : Field (ask x s .sthan) := h.2
  have v : run sowing vessel (ask x s .sthan) = true ↔ x.base.word = "pātra" := by
    rw [exactFieldVessel.iff_spec]
    simp only [f,true_and]
    simp [ask,h.1,x.base.named]
  by_cases p : x.base.word = "pātra" <;>
    simp [fields,v,p,FieldChoice,render_iff x _ _ _ (struck_iff x "ṣṭhan"),carryOver_iff x s y g]

def payments (x : Input) (s : Pending) : List LossTrace :=
  if run payment portionMenu (ask x s (.visible .yat)) then [.visible "yat",.visible "ṭhan"]
  else if run payment ordinalMenu (ask x s (.visible .than)) then [.visible "ṭhan"]
  else [carryOver s]

theorem payments_iff (x : Input) (s : Pending) (y : LossTrace) (g : Grounded x s)
    (h : Paid x) : y ∈ payments x s ↔ PaymentChoice x y := by
  have p : ∀ t, Payment (ask x s t) := fun _ => h
  have a : run payment portionMenu (ask x s (.visible .yat)) = true ↔ HalfShare x := by
    rw [exactPortion.iff_spec]
    simp only [p,true_and]
    simp [ask,x.base.named,HalfShare]
  have b : run payment ordinalMenu (ask x s (.visible .than)) = true ↔ Fractional x := by
    rw [exactFraction.iff_spec]
    simp only [p,true_and]
    simp [ask,x.base.named,Fractional]
  by_cases ha : HalfShare x <;> by_cases hb : Fractional x <;>
    simp [payments,a,b,PaymentChoice,ha,hb,carryOver_iff x s y g,or_assoc]

def extraKha (x : Input) (s : Pending) : Bool :=
  let q := ask x s (.visible .kha)
  (if x.base.form.count.isSome then run quantity (unitCompound units false) q
   else run quantity unitsMenu q) ||
  run quantity (unitCompound ["kulija"] true) q

def protectedSthan (x : Input) (s : Pending) : Bool :=
  let q := ask x s .sthan
  run quantity (unitCompound units false) q ||
  run quantity (unitCompound ["kulija"] true) q

def keepAgain (x : Input) (s : Pending) :=
  !x.naming && run quantity (unitCompound ["kulija"] true) (ask x s (.visible .thanj))

def quantities (x : Input) (s : Pending) : List LossTrace :=
  carryOver s :: (offer (extraKha x s) [.visible "kha"] ++
    offer (protectedSthan x s) [.visible "ṣṭhan"] ++
    offer (keepAgain x s) [.visible "ṭhañ"])

theorem quantities_iff (x : Input) (s : Pending) (y : LossTrace) (g : Grounded x s)
    (h : x.base.kind = .measure ∧ Handled x) :
    y ∈ quantities x s ↔ QuantityChoice x y := by
  have q : ∀ t, Quantity (ask x s t) := fun _ => h.2
  have k : extraKha x s = true ↔ UnitWord x.base.word ∨ GroupKulija x := by
    by_cases d : Dvigu x.base.form <;>
      simp only [extraKha,dvigu_iff,d,if_true,if_false,Bool.or_eq_true,exactUnits.iff_spec,
        exactCompoundUnits.iff_spec,exactKulija.iff_spec,q,true_and] <;>
      simp [ask,Special,h.1,d,x.base.named,GroupKulija]
  have z : protectedSthan x s = true ↔
      (Dvigu x.base.form ∧ UnitWord x.base.word) ∨ GroupKulija x := by
    simp only [protectedSthan,Bool.or_eq_true,exactCompoundUnits.iff_spec,
      exactKulija.iff_spec,q,true_and]
    simp [ask,Special,h.1,GroupKulija]
  have r : keepAgain x s = true ↔ x.naming = false ∧ GroupKulija x := by
    simp only [keepAgain,Bool.and_eq_true,Bool.not_eq_true',exactKulija.iff_spec,q,true_and]
    simp [ask,Special,h.1,GroupKulija]
  simp [quantities,QuantityChoice,offer_iff,k,z,r,carryOver_iff x s y g,or_assoc]

def resolve (x : Input) (s : Pending) : List LossTrace :=
  match x.reading with
  | .sow _ => fields x s
  | .pay .. => payments x s
  | .handle _ => quantities x s
  | .amount p _ => if p = .measure then [.visible s.stock.cite] else [carryOver s]

theorem resolve_iff (x : Input) (s : Pending) (y : LossTrace)
    (g : Grounded x s) (h : Domain x) :
    y ∈ resolve x s ↔ Authorized x y := by
  unfold Domain at h
  unfold resolve Authorized
  cases he : x.reading with
  | sow _ => rw [he] at h; exact fields_iff x s y g h
  | pay _ _ => rw [he] at h; exact payments_iff x s y g h.2
  | handle _ => rw [he] at h; exact quantities_iff x s y g h
  | amount p _ =>
    by_cases hp : p = .measure <;> simp [hp,g.1,carryOver_iff x s y g]

/-! ## A total pass, with at most one pending item and four final branches

The lexical and case checks are finite decisions. After the singleton
grant the longest possible branch list consists of one ordinary trace and
three independent additional offers. There is no recursive rule search.
-/

theorem resolve_bound (x : Input) (s : Pending) :
    1 ≤ (resolve x s).length ∧ (resolve x s).length ≤ 4 := by
  cases hr : x.reading with
  | sow _ =>
    simp only [resolve,hr,fields]
    split <;> simp
  | pay _ _ =>
    simp only [resolve,hr,payments]
    split
    · simp
    · split <;> simp
  | handle _ =>
    simp only [resolve,hr,quantities,List.length_cons,List.length_append,offer]
    split <;> split <;> split <;> simp
  | amount p _ =>
    simp only [resolve,hr]
    split <;> simp

def execute (x : Input) : List (Pending × LossTrace) :=
  (grants x).flatMap fun a =>
    let s := pending x a
    if gate x s then (resolve x s).map fun y => (s,y) else []

def Origin (x : Input) (s : Pending) (y : LossTrace) :=
  Grounded x s ∧ Domain x ∧ Authorized x y

theorem singleton_run (x : Input) :
    execute x =
      let s := pending x (initial x.base)
      if gate x s then (resolve x s).map fun y => (s,y) else [] := by
  simp [execute,grants_unique]

-- connects: Panini.Certified.SecondaryQualities | Panini.Certified.Exchange | trace_iff | Select the inherited suffix and its actual ordinary loss, then resolve the measured amount under its case, interpretation and compound exceptions.
theorem trace_iff (x : Input) (s : Pending) (y : LossTrace) :
    (s,y) ∈ execute x ↔ Origin x s y := by
  let p := pending x (initial x.base)
  have g : Grounded x p := (grounded_iff x _).mpr rfl
  rw [singleton_run]
  by_cases hd : Domain x
  · simp only [gate_iff,if_true,List.mem_map,Prod.mk.injEq,Origin,grounded_iff,hd,true_and]
    constructor
    · rintro ⟨w,hw,hp,hy⟩
      subst w
      exact ⟨hp.symm,(resolve_iff x p y g hd).mp hw⟩
    · rintro ⟨rfl,a⟩
      exact ⟨y,(resolve_iff x p y g hd).mpr a,rfl,rfl⟩
  · simp [gate_iff,hd,Origin]

theorem progress (x : Input) : Domain x ↔ ∃ s y, Origin x s y := by
  constructor
  · intro hd
    let s := pending x (initial x.base)
    have g : Grounded x s := (grounded_iff x _).mpr rfl
    have b := (resolve_bound x s).1
    cases hr : resolve x s with
    | nil => simp [hr] at b
    | cons y ys =>
      exact ⟨s,y,g,hd,(resolve_iff x s y g hd).mp (by simp [hr])⟩
  · rintro ⟨_,_,_,h,_⟩
    exact h

def derivation : Pass Input Pending LossTrace where
  accepts := Domain
  allows := Origin
  run := execute
  checked := trace_iff
  progress := progress

-- connects: Panini.Certified.Exchange | Panini.Whole.Pass | outcomes_iff | Forget the intermediate pending suffix and recover exactly the licensed visible and silent citations on the restricted lexicon.
theorem outcomes_iff (x : Input) (y : LossTrace) :
    y ∈ derivation.outputs x ↔ Domain x ∧ Authorized x y := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨s,_,h,a⟩
    exact ⟨h,a⟩
  · rintro ⟨h,a⟩
    exact ⟨pending x (initial x.base),(grounded_iff x _).mpr rfl,h,a⟩

theorem bounded (x : Input) : (derivation.outputs x).length ≤ 4 := by
  simp only [Pass.outputs,List.length_map,derivation,singleton_run]
  split
  · simpa using (resolve_bound x (pending x (initial x.base))).2
  · simp

theorem productive (x : Input) : Domain x ↔ execute x ≠ [] :=
  derivation.productive x

/-! ## Recovering the construction from a silent suffix

A silent ṣṭhan is diagnostic here. It can only be the field exception.
Neither the protected quantity alternatives nor a renewed measure grant
can produce it. No qualified name can bear any silent trace.
-/

def Elidable (x : Input) (c : String) : Prop :=
  match x.reading with
  | .sow _ =>
    (x.base.word = "pātra" ∧ c = "ṣṭhan") ∨ (x.base.word ≠ "pātra" ∧ c = "ṭhañ")
  | .amount p _ => p ≠ .measure ∧ c = "ṭhañ"
  | _ => c = "ṭhañ"

private theorem suppressed_base (x : Input) (h : Suppressed x) :
    (initial x.base).cite = "ṭhañ" ∧ ¬HalfShare x ∧ ¬Fractional x := by
  have hd := h.2
  cases hb : x.base with
  | unit v n =>
    cases v <;> simp [HalfShare,Fractional,hb,Base.ordinal,Base.word,initial,Stock.cite]
  | _ => simp [hb,Dvigu,Base.form] at hd

-- connects: Panini.Certified.Exchange | Panini.Whole.Pass | silent_iff | Invert ordinary loss across all supported constructions and isolate which marked suffix can be silent after overrides and renewal.
theorem silent_iff (x : Input) (c : String) :
    .luk c ∈ derivation.outputs x ↔ Domain x ∧ Suppressed x ∧ Elidable x c := by
  rw [outcomes_iff]
  apply and_congr_right
  intro _
  by_cases h : Suppressed x
  · obtain ⟨a,b,f⟩ := suppressed_base x h
    unfold Authorized Elidable
    cases x.reading with
    | amount p _ => by_cases hp : p = .measure <;> simp [hp,h,Ordinary,a]
    | _ => simp [h,FieldChoice,PaymentChoice,QuantityChoice,Ordinary,a,b,f]
  · unfold Authorized
    cases x.reading with
    | amount p _ => by_cases hp : p = .measure <;> simp [hp,h,Ordinary]
    | _ => simp [h,FieldChoice,PaymentChoice,QuantityChoice,Ordinary]

/-! ## Comparisons and rejecting controls -/

def twoPots (v : Vibhakti) (r : Reading) : Input :=
  {base := .unit .patra (some "dvi"), source := v, reading := r}

example : derivation.outputs (twoPots .gen (.sow .seed)) = [.luk "ṣṭhan"] := by decide

example : derivation.outputs (twoPots .gen (.sow .sower)) = [] := by decide

example : derivation.outputs (twoPots .acc (.handle .cook)) =
    [.luk "ṭhañ",.visible "kha",.visible "ṣṭhan"] := by decide

example : derivation.outputs {twoPots .acc (.handle .cook) with naming := true} =
    [.visible "ṭhañ",.visible "kha",.visible "ṣṭhan"] := by decide

example : derivation.outputs (twoPots .nom (.amount .price .gen)) = [.luk "ṭhañ"] := by decide

example : execute (twoPots .nom (.amount .measure .gen)) =
    [(⟨.thanj,true⟩,.visible "ṭhañ")] := by decide

example : derivation.outputs (twoPots .nom (.amount .measure .loc)) = [] := by decide

example : derivation.outputs
    {base := .unit .kulija (some "tri"), source := .acc, reading := .handle .contain} =
    [.luk "ṭhañ",.visible "kha",.visible "ṣṭhan",.visible "ṭhañ"] := by decide

example : derivation.outputs
    {base := .unit .acita none, source := .acc, reading := .handle .remove} =
    [.visible "ṭhañ",.visible "kha"] := by decide

def halfDuty : Input :=
  {base := .part .bhaga, source := .nom, reading := .pay .duty .loc, halfCoin := true}

example : derivation.outputs halfDuty = [.visible "yat",.visible "ṭhan"] := by decide
example : derivation.outputs {halfDuty with halfCoin := false} = [] := by decide
example : derivation.outputs {halfDuty with reading := .pay .duty .dat} = [] := by decide
example : derivation.outputs {halfDuty with base := .part .ardha} = [.visible "ṭhan"] := by decide
example : derivation.outputs {halfDuty with base := .count .five,halfCoin := false} =
    [.visible "kan"] := by decide

def eightChapters : Input :=
  {base := .count .eight, source := .nom, reading := .amount .measure .gen,
   object := .sutraCorpus, units := .chapters}

example : derivation.outputs eightChapters = [.visible "kan"] := by decide
example : derivation.outputs {eightChapters with units := .members} = [] := by decide
example : derivation.outputs {eightChapters with units := .members, reading := .amount .wage .gen} =
    [.visible "kan"] := by decide

end Panini.Whole.FieldPrice
