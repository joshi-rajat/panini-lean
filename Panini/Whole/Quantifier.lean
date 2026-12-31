import Panini.Whole.Pass
import Panini.Certified.Numerals
import Panini.Certified.SecondaryQualities
import Panini.Certified.PronounScope
import Panini.Certified.Declension

/-!
# From quantities to the fate of jas

Scope is a connected, already interpreted paraphrase on the taddhita branch
of 5.2.39–47. Word is a finite lexicon, including a nonnumeral control
ending in śat. Groups count constituents, each label can denote a whole
collection. Prices and goods are independently segmented into portions
measured in common integer units. The excess reading has one baseline,
and independent unit IDs for it and the excess. No nested śatasahasra.
We infer the side valued in the exchange, the value of the numeral and
the applicable ending from those data.

A separate question at the output is what happens to *a live jas* on
the result, as an independent common stem used as masculine or neuter.
That slot is presupposed for this morphological test. No claim is made
that every sense occurs with every agreement feature. We retain the
marked affix edit, and return the suP decision before further phonology.
No general surface realization, Vedic or compound variants, arbitrary
numeral parsing, pramāṇa standards (37–38) or unrelated 35–36 senses.

The Kāśikā and Nyāsa on 41 distinguish the count question and explicitly
invoke jas loss. On 43 they require the *history* of tayap for the jas
option even after replacement. On 44 and 1.1.33 we use the split analysis
for ubha and obligatory sarvādi status of ubhaya.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.41.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.43.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.44.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.33.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.23.htm
The numeral, same-unit, and converse exchange conditions and the direct
plural decisions follow the Kāśikā at 5.2.39–47 and 7.1.17,20,22.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
-/

namespace Panini.Whole.Quantifier
open Certified Certified.SecondaryQualities
open Certified.Possession (gate)
open Batch.B105 (Vibhakti)

inductive Word where
  | yad | tad | etad | kim | idam | ubha
  | dvi | tri | pancan | dasan | ekadasan | vimsati | trimsat | gotrimsat
  deriving DecidableEq, Repr

def Word.key : Word → String
  | .yad => "yad" | .tad => "tad" | .etad => "etad" | .kim => "kim"
  | .idam => "idam" | .ubha => "ubha" | .dvi => "dvi" | .tri => "tri"
  | .pancan => "pañcan" | .dasan => "daśan" | .ekadasan => "ekādaśan"
  | .vimsati => "viṃśati" | .trimsat => "triṃśat" | .gotrimsat => "gotriṃśat"

def Word.number : Word → Option Nat
  | .dvi => some 2 | .tri => some 3 | .pancan => some 5 | .dasan => some 10
  | .ekadasan => some 11 | .vimsati => some 20 | .trimsat => some 30
  | _ => none

inductive Sense where
  | amount | countQuestion | reproach
  | components (groups : List Nat)
  | above (baseline observed baseUnit extraUnit : Nat)
  | exchange (unit : Nat) (price goods : List Nat)

structure Input where
  word : Word
  sense : Sense
  source : Vibhakti := .nom
  target : Vibhakti := .gen
  neuter : Bool := false

/-- The two ayac edits record different accents. Both still target tayap. -/
inductive Edit where
  | vat | gh | dati | tay | finalAya | initialAya | da | mayat
  deriving DecidableEq, Repr

def Edit.mark : Edit → Numerals.Ending
  | .vat => .add "vatup"
  | .gh => .replace "vatup" "ghatup" .usual
  | .dati => .add "ḍati"
  | .tay => .add "tayap"
  | .finalAya => .replace "tayap" "ayac" .finalHigh
  | .initialAya => .replace "tayap" "ayac" .initialHigh
  | .da => .add "ḍa"
  | .mayat => .add "mayaṭ"

/- An extensional specification using only the input, observed quantities
and lexemes. In particular no compound information or numeral status is
requested as an input flag. -/

def Genitive (x : Input) := x.source = .nom ∧ x.target = .gen

def Deictic (w : Word) := w.key = "yad" ∨ w.key = "tad" ∨ w.key = "etad"
def ShortPair (w : Word) := w.key = "kim" ∨ w.key = "idam"

def Price (w : Word) (unit : Nat) (many one : List Nat) : Prop :=
  ∃ n, w.number = some n ∧ one = [unit] ∧ 1 < n ∧ many.length = n ∧
    0 < unit ∧ ∀ p ∈ many, p = unit

def Excess (x : Input) (b t u v : Nat) :=
  x.source = .nom ∧ x.target = .loc ∧ (b = 100 ∨ b = 1000) ∧ u = v ∧
    ((x.word = .ekadasan ∧ t = b + 11) ∨ (x.word = .vimsati ∧ t = b + 20) ∨
      (x.word = .trimsat ∧ t = b + 30))

def Licensed (x : Input) (e : Edit) : Prop :=
  match x.sense with
  | .amount => Genitive x ∧
      ((Deictic x.word ∧ e = .vat) ∨ (ShortPair x.word ∧ e = .gh))
  | .countQuestion => Genitive x ∧ x.word.key = "kim" ∧ (e = .gh ∨ e = .dati)
  | .reproach => False
  | .components gs => Genitive x ∧
      ((x.word.key = "ubha" ∧ gs.length = 2 ∧ e = .initialAya) ∨
       (x.word.number = some gs.length ∧
        (e = .tay ∨ ((x.word.key = "dvi" ∨ x.word.key = "tri") ∧ e = .finalAya))))
  | .above b t u v => Excess x b t u v ∧ e = .da
  | .exchange a ps gs => Genitive x ∧
      (Price x.word a ps gs ∨ Price x.word a gs ps) ∧ e = .mayat

def Domain (x : Input) : Prop :=
  match x.sense with
  | .amount => Genitive x ∧ (Deictic x.word ∨ ShortPair x.word)
  | .countQuestion => Genitive x ∧ x.word.key = "kim"
  | .reproach => False
  | .components gs => Genitive x ∧
      ((x.word.key = "ubha" ∧ gs.length = 2) ∨ x.word.number = some gs.length)
  | .above b t u v => Excess x b t u v
  | .exchange a ps gs => Genitive x ∧ (Price x.word a ps gs ∨ Price x.word a gs ps)

theorem available (x : Input) : Domain x ↔ ∃ e, Licensed x e := by
  unfold Domain Licensed
  cases x.sense <;> simp [← and_assoc, and_or_left, exists_or, or_assoc]
  apply or_congr_right
  exact ⟨Or.inl, fun h => h.elim id (fun q => q.elim And.left And.left)⟩

/- Executable selection. Cases have two different encodings in the
certified modules. Both projections take the same source case. -/

def sourceCase : Vibhakti → Batch.B063.Case
  | .nom => .nom | .acc => .acc | .instr => .instr | .dat => .dat
  | .abl => .abl | .gen => .gen | .loc => .loc

private theorem nom (c : Vibhakti) : sourceCase c = .nom ↔ c = .nom := by
  cases c <;> decide

def query (x : Input) (r : Numerals.Relation) (e : Edit) : Numerals.Quantity :=
  ⟨x.word.key,sourceCase x.source,r,x.word.number.isSome,e.mark⟩

def Word.tail : Word → Numerals.Tail
  | .dasan | .ekadasan => .dasan
  | .trimsat | .gotrimsat => .sat
  | .vimsati => .vimsati
  | _ => .other

def Word.prior : Word → List String
  | .ekadasan => ["eka"] | .gotrimsat => ["go"] | _ => []

def unitBase (b : Nat) : Numerals.HundredOrThousand :=
  if b = 100 then .hundred else if b = 1000 then .thousand else .other

private theorem base_ok (b : Nat) :
    (unitBase b = .hundred ∨ unitBase b = .thousand) ↔ (b = 100 ∨ b = 1000) := by
  unfold unitBase
  split <;> simp_all
  split <;> simp_all

def surplus (x : Input) (b t u v : Nat) : Bool :=
  let q : Numerals.Excess := ⟨sourceCase x.source,x.word.tail,x.word.prior,
    x.word.number.isSome,v,u,unitBase b,x.word.number.map (b + ·) == some t,.add "ḍa"⟩
  x.target == .loc && (Numerals.addRun false q || Numerals.addRun true q)

private theorem increments (w : Word) (b t : Nat) :
    (((w.tail = .dasan ∧ ∃ a xs, w.prior = a :: xs) ∨
       (w.tail = .sat ∨ w.tail = .vimsati)) ∧
      w.number.isSome = true ∧ w.number.map (b + ·) = some t) ↔
    ((w = .ekadasan ∧ t = b + 11) ∨ (w = .vimsati ∧ t = b + 20) ∨
      (w = .trimsat ∧ t = b + 30)) := by
  cases w <;> simp [Word.tail,Word.prior,Word.number,eq_comm]

theorem surplus_iff (x : Input) (b t u v : Nat) : surplus x b t u v = true ↔
    Excess x b t u v := by
  simp only [surplus,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Numerals.exactTenEnd.iff_spec,Numerals.exactLargerEnd.iff_spec,
    Numerals.tenSpec,Numerals.largerSpec,Numerals.excessContext,nom,base_ok,
    and_true, Excess, ← increments, eq_comm (a := v) (b := u)]
  rw [← and_assoc (a := x.word.tail = .dasan), ← or_and_right]
  simp only [and_assoc, and_left_comm, and_comm]

def trade (x : Input) (a : Nat) (ps gs : List Nat) (side : Extent.Direction) :=
  Extent.portionRun ⟨x.source,x.target,x.word.number,a,.portions ps,.portions gs,side,.mayat⟩

theorem trade_iff (x : Input) (a : Nat) (ps gs : List Nat) :
    (trade x a ps gs .price || trade x a ps gs .goods) = true ↔
      Genitive x ∧ (Price x.word a ps gs ∨ Price x.word a gs ps) := by
  simp [trade,Extent.exactExchange.iff_spec,Extent.More,Price,Genitive,and_assoc,
    ← and_or_left]

def select (x : Input) : List Edit :=
  let gen := x.target == .gen
  match x.sense with
  | .amount =>
    gate (Extent.demonstrative ⟨x.word.key,x.source,x.target,.amount,.vatup⟩) [.vat] ++
      gate (gen && Numerals.measureRun false (query x .itsAmount .gh)) [.gh]
  | .countQuestion =>
    [Edit.gh,.dati].filter fun e =>
      gen && Numerals.measureRun true (query x .itsDeterminateNumber e)
  | .reproach => []
  | .components gs =>
    if x.word.key == "ubha" then
      gate (gen && gs.length == 2 &&
        Numerals.partRun .both (query x .itsComponents .initialAya)) [.initialAya]
    else
      let fit := gen && x.word.number == some gs.length
      gate (fit && Numerals.partRun .general (query x .itsComponents .tay)) [.tay] ++
        gate (fit && Numerals.partRun .twoThree (query x .itsComponents .finalAya)) [.finalAya]
  | .above b t u v => gate (surplus x b t u v) [.da]
  | .exchange a ps gs => gate (trade x a ps gs .price || trade x a ps gs .goods) [.mayat]

private theorem ubha_none (w : Word) (h : w.key = "ubha") : w.number = none := by
  cases w <;> first | rfl | contradiction

-- connects: Panini.Certified.SecondaryQualities | Panini.Certified.Numerals | select_iff | Resolve amount, numerical interrogation, component replacement, actual increments and the two exchange directions from one lexicon and case pair.
theorem select_iff (x : Input) (e : Edit) : e ∈ select x ↔ Licensed x e := by
  unfold select Licensed
  cases x.sense with
  | amount =>
    simp [Extent.exactAmount.iff_spec,Numerals.exactExtent.iff_spec,query,Edit.mark,
      Numerals.extentSpec,nom,Genitive,Deictic,ShortPair,and_or_left,and_assoc,
      and_left_comm,and_comm]
  | countQuestion =>
    cases e <;> simp [Numerals.exactHowMany.iff_spec,query,Edit.mark,Numerals.howManySpec,
      nom,Genitive,and_assoc,and_comm,and_left_comm]
  | reproach => simp
  | components gs =>
    by_cases h : x.word.key = "ubha"
    · simp [h,ubha_none x.word h,Numerals.exactBoth.iff_spec,
        Numerals.bothSpec,query,Edit.mark,nom,Genitive,and_assoc,and_left_comm,and_comm]
    · cases hn : x.word.number <;>
        simp [h,hn,Numerals.exactParts.iff_spec,Numerals.exactTwoThree.iff_spec,
          Numerals.twoThreeSpec,Numerals.partSpec,query,Edit.mark,nom,Genitive,
          and_or_left,and_assoc,and_left_comm,and_comm]
  | above b t u v => simp [surplus_iff]
  | exchange a ps gs =>
    simp only [Possession.gate_iff, trade_iff, List.mem_singleton, and_assoc]

private theorem gate_length {α : Type} (b : Bool) (xs : List α) :
    (gate b xs).length ≤ xs.length := by
  cases b <;> simp [gate]

theorem select_bound (x : Input) : (select x).length ≤ 2 := by
  unfold select
  cases x.sense <;> dsimp only
  · rw [List.length_append]
    exact Nat.add_le_add (gate_length _ _) (gate_length _ _)
  · exact List.length_filter_le _ _
  · decide
  · split
    · exact Nat.le_trans (gate_length _ _) (by decide)
    · rw [List.length_append]
      exact Nat.add_le_add (gate_length _ _) (gate_length _ _)
  · exact Nat.le_trans (gate_length _ _) (by decide)
  · exact Nat.le_trans (gate_length _ _) (by decide)

/-! The second pass uses the history of each successful operation.
    Its input is independent of the search that produced that history. -/

structure Host where
  word : Word
  edit : Edit
  neuter : Bool
  deriving DecidableEq, Repr

def suffixPass : Pass Input Unit Host where
  accepts := Domain
  allows x _ h := h.word = x.word ∧ h.neuter = x.neuter ∧ Licensed x h.edit
  run x := (select x).map fun e => ((),⟨x.word,e,x.neuter⟩)
  checked := by
    rintro x ⟨⟩ ⟨w,e,g⟩
    simp [List.mem_map,select_iff,eq_comm,and_assoc,and_comm,and_left_comm]
  progress := by
    intro x
    rw [available]
    constructor
    · rintro ⟨e,h⟩
      exact ⟨(),⟨x.word,e,x.neuter⟩,rfl,rfl,h⟩
    · rintro ⟨_,s,_,_,h⟩
      exact ⟨s.edit,h⟩

inductive Status where
  | ordinary | sarvanaman | numeral | sat
  deriving DecidableEq, Repr

/-- The lexical suffix identity in the numeral test is that of the
origin, even if gh has replaced v. Only the terminal class is needed
here. The empty body in the vatup inquiry drops all preceding sounds. -/
def quantitative (s : Labels.Stem) : Status :=
  if Labels.from23 s then
    if Labels.from25 s then .sat else .numeral
  else .ordinary

def tayapOption (w : Word) :=
  PronounScope.vary PronounScope.firstGroup (fun r => r.base == .stem "nema")
    ⟨⟨.tayap w.key,.other,.common,.changeJas⟩,[false,true]⟩

def statuses (h : Host) : List Status :=
  match h.edit with
  | .vat | .gh => [quantitative (.vatup [])]
  | .dati => [quantitative (.dati .taddhita [.k])]
  | .tay | .finalAya | .initialAya =>
      if tayapOption h.word then [.ordinary,.sarvanaman]
      else if PronounScope.byGana ⟨["ubhaya"],.direct⟩ then [.sarvanaman] else []
  | .da | .mayat => [.ordinary]

def Assigned (h : Host) (s : Status) : Prop :=
  match h.edit with
  | .vat | .gh => s = .numeral
  | .dati => s = .sat
  | .tay | .finalAya | .initialAya =>
    s = .sarvanaman ∨ (h.word.key ≠ "ubha" ∧ s = .ordinary)
  | .da | .mayat => s = .ordinary

private theorem vat_status : quantitative (.vatup []) = .numeral := by
  have ha : Labels.from23 (.vatup []) = true :=
    (PronounScope.exactAdditional.iff_spec _).mpr (by simp [PronounScope.additional])
  have hb : ¬Labels.from25 (.vatup []) = true := by
    rw [PronounScope.exactDatiSat.iff_spec]
    simp [PronounScope.datiSat]
  rw [quantitative, if_pos ha, if_neg hb]

private theorem dati_status : quantitative (.dati .taddhita [.k]) = .sat := by
  have ha : Labels.from23 (.dati .taddhita [.k]) = true :=
    (PronounScope.exactAdditional.iff_spec _).mpr (by simp [PronounScope.additional])
  have hb : Labels.from25 (.dati .taddhita [.k]) = true :=
    (PronounScope.exactDatiSat.iff_spec _).mpr
      ⟨Or.inr ((PronounScope.exactAdditional.iff_spec _).mp ha),.taddhita,[.k],rfl⟩
  rw [quantitative, if_pos ha, if_pos hb]

private theorem optional_iff (w : Word) : tayapOption w = true ↔ w.key ≠ "ubha" := by
  simp [tayapOption,PronounScope.exactFirstGroup.iff_spec,PronounScope.firstSpec]

private theorem mandatory : PronounScope.byGana ⟨["ubhaya"],.direct⟩ = true := by
  apply (PronounScope.exactSarvadi.iff_spec _).mpr
  exact ⟨by decide,by decide,"ubhaya",by decide,[],rfl⟩

theorem statuses_iff (h : Host) (s : Status) : s ∈ statuses h ↔ Assigned h s := by
  unfold statuses Assigned
  cases h.edit <;> simp [vat_status,dati_status,mandatory,optional_iff]
  all_goals by_cases hw : h.word.key = "ubha" <;> simp [hw,or_comm]

theorem statuses_bound (h : Host) : (statuses h).length ≤ 2 := by
  unfold statuses
  cases h.edit <;> simp [mandatory]
  all_goals split <;> decide

abbrev Ending := Batch.B160.Ending

def retain : Ending := .keep (.direct .nom .pl)

/-- Project the derived stem to just the edge and grammatical class
consulted in 7.1.17–22. No phonological shape is inferred from the
source numeral (e.g. pañcan would incorrectly supply a final n). -/
def edge (s : Status) (neuter : Bool) : Declension.Plural :=
  let gender := if neuter then Declension.Gender.neuter else .masculine
  match s with
  | .ordinary => ⟨['a'],.other,gender⟩
  | .sarvanaman => ⟨['a'],.sarvanaman,gender⟩
  | .numeral => ⟨['t'],.numeral ['t'] .independent,gender⟩
  | .sat => ⟨['i'],.dati .independent,gender⟩

def resolve (s : Status) (neuter : Bool) : Ending :=
  let p := edge s neuter
  if Declension.run (.both .pl) Declension.drop ⟨p,.nom,.pl,.luk⟩ then .luk
  else if Declension.run (.both .pl) Declension.neuterPlural
      ⟨p,.nom,.pl,.replace "śi"⟩ then .replace "śi"
  else if Declension.run .nominativePlural Declension.jas
      ⟨p,.nom,.pl,.replace "śī"⟩ then .replace "śī"
  else retain

def Fate (s : Status) (g : Bool) (z : Ending) : Prop :=
  (s = .sat ∧ z = .luk) ∨ (s ≠ .sat ∧ g = true ∧ z = .replace "śi") ∨
  (g = false ∧ s = .sarvanaman ∧ z = .replace "śī") ∨
  (g = false ∧ (s = .ordinary ∨ s = .numeral) ∧ z = retain)

theorem resolve_iff (s : Status) (g : Bool) (z : Ending) : resolve s g = z ↔ Fate s g z := by
  have luk : Declension.run (.both .pl) Declension.drop
      ⟨edge s g,.nom,.pl,.luk⟩ = true ↔ s = .sat := by
    rw [Declension.satLuk.iff_spec,Declension.dropSpec]
    cases s <;> simp [edge,Declension.Slot,Declension.SixClass,Declension.Eight,
      ← List.getLast?_eq_some_iff]
  have short : Declension.run (.both .pl) Declension.neuterPlural
      ⟨edge s g,.nom,.pl,.replace "śi"⟩ = true ↔ g = true ∧ s ≠ .sat := by
    rw [Declension.shortShi.iff_spec,Declension.shortShiSpec]
    cases s <;> cases g <;> simp [edge,Declension.Slot,Declension.SixClass,
      ← List.getLast?_eq_some_iff]
  have long : Declension.run .nominativePlural Declension.jas
      ⟨edge s g,.nom,.pl,.replace "śī"⟩ = true ↔ s = .sarvanaman ∧ g = false := by
    rw [Declension.longShi.iff_spec,Declension.pronounJas]
    cases s <;> cases g <;> simp [edge,Declension.Slot,← List.getLast?_eq_some_iff]
  simp only [resolve,luk,short,long]
  cases s <;> cases g <;> simp [Fate,eq_comm]

abbrev Result := Numerals.Ending × Ending

def pluralPass : Pass Host Status Result where
  accepts _ := True
  allows h s o := Assigned h s ∧ o.1 = h.edit.mark ∧ Fate s h.neuter o.2
  run h := (statuses h).map fun s => (s,h.edit.mark,resolve s h.neuter)
  checked := by
    rintro h s ⟨a,z⟩
    simp [List.mem_map,statuses_iff,resolve_iff,eq_comm (a := h.edit.mark)]
    constructor
    · rintro ⟨_,hs,rfl,ha,hf⟩
      exact ⟨hs,ha,hf⟩
    · rintro ⟨hs,ha,hf⟩
      exact ⟨s,hs,rfl,ha,hf⟩
  progress := by
    intro h
    have someStatus : ∃ s, Assigned h s := by
      unfold Assigned
      cases h.edit <;> simp
    obtain ⟨s,hs⟩ := someStatus
    exact iff_of_true trivial ⟨s,(h.edit.mark,resolve s h.neuter),hs,rfl,
      (resolve_iff _ _ _).mp rfl⟩

theorem feeds : suffixPass.Feeds pluralPass := fun _ _ _ _ => trivial

def grammar := suffixPass.chain pluralPass feeds

def Derives (x : Input) (o : Result) :=
  ∃ e s, Licensed x e ∧ Assigned ⟨x.word,e,x.neuter⟩ s ∧
    o.1 = e.mark ∧ Fate s x.neuter o.2

-- connects: Panini.Certified.PronounScope | Panini.Certified.Declension | complete | Carry the selected affix origin into the two numeral classes or the tayap jas option and resolve luk, short śi, long śī or surviving jas.
theorem complete (x : Input) (o : Result) : o ∈ grammar.outputs x ↔ Derives x o := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨_,⟨w,e,g⟩,s⟩,⟨hw,hg,h⟩,k⟩
    change w = x.word at hw
    change g = x.neuter at hg
    subst w g
    exact ⟨e,s,h,k⟩
  · rintro ⟨e,s,h,k⟩
    exact ⟨((),⟨x.word,e,x.neuter⟩,s),⟨rfl,rfl,h⟩,k⟩

theorem progress (x : Input) : Domain x ↔ grammar.outputs x ≠ [] := by
  change grammar.accepts x ↔ _
  rw [Pass.productive]
  simp [Pass.outputs]

theorem preserved (x : Input) (e : Edit) (he : Licensed x e) :
    ∃ z, (e.mark,z) ∈ grammar.outputs x := by
  obtain ⟨s,o,h⟩ := (pluralPass.progress ⟨x.word,e,x.neuter⟩).mp trivial
  obtain ⟨hs,ha,hf⟩ := h
  exact ⟨o.2,(complete _ _).mpr ⟨e,s,he,hs,rfl,hf⟩⟩

private theorem continuation_bound (xs : List Host) :
    (xs.flatMap pluralPass.outputs).length ≤ 2 * xs.length := by
  induction xs with
  | nil => simp
  | cons h xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    apply Nat.add_le_add ih
    simpa [Pass.outputs,pluralPass] using statuses_bound h

/-- Two fixed passes. Every inspection of a list is a total library
operation, and neither stage recursively calls the other. -/
theorem bound (x : Input) : (grammar.outputs x).length ≤ 4 := by
  rw [grammar,Pass.outputs_chain]
  apply Nat.le_trans (continuation_bound _)
  have h : (suffixPass.outputs x).length ≤ 2 := by
    simpa [Pass.outputs,suffixPass] using select_bound x
  exact Nat.mul_le_mul_left 2 h

/-! Recover constraints on the input from two particularly revealing
outcomes, without taking a rule or designation as input. -/

private theorem sat_origin (h : Host) : Assigned h .sat ↔ h.edit = .dati := by
  unfold Assigned
  cases h.edit <;> simp

-- connects: Panini.Certified.Numerals | Panini.Certified.Declension | lost_iff | Recover the exact question, both case requirements and ḍati from loss of jas, even when the other branch would have neuter śi.
theorem lost_iff (x : Input) (a : Numerals.Ending) :
    (a,.luk) ∈ grammar.outputs x ↔
      Genitive x ∧ x.word.key = "kim" ∧ x.sense = .countQuestion ∧ a = .add "ḍati" := by
  rw [complete]
  constructor
  · rintro ⟨e,s,he,hs,ha,hf⟩
    have iss : s = .sat := by simpa [Fate,retain] using hf
    subst s
    have hd : e = .dati := (sat_origin _).mp hs
    subst e
    unfold Licensed at he
    cases hx : x.sense <;> simp [hx] at he
    exact ⟨he.1,he.2,rfl,ha⟩
  · rintro ⟨hg,hw,hr,rfl⟩
    refine ⟨.dati,.sat,?_,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩
    simp [Licensed,hr,hg,hw]

private theorem final_mark (e : Edit) : Edit.finalAya.mark = e.mark ↔ e = .finalAya := by
  cases e <;> decide

private theorem small (w : Word) (n : Nat) :
    (w.number = some n ∧ (w.key = "dvi" ∨ w.key = "tri")) ↔
      ((w = .dvi ∧ n = 2) ∨ (w = .tri ∧ n = 3)) := by
  cases w <;> simp [Word.key,Word.number,eq_comm]

def PairOrTriple (x : Input) :=
  ∃ gs, x.sense = .components gs ∧
    ((x.word = .dvi ∧ gs.length = 2) ∨ (x.word = .tri ∧ gs.length = 3))

private theorem final_domain (x : Input) :
    Licensed x .finalAya ↔ Genitive x ∧ PairOrTriple x := by
  unfold Licensed PairOrTriple
  cases x.sense <;> simp [small]

-- connects: Panini.Certified.Numerals | Panini.Certified.PronounScope | replaced_iff | The ordinary ayac replacement on a matching pair or triple retains both masculine jas outcomes. In the neuter they coincide.
theorem replaced_iff (x : Input) (z : Ending) :
    (Edit.finalAya.mark,z) ∈ grammar.outputs x ↔
      Genitive x ∧ PairOrTriple x ∧
      ((x.neuter = false ∧ (z = retain ∨ z = .replace "śī")) ∨
       (x.neuter = true ∧ z = .replace "śi")) := by
  rw [complete, ← and_assoc, ← final_domain]
  have key (h : Licensed x .finalAya) : x.word.key ≠ "ubha" := by
    obtain ⟨_,_,_,⟨h2,_⟩ | ⟨h3,_⟩⟩ := (final_domain x).mp h
    · rw [h2]
      decide
    · rw [h3]
      decide
  have selectFinal : Derives x (Edit.finalAya.mark,z) ↔ Licensed x .finalAya ∧
      ∃ s, Assigned ⟨x.word,.finalAya,x.neuter⟩ s ∧ Fate s x.neuter z := by
    constructor
    · rintro ⟨e,s,he,hs,hm,hf⟩
      obtain rfl := (final_mark e).mp hm
      exact ⟨he,s,hs,hf⟩
    · rintro ⟨he,s,hs,hf⟩
      exact ⟨.finalAya,s,he,hs,rfl,hf⟩
  rw [selectFinal]
  apply and_congr_right
  intro he
  have opt (s : Status) : Assigned ⟨x.word,.finalAya,x.neuter⟩ s ↔
      s = .sarvanaman ∨ s = .ordinary := or_congr_right (and_iff_right (key he))
  simp only [opt,or_and_right,exists_or,exists_eq_left]
  cases x.neuter <;> simp [Fate,or_comm]

/- Worked examples. The output list counts derivations. In a neuter
tayap example the two statuses can give the same suP operation. -/

example : grammar.outputs {word := .kim, sense := .countQuestion, neuter := true} =
    [(.replace "vatup" "ghatup" .usual,.replace "śi"),(.add "ḍati",.luk)] := by decide

example : grammar.outputs {word := .kim, sense := .amount} =
    [(.replace "vatup" "ghatup" .usual,retain)] := by decide

example : grammar.outputs {word := .tad, sense := .amount} =
    [(.add "vatup",retain)] := by decide

example : grammar.outputs {word := .kim, sense := .reproach} = [] ∧
    grammar.outputs {word := .kim, sense := .countQuestion, target := .loc} = [] := by decide

/-- Four distinct paths, including those corresponding to dvaye and dvayāḥ. -/
example : grammar.outputs {word := .dvi, sense := .components [6,9]} =
    [(.add "tayap",retain),(.add "tayap",.replace "śī"),
     (.replace "tayap" "ayac" .finalHigh,retain),
     (.replace "tayap" "ayac" .finalHigh,.replace "śī")] := by decide

example : grammar.outputs {word := .ubha, sense := .components [6,9]} =
    [(.replace "tayap" "ayac" .initialHigh,.replace "śī")] ∧
    grammar.outputs {word := .tri, sense := .components [6,9]} = [] := by decide

example : select {word := .ekadasan, target := .loc, sense := .above 100 111 1 1} = [.da] ∧
    select {word := .dasan, target := .loc, sense := .above 100 110 1 1} = [] ∧
    select {word := .ekadasan, target := .loc, sense := .above 100 111 1 2} = [] := by decide

example : select {word := .trimsat, target := .loc, sense := .above 1000 1030 7 7} = [.da] ∧
    select {word := .gotrimsat, target := .loc, sense := .above 1000 1030 7 7} = [] := by decide

example : grammar.outputs {word := .dvi, sense := .exchange 3 [3] [3,3]} =
    [(.add "mayaṭ",retain)] ∧
    select {word := .dvi, sense := .exchange 3 [3,3] [3]} = [.mayat] ∧
    select {word := .dvi, sense := .exchange 3 [3,2] [3]} = [] ∧
    select {word := .tri, sense := .exchange 3 [3,3] [3]} = [] := by decide

end Panini.Whole.Quantifier
