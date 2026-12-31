import Panini.Certified.Materials
import Panini.Certified.Technical
import Panini.Whole.Substances
import Panini.Whole.PlaceNames

/-!
# Material stock, special food names and the Vedic prohibition

The elected formation branch of 4.1.82. A stock is an ordered list of
*edited base, marked suffix* pairs at a single genitive occurrence. The
background aṇ or añ is obtained from Substances.prior_exact, outside that
module's twenty-plant pass. The new computation admits no fruit. Rice is
admitted only with cake or offering, never the earlier generic food case.

Sources for 4.3.134–152, including ubhayatravibhāṣā at 141, addition even
to special proposals at 143, the separate genitive sense at 145, and the
precise source of mayaṭ barred at 151, are the Puṣpā Kāśikā.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
For apūpa versus puroḍāśa see the Bālamanoramā on 147. For tāla in a bow
versus other uses and the priority of aṇ over vṛddha mayaṭ see Nyāsa on 152.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.147.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.152.htm
For the initial-vowel designation see 1.1.73.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/

Closed lexical sample given below. Product, part, category, initial pitch,
conventional naming and use are supplied analyses, not world knowledge.
The segmented, unaccented word must spell the analyzed IAST stem. This
sample has no diphthongs, no final aspirates and no other vṛddha ground.
It omits śiṃśapā (anusvāra), most of tālādi, later material exceptions,
further derivation such as 5.4.29 on yāva, grading, accent and inflection.
For flour take ordinary usage, for material names only ordinary food.
No claim about the interaction of those name readings with Vedic usage.
The inherited agreement fields and event list have no role at this step.
-/

namespace Panini.Whole.GrainUse

open Panini.Certified
open Panini.Certified.Materials
open Panini.Batch

structure InputData extends Substances.Input where
  word : B163.Stem

def coarse : B163.Phone → Phone
  | .listed .u => .shortU
  | .uu => .longU
  | .listed .k => .k
  | p => if B163.vowel p then .otherVowel else .otherConsonant

def sounds (x : InputData) := x.word.map coarse
def timed (x : InputData) := x.word.map PlaceNames.timed

def sample := ["trapu","jatu","palāśa","khadira","spandana","karīra","śirīṣa",
  "yavāsa","vikaṅkata","śamī","śara","darbha","mṛd","kuṭī","tṛṇa","soma","balvaja",
  "āmra","śāla","śāka","tvac","aśman","mūrvā","piṣṭa","vrīhi","tila","yava",
  "parṇa","vardhra","bilva","muñja","garmuta","dhūma","tāla","śyāmāka"]

def Shapes (x : InputData) : Prop :=
  let f := x.frame
  (f.target = .other ∧ f.stem ≠ "vrīhi") ∨
  (f.target = .bow ∧ f.stem = "tāla" ∧ x.use = .other) ∨
  ((f.target = .cake ∨ f.target = .offering) ∧
   (f.stem = "piṣṭa" ∨ f.stem = "vrīhi") ∧ x.use = .food ∧ f.sense = .changed)

def shapes (x : InputData) : Bool :=
  let f := x.frame
  (f.target == .other && f.stem != "vrīhi") ||
  (f.target == .bow && f.stem == "tāla" && x.use == .other) ||
  ([Referent.cake,.offering].contains f.target &&
   ["piṣṭa","vrīhi"].contains f.stem && x.use == .food && f.sense == .changed)

def Goods (x : InputData) : Prop :=
  let f := x.frame
  Material f ∧ f.stem ∈ sample ∧ f.kind ≠ .animal ∧ Shapes x ∧
  (f.stem ∉ ["trapu","jatu","piṣṭa"] ∨ Product f ∧ f.kind = .other) ∧
  (f.stem ≠ "piṣṭa" ∨ f.register = .ordinary) ∧
  (f.named = false ∨ f.register = .ordinary ∧ x.use = .food ∧
    f.stem ∈ ["piṣṭa","vrīhi","tila","yava"])

def goods (x : InputData) : Bool :=
  let f := x.frame
  material f && sample.contains f.stem && f.kind != .animal && shapes x &&
  (!["trapu","jatu","piṣṭa"].contains f.stem || product f && f.kind == .other) &&
  (f.stem != "piṣṭa" || f.register == .ordinary) &&
  (!f.named || f.register == .ordinary && x.use == .food &&
    ["piṣṭa","vrīhi","tila","yava"].contains f.stem)

def Residual (x : InputData) :=
  Related x.frame ∧ x.frame.stem = "go" ∧ x.frame.target = .dung ∧
  x.frame.kind = .animal ∧ x.use = .other

def residual (x : InputData) :=
  dung (request x.frame .mayat) && x.frame.kind == .animal && x.use == .other

def Scope (x : InputData) :=
  PlaceNames.spelling x.word = x.frame.stem ∧ (Residual x ∨ Goods x)

def allowed (x : InputData) :=
  PlaceNames.spelling x.word == x.frame.stem && (residual x || goods x)

theorem residual_iff (x : InputData) : residual x = true ↔ Residual x := by
  simp [residual,exactDung.iff_spec,dungReading,request,Single,Takes,Does,Residual,and_assoc]

theorem allowed_iff (x : InputData) : allowed x = true ↔ Scope x := by
  have sh : shapes x = true ↔ Shapes x := by
    simp [shapes,Shapes,or_assoc,and_assoc]
  have g : goods x = true ↔ Goods x := by
    simp [goods,Goods,sh,exactMaterial.iff_spec,exactProduct.iff_spec,and_assoc,
      ← Bool.not_eq_true]
  simp [allowed,Scope,residual_iff,g]

/-- Even the shared rice lexeme has no shared input analysis. -/
theorem separate (x : InputData) (h : Scope x) : ¬Substances.Scope x.toInput := by
  intro old
  have mem := old.2.1
  rcases h.2 with r | g
  · rw [r.2.1] at mem
    exact (by decide : "go" ∉ Substances.plants) mem
  · have only : ∀ s ∈ sample, s ∈ Substances.plants → s = "vrīhi" := by decide
    have eq := only _ g.2.1 mem
    have target := old.2.2.2.2.2.2.1
    have sh : Shapes x := g.2.2.2.1
    rcases target with ht | ht <;> simp [Shapes,ht,eq] at sh

abbrev Piece := String × Mark
abbrev Stock := List Piece
abbrev State := InputData × Stock

def bare (x : InputData) (m : Mark) : Piece := (x.frame.stem,m)
def augmented (x : InputData) : Piece := (x.frame.stem.push 'ṣ',.an)

def effectOf (p : Piece) := Effect.add p.1 p.2
def action (x : InputData) (p : Piece) := Action.perform x.frame.source (effectOf p)
def ask (x : InputData) (p : Piece) : Ask := ⟨x.frame,action x p⟩

/-- Earlier suffix marks survive as distinct options even when the later
surface strings could coincide. The augment belongs only to the aṇ option. -/
def special (x : InputData) (m : Mark) : Stock :=
  if tinLac (ask x (augmented x)) then [augmented x]
  else if palasa (request x.frame .an) && palasa (request x.frame .anj)
    then [bare x .an,bare x .anj]
  else if lex ["śamī"] .tlanj (request x.frame .tlanj) then [bare x .tlanj]
  else [bare x m]

def Tin (x : InputData) :=
  Product x.frame ∧ (x.frame.stem = "trapu" ∨ x.frame.stem = "jatu")
def Palasa (x : InputData) :=
  Material x.frame ∧ x.frame.stem ∈
    ["palāśa","khadira","śiṃśapā","spandana","karīra","śirīṣa","yavāsa","vikaṅkata"]
def Sami (x : InputData) := Material x.frame ∧ x.frame.stem = "śamī"

def Prefer (p a b : Prop) := (p ∧ a) ∨ (¬p ∧ b)

theorem priority {α : Type} {b : Bool} {p : Prop} (h : b = true ↔ p)
    (q : α → Prop) (y n : α) :
    q (if b then y else n) ↔ Prefer p (q y) (q n) := by
  rw [← h]
  cases b <;> simp [Prefer]

def Initial (x : InputData) (m : Mark) (b : Stock) :=
  Prefer (Tin x) (b = [augmented x])
    (Prefer (Palasa x) (b = [bare x .an,bare x .anj])
      (Prefer (Sami x) (b = [bare x .tlanj]) (b = [bare x m])))

theorem initial_iff (x : InputData) (m : Mark) (b : Stock) :
    b = special x m ↔ Initial x m b := by
  have tin : tinLac (ask x (augmented x)) = true ↔ Tin x := by
    by_cases t : x.frame.stem = "trapu"
    · simp [exactTin.iff_spec,tinReading,Tin,ask,action,effectOf,augmented,t,Does,
        show "trapu".push 'ṣ' = "trapuṣ" from rfl]
    · by_cases j : x.frame.stem = "jatu" <;>
        simp [exactTin.iff_spec,tinReading,Tin,ask,action,effectOf,augmented,t,j,Does,
          show "jatu".push 'ṣ' = "jatuṣ" from rfl]
  have pal : (palasa (request x.frame .an) && palasa (request x.frame .anj)) = true
      ↔ Palasa x := by
    simp [exactPalasa.iff_spec,palasaReading,EitherMark,Single,Takes,Does,request,Palasa]
  have sam : lex ["śamī"] .tlanj (request x.frame .tlanj) = true ↔ Sami x := by
    simp [exactSami.iff_spec,samiReading,Single,Takes,Does,request,Sami]
  unfold special Initial
  rw [priority tin (b = ·),priority pal (b = ·),priority sam (b = ·)]

def tag (x : InputData) : Option Mark :=
  if residual x then none else some (Substances.affix x.toInput)

def incoming (x : InputData) : Stock :=
  if residual x then [bare x .mayat] else special x (Substances.affix x.toInput)

def Prepared (x : InputData) (r : Option Mark) (b : Stock) :=
  (Residual x ∧ r = none ∧ b = [bare x .mayat]) ∨
  (¬Residual x ∧ ∃ m, r = some m ∧ Substances.Prior x.toInput m ∧ Initial x m b)

theorem prepared_iff (x : InputData) (r : Option Mark) (b : Stock) (h : Scope x) :
    r = tag x ∧ b = incoming x ↔ Prepared x r b := by
  by_cases d : Residual x
  · simp [Prepared,tag,incoming,residual_iff,d]
  · have mat := (h.2.resolve_left d).1
    simp only [Prepared,tag,incoming,residual_iff,d,if_false,false_and,false_or,
      not_false_eq_true,true_and,← Substances.prior_exact x.toInput mat,← initial_iff]
    constructor
    · rintro ⟨er,eb⟩
      exact ⟨_,er,rfl,eb⟩
    · rintro ⟨m,er,rfl,eb⟩
      exact ⟨er,eb⟩

theorem stock_size (x : InputData) :
    incoming x ≠ [] ∧ (incoming x).length ≤ 2 := by
  unfold incoming special
  split
  · simp
  · split
    · simp
    · split
      · simp
      · split <;> simp

def supply : Pass InputData (Option Mark) State where
  accepts := Scope
  allows x r s := Scope x ∧ s.1 = x ∧ Prepared x r s.2
  run x := if allowed x then [(tag x,(x,incoming x))] else []
  checked := by
    rintro x r ⟨y,b⟩
    by_cases h : Scope x
    · simp [allowed_iff,h,← prepared_iff x r b h,and_left_comm]
    · simp [allowed_iff,h]
  progress := by
    intro x
    exact ⟨fun h => ⟨tag x,(x,incoming x),h,rfl,
      (prepared_iff _ _ _ h).mp ⟨rfl,rfl⟩⟩, fun ⟨_,_,h,_⟩ => h⟩

/-! Optional ordinary mayaṭ tests each proposed effect against the actual
stock, including any base edit. Its narrower obligatory counterpart reads
the first vowel, vowel count and lexical class from the same input. -/

def speaking (x : InputData) (b : Stock) (p : Piece) : Speaking :=
  ⟨⟨ask x p,b.map effectOf⟩,x.use⟩

def optional (x : InputData) (b : Stock) : Stock :=
  if ordinary x.frame x.use then
    (bare x .mayat :: b).filter fun p => freely (speaking x b p)
  else b

theorem option_preserves (x : InputData) (b : Stock) :
    optional x b = if ordinary x.frame x.use then bare x .mayat :: b else b := by
  unfold optional
  split
  · rename_i h
    apply List.filter_eq_self.mpr
    intro p hp
    apply (exactFree.iff_spec _).mpr
    refine ⟨(ordinary_iff ..).mp h,?_⟩
    rcases List.mem_cons.mp hp with rfl | mem
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨effectOf p,List.mem_map_of_mem mem,rfl⟩
  · rfl

def fixed (x : InputData) (b : Stock) :=
  obligatory ⟨speaking x b (bare x .mayat),Technical.gradeRun (timed x),sounds x⟩

def Fixed (x : InputData) :=
  Ordinary x.frame x.use ∧ (Technical.gradeSpec (timed x) ∨ Reed x.frame.stem ∨
    ((sounds x).filter vowel).length = 1)

theorem fixed_iff (x : InputData) (b : Stock) : fixed x b = true ↔ Fixed x := by
  simp [fixed,exactFixed.iff_spec,fixedReading,speaking,Fixed,Technical.exactVrddha.iff_spec,
    ask,action,effectOf,bare,Single,Takes,Does]

/-! Only the proposal made by 150 is subject to 151. Probe the cancellation
on the real list of marks and retain the original base edits in reserve. -/

def vedic (x : InputData) :=
  inChandas ⟨request x.frame .mayat,sounds x,x.pitch⟩

def Excluded (x : InputData) :=
  Phone.shortU ∈ sounds x ∨ x.frame.stem = "vardhra" ∨ x.frame.stem = "bilva"

def proposed (x : InputData) (b : Stock) : List Mark :=
  if vedic x then .mayat :: b.map Prod.snd else b.map Prod.snd

def cancellation (x : InputData) (b : Stock) : VedicMenu :=
  let marks := proposed x b
  ⟨⟨x.frame,marks,marks.filter (· != .mayat)⟩,sounds x⟩

theorem vedic_iff (x : InputData) : vedic x = true ↔ VedicTwo x.frame (sounds x) := by
  simp [vedic,exactVedic.iff_spec,chandasReading,request,Single,Takes,Does]

theorem canceled_iff (x : InputData) (b : Stock) :
    noMayat (cancellation x b) = true ↔ VedicTwo x.frame (sounds x) ∧ Excluded x := by
  rw [exactVedicBlock.iff_spec]
  change (VedicTwo x.frame (sounds x) ∧ Excluded x ∧
    DropMark (cancellation x b).toCancellation .mayat) ↔ _
  constructor
  · exact fun ⟨v,e,_⟩ => ⟨v,e⟩
  · rintro ⟨v,e⟩
    refine ⟨v,e,?_,(removed_iff ..).mpr rfl⟩
    simp [cancellation,proposed,vedic_iff,v]

def survives (x : InputData) (b : Stock) :=
  vedic x && !noMayat (cancellation x b)

theorem survives_iff (x : InputData) (b : Stock) :
    survives x b = true ↔ VedicTwo x.frame (sounds x) ∧ ¬Excluded x := by
  simp only [survives,Bool.and_eq_true,vedic_iff,Bool.not_eq_true',← Bool.not_eq_true,
    canceled_iff]
  exact and_congr_right fun v => by simp [v]

def required (x : InputData) (b : Stock) :=
  fixed x b || flour false (request x.frame .mayat) ||
  rice (request x.frame .mayat) || grains (request x.frame .mayat) || survives x b

def Required (x : InputData) :=
  Fixed x ∨ (Product x.frame ∧ x.frame.stem = "piṣṭa") ∨
  (Product x.frame ∧ x.frame.stem = "vrīhi" ∧ x.frame.target = .offering) ∨
  (Material x.frame ∧ x.frame.named = false ∧
    (x.frame.stem = "tila" ∨ x.frame.stem = "yava")) ∨
  (VedicTwo x.frame (sounds x) ∧ ¬Excluded x)

theorem required_iff (x : InputData) (b : Stock) :
    required x b = true ↔ Required x := by
  simp [required,Required,fixed_iff,survives_iff,or_assoc,
    exactFlour.iff_spec,exactRice.iff_spec,exactGrains.iff_spec,
    flourReading,riceReading,grainReading,Single,request,Takes,Does]

def BowClass (x : InputData) :=
  Material x.frame ∧ (x.frame.stem ∈
    ["bārhiṇa","indrāliśa","indrādṛśa","indrāyudha","cāpa","śyāmāka","pīyūkṣā"] ∨
    x.frame.stem = "tāla" ∧ x.frame.target = .bow)

def NamedCake (x : InputData) :=
  Product x.frame ∧ x.frame.stem = "piṣṭa" ∧ x.frame.named = true ∧ x.frame.target = .cake

theorem bow_iff (x : InputData) : palm (request x.frame .an) = true ↔ BowClass x := by
  simp [exactPalm.iff_spec,palmReading,BowClass,Single,request,Takes,Does,or_assoc]

theorem cake_iff (x : InputData) :
    flour true (request x.frame .kan) = true ↔ NamedCake x := by
  simp [exactCake.iff_spec,cakeReading,NamedCake,Single,request,Takes,Does]

def resolve (x : InputData) (b : Stock) : Stock :=
  if palm (request x.frame .an) then [bare x .an]
  else if flour true (request x.frame .kan) then [bare x .kan]
  else if required x b then [bare x .mayat]
  else optional x b

def Licit (x : InputData) (b : Stock) (p : Piece) :=
  Prefer (BowClass x) (p = bare x .an)
    (Prefer (NamedCake x) (p = bare x .kan)
      (Prefer (Required x) (p = bare x .mayat)
        (p ∈ b ∨ (Ordinary x.frame x.use ∧ p = bare x .mayat))))

theorem resolved (x : InputData) (b : Stock) (p : Piece) :
    p ∈ resolve x b ↔ Licit x b p := by
  have opt : p ∈ optional x b ↔ p ∈ b ∨ (Ordinary x.frame x.use ∧ p = bare x .mayat) := by
    rw [option_preserves]
    by_cases h : Ordinary x.frame x.use <;> simp [ordinary_iff,h,or_comm]
  unfold resolve Licit
  rw [priority (bow_iff x) (p ∈ ·),priority (cake_iff x) (p ∈ ·),
    priority (required_iff x b) (p ∈ ·),opt]
  simp

theorem resolve_size (x : InputData) (b : Stock) (h : b ≠ []) :
    resolve x b ≠ [] ∧ (resolve x b).length ≤ b.length + 1 := by
  unfold resolve
  split
  · simp
  split
  · simp
  split
  · simp
  rw [option_preserves]
  split <;> simp [h]

def issue : Pass State Piece Action where
  accepts s := s.2 ≠ []
  allows s p a := s.2 ≠ [] ∧ Licit s.1 s.2 p ∧ a = action s.1 p
  run s := if s.2 = [] then [] else (resolve s.1 s.2).map fun p => (p,action s.1 p)
  checked := by
    intro s p a
    by_cases h : s.2 = []
    · simp [h]
    · simp only [h,if_false,List.mem_map,Prod.mk.injEq,resolved,not_false_eq_true,true_and]
      exact ⟨fun ⟨_,hp,rfl,e⟩ => ⟨h,hp,e.symm⟩,fun ⟨_,hp,e⟩ => ⟨p,hp,rfl,e.symm⟩⟩
  progress := by
    intro s
    constructor
    · intro h
      obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (resolve_size s.1 s.2 h).1
      exact ⟨p,action s.1 p,h,(resolved ..).mp hp,rfl⟩
    · exact fun ⟨_,_,h,_⟩ => h

theorem feeds : supply.Feeds issue := by
  rintro x r ⟨y,b⟩ ⟨h,e,p⟩
  have eq := ((prepared_iff x r b h).mpr p).2
  exact eq.symm ▸ (stock_size x).1

def derive := supply.chain issue feeds

def Evidence (x : InputData) (r : Option Mark) (b : Stock) (p : Piece) (a : Action) :=
  Scope x ∧ Prepared x r b ∧ Licit x b p ∧ a = action x p

theorem replay (x : InputData) (r : Option Mark) (s : State) (p : Piece) (a : Action) :
    ((r,s,p),a) ∈ derive.run x ↔ s.1 = x ∧ Evidence x r s.2 p a := by
  rw [derive.checked]
  change ((Scope x ∧ s.1 = x ∧ Prepared x r s.2) ∧
    (s.2 ≠ [] ∧ Licit s.1 s.2 p ∧ a = action s.1 p)) ↔ _
  constructor
  · rintro ⟨⟨h,e,k⟩,_,v,g⟩
    rw [e] at v g
    exact ⟨e,h,k,v,g⟩
  · rintro ⟨e,h,k,v,g⟩
    have ok : supply.allows x r s := ⟨h,e,k⟩
    exact ⟨ok,feeds x r s ok,by rw [e]; exact v,by rw [e]; exact g⟩

-- connects: Panini.Whole.Substances | Panini.Certified.Materials | complete | The actual inherited stock is revised at its source by lexical, naming and register conditions while preserving the edited bases of retained options.
theorem complete (x : InputData) (a : Action) :
    a ∈ derive.outputs x ↔ ∃ r b p, Evidence x r b p a := by
  rw [Pass.outputs,List.mem_map]
  constructor
  · rintro ⟨⟨⟨r,s,p⟩,w⟩,hw,e⟩
    change w = a at e
    subst w
    exact ⟨r,s.2,p,((replay ..).mp hw).2⟩
  · rintro ⟨r,b,p,h⟩
    exact ⟨((r,(x,b),p),a),(replay ..).mpr ⟨rfl,h⟩,rfl⟩

theorem progress (x : InputData) : Scope x ↔ derive.run x ≠ [] := derive.productive x

theorem outputs (x : InputData) (h : Scope x) :
    derive.outputs x = (resolve x (incoming x)).map (action x) := by
  rw [derive,Pass.outputs_chain]
  simp [Pass.outputs,supply,issue,allowed_iff,h,(stock_size x).1,Function.comp_def]

/-- Finite string, phone and evidence scans followed by two acyclic
passes. The supply has one row, carrying at most two alternatives.
The second pass can increase the stock by at most one. -/
theorem bounded (x : InputData) : (derive.run x).length ≤ 3 := by
  have len : (derive.outputs x).length = (derive.run x).length := List.length_map Prod.snd
  rw [← len]
  by_cases h : Scope x
  · rw [outputs x h,List.length_map]
    exact Nat.le_trans (resolve_size x _ (stock_size x).1).2
      (Nat.succ_le_succ (stock_size x).2)
  · have stop : derive.run x = [] := by
      by_cases ne : derive.run x = []
      · exact ne
      · exact (h ((progress x).mpr ne)).elim
    simp [Pass.outputs,stop]

/-- Away from the independently prescribed food and palm classes, a
successful prohibition restores the *entire* incoming menu in order. -/
theorem restored (x : InputData) (h : Scope x)
    (cut : noMayat (cancellation x (incoming x)) = true)
    (food : x.frame.stem ∉ ["piṣṭa","vrīhi","tila","yava"]) (wood : ¬BowClass x) :
    derive.outputs x = (incoming x).map (action x) := by
  obtain ⟨v,e⟩ := (canceled_iff ..).mp cut
  have o : ¬ Ordinary x.frame x.use := fun a => by
    have r := a.2.1
    rw [v.2.1] at r
    contradiction
  simp only [List.mem_cons,List.not_mem_nil,or_false] at food
  have nc : ¬ NamedCake x := fun a => food (Or.inl a.2.1)
  have nr : ¬ Required x := by
    rintro (a | a | a | a | a)
    · exact o a.1
    · exact food (Or.inl a.2)
    · exact food (Or.inr (Or.inl a.2.1))
    · exact food (Or.inr (Or.inr a.2.2))
    · exact a.2 e
  simp [outputs x h,resolve,bow_iff,wood,cake_iff,nc,required_iff,nr,
    option_preserves,ordinary_iff,o]

-- connects: Panini.Certified.Technical | Panini.Certified.Materials | grade_priority | A first-vowel vṛddha blocks the ordinary background, with tālādi aṇ taking precedence over this mandatory mayaṭ.
theorem grade_priority (x : InputData) (h : Scope x) (o : Ordinary x.frame x.use)
    (g : Technical.gradeSpec (timed x)) :
    (BowClass x → derive.outputs x = [action x (bare x .an)]) ∧
    (¬BowClass x → derive.outputs x = [action x (bare x .mayat)]) := by
  have nc : ¬NamedCake x := by
    intro c
    have non : ¬Residual x := by
      intro r
      have eq := r.2.1
      rw [c.2.1] at eq
      contradiction
    have sh := (h.2.resolve_left non).2.2.2.1
    rcases sh with s | s | s
    · have eq := s.1
      rw [c.2.2.2] at eq
      contradiction
    · have eq := s.1
      rw [c.2.2.2] at eq
      contradiction
    · have eq := s.2.2.1
      rw [o.2.2] at eq
      contradiction
  have req : Required x := Or.inl ⟨o,Or.inl g⟩
  constructor <;> intro b <;>
    simp [outputs x h,resolve,bow_iff,b,cake_iff,nc,required_iff,req]

/-! Worked contrasts on the same stock. -/

private def query (f : Frame) (w : B163.Stem) (u : Use := .other) (p : Pitch := .high) :
    InputData :=
  { frame := f, pitch := p, word := w, use := u
    plant := (.masculine,.singular), food := (.neuter,.singular) }

private def milled (t : Referent) (n : Bool) :=
  query {stem := "piṣṭa",target := t,named := n}
    [.listed .p,.listed .i,.listed .«ṣ»,.listed .«ṭ»,.listed .a] .food

example : derive.outputs (milled .cake true) = [.perform 1 (.add "piṣṭa" .kan)] ∧
    derive.outputs (milled .cake false) = [.perform 1 (.add "piṣṭa" .mayat)] ∧
    derive.outputs (milled .offering true) = [.perform 1 (.add "piṣṭa" .mayat)] :=
  ⟨rfl,rfl,rfl⟩

private def grain (t : Referent) :=
  query {stem := "vrīhi",target := t,kind := .herb}
    [.listed .v,.listed .r,.ii,.listed .h,.listed .i] .food .low

example : derive.outputs (grain .offering) = [.perform 1 (.add "vrīhi" .mayat)] ∧
    derive.outputs (grain .cake) = [.perform 1 (.add "vrīhi" .an)] ∧
    derive.outputs (grain .fruit) = [] := ⟨rfl,rfl,rfl⟩

private def seed (n : Bool) :=
  query {stem := "tila",named := n,kind := .herb}
    [.listed .t,.listed .i,.listed .l,.listed .a] .food

example : derive.outputs (seed false) = [.perform 1 (.add "tila" .mayat)] ∧
    derive.outputs (seed true) = [.perform 1 (.add "tila" .an)] := ⟨rfl,rfl⟩

private def palmWood (t : Referent) :=
  query {stem := "tāla",target := t,kind := .tree}
    [.listed .t,.aa,.listed .l,.listed .a]

example : derive.outputs (palmWood .bow) = [.perform 1 (.add "tāla" .an)] ∧
    derive.outputs (palmWood .other) = [.perform 1 (.add "tāla" .mayat)] := ⟨rfl,rfl⟩

private def tinStock (r : Register) :=
  query {stem := "trapu",register := r}
    [.listed .t,.listed .r,.listed .a,.listed .p,.listed .u]

example : tag (tinStock .ordinary) = some .anj ∧
    derive.outputs (tinStock .ordinary) =
      [.perform 1 (.add "trapu" .mayat),.perform 1 (.add "trapuṣ" .an)] ∧
    noMayat (cancellation (tinStock .vedic) (incoming (tinStock .vedic))) = true ∧
    derive.outputs (tinStock .vedic) = [.perform 1 (.add "trapuṣ" .an)] :=
  ⟨rfl,rfl,rfl,rfl⟩

private def pole :=
  query {stem := "palāśa",kind := .tree}
    [.listed .p,.listed .a,.listed .l,.aa,.listed .«ś»,.listed .a] .other .low

example : derive.outputs pole =
    [.perform 1 (.add "palāśa" .mayat),.perform 1 (.add "palāśa" .an),
     .perform 1 (.add "palāśa" .anj)] := rfl

example : derive.outputs (query {stem := "śamī",kind := .tree}
      [.listed .«ś»,.listed .a,.listed .m,.ii] .other .low) =
    [.perform 1 (.add "śamī" .mayat),.perform 1 (.add "śamī" .tlanj)] := rfl

private def grass (r : Register) :=
  query {stem := "darbha",kind := .herb,register := r}
    [.listed .d,.listed .a,.listed .r,.listed .bh,.listed .a] .clothing

example : derive.outputs (grass .vedic) = [.perform 1 (.add "darbha" .mayat)] ∧
    derive.outputs (grass .ordinary) = [.perform 1 (.add "darbha" .an)] := ⟨rfl,rfl⟩

example : derive.outputs (query {stem := "muñja",kind := .herb,register := .vedic}
      [.listed .m,.listed .u,.listed .«ñ»,.listed .j,.listed .a]) =
      [.perform 1 (.add "muñja" .an)] ∧
    derive.outputs (query {stem := "dhūma",register := .vedic}
      [.listed .dh,.uu,.listed .m,.listed .a]) =
      [.perform 1 (.add "dhūma" .mayat)] := ⟨rfl,rfl⟩

private def cattle (r : Relation) :=
  query {stem := "go",kind := .animal,sense := r,target := .dung} [.listed .g,.listed .o]

example : derive.outputs (cattle .belonging) = [.perform 1 (.add "go" .mayat)] ∧
    derive.outputs (cattle .changed) = [] := ⟨rfl,rfl⟩

example : derive.outputs {pole with word := (grass .vedic).word} = [] ∧
    derive.outputs {pole with frame := {pole.frame with role := .ins}} = [] ∧
    derive.outputs {pole with frame := {pole.frame with links := []}} = [] ∧
    derive.outputs {pole with frame := {pole.frame with order := [2,1]}} = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

end Panini.Whole.GrainUse
