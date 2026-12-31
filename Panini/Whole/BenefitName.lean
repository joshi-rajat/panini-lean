import Panini.Whole.Pass
import Panini.Certified.SecondaryQualities
import Panini.Batch.B095

/-!
# Survival of cha, yat and their exceptions before the purchase sense

Two finite passes implement the derivative branch of 5.1.1–17. The first
chooses the inherited alternatives from the citation and reading. The second
transports those very alternatives through the construction and resolves
exceptions. Output retains the adjusted lexical unit, the special final
accent flag of 5.1.2 and the marked suffix, before general sound changes,
accent or inflection. The input contains no proposed suffix or priority.

The connected paraphrase and conventional use of a derivative are supplied.
The key is a nonempty IAST lexical unit, including viśvajana as a unit,
or the last member bhoga in the indicated bodily compound. Anatomical
terms are sampled by danta, kaṇṭha, oṣṭha and the bodily reading of nābhi.
The separate offering and preparation analyses use āmikṣā, puroḍāśa,
caru and saktu. Other keys assume no unrecorded exceptional reading.
The benefit exclusions in the commentary on 7 and 9 are explicit.
The product sense extends B095.changes by leather intended for chadis,
giving four leather products. Repeated purposes count as one.
For suitability we check the reported target case and reading. No other
compound analysis, vārttika additions (e.g. optional cha for sarva),
analytic alternatives or lexical productivity test is inferred.

Kāśikā on 5.1.1–17, especially earlier yat over optionality and leather,
the two nābhi readings, exclusive material purpose, the upānah priority
and the distinction between suitability and prospective acquisition
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
The Nyāsa and Tattvabodhinī on 5.1.13 give ḍhañ even for leather
intended for chadis. Following Bālamanoramā we set aside the separate
svārtha use of upadhi.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.13.htm
-/

namespace Panini.Whole.BenefitName

open Batch Certified Exchange SecondaryQualities.Defaults
open B097 (Vibhakti)

inductive Relation where
  | benefit
  | product (raw : String) (uses : List String)
  | possibility (target : Vibhakti) (reading : B096.Reading)
  | other
  deriving DecidableEq

structure Input where
  key : String
  source : Vibhakti
  sense : Relation
  naming : Bool := false
  bodilyNavel : Bool := false
  karmadharaya : Bool := false
  bodyCompound : Bool := false
  deriving DecidableEq

abbrev FormKey := String × Bool
abbrev Result := FormKey × EarlyAffix
abbrev Pending := Input × Prior

def Purpose (w : String) (goals : List String) :=
  w ∈ goals ∧ ∀ z ∈ goals, z = w

def dedicated (w : String) (goals : List String) :=
  !goals.isEmpty && goals.all (· == w)

theorem dedicated_iff (w : String) (goals : List String) :
    dedicated w goals = true ↔ Purpose w goals := by
  cases goals with
  | nil => simp [dedicated, Purpose]
  | cons z zs =>
    simp only [dedicated, Bool.and_eq_true, List.isEmpty_cons, Bool.not_false,
      true_and, List.all_eq_true, beq_iff_eq, Purpose]
    exact ⟨fun h => ⟨(h z List.mem_cons_self) ▸ List.mem_cons_self,h⟩, And.right⟩

/-- The Nyāsa's leather covering joins the supplied product samples. -/
def transformations := ("carman","chadis") :: B095.changes

def interpretation (x : Input) : Earlier :=
  match x.sense with
  | .benefit => .benefit
  | .possibility c r => .potential c r
  | .product raw goals =>
    if transformations.contains (raw,x.key) then
      .product (if raw == "carman" then .leather else .otherMatter) (dedicated x.key goals)
    else .other
  | .other => .other

def anatomical (x : Input) :=
  ["danta","kaṇṭha","oṣṭha"].contains x.key || (x.key == "nābhi" && x.bodilyNavel)

def ask (x : Input) (a : EarlyAffix) (p : Prior := .cha) : Early :=
  {base := x.key, source := x.source, meaning := interpretation x, result := a,
   inherited := p, naming := x.naming, bodyPart := anatomical x,
   compound := x.bodyCompound, bodyMeaning := x.bodyCompound,
   karmadharaya := x.karmadharaya}

def Hita (x : Input) := x.source = .dat ∧ x.sense = .benefit

def Matter (x : Input) := x.source = .dat ∧
  match x.sense with
  | .product raw goals => (raw,x.key) ∈ transformations ∧ Purpose x.key goals
  | _ => False

def Hide (x : Input) := x.source = .dat ∧
  match x.sense with
  | .product raw goals => (raw,x.key) ∈ transformations ∧ raw = "carman" ∧ Purpose x.key goals
  | _ => False

def Apt (x : Input) := x.source = .nom ∧
  (x.sense = .possibility .gen .possibleByFitness ∨
   x.sense = .possibility .loc .possibleByFitness)

def Scope (x : Input) := Hita x ∨ Matter x ∨ Apt x

private theorem hit_iff (x : Input) (a : EarlyAffix) (p : Prior) :
    Exchange.Benefit (ask x a p) ↔ Hita x := by
  cases h : x.sense <;> simp [ask,Exchange.Benefit,Hita,interpretation,h]
  split <;> simp

private theorem product_iff (x : Input) (a : EarlyAffix) (p : Prior) :
    Exchange.Product (ask x a p) ↔ Matter x := by
  cases h : x.sense with
  | product raw goals =>
    by_cases m : (raw,x.key) ∈ transformations <;> by_cases c : raw = "carman" <;>
      simp [c] at m <;>
      simp [ask,Exchange.Product,Matter,interpretation,h,m,c,dedicated_iff]
  | _ => simp [ask,Exchange.Product,Matter,interpretation,h]

private theorem hide_iff (x : Input) :
    (x.source = .dat ∧ interpretation x = .product .leather true) ↔ Hide x := by
  cases h : x.sense with
  | product raw goals =>
    by_cases m : (raw,x.key) ∈ transformations <;> by_cases c : raw = "carman" <;>
      simp [c] at m <;>
      simp [Hide,interpretation,h,m,c,dedicated_iff]
  | _ => simp [Hide,interpretation,h]

private theorem apt_iff (x : Input) (a : EarlyAffix) (p : Prior) :
    Exchange.Fitness (ask x a p) ↔ Apt x := by
  cases h : x.sense <;> simp [ask,Exchange.Fitness,Apt,interpretation,h]
  split <;> simp

private theorem scope_iff (x : Input) (a : EarlyAffix) (p : Prior) :
    BeforePurchase (ask x a p) ↔ Scope x := by
  rw [BeforePurchase,hit_iff,product_iff,apt_iff,Scope]

def admissible (x : Input) :=
  x.key != "" && !(x.sense == .benefit &&
    ["vṛṣan","brāhmaṇa","rājan","ācārya"].contains x.key) && basic (ask x .cha)

def Eligible (x : Input) :=
  x.key ≠ "" ∧ (x.sense = .benefit → x.key ∉ ["vṛṣan","brāhmaṇa","rājan","ācārya"]) ∧
    Scope x

theorem domain_iff (x : Input) : admissible x = true ↔ Eligible x := by
  simp only [admissible,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',
    Bool.eq_false_iff,beq_iff_eq,List.contains_iff_mem,exactCha.iff_spec,scope_iff,
    Eligible,and_assoc]
  simp [ask,not_and]

/-! The first heading can mandate an adjusted stem. A tiny search pool
is enough even for śvan. Completeness below does not assume this pool. -/

def raw (x : Input) : FormKey := (x.key,false)

def pool (x : Input) : List FormKey :=
  if x.key = "śvan" then [("śun",false),("śūn",true)]
  else if x.key = "nābhi" then [("nabha",false)]
  else if x.key = "ūdhas" then [("ūdhan",false)]
  else [raw x]

def Adjusted (x : Input) (z : FormKey) :=
  BaseForms x.key (anatomical x) z.1 z.2

private theorem covers (x : Input) (z : FormKey) (h : Adjusted x z) : z ∈ pool x := by
  rcases z with ⟨s,u⟩
  change BaseForms x.key (anatomical x) s u at h
  rcases h with ⟨h,rfl,rfl⟩ | ⟨k,_,rfl,rfl⟩ | ⟨k,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨k,rfl,rfl⟩
  · have r : finalU x.key = true ∨ Plain x.key := h.imp (finalU_iff _).mpr id
    have hs : x.key ≠ "śvan" := by intro e; rw [e] at r; exact (by unfold Plain; decide : ¬_) r
    have hn : x.key ≠ "nābhi" := by intro e; rw [e] at r; exact (by unfold Plain; decide : ¬_) r
    have hu : x.key ≠ "ūdhas" := by intro e; rw [e] at r; exact (by unfold Plain; decide : ¬_) r
    simp [pool,hs,hn,hu,raw]
  all_goals simp [pool,k]

def forms (x : Input) : List FormKey :=
  (pool x).filter fun z => gava ⟨ask x .yat,z.1,z.2⟩

theorem forms_iff (x : Input) (h : Scope x) (z : FormKey) :
    z ∈ forms x ↔ Adjusted x z := by
  simp only [forms,List.mem_filter,exactGava.iff_spec,scope_iff,h,true_and]
  exact ⟨fun k => k.2.2,fun k => ⟨covers x z k,rfl,k⟩⟩

private theorem empty_iff (x : Input) (h : Scope x) :
    forms x = [] ↔ ¬∃ z, Adjusted x z := by
  simp only [← forms_iff x h]
  cases forms x with
  | nil => simp
  | cons a as => exact iff_of_false (by simp) (fun n => n ⟨a,by simp⟩)

def food (x : Input) : Food :=
  ⟨ask x .yat, ["āmikṣā","puroḍāśa","caru"].contains x.key, x.key == "saktu"⟩

def Optional (x : Input) := x.key ≠ "havis" ∧ ¬Rounded x.key ∧
  (x.key = "āmikṣā" ∨ x.key = "puroḍāśa" ∨ x.key = "caru" ∨ x.key = "saktu" ∨ Apupa x.key)

def Fixed (x : Input) := (∃ z, Adjusted x z) ∨ (x.key = "kambala" ∧ x.naming = true)

def Plan (x : Input) (p : Prior) :=
  (Fixed x ∧ p = .yat) ∨
  (¬Fixed x ∧ ((Optional x ∧ p = .either) ∨ (¬Optional x ∧ p = .cha)))

def inherited (x : Input) : Prior :=
  if !(forms x).isEmpty || blanketRun (ask x .yat) then .yat
  else if apupa (food x) then .either else .cha

private theorem fixed_iff (x : Input) (h : Scope x) :
    (!(forms x).isEmpty || blanketRun (ask x .yat)) = true ↔ Fixed x := by
  simp only [Bool.or_eq_true,exactBlanket.iff_spec,hit_iff,product_iff,apt_iff,
    show Hita x ∨ Matter x ∨ Apt x from h,true_and,Fixed]
  rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.isEmpty_iff,empty_iff x h,Classical.not_not]
  simp [ask]

private theorem optional_iff (x : Input) (h : Scope x) :
    apupa (food x) = true ↔ Optional x := by
  simp only [food,exactApupa.iff_spec,scope_iff,h,true_and]
  simp [ask,Optional,or_assoc]

theorem plan_iff (x : Input) (h : Scope x) (p : Prior) :
    p = inherited x ↔ Plan x p := by
  unfold inherited
  by_cases f : Fixed x <;> by_cases o : Optional x <;>
    simp only [fixed_iff x h,optional_iff x h,f,o,Plan,if_true,if_false,
      true_and,false_and,not_true_eq_false,not_false_eq_true,or_false,false_or]

def headings : Pass Input Prior Pending where
  accepts := Eligible
  allows x p t := Eligible x ∧ Plan x p ∧ t = (x,p)
  run x := if admissible x then [(inherited x,(x,inherited x))] else []
  checked := by
    intro x p t
    by_cases h : Eligible x
    · simp only [domain_iff,h,if_true,List.mem_singleton,Prod.mk.injEq,true_and]
      constructor
      · rintro ⟨rfl,rfl⟩
        exact ⟨(plan_iff x h.2.2 _).mp rfl,rfl⟩
      · rintro ⟨k,rfl⟩
        rw [← plan_iff x h.2.2] at k
        rw [k]
        exact ⟨rfl,rfl⟩
    · simp [domain_iff,h]
  progress := by
    intro x
    exact ⟨fun h => ⟨_,_,h,(plan_iff x h.2.2 _).mp rfl,rfl⟩,fun ⟨_,_,h,_,_⟩ => h⟩

/-! Constructional transfer and displacement. The inherited set is
computed from the first pass. In particular, testing for cha in that
set protects obligatory yat from the leather prescription. -/

def transfer (x : Input) (p : Prior) : List EarlyAffix :=
  p.menu.filter fun a =>
    let q := ask x a p
    introduce benefit q || introduce material q || introduce potential q

theorem transfer_iff (x : Input) (p : Prior) (a : EarlyAffix) :
    a ∈ transfer x p ↔ Scope x ∧ Carries p a := by
  simp only [transfer,List.mem_filter,carries_iff,Bool.or_eq_true,exactBenefit.iff_spec,
    exactProduct.iff_spec,exactFitness.iff_spec,Allowed,hit_iff,product_iff,apt_iff,or_assoc]
  change Carries p a ∧ ((Hita x ∧ Carries p a) ∨ (Matter x ∧ Carries p a) ∨
    (Apt x ∧ Carries p a)) ↔ Scope x ∧ Carries p a
  constructor
  · rintro ⟨c,⟨u,_⟩ | ⟨v,_⟩ | ⟨w,_⟩⟩
    · exact ⟨.inl u,c⟩
    · exact ⟨.inr (.inl v),c⟩
    · exact ⟨.inr (.inr w),c⟩
  · rintro ⟨u | v | w,c⟩
    · exact ⟨c,.inl ⟨u,c⟩⟩
    · exact ⟨c,.inr (.inl ⟨v,c⟩)⟩
    · exact ⟨c,.inr (.inr ⟨w,c⟩)⟩

def specific (x : Input) (a : EarlyAffix) :=
  let q := ask x a
  earlyGrant benefit Early.bodyPart .yat q ||
  earlyGrant benefit (fun z => khalaList.contains z.base) .yat q ||
  earlyGrant benefit (fun z => ["aja","avi"].contains z.base) .thyan q ||
  earlyGrant benefit selfWords .kha q || pairRun q ||
  earlyGrant benefit (fun z => ["māṇava","caraka"].contains z.base) .khanj q ||
  earlyGrant material (fun z => ["chadis","upadhi","bali"].contains z.base) .dhanj q ||
  earlyGrant material (fun z => ["ṛṣabha","upānah"].contains z.base) .nya q ||
  earlyGrant potential (fun z => z.base == "parikhā") .dhanj q

def Part (x : Input) :=
  x.key = "danta" ∨ x.key = "kaṇṭha" ∨ x.key = "oṣṭha" ∨
  (x.key = "nābhi" ∧ x.bodilyNavel = true)

def Personal (x : Input) :=
  x.key = "ātman" ∨ (x.key = "viśvajana" ∧ x.karmadharaya = true) ∨
  (x.key = "bhoga" ∧ x.bodyCompound = true)

def Specific (x : Input) (a : EarlyAffix) :=
  (Hita x ∧ Part x ∧ a = .yat) ∨
  (Hita x ∧ Khala x.key ∧ a = .yat) ∨
  (Hita x ∧ (x.key = "aja" ∨ x.key = "avi") ∧ a = .thyan) ∨
  (Hita x ∧ Personal x ∧ a = .kha) ∨
  (Hita x ∧ ((x.key = "sarva" ∧ a = .na) ∨ (x.key = "puruṣa" ∧ a = .dhanj))) ∨
  (Hita x ∧ (x.key = "māṇava" ∨ x.key = "caraka") ∧ a = .khanj) ∨
  (Matter x ∧ (x.key = "chadis" ∨ x.key = "upadhi" ∨ x.key = "bali") ∧ a = .dhanj) ∨
  (Matter x ∧ (x.key = "ṛṣabha" ∨ x.key = "upānah") ∧ a = .nya) ∨
  (Apt x ∧ x.key = "parikhā" ∧ a = .dhanj)

theorem specific_iff (x : Input) (a : EarlyAffix) :
    specific x a = true ↔ Specific x a := by
  simp only [specific,Bool.or_eq_true,exactPart.iff_spec,exactKhala.iff_spec,
    exactFlock.iff_spec,exactBody.iff_spec,exactPair.iff_spec,exactStudent.iff_spec,
    exactRoof.iff_spec,exactShoes.iff_spec,exactMoat.iff_spec,hit_iff,product_iff,apt_iff]
  simp [ask,anatomical,SelfWords,Part,Personal,Specific,or_assoc]

/-- A lexical index shortens the candidate search to one probe. Its
answer still needs a grant in the appropriate construction. -/
def probe (w : String) : EarlyAffix :=
  if w ∈ ["aja","avi"] then .thyan
  else if w ∈ ["ātman","viśvajana","bhoga"] then .kha
  else if w = "sarva" then .na
  else if w ∈ ["puruṣa","chadis","upadhi","bali","parikhā"] then .dhanj
  else if w ∈ ["māṇava","caraka"] then .khanj
  else if w ∈ ["ṛṣabha","upānah"] then .nya
  else .yat

theorem probe_complete {x : Input} {a : EarlyAffix} (h : Specific x a) :
    probe x.key = a := by
  rcases h with ⟨_,h,rfl⟩ | ⟨_,h,rfl⟩ | ⟨_,h,rfl⟩ | ⟨_,h,rfl⟩ |
    ⟨_,⟨h,rfl⟩ | ⟨h,rfl⟩⟩ | ⟨_,h,rfl⟩ | ⟨_,h,rfl⟩ | ⟨_,h,rfl⟩ | ⟨_,h,rfl⟩
  · rcases h with h | h | h | ⟨h,_⟩ <;> rw [h] <;> decide
  · rcases h with h | h | h | h | h | h | h <;> rw [h] <;> decide
  · rcases h with h | h <;> rw [h] <;> decide
  · rcases h with h | ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> decide
  · rw [h]; decide
  · rw [h]; decide
  · rcases h with h | h <;> rw [h] <;> decide
  · rcases h with h | h | h <;> rw [h] <;> decide
  · rcases h with h | h <;> rw [h] <;> decide
  · rw [h]; decide

private theorem probe_iff (x : Input) :
    specific x (probe x.key) = true ↔ ∃ a, Specific x a := by
  rw [specific_iff]
  exact ⟨fun h => ⟨_,h⟩,fun ⟨a,h⟩ => (probe_complete h).symm ▸ h⟩

def leather (x : Input) :=
  earlyGrant material (fun q => q.meaning == .product .leather true) .anj (ask x .anj)

private theorem leather_iff (x : Input) : leather x = true ↔ Hide x := by
  rw [leather,exactLeather.iff_spec]
  change (x.source = .dat ∧ interpretation x = .product .leather true ∧
    EarlyAffix.anj = .anj) ↔ Hide x
  simp only [and_true,hide_iff]

def select (x : Input) (p : Prior) :=
  let as := transfer x p
  if as.contains .cha then
    if specific x (probe x.key) then [probe x.key]
    else if leather x then [.anj] else as
  else as

def Wins (x : Input) (p : Prior) (a : EarlyAffix) :=
  (p ≠ .yat ∧ (Specific x a ∨ ((¬∃ b, Specific x b) ∧ Hide x ∧ a = .anj))) ∨
  ((p = .yat ∨ ((¬∃ b, Specific x b) ∧ ¬Hide x)) ∧ Carries p a)

private theorem cha_iff (x : Input) (p : Prior) :
    (transfer x p).contains .cha = true ↔ Scope x ∧ p ≠ .yat := by
  simp [transfer_iff,Carries]

theorem select_iff (x : Input) (p : Prior) (a : EarlyAffix) :
    a ∈ select x p ↔ Scope x ∧ Wins x p a := by
  unfold select
  dsimp only
  split
  · rename_i gate
    obtain ⟨g,m⟩ := (cha_iff x p).mp gate
    split
    · rename_i yes
      have e := (probe_iff x).mp yes
      have sync : a = probe x.key ↔ Specific x a := by
        constructor
        · rintro rfl
          exact (specific_iff _ _).mp yes
        · exact fun h => (probe_complete h).symm
      simp [g,m,e,Wins,sync]
    · rename_i no
      have e := mt (probe_iff x).mpr no
      have na : ¬ Specific x a := fun ha => e ⟨a,ha⟩
      split
      · rename_i pos
        simp [g,m,e,na,(leather_iff x).mp pos,Wins]
      · rename_i neg
        simp [g,m,e,na,mt (leather_iff x).mpr neg,Wins,transfer_iff]
  · rename_i closed
    by_cases g : Scope x
    · have m : p = .yat := by
        exact Classical.byContradiction fun n => closed ((cha_iff x p).mpr ⟨g,n⟩)
      simp [g,m,Wins,transfer_iff]
    · simp [g,transfer_iff]

/-- The availability argument for the second pass is independent of
having guessed the correct prior. Every prior contains at least one
transferable option, and each displacement supplies a replacement. -/
theorem selected (x : Input) (p : Prior) (h : Scope x) : ∃ a, a ∈ select x p := by
  have nonempty : ∃ a, a ∈ transfer x p := by
    simp only [transfer_iff,h,true_and,← carries_iff]
    cases p <;> simp [Prior.menu]
  unfold select
  dsimp only
  split
  · split
    · exact ⟨_,List.mem_singleton_self _⟩
    split
    · exact ⟨_,List.mem_singleton_self _⟩
    exact nonempty
  exact nonempty

def spelling (x : Input) (p : Prior) :=
  if p = .yat ∧ forms x ≠ [] then forms x else [raw x]

def Spelled (x : Input) (p : Prior) (z : FormKey) :=
  (p = .yat ∧ Adjusted x z) ∨ ((p ≠ .yat ∨ ¬∃ f, Adjusted x f) ∧ z = raw x)

theorem spelling_iff (x : Input) (p : Prior) (z : FormKey) (g : Scope x) :
    z ∈ spelling x p ↔ Spelled x p z := by
  unfold spelling
  split
  · rename_i ok
    obtain ⟨rfl,h⟩ := ok
    have n := mt (empty_iff x g).mpr h
    simp only [Spelled,forms_iff x g,n,ne_eq,not_true_eq_false,false_or,
      false_and,true_and,or_false]
  · rename_i no
    by_cases m : p = .yat
    · have h : forms x = [] := Classical.byContradiction fun r => no ⟨m,r⟩
      have n := (empty_iff x g).mp h
      have k : ¬Adjusted x z := fun u => n ⟨_,u⟩
      simp [Spelled,k,n]
    · simp [Spelled,m]

theorem spelling_exists (x : Input) (p : Prior) : ∃ z, z ∈ spelling x p := by
  unfold spelling
  split
  · rename_i ok
    exact List.exists_mem_of_ne_nil _ ok.2
  exact ⟨_,List.mem_singleton_self _⟩

def emit (x : Input) (p : Prior) : List (EarlyAffix × Result) :=
  (select x p).flatMap fun a => (spelling x p).map fun z => (a,(z,a))

theorem emit_iff (x : Input) (p : Prior) (a : EarlyAffix) (o : Result) :
    (a,o) ∈ emit x p ↔ Scope x ∧ Wins x p a ∧ Spelled x p o.1 ∧ o.2 = a := by
  rcases o with ⟨z,b⟩
  simp only [emit,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,s,_,r,ha,hz,hb⟩
    subst_vars
    obtain ⟨u,v⟩ := (select_iff _ _ _).mp s
    exact ⟨u,v,(spelling_iff _ _ _ u).mp r,rfl⟩
  · rintro ⟨u,v,r,e⟩
    subst b
    exact ⟨a,(select_iff _ _ _).mpr ⟨u,v⟩,z,(spelling_iff _ _ _ u).mpr r,rfl,rfl,rfl⟩

def resolve : Pass Pending EarlyAffix Result where
  accepts i := Scope i.1
  allows i a o := Scope i.1 ∧ Wins i.1 i.2 a ∧ Spelled i.1 i.2 o.1 ∧ o.2 = a
  run i := emit i.1 i.2
  checked i a o := emit_iff i.1 i.2 a o
  progress := by
    rintro ⟨x,p⟩
    constructor
    · intro h
      obtain ⟨a,ha⟩ := selected x p h
      obtain ⟨z,hz⟩ := spelling_exists x p
      exact ⟨a,(z,a),h,((select_iff x p a).mp ha).2,(spelling_iff x p z h).mp hz,rfl⟩
    · exact fun ⟨_,_,h,_,_,_⟩ => h

theorem safe : headings.Feeds resolve := by
  rintro x p t ⟨h,_,rfl⟩
  exact h.2.2

def derive := headings.chain resolve safe

def Derives (x : Input) (o : Result) :=
  Eligible x ∧ ∃ p, Plan x p ∧ Wins x p o.2 ∧ Spelled x p o.1

-- connects: Panini.Certified.SecondaryQualities | Panini.Certified.Exchange | trace_iff | Reconstruct the inherited affix set and its transfer or displacement on the same interpreted lexical unit.
theorem trace_iff (x : Input) (p : Prior) (t : Pending) (a : EarlyAffix) (o : Result) :
    ((p,t,a),o) ∈ derive.run x ↔
      Eligible x ∧ Plan x p ∧ t = (x,p) ∧ Wins x p a ∧ Spelled x p o.1 ∧ o.2 = a := by
  rw [derive.checked]
  change (headings.allows x p t ∧ resolve.allows t a o) ↔ _
  constructor
  · rintro ⟨⟨u,v,rfl⟩,_,w,z,e⟩
    exact ⟨u,v,rfl,w,z,e⟩
  · rintro ⟨u,v,rfl,w,z,e⟩
    exact ⟨⟨u,v,rfl⟩,u.2.2,w,z,e⟩

-- connects: Panini.Certified.SecondaryQualities | Panini.Certified.Exchange | complete | Recover each and only each adjusted base, special accent flag and surviving affix from lexical and constructional evidence.
theorem complete (x : Input) (o : Result) :
    o ∈ derive.outputs x ↔ Derives x o := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨p,t,a⟩,h⟩
    obtain ⟨u,v,_,w,z,e⟩ := (trace_iff x p t a o).mp ((derive.checked _ _ _).mpr h)
    exact ⟨u,p,v,e.symm ▸ w,z⟩
  · rintro ⟨u,p,v,w,z⟩
    exact ⟨(p,(x,p),o.2),(derive.checked _ _ _).mp
      ((trace_iff _ _ _ _ _).mpr ⟨u,v,rfl,w,z,rfl⟩)⟩

theorem productive (x : Input) : derive.outputs x ≠ [] ↔ Eligible x := by
  simp only [Pass.outputs,ne_eq,List.map_eq_nil_iff]
  exact (derive.productive x).symm

theorem continuation (x : Input) (p : Prior) (t : Pending) (h : (p,t) ∈ headings.run x) :
    ∃ a o, ((p,t,a),o) ∈ derive.run x :=
  headings.continues resolve safe h

/-! All loops scan input lists or fixed lexical lists. The two passes
are acyclic. Only mandatory yat can branch on the adjusted base, and
its suffix list has at most one member. Thus the two kinds of branching
never multiply. -/

private theorem emit_count (x : Input) (p : Prior) :
    (emit x p).length = (select x p).length * (spelling x p).length := by
  unfold emit
  induction select x p with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

private theorem emit_bound (x : Input) (p : Prior) : (emit x p).length ≤ 2 := by
  have short : (select x p).length ≤ p.menu.length := by
    have one : 1 ≤ p.menu.length := by cases p <;> decide
    have smaller : (transfer x p).length ≤ p.menu.length := List.length_filter_le _ _
    unfold select
    dsimp only
    split
    · split
      · exact one
      split
      · exact one
      exact smaller
    exact smaller
  rw [emit_count]
  apply Nat.le_trans (Nat.mul_le_mul_right _ short)
  unfold spelling
  split
  · rename_i h
    rw [h.1]
    change 1 * (forms x).length ≤ 2
    rw [Nat.one_mul]
    refine Nat.le_trans (List.length_filter_le _ (pool x)) ?_
    unfold pool
    split
    · decide
    split
    · decide
    split <;> simp
  · cases p <;> simp [Prior.menu]

theorem bound (x : Input) : (derive.outputs x).length ≤ 2 := by
  rw [derive,Pass.outputs_chain]
  simp only [Pass.outputs,headings]
  split
  · simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_map]
    change ((emit x (inherited x)).map Prod.snd).length ≤ 2
    rw [List.length_map]
    exact emit_bound x _
  · simp

def Has (x : Input) (a : EarlyAffix) := ∃ z, (z,a) ∈ derive.outputs x

theorem has_iff (x : Input) (a : EarlyAffix) :
    Has x a ↔ Eligible x ∧ ∃ p, Plan x p ∧ Wins x p a := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨g,p,v,w,_⟩ := (complete x (z,a)).mp h
    exact ⟨g,p,v,w⟩
  · rintro ⟨g,p,v,w⟩
    obtain ⟨z,s⟩ := spelling_exists x p
    exact ⟨z,(complete _ _).mpr ⟨g,p,v,w,(spelling_iff _ _ _ g.2.2).mp s⟩⟩

private theorem fixed_plan {x : Input} {p : Prior} (h : Plan x p) :
    p = .yat ↔ Fixed x := by
  rcases h with ⟨f,rfl⟩ | ⟨f,⟨_,rfl⟩ | ⟨_,rfl⟩⟩ <;> simp [f]

/-- The default survives both alone and in the optional pair. The
absence of a competing affix at the construction level is insufficient
if lexical yat was already mandatory. -/
-- connects: Panini.Certified.SecondaryQualities | Panini.Certified.Exchange | cha_survives | Exact exclusion criterion for the original cha after both the inherited and construction-specific decisions.
theorem cha_survives (x : Input) :
    Has x .cha ↔ Eligible x ∧ ¬Fixed x ∧ (¬∃ b, Specific x b) ∧ ¬Hide x := by
  have impossible : ¬ Specific x .cha := by simp [Specific]
  rw [has_iff]
  constructor
  · rintro ⟨g,p,v,w⟩
    simp [Wins,impossible,Carries,-not_exists] at w
    obtain ⟨u,n⟩ := w
    exact ⟨g,mt (fixed_plan v).mpr n,u.resolve_left n⟩
  · rintro ⟨g,f,n,l⟩
    have v := (plan_iff x g.2.2 _).mp rfl
    exact ⟨g,_,v,.inr ⟨.inr ⟨n,l⟩,.inl ⟨rfl,mt (fixed_plan v).mp f⟩⟩⟩

-- connects: Panini.Certified.SecondaryQualities | Panini.Certified.Exchange | leather_survives | A leather grant needs both lexical freedom and absence of a stronger constructional exception to survive.
theorem leather_survives (x : Input) :
    Has x .anj ↔ Eligible x ∧ ¬Fixed x ∧ (¬∃ b, Specific x b) ∧ Hide x := by
  have impossible : ¬ Specific x .anj := by simp [Specific]
  rw [has_iff]
  constructor
  · rintro ⟨g,p,v,w⟩
    simp [Wins,impossible,Carries,-not_exists] at w
    exact ⟨g,mt (fixed_plan v).mpr w.1,w.2⟩
  · rintro ⟨g,f,n,l⟩
    have v := (plan_iff x g.2.2 _).mp rfl
    exact ⟨g,_,v,.inl ⟨mt (fixed_plan v).mp f,.inr ⟨n,l,rfl⟩⟩⟩

def productUse (w rawMaterial : String) (goals : List String) (c : Vibhakti := .dat) :
    Input := {key := w,source := c,sense := .product rawMaterial goals}

-- connects: Panini.Batch.B095 | Panini.Certified.Exchange | leather_products | Quantify over arbitrary purpose observations and candidate products. Earlier yat, ñya and ḍhañ each exclude a different lexical case from the leather grant.
theorem leather_products (w : String) (goals : List String) (c : Vibhakti) :
    Has (productUse w "carman" goals c) .anj ↔
      c = .dat ∧ w = "varatrā" ∧ Purpose w goals := by
  rw [leather_survives]
  constructor
  · rintro ⟨_,f,n,h⟩
    change c = .dat ∧ ("carman",w) ∈ transformations ∧ _ ∧ Purpose w goals at h
    obtain ⟨rfl,t,_,u⟩ := h
    have keys : w = "chadis" ∨ w = "upānah" ∨ w = "varatrā" ∨ w = "sanaṅgu" := by
      simpa [transformations,B095.changes] using t
    rcases keys with rfl | rfl | rfl | rfl
    · have m : Matter (productUse "chadis" "carman" goals) := ⟨rfl,t,u⟩
      exact False.elim (n ⟨.dhanj,by simp [Specific,productUse]; exact m⟩)
    · have m : Matter (productUse "upānah" "carman" goals) := ⟨rfl,t,u⟩
      exact False.elim (n ⟨.nya,by simp [Specific,productUse]; exact m⟩)
    · exact ⟨rfl,rfl,u⟩
    · have r : Rounded "sanaṅgu" := (finalU_iff _).mp (by decide)
      exact False.elim (f (.inl ⟨("sanaṅgu",false),.inl ⟨.inl r,rfl,rfl⟩⟩))
  · rintro ⟨rfl,rfl,u⟩
    have t : ("carman","varatrā") ∈ transformations := by decide
    have m : Matter (productUse "varatrā" "carman" goals) := ⟨rfl,t,u⟩
    have r : ¬ Rounded "varatrā" := mt (finalU_iff _).mpr (by decide)
    refine ⟨⟨by simp [productUse],by simp [productUse],.inr (.inl m)⟩,?_,?_,⟨rfl,t,rfl,u⟩⟩
    · simp [Fixed,Adjusted,BaseForms,productUse,r,Plain]
    · simp [Specific,Hita,Apt,productUse]

/-! Executed controls include the competing local leather grant itself,
the same affix with two different adjustments, and a misplaced reading. -/

def forBenefit (w : String) : Input := {key := w,source := .dat,sense := .benefit}

theorem competing_leather :
    leather (productUse "chadis" "carman" ["chadis"]) = true ∧
    derive.outputs (productUse "chadis" "carman" ["chadis"]) = [(("chadis",false),.dhanj)] ∧
    leather (productUse "sanaṅgu" "carman" ["sanaṅgu"]) = true ∧
    derive.outputs (productUse "sanaṅgu" "carman" ["sanaṅgu"]) = [(("sanaṅgu",false),.yat)] ∧
    leather (productUse "upānah" "carman" ["upānah"]) = true ∧
    derive.outputs (productUse "upānah" "carman" ["upānah"]) = [(("upānah",false),.nya)] ∧
    derive.outputs (productUse "varatrā" "carman" ["varatrā","varatrā"]) =
      [(("varatrā",false),.anj)] ∧
    derive.outputs (productUse "varatrā" "carman" ["varatrā","upānah"]) = [] := by
  decide

theorem offerings :
    derive.outputs (productUse "caru" "taṇḍula" ["caru"]) = [(("caru",false),.yat)] ∧
    derive.outputs (productUse "āmikṣā" "dadhi" ["āmikṣā"]) =
      [(("āmikṣā",false),.yat),(("āmikṣā",false),.cha)] ∧
    derive.outputs (productUse "bali" "taṇḍula" ["bali"]) = [(("bali",false),.dhanj)] ∧
    derive.outputs (productUse "udaka" "kūpa" ["udaka"]) = [] ∧
    derive.outputs (productUse "asi" "kośī" ["asi"]) = [] := by
  decide

theorem nominal_contrasts :
    derive.outputs (forBenefit "vatsa") = [(("vatsa",false),.cha)] ∧
    derive.outputs (forBenefit "apūpa") = [(("apūpa",false),.yat),(("apūpa",false),.cha)] ∧
    derive.outputs (forBenefit "nābhi") = [(("nabha",false),.yat)] ∧
    derive.outputs {forBenefit "nābhi" with bodilyNavel := true} = [(("nābhi",false),.yat)] ∧
    derive.outputs (forBenefit "śvan") = [(("śun",false),.yat),(("śūn",true),.yat)] ∧
    derive.outputs (forBenefit "vṛṣan") = [] ∧
    derive.outputs (forBenefit "vṛṣa") = [(("vṛṣa",false),.yat)] := by
  decide

theorem naming_and_analysis :
    derive.outputs (productUse "kambala" "ūrṇā" ["kambala"]) = [(("kambala",false),.cha)] ∧
    derive.outputs {productUse "kambala" "ūrṇā" ["kambala"] with naming := true} =
      [(("kambala",false),.yat)] ∧
    derive.outputs {forBenefit "viśvajana" with karmadharaya := true} =
      [(("viśvajana",false),.kha)] ∧
    derive.outputs (forBenefit "viśvajana") = [(("viśvajana",false),.cha)] ∧
    derive.outputs {forBenefit "aja" with source := .gen} = [] ∧
    derive.outputs (forBenefit "aja") = [(("aja",false),.thyan)] := by
  decide

def possible (w : String) (t : Vibhakti) (r : B096.Reading := .possibleByFitness) : Input :=
  {key := w,source := .nom,sense := .possibility t r}

theorem fitness :
    derive.outputs (possible "prākāra" .gen) = [(("prākāra",false),.cha)] ∧
    derive.outputs (possible "parikhā" .gen) = [(("parikhā",false),.dhanj)] ∧
    derive.outputs (possible "parikhā" .loc) = [(("parikhā",false),.dhanj)] ∧
    derive.outputs (possible "parikhā" .dat) = [] ∧
    derive.outputs (possible "parikhā" .gen .prospectiveAcquisition) = [] ∧
    derive.outputs (possible "prākāra" .loc .materialPurpose) = [] := by
  decide

end Panini.Whole.BenefitName
