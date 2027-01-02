import Panini.Whole.DeclLexicon
import Panini.Whole.FordCatalog

/-!
# Independent lexical origins for a recovered list of nouns

Use the full inventory of FordCatalog. Each mention may have its own
underlying input and evidence, even if the same headword occurs again.
Only route and site distinguish origins. The site records a lexical
instrument or locus, independently of the role in the utterance.

As in FordScene.place, pass every spelling to the ordinary masculine
paradigm by convention. DeclLexicon restores any initial a lost on the
left and the thematic a. This is a test of the recovered headwords.
It imposes no discourse constraints or common pool of evidence.
-/

namespace Panini.Whole.DeclOrigins

open Nouns (Entry)
open DeclLexicon (Book entries)
open FordCatalog (Origin OriginOf)

def noun (s : String) : Entry := .ordinary s .masc

def book (b : Bool) : Book :=
  (Unknown.unique ((FordCatalog.rows b).map Prod.fst)).map noun

theorem vocabulary (b : Bool) : book b = FordCatalog.catalog.map noun := by
  cases b <;> decide

theorem unchanged : book true = book false := (vocabulary true).trans (vocabulary false).symm

theorem inventory (b : Bool) : (book b).length = 28 ∧ (book b).Nodup := by
  rw [vocabulary,List.length_map]
  refine ⟨FordCatalog.inventory.2.1,List.pairwise_map.mpr ?_⟩
  exact List.Pairwise.imp (fun h e => h (Entry.ordinary.inj e).1) FordCatalog.inventory.2.2

def Licensed (b : Bool) (e : Entry) :=
  ∃ s x r, e = noun s ∧ FordCatalog.Grant b x s r

def Admits (b : Bool) (xs : Book) := ∀ e ∈ xs, Licensed b e

theorem member (b : Bool) (e : Entry) : e ∈ book b ↔ Licensed b e := by
  rw [vocabulary,List.mem_map]
  simp only [FordCatalog.image_iff b,FordCatalog.licenses_iff]
  exact ⟨fun ⟨s,⟨x,r,h⟩,eq⟩ => ⟨s,x,r,eq.symm,h⟩,
    fun ⟨s,x,r,eq,h⟩ => ⟨s,⟨x,r,h⟩,eq.symm⟩⟩

theorem supported (b : Bool) (xs : Book) : xs ⊆ book b ↔ Admits b xs :=
  ⟨fun h e he => (member b e).mp (h he),fun h _ he => (member b _).mpr (h _ he)⟩

theorem invariant (xs : Book) : Admits true xs ↔ Admits false xs := by
  rw [← supported,← supported,unchanged]

-- connects: Panini.Whole.DeclLexicon | Panini.Whole.FordCatalog | allows | Each restored headword must have a lexical grant while the event roles must meet the independent participant plan.
theorem allows (b : Bool) (p : DeclLexicon.Plan) (zs : List DeclChunk.Tag) :
    DeclState.allows (DeclLexicon.machine (book b) p) DeclLexicon.start true zs = true ↔
      Admits b (entries true zs) ∧ DeclLexicon.Fits p (zs.map DeclChunk.Tag.role) := by
  rw [DeclLexicon.allows,supported]

/-! ## Sequences with one origin per mention -/

def Offered (b : Bool) (e : Entry) (o : Origin) :=
  ∃ s, e = noun s ∧ OriginOf b s o

def choices (b : Bool) (e : Entry) : List Origin :=
  if e = noun e.stem then FordCatalog.origins b e.stem else []

theorem choices_iff (b : Bool) (e : Entry) (o : Origin) :
    o ∈ choices b e ↔ Offered b e o := by
  rw [choices,List.mem_ite_nil_right,FordCatalog.origins_iff]
  exact ⟨fun h => ⟨_,h⟩,by rintro ⟨s,rfl,h⟩; exact ⟨rfl,h⟩⟩

theorem licensed_iff (b : Bool) (e : Entry) :
    Licensed b e ↔ ∃ o, Offered b e o := by
  constructor
  · rintro ⟨s,x,r,h,g⟩
    exact ⟨(r,x.tool.f.site),s,h,x,rfl,g⟩
  · rintro ⟨o,s,h,x,_,g⟩
    exact ⟨s,x,o.1,h,g⟩

theorem choices_nodup (b : Bool) (e : Entry) : (choices b e).Nodup := by
  rw [choices]
  split
  · rw [FordCatalog.origins]
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ ((FordCatalog.counts b).1.filter _)
    intro x y hx hy ne eq
    have l := beq_iff_eq.mp (List.mem_filter.mp hx).2
    have r := beq_iff_eq.mp (List.mem_filter.mp hy).2
    exact ne (Prod.ext (l.trans r.symm) eq)
  · exact .nil

def Traces (b : Bool) : Book → List Origin → Prop
  | [],[] => True
  | e :: es,o :: os => Offered b e o ∧ Traces b es os
  | _,_ => False

def assignments (b : Bool) : Book → List (List Origin)
  | [] => [[]]
  | e :: es =>
    let rest := assignments b es
    (choices b e).flatMap fun o => rest.map (o :: ·)

theorem exact (b : Bool) (xs : Book) (os : List Origin) :
    os ∈ assignments b xs ↔ Traces b xs os := by
  induction xs generalizing os with
  | nil => cases os <;> simp [assignments,Traces]
  | cons e es ih =>
    cases os <;> simp [assignments,Traces,List.mem_flatMap,List.mem_map,choices_iff,ih]

theorem possible (b : Bool) (xs : Book) :
    (∃ os, Traces b xs os) ↔ Admits b xs := by
  induction xs with
  | nil => exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),fun _ => ⟨[],trivial⟩⟩
  | cons e es ih =>
    rw [show Admits b (e :: es) ↔ Licensed b e ∧ Admits b es by
      simp [Admits],licensed_iff,← ih]
    constructor
    · rintro ⟨_|⟨o,os⟩,h⟩
      · contradiction
      exact ⟨⟨o,h.1⟩,⟨os,h.2⟩⟩
    · rintro ⟨⟨o,p⟩,⟨os,t⟩⟩
      exact ⟨o :: os,p,t⟩

theorem nodup (b : Bool) (xs : Book) : (assignments b xs).Nodup := by
  induction xs with
  | nil => simp [assignments]
  | cons e es ih =>
    rw [assignments]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro _ _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h eq => h (List.cons.inj eq).2) ih
    · refine List.Pairwise.imp ?_ (choices_nodup b e)
      intro x y ne u hu v hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      exact fun eq => ne (List.cons.inj eq).1

/-- Count without building the cartesian product. -/
def weight (b : Bool) : Book → Nat
  | [] => 1
  | e :: es => (choices b e).length * weight b es

theorem factor (b : Bool) (xs : Book) : (assignments b xs).length = weight b xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    rw [assignments,weight,← ih]
    generalize choices b e = os
    induction os with
    | nil => simp
    | cons o os h =>
      rw [List.flatMap_cons,List.length_append,List.length_map,h,List.length_cons,
        Nat.succ_mul,Nat.add_comm]

theorem positive (b : Bool) (xs : Book) : 0 < weight b xs ↔ xs ⊆ book b := by
  simp only [← factor,List.length_pos_iff_exists_mem,exact,possible,supported]

/-! ## The one headword whose multiplicity changes -/

def doubles : Book :=
  ["udaṅka","udañcana","ākhana","ākhāna","ākha","ākhara",
    "ākhanika","ākhanikavaka","avastāra"].map noun

def mentions (xs : Book) := xs.count (noun "avatāra")
def others (xs : Book) := xs.countP doubles.contains

theorem sizes (b : Bool) :
    ∀ e ∈ book b, (choices b e).length =
      (if e = noun "avatāra" then (if b then 3 else 2)
       else if e ∈ doubles then 2 else 1) := by
  cases b <;> decide

theorem multiplicity (b : Bool) (xs : Book) (h : xs ⊆ book b) :
    (assignments b xs).length = (if b then 3 else 2) ^ mentions xs * 2 ^ others xs := by
  rw [factor]
  induction xs with
  | nil => simp [weight,mentions,others]
  | cons e es ih =>
    obtain ⟨m,t⟩ := List.cons_subset.mp h
    rw [weight,sizes b e m,ih t]
    simp only [mentions,others,List.count_cons,List.countP_cons,beq_iff_eq,
      List.contains_iff_mem]
    by_cases a : e = noun "avatāra"
    · have k : e ∉ doubles := a.symm ▸ (by decide : noun "avatāra" ∉ doubles)
      simp only [a ▸ k,a,if_true,if_false,Nat.add_zero,Nat.pow_succ]
      ac_rfl
    · by_cases d : e ∈ doubles
      · simp only [a,d,if_true,if_false,Nat.add_zero,Nat.pow_succ]
        ac_rfl
      · simp [a,d]

theorem more (xs : Book) (h : xs ⊆ book false) :
    (assignments false xs).length < (assignments true xs).length ↔
      noun "avatāra" ∈ xs := by
  rw [multiplicity false xs h,multiplicity true xs (by rw [unchanged]; exact h),
    ← List.count_pos_iff,← mentions]
  constructor
  · intro lt
    by_cases e : mentions xs = 0
    · simp [e] at lt
    · exact Nat.pos_of_ne_zero e
  · intro pos
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt pos))
      (Nat.two_pow_pos _)

/-- The policy used to filter the reading need not be the one used to
count its lexical origins. Keep all k occurrences independent. -/
theorem recovered {p : DeclLexicon.Plan} {zs : List DeclChunk.Tag} {b : Bool}
    (h : DeclState.allows (DeclLexicon.machine (book b) p) DeclLexicon.start true zs = true)
    (k : Nat) (hk : mentions (entries true zs) = k) (policy : Bool) :
    (assignments policy (entries true zs)).length =
      (if policy then 3 else 2) ^ k * 2 ^ others (entries true zs) := by
  have m := ((DeclLexicon.allows ..).mp h).1
  rw [vocabulary] at m
  rw [multiplicity policy _ (by rw [vocabulary]; exact m),hk]

/-! ## Attainment on readings with arbitrarily many restored mentions

The free plan allows the repetitions. These are formal scanner examples
without a claim of discourse plausibility.
-/

private theorem tail (k : Nat) :
    ∃ u zs, zs ∈ DeclListen.blocks .sg false u ∧
      entries false zs = List.replicate k (noun "avatāra") := by
  induction k with
  | zero => exact ⟨"",[],(DeclListen.empty ..).mpr rfl,rfl⟩
  | succ k ih =>
    obtain ⟨u,zs,m,e⟩ := ih
    refine ⟨"vatārama" ++ u,⟨"vatār",.masc,.object,.sg⟩ :: zs,
      (DeclListen.cons ..).mpr ⟨"vatārama",u,rfl,by decide +kernel,m⟩,?_⟩
    rw [entries,e,List.replicate_succ]
    rfl

theorem repeated (k : Nat) :
    ∃ u zs, zs ∈ DeclListen.blocks .sg true u ∧
      entries true zs = List.replicate (k+1) (noun "avatāra") ∧
      ∀ b, (assignments b (entries true zs)).length = (if b then 3 else 2) ^ (k+1) := by
  obtain ⟨u,zs,m,e⟩ := tail k
  have r : entries true (⟨"avatār",.masc,.agent,.sg⟩ :: zs) =
      List.replicate (k+1) (noun "avatāra") := by
    rw [entries,e,List.replicate_succ]
    rfl
  refine ⟨"avatāro" ++ u,⟨"avatār",.masc,.agent,.sg⟩ :: zs,
    (DeclListen.cons ..).mpr ⟨"avatāro",u,rfl,by decide +kernel,m⟩,r,?_⟩
  intro b
  have h : List.replicate (k+1) (noun "avatāra") ⊆ book b := by
    intro x hx
    rw [List.eq_of_mem_replicate hx,vocabulary]
    decide
  have outside : noun "avatāra" ∉ doubles := by decide
  rw [r,multiplicity _ _ h]
  simp [mentions,others,List.countP_replicate,outside]

example :
    weight false [noun "avastāra",noun "avatāra",noun "avatāra"] = 8 ∧
    weight true [noun "avastāra",noun "avatāra",noun "avatāra"] = 18 ∧
    weight true [.ordinary "avatāra" .neuter] = 0 ∧
    weight false [noun "deva"] = 0 := by
  decide +kernel

end Panini.Whole.DeclOrigins
