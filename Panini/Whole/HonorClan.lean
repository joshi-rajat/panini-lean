import Panini.Certified.Lineage
import Panini.Whole.Descendant

/-!
# From the relatives and their status to one or two patronymic layers

The analyst supplies a primary citation with its case analysis, the purpose
of the whole, one referent's pedigree relative to that source and the tone
of the utterance. No prior grade or affix history is supplied. As in Lineage,
the roster is complete for the selected line and contains independently
established kin relations, seniority and sapiṇḍa membership. We take male
and feminine reference as complementary here. Distance one gives immediate
descent. An absent line and distance zero give no patronymic.

For a nonfeminine yuvan we first derive the gotra name of that same line.
Only the intervening oral citation is external, as a function of the actual
marked word. The new genitive reuses the same argument slots with that
citation. We carry the first layer and its origin into the next selection.
A prospective onset, when present, is for a 4.3.120 formation as in
Descendant's examples. No pending external luk. We inherit precisely the
lexical competition of Descendant with no supplied open-class entries.
The output stops at marked affixes with the possible young-layer loss,
before phonology, feminine suffixes and inflection. Territorial grants,
other lexical exceptions, supplementary forms of Manu and subsequent
affix assignment are outside this fragment.

Kāśikā on 4.1.90–95, 101 and 161–167, especially the separation of the
class sense of Manu from descent and the Dākṣi examples for optionality
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
The readings of elder brother and twofold seniority follow Lineage
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.164.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.165.htm
-/

namespace Panini.Whole.HonorClan
open Certified
open Certified.FamilyNames
open Certified.Lineage (Pedigree Tone Later Forebear Brother SeniorKin)
open Descendant (Form Word Run)

structure Request where
  frame : Frame
  purpose : Lineage.Reading := .descendant
  kin : Pedigree
  tone : Tone := .plain
  clan : Clan := .other
  cite : Word → String
  onset : Option Sound := none

/-! An extensional criterion on the roster. Mandatory youth blocks gotra
even if the collateral option is declined. Blame can restore gotra in that
case. Praise can supply youth when neither kind of senior is present. -/

def Mandatory (p : Pedigree) :=
  Later p 3 ∧ (Forebear p ∨ Brother p)

def Elective (p : Pedigree) :=
  Later p 3 ∧ p.alive = true ∧ SeniorKin p

def Rank (x : Request) : Grade → Prop
  | .general => False
  | .immediate => x.kin.distance = some 1
  | .gotra => Later x.kin 2 ∧ (¬ Mandatory x.kin ∨ x.tone = .blame)
  | .young => Later x.kin 2 ∧ (Mandatory x.kin ∨ Elective x.kin ∨ x.tone = .praise)

def must (p : Pedigree) : Bool :=
  Lineage.exclusive Lineage.lineAlive ⟨p,.young⟩ ||
    Lineage.exclusive Lineage.seniorBrother ⟨p,.young⟩

theorem must_iff (p : Pedigree) : must p = true ↔ Mandatory p := by
  simp [must,Lineage.exactForebear.iff_spec,Lineage.exactSenior.iff_spec,
    Lineage.ExclusiveSpec,Mandatory,and_or_left]

/-- Resolve ordinary priority before testing a change of designation.
Each final rank occurs at most once, even for simultaneous grounds. -/
def grades (x : Request) : List Grade :=
  let p := x.kin
  let third := Lineage.basicAge ⟨p,.gotra⟩
  let compulsory := must p
  let old := third && !compulsory
  let junior := third && (compulsory || Lineage.collateral ⟨p,.young⟩)
  let honor := Lineage.changeGrade .gotra .young .praise ⟨.gotra,x.tone,.young⟩
  let blame := Lineage.changeGrade .young .gotra .blame ⟨.young,x.tone,.gotra⟩
  ([Grade.immediate,.gotra,.young]).filter fun g =>
    match g with
    | .immediate => p.distance == some 1
    | .gotra => old || (junior && blame)
    | .young => junior || (old && honor)
    | .general => false

theorem grade_iff (x : Request) (g : Grade) : g ∈ grades x ↔ Rank x g := by
  have third : Lineage.basicAge ⟨x.kin,.gotra⟩ = true ↔ Later x.kin 2 := by
    simp [Lineage.exactGrandchild.iff_spec]
  have kin : Lineage.collateral ⟨x.kin,.young⟩ = true ↔ Elective x.kin := by
    simp [Lineage.exactSapinda.iff_spec,Lineage.CollateralSpec,Elective]
  have neg : (!must x.kin) = true ↔ ¬ Mandatory x.kin := by
    simp only [← must_iff, Bool.not_eq_true', Bool.eq_false_iff]
  cases g <;> simp only [grades,List.mem_filter,Rank,Bool.or_eq_true,Bool.and_eq_true,
    Lineage.exactHonor.iff_spec,Lineage.exactBlame.iff_spec,third,kin,neg,must_iff] <;>
    by_cases m : Mandatory x.kin <;> by_cases d : Later x.kin 2 <;> simp [m,d]

def FamilyDomain (x : Request) :=
  x.purpose = .descendant ∧ Descent x.frame ∧ (x.kin.distance = some 1 ∨ Later x.kin 2)

def Licensed (x : Request) (g : Grade) :=
  x.purpose = .descendant ∧ Descent x.frame ∧ Rank x g

theorem ranks_exist (x : Request) : FamilyDomain x ↔ ∃ g, Licensed x g := by
  constructor
  · rintro ⟨p,d,h | h⟩
    · exact ⟨.immediate,p,d,h⟩
    · by_cases m : Mandatory x.kin
      · exact ⟨.young,p,d,h,Or.inl m⟩
      · exact ⟨.gotra,p,d,h,Or.inl m⟩
  · rintro ⟨g,p,d,h⟩
    refine ⟨p,d,?_⟩
    cases g with
    | general => exact False.elim h
    | immediate => exact Or.inl h
    | gotra | young => exact Or.inr h.1

abbrev Stage := Request × Grade

def classify : Pass Request Grade Stage where
  accepts := FamilyDomain
  allows x g s := Licensed x g ∧ s = (x,g)
  run x :=
    if x.purpose == .descendant &&
        interpret ⟨x.frame,.authorize x.frame.source x.frame.stem⟩ then
      (grades x).map fun g => (g,(x,g))
    else []
  checked := by
    intro x g s
    split <;> rename_i h <;> simp [exactDescent.iff_spec,meaning] at h
    · simp [grade_iff,Licensed,h.1,h.2,eq_comm (a := s)]
      constructor
      · rintro ⟨_,k,rfl,e⟩
        exact ⟨k,e⟩
      · rintro ⟨k,e⟩
        exact ⟨g,k,rfl,e⟩
    · simp only [List.not_mem_nil,false_iff]
      exact fun k => (h k.1.1) k.1.2.1
  progress := by
    intro x
    simp [ranks_exist]

/-! The first choice is evaluated at the primary source. The young
feminine case reaches Descendant as young feminine, so 4.1.94 applies
there. Only the nonfeminine young case makes a second request. -/

def twice (x : Request) (g : Grade) : Bool := g == .young && x.kin.male

def primary (x : Request) (g : Grade) : Descendant.Request :=
  {family := {toFrame := x.frame, grade := if twice x g then .gotra else g,
              feminine := !x.kin.male, clan := x.clan}}

theorem initial_iff (x : Request) (g : Grade) :
    Eligible (primary x g).family ↔ Descent x.frame := by
  cases g <;> cases h : x.kin.male <;> simp [primary,twice,h,Eligible]

def reading (x : Request) (w : Word) : Descendant.Request :=
  {family := {toFrame := {x.frame with stem := x.cite w}, clan := x.clan},
   meaningRule := 43120, onset := x.onset}

def parent (x : Request) (g : Grade) (a : Form) : Word :=
  (Descendant.record (primary x g) a false).2

def next (x : Request) (g : Grade) (a : Form) : Descendant.Request :=
  Descendant.renew (primary x g) (reading x) (parent x g a)

theorem inherited (x : Request) (g : Grade) (a : Form) (h : twice x g = true) :
    (next x g a).initial = x.frame.stem ∧
    (next x g a).family.history = [⟨.gotra,.known a.2⟩] ∧
    (next x g a).family.stem = x.cite (parent x g a) := by
  simp [next,Descendant.renew,reading,parent,Descendant.record,Descendant.word,
    Descendant.put,primary,h,target]

theorem child_iff (x : Request) (g : Grade) (a : Form) (h : twice x g = true) :
    Eligible (next x g a).family ↔ Descent x.frame := by
  have k := (inherited x g a h).2.1
  have d : Descent (next x g a).family.toFrame ↔ Descent x.frame := Iff.rfl
  have y : (next x g a).family.grade = .young := rfl
  have m : (next x g a).family.feminine = false := rfl
  simp [Eligible,d,k,y,m]

/-- A checked second derivation records the winning mark, stage,
deletion decision and resulting layers. -/
def Second (y : Descendant.Request) (r : Run) : Prop :=
  Descendant.Wins y r.1.1 ∧ r.1.2.1 = Descendant.put y r.1.1 ∧
    Descendant.Permitted r.1.2.1 r.1.2.2 ∧ r.2 = Descendant.word r.1.2.1 r.1.2.2

def Continuation (x : Request) (g : Grade) (a : Form) (c : Option Run) : Prop :=
  if g = .young ∧ x.kin.male = true then
    ∃ r, c = some r ∧ Second (next x g a) r
  else c = none

def continueWith (x : Request) (g : Grade) (a : Form) : List (Option Run) :=
  if twice x g then (Descendant.grammar.run (next x g a)).map some else [none]

theorem continuation_iff (x : Request) (g : Grade) (a : Form) (c : Option Run)
    (d : Descent x.frame) :
    c ∈ continueWith x g a ↔ Continuation x g a c := by
  have t : twice x g = true ↔ g = .young ∧ x.kin.male = true := by simp [twice]
  unfold continueWith Continuation
  by_cases h : twice x g = true
  · rw [if_pos h,if_pos (t.mp h)]
    have e := (child_iff x g a h).mpr d
    have statement (r : Run) : r ∈ Descendant.grammar.run (next x g a) ↔
        Second (next x g a) r := by
      obtain ⟨⟨b,m,l⟩,w⟩ := r
      simp [Descendant.derivation,Second,e]
    simp only [List.mem_map,statement]
    exact exists_congr fun _ => and_comm.trans (and_congr_left fun _ => eq_comm)
  · rw [if_neg h,if_neg (mt t.mpr h),List.mem_singleton]

theorem extend (x : Request) (g : Grade) (a : Form) (d : Descent x.frame) :
    ∃ c, Continuation x g a c := by
  suffices continueWith x g a ≠ [] by
    obtain ⟨c,m⟩ := List.exists_mem_of_ne_nil _ this
    exact ⟨c,(continuation_iff x g a c d).mp m⟩
  unfold continueWith
  split
  · next h => simpa using (Descendant.productive _).mpr ((child_iff x g a h).mpr d)
  · simp

def finish : Pass Stage Form (Option Run) where
  accepts s := Descent s.1.frame
  allows s a c := Descent s.1.frame ∧ Descendant.Wins (primary s.1 s.2) a ∧
    Continuation s.1 s.2 a c
  run s := (Descendant.select (primary s.1 s.2)).flatMap fun a =>
    (continueWith s.1 s.2 a).map fun c => (a,c)
  checked := by
    rintro ⟨x,g⟩ a c
    simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq,Descendant.selected,initial_iff]
    constructor
    · rintro ⟨b,⟨d,w⟩,r,k,rfl,rfl⟩
      exact ⟨d,w,(continuation_iff _ _ _ _ d).mp k⟩
    · rintro ⟨d,w,k⟩
      exact ⟨a,⟨d,w⟩,c,(continuation_iff _ _ _ _ d).mpr k,rfl,rfl⟩
  progress := by
    rintro ⟨x,g⟩
    constructor
    · intro d
      obtain ⟨a,w⟩ := Descendant.progress _ ((initial_iff x g).mpr d)
      obtain ⟨c,h⟩ := extend x g a d
      exact ⟨a,c,d,w,h⟩
    · rintro ⟨_,_,d,_⟩
      exact d

theorem feeds : classify.Feeds finish := by
  rintro x g s ⟨l,rfl⟩
  exact l.2.1

def family := classify.chain finish feeds

/-! The two readings of Manu share the source and the result interface.
The denotation of the whole controls whether there is a lineage at all.
The person record includes the first marked choice even after a second
attachment and possible loss. -/

inductive Result where
  | species (base affix : String)
  | person (grade : Grade) (first : Form) (later : Option Run)

def species (x : Request) : List Lineage.Form :=
  (["yat","añ"].map fun a => (x.frame.stem ++ "ṣ",a)).filter fun f =>
    Lineage.human ⟨x.frame.stem,x.purpose,f⟩

def Human (x : Request) := x.frame.stem = "manu" ∧ x.purpose = .className

theorem species_iff (x : Request) (s a : String) :
    (s,a) ∈ species x ↔ Human x ∧ s = "manuṣ" ∧ (a = "yat" ∨ a = "añ") := by
  rw [species,List.mem_filter,Lineage.exactHuman.iff_spec]
  constructor
  · rintro ⟨_,k,p,h,u⟩
    exact ⟨⟨k,p⟩,h,u⟩
  · rintro ⟨⟨k,p⟩,rfl,h⟩
    refine ⟨?_,k,p,rfl,h⟩
    rw [k]
    rcases h with rfl | rfl <;> decide

def run (x : Request) : List Result :=
  ((species x).map (fun f => .species f.1 f.2)) ++
    ((family.run x).map fun ((g,_,a),c) => .person g a c)

def Derives (x : Request) : Result → Prop
  | .species s a => Human x ∧ s = "manuṣ" ∧ (a = "yat" ∨ a = "añ")
  | .person g a c => Licensed x g ∧ Descendant.Wins (primary x g) a ∧
      Continuation x g a c

-- connects: Panini.Certified.Lineage | Panini.Whole.Descendant | derivation | Resolve the class reading versus the genitive, the roster and speech intent, then recover every winning attachment with the first affix carried into any second derivation.
theorem derivation (x : Request) (r : Result) : r ∈ run x ↔ Derives x r := by
  rw [run,List.mem_append,List.mem_map,List.mem_map]
  cases r with
  | species s a =>
    simp [Derives,Prod.exists,species_iff]
  | person g a c =>
    simp only [Derives,Prod.exists,reduceCtorEq,and_false,exists_false, false_or,
      Result.person.injEq]
    constructor
    · rintro ⟨_,y,t,_,_,_,h,rfl,rfl,rfl⟩
      obtain ⟨⟨l,e⟩,_,w,k⟩ := (family.checked ..).mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨l,w,k⟩
    · rintro ⟨l,w,k⟩
      exact ⟨g,x,g,a.1,a.2,c,(family.checked x (g,(x,g),a) c).mpr
        ⟨⟨l,rfl⟩,l.2.1,w,k⟩,rfl,rfl,rfl⟩

def Domain (x : Request) := Human x ∨ FamilyDomain x

theorem productive (x : Request) : run x ≠ [] ↔ Domain x := by
  have hs : species x ≠ [] ↔ Human x := by
    constructor
    · intro h
      obtain ⟨⟨s,a⟩,m⟩ := List.exists_mem_of_ne_nil _ h
      exact ((species_iff x s a).mp m).1
    · intro h e
      have k := (species_iff x "manuṣ" "yat").mpr ⟨h,rfl,.inl rfl⟩
      simp [e] at k
  have hf : family.run x ≠ [] ↔ FamilyDomain x := (family.productive x).symm
  simp only [run,Domain,List.append_eq_nil_iff,List.map_eq_nil_iff,← hs,← hf]
  by_cases e : species x = [] <;> simp [e]

/-- Every licensed rank and every first winner actually reaches an output. -/
theorem survives {x : Request} {g : Grade} {a : Form} (h : Licensed x g)
    (w : Descendant.Wins (primary x g) a) :
    ∃ c, Result.person g a c ∈ run x := by
  obtain ⟨c,k⟩ := extend x g a h.2.1
  exact ⟨c,(derivation ..).mpr ⟨h,w,k⟩⟩

/-! ## When can the same two awards end both with and without luk?

This is stated on public paths. It eliminates all tests on a proposed
second affix, the supplied grade, and the proposed descent history. -/

def Twin (x : Request) (a b : Form) :=
  let y := next x .young a
  Result.person .young a (some (Descendant.record y b true)) ∈ run x ∧
  Result.person .young a (some (Descendant.record y b false)) ∈ run x

def Vowel (x : Request) :=
  ∃ onset, x.onset = some onset ∧ onset ∈ [Sound.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au]

private theorem twin_bridge (x : Request) (a b : Form) (male : x.kin.male = true) :
    Twin x a b ↔ Licensed x .young ∧
      Descendant.DualContinuation (primary x .young) (reading x) a b := by
  have t : twice x .young = true := by simp [twice,male]
  have g : (primary x .young).family.grade = .gotra := by simp [primary,t]
  have f : Descendant.record (primary x .young) a false ∈
      Descendant.grammar.run (primary x .young) ↔
      Descent x.frame ∧ Descendant.Wins (primary x .young) a := by
    simp [Descendant.record,Descendant.derivation,Descendant.Permitted,
      Descendant.due_iff,Descendant.Young,g,initial_iff]
  have k (d : Descent x.frame) (l : Bool) :
      Descendant.record (next x .young a) b l ∈ Descendant.grammar.run (next x .young a) ↔
      Continuation x .young a (some (Descendant.record (next x .young a) b l)) := by
    rw [← continuation_iff _ _ _ _ d]
    simp [continueWith,t]
  simp only [Twin,derivation,Derives,Descendant.DualContinuation,Descendant.generations_iff,f]
  constructor
  · rintro ⟨⟨u,w,p⟩,_,_,q⟩
    exact ⟨u,⟨⟨u.2.1,w⟩,(k u.2.1 true).mpr p⟩,⟨u.2.1,w⟩,(k u.2.1 false).mpr q⟩
  · rintro ⟨u,⟨⟨_,w⟩,p⟩,_,q⟩
    exact ⟨⟨u,w,(k u.2.1 true).mp p⟩,u,w,(k u.2.1 false).mp q⟩

-- connects: Panini.Certified.Lineage | Panini.Whole.Descendant | twin_iff | Recover exactly when social or kinship grounds support two realizations of one successive phak, directly from the roster, first winner, supplied citation and prospective contact.
theorem twin_iff (x : Request) (a b : Form) :
    Twin x a b ↔ x.kin.male = true ∧ x.purpose = .descendant ∧ Descent x.frame ∧
      Later x.kin 2 ∧ (Mandatory x.kin ∨ Elective x.kin ∨ x.tone = .praise) ∧
      Descendant.Wins (primary x .young) a ∧ a.2 = .«iñ» ∧ Vowel x ∧
      b = (x.cite (parent x .young a),.phak) := by
  by_cases m : x.kin.male = true
  · have g : (primary x .young).family.grade = .gotra := by simp [primary,twice,m]
    rw [twin_bridge x a b m,Descendant.transmitted_iff _ _ _ _ g]
    have d (w : Word) : Descent (reading x w).family.toFrame ↔ Descent x.frame := Iff.rfl
    have v (w : Word) : Descendant.VowelAhead (reading x w) ↔ Vowel x := by
      simp [Descendant.VowelAhead,reading,Vowel]
    simp only [m,true_and,Licensed,Rank,initial_iff,d,v]
    constructor
    · rintro ⟨⟨p,h,r,q⟩,_,w,i,_,o,e⟩
      exact ⟨p,h,r,q,w,i,o,e⟩
    · rintro ⟨p,h,r,q,w,i,o,e⟩
      exact ⟨⟨p,h,r,q⟩,h,w,i,h,o,e⟩
  · simp [Twin,derivation,Derives,Continuation,m]

/-! ## Finite search bound

Three rank probes. At most six primary winners per rank. A second
selection again has at most six winners, each with at most two fates.
All scans are structural on the supplied lists. -/

private theorem insert_le (xs : List Form) (a : Form) :
    (xs.insert a).length ≤ xs.length + 1 := by
  by_cases h : a ∈ xs <;> simp [h]

private theorem prefer_le {xs ys : List Form} (h : xs.length ≤ 6)
    (k : ys.length ≤ 6) : (Descendant.prefer xs ys).length ≤ 6 := by
  unfold Descendant.prefer
  split <;> assumption

private theorem select_le (y : Descendant.Request) : (Descendant.select y).length ≤ 6 := by
  unfold Descendant.select
  split
  · apply prefer_le
    · apply Nat.le_trans (List.length_filter_le ..)
      unfold Descendant.rankPool
      exact Nat.le_trans (insert_le ..) (by simp)
    · apply prefer_le
      · apply Nat.le_trans (List.length_filter_le ..)
        unfold Descendant.namePool
        apply Nat.le_trans (insert_le ..)
        exact Nat.le_trans (Nat.add_le_add_right (insert_le ..) 1) (by simp)
      · simp
  · decide

private theorem flat_le {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ a, (f a).length ≤ n) : (xs.flatMap f).length ≤ n * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add ih (h a)

private theorem chain_le {I T M U O : Type} {p : Pass I T M} {q : Pass M U O}
    (safe : p.Feeds q) (x : I) (m n : Nat) (hp : (p.run x).length ≤ m)
    (hq : ∀ y, (q.run y).length ≤ n) :
    ((p.chain q safe).run x).length ≤ n * m := by
  refine Nat.le_trans (flat_le (p.run x) _ n ?_) (Nat.mul_le_mul_left n hp)
  rintro ⟨_,y⟩
  simpa using hq y

private theorem second_le (x : Request) (g : Grade) (a : Form) :
    (continueWith x g a).length ≤ 12 := by
  unfold continueWith
  split
  · rw [List.length_map]
    unfold Descendant.grammar
    apply chain_le _ _ 6 2
    · simpa [Descendant.selection] using select_le (next x g a)
    · intro s
      change (Descendant.realize s).length ≤ 2
      unfold Descendant.realize
      split
      · split <;> simp
      · simp
  · decide

private theorem finish_le (s : Stage) : (finish.run s).length ≤ 72 := by
  refine Nat.le_trans (flat_le (Descendant.select (primary s.1 s.2)) _ 12 ?_)
    (Nat.mul_le_mul_left 12 (select_le _))
  intro a
  simpa using second_le s.1 s.2 a

theorem bound (x : Request) : (run x).length ≤ 218 := by
  have h : (classify.run x).length ≤ 3 := by
    simp only [classify]
    split
    · rw [List.length_map]
      exact List.length_filter_le ..
    · decide
  have k : (species x).length ≤ 2 := List.length_filter_le ..
  rw [run,List.length_append,List.length_map,List.length_map]
  exact Nat.add_le_add k (chain_le feeds x 3 72 h finish_le)

/-! ## Worked cases and near misses -/

private def daksa : Request :=
  {frame := {stem := "dakṣa"}, kin := ⟨some 2,true,true,20,2,[]⟩,
   cite := fun _ => "dākṣi"}

private def elder : Lineage.Relative := ⟨.sibling,true,true,28,2,true⟩
private def collateral : Lineage.Relative := ⟨.other,true,true,45,3,true⟩

private def fourth : Request :=
  {daksa with kin.distance := some 3, kin.roster := [elder,collateral]}

private def report (x : Request) : List (Grade × List Layer) :=
  (run x).map fun
    | .species _ _ => (.general,[])
    | .person g a none => (g,(parent x g a).layers)
    | .person g _ (some r) => (g,r.2.layers)

private def one : List Layer := [⟨.gotra,.known .«iñ»⟩]
private def two : List Layer := ⟨.young,.known .phak⟩ :: one

example : report daksa = [(.gotra,one)] ∧
    report {daksa with tone := .praise} = [(.gotra,one),(.young,two)] ∧
    report {daksa with tone := .praise,onset := some .i} =
      [(.gotra,one),(.young,one),(.young,two)] ∧
    report {daksa with tone := .praise,kin.male := false} =
      [(.gotra,one),(.young,one)] := by decide

example : report fourth = [(.young,two)] ∧
    report {fourth with tone := .blame} = [(.gotra,one),(.young,two)] ∧
    report {fourth with kin.roster := [collateral]} =
      [(.gotra,one),(.young,two)] ∧
    report {fourth with kin.roster := [{collateral with rank := 2}]} =
      [(.gotra,one)] ∧
    report {fourth with kin.distance := some 2} = [(.gotra,one)] := by decide

example : report {fourth with kin.roster := [{collateral with connection := .forebear}]} =
      [(.young,two)] ∧
    report {fourth with kin.roster := [collateral],kin.alive := false} =
      [(.gotra,one)] := by decide

private def manu : Request :=
  {daksa with frame.stem := "manu",kin.distance := some 1,cite := fun _ => "mānava"}

example : run {manu with purpose := .className,kin.distance := none} =
      [.species "manuṣ" "yat",.species "manuṣ" "añ"] ∧
    run manu = [.person .immediate ("manu",.«aṇ») none] ∧
    run {manu with kin.distance := none} = [] ∧
    run {daksa with purpose := .className} = [] ∧
    run {fourth with frame.governor := 7} = [] := ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.HonorClan
