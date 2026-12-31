import Panini.Certified.Comparisons
import Panini.Certified.Interpretation
import Panini.Certified.RootChanges
import Panini.Whole.Pass

/-!
# Two descriptions of one distribution

For an action the list gives the positive multiplicities of its distinct
modes. For material it gives the sizes of all resulting groups of one
substance, in a common unit, with the prior group count supplied separately.
We count groups, not their summed sizes. Material can independently support
a statement about the change and a name for one equal part. Equality of
sizes is the restricted evidence used here for a unit fraction, not a
general definition of bhāga. An unchanged count can still name a share.

Assume simplex numerals and the corresponding pūraṇa bases in the lexicon
below, the intended use of a part and the register. This models the
derivative branch, with one through ten result groups. We do not derive
the ordinals themselves. The output gives an unaccented spelling before
external sandhi or nominal inflection. For six we print just ṣaḍdhā.
The flag reports *only* the loss of a following sup by 2.4.82. The
independent luk of a share affix keeps its source in the trace. No
compounding or further outer affix intervenes. We omit direction (41),
censure (47), unassisted eka and former attributes (52–54), and degrees.

Kāśikā on action and object, Bālamanoramā on increasing and decreasing
counts, and the three optional substitutions for the two sources of dhā
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.42.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.43.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.44.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.45.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.46.htm
https://sanskrit.uohyd.ac.in/SKT/MW/271.html

Kāśikā on an and its accent, the added ña and the two sources of luk.
We follow the register restriction and inheritance in Comparisons.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.48.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.49.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.50.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.51.htm
-/

namespace Panini.Whole.Shares

open Batch.B111 (Register OrdinalUse FoldEnding Plan)
open Certified
open Comparisons (CountWord Counting Incoming)

inductive Focus where
  | modes
  | material (prior : Nat)
  | bare
  deriving DecidableEq

structure Scene where
  focus : Focus
  sizes : List Nat
  use : OrdinalUse := .share
  register : Register := .ordinary
  layers : List Interpretation.Layer := []
  grCase : RootChanges.GrCase := .first
  number : RootChanges.Number := .sg

def Scene.n (x : Scene) := x.sizes.length

inductive Reading where
  | fold | portion
  deriving DecidableEq

/-- Positive witnesses for a fixed, bounded result lexicon. -/
def Proper (x : Scene) :=
  0 < x.n ∧ x.n ≤ 10 ∧ ∀ k ∈ x.sizes, 0 < k

def Uniform (xs : List Nat) := ∀ a ∈ xs, ∀ b ∈ xs, a = b

def Valid (x : Scene) (r : Reading) :=
  Proper x ∧ match r with
  | .fold => x.focus = .modes ∨
      ∃ i, x.focus = .material i ∧ 0 < i ∧ i ≠ x.n
  | .portion => (∃ i, x.focus = .material i ∧ 0 < i) ∧ Uniform x.sizes ∧
      x.use ≠ .sequence ∧
      (x.n = 2 ∨ x.n = 3 ∨ (4 ≤ x.n ∧ x.n ≤ 10 ∧ x.register = .ordinary))

def proper (x : Scene) :=
  decide (0 < x.n) && decide (x.n ≤ 10) && x.sizes.all (fun k => k != 0)

def uniform (xs : List Nat) := xs.all (· == xs.headD 0)

theorem proper_iff (x : Scene) : proper x = true ↔ Proper x := by
  simp [proper, Proper, Nat.pos_iff_ne_zero, and_assoc]

theorem uniform_iff (xs : List Nat) : uniform xs = true ↔ Uniform xs := by
  rw [uniform, List.all_eq_true]
  simp only [beq_iff_eq]
  constructor
  · exact fun h a ha b hb => (h a ha).trans (h b hb).symm
  · intro h a ha
    apply h a ha
    cases xs with
    | nil => cases ha
    | cons b ys => exact List.mem_cons_self

def countWord (n : Nat) : CountWord :=
  if n = 1 then .eka else if n = 2 then .dvi else if n = 3 then .tri
  else .furtherNumeral

theorem counted (n : Nat) :
    Comparisons.numerical (countWord n) ∧ Comparisons.matchesCount (countWord n) n := by
  unfold countWord
  split <;> simp [Comparisons.numerical, Comparisons.matchesCount, *]
  split <;> simp [*]
  split <;> simp [*]

def reading (x : Scene) : Counting :=
  match x.focus with
  | .modes => .actionManner
  | .material k => .regroup k x.n
  | .bare => .other

def base (x : Scene) : Comparisons.Share := ⟨some x.n,x.register,x.use⟩

def grantFold (x : Scene) :=
  let q : Comparisons.Query (CountWord × Counting) FoldEnding :=
    ⟨(countWord x.n, reading x), .dha⟩
  Comparisons.test (Comparisons.dha false) q || Comparisons.test (Comparisons.dha true) q

def grantShare (x : Scene) :=
  let q : Comparisons.Query Comparisons.Share Plan := ⟨base x,.attach .an⟩
  Comparisons.test (Comparisons.anChoice true) q ||
    Comparisons.test (Comparisons.anChoice false) q

def material : Focus → Bool
  | .material i => i != 0
  | _ => false

def eligible (x : Scene) (r : Reading) :=
  proper x && match r with
  | .fold => grantFold x
  | .portion => material x.focus && uniform x.sizes && grantShare x

theorem fold_iff (x : Scene) (h : Proper x) :
    grantFold x = true ↔ x.focus = .modes ∨
      ∃ i, x.focus = .material i ∧ 0 < i ∧ i ≠ x.n := by
  have hn := h.1
  simp only [grantFold, Bool.or_eq_true, Comparisons.exactActionDha.iff_spec,
    Comparisons.exactRegroup.iff_spec, Comparisons.actionReading, Comparisons.regroupReading,
    (counted x.n).1, true_and, and_true]
  unfold reading
  cases x.focus with
  | modes | bare => simp
  | material i =>
    simp only [Counting.regroup.injEq, Focus.material.injEq, false_or, reduceCtorEq]
    constructor
    · rintro ⟨a,b,⟨rfl,rfl⟩,_,h₁⟩
      exact ⟨i,rfl,by omega,by omega⟩
    · rintro ⟨_,rfl,hi,he⟩
      exact ⟨i,x.n,⟨rfl,rfl⟩,(counted x.n).2,by omega⟩

theorem share_iff (x : Scene) :
    grantShare x = true ↔ x.use ≠ .sequence ∧
      (x.n = 2 ∨ x.n = 3 ∨ (4 ≤ x.n ∧ x.n ≤ 10 ∧ x.register = .ordinary)) := by
  simp only [grantShare, Bool.or_eq_true, Comparisons.exactTiya.iff_spec,
    Comparisons.exactEarlyShare.iff_spec, Comparisons.tiyaReading, Comparisons.earlyShare,
    ← Comparisons.part_iff, base, Option.some.injEq, and_true]
  constructor
  · rintro (⟨h|h,u⟩ | ⟨⟨_,rfl,a,b⟩,r,u⟩)
    · exact ⟨u,.inl h⟩
    · exact ⟨u,.inr (.inl h)⟩
    · exact ⟨u,.inr (.inr ⟨a,b,r⟩)⟩
  · rintro ⟨u,h|h|⟨a,b,r⟩⟩
    · exact .inl ⟨.inl h,u⟩
    · exact .inl ⟨.inr h,u⟩
    · exact .inr ⟨⟨x.n,rfl,a,b⟩,r,u⟩

theorem eligible_iff (x : Scene) (r : Reading) : eligible x r = true ↔ Valid x r := by
  unfold eligible Valid
  rw [Bool.and_eq_true, proper_iff]
  apply and_congr_right
  intro h
  cases r with
  | fold => exact fold_iff x h
  | portion =>
    have hm : material x.focus = true ↔ ∃ i, x.focus = .material i ∧ 0 < i := by
      cases x.focus <;> simp [material, Nat.pos_iff_ne_zero]
    simp only [Bool.and_eq_true, hm, uniform_iff, share_iff, and_assoc]

/-! An eligible reading starts with dhā or an. Retain this very grant,
adjoining just the new alternatives. The special share instructions
operate on the an and ña inventory at the next step. -/

inductive Edit where
  | adverb (ending : FoldEnding)
  | share (plan : Plan)
  deriving DecidableEq

def incoming (x : Scene) : Incoming :=
  if x.focus = .modes then .actionDha else .substanceDha

def foldEdits (x : Scene) : List Edit :=
  let q := (countWord x.n,incoming x)
  [.adverb .dha] ++
    Comparisons.gate (Comparisons.test (Comparisons.replacements .first) ⟨q,.dhyamun⟩)
      [.adverb .dhyamun] ++
    Comparisons.gate (Comparisons.test (Comparisons.replacements .pair) ⟨q,.dhamun⟩)
      [.adverb .dhamun] ++
    Comparisons.gate (Comparisons.test (Comparisons.replacements .extended) ⟨q,.edhac⟩)
      [.adverb .edhac]

def shareEdits (x : Scene) : List Edit :=
  [.share (.attach .an)] ++
    Comparisons.gate (Comparisons.test Comparisons.additionalNya ⟨base x,.attach .nya⟩)
      ([.share (.attach .nya)] ++
        Comparisons.gate (Comparisons.test Comparisons.matched ⟨base x,.attach .kan⟩)
          [.share (.attach .kan)] ++
        Comparisons.gate (Comparisons.test Comparisons.matched ⟨base x,.luk .an⟩)
          [.share (.luk .an)] ++
        Comparisons.gate (Comparisons.test Comparisons.matched ⟨base x,.luk .nya⟩)
          [.share (.luk .nya)])

def edits (x : Scene) : Reading → List Edit
  | .fold => foldEdits x
  | .portion => shareEdits x

def Choice (x : Scene) (r : Reading) (e : Edit) : Prop :=
  match r with
  | .fold =>
      e = .adverb .dha ∨ (x.n = 1 ∧ e = .adverb .dhyamun) ∨
        ((x.n = 2 ∨ x.n = 3) ∧ e = .adverb .dhamun) ∨
        ((x.n = 2 ∨ x.n = 3) ∧ e = .adverb .edhac)
  | .portion =>
      e = .share (.attach .an) ∨
        ((x.n = 6 ∨ x.n = 8) ∧ x.register = .ordinary ∧ x.use ≠ .sequence) ∧
        (e = .share (.attach .nya) ∨
          ((x.n = 6 ∧ x.use = .measure) ∧ e = .share (.attach .kan)) ∨
          ((x.n = 8 ∧ x.use = .animalLimb) ∧ e = .share (.luk .an)) ∨
          ((x.n = 8 ∧ x.use = .animalLimb) ∧ e = .share (.luk .nya)))

theorem foldEdits_iff (x : Scene) (e : Edit) : e ∈ foldEdits x ↔ Choice x .fold e := by
  have source : Comparisons.fromDha (incoming x) := by
    unfold Comparisons.fromDha incoming
    split <;> simp
  have one : countWord x.n = .eka ↔ x.n = 1 := by
    unfold countWord
    split
    · simp [*]
    · split
      · simp [*]
      · split <;> simp [*]
  have pair : countWord x.n = .dvi ∨ countWord x.n = .tri ↔ x.n = 2 ∨ x.n = 3 := by
    unfold countWord
    split <;> simp [*]
    split <;> simp [*]
    split <;> simp [*]
  simp only [foldEdits, List.mem_append, Comparisons.mem_gate,
    Comparisons.exactEkaDha.iff_spec, Comparisons.exactPairDha.iff_spec,
    Comparisons.exactEdhac.iff_spec, source, one, pair, Choice]
  simp [or_assoc]

theorem shareEdits_iff (x : Scene) (e : Edit) : e ∈ shareEdits x ↔ Choice x .portion e := by
  simp only [shareEdits, List.mem_append, Comparisons.mem_gate,
    Comparisons.exactSixthEighth.iff_spec, Comparisons.exactMatchedShares.iff_spec,
    Comparisons.sixthEighth, Comparisons.specialShare, ← Comparisons.part_iff, base, Choice]
  simp only [Option.some.injEq, List.mem_singleton, reduceCtorEq, or_false, false_or,
    or_true, and_false, and_true, or_assoc]
  apply or_congr_right
  apply and_congr_right
  intro h
  simp [h.2.1]

theorem edits_iff (x : Scene) (r : Reading) (e : Edit) :
    e ∈ edits x r ↔ Choice x r e := by
  cases r
  · exact foldEdits_iff x e
  · exact shareEdits_iff x e

/-! The history records the issuer of the affix, even through replacement
and luk. A retained an carries its initial issuer through both extensions. -/

def issuer (x : Scene) (r : Reading) (e : Edit) : Nat :=
  match r with
  | .fold => if x.focus = .modes then 42 else 43
  | .portion => match e with
    | .share (.attach .nya) | .share (.luk .nya) => 50
    | .share (.attach .kan) => 51
    | _ => if x.n < 4 then 48 else 49

def loseSup (x : Scene) (r : Reading) (e : Edit) :=
  let history := x.layers ++ [.taddhita ⟨5,3,issuer x r e⟩]
  let host := if Interpretation.classify history then
    RootChanges.Host.otherAvyaya else .other
  RootChanges.avyayaBase ⟨host,false,.sup x.grCase x.number,.luk⟩

theorem listed_iff (x : Scene) (r : Reading) (e : Edit) :
    Interpretation.listed ⟨5,3,issuer x r e⟩ ↔ r = .fold := by
  simp only [Interpretation.listed, Catalog.Ref.mk.injEq, Nat.reduceEqDiff,
    false_and, and_false, true_and, or_false]
  cases r with
  | fold =>
    simp only [issuer]
    split <;> decide
  | portion =>
    simp only [issuer]
    split <;> first | decide | split <;> decide

-- connects: Panini.Certified.Interpretation | Panini.Certified.RootChanges | loss_iff | All replacements of the issued dhā keep sup-luk, and neither share-affix luk induces it.
theorem loss_iff (x : Scene) (r : Reading) (e : Edit) :
    loseSup x r e = true ↔ r = .fold := by
  have ht (l : List Interpretation.Layer) (a : Catalog.Ref) :
      Interpretation.classify (l ++ [.taddhita a]) = true ↔ Interpretation.listed a := by
    rw [Interpretation.exactIndeclinable.iff_spec]
    constructor
    · rintro ⟨p,b,h,hb⟩
      have he : a = b := by simpa using congrArg List.getLast? h
      exact he.symm ▸ hb
    · exact fun h => ⟨l,a,rfl,h⟩
  simp only [loseSup, RootChanges.exactAvyaya.iff_spec, RootChanges.avyayaSpec, ht,
    listed_iff]
  cases r <;> simp

def cardinal : Nat → String
  | 1 => "eka" | 2 => "dvi" | 3 => "tri" | 4 => "catur" | 5 => "pañca"
  | 6 => "ṣaḍ" | 7 => "sapta" | 8 => "aṣṭa" | 9 => "nava" | 10 => "daśa"
  | _ => ""

def ordinal : Nat → String
  | 2 => "dvitīya" | 3 => "tṛtīya" | 4 => "caturtha" | 5 => "pañcama"
  | 6 => "ṣaṣṭha" | 7 => "saptama" | 8 => "aṣṭama" | 9 => "navama" | 10 => "daśama"
  | _ => ""

def spell (n : Nat) : Edit → String
  | .adverb .dha => cardinal n ++ "dhā"
  | .adverb .dhyamun => "ai" ++ (cardinal n).drop 1 ++ "dhyam"
  | .adverb .dhamun => (cardinal n).dropRight 1 ++ "aidham"
  | .adverb .edhac => (cardinal n).dropRight 1 ++ "edhā"
  | .share (.attach .nya) =>
      if n = 6 then "ṣā" ++ (ordinal n).drop 2 else "ā" ++ (ordinal n).drop 1
  | .share (.attach .kan) => ordinal n ++ "ka"
  | .share _ => ordinal n

def Spelled (n : Nat) (e : Edit) (s : String) :=
  match e with
  | .adverb .dha => cardinal n ++ "dhā" = s
  | .adverb .dhyamun => "aikadhyam" = s
  | .adverb .dhamun => (if n = 2 then "dvaidham" else "traidham") = s
  | .adverb .edhac => (if n = 2 then "dvedhā" else "tredhā") = s
  | .share (.attach .nya) => (if n = 6 then "ṣāṣṭha" else "āṣṭama") = s
  | .share (.attach .kan) => "ṣaṣṭhaka" = s
  | .share _ => ordinal n = s

theorem spell_iff (x : Scene) (r : Reading) (e : Edit) (s : String)
    (h : Choice x r e) : spell x.n e = s ↔ Spelled x.n e s := by
  cases r with
  | fold =>
    rcases h with rfl | ⟨h,rfl⟩ | ⟨h|h,rfl⟩ | ⟨h|h,rfl⟩
    · rfl
    all_goals rw [h]; rfl
  | portion =>
    rcases h with rfl | ⟨⟨h,_,_⟩,h'⟩
    · rfl
    rcases h' with rfl | ⟨⟨h₆,_⟩,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · rcases h with h|h <;> rw [h] <;> rfl
    · rw [h₆]; rfl
    · rfl
    · rfl

abbrev Output := String × Bool

def Derives (x : Scene) (route : Reading × Edit) (y : Output) :=
  Valid x route.1 ∧ Choice x route.1 route.2 ∧ Spelled x.n route.2 y.1 ∧
    (y.2 = true ↔ route.1 = .fold)

def branch (x : Scene) (r : Reading) : List ((Reading × Edit) × Output) :=
  Comparisons.gate (eligible x r) ((edits x r).map fun e =>
    ((r,e),spell x.n e,loseSup x r e))

def run (x : Scene) := branch x .fold ++ branch x .portion

theorem branch_iff (x : Scene) (r t : Reading) (e : Edit) (y : Output) :
    ((t,e),y) ∈ branch x r ↔ t = r ∧ Derives x (t,e) y := by
  rcases y with ⟨s,b⟩
  simp only [branch, Comparisons.mem_gate, eligible_iff, List.mem_map, Prod.mk.injEq,
    edits_iff, Derives]
  constructor
  · rintro ⟨h,a,ha,⟨rfl,rfl⟩,hs,rfl⟩
    exact ⟨rfl,h,ha,(spell_iff _ _ _ _ ha).mp hs,loss_iff _ _ _⟩
  · rintro ⟨rfl,h,ha,hs,hb⟩
    refine ⟨h,e,ha,⟨rfl,rfl⟩,(spell_iff _ _ _ _ ha).mpr hs,?_⟩
    exact Bool.eq_iff_iff.mpr ((loss_iff _ _ _).trans hb.symm)

-- connects: Panini.Certified.Comparisons | Panini.Certified.Interpretation | run_iff | Derive both readings from a common distribution, track substitutions and share losses, and decide sup loss by the originating affix.
theorem run_iff (x : Scene) (a : Reading × Edit) (y : Output) :
    (a,y) ∈ run x ↔ Derives x a y := by
  rcases a with ⟨r,e⟩
  cases r <;> simp [run,branch_iff]

/-- Every eligible reading has a continuation, even if another reading
of this scene is also eligible. -/
theorem productive (x : Scene) (r : Reading) :
    (∃ e y, ((r,e),y) ∈ run x) ↔ Valid x r := by
  constructor
  · rintro ⟨e,y,h⟩
    exact ((run_iff ..).mp h).1
  · intro h
    cases r with
    | fold =>
      refine ⟨.adverb .dha,(cardinal x.n ++ "dhā",true),(run_iff ..).mpr ?_⟩
      exact ⟨h,.inl rfl,rfl,by simp⟩
    | portion =>
      refine ⟨.share (.attach .an),(ordinal x.n,false),(run_iff ..).mpr ?_⟩
      exact ⟨h,.inl rfl,rfl,by simp⟩

def distribution : Pass Scene (Reading × Edit) Output where
  accepts x := ∃ r, Valid x r
  allows := Derives
  run := run
  checked := run_iff
  progress := by
    intro x
    constructor
    · rintro ⟨r,h⟩
      obtain ⟨e,y,h'⟩ := (productive x r).mpr h
      exact ⟨(r,e),y,(run_iff ..).mp h'⟩
    · rintro ⟨a,y,h⟩
      exact ⟨a.1,h.1⟩

-- connects: Panini.Whole.Pass | Panini.Certified.Comparisons | complete | Reading the surface outputs existentially hides the trace while preserving all valid alternatives.
theorem complete (x : Scene) (y : Output) :
    y ∈ distribution.outputs x ↔ ∃ r e, Derives x (r,e) y := by
  rw [Pass.realizes, Prod.exists]
  rfl

theorem overlap (x : Scene) :
    ((∃ e y, ((Reading.fold,e),y) ∈ run x) ∧
      (∃ e y, ((Reading.portion,e),y) ∈ run x)) ↔
    Proper x ∧ (∃ i, x.focus = .material i ∧ 0 < i ∧ i ≠ x.n) ∧
      Uniform x.sizes ∧ x.use ≠ .sequence ∧
      (x.n = 2 ∨ x.n = 3 ∨ (4 ≤ x.n ∧ x.n ≤ 10 ∧ x.register = .ordinary)) := by
  rw [productive, productive]
  constructor
  · rintro ⟨⟨h,a|a⟩,⟨_,⟨i,hi,_⟩,k⟩⟩
    · rw [a] at hi
      contradiction
    · exact ⟨h,a,k⟩
  · rintro ⟨h,⟨i,hi,hp,hn⟩,k⟩
    exact ⟨⟨h,.inr ⟨i,hi,hp,hn⟩⟩,⟨h,⟨i,hi,hp⟩,k⟩⟩

private theorem gate_le {α : Type} (b : Bool) (ys : List α) :
    (Comparisons.gate b ys).length ≤ ys.length := by
  cases b <;> simp [Comparisons.gate]

theorem branch_le (x : Scene) (r : Reading) :
    (branch x r).length ≤ (edits x r).length := by
  unfold branch
  apply Nat.le_trans (gate_le _ _)
  rw [List.length_map]
  exact Nat.le_refl _

/-- All scans are structural on the given lists. Two nonrecursive
branches try at most four and five edits respectively. This bound
counts traces even if their printed forms coincide. -/
theorem bounded (x : Scene) : (run x).length ≤ 9 := by
  have atMostOne (b : Bool) (e : Edit) : (Comparisons.gate b [e]).length ≤ 1 :=
    gate_le b [e]
  rw [run, List.length_append]
  apply Nat.add_le_add (b := 4) (d := 5)
  · apply Nat.le_trans (branch_le x .fold)
    simp only [edits, foldEdits, List.length_append]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl 1)
      (atMostOne _ _)) (atMostOne _ _)) (atMostOne _ _)
  · apply Nat.le_trans (branch_le x .portion)
    simp only [edits, shareEdits, List.length_append]
    apply Nat.add_le_add (d := 4) (Nat.le_refl 1)
    apply Nat.le_trans (gate_le _ _)
    simp only [List.length_append]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl 1)
      (atMostOne _ _)) (atMostOne _ _)) (atMostOne _ _)

/-! Witnesses and controls. Compare a changed unequal count with an
unchanged equal division and with the case supporting both readings. -/

def splitThree : Scene := {focus := .material 1, sizes := [2,2,2]}

theorem simultaneous :
    distribution.outputs splitThree =
      [("tridhā",true),("traidham",true),("tredhā",true),("tṛtīya",false)] ∧
    distribution.outputs {splitThree with sizes := [1,2,3]} =
      [("tridhā",true),("traidham",true),("tredhā",true)] ∧
    distribution.outputs {splitThree with focus := .material 3} =
      [("tṛtīya",false)] := by decide

theorem replacements :
    distribution.outputs {focus := .material 3, sizes := [6]} =
      [("ekadhā",true),("aikadhyam",true)] ∧
    distribution.outputs {focus := .modes, sizes := [2,2]} =
      [("dvidhā",true),("dvaidham",true),("dvedhā",true)] ∧
    distribution.outputs {splitThree with focus := .bare} = [] ∧
    distribution.outputs {splitThree with sizes := [3,0,3]} = [] := by decide

def eighth : Scene :=
  {focus := .material 8, sizes := List.replicate 8 1, use := .animalLimb}

theorem separate_losses :
    run eighth = [
      ((.portion,.share (.attach .an)),"aṣṭama",false),
      ((.portion,.share (.attach .nya)),"āṣṭama",false),
      ((.portion,.share (.luk .an)),"aṣṭama",false),
      ((.portion,.share (.luk .nya)),"aṣṭama",false)] ∧
    distribution.outputs {eighth with use := .measure} =
      [("aṣṭama",false),("āṣṭama",false)] ∧
    distribution.outputs {eighth with register := .vedic} = [] ∧
    distribution.outputs {eighth with use := .sequence} = [] := by decide

theorem sixth_measure :
    distribution.outputs {focus := .material 1, sizes := List.replicate 6 2, use := .measure} =
      [("ṣaḍdhā",true),("ṣaṣṭha",false),("ṣāṣṭha",false),("ṣaṣṭhaka",false)] ∧
    distribution.outputs {focus := .material 1, sizes := List.replicate 6 2, use := .measure, register := .vedic} = [("ṣaḍdhā",true)] := by decide

end Panini.Whole.Shares
