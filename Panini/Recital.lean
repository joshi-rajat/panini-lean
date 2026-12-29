import Panini.Forced
import Panini.Batch.B008

/-!
# The cost of keeping the last sound

Unlike preservation of membership, even just keeping the last
sound of every group forces fourteen cuts. Here the lower bound
allows *arbitrary* starts and any number of repeated sounds.
The ordinary table is simultaneously shortest and preserves all
41 ordered lists, including both occurrences of h where applicable.
-/
namespace Panini.Recital

def witnesses : List Code :=
  [(.a,1),(.a,2),(.e,3),(.a,4),(.a,5),(.y,6),(.a,7),(.y,8),
   (.jh,9),(.jh,10),(.ch,11),(.kh,12),(.c,13),(.«ś»,14)]

def lastOf (p : Code) := (decode p.1 p.2).getLast?

theorem distinct :
    witnesses.length = 14 ∧
    (∀ p ∈ witnesses, p ∈ inventory ∧ lastOf p ≠ none) ∧
    (witnesses.map lastOf).Nodup := by decide +kernel

def Preserves (xs : List Sound) (ms : List Nat) (exactOrder : Bool) :=
  ∀ p ∈ inventory, ∃ lo hi : Nat, hi ∈ ms ∧
    (let out := (xs.take hi).drop lo
     (∀ x, denote p x ↔ x ∈ out) ∧ out.getLast? = lastOf p ∧
       (exactOrder = true → out = decode p.1 p.2))

theorem traditional (exactOrder : Bool) : Preserves sounds ends exactOrder := by
  intro p hp
  exact ⟨sounds.idxOf p.1,rowEnd p.2,(inventory_valid _ hp).1,fun _ => Iff.rfl,
    rfl,fun _ => rfl⟩

theorem forget {xs ms exactOrder} (ok : Preserves xs ms exactOrder) :
    Represents xs ms := by
  intro p hp
  obtain ⟨i,j,hj,mem,_,_⟩ := ok p hp
  exact ⟨i,j,hj,fun x => (mem x).trans mem_slice_iff⟩

-- coverage: 1.1.71 | lower | Even with wholly free initial positions, retaining the original last sound of each class requires at least fourteen cuts.
-- connects: Panini.Inventory | Panini.Intervals | lower | Count fourteen distinct traditional terminal sounds in the image of the cutoff list.
theorem lower {xs ms exactOrder} (ok : Preserves xs ms exactOrder) :
    14 ≤ ms.length := by
  let atCut := fun j => (xs.take j).getLast?
  have covered : ∀ s ∈ witnesses.map lastOf, s ∈ ms.map atCut := by
    intro value h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨mem,nonempty⟩ := distinct.2.1 p hp
    obtain ⟨i,j,hj,_,tail,_⟩ := ok p mem
    refine List.mem_map.mpr ⟨j,hj,?_⟩
    rw [List.getLast?_drop] at tail
    split at tail
    · exact False.elim (nonempty tail.symm)
    · exact tail
  have h := length_le_of_cover distinct.2.2 covered
  simpa only [List.length_map,distinct.1] using h

-- coverage: 1.1.71 | fits_iff | The same 43 sounds and 14 cuts are optimal when preserving terminal sounds alone or preserving the entire ordered interval for each of the 41 classes.
-- connects: Panini.Minimum | Panini.Optimality | fits_iff | The ordinary table attains both lower bounds simultaneously without any change of sound order.
theorem fits_iff (slots cuts : Nat) (exactOrder : Bool) :
    (∃ xs ms, Preserves xs ms exactOrder ∧ xs.length ≤ slots ∧ ms.length ≤ cuts)
      ↔ 43 ≤ slots ∧ 14 ≤ cuts := by
  constructor
  · rintro ⟨_,_,ok,len,budget⟩
    exact ⟨Nat.le_trans (minimum_length (forget ok).realizes) len,
      Nat.le_trans (lower ok) budget⟩
  · rintro ⟨len,budget⟩
    exact ⟨sounds,ends,traditional exactOrder,len,budget⟩


/-! ## Exact loss of order with thirteen cuts and 45 positions -/

open Starts Forced

def affected : List Code :=
  [(.a,14),(.kh,12),(.kh,13),(.jh,12),(.jh,13),(.jh,14),(.m,12),
   (.y,12),(.y,13),(.r,14),(.v,14),(.h,14)]

theorem affected_spec :
    affected.length = 12 ∧ affected.Nodup ∧
    (∀ p ∈ affected, p ∈ inventory) ∧
    (∀ p ∈ inventory, p ∈ affected ↔ denote p .kh ∧ denote p .ch) ∧
    (∀ p ∈ affected,
      let out := decode p.1 p.2
      out[out.idxOf .ch]? = some .ch ∧ out.idxOf .ch < out.idxOf .k) := by
  decide +kernel

/-- While *khaY* must contain k, its suffix *chaV* may not. -/
private theorem early_k (ok : Anchored xs ms) (budget : ms.length ≤ 13) :
    ∃ i, xs.idxOf .kh ≤ i ∧ i < xs.idxOf .ch ∧ Occurs xs .k i := by
  obtain ⟨e,_,_,_,_,grp,_⟩ := aligned ok budget
  obtain ⟨i,b,h,hit⟩ := (grp (.kh,12) (by decide) .k).mp (by decide)
  have no : ¬ denote (.ch,11) .k := by decide
  exact ⟨i,b,Nat.lt_of_not_ge (fun bad =>
    no ((grp (.ch,11) (by decide) _).mpr ⟨i,bad,h,hit⟩)),hit⟩

private theorem index_kh (ok : Anchored xs ms) (budget : ms.length ≤ 13)
    (len : xs.length ≤ 45) {i : Nat} (hit : Occurs xs .kh i) :
    i = xs.idxOf .kh := by
  have once : Single xs .kh := by
    apply Classical.byContradiction
    intro bad
    have pos := List.count_pos_iff.mpr (mem_erase_of_repeat bad)
    rw [List.count_erase_self,exact_counts ok budget len] at pos
    simp at pos
  exact once _ _ hit (at_index (covers_sounds (Starts.forget ok).realizes _))

-- coverage: 1.1.71 | must_change | Every 45-position, thirteen-cut first-occurrence layout changes all twelve original lists that include both kh and ch. The unique kh precedes a k which is too early in every one of those slices.
-- connects: Panini.Forced | Panini.Intervals | must_change | Count kh once, then transfer the k before the first ch into any interval representing one of the twelve groups.
theorem must_change (ok : Anchored xs ms) (budget : ms.length ≤ 13)
    (len : xs.length ≤ 45) {p : Code} (hp : p ∈ affected)
    {i j : Nat} (valid : ∀ x, denote p x ↔ x ∈ (xs.take j).drop i) :
    (xs.take j).drop i ≠ decode p.1 p.2 := by
  obtain ⟨k,hk,lt,hit⟩ := early_k ok budget
  obtain ⟨kh,ch⟩ := (affected_spec.2.2.2.1 p (affected_spec.2.2.1 p hp)).mp hp
  obtain ⟨a,la,_,ha⟩ := mem_slice_iff.mp ((valid _).mp kh)
  obtain ⟨b,_,ub,hb⟩ := mem_slice_iff.mp ((valid _).mp ch)
  rw [index_kh ok budget len ha] at la
  have endCh := first_before hb
  have lo : i ≤ k := Nat.le_trans la hk
  have hi : k < j := by omega
  intro eq
  obtain ⟨present,earlierCh⟩ := affected_spec.2.2.2.2 p hp
  have inside : Occurs (decode p.1 p.2) .k (k-i) := by
    rw [←eq]
    unfold Occurs
    rw [List.getElem?_drop,Nat.add_sub_of_le lo,List.getElem?_take_of_lt hi]
    exact hit
  have orderIn := first_before inside
  let t := (decode p.1 p.2).idxOf .ch
  have chPos : (xs.take j)[i + t]? = some .ch := by
    rw [←List.getElem?_drop,eq]
    exact present
  rw [List.getElem?_take] at chPos
  split at chPos
  · have start := first_before (show Occurs xs .ch (i + t) from chPos)
    change t < _ at earlierCh
    omega
  · contradiction

def changed (xs : List Sound) (endAt : Code → Nat) :=
  inventory.filter fun p => slice xs p (endAt p) != decode p.1 p.2

-- coverage: 1.1.71 | order_minimum | Order or multiplicity must change for at least twelve of the 41 groups in any 45-sound construction with one stop per letter. One construction changes exactly those twelve.
-- connects: Panini.Starts | Panini.Forced | order_minimum | A construction with two spelling edits meets the independent lower bound on changed lists.
theorem order_minimum :
    (Spells Tradeoff.thirteenSounds name boundary ∧
      changed Tradeoff.thirteenSounds (boundary ∘ name) = affected) ∧
    ∀ (word : List Sound) (tag : Code → Marker) (stop : Marker → Nat),
      Spells word tag stop → word.length ≤ 45 →
      12 ≤ (changed word (stop ∘ tag)).length := by
  refine ⟨⟨feasible,by decide +kernel⟩,?_⟩
  intro word tag stop valid size
  rw [←affected_spec.1]
  apply length_le_of_cover affected_spec.2.1
  intro p hp
  have mem := affected_spec.2.2.1 p hp
  have bad := must_change (anchored valid) (by rw [List.length_map,sizes.1];exact Nat.le_refl _)
    size hp (i := word.idxOf p.1) (j := stop (tag p))
    (fun x => (valid p mem x).trans mem_slice_iff.symm)
  exact List.mem_filter.mpr ⟨mem,by simpa [slice] using bad⟩

/-- The explicit assignment test is conditional on an ordered use.
One recipient per original position gives an observable experiment.
The code does not presume a traditional ordered use of each class. -/
def test (p : Code) (out : List Sound) :=
  Batch.B008.assign out (List.range (decode p.1 p.2).length)

-- coverage: 1.3.10 | assignment_iff | For the caller-supplied order-sensitive alignment with one recipient per original position, agreement is equivalent to preserving the list, including multiplicities.
-- connects: Panini.Batch.B008 | Panini.Table | assignment_iff | Recover the first enumeration from a successful pairing with the original positions.
theorem assignment_iff (p : Code) (out : List Sound) :
    test p out = test p (decode p.1 p.2) ↔ out = decode p.1 p.2 := by
  constructor
  · intro h
    let xs := decode p.1 p.2
    have ok : test p xs = some (xs.zip (List.range xs.length)) := by
      simp [test,Batch.B008.assign,xs]
    have got := h.trans ok
    exact (Batch.B008.ordered_assignment got).1.symm.trans
      (Batch.B008.ordered_assignment ok).1
  · rintro rfl
    rfl

-- connects: Panini.Batch.B008 | Panini.Forced | detects | Each of the twelve changes is visible to ordered matching, regardless of how its interval is located in the 45-position table.
theorem detects (ok : Anchored xs ms) (budget : ms.length ≤ 13)
    (len : xs.length ≤ 45) {p : Code} (hp : p ∈ affected)
    {i j : Nat} (valid : ∀ x, denote p x ↔ x ∈ (xs.take j).drop i) :
    test p ((xs.take j).drop i) ≠ test p (decode p.1 p.2) :=
  fun eq => must_change ok budget len hp valid ((assignment_iff p _).mp eq)

end Panini.Recital
