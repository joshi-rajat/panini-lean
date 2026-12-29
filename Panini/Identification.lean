import Panini.TextAudit
import Panini.Intervals
import Panini.Inheritance

/-!
# Identifying sūtras by text

Which occurrence of a string is meant? In the selected edition,
the text of the nearest source of carried wording is enough extra
information. This is a property of the text and the editorial pointers.
It does not say one source supplies every inherited condition.
-/

namespace Panini.Identification
open TextData ScopeData TextAudit


private theorem checked {i : Nat} (hi : i < 3983) :
    ((label i < 3914 ∧ slot i < 11 ∧ position i < 3983 ∧ row (position i) = i) ∧
    (3914 ≤ i ∨ (row (first i) < 3983 ∧ label (row (first i)) = i))) ∧
    (3913 ≤ i ∨ word i < word (i+1)) ∧
    (3982 ≤ i ∨ key (row i) < key (row (i+1))) := by
  have h := Inheritance.every_spec _ TextAudit.audited i hi
  simpa only [TextAudit.attest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq,and_assoc] using h

theorem ranked {i : Nat} (hi : i < 3983) :
    label i < 3914 ∧ slot i < 11 ∧ position i < 3983 ∧ row (position i) = i :=
  (checked hi).1.1

theorem used {k : Nat} (hk : k < 3914) :
    row (first k) < 3983 ∧ label (row (first k)) = k :=
  (checked (i := k) (by omega)).1.2.resolve_left (by omega)

private theorem sorted {i j : Nat} (h : i < j) (hj : j < 3914) :
    word i < word j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hnext := (checked (i := j) (by omega)).2.1.resolve_left (by omega)
    by_cases eq : i = j
    · exact eq.symm ▸ hnext
    exact String.lt_trans (ih (by omega) (by omega)) hnext

private theorem keyed {i j : Nat} (h : i < j) (hj : j < 3983) :
    key (row i) < key (row j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hnext := (checked (i := j) (by omega)).2.2.resolve_left (by omega)
    by_cases eq : i = j
    · exact eq.symm ▸ hnext
    exact Nat.lt_trans (ih (by omega) (by omega)) hnext

def text (i : Nat) := word (label i)
def context (i : Nat) : Option String := (nearest i).map text

theorem same {i j : Nat} (hi : i < 3983) (hj : j < 3983) :
    text i = text j ↔ label i = label j := by
  refine ⟨fun eq => ?_,congrArg word⟩
  unfold text at eq
  rcases Nat.lt_trichotomy (label i) (label j) with lt | he | gt
  · exact False.elim (String.lt_irrefl _ (eq ▸ sorted lt (ranked hj).1))
  · exact he
  · exact False.elim (String.lt_irrefl _ (eq.symm ▸ sorted gt (ranked hi).1))

def dictionary := (List.range 3914).map word

theorem exactly :
    dictionary.length = 3914 ∧ dictionary.Nodup ∧
    ∀ s, s ∈ dictionary ↔ ∃ i, i < 3983 ∧ text i = s := by
  refine ⟨by simp [dictionary],?_,?_⟩
  · unfold dictionary List.Nodup
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj lt
    rw [List.getElem_range,List.getElem_range]
    rw [List.length_range] at hj
    intro e
    have h := sorted lt hj
    rw [e] at h
    exact String.lt_irrefl _ h
  · intro s
    simp only [dictionary,List.mem_map,List.mem_range]
    constructor
    · rintro ⟨k,hk,rfl⟩
      obtain ⟨he,hv⟩ := used hk
      exact ⟨_,he,congrArg word hv⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨label i,(ranked hi).1,rfl⟩


theorem latest {i j : Nat} :
    nearest i = some j ↔ j ∈ (table i).carried ∧ ∀ k ∈ (table i).carried, k ≤ j := by
  exact List.max?_eq_some_iff Nat.le_refl (fun a b => by
      rw [Nat.max_def]; split <;> simp) (fun _ _ _ => Nat.max_le)

theorem earlier {i j : Nat} (hi : i < 3983) (hj : nearest i = some j) : j < i :=
  ((Scope.criteria _ _ _).mp (Inheritance.certified i hi)).1.1 j (latest.mp hj).1

private theorem key_equal {i j : Nat} (hi : i < 3983) (hj : j < 3983)
    (ht : text i = text j) (hc : context i = context j) : key i = key j := by
  unfold context at hc
  unfold key
  rw [(same hi hj).mp ht]
  cases ha : nearest i <;> cases hb : nearest j <;> simp [ha,hb] at hc ⊢
  exact (same (Nat.lt_trans (earlier hi ha) hi)
    (Nat.lt_trans (earlier hj hb) hj)).mp hc

private theorem by_key {i j : Nat} (hi : i < 3983) (hj : j < 3983)
    (e : key i = key j) : i = j := by
  obtain ⟨_,_,li,ri⟩ := ranked hi
  obtain ⟨_,_,lj,rj⟩ := ranked hj
  rcases Nat.lt_trichotomy (position i) (position j) with lt | same | gt
  · have h := keyed lt lj
    rw [ri,rj,e] at h
    exact (Nat.lt_irrefl _ h).elim
  · exact ri.symm.trans ((congrArg row same).trans rj)
  · have h := keyed gt li
    rw [ri,rj,e] at h
    exact (Nat.lt_irrefl _ h).elim

/-- No sūtra or chapter number is part of the observed pair. -/
theorem identifies {i j : Nat} (hi : i < 3983) (hj : j < 3983) :
    text i = text j ∧ context i = context j ↔ i = j := by
  constructor
  · rintro ⟨ht,hc⟩
    exact by_key hi hj (key_equal hi hj ht hc)
  · rintro rfl
    exact ⟨rfl,rfl⟩

theorem numbered {r s : Catalog.Ref} (hr : Catalog.valid r) (hs : Catalog.valid s) :
    text (Catalog.ordinal r) = text (Catalog.ordinal s) ∧
    context (Catalog.ordinal r) = context (Catalog.ordinal s) ↔ r = s := by
  obtain ⟨ir,er⟩ := Catalog.ordinal_spec hr
  obtain ⟨is,es⟩ := Catalog.ordinal_spec hs
  rw [identifies ir is]
  exact ⟨fun h => er.symm.trans ((congrArg Catalog.atOrdinal h).trans es),congrArg _⟩


/-- A tag supplements the current wording. Each tag can be reused with
a different wording. -/
def Tags (width : Nat) (f : Nat → Nat) : Prop :=
  (∀ i, i < 3983 → f i < width) ∧
  ∀ i, i < 3983 → ∀ j, j < 3983 → text i = text j → f i = f j → i = j

theorem enough : Tags 11 slot := by
  refine ⟨fun _ h => (ranked h).2.1,?_⟩
  intro i hi j hj h e
  have hp : position i = position j := by rw [position,position,(same hi hj).mp h,e]
  exact (ranked hi).2.2.2.symm.trans ((congrArg row hp).trans (ranked hj).2.2.2)

def repeated : List Nat := [572,606,609,856,2142,2473,3183,3185,3278,3493,3594]

theorem eleven :
    repeated.length = 11 ∧ repeated.Nodup ∧
    ∀ i ∈ repeated, i < 3983 ∧ text i = "बहुलं छन्दसि" := by decide +kernel

private theorem different {α : Type} (f : Nat → α) (xs : List Nat)
    (hn : xs.Nodup) (inj : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i = j) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
      exact hn.1 ((inj i (by simp [hi]) a List.mem_cons_self eq) ▸ hi)
    · exact ih hn.2 (fun i hi j hj => inj i (by simp [hi]) j (by simp [hj]))

theorem necessary {width : Nat} {f : Nat → Nat} (h : Tags width f) : 11 ≤ width := by
  have hx := eleven.2.2
  have hn := different f repeated eleven.2.1 (fun i hi j hj =>
    h.2 i (hx i hi).1 j (hx j hj).1 ((hx i hi).2.trans (hx j hj).2.symm))
  have bound : (repeated.map f).length ≤ (List.range width).length := by
    apply length_le_of_cover hn
    intro n he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact List.mem_range.mpr (h.1 i (hx i hi).1)
  simpa only [List.length_map,List.length_range,eleven.1] using bound

theorem minimum (width : Nat) : (∃ f, Tags width f) ↔ 11 ≤ width := by
  constructor
  · rintro ⟨_,h⟩
    exact necessary h
  · intro h
    exact ⟨slot,fun i hi => Nat.lt_of_lt_of_le (enough.1 i hi) h,enough.2⟩

end Panini.Identification
