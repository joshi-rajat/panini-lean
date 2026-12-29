import Panini.Inheritance
import Panini.Record

/-!
# Minimal source lists for a derivation

Start with a set of citations. If a row is in the set, include all
sources in its two recorded fields. This closure is a reading aid.
A cited source may play no active role in the derivation. A relevant
rule can also be missing from both editorial source fields.
-/

namespace Panini.ReadingList
open Scope ScopeData Inheritance

def earlier (i : Nat) := sources i (table i)

inductive Route : Nat → Nat → Nat → Prop where
  | start (i : Nat) : Route i i 0
  | next {i j k n : Nat} : Route i j n → k ∈ earlier j → Route i k (n+1)

def expand (seeds : List Nat) : List Nat :=
  unique (seeds ++ seeds.flatMap earlier)

def visit (seeds : List Nat) : Nat → List Nat
  | 0 => seeds
  | n+1 => expand (visit seeds n)

def closure (seeds : List Nat) := visit seeds 21

def Inside (xs : List Nat) : Prop := ∀ i ∈ xs, i < 3983

def Closed (xs : List Nat) : Prop := ∀ i ∈ xs, ∀ j ∈ earlier i, j ∈ xs

theorem mem_expand (xs : List Nat) (i : Nat) :
    i ∈ expand xs ↔ i ∈ xs ∨ ∃ j ∈ xs, i ∈ earlier j := by
  rw [expand, mem_unique, List.mem_append, List.mem_flatMap]

theorem route_decreases {i j n : Nat} (r : Route i j n) (h : i < 3983) :
    j < 3983 ∧ depth j + n ≤ depth i := by
  induction r with
  | start => exact ⟨h, by simp⟩
  | next _ e ih =>
    obtain ⟨low, drop⟩ := backward certified ih.1 e
    omega

theorem trace {xs : List Nat} {n j : Nat} (h : j ∈ visit xs n) :
    ∃ i ∈ xs, ∃ k ≤ n, Route i j k := by
  induction n generalizing j with
  | zero => exact ⟨j,h,0,Nat.le_refl 0,.start j⟩
  | succ n ih =>
    rw [visit, mem_expand] at h
    rcases h with h | ⟨m, hm, he⟩
    · obtain ⟨i,hi,k,hk,r⟩ := ih h
      exact ⟨i,hi,k,Nat.le_succ_of_le hk,r⟩
    · obtain ⟨i,hi,k,hk,r⟩ := ih hm
      exact ⟨i,hi,k+1,Nat.succ_le_succ hk,.next r he⟩

theorem arrives {xs : List Nat} {i j k : Nat} (r : Route i j k) (h : i ∈ xs) :
    j ∈ visit xs k := by
  induction r with
  | start => exact h
  | next _ he ih =>
    rw [visit, mem_expand]
    exact .inr ⟨_,ih,he⟩

theorem cumulative {xs : List Nat} {i k n : Nat} (h : i ∈ visit xs k) (le : k ≤ n) :
    i ∈ visit xs n := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [visit, mem_expand]
    exact .inl ih

-- connects: Panini.Inheritance | Panini.ScopeData | mem_iff | The 21-round lookup finds every reachable numerical source without introducing any unrelated reference.
theorem mem_iff {xs : List Nat} (h : Inside xs) (j : Nat) :
    j ∈ closure xs ↔ ∃ i ∈ xs, ∃ k, Route i j k := by
  constructor
  · intro hj
    obtain ⟨i,hi,k,_,r⟩ := trace hj
    exact ⟨i,hi,k,r⟩
  · rintro ⟨i,hi,k,r⟩
    have a := (route_decreases r (h _ hi)).2
    have b := (bounds (h _ hi)).1
    exact cumulative (arrives r hi) (by omega)

theorem valid {xs : List Nat} (h : Inside xs) : Inside (closure xs) := by
  intro j hj
  obtain ⟨i,hi,k,r⟩ := (mem_iff h j).mp hj
  exact (route_decreases r (h _ hi)).1

theorem contains (xs : List Nat) : xs ⊆ closure xs :=
  fun _ h => cumulative (k := 0) h (Nat.zero_le _)

theorem closed {xs : List Nat} (h : Inside xs) : Closed (closure xs) := by
  intro i hi j hj
  obtain ⟨a,ha,k,r⟩ := (mem_iff h i).mp hi
  exact (mem_iff h j).mpr ⟨a,ha,k+1,.next r hj⟩

theorem minimal {xs ys : List Nat} (hc : Closed ys) (hs : xs ⊆ ys) : closure xs ⊆ ys := by
  intro j hj
  obtain ⟨i,hi,k,_,r⟩ := trace hj
  have forward {a b n : Nat} (ha : a ∈ ys) (p : Route a b n) : b ∈ ys := by
    induction p with
    | start => exact ha
    | next _ he ih => exact hc _ ih _ he
  exact forward (hs hi) r

theorem nodup (xs : List Nat) : (closure xs).Nodup := unique_nodup _

theorem fixed {xs : List Nat} (h : Inside xs) (j : Nat) :
    j ∈ closure (closure xs) ↔ j ∈ closure xs :=
  ⟨fun hj => minimal (closed h) (by exact fun _ hx => hx) hj, fun hj => contains _ hj⟩

/-- The actual citations of a successful explanation. An unsuccessful
request yields the empty list. No synthetic rule number is added. -/
def mentions (stem : String) (d : Words.Case) (k : Nat) : List Catalog.Ref :=
  (Record.explain stem d k).flatMap fun xs => xs.flatMap Record.Step.rules

def needed (stem : String) (d : Words.Case) (k : Nat) : List Nat :=
  closure ((mentions stem d k).map Catalog.ordinal)

def printRefs (xs : List Nat) : List Catalog.Ref := xs.map Catalog.atOrdinal

-- connects: Panini.Record | Panini.Catalog | mentions_valid | A valid ordinal can be assigned to each actual citation in the direct-case explanation.
theorem mentions_valid {stem : String} {d : Words.Case} {k : Nat} {r : Catalog.Ref}
    (h : r ∈ mentions stem d k) : Catalog.valid r := by
  obtain ⟨xs,hx,hl⟩ := List.mem_flatMap.mp h
  obtain ⟨line,hm,hr⟩ := List.mem_flatMap.mp hl
  exact (Catalog.mem_refs r).mp ((Record.grounded hx hm).2 r hr)

theorem mapped {rs : List Catalog.Ref} (h : ∀ r ∈ rs, Catalog.valid r) :
    Inside (rs.map Catalog.ordinal) := by
  intro i hi
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
  exact (Catalog.ordinal_spec (h r hr)).1

theorem printable {xs : List Nat} (h : Inside xs) :
    (printRefs xs).map Catalog.ordinal = xs ∧ ∀ r ∈ printRefs xs, Catalog.valid r := by
  constructor
  · rw [printRefs, List.map_map]
    exact List.map_congr_left (fun i hi => (Catalog.atOrdinal_spec (h i hi)).2) |>.trans
      (List.map_id _)
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    exact (Catalog.atOrdinal_spec (h i hi)).1

-- connects: Panini.Record | Panini.Inheritance | least | Under the edition's dependency convention this is the smallest closed list containing every citation of the direct-case generator.
theorem least (stem : String) (d : Words.Case) (k : Nat) :
    let xs := (mentions stem d k).map Catalog.ordinal
    let ys := needed stem d k
    xs ⊆ ys ∧ Closed ys ∧ ys.Nodup ∧
    (∀ zs, xs ⊆ zs → Closed zs → ys ⊆ zs) ∧
    (printRefs ys).map Catalog.ordinal = ys ∧ ∀ r ∈ printRefs ys, Catalog.valid r := by
  have h : Inside ((mentions stem d k).map Catalog.ordinal) :=
    mapped (fun _ h => mentions_valid h)
  exact ⟨contains _, closed h, nodup _, fun _ hs hc => minimal hc hs, printable (valid h)⟩

-- connects: Panini.Record | Panini.ScopeData | reference_iff | Every printed source is either cited directly or witnessed by a chain from a directly cited rule.
theorem reference_iff (s : String) (d : Words.Case) (k : Nat) (r : Catalog.Ref)
    (hr : Catalog.valid r) :
    r ∈ printRefs (needed s d k) ↔
    ∃ c ∈ mentions s d k, ∃ n, Route (Catalog.ordinal c) (Catalog.ordinal r) n := by
  have h : Inside ((mentions s d k).map Catalog.ordinal) :=
    mapped (fun _ h => mentions_valid h)
  constructor
  · intro he
    have ho := List.mem_map_of_mem (f := Catalog.ordinal) he
    rw [(least s d k).2.2.2.2.1] at ho
    obtain ⟨q,hq,p⟩ := (mem_iff h _).mp ho
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
    exact ⟨c,hc,p⟩
  · rintro ⟨c,hc,p⟩
    refine List.mem_map.mpr ⟨Catalog.ordinal r, ?_, (Catalog.ordinal_spec hr).2⟩
    exact (mem_iff h _).mpr ⟨_, List.mem_map_of_mem hc, p⟩

end Panini.ReadingList
