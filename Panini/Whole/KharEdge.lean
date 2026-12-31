import Panini.Whole.KharThree
import Panini.Whole.RuData

/-!
# Continue the earlier final-as grammar through the hard contacts

Use the untruncated right word to compute adjacency. Retain the
intermediate spelling with visarga as well as the output of the
winning local treatment. Non-hard onsets and pause pass unchanged
through this second stage.
-/

namespace Panini.Whole.Khar.Edge
open Batch

structure Policy where
  early : Ru.Policy
  late : Rank

def next (i : Ru.Site) : Option Window :=
  if Ru.zone i.onset = .hard then
    i.onset.map fun r => ⟨r,i.right.tail.head?⟩
  else none

theorem contact {i : Ru.Site} {j : Window} (h : next i = some j) :
    Ru.zone i.onset = .hard ∧ i.onset = some j.right ∧ i.right.tail.head? = j.next := by
  unfold next at h
  split at h
  · rename_i a
    obtain ⟨r,v,rfl⟩ := Option.map_eq_some'.mp h
    exact ⟨a,v,rfl⟩
  · contradiction

theorem valid {i : Ru.Site} {j : Window} (h : next i = some j) :
    Ru.zone (some j.right) = .hard := by
  obtain ⟨a,e,_⟩ := contact h
  rwa [← e]

theorem untouched (i : Ru.Site) : next i = none ↔ Ru.zone i.onset ≠ .hard := by
  unfold next
  cases i.onset with
  | none => exact iff_of_true rfl (by decide)
  | some r =>
    by_cases h : Ru.zone (some r) = .hard <;> simp [h]

def render (i : Ru.Site) (z : Char) :=
  i.body ++ "a" ++ String.mk [z] ++ Ru.spell i.right

theorem injective (i : Ru.Site) (u v : Char) : render i u = render i v ↔ u = v := by
  constructor
  · intro h
    have e := congrArg String.data h
    simpa only [render,String.data_append,List.append_cancel_right_eq,
      List.append_cancel_left_eq,List.cons.injEq,and_true] using e
  · rintro rfl; rfl

theorem earlier (p : Ru.Policy) {i j} (h : next i = some j) :
    (Ru.grammar p).run i = [(.breath,render i 'ḥ')] := by
  simp only [Ru.grammar,Ru.schedule,(contact h).1,Ru.predicted,List.map_singleton,
    Ru.write,render,String.append_assoc]
  rfl

structure History where
  early : Ru.Treatment
  intermediate : String
  late : Option (Path × Char)

def continueAt (p : Rank) (i : Ru.Site) (t : Ru.Treatment) (u : String) :
    List (History × String) :=
  match next i with
  | none => [(⟨t,u,none⟩,u)]
  | some j =>
    if t == .breath then
      ((Khar.grammar p).run j).map fun a => (⟨t,u,some a⟩,render i a.2)
    else []

def run (p : Policy) (i : Ru.Site) :=
  ((Ru.grammar p.early).run i).flatMap fun (t,u) => continueAt p.late i t u

def Finishes (p : Rank) (i : Ru.Site) (q : History) (w : String) :=
  match next i,q.late with
  | none,none => w = q.intermediate
  | some j,some (r,z) => q.early = Ru.Treatment.breath ∧ Khar.Permits p j r z ∧ w = render i z
  | _,_ => False

def Permits (p : Policy) (i : Ru.Site) (q : History) (w : String) :=
  Ru.Permitted p.early i q.early ∧ q.intermediate = Ru.write i q.early ∧
    Finishes p.late i q w


theorem finishes (p : Rank) (i : Ru.Site) (t : Ru.Treatment) (u : String)
    (q : History) (w : String) :
    (q,w) ∈ continueAt p i t u ↔
      q.early = t ∧ q.intermediate = u ∧ Finishes p i q w := by
  obtain ⟨v,r,(_|⟨a,b⟩)⟩ := q <;> cases h : next i <;>
    simp [continueAt,Finishes,h,List.mem_map,Prod.exists,Pass.checked]
  · simp only [and_assoc]
    exact and_congr_right fun _ => and_congr_right fun e => by rw [e]
  · constructor
    · rintro ⟨rfl,_,_,_,k,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
      exact ⟨rfl,rfl,rfl,k,rfl⟩
    · rintro ⟨rfl,rfl,rfl,k,rfl⟩
      exact ⟨rfl,a.1,a.2,b,k,⟨rfl,rfl,rfl,rfl⟩,rfl⟩


theorem exact (p : Policy) (i : Ru.Site) (q : History) (w : String) :
    (q,w) ∈ run p i ↔ Permits p i q w := by
  simp only [run,List.mem_flatMap,Prod.exists,finishes]
  constructor
  · rintro ⟨_,_,h,rfl,rfl,f⟩
    obtain ⟨u,v⟩ := ((Ru.grammar _).checked ..).mp h
    exact ⟨u,v,f⟩
  · rintro ⟨u,v,f⟩
    exact ⟨_,_,((Ru.grammar _).checked ..).mpr ⟨u,v⟩,rfl,rfl,f⟩

end Panini.Whole.Khar.Edge
