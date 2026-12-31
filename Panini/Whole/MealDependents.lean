import Panini.Whole.UniqueRow
import Panini.Whole.MealJoin
import Panini.Whole.EndToEnd

/-!
# Recovering the two genitive tails before the word junctions

The place is denoted by kta. The agent and the object have no prior
expression and remain in the same predicate's list of dependents.
Both genitives therefore come from the independent locus grant.
-/

namespace Panini.Whole.Meal
open Batch Grammar Nominal Certified Dependent
open B063 (Case Count)
open CaseAssignment (Role Slot)
open Construction (Before)

def eater (a : Event) : Slot := ⟨a.id,a.actor,.agent⟩
def dish (a : Event) : Slot := ⟨a.id,a.food,.object⟩

def governor (a : Event) : Group :=
  {head := {affix := .kta,reversed := ['a','t'],root := "bhuj"},
   slots := [eater a,dish a],locus := assignment.result == .locus,
   marks := [⟨⟨a.id,a.site,.locus⟩,some .krt⟩]}

theorem together (a : Event) : Together (governor a) (eater a) (dish a) := by
  simp [Together,Live,governor,CaseAssignment.Unexpressed,eater,dish]

theorem independent_head (a : Event) : Independent (governor a) := ⟨rfl,.inr rfl⟩

theorem either_genitive (a : Event) (t : Slot) (p : t = eater a ∨ t = dish a) (c : Case) :
    Dependent.Row (focus (governor a) t) c ↔ c = .gen := by
  obtain ⟨h,k⟩ := (double (together a)).mpr (independent_head a)
  rcases p with rfl|rfl
  · exact restored_only h.1 (independent_head a) c
  · exact restored_only k.1 (independent_head a) c

abbrev Noun := Construction.Input Facts

def person (a : Event) (k : Nat) : Noun :=
  ⟨focus (governor a) (eater a),"devadatta",.masc,k⟩

def rice (a : Event) (k : Nat) : Noun :=
  ⟨focus (governor a) (dish a),"odana",.masc,k⟩

def Only (i : Noun) :=
  ∀ c, Dependent.Row i.context c ↔ c = .gen

theorem person_only (a : Event) (k : Nat) : Only (person a k) :=
  either_genitive _ _ (.inl rfl)

theorem rice_only (a : Event) (k : Nat) : Only (rice a k) :=
  either_genitive _ _ (.inr rfl)

theorem only_rows (i : Noun) (p : Only i) (n : Count) :
    test.plan.rows i.context (Roles.nominalCount n) = [.gen] := by
  have h (c : Case) : c ∈ test.plan.rows i.context (Roles.nominalCount n) ↔ c = .gen :=
    (test.plan.exactRows _ _ _).trans ((row_iff _ _ _).trans (p c))
  exact UniqueRow.singleton (test.nodup _ _) h

abbrev Limb := Before × Tail

def nouns := test.plan.before

def Proper (i : Noun) (h : Limb) :=
  (∃ b, BaseOf i.stem b) ∧ Numbered i.count h.1.1.2 ∧ h.1.1.1 = .gen ∧
    h.1.2.1 = i.request h.1.1.1 ∧
    Attached h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 ∧
    Resolved h.1.2.2.2.1 h.1.2.2.2.2 h.2

theorem proper_iff (s : Bool) (i : Noun) (p : Only i) (h : Limb) :
    h ∈ (nouns s).run i ↔ Proper i h := by
  change (h.1,h.2) ∈ (nouns s).run i ↔ _
  simp only [nouns,Construction.before_iff,Construction.Selects,Proper,row_iff,p _,and_assoc]

theorem suffix (s : Bool) (i : Noun) (p : Only i) (b : String)
    (hb : BaseOf i.stem b) (n : Count) (z : Numbered i.count n) :
    ((nouns s).run i).map Frame.spells = [b ++ underlying i.gender .gen n] := by
  have e := test.plan.before_outputs s i b n hb z
  rw [only_rows i p] at e
  simpa only [nouns,Pass.outputs,List.map_map,Function.comp_def,Frame.spells,List.map_singleton]
    using congrArg (List.map (fun t => t.base ++ t.text)) e

theorem shows (i : Noun) (p : Only i) (b : String) (hb : BaseOf i.stem b)
    (t : Limb) (v : Proper i t) : Frame.spells t = b ++ underlying i.gender .gen t.1.1.2 := by
  have h := List.mem_map_of_mem (f := Frame.spells) ((proper_iff false i p t).mpr v)
  rwa [suffix _ _ p b hb _ v.2.1,List.mem_singleton] at h

end Panini.Whole.Meal
