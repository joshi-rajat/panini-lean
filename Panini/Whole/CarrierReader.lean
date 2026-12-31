import Panini.Whole.CarrierCount

/-!
# Recover the item and suffix without guessing the register

A string identifies these two fields, even for different accepted
inputs. It need not determine the register or actual observation list.
A constructive inverse builds a complete accepted input for each
of the six spellings.
-/

namespace Panini.Whole.Carrier
open Gomati (Item)
open Lyap (Suffix)

def sample (i : Item) (v : Bool) : Input :=
  {owner := Gomati.sample i, first := GatiLyap.sample "pra",
   last := {Lyap.main with party := ⟨4,1⟩},motionId := 3,vedic := v}

def spelling (i : Item) (k : Suffix) := text i.expected (phrase k)

def read : String → Option (Item × Suffix)
  | "gomatī prakṛtya vrajati" => some (.cow,.lyap)
  | "vṛkṣavatī prakṛtya vrajati" => some (.tree,.lyap)
  | "yavamatī prakṛtya vrajati" => some (.barley,.lyap)
  | "gomatī prakṛtvā vrajati" => some (.cow,.ktva)
  | "vṛkṣavatī prakṛtvā vrajati" => some (.tree,.ktva)
  | "yavamatī prakṛtvā vrajati" => some (.barley,.ktva)
  | _ => none

theorem accepts (i : Item) (v : Bool) : Eligible (sample i v) := by
  have p : (Lyap.Suffix.lyap, "prakṛtya vrajati") ∈
      Prakrtya.run (GatiLyap.sample "pra") {Lyap.main with party := ⟨4,1⟩} false := by
    decide +kernel
  exact ⟨⟨rfl,Or.inl rfl,List.mem_cons_self⟩,⟨by simp [sample,GatiLyap.sample],by simp [sample,GatiLyap.sample]⟩,rfl,
    ((Prakrtya.exact _ _ _ _ _).mp p).1⟩

theorem retrieves (w : String) (i : Item) (k : Suffix) :
    read w = some (i,k) ↔ w = spelling i k := by
  constructor
  · unfold read
    split <;> (try simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq]) <;>
      first | (rintro ⟨rfl,rfl⟩; rfl) | simp
  · rintro rfl
    cases i <;> cases k <;> rfl

theorem inverse (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Eligible x ∧
      ∃ k, read w = some (x.owner.item,k) ∧ Allowed x k := by
  simp only [surface,retrieves,spelling,and_comm]

theorem generateBack (w : String) (i : Item) (k : Suffix) (h : read w = some (i,k)) :
    (pack (sample i true) k).2 = w ∧
    (pack (sample i true) k) ∈ run (sample i true) := by
  refine ⟨((retrieves ..).mp h).symm,?_⟩
  rw [predict _ (accepts i true)]
  cases k <;> simp [sample]

theorem completeLanguage (w : String) :
    (∃ x, w ∈ grammar.outputs x) ↔ read w ≠ none := by
  constructor
  · rintro ⟨x,a⟩
    obtain ⟨k,h,_⟩ := ((inverse x w).mp a).2
    rw [h]
    exact Option.some_ne_none _
  · intro h
    cases e : read w with
    | none => contradiction
    | some z =>
      obtain ⟨i,k⟩ := z
      exact ⟨sample i true,(inverse _ _).mpr ⟨accepts _ _,k,e,.inr rfl⟩⟩

def regular := sample .cow false

theorem examples :
    grammar.outputs regular = ["gomatī prakṛtya vrajati"] ∧
    grammar.outputs (sample .cow true) = ["gomatī prakṛtvā vrajati","gomatī prakṛtya vrajati"] ∧
    run {regular with owner := {regular.owner with records := [("go",5,.ordinary)]}} = [] ∧
    run {regular with last := {regular.last with party := ⟨4,2⟩}} = [] ∧
    run {regular with first := {regular.first with agent := 5}} = [] ∧
    run {regular with first := {regular.first with phase := 3}} = [] ∧
    run {regular with motionId := 2} = [] ∧
    read "yavavatī prakṛtya vrajati" = none := by
  decide +kernel

end Panini.Whole.Carrier
