import Panini.Whole.EchoPair
import Panini.Whole.Unknown

/-!
# One predication covering distinct referents, 8.1.4

An observation relates one proposed predication to one referent.
Keep the identity of that predication even when two have the same
spoken predicate. Repeated rows neither add a second referent nor
license adding the coverage of unrelated predications together.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.4.htm
-/

namespace Panini.Whole.Vipsa
open Certified Repetition

structure Key where
  id : Nat
  relation : Relation
  predicate : String
  deriving DecidableEq

structure Scene where
  targets : List Nat
  records : List (Key × Nat)

def Many (xs : List Nat) := ∃ i ∈ xs, ∃ j ∈ xs, j ≠ i

def Covers (x : Scene) (k : Key) :=
  (k.relation = .action ∨ k.relation = .quality) ∧ Many x.targets ∧
  ∀ j ∈ x.targets, (k,j) ∈ x.records

def extent (x : Scene) (k : Key) :=
  (x.records.filter (fun y => y.1 == k)).map Prod.snd

theorem extent_iff (x : Scene) (k : Key) (j : Nat) :
    j ∈ extent x k ↔ (k,j) ∈ x.records := by
  simp [extent,List.mem_map]

def site (x : Scene) (k : Key) (f : Form) (d : List String) : Repetition.Context :=
  {form := f,category := .sup,extension := x.targets,covered := extent x k,
    relation := k.relation,degree := d}

def withDegree (f : Form) (d : List String) := {f with ending := d ++ f.ending}

theorem local_rule (x : Scene) (k : Key) (f : Form) (d : List String) (r : Result) :
    repeatedActs ⟨site x k f d,r⟩ = true ↔ Covers x k ∧ r = repeatForm (withDegree f d) := by
  simp [exactRepeatedActs.iff_spec,RepeatedActsSpec,Nitya,Distribution,site,
    extent_iff,Covers,Many,← repeat_iff,withDegree]

def accepts (x : Scene) (k : Key) (f : Form) (d : List String) (p : Echo.Pair) :=
  let unit := withDegree f d
  repeatedActs ⟨site x k f d,p.copies⟩ &&
    Echo.valid ⟨4,unit,[]⟩ unit p

theorem accepted (x : Scene) (k : Key) (f : Form) (d : List String) (p : Echo.Pair) :
    accepts x k f d p = true ↔ Covers x k ∧ p = Echo.pair (withDegree f d) := by
  simp only [accepts,Bool.and_eq_true,local_rule,Echo.accepted,Echo.presentation]
  simp [Echo.scope,and_assoc]
  intro _
  exact fun h => by rw [h]; rfl


/-- It suffices to enumerate keys witnessed at just the first target. -/
def atTarget (x : Scene) (j : Nat) :=
  Unknown.unique ((x.records.filter (fun y => y.2 == j)).map Prod.fst)

def pivot (x : Scene) := x.targets.head?.toList.flatMap (atTarget x)

theorem necessary {x : Scene} {k : Key} (h : Covers x k) : k ∈ pivot x := by
  obtain ⟨_,⟨j,a,_⟩,f⟩ := h
  cases v : x.targets with
  | nil => simp [v] at a
  | cons i js =>
    have t := f i (by simp [v])
    simp [pivot,v,atTarget,List.mem_map,t]

theorem distinct (x : Scene) : (pivot x).Nodup := by
  unfold pivot
  cases x.targets.head? with
  | none => simp
  | some i =>
    rw [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact Unknown.nodup _

def generate (x : Scene) (f : Form) (d : List String) :=
  let p := Echo.pair (withDegree f d)
  ((pivot x).filter fun k => accepts x k f d p).map fun k => (k,p)

theorem complete (x : Scene) (f : Form) (d : List String) (k : Key) (p : Echo.Pair) :
    (k,p) ∈ generate x f d ↔ Covers x k ∧ p = Echo.pair (withDegree f d) := by
  simp [generate,List.mem_map,accepted,eq_comm (a := Echo.pair _)]
  exact ⟨fun ⟨_,⟨_,h⟩,rfl,j⟩ => ⟨h,j⟩,fun ⟨h,j⟩ => ⟨_,⟨necessary h,h⟩,rfl,j⟩⟩

end Panini.Whole.Vipsa
