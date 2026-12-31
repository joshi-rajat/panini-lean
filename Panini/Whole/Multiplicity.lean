import Panini.Whole.Bracketings

/-!
# Exact multiplicity of the inflected trees

For this outer construction there is one assigned case and one
matching number. Distinguish two kinds of multiplicity. Singular
ablative gives two pause forms per tree. Different trees contribute
the same list of forms.
-/

namespace Panini.Whole.CompoundText
open Batch Grammar Nested Nominal
open B063 (Count Case)

theorem row_list (f : Frame) (e : Admits f) (n : Count) :
    test.plan.rows f (Roles.nominalCount n) = [row f] := by
  apply UniqueRow.singleton (test.nodup ..)
  intro c
  rw [test.plan.exactRows,permits,and_iff_right e]

theorem chosen {i : Input} {t : Tree} (k : Eligible i t) :
    test.plan.select (query i t) =
      [((row (target i t),t.head.number),(query i t).request (row (target i t)))] := by
  obtain ⟨b,m⟩ := (well_formed i.lexicon t (k.1.2.1.symm ▸ k.2.1)).2.1
  have p := (parse_iff _ _).mpr m
  have e := (column _ _).mpr k.2.2.1
  simp only [Construction.select,query,request,p,e,row_list _ k.2.2.2,Option.isSome_some,
    if_true,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.map_cons,
    List.map_nil,List.append_nil]

def root (i : Input) (t : Tree) := (query i t).request (row (target i t))

theorem issue_outputs {i : Input} {t : Tree} (k : Eligible i t) (s : Bool) :
    (issue s i t).map Prod.snd = (grammar s).outputs (root i t) := by
  have b := (build_iff i.lexicon i.context t _).mpr
    ⟨k.1.2.1.symm ▸ k.2.1,k.1.2.2.1,rfl⟩
  rw [issue,if_pos ((number_iff ..).mpr k.2.2.1),b]
  simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (test.plan.derive s).outputs (query i t) = _
  rw [Construction.derive,Pass.outputs_chain]
  change ((test.plan.select (query i t)).map Prod.snd).flatMap _ = _
  simp [chosen k,root]

def alternatives (i : Input) (t : Tree) :=
  if row (target i t) = .abl ∧ t.head.number = .sg then 2 else 1

theorem finishes_once {i : Input} {t : Tree} (k : Eligible i t) (s : Bool) :
    ((issue s i t).map Prod.snd).Nodup ∧ (issue s i t).length = alternatives i t := by
  have e := issue_outputs k s
  obtain ⟨b,m⟩ := (well_formed i.lexicon t (k.1.2.1.symm ▸ k.2.1)).2.1
  rw [← List.length_map (f := Prod.snd),e]
  refine ⟨Nominal.distinct ..,?_⟩
  rw [Pass.outputs,List.length_map]
  exact Nominal.multiplicity s (root i t) b t.head.number m k.2.2.1

theorem projected {i : Input} {t : Tree} (k : Analysis i t) (s : Bool) :
    shared s i = (fast i.context i.tokens).flatMap fun a =>
      (issue s i t).map fun z => ((a,z.1),z.2) := by
  rw [shared_eq,run]
  unfold List.flatMap
  apply congrArg List.flatten
  apply List.map_congr_left
  intro a m
  rw [same_issue ((analysis_iff ..).mp m) k]

-- connects: Panini.Whole.Bracketings | Panini.Whole.Nominal | multiply | Every accepted bracketing contributes one path, or two at singular ablative pause, with exactly the same spelling list for each.
theorem multiply {i : Input} {t : Tree} (k : Eligible i t) (s : Bool) :
    (shared s i).length = (compounds i.context i.tokens).length * alternatives i t := by
  rw [← (agrees i.context i.tokens).length_eq,projected k.1]
  generalize fast i.context i.tokens = ts
  induction ts with
  | nil => simp
  | cons _ ts ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      (finishes_once k s).2,ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

end Panini.Whole.CompoundText
