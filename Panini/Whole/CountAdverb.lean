import Panini.Whole.Repetition
import Panini.Certified.Interpretation
import Panini.Certified.RootChanges

/-!
# From the issuer of a counting suffix to loss of a nominal ending

The retained general suffix of bahu still has its original issuer.
The exceptional form of eka carries the composite edit of 5.4.19.
No unrelated taddhita or compound can inherit the designation just by
having an indeclinable layer on its inside.
-/

namespace Panini.Whole.Repetition
open Certified PrefixMeanings Interpretation
open RootChanges (Host GrCase Number avyayaBase exactAvyaya)

def issuer : Edit → Option Catalog.Ref
  | .append .krtvasuc => some ⟨5,4,17⟩
  | .append .suc => some ⟨5,4,18⟩
  | .sakrtSuc => some ⟨5,4,19⟩
  | .append .dha => some ⟨5,4,20⟩
  | _ => none

def layers (prior : List Layer) (a : Edit) :=
  prior ++ [match issuer a with
    | none => Layer.other "outside repetition"
    | some r => Layer.taddhita r]

def host (prior : List Layer) (a : Edit) :=
  if classify (layers prior a) then Host.otherAvyaya else .other

theorem issued {x : Request} {a : Edit} (h : a ∈ edits x) :
    ∃ r, issuer a = some r ∧ listed r := by
  rcases (edits_iff ..).mp h with ⟨_,rfl⟩|⟨_,⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩⟩
  all_goals refine ⟨_,rfl,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,by decide,by decide⟩)))⟩

theorem classified {x : Request} {a : Edit} (h : a ∈ edits x) (p : List Layer) :
    host p a = .otherAvyaya := by
  obtain ⟨r,b,m⟩ := issued h
  have k : adverb (layers p a) := ⟨p,r,by simp [layers,b],m⟩
  rw [host,if_pos ((exactIndeclinable.iff_spec _).mpr k)]

def suppress (prior : List Layer) (a : Edit) (c : GrCase) (n : Number) :=
  avyayaBase ⟨host prior a,false,.sup c n,.luk⟩

-- connects: Panini.Certified.Interpretation | Panini.Certified.RootChanges | lost | An actual repetition edit at the outer layer removes every immediately following sup in the ordinary avyaya branch.
theorem lost {x : Request} {a : Edit} (h : a ∈ edits x)
    (p : List Layer) (c : GrCase) (n : Number) :
    suppress p a c n = true := by
  rw [suppress,exactAvyaya.iff_spec]
  exact ⟨.inr (classified h p),.inr ⟨c,n,rfl⟩,rfl⟩

def adverbs (x : Request) (p : List Layer) (c : GrCase) (n : Number) :=
  (edits x).filter fun a => suppress p a c n

theorem retained (x : Request) (p : List Layer) (c : GrCase) (n : Number) :
    adverbs x p c n = edits x :=
  List.filter_eq_self.mpr fun _ h => lost h p c n

theorem outer (p : List Layer) (a : Edit) (name : String) :
    classify (layers p a ++ [.primary name]) = false ∧
      classify (layers p a ++ [.compound name]) = false := by
  simp [classify]

end Panini.Whole.Repetition
