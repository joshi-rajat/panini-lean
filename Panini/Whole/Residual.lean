import Panini.Whole.GovernedJoin

/-!
# Residual genitives under a specified head

Each graph edge gives the governor and semantic demands for a
particular dependent token. A proposal needs a *single* suitable edge.
Information cannot be borrowed from another governor or dependent.
Use the ordinary genitive compound route with no separate part or
selection analysis, no further head restrictions and distinct referents.
-/

namespace Panini.Whole.Residual
open Batch Certified Coordination CompoundLimits
open CaseAssignment (Graph Related)
open CaseOptions (Content Dependency Relational)
open B063 (Count)

abbrev Edges := List (Dependency Nat × Nat)

def focus (links : Edges) (d h : Nat) : Graph (Dependency Nat) :=
  ⟨d,links.filter fun p => p.1.head == h⟩

def Connects (links : Edges) (d h : Nat) :=
  ∃ x, (x,d) ∈ links ∧ x.head = h ∧ Relational x

def genitive (links : Edges) (d h : Nat) (n : Count) :=
  CaseOptions.residue (Cases.canonical (focus links d h) n .gen)

theorem genitive_iff (links : Edges) (d h : Nat) (n : Count) :
    genitive links d h n = true ↔ Connects links d h := by
  simp [genitive,CaseOptions.exactResidue.iff_spec,CaseOptions.residueSpec,
    Cases.reads_iff,Cases.canonical,CaseAssignment.Reads,B063.readSupIff,Related,
    focus,Connects,and_assoc]

def Intrinsic (cs : List Content) :=
  ∀ x ∈ cs, x = .stem ∨ x = .gender ∨ x = .measure ∨ x = .number

def plain (cs : List Content) (n : Count) :=
  CaseOptions.plain (Cases.canonical cs n .nom)

theorem plain_iff (cs : List Content) (n : Count) : plain cs n = true ↔ Intrinsic cs := by
  rw [plain,CaseOptions.exactPlain.iff_spec,CaseOptions.plainSpec,Cases.reads_iff]
  exact and_iff_left rfl

theorem exclusive (links : Edges) (d h : Nat) (n m : Count) (g : genitive links d h n = true) :
    ∃ x, (x,d) ∈ links ∧ x.head = h ∧ plain x.demands m = false := by
  obtain ⟨x,e,a,b⟩ := (genitive_iff ..).mp g
  refine ⟨x,e,a,Bool.eq_false_iff.mpr fun p => ?_⟩
  have r := (plain_iff ..).mp p .connection b.1
  simp at r

def words (l r : String) : Gen :=
  {pair := ⟨⟨0,l,some .gen⟩,⟨1,r,some .nom⟩,[(1,0)]⟩}

theorem permissions (l r : String) :
    GenitiveJoin.plans (words l r) = [.separate [0,1],.join .tatpurusa [0,1]] := by
  have s : Source (words l r) := by simp [Source,Supported,words]
  have b : ¬GenitiveJoin.Barred (words l r) := by
    simp [GenitiveJoin.Barred,Restricted,GenitiveJoin.Present,GenitiveJoin.Place,words]
  have f : ¬GenitiveJoin.Forced (words l r) := by simp [GenitiveJoin.Forced,words]
  have w : ¬GenitiveJoin.Withheld (words l r) := by simp [GenitiveJoin.Withheld,words]
  have a := (GenitiveJoin.general_iff _).mpr s
  have j := mt (GenitiveJoin.bar_iff _ s).mp b
  have k := mt (GenitiveJoin.force_iff _ s).mp f
  have m := mt (GenitiveJoin.withheld_iff _ s).mp w
  simp only [GenitiveJoin.plans,a,if_true,if_neg j,if_neg k,if_neg m]
  rfl

def routes (links : Edges) (l r : String) (n : Count) :=
  if genitive links 0 1 n then GenitiveJoin.plans (words l r) else []

-- connects: Panini.Certified.CaseOptions | Panini.Whole.GenitiveJoin | routes_iff | Only the demands on the specified dependent under this governor can license the ordinary genitive compound construction.
theorem routes_iff (links : Edges) (l r : String) (n : Count) (p : Plan) :
    p ∈ routes links l r n ↔ Connects links 0 1 ∧
      (p = .separate [0,1] ∨ p = .join .tatpurusa [0,1]) := by
  unfold routes
  split <;> simp_all [genitive_iff,permissions]

def family : Edges := [(⟨1,[.stem,.connection,.number]⟩,0)]

theorem example_edge : Connects family 0 1 := (genitive_iff _ _ _ .sg).mp rfl

theorem controls (n : Count) :
    genitive [(⟨2,[.connection]⟩,0),(⟨1,[.connection]⟩,2)] 0 1 n = false ∧
    genitive [(⟨1,[.stem,.number]⟩,0)] 0 1 n = false ∧
    genitive [(⟨1,[.connection,.direct .agent]⟩,0)] 0 1 n = false ∧
    genitive family 1 0 n = false ∧ genitive family 0 1 n = true := by
  cases n <;> decide

end Panini.Whole.Residual
