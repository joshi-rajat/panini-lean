import Panini.Whole.LocalWitness
import Panini.Whole.Agreement
import Panini.Whole.Context

/-!
# Replay from a case construction through either stem family

Recompute the relevant local checks on a submitted path. No search over
cases, full derivations, or alternative complete words is required.
-/

namespace Panini.Whole.Nouns
open Batch Integration Grammar Derivation.StemAlternation
open B063 (Case Count)
open Certified.Person (nominalSpec numberRun exactNominalNumber vibhakti)

def alt (r : Lexeme) (c : Case) (k : Nat) (t : Trace) (z : String) :=
  let n := t.number
  let w := merge t.graded.data
  let pre := boundary c n w
  (NumberCase.number? k == some n) && (t.source == r) &&
    (t.grammaticalCase == c) && (t.citation == B063.sup c n) &&
    (bases c n r).contains t.chosen && (grade c n t.chosen).contains t.graded &&
    (t.left == palatal pre) &&
    (t.right == (if t.citation = "sup" then locativeEnding pre else residue t.citation w)) &&
    Evidence.edge (iast (t.left ++ t.right)) t.surface && (z == t.surface)

theorem alt_iff (r : Lexeme) (c : Case) (k : Nat) (t : Trace) (z : String) :
    alt r c k t z = true ↔ ∃ n, Nominal.Numbered k n ∧
      Alternating.original r c n t ∧ z = t.surface := by
  simp only [alt,Bool.and_eq_true,beq_iff_eq,Nominal.column,List.contains_iff,
    Evidence.edge_iff,Alternating.original,and_assoc]
  constructor
  · rintro ⟨h,x,y,a,b,d,e,f,g,i⟩
    exact ⟨_,h,x,y,rfl,a,b,d,e,f,g,i⟩
  · rintro ⟨_,h,x,y,rfl,a,b,d,e,f,g,i⟩
    exact ⟨h,x,y,a,b,d,e,f,g,i⟩

def verify (s : Bool) (x : Request) (h : History) (w : String) :=
  match x.entry,h with
  | .ordinary b g,.inl t => Evidence.replay s ⟨b,g,x.cas,x.count⟩ t w
  | .alternating r,.inr t => alt r x.cas x.count t w
  | _,_ => false

theorem verify_iff (s : Bool) (x : Request) (h : History) (w : String) :
    verify s x h w = true ↔ Legal x h w := by
  rcases x with ⟨e,c,k⟩
  cases e <;> cases h <;>
    simp [verify,Legal,alt_iff,Evidence.validates,Nominal.sound_complete]

def column : Count → B018.Vacana
  | .sg => .eka | .du => .dvi | .pl => .bahu

def triplet (c : Case) := Agreement.row (.nominal (Conflict.Transfer.Trace.row c))

def labeled (i : B018.Sup) (c : Case) (n : Count) :=
  numberRun (i,column n) && Certified.Person.triad (triplet c) &&
    (triplet c).contains (.sup i)

-- coverage: 1.4.103 | labeled_iff | A number and a row recover the exact occurrence even when multiple rows share a spelling.
-- coverage: 1.4.104 | labeled_iff | Check the three members as one nominal triplet before selecting an occurrence.
theorem labeled_iff (i : B018.Sup) (c : Case) (n : Count) :
    labeled i c n = true ↔ i = Nominal.cellIndex c n := by
  have valid : vibhakti (triplet c) := Agreement.valid_row _
  simp only [labeled,Bool.and_eq_true,exactNominalNumber.iff_spec,
    Certified.Person.exactVibhakti.iff_spec,valid,and_true,List.contains_iff]
  have col : nominalSpec (i,column n) ↔ B018.numberAt i.val = column n := by
    rw [← exactNominalNumber.iff_spec,numberRun,beq_iff_eq]
  rw [col]
  simp only [triplet,Agreement.row,B018.Triplet.member,List.mem_cons,List.not_mem_nil,
    or_false,B018.Affix.sup.injEq]
  cases n <;> simp only [Nominal.cellIndex,column] <;> constructor
  all_goals first
    | (rintro ⟨h,rfl|rfl|rfl⟩ <;> simp [B018.nominalColumns] at h ⊢)
    | (rintro rfl; simp [B018.nominalColumns])

def occurrence : History → B018.Sup
  | .inl t => t.1
  | .inr t => Nominal.cellIndex t.grammaticalCase t.number

theorem indexed (x : Request) (h : History) (w : String) (n : Count)
    (k : Nominal.Numbered x.count n) (v : Legal x h w) :
    occurrence h = Nominal.cellIndex x.cas n := by
  rcases x with ⟨e,c,i⟩
  cases e <;> cases h <;> simp only [Legal] at v
  · obtain ⟨_,m,_,hm,hi,_⟩ := v.1
    obtain rfl := Construction.number_unique k hm
    exact Fin.ext (hi.trans (Nominal.recitations c n).1.symm)
  · obtain ⟨m,hm,ht,_⟩ := v
    obtain rfl := Construction.number_unique k hm
    rw [occurrence,ht.2.1,ht.2.2.1]

variable {I : Type} (p : Cases.Test I)

def replay (s : Bool) (i : Context I) (t : Path) (w : String) :=
  let c := t.1.1
  let n := t.1.2
  i.noun.check && (NumberCase.number? i.count == some n) &&
    (t.2.1 == i.ask c) && labeled (occurrence t.2.2) c n &&
    p.accept ⟨i.facts,n,c,citation t.2.2⟩ && verify s t.2.1 t.2.2 w

-- connects: Panini.Whole.LocalWitness | Panini.Whole.Alternating | replay_iff | Check submitted histories directly for either stem family, validating the case on the submitted citation.
theorem replay_iff (s : Bool) (i : Context I) (t : Path) (w : String) :
    replay p s i t w = true ↔ (t,w) ∈ (grammar p.plan s).run i := by
  rcases t with ⟨⟨c,n⟩,x,h⟩
  simp only [replay,Bool.and_eq_true,available_iff,beq_iff_eq,Nominal.column,
    labeled_iff,and_true,verify_iff,full,Eligible]
  constructor
  · rintro ⟨⟨⟨⟨⟨a,k⟩,rfl⟩,_⟩,d⟩,v⟩
    rw [issued _ _ _ _ k v] at d
    exact ⟨⟨a,k,(p.agrees _).mp d,rfl⟩,v⟩
  · rintro ⟨⟨a,k,d,rfl⟩,v⟩
    rw [issued _ _ _ _ k v]
    exact ⟨⟨⟨⟨⟨a,k⟩,rfl⟩,indexed _ _ _ _ k v⟩,(p.agrees _).mpr d⟩,v⟩

end Panini.Whole.Nouns
