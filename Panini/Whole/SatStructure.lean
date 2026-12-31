import Panini.Whole.GovernedJoin
import Panini.Whole.SatReader

/-!
# A restored object genitive before śatṛ

Start at the reader with an unknown dependent. The source of the
participle, its earlier expressions, and the entire object history
must check. A successfully recovered genitive supplies a proposal
under 2.2.8, which 2.2.11 then excludes. No head spelling is inferred.
-/

namespace Panini.Whole.Participle
open Certified Coordination Batch Nouns
open GenitiveJoin (plans phrase Barred)
open B063 (Count)

def label (i : Object) (headKey : String) : GovernedJoin.Label :=
  {predicate := i.source.act,head := headKey,referent := i.source.who,occurrence := 1}

def request (i : Object) (key : String) (e : Entry) :=
  GovernedJoin.query (facts i) (label i key) 0 e.stem

theorem separate {i : Object} (k : i.source.independent = true) (key : String) (e : Entry) :
    plans (request i key e) = [.separate [0,1]] := by
  have s : CompoundLimits.Source (request i key e) :=
    (GovernedJoin.source ..).mpr (by exact Nat.zero_ne_one)
  have a : (head i.source).affix = .satr := by
    cases h : i.source <;> simp_all [Origin.independent,head]
  have v : (request i key e).formation = .satr := by
    simp [request,GovernedJoin.query,GovernedJoin.form,facts,a]
  have b : Barred (request i key e) :=
    .inr (.inl (.inr (.inr (.inr (.inl v)))))
  exact GenitiveJoin.blocked _ s b

def structureOK (i : Object) (key w : String) (e : Entry) (n : Count) (h : History)
    (p : Plan) :=
  valid i w (e,.gen,n) h && (plans (request i key e)).contains p

-- connects: Panini.Whole.SatReader | Panini.Whole.GovernedJoin | structure_iff | The source that permits a recovered genitive also identifies the śatṛ exclusion for the same occurrence pair.
theorem structure_iff (i : Object) (key w : String) (e : Entry) (n : Count) (h : History)
    (p : Plan) :
    structureOK i key w e n h p = true ↔
      ((e,.gen,n),h) ∈ histories i w ∧ p = .separate [0,1] := by
  rw [structureOK,Bool.and_eq_true,List.contains_iff]
  refine (and_congr_right fun a => ?_).trans (and_congr (valid_iff ..) Iff.rfl)
  have m := (every_count i w e .gen n _ h).mp ⟨a,Lexical.represents n⟩
  have u := ((form false ⟨i,e,_⟩ n .gen w).mp ⟨_,_,m⟩).2.2
  have z : i.source.independent = true := (u.2.resolve_left (by decide)).1
  rw [separate z,List.mem_singleton]

end Panini.Whole.Participle
