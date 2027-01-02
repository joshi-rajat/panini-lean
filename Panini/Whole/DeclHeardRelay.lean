import Panini.Whole.DeclHeard
import Panini.Whole.DeclPitchActor
import Panini.Whole.DeclRelay

/-!
# How much of a linked ambiguity does the heard pitch remove?

Use the relay with two namesakes. Every forward clause has a
potential actor 7 or 8. Keep the outside comparison agent fixed at 7,
with the supplied restrictive eva and omitted ca. A low pitch then
selects 8. An unchanged high-initial input still admits either actor.
The intervening clauses all keep their incoming contour.
-/

namespace Panini.Whole.DeclHeardRelay
open DeclRelay (q forward backward key)
open DeclPitchActor (high low score)
open DeclHeard (Observation options first build paths)
open DeclChain (exitPort join Port)

def vote (lowered : Bool) : Observation :=
  ⟨forward,score "ca" 7,if lowered then low else high⟩

def back : Observation := ⟨backward,score "ca" 7,high⟩

def again : List Bool → List Observation
  | [] => []
  | b :: bs => back :: vote b :: again bs

def exits (s : Observation) (u : Port) :=
  ((options q true s).filter (join u)).map fun z => exitPort z.2

def start (b : Bool) :=
  (first q true (vote b)).map fun t => (t.1.id,exitPort t.2.2.2)

theorem transitions :
    exits back (key 9) = [key 7,key 8] ∧
    exits (vote false) (key 7) = [key 9] ∧ exits (vote true) (key 7) = [] ∧
    exits (vote false) (key 8) = [key 9] ∧ exits (vote true) (key 8) = [key 9] ∧
    start false = [(7,key 9),(8,key 9)] ∧ start true = [(8,key 9)] := by
  decide +kernel

def count (ss : List Observation) (u : Port) := (paths q true ss u).length

theorem sum (s : Observation) (ss : List Observation) (u : Port) :
    count (s :: ss) u = ((exits s u).map (count ss)).sum := by
  simp only [count,paths,List.length_flatMap,List.length_map,exits,List.map_map,
    Function.comp_def]

theorem suffixes (bs : List Bool) : count (again bs) (key 9) = 2^(bs.count false) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨a,c,d,e,f,_⟩ := transitions
    rw [again,sum,a]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [sum,sum]
    cases b <;> simp [c,d,e,f,ih,Nat.pow_succ,Nat.mul_two]

theorem total (b : Bool) (bs : List Bool) :
    (build q true (vote b) (again bs)).1 = 2^((b :: bs).count false) := by
  obtain ⟨_,_,_,_,_,h,t⟩ := transitions
  let weight := fun z : Nat × Port => count (again bs) z.2
  have k : (build q true (vote b) (again bs)).1 = ((start b).map weight).sum := by
    rw [(DeclHeard.correct ..).1]
    simp only [DeclHeard.read,List.length_flatMap,List.length_map,start,List.map_map,
      Function.comp_def,weight,count]
  rw [k]
  cases b <;> simp [h,t,weight,suffixes,Nat.pow_succ,Nat.mul_two]

end Panini.Whole.DeclHeardRelay
