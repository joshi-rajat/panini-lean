import Panini.Whole.Pool
import Panini.Whole.CompoundCells

/-!
# Counting readings when even the word boundaries are missing

Lexical alternatives and meanings here are controlled test data.
Allow "devaloka" and "lokagaja" to be single dictionary entries
as well as sequences. No claim about their lexical status is assumed
outside the experiment.
-/

namespace Panini.Whole.CompoundText.Demo
open Nested Batch Certified.CompoundScope
open B063 (Count Case)

def numbers := [Count.sg,.du,.pl]
def alternatives (v : Token) := numbers.map (setNumber v)
def left := Token.mk 8 "devaloka" 8 7 102 .sg
def right := Token.mk 9 "lokagaja" 9 7 103 .sg

def moreReadings : List Nat → List (List Fact)
  | [8,3] => [[⟨0,8,8,102⟩,⟨0,3,3,103⟩,⟨1,8,3,103⟩]]
  | [1,9] => [[⟨0,1,1,101⟩,⟨0,9,9,103⟩,⟨1,1,9,103⟩]]
  | ids => readings ids

def richer : Context :=
  ⟨[(⟨3,[.connection]⟩,8),(⟨9,[.connection]⟩,1),(⟨4,[.connection]⟩,9)] ++ context.links,
    moreReadings⟩

def roles := Cases.allCases.map use

def small : Resource :=
  ⟨⟨lexicon,(words .sg).flatMap alternatives⟩,context,roles⟩

def large : Resource :=
  ⟨⟨lexicon,(left :: right :: words .sg).flatMap alternatives⟩,richer,roles⟩

def baseline : Resource :=
  ⟨⟨lexicon,(words .sg).take 2 ++ alternatives ((words .sg)[2])⟩,context,roles⟩

def structures (ns : List Count) (both : Bool) (n : Count) : List Tree :=
  let g := Tree.leaf ⟨3,"gaja",3,7,103,n⟩
  let first := if both then
    ns.map (fun k => Tree.node (.leaf ⟨8,"devaloka",8,7,102,k⟩) g)
    else []
  first ++ ns.flatMap fun k =>
    let d := Tree.leaf ⟨1,"deva",1,7,101,k⟩
    let direct := if both then
      [Tree.node d (.leaf ⟨9,"lokagaja",9,7,103,n⟩)]
      else []
    direct ++ ns.flatMap fun j =>
      let l := Tree.leaf ⟨2,"loka",2,7,102,j⟩
      [Tree.node (.node d l) g,.node d (.node l g)]

def reference (ns : List Count) (both : Bool) (w : String) : List Reading :=
  cells.flatMap fun (c,n) =>
    if (endings c n).any (fun e => "devalokagaj" ++ e == w) then
      (structures ns both n).map fun t => (t,use c,c,n)
    else []

def dual := "devalokagajābhyām"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem compare :
    parse baseline dual = reference [.sg] false dual ∧
    parse small dual = reference numbers false dual ∧
    parse large dual = reference numbers true dual := by
  decide +kernel

theorem totals :
    (parse baseline dual).length = 6 ∧ (parse small dual).length = 54 ∧
    (parse large dual).length = 72 := by
  rw [compare.1,compare.2.1,compare.2.2]
  decide +kernel

end Panini.Whole.CompoundText.Demo
