import Panini.Whole.Multiplicity
import Panini.Whole.Lexical

/-!
# Two supplied attachment patterns, one ordinary compound stem

A controlled input built from deva, loka and gaja. The denotations
and dependencies are examples for the formal interface. No frequency
or attestation claim is made for these combinations.
-/

namespace Panini.Whole.CompoundText.Demo
open Batch Nested Certified.CompoundScope
open B063 (Case Count)

def words (n : Count) : List Token :=
  [⟨1,"deva",1,7,101,.sg⟩,⟨2,"loka",2,7,102,.sg⟩,⟨3,"gaja",3,7,103,n⟩]

def readings : List Nat → List (List Fact)
  | [1,2] => [[⟨0,1,1,101⟩,⟨0,2,2,102⟩,⟨1,1,2,102⟩]]
  | [2,3] => [[⟨0,2,2,102⟩,⟨0,3,3,103⟩,⟨1,2,3,103⟩]]
  | [1,2,3] =>
    let common : List Fact := [⟨0,1,1,101⟩,⟨0,2,2,102⟩,⟨0,3,3,103⟩,⟨1,2,3,103⟩]
    [⟨1,1,2,102⟩ :: common,⟨1,1,3,103⟩ :: common]
  | _ => []

def context : Context :=
  ⟨[(⟨2,[.connection]⟩,1),(⟨3,[.connection]⟩,1),(⟨3,[.connection]⟩,2),
    (⟨4,[.connection]⟩,3)],readings⟩

def lexicon : Lexicon := ⟨Token.stem,fun _ => .masc⟩

def use : Case → Use
  | .nom => .argument 5 .agent [⟨⟨5,103,.agent⟩,some .ting⟩]
  | .acc => .argument 5 .object []
  | .instr => .argument 5 .instrument []
  | .dat => .argument 5 .recipient []
  | .abl => .argument 5 .source []
  | .gen => .relative 4
  | .loc => .argument 5 .locus []

def sample (c : Case) (n : Count) : Input :=
  ⟨lexicon,context,words n,use c,Lexical.representative n⟩

def forms (c : Case) (n : Count) := (shared false (sample c n)).map Prod.snd

theorem examples :
    forms .nom .sg = ["devalokagajaḥ","devalokagajaḥ"] ∧
    forms .acc .sg = ["devalokagajam","devalokagajam"] ∧
    forms .instr .sg = ["devalokagajena","devalokagajena"] ∧
    forms .dat .du = ["devalokagajābhyām","devalokagajābhyām"] ∧
    forms .abl .sg = ["devalokagajāt","devalokagajād","devalokagajāt","devalokagajād"] ∧
    forms .gen .pl = ["devalokagajānām","devalokagajānām"] ∧
    forms .loc .pl = ["devalokagajeṣu","devalokagajeṣu"] := by
  decide +kernel

def rejects (i : Input) := (shared false i).isEmpty

theorem bad_inputs :
    let i := sample .gen .sg
    rejects {i with count := 0} ∧ rejects {i with count := 2} ∧
    rejects {i with use := .relative 2} ∧ rejects {i with use := .relative 9} ∧
    rejects {i with lexicon := {lexicon with code := fun _ => "gaja"}} ∧
    rejects {i with tokens := (words .sg).map (fun v =>
      if v.id = 2 then {v with stem := "oka"} else v)} ∧
    rejects {i with tokens := (words .sg).map (fun v =>
      if v.id = 2 then {v with stem := "kara"} else v)} ∧
    rejects {i with tokens := (words .sg).reverse} := by
  decide +kernel

end Panini.Whole.CompoundText.Demo
