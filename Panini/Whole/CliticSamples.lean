import Panini.Whole.CliticCounts
import Panini.Whole.CliticMotion
import Panini.Whole.AddressSamples

/-!
# Constructed contrasts, keeping the context and reference fixed

The example of motion treats a person as a non-path destination.
It compares the pronoun only. Apart from the two specified singulars,
example contours are synthetic inputs for testing.
-/

namespace Panini.Whole.Clitic
open Batch Certified SentenceAccent
open B183 (Contour)
open Personal (Cell)

def nominative : Calls.Prior :=
  ⟨⟨{key := "grāma",kind := .sup},5,[]⟩,.internal⟩

def call : Calls.Prior := Calls.invocation "rāma" .singular 1 ["name"]

def initial : Context := {}
def afterVerb : Context := {prior := [Calls.ordinary]}
def afterTwo : Context := {prior := [nominative,Calls.ordinary]}
def withLink (l : Link) : Context :=
  {afterTwo with following := [{key := "ca",kind := .nipata,link := l}]}

def knowing (s : Sense) : Context :=
  {afterTwo with following := [{key := "samīkṣya",sense := s,link := .mediated}]}

def movement : CaseAssignment.Clause :=
  {arg := ⟨⟨7,1,.object⟩,[]⟩,verb := ⟨7,.motion,.bodily,.finite⟩}

def demo (c : Context) (n : Nat) : Motion :=
  {facts := movement,context := c,who := .hearer,count := n,pitches := defaultPitch}

def alternatives (d : Motion) :=
  (governed Objects.plan d).map fun z => (z.1.1.1.row,z.2.1)

theorem positions :
    mode initial = .fullOnly ∧ mode afterVerb = .mandatory ∧ mode afterTwo = .optional ∧
    mode {afterTwo with opening := .rc} = .fullOnly ∧
    mode {afterTwo with anaphoric := true} = .mandatory ∧
    mode {prior := [call]} = .fullOnly ∧
    mode {prior := [nominative,call]} = .mandatory ∧
    mode {prior := [call,nominative,Calls.ordinary]} = .optional := by decide

theorem blocked :
    mode (withLink .direct) = .fullOnly ∧ mode (withLink .mediated) = .optional ∧
    mode (knowing .cognition) = .fullOnly ∧ mode (knowing .perception) = .optional := by decide

theorem choices :
    alternatives (demo initial 2) = [(.acc,"yuvām"),(.dat,"yuvābhyām")] ∧
    alternatives (demo afterVerb 2) = [(.acc,"vām"),(.dat,"vām")] ∧
    alternatives (demo afterVerb 1) = [(.acc,"tvā"),(.dat,"te")] ∧
    alternatives (demo afterTwo 2) =
      [(.acc,"vām"),(.acc,"yuvām"),(.dat,"vām"),(.dat,"yuvābhyām")] := by
  decide +kernel

theorem contrast_controls :
    let d := demo afterVerb 2
    alternatives {d with facts := {movement with traversed := [1]}} = [(.acc,"vām")] ∧
    alternatives {d with facts := {movement with
      verb := {movement.verb with wording := .omitted},purposes := [(3,7)]}} = [(.dat,"vām")] ∧
    alternatives {d with count := 0} = [] ∧ alternatives {d with pitches := fun _ => []} = [] := by
  decide +kernel

theorem singulars :
    grammar.outputs ⟨⟨.speaker,.gen,1⟩,initial,[]⟩ = [("mama",high)] ∧
    grammar.outputs ⟨⟨.hearer,.dat,1⟩,initial,[]⟩ = [("tubhyam",high)] ∧
    grammar.outputs ⟨⟨.speaker,.dat,1⟩,afterVerb,[]⟩ = [("me",[.anudatta])] ∧
    grammar.outputs ⟨⟨.hearer,.gen,1⟩,afterVerb,[]⟩ = [("te",[.anudatta])] := by
  decide +kernel

end Panini.Whole.Clitic
