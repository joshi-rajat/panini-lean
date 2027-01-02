import Panini.Whole.DeclPitch

/-! # A low contour can exclude one of two possible actors -/
namespace Panini.Whole.DeclPitchActor
open Batch Certified SentenceAccent
open B183 (Tone Contour)
open DeclPitch (Score pitches)

def low : Contour := [.anudatta,.anudatta,.anudatta]
def high : Contour := [.udatta,.anudatta,.anudatta]

def particle (key : String) : Word := {key,kind := .nipata, link := .direct}

def score (word : String) (agent : Nat) (flat : Bool := false) (near : Bool := false) : Score where
  first := if flat then .anudatta else .udatta
  second := .anudatta
  third := .anudatta
  outer := {
    right := (if near then [] else [{key := "odanam",kind := .sup}]) ++ [{particle "eva" with sense := .emphasis}]
    omitted := [{particle word with audible := false}]
    laterVerbs := [2]
    analysis := {otherAgent := agent}}

def scene : DeclChain.Scene := ⟨DeclStory.twins,DeclStory.line⟩

def reports := DeclInfer.read (DeclInfer.trial 4) true scene.roster scene.text

def surviving (s : Score) (u : Contour) :=
  (reports.filter fun t => (pitches s false scene t.2.2).any (fun p => p.2 == u)).map
    fun t => (t.1.id,t.2.2.1)

def both := [(7,7),(8,8)]

theorem separate :
    surviving (score "ca" 7) low = [(8,8)] ∧
    surviving (score "aha" 7) low = [(7,7)] ∧
    surviving (score "ca" 8) low = [(7,7)] ∧
    surviving (score "aha" 8) low = [(8,8)] := by
  decide +kernel

theorem controls :
    surviving (score "ca" 7) high = both ∧
    surviving (score "aha" 7) high = both ∧
    surviving (score "vā" 7) low = both ∧
    surviving (score "ca" 7 true) low = both ∧
    surviving (score "aha" 7 true) low = both ∧
    surviving (score "ca" 9) low = both ∧
    surviving (score "aha" 9) low = [] := by
  decide +kernel

def causes (s : Score) := reports.map fun t =>
  let v := DeclPitch.input s false t.2.2 .place .see .sg
  (Tin.evidence v.context.analysis (Tin.actual v)).map Tin.source

theorem masked :
    causes (score "ca" 7) = [[62],[63]] ∧
    causes (score "aha" 7) = [[63],[62]] ∧
    causes (score "ca" 7 false true) = [[58,62],[58,63]] ∧
    causes (score "aha" 7 false true) = [[58,63],[58,62]] ∧
    surviving (score "ca" 7 false true) low = [] ∧
    surviving (score "aha" 7 false true) low = [] ∧
    surviving (score "ca" 7 false true) high = both ∧
    surviving (score "aha" 7 false true) high = both := by
  decide +kernel

end Panini.Whole.DeclPitchActor
