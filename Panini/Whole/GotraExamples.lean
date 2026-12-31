import Panini.Whole.GotraCensure

namespace Panini.Whole.AfterVerb
open Batch Certified SentenceAccent
open B183 (Contour Tone nighata)

namespace Tests
open VerbalGroup (Request)

def prior : Calls.Prior :=
  ⟨⟨{key := "devadatta",kind := .sup},1,[]⟩,.internal⟩

def request : Request where
  verb := {key := "pacati",kind := .tin}
  action := ⟨1,.other "pac",false⟩
  before := []
  stem := [.udatta,.anudatta]
  ending := [.anudatta]
  external := {prior := [prior]}
  blame := ⟨.act,false⟩

def high : Contour := [.udatta,.anudatta]
def low : Contour := [.anudatta,.anudatta]
def sample (s : String) : Input := ⟨request,⟨s,.censure,high,.direct,.internal⟩⟩

def gotraWord := sample "gotra"
def nameWord := sample "nāma"
def otherWord := sample "pūti"

def preverb : Gati.Word := {item := .lexeme "pra",related := [1]}

def attached : Input :=
  {gotraWord with verb := {request with before := [(preverb,[.udatta])]}}

def atOpening : Input :=
  {gotraWord with noun := {gotraWord.noun with opening := .rc}}

def samplePitches (i : Input) :=
  (grammar.outputs i).map fun o => (o.1.all,o.2)

def verbHigh : List Contour := [[.udatta,.anudatta,.anudatta]]
def verbLow : List Contour := [[.anudatta,.anudatta,.anudatta]]

theorem diagnostics :
    samplePitches gotraWord = [(verbHigh,low)] ∧
    samplePitches nameWord = [(verbHigh,low),(verbHigh,high)] ∧
    samplePitches otherWord = [(verbLow,high)] ∧
    samplePitches attached = [([.udatta] :: verbLow,low)] ∧
    samplePitches atOpening = [(verbHigh,high)] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Tests

end Panini.Whole.AfterVerb
