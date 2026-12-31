import Panini.Whole.GroupContrast
import Panini.Whole.TinSamples

namespace Panini.Whole.VerbalGroup
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

/-! Constructed probes before external sandhi. High tones placed
on a prefix and an ending are test data, independent of attestation. -/

namespace Tests

def before (w : Word) : Calls.Prior := ⟨⟨w,0,[]⟩,.internal⟩

def reproach : Word :=
  {key := "pūti",kind := .sup,link := .direct,sense := .censure}

def request : Input where
  head := {key := "viśata",motion := true,kind := .tin,lakara := .lot,person := .addressee,number := .plural}
  prefixes := [("pra",[.udatta])]
  stem := [.anudatta,.anudatta]
  ending := [.udatta]
  external := {prior := [before (Tin.Tests.cue "hanta")],right := [reproach]}
  blame := ⟨.act,true⟩

def actual (i : Input) := (grammar.outputs i).map Pitches.all

def a : List Contour := [[.anudatta],[.anudatta,.anudatta,.anudatta]]
def b : List Contour := [[.anudatta],[.anudatta,.anudatta,.udatta]]
def c : List Contour := [[.udatta],[.anudatta,.anudatta,.anudatta]]

theorem history : actual request = [a,b,a,c] := by rfl

theorem attained : Triple request := by
  let x : Pitches := ⟨[a.headD []],[.anudatta,.anudatta],[.anudatta]⟩
  let y : Pitches := ⟨[b.headD []],[.anudatta,.anudatta],[.udatta]⟩
  let z : Pitches := ⟨[c.headD []],[.anudatta,.anudatta],[.anudatta]⟩
  have u : grammar.outputs request = [x,y,x,z] := rfl
  unfold Triple
  rw [u]
  exact ⟨x,by simp,y,by simp,z,by simp,by decide +revert,by decide +revert,by decide +revert⟩

def softPrefix := {request with prefixes := [("pra",[.anudatta])]}
def softVerb := {request with ending := [.anudatta]}
def singularSense := {request with blame := ⟨.act,false⟩}
def protect := {request with external := {request.external with
  prior := [before (Tin.Tests.cue "hanta"),before (Tin.Tests.cue "yat")]}}
def praise := {request with external := {request.external with
  prior := [before (Tin.Tests.cue "bhṛśa" .praise),before (Tin.Tests.cue "hanta")]}}

theorem controls :
    actual softPrefix = [a,b,a,a] ∧ actual softVerb = [a,c,a,c] ∧
    actual singularSense = [a,a] ∧ actual protect = [a,b] ∧ actual praise = [a,a] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Tests

end Panini.Whole.VerbalGroup
