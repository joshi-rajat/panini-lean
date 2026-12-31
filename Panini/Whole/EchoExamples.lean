import Panini.Whole.EchoAmbiguity

/-! Constructed checks for the doubled address model. -/

namespace Panini.Whole.Echo.Examples
open Batch Certified WordEndings

def call := witness "cOr" "caura" .sg
def thief := call .threat
def angry := call .anger

def h : Line := [⟨.au,.high,false⟩,⟨.a,.low,false⟩]
def l : Line := [⟨.au,.low,false⟩,⟨.a,.low,false⟩]
def hp : Line := [⟨.au,.high,false⟩,⟨.a,.high,true⟩]
def lp : Line := [⟨.au,.low,false⟩,⟨.a,.high,true⟩]
def turn : Line := [⟨.au,.high,false⟩,⟨.a,.svarita,true⟩]

theorem caura :
    calls.outputs thief = [("caura",hp,l),("caura",h,lp)] ∧
    calls.outputs angry = [("caura",turn,l),("caura",h,l)] ∧
    calls.outputs {thief with preceding := [{key := "he"}]} = [] ∧
    calls.outputs (call .distress) = [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem malformed :
    (narrow "caura" (hp,lp)).length = 1 ∧
    read "caura" "caura" (hp,lp) = [] ∧
    read "caura" "caurau" (hp,l) = [] ∧
    read "caura" "caura" (l,l) = [] ∧
    read "caura" "caura" (h,h) = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def readings (c s : String) :=
  (calls.outputs (witness c s .sg .threat)).map fun (w,o) =>
    (read w w o).map Prod.fst

theorem ambiguity :
    readings "aK" "akha" = [["aK","akh"],["aK","akh"]] ∧
    readings "akh" "akha" = [["aK","akh"],["aK","akh"]] ∧
    readings "Ek" "aika" = [["Ek"],["Ek"]] ∧
    readings "aik" "aika" = [["aik"],["aik"]] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def tunes (u : Repetition.Attitude) :=
  (calls.outputs (witness "k" "ka" .sg u)).map fun o => melody o.2

theorem monosyllable :
    tunes .threat = [([.high],[.low]),([.high],[.high])] ∧
    tunes .approval = [([.svarita],[.low]),([.high],[.low])] := by
  exact ⟨rfl,rfl⟩

end Panini.Whole.Echo.Examples
