import Panini.Whole.HiSentence

namespace Panini.Whole.CausalHi
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

namespace Tests

def word (s : String) : Calls.Prior := ⟨⟨{key := s,kind := .sup},0,[]⟩,.internal⟩

def reason : Term :=
  {word := {key := "vadati",kind := .tin},gap := [word "matta"],
   pitch := [.udatta,.anudatta,.anudatta],side := .reason}

def consequence : Term :=
  {word := {key := "vipunāti",kind := .tin},gap := [word "pāpman",word "enam"],
   pitch := [.anudatta,.udatta,.anudatta,.anudatta],side := .consequence}

def context : Context := {start := [word "anṛta"]}
def exampleTerms := [reason,consequence]
def sample := sites context exampleTerms
def small := sites context [reason,{consequence with pitch := nighata consequence.pitch}]

def protectedContext : Context :=
  {start := [⟨⟨{key := "yat",kind := .nipata,link := .direct},0,[]⟩,.internal⟩]}

def address : Calls.Prior := ⟨⟨{key := "deva",kind := .sup,vocative := true},1,[]⟩,.internal⟩

theorem readings :
    contours hi sample =
     [[reason.pitch,consequence.pitch],
      [reason.pitch,nighata consequence.pitch],
      [nighata reason.pitch,consequence.pitch]] := by rfl

theorem counts :
    count hi sample = 3 ∧ count hi small = 2 ∧
    count hi (sites protectedContext exampleTerms) = 1 := by
  exact ⟨rfl,rfl,rfl⟩

theorem all_low :
    ¬ Joint hi sample [nighata reason.pitch,nighata consequence.pitch] ∧
    Joint hi small [nighata reason.pitch,nighata consequence.pitch] := by
  rw [← exact,← exact,readings]
  have k : contours hi small =
      [[reason.pitch,nighata consequence.pitch],
       [nighata reason.pitch,nighata consequence.pitch]] := by rfl
  rw [k]
  decide

def withGap (ws : List Calls.Prior) := sites context [reason,{consequence with gap := ws}]

theorem gap_controls :
    count hi (withGap []) = 0 ∧ count hi (withGap [address]) = 0 ∧
    count hi (withGap [word "enam",address]) = 3 ∧
    count hi (withGap [{address with opening := .rc}]) = 3 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem invalid :
    count hi (sites context [reason]) = 0 ∧
    count hi (sites context [reason,reason]) = 0 ∧
    count hi (sites context [reason,{consequence with opening := .sloka}]) = 0 ∧
    count hi (sites context [reason,{consequence with side := .independent}]) = 0 ∧
    count hi (sites context [reason,{consequence with word := {consequence.word with
      kind := .sup}}]) = 0 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Tests

end Panini.Whole.CausalHi
