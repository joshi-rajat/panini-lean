import Panini.Batch.B165
import Panini.Certified.StemEndings

/-!
Check the consonants against the independently decoded haL class.
Use structural probes for 6.4.120, 121, 126, 150–152 and 166. The
synthetic stems isolate a phonological condition and make no claim
about lexical attestation. The code R denotes retroflex ṇ in SLP1.
-/

namespace Panini.Certified.StemEndings.Independent
open Panini.Batch

-- Verify membership in haL independently of B157, B158 and B159.
def codes := (decode .h 14).map B165.letter
set_option maxHeartbeats 1500000 in
example : (∀ c ∈ codes, c ∈ cons) ∧ (∀ c ∈ cons, c ∈ codes) ∧
    B165.letter .«ṇ» = 'R' ∧ 'R' ∈ cons ∧ 'n' ∈ cons ∧ 'N' ∈ cons ∧
    (∀ c ∈ vowels, c ∉ cons) ∧ 'M' ∉ cons ∧ 'H' ∉ cons := by decide +kernel

def ran : Perfect :=
  {entry := "raR", initial := 'r', copy := w "ra", left := w "r", nucleus := 'a',
   right := w "R", out := w "reR"}
def van := {ran with entry := "vaR", initial := 'v', copy := w "va", left := w "v", out := w "vavaR"}
def th (q : Perfect) := {q with markers := [], thal := true, itAug := true}
def y (a : Char) : YSite :=
  {bha := true, entry := "test", before := ['a'], prior := a, target := 'y', rest := ['a'],
   origin := .descendant, following := {tag := .feminineNi, taddhita := false, exposed := ['I']},
   out := ['a',a,'a']}
def yp (a : Char) := {y a with following := {exposed := w "aka"}}
def yk (a : Char) (t : Affix) := {y a with following := {tag := t, taddhita := false, exposed := ['I']}}
def n (s : String) : Nominal := {last := w s, sense := .descent, out := w s}
def cl (q : Nominal) := q.anKeep && cluster q.stem

def positive : List Bool := [
    perfectE ran, augE (th ran), inhibition van, feminine (y 'R'),
    descent (yp 'R'), extended (yk 'R' .kya), cl (n "daRqin")]
example : positive = List.replicate 7 true := by decide +kernel

example :
    perfectE {ran with markers := ['N']} ∧
    ¬perfectE {ran with copy := w "ca", initial := 'k', left := ['k'], entry := "kaR", out := w "keR"} ∧
    ¬perfectE {ran with right := w "Rq", out := w "reRq"} ∧
    ¬perfectE {ran with nucleus := 'A'} ∧ ¬perfectE {ran with out := w "rareR"} ∧
    ¬perfectE (th ran) ∧ ¬augE ran ∧ ¬augE {th ran with itAug := false} ∧
    ¬augE {th ran with lit := false} ∧ ¬augE {th ran with copy := w "ca"} ∧
    inhibition (th van) ∧ ¬inhibition {van with out := w "veR"} ∧
    ¬inhibition {ran with out := w "raraR"} ∧
    perfectE {van with out := w "veR"} := by decide +kernel

example : feminine {y 'R' with origin := .otherTad} ∧
    ¬feminine {y 'R' with origin := .base} ∧ ¬feminine (y 'a') ∧
    ¬feminine {y 'R' with rest := [], out := w "aR"} ∧
    ¬feminine {y 'R' with bha := false} ∧ ¬feminine (yk 'R' .kya) ∧
    ¬feminine (yk 'R' .cvi) ∧ ¬feminine (yk 'R' .dualShi) ∧
    ¬descent {yp 'R' with following := {exposed := w "Ayana"}} ∧
    ¬descent {yp 'R' with origin := .otherTad} ∧ ¬descent (yp 'i') ∧
    descent {yp 'R' with rest := [], out := w "aR"} ∧
    extended (yk 'R' .cvi) ∧ ¬extended (yk 'a' .kya) ∧
    ¬extended {yk 'R' .cvi with origin := .otherTad} ∧ ¬extended (yp 'R') := by decide +kernel

example : cl (n "arRin") ∧ cl (n "SaNKin") ∧ cl (n "madrin") ∧ cl (n "vajrin") ∧
    ¬cl (n "paRin") ∧ five (n "paRin") ∧
    ¬cl {n "daRqin" with out := w "daRq"} ∧
    ¬cl {n "daRqin" with following := {tag := .kha}} ∧
    ¬cl {n "daRqin" with bha := false} ∧
    ¬cl (n "daRain") ∧ ¬cl (n "daRqan") := by decide +kernel

example :
  let ph := {ran with entry := "PaR", initial := 'P', copy := w "pa", left := ['P'], out := w "PeR"}
  ¬perfectE ph ∧ special B157.phanGroup true true ph ∧
    special B157.phanGroup true true {ph with out := w "paPaR"} := by decide +kernel

end Panini.Certified.StemEndings.Independent
