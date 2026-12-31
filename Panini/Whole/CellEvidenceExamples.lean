import Panini.Whole.CellEvidenceNumber

/-!
# Constructed probes for the size bound

These probes test compatibility of case labels with a paradigm. In
particular, the third is intentionally lexically incoherent. It shows
why the lexical premise in the stronger number theorem is present.
The source of each case reading is documented in its original module.
-/

namespace Panini.Whole.CellEvidence
open Batch Certified Nouns
open B063 (Count Case)

def quality : Ground := .cause ⟨2,[2],.causation,.quality,[],.neuter⟩
def master : Ground := .owner ⟨1,[("स्वामिन्",1)]⟩
def artificial : Ground := .extent ⟨.far,.bare .property⟩
def near (i : Nat) : Ground := .reference ⟨1,[({lemma := "abhyāśa",scale := .near},i)]⟩
def road : Entry := .alternating (.inStem .road)

def examples : List (Ground × Entry × String) :=
  [(quality,.ordinary "śuklatva" .neuter,"śuklatvābhyām"),
   (master,.ordinary "deva" .masc,"devayoḥ"),
   (artificial,road,"pathaḥ"),(near 1,road,"pathaḥ")]

def answers := examples.map fun (g,e,w) => read g e w

theorem attained : answers = collisions.map (fun (x,y) => [x,y]) := by decide +kernel

theorem focused :
    analyze road "pathaḥ" = [(.acc,.pl),(.abl,.sg),(.gen,.sg)] ∧
    read (near 1) road "pathaḥ" = [(.abl,.sg),(.gen,.sg)] ∧
    read (near 2) road "pathaḥ" = [] := by decide +kernel

def paired (ids nouns : List Nat) : Ground :=
  .apposed ⟨⟨2,[2],.causation,.other,[],.neuter⟩,ids,nouns,"hetu",.sg⟩

theorem matched :
    rows (paired [2] []) .sg = [.gen] ∧
    rows (paired [2] [2]) .sg = [.instr,.gen] ∧
    rows (paired [3] [2]) .sg = [] := by decide +kernel

theorem different_citations :
    collisions.map (fun (x,y) => (B063.sup x.1 x.2,B063.sup y.1 y.2)) =
      [("bhyām","bhyām"),("os","os"),("śas","ṅasi"),("ṅasi","ṅas")] := by decide

end Panini.Whole.CellEvidence
