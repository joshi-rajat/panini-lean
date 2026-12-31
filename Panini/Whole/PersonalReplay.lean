import Panini.Whole.PersonalFront
import Panini.Certified.WordEndings

/-!
# Replay the three decisions before junction

The final edit replaces only d of ad, including the zero replacement
under 7.2.90. Retain the unedited a. The front and the final letter
read the same original stem. A history stores the full two single-site
proposals, not just their rule indices.
-/

namespace Panini.Whole.Personal
open Batch Certified
open B063 (Case Count)
open B169 (Person Register Letters)
open Declension.Personal (Op Change Region replacement)
open PronounChanges

structure History where
  exponent : String
  start : Option FrontRule
  first : Letters
  last : Back
  second : Letters
  deriving DecidableEq

def history (r : Register) (x : Cell) : History :=
  ⟨suffix x,front x,(left x).data ++ ['a','d'],
    back r x,after x (back r x)⟩

def Replay (r : Register) (x : Cell) (h : History) :=
  Exponent x h.exponent ∧ Chosen r x h.first h.start ∧
    BackSpec (ask r x h.second) h.last

-- connects: Panini.Whole.PersonalEnding | Panini.Whole.PersonalFront | replay | Check the suffix, through-m proposal and final d proposal against their three local specifications.
theorem replay (r : Register) (x : Cell) (h : History) :
    Replay r x h ↔ h = history r x := by
  obtain ⟨e,f,u,b,v⟩ := h
  simp only [Replay,← exponent,chosen,last_result,history,History.mk.injEq]
  constructor
  · rintro ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩

def changedFront (h : History) : Letters := h.first.dropLast.dropLast
def changedBack (x : Cell) (h : History) := h.second.drop (beginning x.person).length

theorem pieces (r : Register) (x : Cell) (h : History) (p : Replay r x h) :
    changedFront h = (left x).data ∧ changedBack x h = 'a' :: h.last.letters := by
  rw [(replay ..).mp p]
  simp [history,changedFront,changedBack,after,List.append_assoc]

/-- Write the two disjoint pieces back in either order. -/
def install (x : Cell) (h : History) (leftFirst : Bool) :=
  let old := B169.splitM (B169.original x.person)
  let a := some (String.mk (changedFront h))
  let b := changedBack x h
  if leftFirst then B169.editRear (B169.editFront old a) b
  else B169.editFront (B169.editRear old b) a

theorem commute (x : Cell) (h : History) :
    install x h true = install x h false := B169.disjoint_edits ..

def joined (x : Cell) (h : History) :=
  let parts := install x h true
  let fixed := B169.joinParts (parts.2.take 1) parts.2.tail
  B169.joinParts (B169.joinParts parts.1 fixed) h.exponent.data

def finalNS (p : Person) : List B126.Phone :=
  match p with
  | .hearer => [.p .y,.p .u,.p .«ṣ»,.p .m,.aa,.p .n]
  | .speaker => [.p .a,.p .s,.p .m,.aa,.p .n]

def edgeNS (p : Person) : WordEndings.Edge :=
  {front := finalNS p,last := .p .s,out := finalNS p}

def spell (s : List B126.Phone) :=
  Integration.Nasal.spell (s.map Grammar.Phonemes.from126)

def reduce (x : Cell) (ys : Letters) :=
  if ys = (spell ((finalNS x.person) ++ [.p .s])).data &&
     WordEndings.dropCluster (edgeNS x.person) then
    (spell (edgeNS x.person).out).data
  else ys

theorem loss (p : Person) : WordEndings.dropCluster (edgeNS p) = true := by
  rw [WordEndings.exactDropCluster.iff_spec,WordEndings.DropClusterSpec]
  cases p <;>
    exact ⟨rfl,by unfold WordEndings.Vowel; decide,
      ⟨.p .n,rfl,by unfold WordEndings.Vowel; decide,by simp⟩,rfl⟩

def render (x : Cell) (h : History) := B169.atPause (reduce x (joined x h))


def other (r : Register) (x : Cell) :=
  B169.decline r x.person (row x.row) (number x.number)

theorem reduction (r : Register) (x : Cell) (h : History) (p : Replay r x h) :
    reduce x (joined x h) =
    (if x.row = .acc ∧ x.number = .pl then (joined x h).dropLast else joined x h) := by
  rw [(replay ..).mp p,reduce,loss]
  obtain ⟨a,c,n⟩ := x
  cases a <;> cases c <;> cases n <;> cases r <;> decide +kernel

-- connects: Panini.Whole.PersonalBack | Panini.Batch.B169 | agreement | Compare deleting d with deleting ad over both personal paradigms under the declared junction conventions.
theorem agreement (r : Register) (x : Cell) (h : History) (p : Replay r x h) :
    render x h = other r x := by
  rw [render,reduction _ _ _ p,(replay ..).mp p]
  obtain ⟨a,c,n⟩ := x
  cases a <;> cases c <;> cases n <;> cases r <;> decide +kernel

end Panini.Whole.Personal
