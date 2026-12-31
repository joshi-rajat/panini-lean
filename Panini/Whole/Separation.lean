import Panini.Whole.Source
import Panini.Derivation.CaseDomains

/-!
# Relative separation and event references

The coordinate model by itself compares distances only. The designation
model also distinguishes the two participants and checks the dependency
head. Compare both for arbitrary coordinates, links and earlier marks.
-/

namespace Panini.Whole.Separation
open Batch Designation Source Derivation.CaseDomains
open Certified.CaseAssignment (Unexpressed Expression)
open B063 (Count)
open Certified.Designations (Head)

def expression (m : Mark) : Expression :=
  let who := match m.atSlot.role with
    | .source => Certified.CaseAssignment.Role.source
    | .other r => Arguments.role r
  ⟨⟨m.atSlot.event,m.atSlot.participant,who⟩,some m.via⟩

theorem slot (m : Mark) (i x : Nat) :
    (expression m).slot = ⟨i,x,.source⟩ ↔ m.atSlot = source i x := by
  rcases m with ⟨⟨e,p,r⟩,v⟩
  cases r with
  | source => simp [expression,source]
  | other r => cases r <;> simp [expression,source,Arguments.role]

structure Motion where
  event : Nat
  mover : Nat
  reference : Nat
  first : Nat
  last : Nat
  startRef : Nat
  endRef : Nat
  links : List (Nat × Head)
  earlier : List Mark := []

def request (a : Motion) (e : Nouns.Entry) (k : Nat) : Input Data :=
  let before := if a.first = a.startRef then [a.reference] else []
  let after := if a.last = a.endRef then [a.reference] else []
  let t := Certified.Designations.Track.mk a.event a.mover before after
  ⟨⟨⟨a.event,a.links,a.reference⟩,.breakContact [t]⟩,a.earlier.map expression,e,k⟩

def prior (a : Motion) :=
  case? ⟨a.event,.separation,a.mover,a.reference⟩
    (motion a.event a.mover a.reference a.first a.last a.startRef a.endRef) a.earlier

theorem free (a : Motion) (e : Nouns.Entry) (k : Nat) :
    Unexpressed (arg plan (request a e k) .source) ↔ Free a.earlier a.event a.reference := by
  simp only [Unexpressed,request,arg,plan,List.forall_mem_map,slot,Free]
  constructor
  · intro f m h s
    have u := f m h s
    cases q : m.via <;> simp [expression,q] at u ⊢
  · intro f m h s
    simp [expression,f m h s]

def Separate (a : Motion) :=
  (a.reference,Head.action a.event) ∈ a.links ∧ a.reference ≠ a.mover ∧
    a.first = a.startRef ∧ a.last ≠ a.endRef

theorem measured (a : Motion) (e : Nouns.Entry) (k : Nat) :
    Supports (request a e k).facts ↔ Separate a := by
  by_cases u : a.first = a.startRef <;> by_cases v : a.last = a.endRef <;>
    simp [Supports,request,Separate,InScope,u,v]

theorem prior_iff (a : Motion) :
    prior a = some .abl ↔ a.first = a.startRef ∧ a.last ≠ a.endRef ∧
      Free a.earlier a.event a.reference := by
  rw [prior,relative_separation]
  simp

-- connects: Panini.Derivation.CaseDomains | Panini.Whole.Source | aligned | The distance computation and the source-role path to an actual ablative agree exactly after checking dependency and distinct participant identity.
theorem aligned (s : Bool) (a : Motion) (e : Nouns.Entry) (k : Nat) (n : Count)
    (h : Nominal.Numbered k n) (w : String) :
    (∃ y z t, ((.source,y,(.abl,n),z,t),w) ∈ (derive plan s).run (request a e k)) ↔
      prior a = some .abl ∧ (a.reference,Head.action a.event) ∈ a.links ∧
      a.reference ≠ a.mover ∧ (e,.abl,n) ∈ Unknown.identify w := by
  rw [Designation.inverse,prior_iff]
  change (Supports (request a e k).facts ∧ _ = _) ∧ _ ↔ _
  rw [measured,CaseFor,free]
  simp only [Separate,Arguments.row,plan,arg,request,h]
  simp [and_comm,and_left_comm,and_assoc]

def start : Motion := ⟨8,1,2,5,7,5,9,[(2,.action 8)],[]⟩

theorem controls :
    let same := {start with mover := 2}
    let noun := {start with links := [(2,.noun 8)]}
    let words := fun a => (derive plan false).outputs (request a (.ordinary "grāma" .masc) 1)
    prior start = some .abl ∧ words start = ["grāmāt","grāmād"] ∧
    prior same = some .abl ∧ words same = [] ∧
    prior noun = some .abl ∧ words noun = [] ∧
    words {start with endRef := 7} = [] ∧
    words {start with earlier := [⟨source 8 2,.ting⟩]} = ["grāmaḥ"] := by decide +kernel

end Panini.Whole.Separation
