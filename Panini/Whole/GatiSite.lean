import Panini.Whole.GatiRules
import Panini.Whole.PrefixStack

/-!
# Feeding the same evidence to every designation rule

Use the same analyzed word, morpheme history and governing action for
the prādi, cādi and gati tests. A sound imitation is never looked up as
a lexeme. The externally supplied root and sense are not chosen by the
result of any of the designation tests.
-/

namespace Panini.Whole.Gati
open Batch Certified.Particles
open Certified.Designations (Transition change ChangeLaw GatiStep mTerms plainTerms exactChange)

structure Word where
  item : Occurrence
  related : List Nat := []
  meaning : Meaning := .other
  sense : B017.Frame := .other
  reference : Reference := .nonSubstantial
  morph : B016.Morph := .indeclinable
  classes : List ClassRef := []
  affixes : List B016.Affix := []
  initial : Bool := false
  finalState : Bool := false

structure Site where
  word : Word
  action : Action
  before : Bool
  following : List String

def request (x : Site) : Query :=
  {item := x.word.item,action := x.action,related := x.word.related,
   meaning := x.word.meaning,reference := x.word.reference,morph := x.word.morph,
   following := x.following,classes := x.word.classes,affixes := x.word.affixes,result := []}

def spelling : Occurrence → String
  | .lexeme s | .imitation s => s

def key : Occurrence → String
  | .lexeme s => s
  | .imitation _ => ""

def token (x : Site) : Stack.Token :=
  ⟨key x.word.item,x.word.sense,x.word.reference,x.word.related⟩

def cadiCheck (x : Site) := cadi {request x with result := [.nipata]}

def Listed (x : Site) :=
  (∃ s, x.word.item = .lexeme s) ∧ (∃ i, ClassRef.cadi i ∈ x.word.classes) ∧
    x.word.reference = .nonSubstantial

theorem cadi_iff (x : Site) : cadiCheck x = true ↔ Listed x := by
  simp [cadiCheck,exactCadi.iff_spec,cadiSpec,Listed,request]

theorem is_pradi (x : Site) : Stack.Member (token x) ↔ pradi (request x) := by
  cases h : x.word.item <;>
    simp [Stack.Member,token,pradi,request,h,key,B015.pradi]

def transition (x : Site) (proposed : GatiStep) : Transition :=
  {word := key x.word.item,hasCvi := x.word.affixes.contains .cvi,
   verb := x.action.node, roots := if x.action.root == .krn then [(x.action.node,"kṛñ")] else [],
   linked := x.word.related, initial := x.word.initial,finalState := x.word.finalState,proposed}

def suffix (x : Site) := (mTerms.contains (key x.word.item))

def newState (x : Site) :=
  change (transition x (.gati (key x.word.item) (suffix x)))

def Change (x : Site) :=
  x.action.node ∈ x.word.related ∧ x.action.root = .krn ∧
    x.word.initial = false ∧ x.word.finalState = true ∧ B016.Affix.cvi ∉ x.word.affixes ∧
    ∃ s, x.word.item = .lexeme s ∧ (s ∈ plainTerms ∨ s ∈ mTerms)

theorem lex (x : Occurrence) :
    (key x ∈ plainTerms ∨ key x ∈ mTerms) ↔
      ∃ s, x = .lexeme s ∧ (s ∈ plainTerms ∨ s ∈ mTerms) := by
  cases x with
  | lexeme s => simp [key]
  | imitation s =>
    have p : "" ∉ plainTerms := by decide
    have m : "" ∉ mTerms := by decide
    simp [key,p,m]

theorem state (x : Site) (d : GatiStep) :
    change (transition x d) = true ↔
      Change x ∧ (d = .normal ∨ d = .gati (key x.word.item) (suffix x)) := by
  have k : suffix x = decide (key x.word.item ∈ mTerms) := by
    simp [Bool.eq_iff_iff,suffix]
  by_cases h : x.action.root = .krn <;>
    simp [exactChange.iff_spec,ChangeLaw,transition,h,Change,k,lex,and_assoc]

theorem optional (x : Site) :
    newState x = true ↔ Change x := by simp [newState,state]

end Panini.Whole.Gati
