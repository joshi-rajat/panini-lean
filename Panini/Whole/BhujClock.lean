import Panini.Whole.BhujMain
import Panini.Certified.Nonfinite

/-!
# From an episode trace to the phase of a modifying action

Use end-inclusive intervals. An independent specification compares
each episode with the principal action. The selector below compares
only the last endpoint with the beginning of the motion. A proof
that the end is maximal is needed to justify this compression.
-/

namespace Panini.Whole.Bhuj
open Batch Certified

structure Episode where
  act : Act
  who : Nat
  first : Nat
  last : Nat
  primary : Bool := true
  deriving DecidableEq, Repr

structure Block where
  head : Episode
  tail : List Episode := []
  context : List (String × Nonfinite.Scope) := []
  awaiting : List Nat := []
  tones : B183.Contour

def events (b : Block) := b.head :: b.tail

def matchesHead (e f : Episode) := f.act = e.act ∧ f.who = e.who ∧ f.first ≤ f.last

def Linked (e : Episode) : List Episode → Prop
  | [] => True
  | f :: l => f.first = e.last + 1 ∧ Linked f l

def endTick (e : Episode) : List Episode → Nat
  | [] => e.last
  | f :: l => endTick f l

def checkNext (e : Episode) : List Episode → Bool
  | [] => true
  | f :: l => f.first == e.last + 1 && checkNext f l

theorem adjacent (e : Episode) (l : List Episode) : checkNext e l = true ↔ Linked e l := by
  induction l generalizing e with
  | nil => simp [checkNext,Linked]
  | cons f l ih => simp [checkNext,Linked,ih]

def coherent (b : Block) := checkNext b.head b.tail &&
  (events b).all fun f =>
    decide (f.act = b.head.act) && f.who == b.head.who && decide (f.first ≤ f.last)

def Coherent (b : Block) :=
  Linked b.head b.tail ∧ ∀ f ∈ events b, matchesHead b.head f

theorem consistent (b : Block) : coherent b = true ↔ Coherent b := by
  simp [coherent,Coherent,adjacent,matchesHead,and_assoc,List.all_eq_true]

theorem maximum (e : Episode) (l : List Episode) (t : Nat)
    (h : Linked e l) (v : ∀ f ∈ e :: l, f.first ≤ f.last) :
    endTick e l < t ↔ ∀ f ∈ e :: l, f.last < t := by
  induction l generalizing e with
  | nil => simp [endTick]
  | cons f l ih =>
    rw [Linked] at h
    rw [endTick,ih f h.2 (fun z m => v z (.tail _ m))]
    constructor
    · intro a
      have k := a f (.head _)
      have w := v f (.tail _ (.head _))
      have p := h.1
      simp only [List.forall_mem_cons]
      exact ⟨by omega,k,fun z m => a z (.tail _ m)⟩
    · exact fun a z m => a z (.tail _ m)

def Before (x : Main) (b : Block) :=
  ∀ f ∈ events b, f.who = x.party.id ∧ f.last < x.whenHere.start

theorem compressed (x : Main) (b : Block) (h : Coherent b) :
    (b.head.who = x.party.id ∧ endTick b.head b.tail < x.whenHere.start) ↔ Before x b := by
  rw [maximum _ _ _ h.1 (fun f m => (h.2 f m).2.2)]
  exact ⟨fun ⟨p,k⟩ f m => ⟨(h.2 f m).2.1.trans p,k f m⟩,
    fun m => ⟨(m b.head (.head _)).1,fun f v => (m f v).2⟩⟩

def frequent (b : Block) := !b.tail.isEmpty
def prominent (b : Block) := (events b).all (·.primary)

def Frequent (b : Block) := 2 ≤ (events b).length

theorem repeated_iff (b : Block) : frequent b = true ↔ Frequent b := by
  cases h : b.tail <;> simp [frequent,Frequent,events,h]

def ModeOK (b : Block) :=
  b.tones.length = 2 ∧ (Frequent b → ∀ f ∈ events b, f.primary = true)

def shapeOK (b : Block) :=
  b.tones.length == 2 && (!frequent b || prominent b)

theorem mode_iff (b : Block) : shapeOK b = true ↔ ModeOK b := by
  simp only [shapeOK,Bool.and_eq_true,beq_iff_eq,ModeOK,← repeated_iff,
    prominent,List.all_eq_true,Bool.or_eq_true]
  cases frequent b <;> simp

end Panini.Whole.Bhuj
