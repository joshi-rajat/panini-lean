import Panini.Certified.Sibilants
import Panini.Certified.Consonants
import Panini.Whole.RuGrammar

/-!
# Visarga before a hard word onset

Follow the right word through the same 46-phone interface as Ru.
All lexical exceptions and compounds are outside this edge.
-/

namespace Panini.Whole.Khar
open Batch Certified
open B126 (Phone)
open Sibilants (Letter)

inductive Class where
  | other | ordinary | hiss | back | lip
  deriving Repr, DecidableEq

def group : Phone → Class
  | .p .k | .p .kh => .back
  | .p .p | .p .ph => .lip
  | .p .t | .p .th | .p .c | .p .ch | .p .«ṭ» | .p .«ṭh» => .ordinary
  | .p .«ś» | .p .«ṣ» | .p .s => .hiss
  | _ => .other

theorem inventory (p : Phone) :
    (Ru.zone (some p) = .hard ↔ group p ≠ .other) ∧
    (Sibilants.Khar (.plain p) ↔ group p ≠ .other) ∧
    (Sibilants.Shar (.plain p) ↔ group p = .hiss) ∧
    (Sibilants.Back (.plain p) ↔ group p = .back) ∧
    (Sibilants.Lip (.plain p) ↔ group p = .lip) := by
  rw [← Sibilants.khar_iff,← Sibilants.shar_iff,← Sibilants.back_iff,← Sibilants.lip_iff]
  cases p with
  | p x => cases x <;> decide
  | _ => decide

structure Window where
  right : Phone
  next : Option Phone := none
  deriving Repr, DecidableEq

def Window.cls (i : Window) := group i.right
def Window.cluster (i : Window) := i.next.any (fun p => group p == .hiss)

inductive Mark where
  | dental | keep | back | lip
  deriving Repr, DecidableEq

def letter : Mark → Letter
  | .dental => Sibilants.lit .s
  | .keep => .visarga
  | .back => .jihvamuliya
  | .lip => .upadhmaniya

def contact (i : Window) (m : Mark) : Sibilants.Contact :=
  {Sibilants.propose .visarga (.plain i.right) (letter m) with after := i.next.map Letter.plain}

theorem follows (i : Window) (m : Mark) :
    Sibilants.NextShar (contact i m) ↔ i.cluster = true := by
  simp [Sibilants.NextShar,contact,Window.cluster]
  cases i.next <;> simp [fun p => (inventory p).2.2.1]


theorem is_hard (i : Window) : Sibilants.Khar (.plain i.right) ↔ i.cls ≠ .other :=
  (inventory _).2.1

theorem is_hiss (i : Window) : Sibilants.Shar (.plain i.right) ↔ i.cls = .hiss :=
  (inventory _).2.2.1

theorem is_back (i : Window) : Sibilants.Back (.plain i.right) ↔ i.cls = .back :=
  (inventory _).2.2.2.1

theorem is_lip (i : Window) : Sibilants.Lip (.plain i.right) ↔ i.cls = .lip :=
  (inventory _).2.2.2.2

theorem keep (i : Window) (m : Mark) : Sibilants.Same (contact i m) ↔ m = .keep := by
  simp only [Sibilants.Same,Sibilants.Output,contact,Sibilants.propose,
    Sibilants.Pieces.mk.injEq,List.cons.injEq,and_true]
  cases m <;> decide

theorem edit (i : Window) (m n : Mark) :
    Sibilants.Output (contact i m) (letter n) ↔ m = n := by
  simp only [Sibilants.Output,contact,Sibilants.propose,Sibilants.Pieces.mk.injEq,
    List.cons.injEq,and_true]
  cases m <;> cases n <;> decide

theorem origin (i : Window) (m : Mark) : Sibilants.FromH (contact i m) :=
  ⟨rfl,rfl,rfl⟩

end Panini.Whole.Khar
