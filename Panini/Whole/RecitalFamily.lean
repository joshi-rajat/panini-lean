import Panini.Whole.Recital

/-!
# What changes under joint treatment of vocalic ṛ and ḷ?

The candidate and the representative are listed sounds. At this
resolution an unmarked citation grants the sound itself, plus any
additional readings of 1.1.69. No affix, u marking or t boundary.
Accent, duration and nasalization on a candidate do not enter this
comparison. The cited sound is given its usual quantity by the caller.
-/

namespace Panini.Whole.Recital
open Certified Technical Initial

def expands (x : Sound) (q : Phone) (duration : Nat) :=
  x == q.sound || familyRun ⟨phone x duration,.citation,[],none,none,q⟩

def rep := liquidRepresentative

theorem normalized (x : Sound) : rep (rep x) = rep x := by cases x <;> rfl

theorem equal_rep (x z : Sound) :
    (rep x = rep z) ↔ (x = z ∨ (x = .«ṛ» ∧ z = .«ḷ») ∨ (x = .«ḷ» ∧ z = .«ṛ»)) := by
  by_cases a : x = .«ḷ»
  · subst x; cases z <;> decide
  by_cases b : z = .«ḷ»
  · subst z; cases x <;> decide
  have eq (x : Sound) (h : x ≠ .«ḷ») : rep x = x := by
    cases x <;> first | rfl | contradiction
  simp [eq x a,eq z b,a,b]

set_option maxHeartbeats 3000000 in
theorem family_table :
    ∀ x ∈ decode .a 6, ∀ z ∈ sounds,
      savarnaWithVarttika x z = true ↔ rep x = rep z := by decide +kernel

theorem expansion (x : Sound) (q : Phone) (duration : Nat) :
    expands x q duration = true ↔ rep x = rep q.sound := by
  have e := family_table x
  have setEq : decode .a 6 =
      [.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au,.h,.y,.v,.r,.l] := by decide
  rw [expands,Bool.or_eq_true,beq_iff_eq,exactFamily.iff_spec]
  simp only [familySpec,← setEq,← kindred_iff,List.not_mem_nil,or_false,
    ne_eq,reduceCtorEq,not_false_eq_true,true_and,phone]
  constructor
  · rintro (rfl|⟨m,h⟩)
    · rfl
    · exact (e m _ (mem_sounds _)).mp h
  · intro h
    rcases (equal_rep ..).mp h with a|⟨a,_⟩|⟨a,_⟩
    · exact .inl a
    all_goals
      have m : x ∈ decode .a 6 := by rw [a]; decide
      exact .inr ⟨m,(e m _ (mem_sounds _)).mpr h⟩

theorem together : ∀ p ∈ inventory, denote p .«ṛ» ↔ denote p .«ḷ» := by decide +kernel

theorem exchange {p : Code} (h : p ∈ inventory) {x z : Sound} (a : rep x = rep z) :
    denote p x ↔ denote p z := by
  rcases (equal_rep ..).mp a with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact together p h
  · exact (together p h).symm

-- connects: Panini.Whole.Recital | Panini.Certified.Technical | invariant | At the level of sound representatives, joint treatment changes no answer on the 41 fixed classes, even on an incorrect closing letter.
theorem invariant {p : Code} (h : p ∈ inventory) (c : Char) (q : Phone)
    (time : Sound → Nat) :
    (∃ x, rangeSpec (query p c x) ∧ expands x q (time x) = true) ↔
      c = closing p ∧ denote p q.sound := by
  simp only [exact h,expansion]
  exact ⟨fun ⟨_,a,e⟩ => ⟨a.1,(exchange h e).mp a.2⟩,fun a => ⟨_,a,rfl⟩⟩

end Panini.Whole.Recital
