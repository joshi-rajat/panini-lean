import Panini.Whole.Stake

/-!
# Detecting a change of interpretation in the final word

Restrict attention to the two object cases. If a raw count is
known, even allowing different lexical entries cannot turn the
genitive into the accusative at a common spelling. At an unknown
count there is a complete list of exceptions.
-/

namespace Panini.Whole.Stake
open Batch Nouns Certified.Genitives
open B063 (Case Count)

def Form (s : Bool) (e : Entry) (k : Nat) (c : Case) (w : String) :=
  w ∈ (inflect s).outputs ⟨e,c,k⟩

theorem form_iff (s : Bool) (e : Entry) (k : Nat) (c : Case) (w : String) :
    Form s e k c w ↔ ∃ n, Nominal.Numbered k n ∧ (e,c,n) ∈ Unknown.identify w := by
  simp only [Form,Nouns.reverse,Unknown.identify_iff]

theorem intersection (s t : Bool) (e d : Entry) (k j : Nat) (w : String) :
    Form s e k .gen w ∧ Form t d j .acc w ↔
      e = d ∧ k = 1 ∧ 3 ≤ j ∧ (w,e) ∈ Dependent.clashes := by
  rw [form_iff,form_iff]
  constructor
  · rintro ⟨⟨n,a,b⟩,m,i,h⟩
    obtain ⟨rfl,rfl,rfl,q⟩ := (Dependent.exact_clashes ..).mp ⟨b,h⟩
    exact ⟨rfl,a,i,q⟩
  · rintro ⟨rfl,a,i,q⟩
    obtain ⟨b,h⟩ := (Dependent.exact_clashes w e e .sg .pl).mpr ⟨rfl,rfl,rfl,q⟩
    exact ⟨⟨.sg,a,b⟩,.pl,i,h⟩

theorem separate {s t : Bool} {e d : Entry} {k : Nat} {w : String}
    (a : Form s e k .gen w) (b : Form t d k .acc w) : False := by
  obtain ⟨_,h,m,_⟩ := (intersection ..).mp ⟨a,b⟩
  omega

theorem one_of_two {f : Frame} {c : Case} (m : Choice f c) : c = .gen ∨ c = .acc :=
  m.2.imp And.left And.left

theorem unique {s t : Bool} {f g : Frame} {e d : Entry} {k : Nat} {w : String} {c j : Case}
    (a : Realized s f e k c w) (b : Realized t g d k j w) : c = j := by
  obtain ⟨p,i⟩ := (surface ..).mp a
  obtain ⟨q,h⟩ := (surface ..).mp b
  rcases one_of_two p with rfl|rfl <;> rcases one_of_two q with rfl|rfl
  · rfl
  · exact (separate i h).elim
  · exact (separate h i).elim
  · rfl

-- connects: Panini.Whole.Stake | Panini.Whole.AccGen | cross | Two transactional interpretations with different cases can coincide exactly on the listed six spellings and only with a singular and a plural.
theorem cross (s t : Bool) (f g : Frame) (e d : Entry) (k j : Nat) (w : String) :
    Realized s f e k .gen w ∧ Realized t g d j .acc w ↔
      DivObject f ∧ Keeps f ∧ DivObject g ∧ Opens g ∧
      e = d ∧ k = 1 ∧ 3 ≤ j ∧ (w,e) ∈ Dependent.clashes := by
  rw [surface,surface,genitive,accusative,← intersection s t]
  exact ⟨fun ⟨⟨⟨p,q⟩,a⟩,⟨h,i⟩,b⟩ => ⟨p,q,h,i,a,b⟩,
    fun ⟨p,q,h,i,a,b⟩ => ⟨⟨⟨p,q⟩,a⟩,⟨h,i⟩,b⟩⟩

end Panini.Whole.Stake
