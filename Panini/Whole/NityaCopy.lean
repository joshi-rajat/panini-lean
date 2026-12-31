import Panini.Whole.NityaStory

/-!
# The second finite occurrence

8.1.28 cannot explain the lowered second copy here. It follows
another tiṅ word. The relevant ground is the designation āmreḍita.
The contour check is at this stage, before any outer suffix accent.
-/

namespace Panini.Whole.Nitya
open Batch Certified Repetition
open B183 (Contour nighata)

def site (x : Story) (c : Category) (f : Form) (d : List String) : Context :=
  {form := f,category := c,primary := primary x,continuous := continuous x,degree := d}

def doubling (x : Story) (c : Category) (f : Form) (d : List String)
    (k : Echo.Pair) (u : Result) :=
  Echo.valid ⟨4,f,[]⟩ f k && repeatedActs ⟨site x c f d,u⟩ &&
  k.copies.copies == u.copies

theorem copy (x : Story) {c : Category} (h : c = .tin ∨ c = .indeclinableKrt)
    (f : Form) (d : List String) (k : Echo.Pair) (u : Result) :
    doubling x c f d k u = true ↔
      Recurrent x ∧ k = Echo.pair f ∧ u = repeatForm f [] d := by
  simp only [doubling,Bool.and_eq_true,beq_iff_eq,Echo.accepted,Echo.presentation,
    exactRepeatedActs.iff_spec,RepeatedActsSpec,← repeat_iff,← recurrent]
  rcases h with rfl|rfl <;>
    simp [Echo.scope,Repetition.Nitya,Distribution,site] <;>
    exact ⟨fun z => ⟨z.1.2.1,z.1.1,z.1.2.2⟩,by rintro ⟨p,rfl,rfl⟩; exact ⟨⟨rfl,p,rfl⟩,rfl⟩⟩

def candidate (w : String) : SentenceAccent.Word := {key := w,kind := .tin}

def proposal (f : Form) (ps : List SentenceAccent.Word) (out : Contour) : SentenceAccent.Query :=
  ⟨{head := candidate f.key,left := ps},f.tones,out⟩

theorem no_default (f : Form) (out : Contour) :
    ¬SentenceAccent.DefaultAccent (proposal f [] out) ∧
    ¬SentenceAccent.DefaultAccent (proposal f [candidate f.key] out) := by
  rw [← SentenceAccent.exactFinite.iff_spec,← SentenceAccent.exactFinite.iff_spec]
  exact ⟨Bool.false_ne_true,Bool.false_ne_true⟩

def Accent (f : Form) (k : Echo.Pair) :=
  Echo.Copies ⟨4,f,[]⟩ f k ∧
  (∀ out, ¬SentenceAccent.DefaultAccent (proposal f [] out) ∧
    ¬SentenceAccent.DefaultAccent (proposal f [candidate f.key] out)) ∧
  SecondToneSpec ⟨⟨f,true⟩,k.lower⟩ ∧
  ¬MarkSpec ⟨.independent,[f,f],k.occurrences⟩

-- connects: Panini.Certified.Repetition | Panini.Certified.SentenceAccent | accent | Lower the second finite occurrence under 8.1.3 while ruling out the ordinary tiṅ mechanism on both words.
theorem accent (f : Form) : Accent f (Echo.pair f) := by
  refine ⟨(Echo.presentation ..).mpr ⟨by simp [Echo.scope],by simp,rfl⟩,no_default f,
    (exactSecondTone.iff_spec _).mp ?_,?_⟩
  · simp [secondTone,Echo.pair]
  · simp [← exactMark.iff_spec,mark]

end Panini.Whole.Nitya
