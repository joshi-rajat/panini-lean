import Panini.Whole.DependentInverse

/-!
# Exhausting the accusative and genitive overlap

The two analyses may start with different entries and numbers.
The result forces the same lexical entry and two different numbers.
Ordinary stems have no length bound.
-/

namespace Panini.Whole.Dependent
open Batch Nouns Unknown Capacity CaseSets
open B063 (Case Count)

def clashes : List (String × Entry) :=
  [("rājñaḥ",.alternating (.anStem .king)),
   ("śunaḥ",.alternating (.anStem .dog)),
   ("yūnaḥ",.alternating (.anStem .youth)),
   ("ātmanaḥ",.alternating (.anStem .self)),
   ("pathaḥ",.alternating (.inStem .road)),
   ("mathaḥ",.alternating (.inStem .churn))]

private theorem incompatible :
    ∀ t ∈ Collision.inventory, ∀ a ∈ codes (key t), ∀ b ∈ codes (key t),
      a.2.2.1 = .gen → b.2.2.1 ≠ .acc := by decide +kernel

private theorem no_short {w s t g f n m}
    (a : (Entry.ordinary s g,.gen,n) ∈ identify w)
    (b : (Entry.ordinary t f,.acc,m) ∈ identify w) : False := by
  obtain ⟨u,h,k⟩ := represent a
  obtain ⟨v,i,l⟩ := represent b
  rw [same i h] at l
  obtain ⟨p,p',e⟩ := List.mem_map.mp k
  obtain ⟨q,q',f⟩ := List.mem_map.mp l
  exact incompatible _ h.1 _ p' _ q' (congrArg (fun x : Reading => x.2.1) e)
    (congrArg (fun x : Reading => x.2.1) f)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
private theorem finite :
    ∀ x ∈ grid, ∀ g ∈ envelope x.1, g.2.1 = .gen →
      ∀ a ∈ envelope x.1, a.2.1 = .acc →
        g.1 = a.1 ∧ g.2.2 = .sg ∧ a.2.2 = .pl ∧ (x.1,g.1) ∈ clashes := by
  decide +kernel

private theorem witnessed :
    ∀ x ∈ clashes, (Case.gen,Count.sg) ∈ Nouns.analyze x.2 x.1 ∧
      (Case.acc,Count.pl) ∈ Nouns.analyze x.2 x.1 := by decide +kernel

-- connects: Panini.Whole.Bound | Panini.Whole.Capacity | exact_clashes | Even with unknown stems, simultaneous genitive and accusative force one lexical identity, singular genitive and plural accusative.
theorem exact_clashes (w : String) (e f : Entry) (n m : Count) :
    ((e,.gen,n) ∈ identify w ∧ (f,.acc,m) ∈ identify w) ↔
      e = f ∧ n = .sg ∧ m = .pl ∧ (w,e) ∈ clashes := by
  constructor
  · rintro ⟨g,a⟩
    have k {r c l} (x : (Entry.alternating r,c,l) ∈ identify w) :=
      finite _ (alternating x) _ (cover w g) rfl _ (cover w a) rfl
    cases e with
    | alternating _ => exact k g
    | ordinary _ _ =>
      cases f with
      | alternating _ => exact k a
      | ordinary _ _ => exact (no_short g a).elim
  · rintro ⟨rfl,rfl,rfl,h⟩
    rw [identify_iff,identify_iff]
    exact witnessed _ h

theorem six_only (w : String) :
    possible w .gen ∧ possible w .acc ↔ w ∈ clashes.map Prod.fst := by
  constructor
  · rintro ⟨⟨e,n,g⟩,⟨f,m,a⟩⟩
    exact List.mem_map.mpr ⟨_,((exact_clashes _ _ _ _ _).mp ⟨g,a⟩).2.2.2,rfl⟩
  · intro a
    obtain ⟨⟨_,e⟩,h,rfl⟩ := List.mem_map.mp a
    obtain ⟨g,b⟩ := (exact_clashes _ e e .sg .pl).mpr ⟨rfl,rfl,rfl,h⟩
    exact ⟨⟨_,_,g⟩,⟨_,_,b⟩⟩

-- connects: Panini.Whole.DependentInverse | Panini.Whole.Bound | six_words | The only case ambiguity at fixed kṛt evidence occurs under the optional object veto on six spellings.
theorem six_words (s : Bool) (d : Facts) (w : String) :
    Ambiguous s d w ↔ Exception d ∧ w ∈ clashes.map Prod.fst := by
  rw [ambiguity,six_only]

end Panini.Whole.Dependent
