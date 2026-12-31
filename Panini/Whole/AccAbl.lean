import Panini.Whole.AccGen

/-!
# Accusative versus ablative with no stem, gender or count

The existing list of six accusative/genitive coincidences also
describes the accusative/ablative overlap. Prove this with no
assumption of a dictionary or a bound on the length of a stem.
-/

namespace Panini.Whole.Dependent
open Batch Nouns Unknown Capacity
open B063 (Case Count)

private theorem disjoint_codes :
    ∀ t ∈ Collision.inventory, ∀ a ∈ codes (key t), ∀ b ∈ codes (key t),
      a.2.2.1 = .abl → b.2.2.1 ≠ .acc := by decide +kernel

private theorem only_open {w s t g f n m}
    (a : (Entry.ordinary s g,.abl,n) ∈ identify w)
    (b : (Entry.ordinary t f,.acc,m) ∈ identify w) : False := by
  obtain ⟨u,h,k⟩ := represent a
  obtain ⟨v,i,l⟩ := represent b
  rw [same i h] at l
  obtain ⟨p,p',e⟩ := List.mem_map.mp k
  obtain ⟨q,q',f⟩ := List.mem_map.mp l
  exact disjoint_codes _ h.1 _ p' _ q' (congrArg (fun x : Reading => x.2.1) e)
    (congrArg (fun x : Reading => x.2.1) f)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
private theorem focused :
    ∀ x ∈ grid, ∀ b ∈ envelope x.1, b.2.1 = .abl →
      ∀ a ∈ envelope x.1, a.2.1 = .acc →
        b.1 = a.1 ∧ b.2.2 = .sg ∧ a.2.2 = .pl ∧ (x.1,b.1) ∈ clashes := by
  decide +kernel

private theorem both_rows :
    ∀ x ∈ clashes, (Case.abl,Count.sg) ∈ Nouns.analyze x.2 x.1 ∧
      (Case.acc,Count.pl) ∈ Nouns.analyze x.2 x.1 := by decide +kernel

theorem ablative_clashes (w : String) (e f : Entry) (n m : Count) :
    ((e,.abl,n) ∈ identify w ∧ (f,.acc,m) ∈ identify w) ↔
      e = f ∧ n = .sg ∧ m = .pl ∧ (w,e) ∈ clashes := by
  constructor
  · rintro ⟨b,a⟩
    have k {r c l} (x : (Entry.alternating r,c,l) ∈ identify w) :=
      focused _ (alternating x) _ (cover w b) rfl _ (cover w a) rfl
    cases e with
    | alternating _ => exact k b
    | ordinary _ _ =>
      cases f with
      | alternating _ => exact k a
      | ordinary _ _ => exact (only_open b a).elim
  · rintro ⟨rfl,rfl,rfl,h⟩
    rw [identify_iff,identify_iff]
    exact both_rows _ h

theorem triple {w : String} {e f : Entry} {n m : Count}
    (a : (f,.acc,m) ∈ identify w) :
    (e,.abl,n) ∈ identify w ↔ (e,.gen,n) ∈ identify w := by
  have k := (ablative_clashes w e f n m).trans (exact_clashes w e f n m).symm
  simpa [a] using k

end Panini.Whole.Dependent
