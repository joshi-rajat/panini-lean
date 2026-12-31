import Panini.Whole.StakeWord
import Panini.Whole.Ambiguity

/-!
# Which genitives can also be locatives?

Compare independently reconstructed stems, genders and counts. The
grammatical number must be dual on each side. Conversely every dual
genitive can be reread as a locative on the very same entry.
-/

namespace Panini.Whole.GenLoc
open Batch Grammar Integration Unknown Capacity Nouns
open B063 (Case Count)

private theorem ordinary :
    ∀ a ∈ Collision.inventory, ∀ b ∈ codes (key a), ∀ d ∈ codes (key a),
      b.2.2.1 = .gen → d.2.2.1 = .loc →
        b.2.2.2 = .du ∧ d.2.2.2 = .du ∧ b.1 = d.1 := by
  decide +kernel

def sameStem (e d : Entry) : Prop :=
  match e,d with
  | .ordinary s _,.ordinary t _ => s = t
  | .alternating r,.alternating q => r = q
  | _,_ => False

instance (e d : Entry) : Decidable (sameStem e d) := by
  cases e <;> cases d <;> unfold sameStem <;> infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
private theorem finite :
    ∀ x ∈ grid, ∀ g ∈ envelope x.1, g.2.1 = .gen →
      ∀ a ∈ envelope x.1, a.2.1 = .loc →
        g.2.2 = .du ∧ a.2.2 = .du ∧ sameStem g.1 a.1 := by
  decide +kernel

theorem ordinaryPair {w s t g f n m}
    (a : (Entry.ordinary s g,.gen,n) ∈ identify w)
    (b : (Entry.ordinary t f,.loc,m) ∈ identify w) :
    n = .du ∧ m = .du ∧ s = t := by
  obtain ⟨u,h,k⟩ := represent a
  obtain ⟨v,i,l⟩ := represent b
  rw [same i h] at l
  obtain ⟨⟨a1,a2,c,d⟩,ha,p⟩ := List.mem_map.mp k
  obtain ⟨⟨b1,b2,j,t'⟩,hb,q⟩ := List.mem_map.mp l
  simp [Capacity.read] at p q
  obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := p
  obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := q
  obtain ⟨u,v,r⟩ := ordinary _ h.1 _ ha _ hb rfl rfl
  exact ⟨u,v,congrArg (restore w) r⟩

-- connects: Panini.Whole.Bound | Panini.Whole.Capacity | recover | A genitive and a locative reading of one word force the same stem and dual on both sides, even before a noun is supplied.
theorem recover {w e d n m} (a : (e,Case.gen,n) ∈ identify w) (b : (d,Case.loc,m) ∈ identify w) :
    n = .du ∧ m = .du ∧ sameStem e d := by
  have k {r c l} (x : (Entry.alternating r,c,l) ∈ identify w) :=
    finite _ (alternating x) _ (cover w a) rfl _ (cover w b) rfl
  cases e with
  | alternating r => exact k a
  | ordinary s g =>
    cases d with
    | alternating r => exact k b
    | ordinary t f => exact ordinaryPair a b


theorem dual {w : String} {e d : Entry} (h : sameStem e d) :
    (e,Case.gen,Count.du) ∈ identify w ↔ (d,Case.loc,Count.du) ∈ identify w := by
  cases e <;> cases d <;> simp only [sameStem] at h
  · obtain rfl := h
    rename_i s g f
    cases a : Retroflex.base? s with
    | none => simp [identify_iff,analyze,Paradigm.analyze,a]
    | some b =>
      rw [Collision.inverse_form a,Collision.inverse_form a]
      cases g <;> cases f <;> rfl
  · obtain rfl := h
    rename_i r
    have same : Derivation.StemAlternation.forms r .gen .du =
        Derivation.StemAlternation.forms r .loc .du := by
      cases r <;> rename_i k <;> cases k <;> rfl
    have hg : (Case.gen,Count.du) ∈ B063.allCells := by decide
    have hl : (Case.loc,Count.du) ∈ B063.allCells := by decide
    simp [identify_iff,analyze,Derivation.StemAlternation.analyse,hg,hl,same]

theorem shared (s t : Bool) (e d : Entry) (i j : Nat) (w : String) :
    Stake.Form s e i .gen w ∧ Stake.Form t d j .loc w ↔
      i = 2 ∧ j = 2 ∧ sameStem e d ∧ (e,Case.gen,Count.du) ∈ identify w := by
  rw [Stake.form_iff,Stake.form_iff]
  constructor
  · rintro ⟨⟨n,h,a⟩,m,k,b⟩
    obtain ⟨rfl,rfl,f⟩ := recover a b
    exact ⟨h,k,f,a⟩
  · rintro ⟨rfl,rfl,f,a⟩
    exact ⟨⟨.du,rfl,a⟩,.du,rfl,(dual f).mp a⟩

theorem no_instrument {s t : Bool} {e d : Entry} {i j : Nat} {w : String}
    (a : Stake.Form s e i .gen w) (b : Stake.Form t d j .instr w) : False := by
  obtain ⟨n,_,h⟩ := (Stake.form_iff ..).mp a
  obtain ⟨m,_,k⟩ := (Stake.form_iff ..).mp b
  exact ((CaseSets.excluded .gen .instr).mpr (by decide)) ⟨w,⟨e,n,h⟩,d,m,k⟩

end Panini.Whole.GenLoc
