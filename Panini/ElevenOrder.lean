import Panini.Orientation
import Panini.Derivation.ElevenLayout

/-!
# Extending the two possible orientations at eleven cuts

Here the budget for repeated positions can reach twelve. Even then,
an entire missing group of single representatives would require at
least thirteen repetitions. For yaM we count h, jh and two or three
voiceless stops outside the group. Each of the other three groups has
at least four forced repetitions outside it as well.
-/

namespace Panini.ElevenOrder
open Derivation.ElevenLayout
variable {xs : List Sound} {ms : List Nat}

private theorem representative (ok : Represents xs ms) (short : xs.length ≤ 54)
    (ds more : List Sound) (nd : (ds ++ more).Nodup) (enough : 13 ≤ (ds ++ more).length)
    (repeats : ∀ x ∈ more, ¬ Single xs x) :
    ∃ x ∈ ds, Single xs x := by
  apply Classical.byContradiction
  intro missing
  have ht := length_le_of_repeats sounds_drop_last_nodup
    (fun x _ => covers_sounds ok.realizes x) nd (by
      intro x hx
      rcases List.mem_append.mp hx with mem | mem
      · exact fun one => missing ⟨x,mem,one⟩
      · exact repeats x mem)
  rw [List.length_dropLast, sounds_length] at ht
  omega

/-- At least one member of the voiceless stop set must occur exactly once. -/
private theorem ends (ok : Represents xs ms) (few : ms.length ≤ 11)
    (short : xs.length ≤ 54) :
    (∃ x ∈ decode .a 4, Single xs x) ∧
    (∃ x ∈ decode .kh 12, Single xs x) := by
  have force : ∀ x ∈ [Sound.h,.jh,.v,.r], ¬ Single xs x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h_must_repeat ok.realizes
    · exact jh_repeats ok few
    · exact vr_repeat ok few (by decide)
    · exact vr_repeat ok few (by decide)
  exact ⟨representative ok short _ _ (by decide) (by decide) force,
    representative ok short _ _ (by decide) (by decide) force⟩

private theorem middles (ok : Represents xs ms) (few : ms.length ≤ 11)
    (short : xs.length ≤ 54) :
    (∃ x ∈ decode .y 7, Single xs x) ∧
    (∃ x ∈ decode .jh 10, Single xs x) := by
  have stops : ∃ ds : List Sound, (ds = [.k,.p] ∨ ds = [.c,.«ṭ»,.t]) ∧
      ∀ x ∈ ds, ¬ Single xs x := by
    rcases stops_repeat ok few with kp | ct
    · exact ⟨_,.inl rfl,kp⟩
    · exact ⟨_,.inr rfl,ct⟩
  obtain ⟨ds, choices, rep⟩ := stops
  have first : ∀ x ∈ [Sound.h,.jh] ++ ds, ¬ Single xs x := by
    intro x hx
    rcases List.mem_append.mp hx with mem | mem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact h_must_repeat ok.realizes
      · exact jh_repeats ok few
    · exact rep _ mem
  have second : ∀ x ∈ [Sound.h,.v,.r] ++ ds, ¬ Single xs x := by
    intro x hx
    rcases List.mem_append.mp hx with mem | mem
    · rcases List.mem_cons.mp mem with rfl | vr
      · exact h_must_repeat ok.realizes
      · exact vr_repeat ok few vr
    · exact rep _ mem
  constructor
  · apply representative ok short (decode .y 7) _ _ _ first <;>
      rcases choices with rfl | rfl <;> decide
  · apply representative ok short (decode .jh 10) _ _ _ second <;>
      rcases choices with rfl | rfl <;> decide

-- coverage: 1.1.71 | dichotomy | For eleven cuts and at most 54 sound occurrences the four classes aC, yaM, jhaŚ and khaY still have single representatives in one of two orders.
-- connects: Panini.Orientation | Panini.Derivation.ElevenLayout | dichotomy | Forced repetitions under the minimal cut count extend the ordering dichotomy to a budget of twelve repeats.
theorem dichotomy (ok : Represents xs ms) (few : ms.length ≤ 11) (short : xs.length ≤ 54) :
    ∃ vowel middle voiced voiceless : Sound, vowel ∈ decode .a 4 ∧ middle ∈ decode .y 7 ∧
      voiced ∈ decode .jh 10 ∧ voiceless ∈ decode .kh 12 ∧
      Single xs vowel ∧ Single xs middle ∧ Single xs voiced ∧ Single xs voiceless ∧
        ((xs.idxOf vowel < xs.idxOf middle ∧ xs.idxOf middle < xs.idxOf voiced ∧ xs.idxOf voiced < xs.idxOf voiceless) ∨
        (xs.idxOf vowel > xs.idxOf middle ∧ xs.idxOf middle > xs.idxOf voiced ∧ xs.idxOf voiced > xs.idxOf voiceless)) := by
  obtain ⟨⟨vowel,hv,sv⟩, ⟨voiceless,hk,sk⟩⟩ := ends ok few short
  obtain ⟨⟨middle,hm,sm⟩, ⟨voiced,hj,sj⟩⟩ := middles ok few short
  exact ⟨vowel,middle,voiced,voiceless,hv,hm,hj,hk,sv,sm,sj,sk,
    Orientation.order ok.realizes hv hm hj hk sv sm sj sk⟩

end Panini.ElevenOrder
