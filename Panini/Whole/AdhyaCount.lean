import Panini.Whole.AdhyaLanguage

/-!
# A sharp eight-reading bound

The bare and suffixed nouns have different numbers of vowel nuclei.
Once the contour is fixed, at most two degrees can be present.
-/

namespace Panini.Whole.Adhya
open Batch
open Nitya (Level)

def Small (ls : List Level) :=
  ls = [] ∨ ls = [.bare] ∨ ls = [.more] ∨ ls = [.most] ∨ ls = [.more,.most]

theorem small (a : Bool) (x : Input) : Small (options a x) := by
  have f (l k : Level) (h : l ∈ options a x) (j : k ∈ options a x) :
      count x.quality l = count x.quality k :=
    ((options_iff ..).mp h).2.2.2.2.symm.trans ((options_iff ..).mp j).2.2.2.2
  have bound (g : Level → Bool) (b : ∀ l k, l ∈ levels.filter g → k ∈ levels.filter g →
      count x.quality l = count x.quality k) : Small (levels.filter g) := by
    have j := b .bare .more
    have k := b .bare .most
    cases e : x.quality <;> cases c : g .bare <;> cases d : g .more <;> cases t : g .most <;>
      simp [Small,levels,c,d,t,e,count] at j k ⊢ <;> contradiction
  rw [options,shared,List.filter_filter] at *
  exact bound _ f

theorem distinct_options (a : Bool) (x : Input) : (options a x).Nodup := by
  rw [options,shared]
  exact List.Pairwise.filter _ (List.Pairwise.filter _ (show levels.Nodup by decide))

theorem counts (a : Bool) (x : Input) :
    (options a x).length ∈ [0,1,2] ∧
    ((options a x).length = 2 ↔ Qualified x .more ∧ Qualified x .most) := by
  rw [← options_iff a,← options_iff a]
  rcases small a x with e|e|e|e|e <;> rw [e] <;> decide

theorem number (a : Bool) (x : Input) :
    let ws := (grammar a).outputs x
    ws.Nodup ∧ ws.length ∈ [0,1,2,4,8] ∧
    (ws.length = 8 ↔
      Qualified x .more ∧ Qualified x .most ∧ Naya.Eligible x.command ∧
      (¬Naya.Special x.command ∧ ¬Naya.Internal x.command ∧ Naya.Word x.command) ∧
      (x.command.pre = .pra ∨ x.command.pre = .pari)) := by
  dsimp only
  by_cases h : Naya.Eligible x.command
  · have n : (Naya.series x.command).Nodup := by
      rcases Naya.alternatives x.command with e|e|e <;> rw [e] <;> decide
    rw [language a x h,product,← Naya.two]
    refine ⟨distinct _ _ _ _ (distinct_options ..) n,?_⟩
    rw [← and_assoc (a := Qualified x .more),← (counts a x).2]
    simp only [h,true_and]
    have y := (counts a x).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at y
    rcases Naya.alternatives x.command with e|e|e <;>
      rcases y with f|f|f <;> cases b : x.command.pre <;>
        rw [e,f] <;> decide
  · have k : (grammar a).outputs x = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro w j
      obtain ⟨_,_,_,z,_⟩ := (outputs ..).mp j
      exact h z.2.1
    simp [k,h]

end Panini.Whole.Adhya
