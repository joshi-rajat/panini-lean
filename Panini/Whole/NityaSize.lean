import Panini.Whole.NityaReader

/-!
# What optional voice can and cannot do

Both series may be licensed in one context, giving two realizations.
Choosing independently for each copy would admit two extra words.
The spelling tests below quantify over all possible input stories.
-/

namespace Panini.Whole.Nitya
open Batch
open B018 (Pada)

theorem listed_outputs (x : Request) (h : Applicable x) :
    grammar.outputs x = (series x.story.event).map (output x) := by
  classical
  change (run x).map Prod.snd = _
  rw [enumerate,if_pos h,List.map_map]
  rfl

theorem size (x : Request) :
    let ws := grammar.outputs x
    ws.Nodup ∧ ws.length ≤ 2 ∧ (ws.length = 0 ↔ ¬Applicable x) ∧
      (ws.length = 2 ↔ Applicable x ∧ x.story.event.root = .cook ∧ Spoken x.story.event) := by
  dsimp only
  by_cases h : Applicable x
  · rw [listed_outputs x h]
    by_cases b : x.story.event.root = .cook ∧ Spoken x.story.event
    · have k : series x.story.event = [.parasmai,.atmane] := by
        rw [series,if_pos ((choice _).mpr b)]
      have distinct : output x .parasmai ≠ output x .atmane := by
        intro eq
        have u (p : Pada) : read (output x p) = some (code x p) :=
          (reader ..).mpr ⟨supported x p ((voices ..).mp (by rw [k]; cases p <;> simp)),
            (value ..).symm⟩
        have a := u .parasmai
        rw [eq,u] at a
        simp [code] at a
      simp [k,h,b,distinct]
    · have a : series x.story.event ≠ [.parasmai,.atmane] := by
        rw [series,if_neg (mt (choice _).mp b)]
        split <;> first | decide | split <;> decide
      rcases alternatives x.story.event with k|k|⟨k,_⟩
      · simp [k,h,b]
      · simp [k,h,b]
      · contradiction
  · have k : grammar.outputs x = [] := by
      classical
      change (run x).map Prod.snd = []
      rw [enumerate,if_neg h]; rfl
    simp [k,h]

theorem rejected (x : Request) (w : String) (h : read w = none) :
    w ∉ grammar.outputs x := by
  intro m
  obtain ⟨_,p,k,rfl⟩ := (outputs ..).mp m
  rw [← value,inverse _ (supported _ _ k)] at h
  contradiction

theorem mixed (x : Request) (r : Root) (p q : Pada) (d : Level) (h : p ≠ q) :
    (word r p ++ word r q) ++ String.join (tailText d) ∉ grammar.outputs x := by
  apply rejected
  cases p <;> cases q <;> cases r <;> cases d <;> first | contradiction | decide

theorem twice (x : Request) (r : Root) (p : Pada) (d : Level) (h : d ≠ .bare) :
    let v := word r p ++ String.join (tailText d)
    v ++ v ∉ grammar.outputs x := by
  apply rejected
  cases d <;> cases r <;> cases p <;> first | contradiction | decide

end Panini.Whole.Nitya
