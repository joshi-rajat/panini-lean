import Panini.Whole.BhujDistinct

/-!
# Five alternatives per recurrent modifier

Compute the number of distinct continuous texts without constructing
the Cartesian product. A rejected input contributes zero. A bare
finite verb, when admitted, contributes one.
-/

namespace Panini.Whole.Bhuj

theorem once (x : Main) (bs : List Block) : (paths x bs).Nodup := by
  induction bs with
  | nil => simp only [paths]; split <;> simp
  | cons b l ih =>
    rw [paths,cross,List.Nodup,List.pairwise_flatMap]
    refine ⟨fun c _ => ?_,?_⟩
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h p => h (List.cons.inj p).2) ih
    · have n : (choices x b (next l)).Nodup :=
        List.Pairwise.filter _ (show all.Nodup by decide)
      refine n.imp ?_
      intro c k neq u mu v mv h
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp mu
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp mv
      exact neq (List.cons.inj h).1

theorem distinct (r : Scene) : (grammar.outputs r).Nodup := by
  change ((run r).map Prod.snd).Nodup
  simp only [run,List.map_map,Function.comp_def,List.Nodup,List.pairwise_map]
  exact (once r.main r.blocks).imp_of_mem fun f g h w =>
    h (unique ((paired ..).mp f) ((paired ..).mp g) w)

theorem full (x : Main) (b : Block) (e : Next) (h : Eligible x b) :
    choices x b e = menus (frequent b) := by
  have eq : choices x b e = all.filter (fun c => decide (c ∈ menus (frequent b))) := by
    apply List.filter_congr
    intro c _
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    have k := choices_iff x b e c
    rw [choices,List.mem_filter,and_iff_right (anyChoice _),and_iff_right h] at k
    exact k
  rw [eq]
  cases frequent b <;> decide

def repetitions (bs : List Block) := (bs.filter frequent).length

theorem many (x : Main) (bs : List Block) (h : Accepts x bs) :
    (paths x bs).length = 5 ^ repetitions bs := by
  induction bs with
  | nil =>
    rw [paths,principal,if_pos ((moving_iff _).mpr h.1),finite.1]
    rfl
  | cons b bs ih =>
    have k := ih ⟨h.1,fun z m => h.2 z (.tail _ m)⟩
    rw [paths,full _ _ _ (h.2 _ (.head _))]
    cases j : frequent b <;>
      simp [cross,menus,all,repetitions,j,Nat.pow_succ] at k ⊢ <;> omega

def preflight (r : Scene) :=
  admit r.main && r.blocks.all (fun b => select r.main b (suffix .gerund))

theorem preflight_iff (r : Scene) :
    preflight r = true ↔ Accepts r.main r.blocks := by
  simp [preflight,Accepts,moving_iff,List.all_eq_true,selection,Compatible,suffix]

def count (r : Scene) := if preflight r then 5 ^ repetitions r.blocks else 0

theorem number (r : Scene) :
    (grammar.outputs r).Nodup ∧ (grammar.outputs r).length = count r := by
  refine ⟨distinct r,?_⟩
  rw [count]
  split
  · rename_i h
    change ((run r).map Prod.snd).length = _
    rw [List.length_map,run,List.length_map]
    exact many _ _ ((preflight_iff _).mp h)
  · rename_i h
    have k : grammar.run r = [] := by
      apply Classical.byContradiction
      intro ne
      exact h ((preflight_iff _).mpr ((grammar.productive _).mpr ne))
    simp [Pass.outputs,k]

end Panini.Whole.Bhuj
