import Panini.Whole.RegionOrder

/-!
# When can the marked sequence distinguish two rankings?

Quantify over all permutations. The comparison needs at most seven
trial results and their edits. Rejected inputs are stable as well.
-/

namespace Panini.Whole.RegionOrder
open RegionClan

def Stable (x : Request) :=
  ∀ l, l.Perm order → ∀ r, r.Perm order → observe x l = observe x r

def Same (x : Request) (a b : Route) :=
  (Drop x a ∧ Drop x b) ∨ (¬Drop x a ∧ ¬Drop x b ∧ suffix a = suffix b)

theorem matching {x : Request} {a b : Route} (ha : Fits x a) (hb : Fits x b) :
    (edit x a).2 = (edit x b).2 ↔ Same x a b := by
  have diff (g : Route) : bare x ≠ full x g := by
    intro h
    have t := congrArg List.length h
    simp [bare,full] at t
  by_cases p : Drop x a <;> by_cases q : Drop x b <;>
    simp [edit,erase_iff ha,erase_iff hb,Same,p,q,diff,Ne.symm (diff a)]
  simp [full]

-- connects: Panini.Whole.RegionOrder | Panini.Whole.RegionClan | stable_iff | Replace the comparison of all rankings by pairwise comparison of deletion grounds and surviving suffixes.
theorem stable_iff (x : Request) :
    Stable x ↔ (0 < x.number → ∀ a b, Fits x a → Fits x b → Same x a b) := by
  constructor
  · intro stable n a b ha hb
    obtain ⟨l,p,f⟩ := (possible x a).mpr ⟨n,ha⟩
    obtain ⟨r,q,k⟩ := (possible x b).mpr ⟨n,hb⟩
    have m := stable l p r q
    rw [observe,observe,f,k] at m
    exact (matching ha hb).mp (Option.some.inj m)
  · intro h l p r q
    have d := (same_domain x p).trans (same_domain x q).symm
    unfold observe
    cases f : pick x l <;> cases k : pick x r <;> simp [f,k] at d ⊢
    exact (matching (valid f).2 (valid k).2).mpr
      (h (valid f).1 _ _ (valid f).2 (valid k).2)

def options (x : Request) := order.filter (grant x)

def constant (x : Request) :=
  x.number == 0 || (options x).all (fun a =>
    (options x).all (fun b => (edit x a).2 == (edit x b).2))

theorem constant_iff (x : Request) : constant x = true ↔ Stable x := by
  have h (a : Route) : a ∈ options x ↔ Fits x a := by
    simp [options,member,grant_iff]
  rw [stable_iff,constant,Bool.or_eq_true,beq_iff_eq]
  simp only [List.all_eq_true,h,beq_iff_eq]
  constructor
  · rintro (z|e) n a b ha hb
    · omega
    · exact (matching ha hb).mp (e a ha b hb)
  · intro f
    by_cases z : x.number = 0
    · exact .inl z
    · exact .inr fun a ha b hb =>
        (matching ha hb).mpr (f (by omega) a b ha hb)

end Panini.Whole.RegionOrder
