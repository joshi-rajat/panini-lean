import Panini.Whole.ApproachM

/-!
# Distinct alternatives at successive boundaries

Equal widths at a site prevent an altered ending from being absorbed
by the following word. This is a statement about bare character
strings with no separators or invisible labels.
-/

namespace Panini.Whole.Approach

def prepend (b : String) (xs ys : List String) :=
  xs.flatMap fun x => ys.map (fun y => b ++ x ++ y)

theorem small_unique {xs} (h : Small xs) : xs.Nodup := by
  rcases h with ⟨_,rfl⟩|⟨_,_,rfl,_,v⟩ <;> simp_all

theorem small_width {xs} (h : Small xs) {x y : String} (u : x ∈ xs) (v : y ∈ xs) :
    x.data.length = y.data.length := by
  rcases h with ⟨_,rfl⟩|⟨_,_,rfl,h,_⟩
  · rw [List.mem_singleton.mp u,List.mem_singleton.mp v]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at u v
    rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> simp_all

theorem recover {xs} (h : Small xs) {x y : String} (u : x ∈ xs) (v : y ∈ xs)
    {b t s : String} (e : b ++ x ++ t = b ++ y ++ s) : x = y ∧ t = s := by
  have p := congrArg String.data e
  simp only [String.data_append,List.append_assoc] at p
  obtain ⟨g,k⟩ := List.append_inj (List.append_cancel_left p) (small_width h u v)
  exact ⟨String.ext g,String.ext k⟩

theorem distinct {xs ys} (b : String) (h : Small xs) (k : List.Nodup ys) :
    (prepend b xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x hx
    apply List.pairwise_map.mpr
    exact k.imp fun ne e => ne (recover h hx hx e).2
  · refine List.Pairwise.imp_of_mem ?_ (small_unique h)
    rintro x y u v ne _ m _ n e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp n
    exact ne (recover h u v e).1

theorem lengths (b : String) (xs ys : List String) :
    (prepend b xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [prepend]
  | cons x l ih =>
    unfold prepend at *
    simp [ih,Nat.succ_mul,Nat.add_comm]

def phrases (x y : Stem) (w : String) (as bs cs : List String) :=
  prepend x.body as (prepend x.body bs (prepend y.body cs [w]))

def language (x y : Stem) (b : Eti.Left) :=
  phrases x y (Eti.output b) (table x) (table y) (lastTable b)

theorem product (x y : Stem) (b : Eti.Left) :
    (language x y b).Nodup ∧
    (language x y b).length = (table x).length * ((table y).length * (lastTable b).length) := by
  exact ⟨distinct _ (small _) (distinct _ (small _) (distinct _ (lastSmall _) (by simp))),
    by simp [language,phrases,lengths]⟩

end Panini.Whole.Approach
