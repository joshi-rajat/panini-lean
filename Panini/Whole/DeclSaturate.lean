import Panini.Whole.DeclBound

/-!
# Equality in the ternary bound forces every code to occur

Remove any unused code from the enumeration. Every accepted reading
would still have a code in the shortened list, contradicting the
counting bound. We retain a witness in the actual reader output before
forgetting the lexical and number tests in order to study packed text.
-/

namespace Panini.Whole.DeclSaturate
open Batch
open DeclBound (Digits Ends Packed pack stop same_length)
open DeclListen (blocks)

def Saturated (cs : List Char) (n : Nat) :=
  ∀ ds : Digits, ds.length = n + 2 → ds.head? = some 2 → Ends ds →
    ∃ zs, Packed zs cs ds

private theorem covers {α β : Type} (xs : List α) (pool : List β) (R : α → β → Prop)
    (nd : xs.Nodup) (total : ∀ x ∈ xs, ∃ b ∈ pool, R x b)
    (unique : ∀ x ∈ xs, ∀ y ∈ xs, ∀ b, R x b → R y b → x = y)
    (size : xs.length = pool.length) (b : β) (hb : b ∈ pool) :
    ∃ x ∈ xs, R x b := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hb
  apply Classical.byContradiction
  intro missing
  have remaining : ∀ x ∈ xs, ∃ c ∈ p ++ q, R x c := by
    intro x hx
    obtain ⟨c,hc,r⟩ := total x hx
    refine ⟨c,?_,r⟩
    rw [List.mem_append]
    rcases List.mem_append.mp hc with l | t
    · exact .inl l
    rcases List.mem_cons.mp t with rfl | j
    · exact (missing ⟨x,hx,r⟩).elim
    · exact .inr j
  have le := DeclCapacity.count xs (p ++ q) R nd remaining unique
  simp only [List.length_append,List.length_cons] at le size
  omega

/-- Every permitted digit sequence has a witness accepted under the
given count, even though the packing relation alone omits that test. -/
theorem realized (m : B063.Count) (u : String) (n : Nat) (l : u.data.length = n + 2)
    (e : (blocks m true u).length = 2 * 3 ^ n)
    (ds : Digits) (len : ds.length = n + 2) (head : ds.head? = some 2) (last : Ends ds) :
    ∃ zs ∈ blocks m true u, Packed zs u.data ds := by
  refine covers (blocks m true u) (DeclCapacity.codes n) (fun zs d => Packed zs u.data d)
    (DeclListen.no_repeats ..) ?_ ?_ (e.trans (DeclCapacity.size n).symm) ds
    (DeclCapacity.contains n ds ⟨len,head,last⟩)
  · intro zs h
    obtain ⟨d,p,k⟩ := pack h
    have ne : zs ≠ [] := by
      rintro rfl
      obtain rfl := (DeclListen.empty ..).mp h
      simp at l
    have first := k rfl ne
    have ends : Ends d := (stop p).resolve_left (by rintro rfl; contradiction)
    exact ⟨d,DeclCapacity.contains n d ⟨(same_length p).trans l,first,ends⟩,p⟩
  · exact fun _ _ _ _ _ p q => DeclBound.decode p q rfl rfl

theorem full (m : B063.Count) (u : String) (n : Nat) (l : u.data.length = n + 2)
    (e : (blocks m true u).length = 2 * 3 ^ n) : Saturated u.data n := by
  intro ds len head last
  obtain ⟨zs,_,p⟩ := realized m u n l e ds len head last
  exact ⟨zs,p⟩

end Panini.Whole.DeclSaturate
