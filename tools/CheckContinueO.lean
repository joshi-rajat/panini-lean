import Panini.Whole.ContinueO

namespace Panini.Whole.ContinueO
open ProtectedO

theorem offered (q : Request) (h : Domain q) (b : Bool) :
    branch q b = if select q b then some (b,surface q b) else none := by
  rw [branch]
  split
  · rw [span_eq q b h]
    rfl
  · rfl

theorem reverse_order (q : Request) : derive q = (run q).reverse := by
  rw [derive,run]
  split
  · rename_i k
    have h := (exposed_iff _).mp k
    have f : WordContact.step (word q) (right q.next) .plain =
        (decision false).2 := (steps q h).1
    have t : WordContact.step (word q) (right q.next) .marked =
        (decision true).2 := (steps q h).2
    have a : finish q (.plain,(decision false).2) = some (false,surface q false) :=
      complete_branch q h false
    have b : finish q (.marked,(decision true).2) = some (true,surface q true) :=
      complete_branch q h true
    rw [WordContact.run,shapes q h]
    cases p : particle q.source <;>
      simp only [List.filterMap_cons,List.filterMap_nil,offered q h,select_iff q _ h,
        Permitted, p, if_true, Bool.false_eq_true, Bool.true_eq_false, if_false, true_or,false_or] <;>
      (try split) <;>
      simp only [List.map_cons,List.map_nil,List.filterMap_cons,List.filterMap_nil,
        f,t,a,b] <;> simp_all
  · rfl


/-- Taking just the first response changes which spelling is shown
exactly on a legal non-Vedic iti with a nominal address. -/
theorem first_differs (q : Request) :
    (derive q).head?.map Prod.snd ≠ (run q).head?.map Prod.snd ↔
      Domain q ∧ particle q.source = false ∧ q.next = .iti false := by
  rw [reverse_order,run]
  split
  · rename_i k
    have h := (exposed_iff _).mp k
    have ne := distinct q
    cases p : particle q.source <;>
      simp only [List.filterMap_cons,List.filterMap_nil,offered q h,select_iff q _ h,
        Permitted,p,if_true,Bool.false_eq_true,Bool.true_eq_false,if_false,true_or,false_or] <;>
      (try split) <;> simp_all [Ne.symm ne]
    rename_i _ _ hx
    rw [← hx.2]
    exact Ne.symm ne
  · rename_i k
    simp [mt (exposed_iff _).mpr k]

end Panini.Whole.ContinueO

open Panini.Whole ProtectedO

def main : IO Unit := do
  let mut n := 0
  let mut passed := 0
  let mut reversed := 0
  for next in [Next.iti false,.iti true,.idam,.atra] do
    for connected in [true,false] do
      for body in [[],[.p .v,.aa,.p .y],[.aa,.p .h],List.replicate 25 (Panini.Batch.B126.Phone.p .k)] do
        for source in [Source.particle (.p .o),.particle (.p .u),
            .nominal ⟨4,[(.call,4)]⟩ .sg false,.nominal ⟨4,[(.call,5)]⟩ .sg false,
            .nominal ⟨4,[(.call,4)]⟩ .pl false,.nominal ⟨4,[(.call,4)]⟩ .sg true] do
          let q : Request := {body,source,next,connected}
          let a := run q
          let b := ContinueO.derive q
          unless b == a.reverse do throw <| IO.userError "Different readings"
          if b != a then reversed := reversed + 1
          if !a.isEmpty then passed := passed + 1
          n := n + 1
  unless n == 192 && passed == 32 && reversed == 4 do
    throw <| IO.userError "Unexpected numbers of eligible or ambiguous requests."
  IO.println s!"Checked {n} inputs, {passed} accepted and {reversed} reversed alternatives."
