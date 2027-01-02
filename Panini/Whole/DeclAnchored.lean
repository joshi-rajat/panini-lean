import Panini.Whole.DeclReferents
import Panini.Whole.DeclFew

/-!
# The singular patient constrains the next controller

In the pair plan the last clause has exactly one overt agent and
one overt object. The patient recovered in the sighting must stand
first and be singular, regardless of its role in the new event.
In this vocabulary the only remaining agent/object ambiguity
requires two duals, which excludes that singular mention.
-/

namespace Panini.Whole.DeclAnchored
open Batch Certified Grammar
open B063 (Count)
open CaseAssignment (Role)
open DeclChunk (Tag)
open DeclLine (Item)
open DeclRoster (Context)
open DeclReferents (Separated)
open DeclStory (History)
open DeclInfer (Input fill)
open Personal (Party)

variable {q : Input} {b : Bool} {r : Context} {w : String} {p p' : Party}
variable {i i' : Gomati.Item} {u n a u' n' a' : Nat} {xs ys : List Item}

private theorem count (zs : List Tag) :
    zs.countP DeclFew.direct ≤
      (zs.map Tag.role).count .agent + (zs.map Tag.role).count .object := by
  induction zs with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    rw [List.countP_cons,List.map_cons,List.count_cons,List.count_cons]
    cases hr : z.role <;> cases hn : z.num <;> simp [DeclFew.direct,hr,hn] <;> omega

private theorem one {m : Count} {str : String} {ls : DeclSpans.Line} {z : Tag}
    {zs : List Tag} (e : z.num = .sg) (h : DeclSpans.Fits m true str ls)
    (k : z :: zs ∈ DeclCore.selected (DeclFew.reduced m ls))
    (d : z.role = .agent ∨ z.role = .object) :
    (DeclCore.selected (DeclFew.reduced m ls)).length ≤ 1 := by
  have small := DeclFew.bound m ls
  have f := ((DeclCore.selected_iff ..).mp k).2
  obtain ⟨v,l,_⟩ := f.resolve_left (by decide)
  apply Decidable.byContradiction
  intro no
  have two : (DeclCore.selected (DeclFew.reduced m ls)).length = 2 := by
    split at small <;> omega
  have g := DeclFew.two_direct h two k
  rw [List.countP_cons,show DeclFew.direct z = false by simp [DeclFew.direct,e]] at g
  have t := count zs
  rw [List.map_cons,List.count_cons] at v l
  rcases d with d|d <;> simp [d] at v l g <;> omega

theorem tags (h : History (fill q p) b r w i u n a xs) :
    ∃ z zs c t m, (z :: zs,c,t,m) ∈ DeclSpans.read r.plan w ∧ z.num = .sg ∧
      (z :: zs).map Tag.role = xs.map Item.role := by
  obtain ⟨y,rfl,e⟩ := DeclReferents.replay h
  obtain ⟨_,⟨v,d⟩,j⟩ := (DeclProgram.output ..).mp e
  obtain ⟨_,_,_,zs,m,g,_,k⟩ := (DeclReplay.exact ..).mp j
  obtain ⟨l,o⟩ := DeclLexicon.recover g true
  obtain ⟨x,t,link,_⟩ := h
  have sg : y.head.focus.count = 1 := by
    rw [show y.head.focus = p from link.1]
    exact t.2.2.1.2.2.2.1
  cases zs with
  | nil => contradiction
  | cons z zs =>
    have u : Nominal.Numbered y.head.focus.count .sg := by rw [sg]; rfl
    exact ⟨z,zs,_,_,m,List.mem_filter.mpr ⟨k,(DeclLexicon.allows ..).mpr
      (by rw [l,o]; exact ⟨v,d⟩)⟩,Construction.number_unique g.1.2.2.2 u,o⟩

private theorem pair {m : Count} {ls : DeclSpans.Line} {zs : List Tag}
    (k : DeclCore.Takes (DeclGrid.grid m ls) zs)
    (d : DeclLexicon.Fits .pair (zs.map Tag.role)) :
    zs ∈ DeclCore.selected (DeclFew.reduced m ls) := by
  obtain ⟨v,t,g⟩ := d.resolve_left (by decide)
  apply (DeclFew.selected_iff ..).mpr
  refine ⟨(DeclCore.selected_iff ..).mpr ⟨k,.inr ⟨v,t,fun e => by contradiction⟩⟩,?_⟩
  intro z h
  rcases g rfl _ (List.mem_map_of_mem h) with e|e <;> simp [e]

theorem same_roles (plan : r.plan = .pair)
    (h : History (fill q p) b r w i u n a xs)
    (k : History (fill q p') b r w i' u' n' a' ys) :
    xs.map Item.role = ys.map Item.role ∧ Role.agent ∈ xs.map Item.role := by
  obtain ⟨z,zs,c,t,m,g,sg,l⟩ := tags h
  obtain ⟨y,ys',d,t',m',g',_,l'⟩ := tags k
  obtain ⟨_,str,ls,head,ne,f,_⟩ := (DeclSpans.read_iff ..).mp g
  rw [plan] at g g'
  obtain ⟨_,take,fit⟩ := (DeclGrid.reads head ne f ..).mp g
  obtain ⟨_,take',fit'⟩ := (DeclGrid.reads head ne f ..).mp g'
  have v := pair take fit
  have v' := pair take' fit'
  obtain ⟨c0,_,direct⟩ := fit.resolve_left (by decide)
  have len := one sg f v (direct rfl _ List.mem_cons_self)
  have eq : z :: zs = y :: ys' := by
    cases e : DeclCore.selected (DeclFew.reduced m ls) with
    | nil => rw [e] at v; contradiction
    | cons j js =>
      have empty : js = [] := List.length_eq_zero_iff.mp (by rw [e,List.length_cons] at len; omega)
      rw [e,empty] at v v'
      exact (List.mem_singleton.mp v).trans (List.mem_singleton.mp v').symm
  rw [← l,← l']
  exact ⟨congrArg (List.map Tag.role) eq,List.count_pos_iff.mp (by rw [c0]; decide)⟩

theorem controlled (h : History (fill q p) b r w i u n a xs)
    (j : Nat) :
    (DeclReferents.mentions xs)[j]?.map Party.id = some a ↔
      (xs.map Item.role)[j]? = some .agent := by
  obtain ⟨_,_,_,_,v,_⟩ := h
  have e := (DeclIntent.names ..).mpr ((DeclStory.replay ..).mp v).1
  rw [DeclReferents.mentions,List.getElem?_map,List.getElem?_map]
  cases k : xs[j]? with
  | none => simp
  | some z =>
    have g := DeclName.offered e (List.mem_of_getElem? k)
    change some z.focus.id = some a ↔ some z.role = some Role.agent
    rw [Option.some.injEq,Option.some.injEq]
    exact DeclGround.controller ((DeclGround.exact ..).mp g)

theorem controller (plan : r.plan = .pair) (d : Separated r)
    (h : History (fill q p) b r w i u n a xs)
    (k : History (fill q p') b r w i' u' n' a' ys) : a = a' := by
  obtain ⟨z,m⟩ := same_roles plan h k
  obtain ⟨j,t⟩ := List.mem_iff_getElem?.mp m
  have f := (controlled h j).mpr t
  rw [(DeclReferents.fixed d h k).2] at f
  rw [z] at t
  exact Option.some.inj (f.symm.trans ((controlled k j).mpr t))

-- connects: Panini.Whole.DeclReferents | Panini.Whole.DeclFew | index | The singular patient blocks a dual reversal of roles when the last clause contains exactly the two direct mentions.
theorem index (plan : r.plan = .pair) (d : Separated r) {j j' : Nat} {rg rg' : Loose.Range}
    (h : DeclFactor.get q b r w j = some (p,⟨i,u,rg⟩,(a,xs)))
    (k : DeclFactor.get q b r w j' = some (p',⟨i',u,rg'⟩,(a',ys))) : j = j' := by
  obtain ⟨_,c⟩ := DeclReferents.live h
  obtain ⟨_,l⟩ := DeclReferents.live k
  obtain rfl := controller plan d ((DeclFactor.exact ..).mp ⟨j,rg,h,c⟩)
    ((DeclFactor.exact ..).mp ⟨j',rg',k,l⟩)
  exact DeclReferents.index d h k

end Panini.Whole.DeclAnchored
