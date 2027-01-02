import Panini.Whole.DeclAnchored
import Panini.Whole.DeclPrune

/-!
# How many final analyses can one traveler have?

Assume each name with a grammatical number identifies one group.
Compare the requirement of exactly two direct arguments with the
more permissive plan that allows additional instruments and locations.
The traveler, but neither the sighting's patient nor the controller of
the final verb, is fixed in the count.
-/

namespace Panini.Whole.DeclLastActor
open Batch Certified Grammar
open DeclChunk (Tag)
open DeclLine (Item)
open DeclInfer (Input fill)
open DeclRoster (Context)
open DeclReferents (Separated)
open DeclStory (History)
open CaseAssignment (Role)
open Personal (Party)

def indices (q : Input) (b : Bool) (r : Context) (w : String) (u : Nat) :=
  (List.range (DeclFactor.count q b r w)).filter fun j =>
    (DeclFactor.get q b r w j).any fun z => z.2.1.agent == u

variable {q : Input} {b : Bool} {r : Context} {w : String} {u j : Nat}

theorem mem : j ∈ indices q b r w u ↔
    ∃ p i rg a xs, DeclFactor.get q b r w j = some (p,⟨i,u,rg⟩,(a,xs)) := by
  rw [indices,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨_,g⟩
    cases e : DeclFactor.get q b r w j with
    | none => rw [e] at g; contradiction
    | some z =>
      obtain ⟨p,⟨i,v,rg⟩,a,xs⟩ := z
      rw [e,Option.any_some,beq_iff_eq] at g
      change v = u at g
      subst v
      exact ⟨p,i,rg,a,xs,rfl⟩
  · rintro ⟨p,i,rg,a,xs,k⟩
    refine ⟨Nat.lt_of_not_ge (fun h => ?_),by rw [k,Option.any_some]; simp⟩
    have z := (DeclFactor.outside ..).mpr h
    rw [k] at z
    contradiction

theorem pair (d : Separated r) (p : r.plan = .pair) :
    (indices q b r w u).length ≤ 1 := by
  apply DeclCapacity.count _ [()] (fun _ _ => True) (List.nodup_range.filter _)
  · exact fun _ _ => ⟨(),List.mem_cons_self,trivial⟩
  · intro i hi j hj _ _ _
    obtain ⟨_,_,_,_,_,e⟩ := mem.mp hi
    obtain ⟨_,_,_,_,_,g⟩ := mem.mp hj
    exact DeclAnchored.index p d e g

def Code (q : Input) (b : Bool) (r : Context) (w : String) (u j : Nat) (zs : List Tag) :=
  ∃ p i rg a xs, DeclFactor.get q b r w j = some (p,⟨i,u,rg⟩,(a,xs)) ∧
    zs.map Tag.role = xs.map Item.role ∧ Role.agent ∈ zs.map Tag.role

theorem one (d : Separated r) {j' : Nat} {zs : List Tag}
    (h : Code q b r w u j zs) (k : Code q b r w u j' zs) : j = j' := by
  obtain ⟨_,_,_,a,_,h,l,m⟩ := h
  obtain ⟨_,_,_,a',_,k,t,_⟩ := k
  obtain ⟨_,c⟩ := DeclReferents.live h
  obtain ⟨_,v⟩ := DeclReferents.live k
  have x := (DeclFactor.exact ..).mp ⟨j,_,h,c⟩
  have y := (DeclFactor.exact ..).mp ⟨j',_,k,v⟩
  obtain ⟨n,e⟩ := List.mem_iff_getElem?.mp m
  have g := (DeclAnchored.controlled x n).mpr (by rw [← l]; exact e)
  rw [(DeclReferents.fixed d x y).2] at g
  have g' := (DeclAnchored.controlled y n).mpr (by rw [← t]; exact e)
  obtain rfl := Option.some.inj (g.symm.trans g')
  exact DeclReferents.index d h k

theorem allowed {p : Party} {i : Gomati.Item} {a n : Nat} {xs : List Item}
    (h : History (fill q p) b r w i u n a xs) (z : Role) (m : z ∈ xs.map Item.role) :
    z ≠ .source ∧ z ≠ .recipient := by
  obtain ⟨y,g,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,_,_,_,v,_⟩ := h
  have grant := DeclName.offered ((DeclIntent.names ..).mpr ((DeclStory.replay ..).mp v).1) g
  have m := ((DeclGround.exact ..).mp grant).2.2
  cases e : y.role <;> simp [e] at m ⊢

theorem bound (d : Separated r) (p : r.plan = .core)
    {s c e m ls} (head : DeclListen.header w = some (s,c,e,m)) (ne : s ≠ "")
    (f : DeclSpans.Fits m true s ls) :
    (indices q b r w u).length ≤ (DeclCore.selected (DeclFew.reduced m ls)).length := by
  apply DeclCapacity.count _ _ (Code q b r w u) (List.nodup_range.filter _)
  · intro k t
    obtain ⟨v,i,rg,a,xs,h⟩ := mem.mp t
    obtain ⟨_,l⟩ := DeclReferents.live h
    have x := (DeclFactor.exact ..).mp ⟨k,_,h,l⟩
    obtain ⟨z,zs,_,_,_,g,_,roles⟩ := DeclAnchored.tags x
    obtain ⟨_,take,fit⟩ := (DeclGrid.reads head ne f ..).mp g
    change DeclLexicon.Fits r.plan ((z :: zs).map Tag.role) at fit
    rw [p] at fit
    refine ⟨z :: zs,(DeclFew.selected_iff ..).mpr ⟨(DeclCore.selected_iff ..).mpr
      ⟨take,fit⟩,?_⟩,v,i,rg,a,xs,h,roles,?_⟩
    · intro y n
      exact allowed x y.role (by rw [← roles]; exact List.mem_map_of_mem n)
    · exact List.count_pos_iff.mp (by rw [(fit.resolve_left (by decide)).1]; decide)
  · exact fun _ _ _ _ _ => one d

-- connects: Panini.Whole.DeclAnchored | Panini.Whole.DeclFew | core | A singular patient and two duals leave room for two controllers with additional mentions.
theorem core (d : Separated r) (p : r.plan = .core) :
    (indices q b r w u).length ≤ 2 := by
  by_cases h : 0 < (indices q b r w u).length
  · obtain ⟨j,t⟩ := List.length_pos_iff_exists_mem.mp h
    obtain ⟨_,_,_,_,_,k⟩ := mem.mp t
    obtain ⟨_,l⟩ := DeclReferents.live k
    obtain ⟨_,_,_,_,_,g,_⟩ := DeclAnchored.tags ((DeclFactor.exact ..).mp ⟨j,_,k,l⟩)
    obtain ⟨_,_,_,head,ne,f,_⟩ := (DeclSpans.read_iff ..).mp g
    exact Nat.le_trans (bound d p head ne f)
      (Nat.le_trans (DeclFew.bound ..) (by split <;> decide))
  · omega

def scene : DeclRoster.Context where
  facts := {
    participants := [7,8,9], controls := [(8,7),(9,7)],
    goals := fun a i => if i == a || i == 7 then 0 else 1
    efficacy := fun i => if i == 7 then 1 else 0}
  pop := fun i => if i == 7 then 1 else 2
  names := DeclStory.twins.names
  adverb := FordAdverb.here
  time := DeclFollow.sample.calendar
  plan := .core

def line := "avatāreṇāvatārāvavastārāvatrapaśyataḥ"

/-- The observed patient is now an instrument. Two other parties can
exchange who is the agent and who is the object without any change
to the unspaced text. The first two mentions share a lexical entry
but differ in grammatical number. -/
theorem sharp :
    Separated scene ∧
    (DeclInfer.read (DeclInfer.trial 4) true scene line).map
      (fun z => (z.1.id,z.2.1.agent,z.2.2.1)) = [(7,4,8),(7,4,9)] ∧
    DeclPrune.texts DeclOrders.catalog (DeclRosterExact.ask scene 8 [7,8,9]) [0,1,2] = [line] ∧
    DeclPrune.texts DeclOrders.catalog (DeclRosterExact.ask scene 9 [7,8,9]) [1,0,2] = [line] := by
  decide +kernel

end Panini.Whole.DeclLastActor
