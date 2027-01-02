import Panini.Whole.DeclRosterCuts
import Panini.Whole.DeclRosterRank
import Panini.Whole.DeclRoster

/-!
# Agreement with generation for any finite mention sequence

A spelling with no word breaks is the only textual input. The roster
supplies the analyzed event, population, possible names and the overt
role test, but does not list which participants to mention. Compare the
result with every possible choice of the active participant and every
finite sequence of mentions accepted by DeclIntent. There is no depth
parameter in the search.
-/

namespace Panini.Whole.DeclRosterExact
open Grammar Certified Batch
open DeclLine (Item)
open DeclChunk (Tag)
open DeclRoster

def ids (xs : List Item) := xs.map fun x => x.focus.id

def ask (r : Context) (a : Nat) (is : List Nat) : DeclIntent.Request :=
  ⟨r.facts,party r a,is.map (party r),r.names,r.adverb,r.time,r.plan⟩

def Valid (r : Context) (a : Nat) (xs : List Item) (w : String) :=
  DeclIntent.Approved (ask r a (ids xs)) xs w

theorem parties (r : Context) (a : Nat) (xs : Route) :
    ask r a (ids (items r xs)) = request r a xs := by
  simp [ask,ids,items,List.map_map,Function.comp_def,request,people,DeclIntent.item,party]

theorem assemble (r : Context) (xs : Route) :
    List.zipWith DeclIntent.item (people r xs) (tags xs) = items r xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change _ :: List.zipWith DeclIntent.item (people r xs) (tags xs) =
      _ :: items r xs
    rw [ih]

theorem assigned (r : Context) (a : Nat) (xs : Route) :
    DeclIdentity.locate (party r a :: people r xs) = none := by
  rw [DeclIdentity.locate_none]
  refine ⟨r.pop,?_⟩
  rintro p h
  rcases List.mem_cons.mp h with rfl|h
  · rfl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem initial_check (r : Context) (a : Nat) (w : String) (xs : Route) :
    DeclIntent.ready (request r a xs) w = DeclRoster.ready r a w := by
  simp only [DeclRoster.ready,DeclIntent.ready,DeclIntent.guard,request,assigned]

theorem combine {is : List Nat} {zs : List Tag} (r : Context)
    (e : is.length = zs.length) :
    ∃ ys, people r ys = is.map (party r) ∧ tags ys = zs := by
  induction is generalizing zs with
  | nil =>
    cases zs with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons => contradiction
  | cons i is ih =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨ys,a,b⟩ := ih (Nat.succ.inj e)
      exact ⟨(i,z) :: ys,congrArg (party r i :: ·) a,congrArg (z :: ·) b⟩

theorem restore {r : Context} {a : Nat} {w : String} {xs : List Item}
    (h : Valid r a xs w) :
    ∃ ys : Route, items r ys = xs ∧
      ∃ q e m, (tags ys,q,e,m) ∈ DeclIntent.read (request r a ys) w := by
  let g := ask r a (ids xs)
  have k : (xs,w) ∈ DeclIntent.run g (List.range g.people.length) :=
    (DeclIntent.complete ..).mpr ⟨List.Perm.refl _,h⟩
  obtain ⟨i,j⟩ := DeclIntent.covered k
  rw [DeclIntent.result,DeclIntent.at_index,Option.map_eq_some'] at j
  obtain ⟨⟨zs,q,e,m⟩,b,eq⟩ := j
  have u := List.mem_of_getElem? b
  have t := u
  rw [DeclIntent.read] at t
  obtain ⟨_,f⟩ := List.mem_ite_nil_right.mp t
  obtain ⟨_,p⟩ := List.mem_filter.mp f
  obtain ⟨_,d⟩ := (DeclSlots.exact ..).mp p
  have len : (ids xs).length = zs.length := (List.length_map _).symm.trans d.length
  obtain ⟨ys,l,rfl⟩ := combine r len
  have eg : request r a ys = g := by unfold request; rw [l]; rfl
  exact ⟨ys,by rw [← assemble,l];exact eq,q,e,m,by rw [eg]; exact u⟩

theorem checked (r : Context) (a : Nat) (w : String) (ys : Route) :
    ys ∈ DeclRoster.read r a w ↔
      ∃ q e m, (tags ys,q,e,m) ∈ DeclIntent.read (request r a ys) w := by
  rw [DeclRosterCuts.read_iff]
  constructor
  · rintro ⟨g,⟨q,e,m,h⟩,f,d⟩
    change DeclSlots.Match _ true (request r a ys).people _ at d
    obtain ⟨xs,k,t⟩ := (DeclIntent.alignment ..).mp d
    have v := DeclIntent.in_book k (List.Subset.refl _)
    rw [← (DeclLexicon.recover t true).1] at v
    refine ⟨q,e,m,?_⟩
    rw [DeclIntent.read,initial_check,if_pos g]
    exact List.mem_filter.mpr ⟨h,(DeclSlots.exact ..).mpr
      ⟨(DeclLexicon.allows ..).mpr ⟨v,f⟩,d⟩⟩
  · rintro ⟨q,e,m,u⟩
    rw [DeclIntent.read,initial_check] at u
    obtain ⟨g,j⟩ := List.mem_ite_nil_right.mp u
    obtain ⟨h,k⟩ := List.mem_filter.mp j
    obtain ⟨v,d⟩ := (DeclSlots.exact ..).mp k
    exact ⟨g,⟨q,e,m,h⟩,((DeclLexicon.allows ..).mp v).2,d⟩

theorem mem (r : Context) (w : String) (a : Nat) (xs : Route) :
    (a,xs) ∈ DeclRoster.all r w ↔ xs ∈ DeclRoster.read r a w := by
  simp only [DeclRoster.all,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  exact ⟨fun ⟨_,_,_,v,rfl,rfl⟩ => v,fun v => ⟨_,DeclRosterCuts.actor v,_,v,rfl,rfl⟩⟩

theorem sound {r : Context} {w : String} {a : Nat} {ys : Route}
    (h : (a,ys) ∈ DeclRoster.all r w) : Valid r a (items r ys) w := by
  obtain ⟨_,_,_,b⟩ := (checked ..).mp ((mem ..).mp h)
  rw [Valid,parties]
  have k := DeclIntent.sound (order := List.range (request r a ys).people.length)
    (List.Perm.refl _) b
  rw [show (request r a ys).people = people r ys from rfl,assemble] at k
  exact ((DeclIntent.complete ..).mp k).2

/-- An index points to one controller and ordered list of actual
participants. Conversely every licensed assignment occurs there. -/
-- connects: Panini.Whole.DeclRosterRank | Panini.Whole.DeclIntent | exact | The chart with unknown controller and mention order recovers all assignments licensed by the event rules.
theorem exact (r : Context) (w : String) (a : Nat) (xs : List Item) :
    Valid r a xs w ↔
      ∃ i ys, DeclRosterRank.get r w i = some (a,ys) ∧ items r ys = xs := by
  constructor
  · intro h
    obtain ⟨ys,j,g⟩ := restore h
    obtain ⟨i,f⟩ := List.mem_iff_getElem?.mp
      ((mem ..).mpr ((checked ..).mpr g))
    exact ⟨i,ys,by rw [DeclRosterRank.at_index];exact f,j⟩
  · rintro ⟨i,ys,h,rfl⟩
    rw [DeclRosterRank.at_index] at h
    exact sound (List.mem_of_getElem? h)

/-- There is no maximum length in the quantified generator. -/
theorem reject (r : Context) (w : String) :
    DeclRosterRank.count r w = 0 ↔ ¬∃ a xs, Valid r a xs w := by
  rw [DeclRosterRank.exact,List.length_eq_zero_iff]
  constructor
  · rintro e ⟨a,xs,h⟩
    obtain ⟨i,ys,g,_⟩ := (exact ..).mp h
    rw [DeclRosterRank.at_index,e] at g
    simp at g
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨a,xs⟩ k
    exact h ⟨a,_,sound k⟩

theorem reattach {r : Context} {w : String} {a : Nat} {ys : Route}
    (h : (a,ys) ∈ DeclRoster.all r w) :
    DeclRepresent.tags (items r ys) = some (tags ys) := by
  obtain ⟨_,_,_,d⟩ := (DeclRosterCuts.read_iff ..).mp ((mem ..).mp h)
  obtain ⟨is,k,l⟩ := (DeclIntent.alignment ..).mp d
  have e := DeclIntent.zip k l
  rw [assemble] at e
  rw [e]
  exact (DeclRepresent.tags_iff ..).mpr l

theorem same (xs ys : Route) (x : xs.map Prod.fst = ys.map Prod.fst)
    (y : tags xs = tags ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons v xs ih =>
    cases ys with
    | nil => contradiction
    | cons u ys =>
      obtain ⟨c,d⟩ := List.cons.inj x
      obtain ⟨g,j⟩ := List.cons.inj y
      exact List.cons.injEq .. |>.mpr ⟨Prod.ext c g,ih _ d j⟩

/-- Two positions cannot differ only in an intermediate number label. -/
theorem unique {r : Context} {w : String} {a i j : Nat} {xs ys : Route}
    (h : DeclRosterRank.get r w i = some (a,xs))
    (k : DeclRosterRank.get r w j = some (a,ys)) (e : items r xs = items r ys) : i = j := by
  rw [DeclRosterRank.at_index] at h k
  have t := reattach (List.mem_of_getElem? h)
  rw [e,reattach (List.mem_of_getElem? k)] at t
  have f := congrArg ids e
  simp only [ids,items,List.map_map,Function.comp_def,DeclIntent.item,party] at f
  have u := same _ _ f (Option.some.inj t.symm)
  subst ys
  exact List.getElem?_inj (List.getElem?_eq_some_iff.mp h).choose
    (DeclRosterRank.distinct ..) (h.trans k.symm)

-- connects: Panini.Whole.DeclIntent | Panini.Whole.DeclRosterRank | generate | Every scheduled generation agrees with a unique controller and participant analysis at a recoverable index.
theorem generate (r : Context) (w : String) (a : Nat) (xs : List Item) :
    (∀ order, order.Perm (List.range xs.length) →
      (xs,w) ∈ DeclIntent.run (ask r a (ids xs)) order) ↔
      ∃ i, (∃ ys, DeclRosterRank.get r w i = some (a,ys) ∧ items r ys = xs) ∧
      ∀ j ys, DeclRosterRank.get r w j = some (a,ys) → items r ys = xs → j = i := by
  constructor
  · intro h
    have g : Valid r a xs w := ((DeclIntent.complete ..).mp (h _ (List.Perm.refl _))).2
    obtain ⟨i,ys,k,l⟩ := (exact ..).mp g
    exact ⟨i,⟨ys,k,l⟩,fun _ _ c d => unique c k (d.trans l.symm)⟩
  · rintro ⟨i,⟨ys,k,l⟩,_⟩ o v
    exact (DeclIntent.complete ..).mpr
      ⟨by simpa [DeclIntent.Schedule,ask,ids] using v,(exact ..).mpr ⟨i,ys,k,l⟩⟩

end Panini.Whole.DeclRosterExact
