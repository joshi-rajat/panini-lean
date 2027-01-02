import Panini.Whole.DeclCore
import Panini.Whole.DeclRecover

/-!
# What can still differ after recovering the lexical entries?

For any one successful division, gather the possible roles at each
cut. The full solution set is their Cartesian product. Asking for
one overt agent and one object selects a sublist of this product.
No independence of adjacent spelling choices is assumed in the proof.
-/

namespace Panini.Whole.DeclGrid
open Batch Certified
open DeclSpans (Line Fits tags read unfold_one masculine)
open DeclCore (Takes Choices)
open DeclLexicon (Plan entry)
open DeclChunk (Tag)
open B063 (Count)
open DrinkGrade (Cue)
open Sight (Event)
open DeclOrigins (book)

def grid (m : Count) (xs : Line) : Choices := xs.map fun x => DeclRoles.choices m x.1 x.2

theorem distinct (m : Count) (xs : Line) : ∀ r ∈ grid m xs, r.Nodup := by
  intro r h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact DeclRoles.nodup ..

theorem regular (m : Count) (xs : Line) : ∀ r ∈ grid m xs, DeclCore.Regular r := by
  intro r h
  obtain ⟨⟨z,s⟩,_,rfl⟩ := List.mem_map.mp h
  simp only [DeclRoles.choices,DeclRoles.roles]
  split
  · simp [DeclCore.Regular]
  split
  · simp [DeclCore.Regular]
  split
  · simp [DeclCore.Regular]
  exact DeclCore.singleton ..

variable {m : Count} {xs ys : Line} {u : String} {first : Bool}

theorem needed (h : Fits m first u xs) (g : Fits m first u ys) :
    Takes (grid m xs) (tags ys) := by
  induction xs generalizing ys first u with
  | nil =>
    cases ys with
    | nil => trivial
    | cons y ys =>
      exact ((DeclSpans.populated g).mp (by simp [tags]) h).elim
  | cons x xs ih =>
    obtain ⟨z,s⟩ := x
    cases ys with
    | nil => exact ((DeclSpans.populated h).mp (by simp [tags]) g).elim
    | cons y ys =>
      obtain ⟨y,t⟩ := y
      obtain ⟨az,hz,r,rfl,k⟩ := h
      obtain ⟨ay,hy,v,e,l⟩ := g
      obtain ⟨body,rfl,_,rfl⟩ := DeclRecover.step (first := first)
        ⟨az,unfold_one hz⟩ ⟨ay,unfold_one hy⟩ e k l
      rw [← body] at hy
      exact ⟨(DeclRoles.exact (masculine az) hz y).mpr
        ⟨body.symm,masculine ay,hy⟩,ih k l⟩

theorem enough {zs : List Tag} (h : Fits m first u xs) (g : Takes (grid m xs) zs) :
    ∃ ys, Fits m first u ys ∧ zs = tags ys := by
  induction xs generalizing first u zs with
  | nil =>
    cases zs with
    | nil => exact ⟨[],h,rfl⟩
    | cons => exact False.elim g
  | cons x xs ih =>
    obtain ⟨z,s⟩ := x
    cases zs with
    | nil => exact False.elim g
    | cons y zs =>
      obtain ⟨az,hz,r,rfl,k⟩ := h
      change y ∈ DeclRoles.choices m z s ∧ Takes (grid m xs) zs at g
      obtain ⟨body,gender,a⟩ := (DeclRoles.exact (masculine az) hz y).mp g.1
      have eq : entry first y = entry first z := by
        simp [entry,DeclLine.base,Tag.item,body,gender,masculine az]
      obtain ⟨ys,l,rfl⟩ := ih k g.2
      exact ⟨(y,s) :: ys,⟨by rw [eq];exact az,by rw [body];exact a,
        r,by rw [body],l⟩,rfl⟩

variable {w : String} {q : Cue} {e : Event}

theorem reads (head : DeclListen.header w = some (u,q,e,m))
    (ne : u ≠ "") (h : Fits m true u xs) (p : Plan) (r : DeclListen.Reading) :
    r ∈ read p w ↔ r.2 = (q,e,m) ∧ Takes (grid m xs) r.1 ∧
      DeclLexicon.Fits p (r.1.map Tag.role) := by
  obtain ⟨zs,a,b,c⟩ := r
  rw [DeclSpans.read_iff]
  constructor
  · rintro ⟨k,v,ys,hy,_,g,rfl⟩
    cases Option.some.inj (head.symm.trans hy)
    exact ⟨rfl,needed h g,k⟩
  · rintro ⟨eq,g,k⟩
    change (a,b,c) = (q,e,m) at eq
    cases eq
    obtain ⟨ys,d,rfl⟩ := enough h g
    exact ⟨k,_,ys,head,ne,d,rfl⟩

private theorem size {α : Type} (xs ys : List α) (d : xs.Nodup)
    (f : ∀ r ∈ xs, r ∈ ys) : xs.length ≤ ys.length :=
  DeclCapacity.count xs ys Eq d (fun r h => ⟨r,f r h,rfl⟩)
    (fun _ _ _ _ _ h k => h.trans k.symm)

theorem build (head : DeclListen.header w = some (u,q,e,m))
    (ne : u ≠ "") (h : Fits m true u xs) (p : Plan)
    (test : List Tag → Bool)
    (ht : ∀ zs, test zs = true ↔ DeclLexicon.Fits p (zs.map Tag.role)) :
    (read p w).length =
      ((DeclCore.assignments (grid m xs)).filter test).length := by
  let rs := ((DeclCore.assignments (grid m xs)).filter test).map (·,q,e,m)
  have d : rs.Nodup := by
    apply List.pairwise_map.mpr
    exact ((DeclCore.nodup _ (distinct m xs)).filter test).imp
      (fun h eq => h (Prod.mk.inj eq).1)
  have eq (r : DeclListen.Reading) : r ∈ read p w ↔ r ∈ rs := by
    obtain ⟨zs,a,b,c⟩ := r
    rw [reads head ne h]
    simp [rs,DeclCore.mem,ht,eq_comm,and_comm,and_assoc,and_left_comm]
  have k : (read p w).length = rs.length :=
    Nat.le_antisymm (size _ _ (DeclQuery.distinct ..) fun _ => (eq _).mp)
      (size _ _ d fun _ => (eq _).mpr)
  exact k.trans (List.length_map ..)

theorem all (head : DeclListen.header w = some (u,q,e,m))
    (ne : u ≠ "") (h : Fits m true u xs) :
    (read .free w).length = DeclCore.weight (grid m xs) * 2 ^ DeclCore.duals (grid m xs) := by
  rw [build head ne h .free (fun _ => true) (by simp [DeclLexicon.Fits])]
  rw [List.filter_eq_self.mpr (by intros; rfl)]
  exact DeclCore.free _ (regular m xs)

theorem core (head : DeclListen.header w = some (u,q,e,m))
    (ne : u ≠ "") (h : Fits m true u xs) :
    (read .core w).length = DeclCore.count (grid m xs) := by
  rw [build head ne h .core DeclCore.core DeclCore.core_iff]
  exact DeclCore.exact _ (regular m xs)

def sizeOfReadings (p : Plan) (w : String) :=
  DeclQuery.count (DeclLexicon.machine (book false) p) DeclLexicon.start w

theorem size_eq (p : Plan) (w : String) :
    sizeOfReadings p w = (read p w).length := DeclQuery.exact ..

/-- The only rows in which an agent or object competes are the dual
direct cases. The permissible number of such rows is at most two
as soon as the core query succeeds. -/
theorem half_or_all (w : String) (good : 0 < sizeOfReadings .core w) :
    sizeOfReadings .free w = sizeOfReadings .core w ∨
    sizeOfReadings .free w = 2 * sizeOfReadings .core w := by
  rw [size_eq] at good
  obtain ⟨⟨zs,q,e,m⟩,k⟩ := List.length_pos_iff_exists_mem.mp good
  obtain ⟨_,u,xs,head,ne,h,_⟩ := (DeclSpans.read_iff ..).mp k
  rw [core head ne h,DeclCore.count] at good
  rw [size_eq,size_eq,all head ne h,core head ne h,DeclCore.count]
  split at good
  · rename_i a
    rw [if_pos a]
    have le : DeclCore.duals (grid m xs) ≤ 2 := by omega
    have d : DeclCore.duals (grid m xs) = 0 ∨
        DeclCore.duals (grid m xs) = 1 ∨ DeclCore.duals (grid m xs) = 2 := by omega
    rcases d with b|b|b <;> simp [b] <;> omega
  · contradiction

def Possible (p : Plan) (t : Tense.Calendar) (w : String) :=
  ∃ y : DeclProgram.Input, y.time = t ∧
    ∀ order, DeclProgram.Scheduled y order →
      w ∈ DeclProgram.run (book false) p y order

theorem positive (p : Plan) (t : Tense.Calendar) (ht : Tense.Present t) (w : String) :
    0 < sizeOfReadings p w ↔ Possible p t w := by
  rw [size_eq,List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨⟨zs,q,e,m⟩,h⟩
    obtain ⟨i,k⟩ := List.mem_iff_getElem?.mp h
    have a : DeclProgram.get (book false) p w i = some (zs,q,e,m) := by
      rw [DeclProgram.get,DeclQuery.at_index]
      exact k
    obtain ⟨y,v,_,g⟩ := (DeclProgram.inverse _ _ t ht ..).mp ⟨i,a⟩
    exact ⟨y,v,g⟩
  · rintro ⟨y,_,h⟩
    obtain ⟨r,k,_⟩ := DeclRecover.recover (h _ (List.Perm.refl _))
    exact ⟨r,k⟩

/-- The cases are disjoint, including texts with no analysis at all. -/
-- connects: Panini.Whole.DeclCore | Panini.Whole.DeclProgram | reduction | Every string retaining a consistent interpretation with the two overt roles keeps exactly half or all of its readings.
theorem reduction (t : Tense.Calendar) (ht : Tense.Present t) (w : String) :
    (¬ Possible .core t w ∧ sizeOfReadings .core w = 0) ∨
    (Possible .core t w ∧ (sizeOfReadings .free w = sizeOfReadings .core w ∨
      sizeOfReadings .free w = 2 * sizeOfReadings .core w)) := by
  rw [← positive .core t ht w]
  by_cases h : 0 < sizeOfReadings .core w
  · exact .inr ⟨h,half_or_all w h⟩
  · exact .inl ⟨h,Nat.eq_zero_of_not_pos h⟩

/-- All three possibilities occur. The last example has three mentions.
The third contributes the same three oblique readings in either query. -/
private def both (w : String) := (sizeOfReadings .free w,sizeOfReadings .core w)

set_option maxHeartbeats 1800000 in
example :
    both "rāmovatārotrapaśyati" = (1,0) ∧
    both "rāmovatāramatrapaśyati" = (1,1) ∧
    both "rāmāvavatārāvatrapaśyataḥ" = (4,2) ∧
    both "rāmāvavatārāvadhyāyābhyāmatrapaśyataḥ" = (12,6) := by
  decide +kernel

end Panini.Whole.DeclGrid
