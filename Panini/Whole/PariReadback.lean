import Panini.Whole.PariCuts

/-!
# Reading a spelling when even the particle count is unknown

At most two cuts are tried. Retain the spelling of the dependent
noun and the full edge and lexical analysis at each successful cut.
-/

namespace Panini.Whole.Pari
open Batch Certified.CaseAssignment Nouns Particles
open B063 (Case Count)

def lead (d : Bool) := if d then "paripari" else "pari"

def joined (d : Bool) (w : String) := lead d ++ w

def cut (d : Bool) (z : String) :=
  let w := String.mk (z.data.drop (lead d).data.length)
  if joined d w = z then some w else none

theorem cut_iff (d : Bool) (z w : String) : cut d z = some w ↔ z = joined d w := by
  constructor
  · simp only [cut]
    split
    · rename_i h
      intro a
      exact h.symm.trans (congrArg (joined d) (Option.some.inj a))
    · simp
  · rintro rfl
    simp [cut,joined,String.data_append,List.drop_left]

def readback (g : Graph Edge) (t : Pitch) (z : String) :=
  [false,true].flatMap fun d =>
    (cut d z).toList.flatMap fun w => (parse g t (d,w)).map ((d,w),·)

theorem find (g : Graph Edge) (t : Pitch) (z : String) (d : Bool) (w : String) (a : Analysis) :
    ((d,w),a) ∈ readback g t z ↔ z = joined d w ∧ a ∈ parse g t (d,w) := by
  simp only [readback,List.mem_flatMap,List.mem_map,Option.mem_toList,Option.mem_def,cut_iff]
  constructor
  · rintro ⟨b,_,v,h,r,j,e⟩
    obtain ⟨f,rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
    exact ⟨h,j⟩
  · rintro ⟨h,j⟩
    exact ⟨d,by cases d <;> decide,w,h,a,j,rfl⟩

theorem complete (s : Bool) (g : Graph Edge) (t : Pitch) (z : String)
    (d : Bool) (w : String) (x : Edge) (e : Entry) (c : Case) (n : Count) (k : Nat) :
    (((d,w),x,e,c,n) ∈ readback g t z ∧ Nominal.Numbered k n) ↔
      z = joined d w ∧ ∃ q h, ((x,(c,n),q,h),d,w) ∈ run s ⟨g,t,e,k⟩ := by
  rw [find,and_assoc,inverse s]

theorem split_eq (w v : String) :
    joined true w = joined false v ↔ v = "pari" ++ w := by
  change ("pari" ++ "pari") ++ w = "pari" ++ v ↔ _
  rw [String.append_assoc]
  constructor
  · intro h
    have e := congrArg String.data h
    rw [String.data_append,String.data_append "pari" v] at e
    exact congrArg String.mk (List.append_cancel_left e.symm)
  · rintro rfl; rfl

def Split (g : Graph Edge) (t : Pitch) (z : String) :=
  ∃ w v a b, ((true,w),a) ∈ readback g t z ∧ ((false,v),b) ∈ readback g t z

theorem ambiguous_cut (g : Graph Edge) (t : Pitch) (z : String) :
    Split g t z ↔ Related g Excludes ∧ ∃ w, z = joined true w ∧ Regular w := by
  simp only [Split,find]
  constructor
  · rintro ⟨w,v,a,b,⟨rfl,j⟩,p,u⟩
    obtain rfl := (split_eq ..).mp p
    obtain ⟨k,r⟩ := (shared ..).mp ⟨List.ne_nil_of_mem j,List.ne_nil_of_mem u⟩
    exact ⟨k,w,rfl,r⟩
  · rintro ⟨k,w,rfl,r⟩
    obtain ⟨p,q⟩ := (shared g t w).mpr ⟨k,r⟩
    obtain ⟨a,j⟩ := List.exists_mem_of_ne_nil _ p
    obtain ⟨b,h⟩ := List.exists_mem_of_ne_nil _ q
    exact ⟨w,_,a,b,⟨rfl,j⟩,(split_eq ..).mpr rfl,h⟩

def Uncertain (g : Graph Edge) (t : Pitch) (z : String) :=
  ∃ o p x y e f c b n m, (o,x,e,c,n) ∈ readback g t z ∧
    (p,y,f,b,m) ∈ readback g t z ∧ c ≠ b

theorem competing {g t z w v x y e f c b n m}
    (a : ((true,w),x,e,c,n) ∈ readback g t z)
    (h : ((false,v),y,f,b,m) ∈ readback g t z) : c = .abl ∧ b = .abl ∧ m = n := by
  obtain ⟨rfl,p⟩ := (find ..).mp a
  obtain ⟨r,q⟩ := (find ..).mp h
  obtain rfl := (split_eq ..).mp r
  obtain ⟨_,_,_,_,l,j,k,_⟩ := (cuts ..).mp ⟨p,q⟩
  exact ⟨l,j,k⟩

theorem case_split (g : Graph Edge) (t : Pitch) (z : String) :
    Uncertain g t z ↔ Mixed g ∧
      ∃ w, z = joined false w ∧ w ∈ Dependent.clashes.map Prod.fst := by
  constructor
  · rintro ⟨⟨d,w⟩,⟨a,v⟩,x,y,e,f,c,b,n,m,p,q,h⟩
    have eq : d = a := by
      cases d <;> cases a
      · rfl
      · obtain ⟨rfl,rfl,_⟩ := competing q p
        contradiction
      · obtain ⟨rfl,rfl,_⟩ := competing p q
        contradiction
      · rfl
    subst a
    obtain ⟨l,u⟩ := (find ..).mp p
    obtain ⟨r,j⟩ := (find ..).mp q
    obtain rfl := Option.some.inj (((cut_iff ..).mpr l).symm.trans ((cut_iff ..).mpr r))
    obtain ⟨k,rfl,z'⟩ := (ambiguity g t _ _).mp ⟨x,y,e,f,c,b,n,m,u,j,h⟩
    exact ⟨k,_,l,z'⟩
  · rintro ⟨k,w,rfl,r⟩
    obtain ⟨x,y,e,f,c,b,n,m,p,q,h⟩ := (ambiguity g t false w).mpr ⟨k,rfl,r⟩
    exact ⟨(false,w),(false,w),x,y,e,f,c,b,n,m,(find ..).mpr ⟨rfl,p⟩,
      (find ..).mpr ⟨rfl,q⟩,h⟩

theorem exclusive (g : Graph Edge) (t : Pitch) (z : String) :
    Split g t z → ¬ Uncertain g t z := by
  intro p j
  obtain ⟨_,w,rfl,_⟩ := (ambiguous_cut ..).mp p
  obtain ⟨_,v,k,r⟩ := (case_split ..).mp j
  obtain rfl := (split_eq ..).mp k
  have skip : ∀ a ∈ Dependent.clashes.map Prod.fst, "pari".data.isPrefixOf a.data = false :=
    by decide
  have yes : "pari".data.isPrefixOf ("pari" ++ w).data = true := by
    rw [String.data_append]
    exact List.isPrefixOf_iff_prefix.mpr (List.prefix_append ..)
  exact Bool.noConfusion (yes.symm.trans (skip _ r))

end Panini.Whole.Pari
