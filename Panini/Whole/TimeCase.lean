import Panini.Whole.CountAdverb
import Panini.Whole.RoleReading

/-!
# From an adverb to the time locus of the same predicate

Keep the number of occurrences distinct from the number of time units.
The ordinary locus is a separate construal. A duration is not a locus.
The two conventions differ only over whether sakṛt counts for 2.3.64.
-/

namespace Panini.Whole.Repetition
open Batch Certified Nouns
open PrefixMeanings (Edit)
open CaseAssignment (Argument Expression Unexpressed)
open Genitives (Frequency)
open B063 (Case)

structure Link where
  predicate : Nat
  nominal : Nat
  counted : Nat
  spoken : Bool
  temporal : Bool
  marks : List Expression

def argument (i : Link) : Argument :=
  ⟨⟨i.predicate,i.nominal,.locus⟩,i.marks⟩

def Free (i : Link) := Unexpressed (argument i)

def Introduces (broad : Bool) (a : Edit) :=
  broad = true ∨ a ≠ .sakrtSuc

def Linked (i : Link) (broad : Bool) (a : Edit) :=
  i.temporal = true ∧ i.spoken = true ∧ i.counted = i.predicate ∧ Introduces broad a

def facts (i : Link) (broad : Bool) (a : Edit) : Frequency :=
  { event := {root := .other, sense := .other, argument := argument i, relational := true},
    temporal := i.temporal,
    modifiers := [(if i.spoken then .bound (broad || a != .sakrtSuc)
                   else .implicit,i.counted)] }

theorem fits (i : Link) (broad : Bool) (a : Edit) :
    Related.Fits (facts i broad a) .repetitions ↔ Linked i broad a := by
  cases k : i.spoken <;>
    simp [Related.Fits,Related.Basis,Related.role,facts,k,argument,Linked,Introduces,
      and_assoc,and_comm,and_left_comm,eq_comm (a := i.predicate)]

theorem origin (i : Link) (broad : Bool) (a : Edit) :
    (∃ g, Related.Fits (facts i broad a) g) ↔ Linked i broad a := by
  rw [← fits]
  constructor
  · rintro ⟨g,h⟩
    cases g <;> first | exact h | exact nomatch h.1
  · exact fun h => ⟨_,h⟩

def view (i : Link) (broad rel : Bool) (a : Edit) :=
  let f := facts i broad a
  if rel then Related.asRelation f else Related.asRole f

def Condition (i : Link) (broad rel : Bool) (a : Edit) :=
  Free i ∧ (rel = true → Linked i broad a)

def row (rel : Bool) : Case := if rel then .gen else .loc

theorem choice (i : Link) (broad rel : Bool) (a : Edit) (c : Case) :
    Related.Choice (view i broad rel a) c ↔ Condition i broad rel a ∧ c = row rel := by
  cases rel
  · rw [view,if_neg (by decide),Related.plain]
    simp [Related.Direct,Related.asRole,facts,Stake.Choice,Genitives.DivObject,argument,
      Related.Open,Free,Arguments.row,Condition,row]
  · rw [view,if_pos rfl,Related.relational,origin]
    change ((Free i ∧ false = false) ∧ Linked i broad a ∧ c = .gen) ↔ _
    simp [Condition,row,and_assoc]

def combine (s broad rel : Bool) (i : Link) (x : Request) (e : Entry) (k : Nat) :=
  (adverbs x [] .first .sg).flatMap fun a =>
    ((grammar Related.test.plan s).run ⟨view i broad rel a,e,k⟩).map fun p => (a,p.1,p.2)

def Reading (s broad rel : Bool) (i : Link) (x : Request) (e : Entry) (k : Nat)
    (a : Edit) (c : Case) (w : String) :=
  ∃ n y h, (a,((c,n),y,h),w) ∈ combine s broad rel i x e k

theorem both (s broad rel : Bool) (i : Link) (x : Request) (e : Entry) (k : Nat)
    (a : Edit) (c : Case) (w : String) :
    Reading s broad rel i x e k a c w ↔
      Allows x a ∧ Related.test.Realizes s (view i broad rel a) e k c w := by
  rw [Reading,Cases.Test.Realizes,combine,retained,← edits_iff]
  constructor
  · rintro ⟨n,y,h,m⟩
    obtain ⟨a',p,q⟩ := List.mem_flatMap.mp m
    obtain ⟨⟨l,t⟩,r,u⟩ := List.mem_map.mp q
    change (a',l,t) = (a,((c,n),y,h),w) at u
    cases u
    exact ⟨p,n,y,h,r⟩
  · rintro ⟨p,n,y,h,r⟩
    exact ⟨n,y,h,List.mem_flatMap.mpr ⟨a,p,List.mem_map.mpr ⟨_,r,rfl⟩⟩⟩

-- connects: Panini.Whole.CountAdverb | Panini.Whole.RoleCase | complete | Check actual occurrences through adverb selection and indeclinability to every spelling of their time locus or its relational genitive.
theorem complete (s broad rel : Bool) (i : Link) (x : Request) (e : Entry) (k : Nat)
    (a : Edit) (c : Case) (w : String) :
    Reading s broad rel i x e k a c w ↔
      Allows x a ∧ Condition i broad rel a ∧ c = row rel ∧
        ∃ n, Nominal.Numbered k n ∧ (c,n) ∈ analyze e w := by
  rw [both,Related.word,choice,Stake.Form,Nouns.reverse]
  simp only [and_assoc]


def Out (s broad rel : Bool) (i : Link) (x : Request) (e : Entry) (k : Nat)
    (a : Edit) (w : String) :=
  ∃ c, Reading s broad rel i x e k a c w

theorem out_iff (s broad rel : Bool) (i : Link) (x : Request) (e : Entry) (k : Nat)
    (a : Edit) (w : String) :
    Out s broad rel i x e k a w ↔
      Allows x a ∧ Condition i broad rel a ∧ Stake.Form s e k (row rel) w := by
  simp only [Out,both,Related.word,choice]
  exact ⟨fun ⟨_,p,⟨f,rfl⟩,h⟩ => ⟨p,f,h⟩,fun ⟨p,f,h⟩ => ⟨_,p,⟨f,rfl⟩,h⟩⟩

theorem overlap (s t broad : Bool) (i : Link) (x : Request) (e d : Entry) (k j : Nat)
    (a : Edit) (w : String) :
    Out s broad true i x e k a w ∧ Out t broad false i x d j a w ↔
      Allows x a ∧ Free i ∧ Linked i broad a ∧ k = 2 ∧ j = 2 ∧ GenLoc.sameStem e d ∧
        (e,Case.gen,B063.Count.du) ∈ Unknown.identify w := by
  rw [out_iff,out_iff,← GenLoc.shared s t]
  simp [Condition,row,and_assoc,and_left_comm,and_comm]

theorem once_iff (x : Request) : Allows x .sakrtSuc ↔ Once x := by
  simp [Allows]

theorem dispute (s rel : Bool) (i : Link) (x : Request) (e : Entry) (k : Nat)
    (a : Edit) (w : String) :
    Out s true rel i x e k a w ∧ ¬Out s false rel i x e k a w ↔
      rel = true ∧ a = .sakrtSuc ∧ Once x ∧ Free i ∧
      i.temporal = true ∧ i.spoken = true ∧ i.counted = i.predicate ∧ Stake.Form s e k .gen w := by
  cases rel
  · simp [out_iff,Condition]
  · by_cases h : a = .sakrtSuc
    · subst a
      simp [out_iff,Condition,Linked,Introduces,row,once_iff,and_assoc]
    · simp [out_iff,Condition,Linked,Introduces,h]
      exact fun a b c d e f => ⟨a,b,c,d,e,f⟩


theorem continues (s broad rel : Bool) (i : Link) (x : Request) (e : Entry) (k : Nat)
    (a : Edit) :
    (∃ w, Out s broad rel i x e k a w) ↔
      a ∈ edits x ∧ Condition i broad rel a ∧ e.Available ∧ 0 < k := by
  have h : (∃ w, Stake.Form s e k (row rel) w) ↔ e.Available ∧ 0 < k := by
    let q := inflect s
    let v : Nouns.Request := ⟨e,row rel,k⟩
    change (∃ w, w ∈ q.outputs v) ↔ q.accepts v
    rw [q.progress]
    simp only [q.realizes]
    exact exists_comm
  simp only [out_iff,edits_iff,← h,exists_and_left]

theorem overt_condition {x : Request} {a : Edit} (p : a ∈ edits x) (broad : Bool) :
    Introduces broad a ↔ broad = true ∨ Many x := by
  by_cases h : a = .sakrtSuc
  · subst a
    have o := (once_iff x).mp ((edits_iff ..).mp p)
    simp [Introduces,disjoint o]
  · have m := ((edits_iff ..).mp p).resolve_left (fun k => h k.2)
    simp [Introduces,h,m.1]

def Accept (broad rel : Bool) (i : Link) (x : Request) (e : Entry) (k : Nat) :=
  Valid x ∧ e.Available ∧ 0 < k ∧ Free i ∧
    (rel = true → i.temporal = true ∧ i.spoken = true ∧ i.counted = i.predicate ∧
       (broad = true ∨ Many x))

theorem every_branch (s broad rel : Bool) (i : Link) (x : Request) (e : Entry) (k : Nat)
    {a : Edit} (p : a ∈ edits x) :
    (∃ w, Out s broad rel i x e k a w) ↔ Accept broad rel i x e k := by
  have h := (every x).mp (List.ne_nil_of_mem p)
  rw [continues,Condition,Linked,overt_condition p,Accept]
  simp [h,p,and_assoc,and_comm,and_left_comm]

theorem productive (s broad rel : Bool) (i : Link) (x : Request) (e : Entry) (k : Nat) :
    combine s broad rel i x e k ≠ [] ↔ Accept broad rel i x e k := by
  constructor
  · intro h
    obtain ⟨⟨a,⟨⟨c,n⟩,y,t⟩,w⟩,m⟩ := List.exists_mem_of_ne_nil _ h
    have v : Out s broad rel i x e k a w := ⟨c,n,y,t,m⟩
    exact (every_branch s broad rel i x e k
      ((edits_iff ..).mpr ((out_iff ..).mp v).1)).mp ⟨w,v⟩
  · intro h
    obtain ⟨a,p⟩ := List.exists_mem_of_ne_nil _ ((every x).mpr h.1)
    obtain ⟨w,c,n,y,t,m⟩ := (every_branch s broad rel i x e k p).mpr h
    exact List.ne_nil_of_mem m

end Panini.Whole.Repetition
