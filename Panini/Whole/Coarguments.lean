import Panini.Whole.Dependent
import Panini.Whole.Parallel

/-!
# Two live claims under one governor

Evaluate both dependents against the same list of slots and previous
expressions. At 2.3.66 an eligible object prevents the agent from
receiving the ordinary genitive of 2.3.65. The independent restorations
do not go through 2.3.66.
-/

namespace Panini.Whole.Dependent
open Batch Certified
open CaseAssignment (Slot Role Expression Unexpressed)
open B063 (Case Count)

structure Group where
  head : CaseOptions.Head
  slots : List Slot
  marks : List Expression := []
  source : Genitives.Domain := .other
  locus : Bool := false
  extra : Extra := .none

def focus (g : Group) (t : Slot) : Facts :=
  ⟨⟨g.head,⟨t,g.marks⟩,g.slots⟩,g.source,g.locus,g.extra⟩

def Live (g : Group) (t : Slot) (r : Role) :=
  t ∈ g.slots ∧ t.role = r ∧ Unexpressed ⟨t,g.marks⟩

def Together (g : Group) (a o : Slot) :=
  Live g a .agent ∧ Live g o .object ∧ o.predicate = a.predicate

def Independent (g : Group) :=
  g.head.affix = .kta ∧ (g.source = .present ∨ g.locus = true)

theorem independent (g : Group) (t : Slot) : Restored (focus g t) ↔ Independent g := by
  unfold Restored Independent
  cases h : g.head.affix <;> cases z : g.extra <;> simp [coarse,focus,h,z]

theorem agent_priority {g : Group} {a o : Slot} (h : Together g a o) :
    ¬Priority (focus g a) := by
  intro f
  have p : a.role = .object := f ⟨o,h.2.1.1,h.2.1.2.1,h.2.1.2.2,h.2.2⟩
  rw [h.1.2.1] at p
  contradiction

theorem opposed {g : Group} {a o : Slot} (h : Together g a o) :
    CaseOptions.Opposed (focus g a).g ∧ CaseOptions.Opposed (focus g o).g :=
  ⟨⟨o,h.2.1.1,h.2.2,h.2.1.2.2,.inl ⟨h.1.2.1,h.2.1.2.1⟩⟩,
   ⟨a,h.1.1,h.2.2.symm,h.1.2.2,.inr ⟨h.2.1.2.1,h.1.2.1⟩⟩⟩

theorem agent {g : Group} {a o : Slot} (h : Together g a o) :
    Genitive (focus g a) ↔ Independent g := by
  have e : Eligible (focus g a) := ⟨h.1.2.2,.inl h.1.2.1⟩
  simp [Genitive,e,independent,Survives,agent_priority h]

theorem double {g : Group} {a o : Slot} (h : Together g a o) :
    Genitive (focus g a) ∧ Genitive (focus g o) ↔ Independent g := by
  rw [agent h]
  exact ⟨And.left,fun p =>
    ⟨p,⟨h.2.1.2.2,.inr h.2.1.2.1⟩,.inl ((independent _ _).mpr p)⟩⟩

theorem no_krtya {g : Group} {a o : Slot} (h : Together g a o)
    (k : g.head.affix = .krtya) :
    ¬Genitive (focus g a) ∧ ¬Genitive (focus g o) := by
  have p : ¬Independent g := by simp [Independent,k]
  rw [agent h]
  refine ⟨p,fun t => ?_⟩
  rcases t.2 with r|s
  · exact p ((independent _ _).mp r)
  · exact s.2.2.2 k (opposed h).2

theorem one_ordinary {g : Group} {a o : Slot} (h : Together g a o)
    (b : ¬CaseOptions.Prohibited g.head) (k : g.head.affix ≠ .krtya)
    (m : ¬Blocked (focus g o)) :
    ¬Genitive (focus g a) ∧ Genitive (focus g o) := by
  have p : g.head.affix ≠ .kta := by
    intro e
    exact b (by simp [CaseOptions.Prohibited,e])
  rw [agent h]
  exact ⟨fun i => p i.1,⟨h.2.1.2.2,.inr h.2.1.2.1⟩,
    .inr ⟨.inl b,m,fun _ => h.2.1.2.1,fun e => (k e).elim⟩⟩

structure Pair where
  group : Group
  a : Slot
  o : Slot
  actor : Nouns.Entry
  object : Nouns.Entry
  actors : Nat
  objects : Nat

def left (i : Pair) : Nouns.Context Facts :=
  ⟨focus i.group i.a,i.actor,i.actors⟩

def right (i : Pair) : Nouns.Context Facts :=
  ⟨focus i.group i.o,i.object,i.objects⟩

def pairs (s : Bool) := (Nouns.grammar test.plan s).both (Nouns.grammar test.plan s) left right

def Gives (s : Bool) (i : Pair) (c d : Case) (n m : Count) (x y : String) :=
  ∃ b h b' h', ((((c,n),b,h),((d,m),b',h')),(x,y)) ∈ (pairs s).run i

def NounsFit (i : Pair) (c d : Case) (n m : Count) (x y : String) :=
  Nominal.Numbered i.actors n ∧ Nominal.Numbered i.objects m ∧
  (c,n) ∈ Nouns.analyze i.actor x ∧ (d,m) ∈ Nouns.analyze i.object y

theorem both (s : Bool) (i : Pair) (c d : Case) (n m : Count) (x y : String) :
    Gives s i c d n m x y ↔
      NounsFit i c d n m x y ∧ Row (focus i.group i.a) c ∧ Row (focus i.group i.o) d := by
  simp only [Gives,pairs,Pass.paired]
  have a := form s (left i) x c n
  have b := form s (right i) y d m
  constructor
  · rintro ⟨_,_,_,_,l,r⟩
    obtain ⟨u,v,k⟩ := a.mp ⟨_,_,l⟩
    obtain ⟨t,w,f⟩ := b.mp ⟨_,_,r⟩
    exact ⟨⟨u,t,v,w⟩,k,f⟩
  · rintro ⟨⟨u,t,v,w⟩,k,f⟩
    obtain ⟨_,_,l⟩ := a.mpr ⟨u,v,k⟩
    obtain ⟨_,_,r⟩ := b.mpr ⟨t,w,f⟩
    exact ⟨_,_,_,_,l,r⟩

-- connects: Panini.Whole.Dependent | Panini.Whole.Parallel | double_forms | Under the same governor two genitives are derivable precisely through the independent kta restorations and the two concrete nominal analyses.
theorem double_forms (s : Bool) (i : Pair) (h : Together i.group i.a i.o)
    (n m : Count) (x y : String) :
    Gives s i .gen .gen n m x y ↔
      NounsFit i .gen .gen n m x y ∧ Independent i.group := by
  rw [both,genitive_iff,genitive_iff,double h]

theorem attainable (s : Bool) (i : Pair) (h : Together i.group i.a i.o)
    (n m : Count) (v : i.actor.Available) (w : i.object.Available)
    (u : Nominal.Numbered i.actors n) (t : Nominal.Numbered i.objects m) :
    (∃ x y, Gives s i .gen .gen n m x y) ↔ Independent i.group := by
  constructor
  · rintro ⟨x,y,k⟩
    exact ((double_forms _ _ h _ _ _ _).mp k).2
  · intro q
    obtain ⟨a,b⟩ := (double h).mpr q
    obtain ⟨_,_,x,l⟩ := (realizes s (left i) .gen n v u).mpr ((genitive_iff _).mpr a)
    obtain ⟨_,_,y,r⟩ := (realizes s (right i) .gen m w t).mpr ((genitive_iff _).mpr b)
    simp only [Gives,pairs,Pass.paired]
    exact ⟨x,y,_,_,_,_,l,r⟩

theorem restored_only {g : Group} {t : Slot} (e : Eligible (focus g t))
    (h : Independent g) (c : Case) : Row (focus g t) c ↔ c = .gen := by
  have a := (independent g t).mpr h
  have b : Genitive (focus g t) := ⟨e,.inl a⟩
  have k : ¬Special (focus g t) := by simp [Special,focus,h.1]
  simp [Row,b,Fallback,k,a]

theorem only_pair (s : Bool) (i : Pair) (h : Together i.group i.a i.o)
    (k : Independent i.group) (c d : Case) (n m : Count) (x y : String) :
    Gives s i c d n m x y ↔ NounsFit i c d n m x y ∧ c = .gen ∧ d = .gen := by
  have a := (double h).mpr k
  rw [both,restored_only a.1.1 k,restored_only a.2.1 k]

end Panini.Whole.Dependent
