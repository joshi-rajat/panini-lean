import Panini.Whole.SightRoles

/-!
# What can the finite word identify?

Three transitive readings, each with three different third-person
endings. Label the lexical input independently of person and count.
Apply the ordinary pause treatment to the actual final s of the dual.
-/

namespace Panini.Whole.Sight
open Batch Grammar Certified
open B063 (Count)

def ending : Count → String
  | .sg => "ati"
  | .du => "ataḥ"
  | .pl => "anti"

def finite (e : Event) (n : Count) :=
  PresentGrade.stem e.root ++ ending n

def Word (x : Scene) (a : Side) (w : String) :=
  Tense.Present x.time ∧ ∃ n, Nominal.Numbered (who x a).count n ∧ w = finite x.action n

def column : B018.Vacana → Count
  | .eka => .sg
  | .dvi => .du
  | .bahu => .pl

def number : Count → B018.Vacana
  | .sg => .eka
  | .du => .dvi
  | .pl => .bahu

def technical (e : Event) (n : Count) :=
  PresentGrade.stem e.root ++ Derivation.VerbalStem.expected .lat ⟨.prathama,number n⟩ .parasmai

theorem before (x : Scene) (a : Side) (w : String) :
    w ∈ PresentGrade.run (predicate x a) ↔
      Tense.Present x.time ∧ ∃ n, Nominal.Numbered (who x a).count n ∧ w = technical x.action n := by
  rw [PresentGrade.surface_iff]
  constructor
  · rintro ⟨t,⟨p,k⟩,h,rfl⟩
    obtain ⟨rfl,v⟩ := (Personal.controller_iff ..).mp ((PresentGrade.chosen_iff ..).mp h)
    refine ⟨t.1,column k,?_,?_⟩
    · cases k <;> exact v
    · cases k <;> rfl
  · rintro ⟨d,n,v,rfl⟩
    refine ⟨⟨d,rfl,rfl⟩,⟨.prathama,number n⟩,
      (PresentGrade.chosen_iff ..).mpr ((Personal.controller_iff ..).mpr ⟨rfl,?_⟩),?_⟩
    · cases n <;> exact v
    · cases n <;> rfl

theorem identifies (e f : Event) (n m : Count) :
    finite e n = finite f m ↔ e = f ∧ n = m := by
  cases e <;> cases f <;> cases n <;> cases m <;> decide

def pronounced (x : Scene) (a : Side) :=
  (PresentGrade.run (predicate x a)).flatMap Paradigm.pause

theorem endings (e : Event) (n : Count) :
    Paradigm.pause (technical e n) = [finite e n] := by
  cases e <;> cases n <;> decide +kernel

theorem spelled (x : Scene) (a : Side) (w : String) :
    w ∈ pronounced x a ↔ Word x a w := by
  simp only [pronounced,List.mem_flatMap,before]
  constructor
  · rintro ⟨_,⟨t,n,h,rfl⟩,g⟩
    rw [endings,List.mem_singleton] at g
    exact ⟨t,n,h,g⟩
  · rintro ⟨t,n,h,rfl⟩
    exact ⟨_,⟨t,n,h,rfl⟩,by rw [endings]; exact List.mem_cons_self⟩

abbrev Sentence := String × String × String

def run (x : Scene) (a : Side) : List Sentence :=
  if x.first.id = x.second.id then [] else
    (pronounced x a).flatMap fun v =>
      (noun x a .first).flatMap fun f =>
        (noun x a .second).map fun s => (f,s,v)

def Means (x : Scene) (a : Side) (w : Sentence) :=
  x.first.id ≠ x.second.id ∧ Word x a w.2.2 ∧
  Names x.first (role a .first) w.1 ∧ Names x.second (role a .second) w.2.1

-- connects: Panini.Whole.SightRoles | Panini.Whole.PresentGrade | exact | A finite word expresses the same agent that supplies its number and governs the case of each nominal.
theorem exact (x : Scene) (a : Side) (w : Sentence) :
    w ∈ run x a ↔ Means x a w := by
  rcases w with ⟨f,s,v⟩
  by_cases e : x.first.id = x.second.id
  · simp [run,e,Means]
  · simp only [run,if_neg e,List.mem_flatMap,List.mem_map,Prod.mk.injEq,names,spelled]
    constructor
    · rintro ⟨_,d,_,h,_,k,rfl,rfl,rfl⟩
      exact ⟨e,d,h,k⟩
    · rintro ⟨_,d,h,k⟩
      exact ⟨_,d,_,h,_,k,rfl,rfl,rfl⟩

def Domain (x : Scene) :=
  x.first.id ≠ x.second.id ∧ Tense.Present x.time ∧
  (x.first.noun.Available ∧ 0 < x.first.count) ∧
  (x.second.noun.Available ∧ 0 < x.second.count)

theorem progress (x : Scene) (a : Side) : Domain x ↔ ∃ w, w ∈ run x a := by
  simp only [exact]
  constructor
  · rintro ⟨e,t,f,s⟩
    obtain ⟨u,h⟩ := (usable _ (role a .first)).mpr f
    obtain ⟨v,k⟩ := (usable _ (role a .second)).mpr s
    have p : 0 < (who x a).count := by cases a <;> first | exact f.2 | exact s.2
    obtain ⟨n,d⟩ := (Alternating.has_number _).mp p
    exact ⟨(u,v,finite x.action n),e,⟨t,n,d,rfl⟩,h,k⟩
  · rintro ⟨_,e,t,h,k⟩
    exact ⟨e,t.1,(usable ..).mp ⟨_,h⟩,(usable ..).mp ⟨_,k⟩⟩

end Panini.Whole.Sight
