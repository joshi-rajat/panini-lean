import Panini.Whole.CliticMotion

/-!
# Distinguishing three case permissions by all their outputs

Compare analyses in ordinary speech, for an identified object in the
same sentence environment. Only the clause facts vary. The number,
person, links, contour supply and visible preceding words stay fixed.
There are three possibilities at this interface, accusative alone,
dative alone and both cases.
-/

namespace Panini.Whole.Clitic
open Batch Certified SentenceAccent
open B183 (Contour)
open Personal (Cell)
open CaseAssignment (Clause ObjectIn)

def Suitable (d : Motion) (n : B063.Count) :=
  Nominal.Numbered d.count n ∧
    Compatible (object d n) (d.pitches (object d n)) ∧
    Compatible (goal d n) (d.pitches (goal d n))

def Ordinary (v : Clause) := ObjectIn v ∧ v.register = .speech

def Acc (v : Clause) := ¬ Objects.Omitted v
def Dat (v : Clause) := Objects.Omitted v ∨ Objects.Destination v

def CanSay (d : Motion) (x : Cell) (o : Form) :=
  ∃ b, Active d.context x b ∧ o = candidate x (d.pitches x) b

def Language (d : Motion) (v : Clause) (o : Form) :=
  o ∈ (contextual Objects.plan).outputs {d with facts := v}

theorem menu (d : Motion) (n : B063.Count) (a : Suitable d n) (v : Clause) (g : Ordinary v)
    (o : Form) :
    Language d v o ↔
      (Acc v ∧ CanSay d (object d n) o) ∨ (Dat v ∧ CanSay d (goal d n) o) := by
  let z : Motion := {d with facts := v}
  have all : Language d v o ↔ ∃ x, Emits z x o := by
    change o ∈ (governed Objects.plan z).map Prod.snd ↔ _
    rw [List.mem_map]
    exact ⟨fun ⟨⟨⟨⟨x,h⟩,b⟩,w⟩,k,e⟩ => by
        change w = o at e
        subst w
        exact ⟨x,h,b,k⟩,
      fun ⟨x,h,b,k⟩ => ⟨_,k,rfl⟩⟩
  rw [all]
  have no : ¬ Objects.Offering v := by simp [Objects.Offering,g.2]
  constructor
  · rintro ⟨x,k⟩
    obtain ⟨⟨p,b,u⟩,_,t⟩ := (emits ..).mp k
    have j : x.number = n := Option.some.inj
      (((Nominal.column ..).mpr b).symm.trans ((Nominal.column ..).mpr a.1))
    obtain ⟨_,e⟩ := (Objects.permission ..).mp u
    rcases e with ⟨f,c⟩|⟨f,c|⟨h,c⟩|⟨h,_⟩⟩
    · have y : x = goal d n := by
        cases x; simp only [goal,Cell.mk.injEq]; exact ⟨p,c,j⟩
      subst x
      exact .inr ⟨.inl f,t⟩
    · have y : x = object d n := by
        cases x; simp only [object,Cell.mk.injEq]; exact ⟨p,c,j⟩
      subst x
      exact .inl ⟨f,t⟩
    · have y : x = goal d n := by
        cases x; simp only [goal,Cell.mk.injEq]; exact ⟨p,c,j⟩
      subst x
      exact .inr ⟨.inr h,t⟩
    · exact False.elim (no h)
  · rintro (⟨e,t⟩|⟨e,t⟩)
    · exact ⟨object z n,(emits ..).mpr ⟨(object_case ..).mpr ⟨a.1,g.1,e⟩,a.2.1,t⟩⟩
    · exact ⟨goal z n,(emits ..).mpr ⟨(goal_case ..).mpr ⟨a.1,g.1,e⟩,a.2.2,t⟩⟩


def Merged (d : Motion) (n : B063.Count) :=
  mode d.context = .mandatory ∧ n ≠ .sg

theorem mandatory (d : Motion) (k : mode d.context = .mandatory)
    (x : Cell) (g : Eligible x) (o : Form) :
    CanSay d x o ↔ o = substitute x := by
  obtain ⟨a,b⟩ := (settings _).2.1.mp k
  simp [CanSay,Bool.exists_bool,Active,a,b,g,candidate]

theorem together (d : Motion) (n : B063.Count) (a : Suitable d n)
    (h : Merged d n) (v : Clause) (g : Ordinary v) (o : Form) :
    Language d v o ↔ o = substitute (object d n) := by
  have u : substitute (object d n) = substitute (goal d n) :=
    Prod.ext ((contrast d n).2.mpr h.2) rfl
  rw [menu d n a v g,mandatory _ h.1 _ (.inr (.inr rfl)),
    mandatory _ h.1 _ (.inr (.inl rfl)),← u]
  by_cases b : Objects.Omitted v <;> simp [Acc,Dat,b,or_iff_left_iff_imp]

theorem outside (d : Motion) (k : mode d.context ≠ .mandatory) (x y : Cell)
    (u : canonical x ≠ canonical y) :
    ∃ o, CanSay d x o ∧ ¬CanSay d y o := by
  have p : Active d.context x false := by
    change ¬(Open d.context ∧ Eligible x) ∨ Optional d.context
    by_cases a : Optional d.context
    · exact .inr a
    · exact .inl (fun j => k ((settings _).2.1.mpr ⟨j.1,a⟩))
  refine ⟨_,⟨false,p,rfl⟩,?_⟩
  rintro ⟨b,_,e⟩
  cases b
  · exact u (congrArg Prod.fst e)
  · exact separate y x (congrArg Prod.fst e).symm

def Distinct (d : Motion) (n : B063.Count) :=
  (∃ o, CanSay d (object d n) o ∧ ¬CanSay d (goal d n) o) ∧
  (∃ o, CanSay d (goal d n) o ∧ ¬CanSay d (object d n) o)

theorem separate_cases (d : Motion) (n : B063.Count) (h : ¬ Merged d n) : Distinct d n := by
  by_cases k : mode d.context = .mandatory
  · have j : substitute (object d n) ≠ substitute (goal d n) :=
      fun e => h ⟨k,(contrast d n).2.mp (congrArg Prod.fst e)⟩
    have x : Eligible (object d n) := .inr (.inr rfl)
    have y : Eligible (goal d n) := .inr (.inl rfl)
    simp only [Distinct,mandatory d k _ x,mandatory d k _ y]
    exact ⟨⟨_,rfl,j⟩,⟨_,rfl,j.symm⟩⟩
  · exact ⟨outside _ k _ _ (contrast d n).1,outside _ k _ _ (contrast d n).1.symm⟩

-- connects: Panini.Whole.CliticMotion | Panini.Whole.CliticGrid | same_language | Recover both case permissions from all possible word and pitch outputs except for obligatory shortening in dual and plural.
theorem same_language (d : Motion) (n : B063.Count) (a : Suitable d n)
    (u v : Clause) (p : Ordinary u) (q : Ordinary v) :
    (∀ o, Language d u o ↔ Language d v o) ↔
      Merged d n ∨ ((Acc u ↔ Acc v) ∧ (Dat u ↔ Dat v)) := by
  constructor
  · intro e
    by_cases k : Merged d n
    · exact .inl k
    obtain ⟨⟨s,g,h⟩,⟨t,f,j⟩⟩ := separate_cases d n k
    have i := e s
    have l := e t
    rw [menu _ _ a _ p,menu _ _ a _ q] at i l
    simp only [g,h,and_true,and_false,or_false] at i
    simp only [f,j,and_true,and_false,false_or] at l
    exact .inr ⟨i,l⟩
  · rintro (k | ⟨x,y⟩) o
    · rw [together _ _ a k _ p,together _ _ a k _ q]
    · rw [menu _ _ a _ p,menu _ _ a _ q,x,y]

end Panini.Whole.Clitic
