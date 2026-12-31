import Panini.Whole.PersonalBack

/-!
# Choosing the substitution through the original m

Case-specific prescriptions are evaluated on original endings. Where
no substitution licenses itself, the original front is carried over.
The subject here is an uncompounded personal pronoun with no medial
insert. Identity and count are the same at both edit sites.
-/

namespace Panini.Whole.Personal
open Batch Certified
open B063 (Case Count)
open B169 (Person Register Letters)
open Declension.Personal (Op Change Region replacement)
open PronounChanges

inductive FrontRule where
  | pair | many | single | recipient | owner | individual
  deriving DecidableEq

def FrontRule.index : FrontRule → Nat
  | .pair => 92 | .many => 93 | .single => 94
  | .recipient => 95 | .owner => 96 | .individual => 97

def frontText (p : Person) : FrontRule → String
  | .pair => B169.paired p "yuva" "āva"
  | .many => B169.paired p "yūya" "vaya"
  | .single => B169.paired p "tva" "aha"
  | .recipient => B169.paired p "tubhya" "mahya"
  | .owner => B169.paired p "tava" "mama"
  | .individual => B169.paired p "tva" "ma"

def produces (p : Person) (f : FrontRule) :=
  (frontText p f).data ++ ['a','d']

def cut (q : PersonalQuery) (f : FrontRule) : Locus :=
  ⟨f.index,q.member,B169.splitM (B169.original (q.member.person.getD .speaker))⟩

def tryFront (q : PersonalQuery) : FrontRule → Bool
  | .pair => two q
  | .many => explicit "jas" "yūya" "vaya" q
  | .single => explicit "su" "tva" "aha" q
  | .recipient => explicit "ṅe" "tubhya" "mahya" q
  | .owner => explicit "ṅas" "tava" "mama" q
  | .individual => one q

def FrontSpec (q : PersonalQuery) : FrontRule → Prop
  | .pair => twoSpec q
  | .many => Explicit .nom .pl "yūya" "vaya" q
  | .single => Explicit .nom .sg "tva" "aha" q
  | .recipient => Explicit .dat .sg "tubhya" "mahya" q
  | .owner => Explicit .gen .sg "tava" "mama" q
  | .individual => oneSpec q

theorem front_iff (q : PersonalQuery) (f : FrontRule) :
    tryFront q f = true ↔ FrontSpec q f := by
  cases f
  · exact exactTwo.iff_spec q
  · exact exactJas.iff_spec q
  · exact exactSu.iff_spec q
  · exact exactDative.iff_spec q
  · exact exactGenitive.iff_spec q
  · exact exactOne.iff_spec q

def candidates : List FrontRule := [.pair,.many,.single,.recipient,.owner,.individual]

def passes (r : Register) (x : Cell) (f : FrontRule) :=
  let q := ask r x (produces x.person f)
  locate (cut q f) && tryFront q f

def front (x : Cell) : Option FrontRule :=
  match x.row,x.number with
  | _,.du => some .pair
  | .nom,.pl => some .many
  | .nom,.sg => some .single
  | .dat,.sg => some .recipient
  | .gen,.sg => some .owner
  | _,.sg => some .individual
  | _,.pl => none

theorem all_fronts (r : Register) (x : Cell) :
    candidates.filter (passes r x) = (front x).toList := by
  obtain ⟨p,c,n⟩ := x
  cases p <;> cases c <;> cases n <;> cases r <;> decide +kernel

def AtFront (q : PersonalQuery) (f : FrontRule) := locusSpec (cut q f) ∧ FrontSpec q f

theorem first (r : Register) (x : Cell) (f : FrontRule) :
    AtFront (ask r x (produces x.person f)) f ↔ front x = some f := by
  have h : f ∈ candidates := by cases f <;> decide
  have j : f ∈ candidates.filter (passes r x) ↔ f ∈ candidates ∧ passes r x f = true :=
    List.mem_filter
  rw [all_fronts,Option.mem_toList,Option.mem_def,and_iff_right h] at j
  rw [j,passes,Bool.and_eq_true,exactLocus.iff_spec,front_iff]
  rfl


theorem front_result (r : Register) (x : Cell) (f : FrontRule) (ys : Letters) :
    AtFront (ask r x ys) f ↔ front x = some f ∧ ys = produces x.person f := by
  constructor
  · rintro ⟨h,k⟩
    have e : ys = produces x.person f := by
      cases f <;> cases u : x.person <;>
        simp [FrontSpec,twoSpec,oneSpec,Explicit,Front,Result,ask,speaker,u] at k <;>
        exact k.2
    subst ys
    exact ⟨(first ..).mp ⟨h,k⟩,rfl⟩
  · rintro ⟨j,rfl⟩
    exact (first ..).mpr j

def Chosen (r : Register) (x : Cell) (ys : Letters) : Option FrontRule → Prop
  | some f => AtFront (ask r x ys) f
  | none => (∀ f t, ¬ AtFront (ask r x t) f) ∧ ys = B169.original x.person

def left (x : Cell) := ((front x).map (frontText x.person)).getD
  (String.mk (beginning x.person))

theorem chosen (r : Register) (x : Cell) (ys : Letters) (f : Option FrontRule) :
    Chosen r x ys f ↔ f = front x ∧ ys = (left x).data ++ ['a','d'] := by
  cases f with
  | some f =>
    rw [Chosen,front_result]
    cases h : front x <;> simp [left,h,produces]
    exact ⟨fun ⟨e,k⟩ => ⟨e.symm,e ▸ k⟩,fun ⟨e,k⟩ => ⟨e.symm,e ▸ k⟩⟩
  | none =>
    simp only [Chosen,front_result]
    cases h : front x with
    | none =>
      have q : B169.original x.person = beginning x.person ++ ['a','d'] := by
        cases x.person <;> rfl
      simp [q,left,h]
    | some g =>
      simp [h]

end Panini.Whole.Personal
