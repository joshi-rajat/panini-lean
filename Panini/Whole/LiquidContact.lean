import Panini.Whole.LiquidRoles

/-!
# Two adjacent contacts in one phrase

The singular finite word ends in i. Both licensed treatments before
the adverb still begin in p. That consonant lets the preceding final m
surface as either anusvāra or its homorganic nasal. We retain a single
unaccented stream, in the same spelling convention as DrinkGrade.
No optional consonant doubling is tried beyond these two junctions.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.127.htm
-/

namespace Panini.Whole.Liquid
open Batch Grammar Certified
open DrinkGrade (Cue)

def tail (c : Cue) (glide : Bool) : String :=
  (if glide then "pibaty" else "pibati") ++ (if c = .place then "atra" else "adhunā")

theorem sounds (c : Cue) :
    Quench.sound c .sg = [tail c false,tail c true] := by cases c <;> rfl

theorem verb (x : Input) (h : x.agent.count = 1) (v : String) :
    v ∈ DrinkGrade.run (actual x) ↔ Tense.Present x.time ∧
      ∃ b, v = tail x.cue b := by
  have chosen (k : Personal.Agreement) :
      DrinkGrade.Agrees (actual x) k ↔ k = Quench.cell .sg := by
    rcases k with ⟨p,n⟩
    change p = .prathama ∧ Personal.CountFits x.agent.count n ↔ _
    rw [h]
    cases p <;> cases n <;> simp [Personal.CountFits,Quench.cell,Sight.number]
  have t : (∃ b, v = tail x.cue b) ↔ v ∈ Quench.sound x.cue .sg := by
    rw [sounds]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨fun ⟨b,k⟩ => by cases b <;> simp [k],
      fun d => d.elim (fun k => ⟨_,k⟩) (fun k => ⟨_,k⟩)⟩
  rw [DrinkGrade.sound_complete,DrinkGrade.Surface,t,Quench.sound,List.mem_map]
  have d : DrinkGrade.Gate (actual x) := ⟨rfl,rfl⟩
  have f : PresentGrade.Frame (actual x).verb ↔ Tense.Present x.time :=
    ⟨fun k => k.1,fun k => ⟨k,rfl,rfl⟩⟩
  simp only [d,true_and,f,chosen,exists_eq_left]
  simp [actual,eq_comm]

def nasal (labial : Bool) := if labial then "am" else "aṃ"

theorem grants :
    Oblation.nasal .p .anusvara = true ∧ Oblation.nasal .p (.bare .m) = true := by
  rw [Oblation.nasal_iff,Oblation.nasal_iff]
  have f : Sibilants.FinalMSpec (Meal.nasal .p) :=
    (Sibilants.exactFinalM.iff_spec _).mp rfl
  exact ⟨⟨f,(Consonants.exactFinalAnusvara.iff_spec _).mp rfl⟩,
    f,(Consonants.exactFinalAnusvara.iff_spec _).mp rfl⟩

def span (c : Cue) (labial glide : Bool) := nasal labial ++ tail c glide

def join (u v : String) :=
  if u.toList.getLast? = some 'm' ∧ v.toList.head? = some 'p' then
    Oblation.nasals (String.mk u.toList.dropLast) v .p
  else []

-- connects: Panini.Certified.Sibilants | Panini.Certified.Consonants | contact | A p survives both right-hand treatments and licenses both realizations of the case ending at its left.
theorem contact (b : String) (c : Cue) (g : Bool) (w : String) :
    w ∈ join (b ++ "am") (tail c g) ↔ ∃ m, w = b ++ span c m g := by
  have init : (tail c g).toList.head? = some 'p' := by cases c <;> cases g <;> rfl
  have cut : (b ++ "am").toList = b.toList ++ ['a','m'] := rfl
  have last : (b ++ "am").toList.getLast? = some 'm' := by
    rw [cut,List.getLast?_append]; rfl
  have middle : String.mk (b ++ "am").toList.dropLast = b ++ "a" := by
    rw [cut,List.dropLast_append_cons]; rfl
  rw [join,if_pos ⟨last,init⟩,middle]
  have a : Oblation.nasals (b ++ "a") (tail c g) .p =
      [b ++ span c false g,b ++ span c true g] := by
    rw [Oblation.nasals,List.filter_cons,List.filter_cons,grants.1,grants.2]
    simp only [List.filter_nil,↓reduceIte,List.map_cons,List.map_nil,String.append_assoc]
    rfl
  rw [a]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  exact ⟨fun d => d.elim (fun k => ⟨_,k⟩) (fun k => ⟨_,k⟩),
    fun ⟨m,k⟩ => by cases m <;> simp [k]⟩

end Panini.Whole.Liquid
