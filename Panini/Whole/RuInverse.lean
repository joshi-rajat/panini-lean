import Panini.Whole.RuCells

/-!
# Unknown ordinary stem and unknown count in connected speech

Recover the body once. Try precisely the five possible cells.
The last four letters of that body are contributed by the plural
ending on a plural reading. The singular keeps those letters.
-/

namespace Panini.Whole.Ru.Noun
open Batch Nominal Construction
open B063 (Case Count)
open Grammar.Paradigm (Gender)

open Integration Grammar

abbrev Label := Gender × Case × Count
abbrev Analysis := String × Label

def cells : List Label :=
  [(.masc,.nom,.sg),(.masc,.dat,.pl),(.neuter,.dat,.pl),
   (.masc,.abl,.pl),(.neuter,.abl,.pl)]

theorem cells_iff (g : Gender) (c : Case) (n : Count) :
    (g,c,n) ∈ cells ↔ Route g c n := by
  cases g <;> cases c <;> cases n <;> simp [cells,Route]

def restore (b : String) (n : Count) :=
  let root := if n = .pl then b.data.take (b.data.length - 4) else b.data
  String.mk (root ++ ['a'])

theorem restores {s b : String} (h : BaseOf s b) (n : Count) :
    restore (front b n) n = s := by
  cases n <;> simp [restore,front,String.data_append,← h.1]

variable {I : Type} (p : Construction I)

def analyze (a : Policy) (r : Right) (x : I) (w : String) : List Analysis :=
  let b := extract r.sounds w
  if (Ru.grammar a).outputs (r.site b) |>.contains w then
    (cells.map (fun z => (restore b z.2.2,z))).filter fun (s,_,c,n) =>
      (Retroflex.base? s).any (fun v => front v n == b) &&
      (p.rows x (Roles.nominalCount n)).contains c
  else []

theorem entry (a : Policy) (r : Right) (x : I) (w s : String)
    (g : Gender) (c : Case) (n : Count) :
    (s,g,c,n) ∈ analyze p a r x w ↔ ∃ b,
      BaseOf s b ∧ p.permits x n c ∧ Route g c n ∧
      w ∈ (Ru.grammar a).outputs (r.site (front b n)) := by
  have check (z : String) :
      (Retroflex.base? s).any (fun v => front v n == z) = true ↔
      ∃ v, BaseOf s v ∧ front v n = z := by
    cases h : Retroflex.base? s <;> simp [← parse_iff,h]
  unfold analyze
  simp only [List.contains_iff_mem]
  split
  · rename_i k
    rw [List.mem_filter]
    simp only [Bool.and_eq_true,List.contains_iff_mem,p.exactRows,check]
    constructor
    · rintro ⟨u,⟨v,h,j⟩,q⟩
      obtain ⟨z,m,l⟩ := List.mem_map.mp u
      obtain ⟨_,rfl⟩ := Prod.mk.inj l
      exact ⟨v,h,q,(cells_iff ..).mp m,by rw [j]; exact k⟩
    · rintro ⟨v,h,q,m,y⟩
      have j : extract r.sounds w = front v n := recover y
      refine ⟨List.mem_map.mpr ⟨(g,c,n),(cells_iff ..).mpr m,?_⟩,⟨v,h,j.symm⟩,q⟩
      simp [j,restores h]
  · rename_i k
    refine iff_of_false (by simp) ?_
    rintro ⟨v,_,_,_,y⟩
    have j : extract r.sounds w = front v n := recover y
    exact k (by rw [j]; exact y)

-- connects: Panini.Whole.RuExtract | Panini.Whole.RuCells | inverse | Five possible cells and one extracted body recover the complete connected nominal histories for every cardinal count.
theorem inverse (split : Bool) (a : Policy) (r : Right) (x : I) (w s : String)
    (g : Gender) (c : Case) (n : Count) (k : Nat) :
    ((s,g,c,n) ∈ analyze p a r x w ∧ Numbered k n) ↔
      Derives p split a r ⟨x,s,g,k⟩ c n w := by
  rw [entry,derives]
  simp only [Ready]
  exact ⟨fun ⟨⟨b,h,f,m,v⟩,z⟩ => ⟨b,⟨h,z,f,m⟩,v⟩,
    fun ⟨b,⟨h,z,f,m⟩,v⟩ => ⟨⟨b,h,f,m,v⟩,z⟩⟩

theorem budget (a : Policy) (r : Right) (x : I) (w : String) :
    (analyze p a r x w).length ≤ 5 := by
  simp only [analyze]
  split
  · exact Nat.le_trans (List.length_filter_le ..) (by rw [List.length_map]; decide)
  · decide

end Panini.Whole.Ru.Noun
