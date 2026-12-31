import Panini.Whole.LoosePrint

/-!
# A single candidate sufficient for membership

In this vocabulary, u and ī distinguish the ktvā tokens, o and
y the ṇamul tokens. Use this as a hint only. The verifier must
still check the entire spelling, including both nasal boundaries.
-/

namespace Panini.Whole.Loose
open Bhuj
open Group (Part)

abbrev Hint := Act × Suffix

def hint : Char → Option Hint
  | 'u' => some (.eat,.ktva)
  | 'ī' => some (.drink,.ktva)
  | 'o' => some (.eat,.namul)
  | 'y' => some (.drink,.namul)
  | _ => none

def observe (w : String) := w.data.filterMap hint

def suggest : List Hint → List Part
  | [] => []
  | (a,.ktva) :: l => ⟨a,0⟩ :: suggest l
  | (a,.namul) :: _ :: l => ⟨a,1⟩ :: suggest l
  | [(a,.namul)] => [⟨a,1⟩]

def candidate (w : String) := suggest (observe w)

theorem joined (u w : String) : observe (u ++ w) = observe u ++ observe w := by
  simp [observe,List.filterMap_append]

theorem observe_gerund (a : Act) (d : Bool) (e : Next) :
    observe (chunk a d e .gerund) =
      if d then [(a,.ktva),(a,.ktva)] else [(a,.ktva)] := by
  cases a <;> cases d <;> rfl

theorem observe_nasal (a : Act) (d : Bool) (e : Next) (u v : Bool) :
    observe (chunk a d e (.nasal u v)) = [(a,.namul),(a,.namul)] := by
  cases a <;> cases e <;> cases u <;> cases v <;> rfl

theorem double (a : Act) (e f g : Next) (w : String) :
    chunk a true e .gerund ++ w =
      chunk a false f .gerund ++ (chunk a false g .gerund ++ w) := by
  simp [chunk,say,String.join,String.append_assoc]

theorem rebuild (ps : List Part) (cs : List Choice) (h : usable ps cs) :
    let q := candidate (write ps cs)
    nextPart q = nextPart ps ∧ ∃ ds, usable q ds ∧ write ps cs = write q ds := by
  induction ps generalizing cs with
  | nil =>
    cases cs with
    | nil => exact ⟨rfl,[],trivial,rfl⟩
    | cons => contradiction
  | cons p ps ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨k,ds,m,n⟩ := ih cs h.2
      dsimp only [candidate] at k m n ⊢
      rw [write,joined]
      cases c with
      | gerund =>
        rw [observe_gerund]
        cases j : many p with
        | false =>
          refine ⟨rfl,.gerund :: ds,⟨by simp [menus,many],m⟩,?_⟩
          simp only [Bool.false_eq_true,if_false,List.singleton_append,suggest,write,k,← n]
          rfl
        | true =>
          refine ⟨rfl,.gerund :: .gerund :: ds,⟨by simp [menus,many],by simp [menus,many],m⟩,?_⟩
          simp only [if_true,List.cons_append,List.nil_append,suggest,write,k,← n]
          exact double ..
      | nasal u v =>
        rw [observe_nasal]
        have j : many p = true := by
          have s := h.1
          cases e : many p
          · simp [e,menus] at s
          · rfl
        rw [j]
        refine ⟨rfl,.nasal u v :: ds,⟨anyChoice _,m⟩,?_⟩
        simp only [List.cons_append,List.nil_append,suggest,write,k,← n]
        rfl

end Panini.Whole.Loose
