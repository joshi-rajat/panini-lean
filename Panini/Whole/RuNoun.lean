import Panini.Whole.RuExtract
import Panini.Whole.PrePause

/-!
# Finding the final-as sites in ordinary declension

Run case assignment, attachment and boundary resolution before the
pause rules. The test for -as sees only the resulting underlying
ending. It has no access to the intended case, number or role.
-/

namespace Panini.Whole.Ru.Noun
open Batch Nominal Construction
open B063 (Case Count)
open Grammar.Paradigm (Gender)

structure Right where
  sounds : List B126.Phone := []
  context : Recital := {}
  unj : Bool := false

def Right.site (r : Right) (b : String) : Site := ⟨b,r.sounds,r.context,r.unj⟩

def body? (z : Tail) : Option String :=
  match z.text.data.reverse with
  | 's' :: 'a' :: rest => some (z.base ++ String.mk rest.reverse)
  | _ => none

def Route (g : Gender) (c : Case) (n : Count) :=
  (g = .masc ∧ c = .nom ∧ n = .sg) ∨ ((c = .dat ∨ c = .abl) ∧ n = .pl)

def front (b : String) (n : Count) := if n = .pl then b ++ "ebhy" else b

theorem eligible (g : Gender) (c : Case) (n : Count) (b u : String) :
    body? ⟨b,underlying g c n⟩ = some u ↔ Route g c n ∧ u = front b n := by
  cases g <;> cases c <;> cases n <;>
    simp [underlying,Route,front,body?,eq_comm (a := u)]

structure History where
  trace : Before
  tail : Tail
  body : String
  treatment : Treatment

variable {I : Type} (p : Construction I)

def generate (s : Bool) (a : Policy) (r : Right) (i : Input I) : List (History × String) :=
  ((p.before s).run i).flatMap fun h =>
    (body? h.2).toList.flatMap fun b =>
      ((Ru.grammar a).run (r.site b)).map fun k =>
        (⟨h.1,h.2,b,k.1⟩,k.2)

def Raw (i : Input I) (h : Before) (z : Tail) :=
  p.Selects i h.1 h.2.1 ∧ Attached h.2.1 h.2.2.1 h.2.2.2.1 ∧
    Resolved h.2.2.2.1 h.2.2.2.2 z

def Licenses (a : Policy) (r : Right) (i : Input I) (h : History) (w : String) :=
  Raw p i h.trace h.tail ∧
  Route i.gender h.trace.1.1 h.trace.1.2 ∧ h.body = front h.tail.base h.trace.1.2 ∧
  Permitted a (r.site h.body) h.treatment ∧ w = write (r.site h.body) h.treatment

theorem routed {i : Input I} {h z} (v : Raw p i h z) :
    BaseOf i.stem z.base ∧ z.text = underlying i.gender h.1.1 h.1.2 := by
  obtain ⟨⟨c,n⟩,q,j,l,t⟩ := h
  obtain ⟨⟨_,b,_,f⟩,⟨u,m,g,d,_,e⟩,_,_,k⟩ := v
  dsimp only at f e b d g k
  subst q
  obtain rfl := number_unique b d
  subst l z
  exact ⟨g,rfl⟩

theorem checked (s : Bool) (a : Policy) (r : Right) (i : Input I) (h : History) (w : String) :
    (h,w) ∈ generate p s a r i ↔ Licenses p a r i h w := by
  rcases h with ⟨v,z,b,t⟩
  have key (v : Before) (z : Tail) (u : String) (k : Raw p i v z) :
      body? z = some u ↔ Route i.gender v.1.1 v.1.2 ∧ u = front z.base v.1.2 := by
    obtain ⟨e,y⟩ := z
    obtain ⟨_,eq⟩ := routed p k
    change y = _ at eq
    subst y
    exact eligible ..
  simp only [generate,List.mem_flatMap,List.mem_map,Option.mem_toList,Option.mem_def]
  constructor
  · rintro ⟨⟨h,z⟩,j,b,f,⟨t,o⟩,k,m⟩
    obtain ⟨l,rfl⟩ := Prod.mk.inj m
    cases l
    have u : Raw p i h z := (p.before_iff ..).mp j
    obtain ⟨d,e⟩ := (key h z b u).mp f
    exact ⟨u,d,e,((Ru.grammar a).checked ..).mp k⟩
  · rintro ⟨u,d,e,k⟩
    exact ⟨(v,z),(p.before_iff ..).mpr u,b,(key v z b u).mpr ⟨d,e⟩,
      (t,w),((Ru.grammar a).checked ..).mpr k,rfl⟩

end Panini.Whole.Ru.Noun
