import Panini.Whole.Command
import Panini.Whole.StakeWord

/-!
# The two words in isolation

A separate diagnostic permits the whole noun vocabulary at pause.
The second word is still the addressed command. Comparing the isolated
noun to a joined substring would be unsound at a changing boundary.
-/

namespace Panini.Whole.Cases.Test
open Batch Nouns
open B063 (Case Count)
variable {I : Type} (p : Cases.Test I)

def Realizes (s : Bool) (i : I) (e : Entry) (k : Nat) (c : Case) (w : String) :=
  ∃ n x h, (((c,n),x,h),w) ∈ (grammar p.plan s).run ⟨i,e,k⟩

theorem realized_iff (s : Bool) (i : I) (e : Entry) (k : Nat) (c : Case) (w : String) :
    p.Realizes s i e k c w ↔
      ∃ n, Nominal.Numbered k n ∧ (c,n) ∈ analyze e w ∧ p.plan.permits i n c := by
  simp only [Realizes,inverse,read_iff]

theorem apart {s t : Bool} {i j : I} {e d : Entry} {k : Nat} {w : String}
    (a : p.Realizes s i e k .gen w) (b : p.Realizes t j d k .acc w) : False := by
  obtain ⟨n,f,h,_⟩ := (p.realized_iff ..).mp a
  obtain ⟨m,g,l,_⟩ := (p.realized_iff ..).mp b
  exact Stake.separate (s := s) (t := t) (e := e) (d := d) (k := k) (w := w)
    ((Nouns.reverse ..).mpr ⟨n,f,h⟩) ((Nouns.reverse ..).mpr ⟨m,g,l⟩)

end Panini.Whole.Cases.Test

namespace Panini.Whole.Oblation
open Batch Directive Nouns
open B063 (Case Count)

def words (s first : Bool) (i : Event) (e : Entry) (k : Nat) :=
  if registered i then
    (verbs first i.speech i.verb).flatMap fun p =>
      ((Nouns.grammar test.plan s).run ⟨i,e,k⟩).map fun a => (a.1.1.1,a.2,p.2)
  else []

theorem paired (s first : Bool) (i : Event) (e : Entry) (k : Nat) (c : Case) (w v : String) :
    (c,w,v) ∈ words s first i e k ↔
      Participants i ∧ Directive.Eligible i.speech ∧ v = target i.verb ∧
        test.Realizes s i e k c w := by
  unfold words
  split
  · rename_i h
    simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq,(people ..).mp h,true_and]
    constructor
    · rintro ⟨⟨p,u⟩,hp,⟨⟨⟨d,n⟩,x,t⟩,y⟩,a,eq⟩
      obtain ⟨q,_,l⟩ := (spells_iff ..).mp hp
      obtain ⟨rfl,rfl,rfl⟩ := eq
      exact ⟨q,l,n,x,t,a⟩
    · rintro ⟨q,rfl,n,x,t,a⟩
      exact ⟨(_,target i.verb),(spells_iff ..).mpr ⟨q,rfl,rfl⟩,(((c,n),x,t),w),a,rfl,rfl,rfl⟩
  · rename_i h
    simp [← people,h]

-- connects: Panini.Whole.Oblation | Panini.Whole.Context | isolated | Settle both words in isolation for all ordinary and alternating entries at every raw object count.
theorem isolated (s first : Bool) (i : Event) (e : Entry) (k : Nat) (c : Case) (w v : String) :
    (c,w,v) ∈ words s first i e k ↔
      Ready i ∧ v = target i.verb ∧ CaseFor i c ∧
        ∃ n, Nominal.Numbered k n ∧ (c,n) ∈ analyze e w := by
  simp only [paired,Cases.Test.realized_iff,governs,Ready]
  exact ⟨fun ⟨p,q,u,n,a,b,f,g⟩ => ⟨⟨p,q,f⟩,u,g,n,a,b⟩,
    fun ⟨⟨p,q,f⟩,u,g,n,a,b⟩ => ⟨p,q,u,n,a,b,f,g⟩⟩

theorem discriminates {s t f g : Bool} {i j : Event} {e d : Entry}
    {k : Nat} {c c' : Case} {w u v : String}
    (a : (c,w,u) ∈ words s f i e k) (b : (c',w,v) ∈ words t g j d k) :
    Offering i ↔ Offering j := by
  have h := ((isolated ..).mp a).2.2.1
  have m := ((isolated ..).mp b).2.2.1
  have p := ((paired ..).mp a).2.2.2
  have q := ((paired ..).mp b).2.2.2
  rcases h with ⟨l,rfl⟩|⟨l,rfl⟩ <;> rcases m with ⟨r,rfl⟩|⟨r,rfl⟩
  · exact iff_of_true l r
  · exact (test.apart p q).elim
  · exact (test.apart q p).elim
  · exact iff_of_false l r

end Panini.Whole.Oblation
