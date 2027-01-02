import Panini.Whole.FordLanguage

/-!
# Three controlled yes/no questions distinguish all observable settings

A question supplies a finite set of permitted analyses, an event with
its possession evidence and a proposed continuous spelling. We ask
whether the model licenses that spelling. An observed absence from a
corpus does not answer a negative question. The flags can be varied
separately to examine each assumption. There is no claim of eight
historical schools or of access to such judgments in a text.
-/

namespace Panini.Whole.FordTests
open FordSchools (Policy)
open FordScene (conventional river)
open FordSight (Event)
open ToolRivals (Input)

structure Model where
  broader : Bool
  policy : Policy

structure Question where
  xs : List Input
  e : Event
  z : String

def accepts (m : Model) (q : Question) :=
  (FordLanguage.license m.broader q.xs q.e m.policy).contains q.z

def Equivalent (m n : Model) := ∀ q, accepts m q = accepts n q

def riverOnly : Question := ⟨[river],FordSight.sample .cow,"gomatyavatāraṃpaśyati"⟩
def hiatus : Question := ⟨[conventional],FordSight.sample .cow,"gomatiavatāraṃpaśyati"⟩
def doubled : Question := ⟨[conventional],FordSight.sample .cow,"gomattyavatāraṃpaśyati"⟩

abbrev Code := Bool × Bool × Bool

def ask (m : Model) : Code := (accepts m riverOnly,accepts m hiatus,accepts m doubled)
def key (m : Model) : Code :=
  (m.broader,m.policy.hiatus,decide (m.policy.doubling ≠ .sakalya))

theorem answers (m : Model) : ask m = key m := by
  rcases m with ⟨b,h,d⟩
  cases b <;> cases h <;> cases d <;> decide +kernel

/-- The observable flags suffice for an arbitrary input, including
invalid records and sets of candidates with repeated entries. -/
theorem congruent (m n : Model) (a : key m = key n) : Equivalent m n := by
  obtain ⟨f,h,d⟩ := Prod.mk.inj a |>.imp_right Prod.mk.inj
  change m.broader = n.broader at f
  change m.policy.hiatus = n.policy.hiatus at h
  have t : m.policy.doubling ≠ .sakalya ↔ n.policy.doubling ≠ .sakalya := by
    simpa only [decide_eq_decide] using d
  intro q
  apply Bool.eq_iff_iff.mpr
  simp only [accepts,List.contains_iff_mem,FordLanguage.exact,f]
  refine and_congr_right fun _ => exists_congr fun b => and_congr_right fun _ => ?_
  simp only [FordSchools.Derives,FordSchools.conditions,FordSchools.Conditions,h,t]

-- connects: Panini.Whole.FordLanguage | Panini.Whole.FordSchools | identifies | Three spelling judgments determine all predictions across every permitted lexical analysis and event.
theorem identifies (m n : Model) : ask m = ask n ↔ Equivalent m n := by
  constructor
  · rw [answers,answers]
    exact congruent m n
  · intro h
    unfold ask
    rw [h riverOnly,h hiatus,h doubled]

def representative (c : Code) : Model :=
  ⟨c.1,c.2.1,if c.2.2 then .unrestricted else .sakalya⟩

theorem realizes (c : Code) : ask (representative c) = c := by
  rw [answers]
  rcases c with ⟨a,b,d⟩
  cases d <;> rfl

/-- Removing the meaning annotation gives the same answer under either
naming rule for any spelling, event and recitation policy. -/
theorem unannotated (p : Policy) (e : Event) (z : String) :
    (∃ xs, z ∈ FordLanguage.license true xs e p) ↔
    ∃ xs, z ∈ FordLanguage.license false xs e p := by
  rw [FordLanguage.closure true false,FordLanguage.closure false false]

private def pairs := [(false,false),(false,true),(true,false),(true,true)]
private theorem all (x : Bool × Bool) : x ∈ pairs := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> decide

private theorem four : ∀ x ∈ pairs, ∀ y ∈ pairs, ∀ z ∈ pairs, ∀ u ∈ pairs, ∀ v ∈ pairs,
    ¬ [x,y,z,u,v].Nodup := by decide +kernel

/-- Even choosing the second question after seeing the first answer
cannot distinguish all settings. In fact no two Boolean tests can. -/
theorem minimum (result : Model → Bool × Bool) :
    ¬ ∀ m n, result m = result n → Equivalent m n := by
  intro h
  let f : Code → Bool × Bool := fun c => result (representative c)
  have k (c d : Code) : f c = f d ↔ c = d := by
    constructor
    · intro u
      have g := (identifies ..).mpr (h _ _ u)
      rwa [realizes,realizes] at g
    · rintro rfl
      rfl
  refine four (f (false,false,false)) (all _) (f (false,false,true)) (all _)
    (f (false,true,false)) (all _) (f (false,true,true)) (all _)
    (f (true,false,false)) (all _) ?_
  simp [List.nodup_cons,k]

theorem adaptive (first : Question) (second : Bool → Question) :
    ¬ ∀ m n, (accepts m first,accepts m (second (accepts m first))) =
      (accepts n first,accepts n (second (accepts n first))) → Equivalent m n :=
  minimum (fun m => (accepts m first,accepts m (second (accepts m first))))

end Panini.Whole.FordTests
