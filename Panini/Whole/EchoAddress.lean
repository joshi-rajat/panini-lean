import Panini.Whole.EchoPair
import Panini.Whole.PlutaReading

/-!
# The two vocatives before lengthening

Take one licensed vocative, including its number and its suffix
history. The first member is sentence-initial. For the second,
the identical first call is invisible under the context rule.
The source of its low pitch is 8.1.3.
-/

namespace Panini.Whole.Echo
open Batch Certified Repetition
open B183 (Contour nighata)

abbrev WordPath := Panini.Whole.Address.History

structure Request where
  noun : Panini.Whole.Address.Input
  use : Attitude
  preceding : List Form := []

def Expressive (u : Attitude) :=
  u = .envy ∨ u = .approval ∨ u = .anger ∨ u = .reproach ∨ u = .threat

def Ready (q : Request) := q.preceding = [] ∧ Expressive q.use

def scene (q : Request) : Calls.Scene := {noun := q.noun}

def expression (q : Request) (h : WordPath) (w : String) : Form :=
  {key := w,ending := [Address.ending h.affix.num],tones := Address.high q.noun}

def site (q : Request) (h : WordPath) (w : String) : Context :=
  {form := expression q h w,category := .sup,preceding := q.preceding,
   address := (Address.lexical q.noun h).address,speaker := q.use}

def source (q : Request) (h : WordPath) (w : String) : Source :=
  ⟨8,expression q h w,[]⟩

def license (q : Request) (h : WordPath) (w : String) (p : Pair) :=
  let x := site q h w
  AccentBases.vocative ⟨Address.lexical q.noun h,Address.initial q.noun⟩ &&
    offer affect onceDoubled ⟨x,p.copies⟩ && valid (source q h w) x.form p

def Double (q : Request) (h : WordPath) (w : String) (p : Pair) :=
  Address.All q.noun h w ∧ InitialAddressSpec ⟨site q h w,p.copies⟩ ∧
    Copies (source q h w) (expression q h w) p

theorem split (q : Request) (h : WordPath) (w : String) (p : Pair) :
    (h,w) ∈ Address.run q.noun ∧ license q h w p = true ↔ Double q h w p := by
  rw [Double,← Address.complete]
  apply and_congr_right
  intro e
  simp only [license,Bool.and_eq_true,(Address.accent e _).mpr rfl,true_and,
    exactInitialAddress.iff_spec,accepted]
  rfl

theorem shape (q : Request) (h : WordPath) (w : String) (p : Pair) :
    Double q h w p ↔ Address.All q.noun h w ∧ Ready q ∧ p = pair (expression q h w) := by
  rw [Double,presentation]
  apply and_congr_right
  intro a
  have v : (Address.lexical q.noun h).address = true := by
    obtain ⟨b,n,⟨_,_,k⟩,rfl,rfl⟩ := a
    exact (Address.admits q.noun.acts n).mpr k
  constructor
  · rintro ⟨⟨e,_,u,_⟩,_,_,rfl⟩
    exact ⟨⟨e,u⟩,rfl⟩
  · rintro ⟨⟨e,u⟩,rfl⟩
    exact ⟨⟨e,v,u,(repeat_iff ..).mp rfl⟩,by simp [scope,source],List.mem_cons_self,rfl⟩


def who (q : Request) (h : WordPath) (w : String) :=
  Calls.target (scene q) h.affix.num w

def again (q : Request) (h : WordPath) (w : String) : Calls.Scene :=
  {scene q with left := [⟨who q h w,.internal⟩]}

theorem hidden (q : Request) (h : WordPath) (w : String) (vs : List Bool) :
    Calls.Valid (who q h w) [] (again q h w).left vs ↔ vs = [false] := by
  cases vs with
  | nil => exact iff_of_false id (by decide)
  | cons v vs =>
    have k : ¬ Calls.General ⟨who q h w,.internal⟩ (who q h w) := by
      simp [Calls.General,Finite.Narrower]
    have j : Calls.Relevant ⟨who q h w,.internal⟩ := ⟨rfl,rfl⟩
    cases vs <;> simp [again,Calls.Valid,Calls.view,Calls.Licensed,j,k]

theorem independent (q : Request) (h : WordPath) (w : String) (p : Pair)
    (e : Double q h w p) :
    Calls.Allows (scene q) (h,[]) (w,Address.high q.noun) ∧
    Calls.Allows (again q h w) (h,[false]) (w,Address.high q.noun) ∧
    ¬ Calls.Allows (again q h w) (h,[false]) (w,p.lower) := by
  have no : ¬ Calls.Falls (again q h w) (Calls.effective (again q h w).left [false]) :=
    fun a => a.2.1 rfl
  have j := (hidden q h w [false]).mpr rfl
  refine ⟨⟨e.1,trivial,.inr ⟨fun a => a.2.1 rfl,rfl⟩⟩,
    ⟨e.1,j,.inr ⟨no,rfl⟩⟩,?_⟩
  have k : p.lower = nighata (Address.high q.noun) := (low_track ..).mpr e.2.2.2.2.2.2
  rintro ⟨_,_,⟨f,_⟩|⟨_,m⟩⟩
  · exact no f
  · exact Address.distinct q.noun (Eq.trans (Eq.symm m) k)


/-- Even replaying all legal choices of visibility, ordinary
sentence accent by itself never returns the low second copy. -/
theorem cause (q : Request) (h : WordPath) (w : String) (p : Pair)
    (a : Double q h w p) :
    ((h,[false]),w,Address.high q.noun) ∈ Calls.generate (again q h w) ∧
    (∀ vs, ((h,vs),w,p.lower) ∉ Calls.generate (again q h w)) ∧
    secondTone ⟨⟨expression q h w,true⟩,p.lower⟩ = true := by
  obtain ⟨_,v,k⟩ := independent _ _ _ _ a
  refine ⟨(Calls.certified ..).mpr v,?_,(exactSecondTone.iff_spec ..).mpr
    ⟨rfl,a.2.2.2.2.2.2⟩⟩
  intro vs m
  have j := (Calls.certified ..).mp m
  have z : vs = [false] := (hidden q h w _).mp j.2.1
  subst vs
  exact k j

end Panini.Whole.Echo
