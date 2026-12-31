import Panini.Whole.EndingJoint

namespace Panini.Whole.Samasanta
open Certified CompoundsFinal CompoundSuffixes
open Batch.B183 (Contour Tone nighata)

/-- For direct praise inside a verse unit, any application of
5.4.69 implies lowering at 8.1.67. No ranking can undo either. -/
theorem praise_effect (π : Ranking) (a : Accent) (i : Input)
    (h : PraiseBlock i) (u : a.opening = .internal) (v : a.link = .direct)
    (o : Output) :
    o ∈ (grammar π a).outputs i ↔
    Valid i ∧ o = (bare i.f,nighata (a.incoming (bare i.f))) := by
  have t : Lower i a := by
    refine ⟨u,v,h.2,?_⟩
    rcases h.1 with x|x <;> rw [x] <;> decide
  have e : ¬ NegativeTat i.f := by
    rcases h.1 with x|x <;> simp [NegativeTat,x]
  have k : Blocked i := .inl h
  have j : finish i a (bare i.f) =
      (bare i.f,nighata (a.incoming (bare i.f))) := by
    rw [finish,(bare_iff i _).mpr rfl,tune,if_pos ((trigger_iff ..).mpr t)]
  rw [joint]
  constructor
  · rintro ⟨r,m,rfl⟩
    obtain ⟨z,g,w,p⟩ := (observable ..).mp m
    refine ⟨⟨z,g,w.1⟩,?_⟩
    rcases p with ⟨_,rfl⟩|⟨b,_⟩
    · exact j
    · simp [Adds,k,Exception,e] at b
  · rintro ⟨s,rfl⟩
    obtain ⟨g,w⟩ := winner_exists π i s
    exact ⟨_,(observable ..).mpr ⟨s.1,g,w,.inl ⟨.inl k,rfl⟩⟩,j⟩

namespace Examples

def make (l r : String) (a : Emphasis := .other) : Input :=
  {f := {kind := .tat,left := l,right := r},attitude := a}

def vedic (i : Input) : Input :=
  {i with f := {i.f with vedic := true,neuter := true}}

def praiseKing (l : String) := make l "rAjan" .praise
def noRoad := make "naY" "paTin"
def days := vedic (make "sarva" "ahan")
def chest := vedic {f := {kind := .tat,left := "prati",right := "uras",sense := .locative}}
def withheld := vedic
  {f := {kind := .tat,left := "su",right := "ahan",indeclinable := true}
   attitude := .praise}

def hl : Contour := [.udatta,.anudatta]
def ll : Contour := [.anudatta,.anudatta]
def accent : Accent := {incoming := fun _ => hl}

def results (b : Bool) (i : Input) :=
  (grammar (preferClass b) accent).outputs i

theorem praise_contrast :
    results false (praiseKing "su") = [(bare (praiseKing "su").f,ll)] ∧
    results false (praiseKing "ati") = [(bare (praiseKing "ati").f,ll)] ∧
    results false (praiseKing "parama") = [(attach (praiseKing "parama").f .tac,ll)] ∧
    results false (make "kim" "rAjan" .contempt) =
      [(bare (make "kim" "rAjan").f,hl)] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem overlap :
    results false days = [(replaceDay days.f,hl)] ∧
    results true days = [(replaceDay days.f,hl),(bare days.f,hl)] ∧
    results false chest = [(attach chest.f .ac,hl)] ∧
    results true chest = [(attach chest.f .tac,hl),(bare chest.f,hl)] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem suppression :
    results false noRoad = [(bare noRoad.f,hl),(attach noRoad.f .a,hl)] ∧
    results false withheld = [(bare withheld.f,ll)] ∧
    results true withheld = [(bare withheld.f,ll),(bare withheld.f,ll)] ∧
    ((grammar (preferClass true) accent).run withheld).map (fun x => x.1.1) =
      [(.hymn,.suppress),(.hymn,.skip)] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem discriminates :
    ¬ Invariant days ∧ ¬ Invariant chest ∧ Invariant withheld ∧ Invariant noRoad := by
  refine ⟨(decision_procedure days).mp rfl,(decision_procedure chest).mp rfl,
    veto_stable _ (.inl ⟨.inl rfl,rfl⟩) (.inl rfl),
    veto_stable _ (.inr (.inr ⟨rfl,.inl rfl⟩)) (.inl rfl)⟩

end Examples

end Panini.Whole.Samasanta
