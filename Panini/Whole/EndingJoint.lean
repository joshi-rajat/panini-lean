import Panini.Whole.EndingAccent

/-!
# From proposals to the accented compound analysis

Record the state before 5.4.88. The final two stages are
deterministic. Their input can be recovered from the morphological
part of the result, even when the pitch is wholly uninformative.
-/

namespace Panini.Whole.Samasanta
open Certified CompoundsFinal CompoundSuffixes
open Batch.B183 (Contour nighata)

abbrev Output := Result × Contour
abbrev Trace := History × Result

def finish (i : Input) (a : Accent) (r : Result) : Output :=
  (day i r,tune i a (day i r))

def enumerate (π : Ranking) (a : Accent) (i : Input) :=
  ((endings π).run i).map fun x => (x,finish i a x.2)

def Analysis (π : Ranking) (a : Accent) (i : Input) (t : Trace) (o : Output) :=
  Derives π i t.1 t.2 ∧ Day i t.2 o.1 ∧ Reading i a o.1 o.2

theorem finishes (i : Input) (a : Accent) (r : Result) (o : Output) :
    finish i a r = o ↔ Day i r o.1 ∧ Reading i a o.1 o.2 := by
  obtain ⟨s,p⟩ := o
  change _ ↔ Day i r s ∧ Reading i a s p
  rw [← day_iff,← tune_iff]
  unfold finish
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

theorem derivation (π : Ranking) (a : Accent) (i : Input) (t : Trace) (o : Output) :
    (t,o) ∈ enumerate π a i ↔ Analysis π a i t o := by
  rw [enumerate,List.mem_map,Analysis,← finishes]
  constructor
  · rintro ⟨x,k,h⟩
    obtain ⟨rfl,e⟩ := Prod.mk.inj h
    exact ⟨(checked ..).mp k,e⟩
  · rintro ⟨v,w⟩
    exact ⟨t,(checked ..).mpr v,Prod.ext rfl w⟩

def grammar (π : Ranking) (a : Accent) : Pass Input Trace Output where
  accepts := Valid
  allows := Analysis π a
  run := enumerate π a
  checked := derivation π a
  progress i := by
    rw [show Valid i ↔ ∃ h r, Derives π i h r from (endings π).progress i]
    constructor
    · rintro ⟨h,r,u⟩
      exact ⟨(h,r),_,u,(finishes i a r _).mp rfl⟩
    · rintro ⟨⟨h,r⟩,_,k⟩
      exact ⟨h,r,k.1⟩

theorem joint (π : Ranking) (a : Accent) (i : Input) (o : Output) :
    o ∈ (grammar π a).outputs i ↔
      ∃ r, r ∈ (endings π).outputs i ∧ finish i a r = o := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨h,r⟩,k,t⟩
    exact ⟨r,((endings π).realizes ..).mpr ⟨h,k⟩,(finishes ..).mpr t⟩
  · rintro ⟨r,u,w⟩
    obtain ⟨h,v⟩ := ((endings π).realizes ..).mp u
    exact ⟨(h,r),v,(finishes ..).mp w⟩

def restore (i : Input) (s : Result) :=
  match s.items.reverse with
  | .suffix m :: _ => attach i.f m
  | _ => bare i.f

theorem inverse (π : Ranking) (a : Accent) (i : Input) {r : Result}
    (k : r ∈ (endings π).outputs i) : restore i (finish i a r).1 = r := by
  change restore i (day i r) = r
  unfold day
  split
  · rename_i h
    have e := (extension_iff ..).mpr ((switch_iff ..).mp h).1.2.2.2.2
    rw [e]
    simp [restore,replaceDay,attach]
  · obtain ⟨_,g,_,v⟩ := (observable ..).mp k
    rcases v with ⟨_,rfl⟩|⟨_,rfl⟩
    · simp [restore,bare,members]
    · simp [restore,attach]

theorem reconstruct (π : Ranking) (a : Accent) (i : Input) (r : Result) :
    r ∈ (endings π).outputs i ↔
      ∃ o ∈ (grammar π a).outputs i, restore i o.1 = r := by
  constructor
  · intro v
    exact ⟨_,(joint ..).mpr ⟨r,v,rfl⟩,inverse _ _ _ v⟩
  · rintro ⟨o,u,w⟩
    obtain ⟨s,v,rfl⟩ := (joint ..).mp u
    rw [← w,inverse π a i v]
    exact v

theorem retains (π ρ : Ranking) (a : Accent) (i : Input) :
    (∀ o, o ∈ (grammar π a).outputs i ↔ o ∈ (grammar ρ a).outputs i) ↔
    (∀ r, r ∈ (endings π).outputs i ↔ r ∈ (endings ρ).outputs i) := by
  constructor
  · intro u r
    rw [reconstruct π a,reconstruct ρ a]
    simp only [u]
  · intro u o
    simp only [joint,u]

theorem diagnostic (a : Accent) (i : Input) :
    sensitive i = true ↔
    ¬ (∀ π ρ o, o ∈ (grammar π a).outputs i ↔ o ∈ (grammar ρ a).outputs i) := by
  simp only [decision_procedure,Invariant,retains]


theorem bare_output (π : Ranking) (a : Accent) (i : Input) :
    (∃ q, (bare i.f,q) ∈ (grammar π a).outputs i) ↔
    bare i.f ∈ (endings π).outputs i := by
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨r,u,v⟩ := (joint ..).mp h
    have e : day i r = bare i.f := congrArg Prod.fst v
    exact ((bare_iff ..).mp e) ▸ u
  · intro h
    have e := (bare_iff i (bare i.f)).mpr rfl
    exact ⟨_,(joint ..).mpr ⟨_,h,Prod.ext e rfl⟩⟩

theorem probe (a : Accent) (i : Input) :
    ¬ (∀ π ρ o, o ∈ (grammar π a).outputs i ↔ o ∈ (grammar ρ a).outputs i) ↔
    (∃ q, (bare i.f,q) ∈ (grammar (preferClass true) a).outputs i) ∧
    ¬ (∃ q, (bare i.f,q) ∈ (grammar (preferClass false) a).outputs i) := by
  rw [← diagnostic,decision_procedure,two_tests,bare_output,bare_output]

theorem shared_tune (a : Accent) (i : Input) (p : Contour)
    (h : ∀ r, a.incoming r = p) (π ρ : Ranking) (q : Contour) :
    (∃ s, (s,q) ∈ (grammar π a).outputs i) ↔
    (∃ s, (s,q) ∈ (grammar ρ a).outputs i) := by
  have same (r s : Result) : tune i a r = tune i a s := by
    by_cases t : Lower i a
    · simp [tune,h,(trigger_iff i a r).mpr t,(trigger_iff i a s).mpr t]
    · simp [tune,h,mt (trigger_iff i a r).mp t,mt (trigger_iff i a s).mp t]
  have one (x y : Ranking) (k : ∃ s, (s,q) ∈ (grammar x a).outputs i) :
      ∃ s, (s,q) ∈ (grammar y a).outputs i := by
    obtain ⟨s,u⟩ := k
    obtain ⟨r,v,e⟩ := (joint ..).mp u
    obtain ⟨t,w⟩ := ((endings x).realizes ..).mp v
    have ok : Valid i := ((endings x).progress i).mpr ⟨t,r,w⟩
    obtain ⟨b,z,c⟩ := ((endings y).progress i).mp ok
    have eq : tune i a (day i r) = q := congrArg Prod.snd e
    exact ⟨_,(joint ..).mpr ⟨_,((endings y).realizes ..).mpr ⟨b,c⟩,
      Prod.ext rfl ((same _ _).trans eq)⟩⟩
  exact ⟨one π ρ,one ρ π⟩

end Panini.Whole.Samasanta
