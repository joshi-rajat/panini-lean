import Panini.Whole.CellEvidenceRead

/-!
# When can number itself be lost?

The only pair with different numbers requires an alternating stem
and the bare distance-property setting together. We isolate this
artificial input explicitly. A distance reference such as 'near
the road' is a different setting from the bare property 'far'.
-/

namespace Panini.Whole.CellEvidence
open Batch Certified Grammar Nouns
open B063 (Count Case)
open Paradigm (Cell)

def Bare : Ground → Prop
  | .extent _ => True
  | _ => False

def Alternates : Entry → Prop
  | .ordinary .. => False
  | .alternating _ => True

theorem only_bare (g : Ground) (n m : Count)
    (h : Permits g n .acc) (k : Permits g m .abl) : Bare g := by
  cases g <;>
    simp [Permits,gate,Cases.Test.along,Cases.Test.either,Cases.localRule,
      Alternatives.indication,CaseAssignment.betweenSpec,CaseOptions.goalSpec,
      CaseOptions.slightSpec,CaseOptions.indicationSpec,CaseOptions.recognizeSpec,
      CaseOptions.causalSpec,CaseOptions.qualitySpec,overt,CaseOptions.explicitSpec,
      CaseOptions.pronominalSpec,CaseOptions.distanceSpec,CaseAssignment.distanceSpec,
      CaseAssignment.timeSignSpec,CaseAssignment.disregardSpec,Genitives.ownershipSpec,
      Genitives.engagedSpec,Genitives.externalSpec,Genitives.esteemSpec,Genitives.eagernessSpec,
      CaseOptions.Together,Apposed.join,CaseAssignment.Reads,Cases.canonical,Bare] at h k ⊢

theorem only_alternating (e : Entry) (w : String)
    (h : (Case.acc,Count.pl) ∈ analyze e w) (k : (Case.abl,Count.sg) ∈ analyze e w) :
    Alternates e := by
  cases e with
  | alternating => trivial
  | ordinary s g =>
    rw [analyze,Paradigm.analyze] at h k
    cases b : Integration.Retroflex.base? s with
    | none => simp [b] at h
    | some v =>
      rw [b] at h k
      have a := (Paradigm.mem_search_iff v g w .acc .pl).mp h
      change (Case.abl,Count.sg) ∈ Paradigm.search v g w at k
      rw [Paradigm.search_exact a] at k
      cases g <;> simp [Paradigm.readings] at k

theorem different (g : Ground) (e : Entry) (w : String) (a b : Cell)
    (f : read g e w = [a,b]) (d : a.2 ≠ b.2) :
    (a,b) = ((.acc,.pl),(.abl,.sg)) ∧ Bare g ∧ Alternates e := by
  have h := two _ _ _ _ _ f
  have u : ∀ p ∈ collisions, p.1.2 ≠ p.2.2 → p = ((.acc,.pl),(.abl,.sg)) := by decide
  have m := u _ h d
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj m
  have z (c : Case) (n : Count) (k : (c,n) ∈ read g e w) :
      (c,n) ∈ analyze e w ∧ Permits g n c := (read_iff plan ..).mp k
  obtain ⟨x,y⟩ := z .acc .pl (by simp [f])
  obtain ⟨t,v⟩ := z .abl .sg (by simp [f])
  exact ⟨rfl,only_bare _ _ _ y v,only_alternating _ _ x t⟩

-- connects: Panini.Whole.CellEvidenceRead | Panini.Grammar.Paradigm | number | Unless a bare distance property is combined with an alternating noun, every compatible reading has the same number.
theorem number (g : Ground) (e : Entry) (w : String)
    (ok : ¬ (Bare g ∧ Alternates e)) {a b : Cell}
    (h : Derives g e w a) (k : Derives g e w b) : a.2 = b.2 := by
  rw [← exact] at h k
  have t := (bound g e w).1
  cases f : read g e w with
  | nil => simp [f] at h
  | cons x xs =>
    cases xs with
    | nil => simp [f] at h k; rw [h,k]
    | cons y ys =>
      have nil : ys = [] := by
        rw [f] at t
        simp [List.length_cons] at t
        exact t
      subst ys
      have eq : x.2 = y.2 := Classical.byContradiction fun d =>
        ok (different g e w x y f d).2
      simp [f] at h k
      rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> simp_all

end Panini.Whole.CellEvidence
