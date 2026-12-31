import Panini.Whole.Construction
import Panini.Certified.CaseAssignment
import Panini.Certified.CaseOptions

/-!
# From a case prescription to every licensed nominal history

A local decision takes a proposed case *and its citation*. Test every
case with its own citation at the selected number, exactly once. Any
contextual override must be settled before this enumeration. A history
carries both the selected row and the affix actually used downstream.
-/

namespace Panini.Whole.Cases
open Batch Certified.CaseAssignment Grammar
open B063 (Case Count)
open Construction
variable {I : Type}

def canonical (i : I) (n : Count) (c : Case) : Query I := ⟨i,n,c,B063.sup c n⟩

@[simp] theorem reads_iff (i : I) (n : Count) (c d : Case) :
    Reads (canonical i n c) d ↔ c = d := by
  simp [Reads,canonical,B063.readSupIff]
  rintro rfl
  rfl

def count : B026.Count → Count
  | .singular => .sg
  | .dual => .du
  | .plural => .pl

@[simp] theorem back (n : Count) : count (Roles.nominalCount n) = n := by cases n <;> rfl

def allCases : List Case := [.nom,.acc,.instr,.dat,.abl,.gen,.loc]

theorem all (c : Case) : c ∈ allCases := by cases c <;> decide

/-- For each proposed affix, the implementation and reference can be
different functions. In particular a combination of rules can be tested
against a separate condition on roles and expression records. -/
structure Test (I : Type) where
  accept : Query I → Bool
  allows : Query I → Prop
  agrees : ∀ q, accept q = true ↔ allows q

def localRule {ref : String} {f : Query I → Bool} {s : Query I → Prop}
    (proof : RuleExact ref f s) : Test I := ⟨f,s,proof.iff_spec⟩

namespace Test
variable (p : Test I)

def plan : Construction I where
  rows i n := allCases.filter fun c => p.accept (canonical i (count n) c)
  permits i n c := p.allows (canonical i n c)
  exactRows i n c := by simp [all,p.agrees]

theorem nodup (i : I) (n : B026.Count) : (p.plan.rows i n).Nodup :=
  (show allCases.Nodup by decide).filter (fun c => p.accept (canonical i (count n) c))

/-- Once number is fixed, the reference condition and the ordinary
paradigm analysis recover exactly the histories in a given cell. -/
theorem full (split : Bool) (i : Input I) (c : Case) (n : Count) (word : String) :
    (∃ x h, (((c,n),x,h),word) ∈ (p.plan.derive split).run i) ↔
      Nominal.Numbered i.count n ∧ p.allows (canonical i.context n c) ∧
      (c,n) ∈ Paradigm.analyze i.stem i.gender word :=
  p.plan.readback split i c n word

/-- Project the selected citation out of an actual downstream history. -/
theorem citation {split : Bool} {i : Input I} {c : Case} {n : Count}
    {x : Nominal.Request} {h : Nominal.History} {word : String}
    (run : (((c,n),x,h),word) ∈ (p.plan.derive split).run i) :
    h.2.1.cas = c ∧ h.2.1.num = n ∧ h.2.1.suffix = B063.sup c n ∧
      p.accept ⟨i.context,n,c,h.2.1.suffix⟩ = true := by
  have r : p.plan.Selects i (c,n) x ∧ Nominal.Licenses x h word :=
    (p.plan.history_iff _ _ _ _).mp run
  obtain ⟨⟨_,hn,hp,rfl⟩,⟨b,m,_,hm,_,ha⟩,_⟩ := r
  obtain rfl := number_unique hn hm
  rw [ha]
  exact ⟨rfl,rfl,rfl,(p.agrees _).mpr hp⟩

/-- When the stem is admitted, *every* allowed citation at the given
count occurs in a completed derivation. This includes a second reading
with the same citation string as the first. -/
theorem extend {split : Bool} {i : Input I} {c : Case} {n : Count} {b : String}
    (hb : Nominal.BaseOf i.stem b) (hn : Nominal.Numbered i.count n)
    (hp : p.allows (canonical i.context n c)) :
    ∃ h w, (((c,n),i.request c,h),w) ∈ (p.plan.derive split).run i ∧
      h.2.1.suffix = B063.sup c n := by
  obtain ⟨h,w,r⟩ := p.plan.every_case split i (c,n) (i.request c) ⟨⟨b,hb⟩,hn,hp,rfl⟩
  exact ⟨h,w,r,(p.citation r).2.2.1⟩

/-- A second prescription adds alternatives. Duplicated cases are
merged by enumeration, distinct cases are never merged by spelling. -/
def either (q : Test I) : Test I where
  accept x := p.accept x || q.accept x
  allows x := p.allows x ∨ q.allows x
  agrees x := by simp [p.agrees,q.agrees]

def along {J : Type} (f : J → I) : Test J where
  accept q := p.accept ⟨f q.input,q.number,q.row,q.affix⟩
  allows q := p.allows ⟨f q.input,q.number,q.row,q.affix⟩
  agrees _ := p.agrees _

end Test
end Panini.Whole.Cases
