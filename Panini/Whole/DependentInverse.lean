import Panini.Whole.Dependent
import Panini.Whole.Ambiguity
import Panini.Whole.RoleContrast

/-!
# What can one spelling reveal about a genitive exception?

The spelling is given without a dictionary entry or count. The same
governor, role and prior means of expression are held fixed. Even the
optional agent genitive is distinguishable from its instrumental. An
object can behave differently. This is a statement about the case and
inflection interfaces, with an externally supplied analysis of the head.
-/

namespace Panini.Whole.Dependent
open Batch Nouns CaseSets
open Certified.CaseAssignment (Role Unexpressed)
open Certified.CaseOptions (Prohibited Varies)
open B063 (Case Count)

def Seen (s : Bool) (d : Facts) (w : String) (c : Case) :=
  ∃ e k n x h, (((c,n),x,h),w) ∈ (grammar test.plan s).run ⟨d,e,k⟩

-- connects: Panini.Whole.Dependent | Panini.Whole.CaseSets | seen | Search over lexical analyses and counts, retaining the actual histories licensed by the head.
theorem seen (s : Bool) (d : Facts) (w : String) (c : Case) :
    Seen s d w c ↔ possible w c ∧ Row d c := by
  simp only [Seen,form,possible,Unknown.identify_iff]
  constructor
  · rintro ⟨e,_,n,_,m,r⟩
    exact ⟨⟨e,n,m⟩,r⟩
  · rintro ⟨⟨e,n,m⟩,r⟩
    exact ⟨e,Lexical.representative n,n,Lexical.represents n,m,r⟩

def casesFor (d : Facts) (w : String) :=
  (labels w).filter fun c => test.accept (Cases.canonical d .sg c)

/-- The singular in the filter is a probe only. The comparison below
covers the actual numbers, including dual and plural. -/
theorem reads (s : Bool) (d : Facts) (w : String) (c : Case) :
    c ∈ casesFor d w ↔ Seen s d w c := by
  rw [casesFor,List.mem_filter,labels_iff,test.agrees,seen]
  exact and_congr_right fun _ => row_iff d c .sg

theorem two_rows (d : Facts) (c : Case) :
    Row d c ↔ (Genitive d ∧ c = .gen) ∨
      (Fallback d ∧ c = Designation.row d.g.argument) := by
  rw [Row,← Designation.row_iff]
  rfl

def Ambiguous (s : Bool) (d : Facts) (w : String) :=
  ∃ c b, Seen s d w c ∧ Seen s d w b ∧ c ≠ b

theorem split_rule (s : Bool) (d : Facts) (w : String) :
    Ambiguous s d w ↔ Genitive d ∧ Fallback d ∧
      possible w .gen ∧ possible w (Designation.row d.g.argument) := by
  simp only [Ambiguous,seen,two_rows]
  constructor
  · rintro ⟨c,b,⟨m,⟨g,rfl⟩|⟨f,rfl⟩⟩,⟨n,⟨g',rfl⟩|⟨f',rfl⟩⟩,ne⟩
    · contradiction
    · exact ⟨g,f',m,n⟩
    · exact ⟨g',f,n,m⟩
    · contradiction
  · rintro ⟨g,f,m,n⟩
    refine ⟨_,_,⟨m,.inl ⟨g,rfl⟩⟩,⟨n,.inr ⟨f,rfl⟩⟩,?_⟩
    unfold Designation.row
    split
    · exact Ne.symm (no_default_genitive _)
    · decide

theorem fallback_case {d : Facts} (u : Unexpressed d.g.argument) :
    Designation.row d.g.argument = Arguments.row d.g.argument.target.role := by
  rw [Designation.row,if_pos ((Certified.CaseAssignment.exactScope.iff_spec _).mpr u)]

theorem no_agent {s : Bool} {d : Facts} {w : String}
    (a : d.g.argument.target.role = .agent) : ¬Ambiguous s d w := by
  intro h
  obtain ⟨g,_,m,n⟩ := (split_rule _ _ _).mp h
  rw [fallback_case g.1.1,a] at n
  exact ((excluded .instr .gen).mpr (by decide)) ⟨w,n,m⟩

def Exception (d : Facts) :=
  Unexpressed d.g.argument ∧ d.g.argument.target.role = .object ∧ Varies d.g.head

theorem two_for_object (d : Facts) :
    Genitive d ∧ Fallback d ∧ d.g.argument.target.role = .object ↔ Exception d := by
  constructor
  · rintro ⟨g,h,k⟩
    rcases h with f | ⟨_,a⟩ | ⟨r,b⟩
    · exact (f g).elim
    · rw [k] at a
      contradiction
    · exact ⟨g.1.1,k,(g.2.resolve_left r).1.resolve_left (fun p => p b)⟩
  · rintro ⟨u,k,v⟩
    have a := v.1
    have c : (coarse d).suffix = .other := by simp [coarse,a]
    have p : Prohibited d.g.head := by simp [Prohibited,a]
    refine ⟨⟨⟨u,.inr k⟩,.inr ⟨.inr v,?_,fun _ => k,?_⟩⟩,.inr (.inr ⟨?_,p⟩),k⟩
    · simp [Blocked,c]
    · simp [Special,a]
    · simp [Restored,c]

-- connects: Panini.Whole.Ambiguity | Panini.Whole.Dependent | ambiguity | Distinct case histories at a fixed head and role require the optional object ban and actual genitive/accusative overlap.
theorem ambiguity (s : Bool) (d : Facts) (w : String) :
    Ambiguous s d w ↔ Exception d ∧ possible w .gen ∧ possible w .acc := by
  constructor
  · intro h
    obtain ⟨g,f,m,n⟩ := (split_rule _ _ _).mp h
    have k := g.1.2.resolve_left (fun a => no_agent a h)
    rw [fallback_case g.1.1,k] at n
    exact ⟨(two_for_object _).mp ⟨g,f,k⟩,m,n⟩
  · rintro ⟨e,m,n⟩
    obtain ⟨g,f,k⟩ := (two_for_object _).mpr e
    apply (split_rule _ _ _).mpr
    rw [fallback_case g.1.1,k]
    exact ⟨g,f,m,n⟩

end Panini.Whole.Dependent
