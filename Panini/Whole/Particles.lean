import Panini.Certified.Person

/-!
# From individual particle rules to the designation in context

The executable checks for a witness among the fifteen individual rules.
The heading is independently tested using the shared frame analysis. A
second possible outcome with no new labels is kept separate from cases
where no rule under the heading applies.
-/

namespace Panini.Whole.Particles
open Batch B017 Certified.Person

def licenses : Clause → Use → Prop
  | .cause => causeSpec
  | .withSense => companySpec
  | .lower => lowerSpec
  | .upa => upaSpec
  | .excluding => exclusionSpec
  | .boundary => limitSpec
  | .four => fourSpec
  | .three => threeSpec
  | .replacing => exchangeSpec
  | .redundant => emptySpec
  | .approving => praiseSpec
  | .excess => atiSpec
  | .api => apiSpec
  | .authority => ownerSpec
  | .appointment => krSpec

theorem recognizes_iff (c : Clause) (q : Use) :
    recognizes c q = true ↔ licenses c q := by
  cases c
  · exact exactCause.iff_spec _
  · exact exactCompany.iff_spec _
  · exact exactInferior.iff_spec _
  · exact exactUpa.iff_spec _
  · exact exactExclusion.iff_spec _
  · exact exactLimit.iff_spec _
  · exact exactFour.iff_spec _
  · exact exactAbhi.iff_spec _
  · exact exactPrati.iff_spec _
  · exact exactRedundant.iff_spec _
  · exact exactSu.iff_spec _
  · exact exactAti.iff_spec _
  · exact exactApi.iff_spec _
  · exact exactOwner.iff_spec _
  · exact exactAppointment.iff_spec _

def clauses : List Clause :=
  [.cause,.withSense,.lower,.upa,.excluding,.boundary,.four,.three,
   .replacing,.redundant,.approving,.excess,.api,.authority,.appointment]

def reasons (q : Use) := clauses.filter fun c => recognizes c q

theorem reasons_iff (q : Use) (c : Clause) : c ∈ reasons q ↔ licenses c q := by
  have h : c ∈ clauses := by cases c <;> decide
  simp [reasons,h,recognizes_iff]

theorem any_mem {α : Type} (xs : List α) :
    xs.isEmpty = false ↔ ∃ a, a ∈ xs := by
  cases xs <;> simp

theorem some_reason (q : Use) :
    (reasons q).isEmpty = false ↔ clauses.any (fun c => recognizes c q) = true := by
  simp only [any_mem,reasons,List.mem_filter,List.any_eq_true]
theorem discharge (q : Use) : (reasons q).isEmpty = false ↔ heading q = true := by
  rw [some_reason,exactHeading.iff_spec]
  simp only [clauses,List.any_cons,List.any_nil,Bool.or_eq_true,recognizes_iff,licenses,
    applications,Bool.false_eq_true,or_false]

def labels : Frame → List Label
  | .authority _ => [.kp]
  | _ => [.nipata,.kp]

structure Occurrence where
  word : Particle
  meaning : Frame
  deriving DecidableEq, Repr

def audit (x : Occurrence) (l : List Label) :=
  reasons ⟨some x.word,x.meaning,l⟩

def Named (x : Occurrence) :=
  ∃ c, licenses c ⟨some x.word,x.meaning,labels x.meaning⟩

def accepts (x : Occurrence) := !(audit x (labels x.meaning)).isEmpty

theorem grants (x : Occurrence) : accepts x = true ↔ Named x := by
  simp only [accepts,audit,Bool.not_eq_true',any_mem,reasons_iff,Named]


/-- A designation contributes the fixed labels for this reading.
The optional no-label derivation is represented by a separate reason. -/
theorem choices_iff (x : Occurrence) (l : List Label) :
    (audit x l).isEmpty = false ↔ x.word ∈ candidates x.meaning ∧
      (l = labels x.meaning ∨ x.meaning = .authority .beforeKr ∧ l = []) := by
  rw [audit,discharge]
  simp only [heading,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,
    scope_iff,fallback_iff,List.isEmpty_iff, and_true]
  change (_ ∧ (l = labels x.meaning ∨ _)) ↔ _
  by_cases h : x.word ∈ candidates x.meaning <;> simp [h]

theorem names (x : Occurrence) : Named x ↔ x.word ∈ candidates x.meaning := by
  rw [← grants,accepts,Bool.not_eq_true',choices_iff]
  simp

theorem withheld (x : Occurrence) :
    (audit x []).isEmpty = false ↔ x.word = .adhi ∧ x.meaning = .authority .beforeKr := by
  rw [choices_iff]
  have k : [] ≠ labels x.meaning := by cases x.meaning <;> simp [labels]
  simp only [k,false_or,and_true]
  constructor
  · rintro ⟨h,f⟩
    simp [f,candidates] at h
    exact ⟨h,f⟩
  · rintro ⟨w,f⟩
    simp [f,w,candidates]

theorem only_authority (x : Occurrence) :
    (audit x []).isEmpty = false → Named x := by
  rw [choices_iff,names]
  exact And.left

end Panini.Whole.Particles
