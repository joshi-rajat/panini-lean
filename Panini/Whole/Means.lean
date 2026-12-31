import Panini.Whole.Distinguish

/-!
# The special instrumental use in 2.3.33

The lemma supplied to the special rule is read from the entry being
inflected. In the other direction it is read from the particular
hypothesis being tested, never from an independently supplied name.
-/

namespace Panini.Whole.Means
open Batch Nouns Grammar Cases Certified.CaseAssignment
open B063 (Case Count)

structure Use where
  arg : Argument
  sense : Denotation

def info (x : Use × Entry) : Instrument := ⟨x.1.arg,x.2.stem,x.1.sense⟩

def rule : Test (Use × Entry) :=
  (Arguments.simple.along (fun x => x.1.arg)).either ((localRule exactSmallMeans).along info)

def Special (i : Use) (e : Entry) :=
  i.arg.target.role = .instrument ∧ i.sense = .property ∧
    e.stem ∈ ["stoka","alpa","kṛcchra","katipaya"]

def Allows (i : Use) (e : Entry) (c : Case) :=
  (Unexpressed i.arg ∧
    (c = Arguments.row i.arg.target.role ∨ (Special i e ∧ c = .abl))) ∨
  (¬Unexpressed i.arg ∧ c = .nom)

theorem assigned (i : Use) (e : Entry) (n : Count) (c : Case) :
    rule.allows (canonical (i,e) n c) ↔ Allows i e c := by
  have base : Arguments.Prescribed (canonical i.arg n c) ↔
      (Unexpressed i.arg ∧ c = Arguments.row i.arg.target.role) ∨
      (¬Unexpressed i.arg ∧ c = .nom) := by
    simp only [Arguments.Prescribed,reads_iff]
    rfl
  have extra : smallSpec (canonical (info (i,e)) n c) ↔
      Unexpressed i.arg ∧ Special i e ∧ (c = .instr ∨ c = .abl) := by
    have s : i.sense ≠ .substance ↔ i.sense = .property := by cases i.sense <;> decide
    simp only [smallSpec,reads_iff]
    simp [Special,canonical,info,s,and_assoc]
  change (Arguments.Prescribed (canonical i.arg n c) ∨
    smallSpec (canonical (info (i,e)) n c)) ↔ _
  rw [base,extra]
  constructor
  · rintro ((⟨a,b⟩ | k) | ⟨a,b,h|h⟩)
    · exact .inl ⟨a,.inl b⟩
    · exact .inr k
    · exact .inl ⟨a,.inl (by rw [b.1,h]; rfl)⟩
    · exact .inl ⟨a,.inr ⟨b,h⟩⟩
  · rintro (⟨a,b|⟨p,h⟩⟩|k)
    · exact .inl (.inl ⟨a,b⟩)
    · exact .inr ⟨a,p,.inr h⟩
    · exact .inl (.inr k)

-- coverage: 2.3.33 | reading | Run the property and lemma test separately on each reconstructed lexical hypothesis. A substantive reading does not license the extra ablative.
-- connects: Panini.Certified.CaseAssignment | Panini.Whole.Lexical | reading | Check the same entry at the lexical gate, in the role and expression tests, and in the final morphological analysis.
theorem reading (s : Bool) (i : Use) (e : Entry) (c : Case) (n : Count)
    (k : Nat) (w : String) :
    (∃ x h, (((c,n),x,h),w) ∈ (Lexical.generate rule s).run ⟨i,e,k⟩) ↔
      (c,n) ∈ analyze e w ∧ Allows i e c ∧ Nominal.Numbered k n := by
  rw [← Lexical.all,Lexical.criteria,assigned,and_assoc]

theorem special_ablative (s : Bool) (i : Use) (e : Entry) (n : Count) (k : Nat) (w : String)
    (role : i.arg.target.role = .instrument) :
    (∃ x h, (((.abl,n),x,h),w) ∈ (Lexical.generate rule s).run ⟨i,e,k⟩) ↔
      (.abl,n) ∈ analyze e w ∧ Unexpressed i.arg ∧ Special i e ∧ Nominal.Numbered k n := by
  rw [reading]
  simp [Allows,role,Arguments.row,and_assoc]

def used (d : Denotation) (ms : List Expression := []) : Use :=
  ⟨⟨⟨1,2,.instrument⟩,ms⟩,d⟩

def words (i : Use) (s : String) (k : Nat) :=
  (Lexical.generate rule false).outputs ⟨i,.ordinary s .neuter,k⟩

theorem controls :
    words (used .property) "alpa" 1 = ["alpena","alpāt","alpād"] ∧
    words (used .substance) "alpa" 1 = ["alpena"] ∧
    words (used .property) "phala" 1 = ["phalena"] ∧
    words (used .property) "alpa" 2 = ["alpābhyām","alpābhyām"] ∧
    words (used .property [⟨⟨1,2,.instrument⟩,some .ting⟩]) "alpa" 1 = ["alpam"] ∧
    words (used .property [⟨⟨1,2,.instrument⟩,some .sup⟩]) "alpa" 1 =
      ["alpena","alpāt","alpād"] := by decide +kernel

end Panini.Whole.Means
