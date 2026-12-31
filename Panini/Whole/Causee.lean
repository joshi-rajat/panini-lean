import Panini.Whole.RoleContrast
import Panini.Whole.Ambiguity

/-!
# From an earlier agent to the expressed causee

The scene is the pre-causative one. The same individual is tested in
the new event. This fragment implements the positive grants of 52–53,
including both directions of the later override. Lack of a grant makes
no claim about a default elsewhere in the grammar.
-/

namespace Panini.Whole.Causee
open Batch Designation Certified.Relations
open Certified.CaseAssignment (Role)

structure InputData where
  token : Nat
  prior : B015.Scene
  person : Nat
  root : Base := .other
  meanings : List Meaning := []
  themes : List Theme := []
  prompter : Prompter := .other
  depth : Nat := 0
  addition : Addition := .causative

def test (a : InputData) (r : B015.Role) : Shift :=
  ⟨⟨a.prior,a.person,[r]⟩,a.root,a.meanings,a.themes,a.prompter,a.depth,a.addition⟩

def applies (a : InputData) :=
  a.addition = .causative ∧ a.depth = 0 ∧ Principal a.prior a.person

def special (a : InputData) := a.root = .hr ∨ a.root = .kr

def ordinary (a : InputData) :=
  (Meaning.movement ∈ a.meanings ∨ Meaning.knowledge ∈ a.meanings ∨
    Meaning.ingestion ∈ a.meanings ∨ Theme.speech ∈ a.themes ∨ a.themes = []) ∧
  a.root ≠ .ni ∧ a.root ≠ .ad ∧ a.root ≠ .khad ∧
  (a.root = .vah → a.prompter = .animalDriver) ∧
  (a.root = .bhaks → Meaning.injury ∈ a.meanings)

def Offered (a : InputData) (r : Role) :=
  applies a ∧ ((special a ∧ (r = .object ∨ r = .agent)) ∨
    (¬special a ∧ ordinary a ∧ r = .object))

def initial (a : InputData) := agentRun (test a .kartr).old

-- coverage: 1.4.54 | initial_iff | Require the very same participant to be a principal in the earlier scene before the causative shift.
theorem initial_iff (a : InputData) : initial a = true ↔ Principal a.prior a.person := by
  simp [initial,exactAgent.iff_spec,agentSpec,test]

theorem required (a : InputData) :
    mandatory (test a .karman) = true ↔ applies a ∧ ordinary a := by
  simp [exactCausee.iff_spec,mandatorySpec,test,Fresh,Classifies,Unblocked,applies,
    ordinary,and_assoc]

theorem optional (a : InputData) (r : B015.Role) :
    optionalMove (test a r) = true ↔
      applies a ∧ special a ∧ (r = .karman ∨ r = .kartr) := by
  simp [exactHrKr.iff_spec,optionalSpec,Fresh,applies,special,test,and_assoc]

def choose (a : InputData) (r : Role) :=
  initial a &&
    (if optionalMove (test a .kartr) then
      ((r == .agent && optionalMove (test a .kartr)) ||
        (r == .object && optionalMove (test a .karman)))
    else r == .object && mandatory (test a .karman))

-- coverage: 1.4.52 | choice | Test lexical exclusions, prompter, depth and thematic class before a mandatory transfer.
-- coverage: 1.4.53 | choice | For hṛ and kṛ keep both the old agent role and the object possibility, including inputs outside the earlier class.
theorem choice (a : InputData) (r : Role) : choose a r = true ↔ Offered a r := by
  unfold choose
  split
  · rename_i h
    obtain ⟨f,e,_⟩ := (optional _ _).mp h
    simp [initial_iff,optional,f,e,f.2.2,Offered,or_comm]
  · rename_i h
    by_cases f : applies a
    · have ne : ¬special a := fun v => h ((optional _ _).mpr ⟨f,v,.inr rfl⟩)
      simp [initial_iff,required,f.2.2,Offered,f,ne,and_comm]
    · simp [required,Offered,f]

def plan : Designator InputData := ⟨InputData.token,InputData.person,choose,Offered,choice⟩

theorem multiple (a : InputData) :
    Offered a .agent ∧ Offered a .object ↔ applies a ∧ special a := by
  constructor
  · rintro ⟨⟨f,⟨s,_⟩|⟨_,_,e⟩⟩,_⟩
    · exact ⟨f,s⟩
    · contradiction
  · rintro ⟨f,s⟩
    exact ⟨⟨f,.inl ⟨s,.inr rfl⟩⟩,⟨f,.inl ⟨s,.inl rfl⟩⟩⟩

theorem case_of {s x r w} (hm : x.marks = []) (hw : Gives plan s x r w) :
    CaseSets.possible w (Arguments.row r) := by
  obtain ⟨y,⟨⟨c,n⟩,z,h⟩,m⟩ := hw
  obtain ⟨_,v,_,k⟩ := (inverse plan s x r c n w).mp ⟨y,z,h,m⟩
  rw [(row_iff _ _).mp v,bare _ _ _ hm] at k
  exact ⟨_,_,k⟩

-- connects: Panini.Certified.Relations | Panini.Whole.Ambiguity | distinguish | The two unexpressed role branches cannot share a spelling even if the underlying nouns and raw counts are unknown.
theorem distinguish (s t : Bool) (x y : Input InputData) (hx : x.marks = []) (hy : y.marks = []) :
    ¬ ∃ w, Gives plan s x .object w ∧ Gives plan t y .agent w := by
  rintro ⟨w,o,a⟩
  exact CaseSets.separates (case_of hx o) (case_of hy a)

def trial (root : Base) (themes : List Theme) (depth : Nat := 0) : Input InputData :=
  ⟨{token := 4,prior := ⟨[1,2],[(1,2)],[],[]⟩,person := 1,root,themes,depth},[],
    .ordinary "rāma" .masc,1⟩

theorem controls :
    let words := (derive plan false).outputs
    words (trial .other []) = ["rāmam"] ∧ words (trial .other [.other]) = [] ∧
    words (trial .ni []) = [] ∧ words (trial .hr []) = ["rāmeṇa","rāmam"] ∧
    words (trial .kr [.other]) = ["rāmeṇa","rāmam"] ∧ words (trial .hr [] 1) = [] :=
  by decide +kernel

end Panini.Whole.Causee
