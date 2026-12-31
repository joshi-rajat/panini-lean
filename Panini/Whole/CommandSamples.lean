import Panini.Whole.CommandRead

/-!
# Witnesses for the command reader

Build a minimal event for each reading. The participant numbers are
local names. The edible status, divinity and sense are example input
facts, with no statement of dictionary attestation or ritual usage.
-/

namespace Panini.Whole.Oblation
open Batch Directive Nominal
open B063 (Count)

def witness (r : Role) (v : Verb) : Event where
  speech := ⟨10,.injunction,⟨1,1⟩,some ⟨.yusmad,1,.understood⟩,false⟩
  verb := v
  object := 2
  graph := ⟨[1,2,3],[],[],[]⟩
  links := [(1,.action 10),(2,.action 10)]
  priority := fun _ x => if x = 2 then 1 else 0
  recipients := [(if r = .offering then 10 else 11,3)]
  divine := [3]
  edible := [2]
  modifiers := []
  marks := []

def exampleCount : Count → Nat
  | .sg => 1
  | .du => 2
  | .pl => 3

def sample (stem : String) (k : Key) : Input :=
  ⟨witness k.role k.verb,stem,exampleCount k.number⟩


theorem counted (n : Count) : Numbered (exampleCount n) n := by
  cases n <;> simp [Numbered,exampleCount]

theorem model (r : Role) (v : Verb) :
    Ready (witness r v) ∧ Means (witness r v) r := by
  refine ⟨⟨(people _).mp rfl,⟨rfl,(asks _).mp rfl⟩,?_⟩,?_⟩
  · simp [Free,Certified.CaseAssignment.Unexpressed,witness]
  · cases r <;> simp [Means,Offering,witness,event]

-- connects: Panini.Whole.CommandRead | Panini.Whole.Oblation | realizes | Recover a generating event from every positive reading using a representative count, with no validity assumption on the spelling.
theorem realizes (w stem : String) (k : Key) (s first : Bool) :
    (stem,k) ∈ parse w ↔ w ∈ outputs s first (sample stem k) := by
  rw [parse_iff,complete]
  obtain ⟨a,m⟩ := model k.role k.verb
  constructor
  · rintro ⟨b,h,q⟩
    exact ⟨a,b,k.number,k.role,h,counted _,m,q⟩
  · rintro ⟨_,b,n,r,h,e,f,z⟩
    have u := Construction.number_unique (counted k.number) e
    have l : r = k.role := by
      change Means (witness k.role k.verb) r at f
      cases x : k.role <;> rw [x] at f m <;> cases r <;> simp [Means] at f m ⊢ <;> contradiction
    rw [l,← u] at z
    exact ⟨b,h,z⟩

def request := witness .offering .send

theorem differences :
    outputs false false ⟨request,"ghṛta",1⟩ = ["ghṛtasyapreṣya"] ∧
    outputs false false ⟨{request with modifiers := [("prasthita",3)]},"ghṛta",1⟩ =
      ["ghṛtasyapreṣya"] ∧
    outputs false false ⟨{request with modifiers := [("prasthita",2)]},"ghṛta",1⟩ =
      ["ghṛtaṃpreṣya","ghṛtampreṣya"] ∧
    outputs false false ⟨{request with recipients := [(11,3)]},"ghṛta",1⟩ =
      ["ghṛtaṃpreṣya","ghṛtampreṣya"] ∧
    outputs false false ⟨{request with marks := [⟨⟨10,2,.object⟩,some .ting⟩]},"ghṛta",1⟩ = [] ∧
    outputs false false ⟨{request with priority := fun _ _ => 0},"ghṛta",1⟩ = [] ∧
    outputs false false ⟨request,"ghṛta",0⟩ = [] := by
  repeat' first | exact rfl | constructor

theorem vowels :
    outputs true true (sample "ghṛta" ⟨.direct,.du,.repeatAfter⟩) = ["ghṛteanubrūhi"] ∧
    outputs true true (sample "ghṛta" ⟨.direct,.pl,.repeatAfter⟩) =
      ["ghṛtānyanubrūhi","ghṛtānianubrūhi"] ∧
    parse "ghṛte’nubrūhi" = [] ∧
    parse "ghṛtāṇyanubrūhi" = [] := by
  repeat' first | exact rfl | constructor

end Panini.Whole.Oblation
