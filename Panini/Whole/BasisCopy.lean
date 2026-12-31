import Panini.Whole.CopyStop
import Panini.Certified.Technical

/-!
# Which sound does the aspirate see after yaṇ?

CopyStop.start passes the changed site straight to CopyStop.lastTwo.
Here we derive precisely that handoff on its glide branch. The input
window is unchanged, ordinary short i or u before a after an aspirate
preceded by a or ā. A licensed hiatus is a different branch, excluded
here. No assertion about lexical availability of all schematic hosts,
accent, copying a glide itself or further loss.

Kāśikā on 1.1.58, dvirvacana, gives daddhyatra and maddhvatra.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.58.htm
Kāśikā on 1.1.59 limits temporary restoration to the reduplication
occasioned by the very vowel-initial element responsible for the edit.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.59.htm
Nyāsa on 8.4.47 explains the immediate nonvowel y after dh and the
subsequent d before dh. Thus the relevant nonvowel is one position
earlier than the a which conditioned yaṇ. The 1.1.59 test here is a
rejected analysis, not a claim of morphological reduplication.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.47.htm
-/

namespace Panini.Whole.BasisCopy
open CopyStop
open Certified.Technical

def slp : Next → Form
  | .i => ['i']
  | .u => ['u']
  | .y => ['y']
  | .v => ['v']

/-- Relative slots 0 = aspirate, 1 = the edited high vowel, 2 = a.
The two vowels and the replacement are exactly those of CopyStop.junction.
The .hiatus tag here only retrieves the unedited segment. -/
def edit (x : Input) : Change :=
  ⟨1,slp (site x .hiatus).next,slp (site x .glide).next,some ⟨.ordinary,2,['a']⟩⟩

def question (x : Input) (n : Next) : Earlier :=
  ⟨edit x,0,[.doubling],slp n⟩

def restore (x : Input) (k : Nat) : Copy :=
  ⟨edit x,k,(edit x).old,(edit x).now⟩

/-- Necessary occurrence test only. Even a matching site alone would
not establish a morphological trigger. -/
theorem occurrence (x : Input) (k : Nat) :
    copyRun (restore x k) = true ↔ k = 2 := by
  rw [exactCopy.iff_spec]
  cases h : x.finalVowel <;>
    simp [copySpec,restore,edit,site,h,exposed,slp,Batch.B004.vowel]

theorem veto (x : Input) (n : Next) :
    vetoRun (question x n) = true ↔ n = (site x .glide).next := by
  rw [exactVeto.iff_spec]
  have base : EarlierCase (question x n) := by
    cases h : x.finalVowel <;>
      simp [EarlierCase,question,edit,site,h,exposed,slp,Batch.B004.vowel]
  have exc : ExceptionCase (question x n) :=
    .inr (.inl ⟨.doubling,by simp [question],by simp⟩)
  rw [vetoSpec,and_iff_right base,and_iff_right exc]
  cases n <;> cases h : x.finalVowel <;> simp [question,edit,site,h,exposed,slp]

/-- A proposed view must survive both the actual edit and the
occurrence check at the nonvowel immediately to the right of the stop. -/
def visible (x : Input) (n : Next) :=
  grant x .glide && !copyRun (restore x 1) && vetoRun (question x n)

-- connects: Panini.Certified.Technical | Panini.Whole.CopyStop | visible_iff | Only the actual glide survives the proposed restoration and supplies the nonvowel in the doubling window.
theorem visible_iff (x : Input) (n : Next) :
    visible x n = true ↔ x.connected = true ∧ n = exposed x.finalVowel .glide := by
  have no : copyRun (restore x 1) = false :=
    Bool.eq_false_iff.mpr (fun e => by have := (occurrence x 1).mp e; contradiction)
  simp [visible,no,veto,grant_iff,Opening,site]

def inspect : Pass Input Next Site where
  accepts x := x.connected = true
  allows x n s := (x.connected = true ∧ n = exposed x.finalVowel .glide) ∧
    s = ⟨x.host,n⟩
  run x := ([Next.i,.u,.y,.v].filter (visible x)).map fun n => (n,⟨x.host,n⟩)
  checked := by
    intro x n s
    simp only [List.mem_map,List.mem_filter,Prod.mk.injEq,visible_iff]
    constructor
    · rintro ⟨_,⟨_,h⟩,rfl,rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨n,⟨by cases n <;> simp,h⟩,rfl,rfl⟩
  progress := fun _ =>
    ⟨fun c => ⟨_,_,⟨c,rfl⟩,rfl⟩,fun ⟨_,_,h,_⟩ => h.1⟩

def grammar := inspect.chain lastTwo (by intro _ _ _ _; trivial)

theorem inspected (x : Input) :
    inspect.outputs x = if x.connected then [site x .glide] else [] := by
  cases c : x.connected <;> cases h : x.finalVowel <;>
    simp [Pass.outputs,inspect,List.filter_cons,visible_iff,c,h,exposed,site]

/-- Four candidate segments, one surviving site at most, followed by
the finite CopyStop pass with at most two stops to adjust. -/
theorem issued (x : Input) :
    grammar.outputs x = if x.connected then
      [form x .glide false] ++ (if Free x.host then [form x .glide true] else [])
    else [] := by
  rw [grammar,Pass.outputs_chain,inspected]
  cases c : x.connected <;> by_cases h : Free x.host <;>
    simp [lastTwo_eq,options_eq,exposed_iff,show (site x .glide).host = x.host from rfl,h,form]

-- connects: Panini.Certified.Technical | Panini.Whole.CopyStop | sound_complete | The recovered view admits just the single aspirate and, when the school permits it, the plain stop followed by the aspirate.
theorem sound_complete (x : Input) (out : Batch.B126.Form) :
    out ∈ grammar.outputs x ↔ x.connected = true ∧
      (out = form x .glide false ∨ (Free x.host ∧ out = form x .glide true)) := by
  rw [issued]
  cases c : x.connected <;> by_cases h : Free x.host <;> simp [h]

theorem progress (x : Input) (c : x.connected = true) :
    form x .glide false ∈ grammar.outputs x :=
  (sound_complete ..).mpr ⟨c,.inl rfl⟩

theorem bound (x : Input) : (grammar.outputs x).length ≤ 2 := by
  rw [issued]
  repeat' split
  all_goals simp

/-- Holding the host and actual edit fixed, force just the doubling
test to consult the old segment. It would lose the second reading
even in a tradition allowing both. -/
theorem contrast (x : Input) (c : x.connected = true) (h : Free x.host) :
    form x .glide true ∈ grammar.outputs x ∧
    true ∉ options ⟨x.host,exposed x.finalVowel .hiatus⟩ := by
  refine ⟨(sound_complete ..).mpr ⟨c,.inr ⟨h,rfl⟩⟩,?_⟩
  change true ∉ options (site x .hiatus)
  simp [options_eq,exposed_iff]

def readings (x : Input) := (grammar.outputs x).map GerundStem.write

/-- The doubled forms are cited above. The complementary singletons
follow from optionality. The disconnected control rejects this pass. -/
theorem examples :
    readings dadhi = ["dadhyatra","daddhyatra"] ∧
    readings madhu = ["madhvatra","maddhvatra"] ∧
    readings {dadhi with host := {dadhi.host with view := .sakalya}} = ["dadhyatra"] ∧
    readings {madhu with connected := false} = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

end Panini.Whole.BasisCopy
