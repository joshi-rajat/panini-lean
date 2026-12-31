import Panini.Certified.WordIdentity
import Panini.Whole.NeuterEnd
import Panini.Integration.Nasal

/-!
# Which vowel is exposed by su or am loss?

Kāśikā on 1.2.47 gives atiri kulam and atinu kulam. Nyāsa on 1.1.48
identifies rai and nau and rules out a from the common guttural component.
Kāśikā on 7.1.23 explains direct singular luk and the short-a exception.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.47.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.48.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.23.htm

Assume the two ati compounds already formed in the sense of passing
beyond, their gender and stage analyzed, and external non-address case
and number assigned. Derive the short stem needed by NeuterEnd. Report
only the first word before its supplied stop. The k of kulam is cited,
other stops are predictions. No inner composition, gender assignment,
accent, Vedic variants or claim for other cells. Times count half-mātrās.
-/

namespace Panini.Whole.BasisMatch

open Certified Batch
open WordIdentity (Segment)

inductive Member where
  | rai | nau

structure Input where
  member : Member
  stage : WordIdentity.Stage := .stem
  gender : WordIdentity.Gender := .neuter
  c : B161.Case := .nom
  n : B161.Count := .sg
  next : NeuterEnd.Stop := .k

def base (x : Input) : WordIdentity.Stem :=
  {stage := x.stage, gender := x.gender,
   front := [⟨.a,2⟩,⟨.t,1⟩,⟨.i,2⟩,⟨match x.member with | .rai => .r | .nau => .n,1⟩],
   last := ⟨match x.member with | .rai => .ai | .nau => .au,4⟩}

def Ready (x : Input) := x.stage = .stem ∧ x.gender = .neuter

def edit (x : Input) (y : Segment) :=
  WordIdentity.shortenWhen (·.gender == .neuter)
    ⟨base x,.short ((base x).front ++ [y])⟩

-- connects: Panini.Certified.Technical | Panini.Certified.WordIdentity | edit_iff | The entire neuter edit with unchanged front realizes precisely the licensed short replacement of the actual final diphthong.
theorem edit_iff (x : Input) (y : Segment) :
    edit x y = true ↔ Ready x ∧
      Technical.shortRun ⟨(base x).last.sound,2,y.sound,y.duration⟩ = true := by
  rw [edit,WordIdentity.exactNeuter.iff_spec,Technical.exactShort.iff_spec]
  rcases y with ⟨sym,t⟩
  cases h : x.member <;>
    simp [WordIdentity.neuterSpec,WordIdentity.Shortened,WordIdentity.Nearest,
      base,h,Ready,Technical.shortSpec,and_assoc,and_left_comm,and_comm]

def choices (x : Input) :=
  [Sound.a,.i,.u,.«ṛ»,.«ḷ»].filter fun sym => edit x ⟨sym,2⟩

def trunk (x : Input) :=
  Integration.Nasal.spell ((base x).front.map fun p => .listed p.sound)

def supply (x : Input) : Option NeuterEnd.Word :=
  match choices x with
  | [.i] => some (.i (trunk x))
  | [.u] => some (.u (trunk x))
  | _ => none

def Member.stem : Member → NeuterEnd.Word
  | .rai => .i "atir"
  | .nau => .u "atin"

theorem supply_eq (x : Input) :
    supply x = if x.stage == .stem && x.gender == .neuter then some x.member.stem else none := by
  by_cases d : Ready x <;> cases h : x.member <;>
    simp [supply,choices,List.filter_cons,edit_iff,Technical.exactShort.iff_spec,
      Technical.shortSpec,trunk,base,h,d,← show Ready x ↔
        x.stage = .stem ∧ x.gender = .neuter from Iff.rfl] <;> rfl

def external (x : Input) (w : NeuterEnd.Word) : NeuterEnd.Input :=
  {word := w,c := x.c,n := x.n,next := x.next}

def Direct (x : Input) := (x.c = .nom ∨ x.c = .acc) ∧ x.n = .sg

theorem silent_iff (x : Input) (z : NeuterEnd.Choice) :
    NeuterEnd.select (external x x.member.stem) z = true ↔ Direct x ∧ z = .silent := by
  rw [NeuterEnd.select_iff]
  cases z <;> cases h : x.member <;>
    simp [NeuterEnd.Eligible,NeuterEnd.Direct,NeuterEnd.AFinal,external,h,Member.stem,Direct]

def Member.text : Member → String
  | .rai => "atiri"
  | .nau => "atinu"

def run (x : Input) :=
  (supply x).toList.flatMap fun w => NeuterEnd.grammar.outputs (external x w)

def Domain (x : Input) := Ready x ∧ Direct x

-- connects: Panini.Certified.Technical | Panini.Whole.NeuterEnd | result | The shortening choice feeds the direct singular selection. Only luk remains, exposing i or u rather than an am ending at the stop.
theorem result (x : Input) :
    (Domain x ∧ run x = [x.member.text]) ∨ (¬ Domain x ∧ run x = []) := by
  by_cases r : Ready x
  · have p : supply x = some x.member.stem := by simp [supply_eq,r.1,r.2]
    simp only [run,p,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      NeuterEnd.grammar,Pass.outputs_chain]
    by_cases d : Direct x
    · left
      refine ⟨⟨r,d⟩,?_⟩
      have s : NeuterEnd.selection.outputs (external x x.member.stem) =
          [NeuterEnd.joint (external x x.member.stem) .silent] := by
        simp [Pass.outputs,NeuterEnd.selection,NeuterEnd.choices,List.filter_cons,silent_iff,d]
      rw [s,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      cases x with
      | mk m st g c n stop => cases m <;> cases stop <;> rfl
    · right
      refine ⟨fun h => d h.2,?_⟩
      have s : NeuterEnd.selection.outputs (external x x.member.stem) = [] := by
        simp [Pass.outputs,NeuterEnd.selection,NeuterEnd.choices,List.filter_cons,silent_iff,d]
      rw [s,List.flatMap_nil]
  · have p : supply x = none := by
      simp [supply_eq,← show Ready x ↔ x.stage = .stem ∧ x.gender = .neuter from Iff.rfl,r]
    exact .inr ⟨fun h => r h.1,by simp [run,p]⟩

theorem sound_complete (x : Input) (w : String) :
    w ∈ run x ↔ Domain x ∧ w = x.member.text := by
  rcases result x with ⟨d,h⟩ | ⟨d,h⟩ <;> simp [h,d]

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ run x := by
  simp [sound_complete]

/-- Five candidates, one nonrecursive handoff and the finite NeuterEnd passes. -/
theorem bounded (x : Input) : (run x).length ≤ 1 := by
  rcases result x with ⟨_,h⟩ | ⟨_,h⟩ <;> simp [h]

theorem cited :
    run {member := .rai} = ["atiri"] ∧ run {member := .nau} = ["atinu"] := ⟨rfl,rfl⟩

theorem controls :
    edit {member := .rai} ⟨.a,2⟩ = false ∧
    edit {member := .nau} ⟨.u,4⟩ = false ∧
    run {member := .rai,stage := .joinedWithEnding} = [] ∧
    run {member := .nau,gender := .fem} = [] ∧
    run {member := .rai,n := .du} = [] ∧
    run {member := .nau,c := .acc,next := .p} = ["atinu"] ∧
    "atinaṃ" ∉ run {member := .nau,c := .acc,next := .p} := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  simp [sound_complete,Member.text]

end Panini.Whole.BasisMatch
