import Panini.Whole.CopyStem
import Panini.Certified.Absolutives
import Panini.Certified.PastStems
import Panini.Certified.RootChanges
import Panini.Certified.Technical

/-!
# Why the two copies of nij differ

Kāśikā 7.4.75 gives nenekti and the counterexample nineja. The Nyāsa
identifies ṇijir as juhotyādi. We predict just the intermediate nenij
and ninij before the radical vowel, final j and personal ending are
processed. Supply this unprefixed lexical reading, ordinary agentive
third singular parasmaipada and the tense. The aligned pieces describe
only the vikaraṇa site, allowing any segmentation including empty lists.
No other trigger, Vedic option, prior copy, pitch or voice selection.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.75.htm

Kāśikā on the expected occurrence and the name fixed by its prescription
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.60.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.61.htm
The perfect override excludes śap (Bālamanoramā 3.4.115). Its residue
when granted is a (Bālamanoramā 3.1.68). Kāśikā 2.4.75 specifies ślu.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.115.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.75.htm
The two independent grounds for the CopyStem operation
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.8.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.10.htm
-/

namespace Panini.Whole.BasisAbsent
open Batch Certified
open B126 (Form)
open RepeatedBase (Trigger)

inductive Mode where
  | present | perfect
  deriving DecidableEq

structure Input where
  tense : Mode
  pieces : List (List Sound)

def designation (m : Mode) (c : B063.Class) : Absolutives.Designation :=
  {basis := .dhatoh, personal := some (if m == .present then .lat else .lit,
    ⟨.parasmai,.third,.sg⟩), markers := ['p'], out := [c]}

def seed (m : Mode) : PastStems.Input :=
  {root := .lex "ṇijir", form := .vocalized [.c "n"] .i ["j"], gana := .hu,
   current := none, next := .other "tip",
   sarva := Absolutives.assigns (designation m .sarvadhatuka) .sarvadhatuka &&
     !Absolutives.overrideAt .lit (designation m .ardhadhatuka)}

def due (m : Mode) := PastStems.run PastStems.sap (PastStems.trial (seed m) .sap)

-- connects: Panini.Certified.Absolutives | Panini.Certified.PastStems | due_iff | The perfect override defeats the personal ending's general classification before the agent śap test.
theorem due_iff (m : Mode) : due m = true ↔ m = .present := by
  have initial : Absolutives.assigns (designation m .sarvadhatuka) .sarvadhatuka = true :=
    (Absolutives.exactSarva.iff_spec _).mpr ⟨rfl,.inl ⟨_,_,rfl⟩,rfl⟩
  have veto : Absolutives.overrideAt .lit (designation m .ardhadhatuka) = true ↔
      m = .perfect := by
    rw [Absolutives.exactPerfect.iff_spec]
    cases m <;> simp [Absolutives.Override,designation]
  have gives : PastStems.Gives (PastStems.trial (seed m) .sap) .sap :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [due,PastStems.exactSap.iff_spec,PastStems.Sap,and_iff_left gives]
  change ((seed m).sarva = true ∧ (seed m).current = none) ∧ PastStems.Agent (seed m) ↔ _
  rw [and_iff_left (show PastStems.Agent (seed m) from .inl rfl),
    and_iff_left (show (seed m).current = none from rfl)]
  simp only [seed,Bool.and_eq_true,initial,true_and,Bool.not_eq_true',← Bool.not_eq_true,veto]
  cases m <;> decide

def theme (m : Mode) : RootChanges.Theme :=
  ⟨.juhotyadi,if due m then .sap else .other,.slu⟩

def event (x : Input) : Technical.Event :=
  ⟨if due x.tense then some (.affix 0 [] [],⟨.a,[]⟩) else none,x.pieces,
    if RootChanges.sapBy .slu (theme x.tense) then .named .shlu else .plain⟩

def Domain (x : Input) := x.pieces.flatten = []

theorem disappearance (x : Input) :
    Technical.absent (event x) = true ↔ x.tense = .present ∧ Domain x := by
  rw [Technical.exactLopa.iff_spec,Technical.disappearance,← Technical.silent_iff]
  cases h : x.tense <;> simp [event,due_iff,h,Domain]

-- connects: Panini.Certified.RootChanges | Panini.Certified.Technical | named_iff | Name the disappearance only when the class prescription targets an actual whole śap.
theorem named_iff (x : Input) (k : Elision.Lumat) :
    Technical.nameRun (event x,k) = true ↔
      x.tense = .present ∧ Domain x ∧ k = .shlu := by
  have command (m : Mode) : RootChanges.sapBy .slu (theme m) = true ↔ m = .present := by
    rw [RootChanges.exactHu.iff_spec]
    cases m <;> simp [RootChanges.huSpec,theme,due_iff]
  rw [Technical.exactNames.iff_spec]
  cases h : x.tense <;> cases k <;>
    simp [Technical.nameSpec,Technical.whole,← Technical.silent_iff,event,
      command,due_iff,h,Domain]

/-- In a lost position only the ślu name supplies this trigger. An
unfilled position can instead accompany independent liṭ reduplication. -/
def read (m : Mode) (e : Technical.Event) : CopyStem.Context :=
  if Technical.absent e then
    if Technical.nameRun (e,.shlu) then {outside := .shlu} else {}
  else if m == .perfect && e.output.flatten.isEmpty then {outside := .lit} else {}

def context (m : Mode) : CopyStem.Context :=
  {outside := if m == .present then .shlu else .lit}

theorem supplied (x : Input) :
    read x.tense (event x) = if x.pieces.flatten = [] then context x.tense else {} := by
  have aligned : (event x).output = x.pieces := rfl
  simp only [read,disappearance,named_iff,aligned,Domain]
  cases h : x.tense <;> by_cases s : x.pieces.flatten = [] <;> simp [context,s]

def nij : B123.Host := .one ⟨[.n],.i,[.j]⟩
abbrev Stage := CopyStem.Trace × Form

def copies (x : Input) : List Stage :=
  CopyStem.pipeline.run (read x.tense (event x),.root 0 nij)

-- connects: Panini.Certified.Technical | Panini.Whole.CopyStem | transfer | Recover the whole copy trace from the aligned occurrence. An audible remnant cannot authorize either route.
theorem transfer (x : Input) :
    copies x = if x.pieces.flatten = [] then [CopyStem.witness (context x.tense) nij]
      else [] := by
  rw [copies,supplied]
  split
  · apply CopyStem.progress
    cases x.tense <;> simp [CopyStem.Licensed,context]
  · apply (CopyStem.rejects _).mpr
    simp [CopyStem.Domain,CopyStem.Licensed]

def edit (z : Stage) : RepeatedBase.Copy :=
  let reduced := z.1.2.2.2
  {trigger := z.1.2.1.why, root := "ṇijir", form := reduced,
   out := reduced.dropLast ++ [.p .e]}

def finish (z : Stage) : Trigger × Form :=
  let q := edit z
  (q.trigger, if RepeatedBase.clean q then q.out ++ z.2.drop q.form.length else z.2)

def nenij : Form := [.p .n,.p .e,.p .n,.p .i,.p .j]
def ninij : Form := [.p .n,.p .i,.p .n,.p .i,.p .j]

-- connects: Panini.Whole.CopyStem | Panini.Certified.RepeatedBase | grade | Both traces have reduced ni. Only the surviving ślu history licenses e on that very copy.
theorem grade (m : Mode) :
    finish (CopyStem.witness (context m) nij) =
      if m = .present then (.slu,nenij) else (.lit,ninij) := by
  have allowed : RepeatedBase.clean (edit (CopyStem.witness (context m) nij)) = true ↔
      m = .present := by
    rw [RepeatedBase.exactClean.iff_spec]
    cases m
    · exact iff_of_true ⟨rfl,.inl rfl,⟨[.p .n],rfl,rfl⟩⟩ rfl
    · exact iff_of_false (fun h => (show Trigger.lit ≠ .slu by decide) h.1) (by decide)
  simp only [finish,allowed]
  cases m <;> rfl

def run (x : Input) := (copies x).map finish

def Evidence (x : Input) (t : Trigger) (w : Form) :=
  Domain x ∧ ((x.tense = .present ∧ t = .slu ∧ w = nenij) ∨
    (x.tense = .perfect ∧ t = .lit ∧ w = ninij))

theorem sound_complete (x : Input) (t : Trigger) (w : Form) :
    (t,w) ∈ run x ↔ Evidence x t w := by
  rw [run,transfer]
  cases h : x.tense <;> by_cases s : x.pieces.flatten = [] <;>
    simp [s,grade,Evidence,Domain,h]

theorem progress (x : Input) : Domain x ↔ ∃ t w, Evidence x t w := by
  constructor
  · intro s
    cases h : x.tense
    · exact ⟨.slu,nenij,s,.inl ⟨h,rfl,rfl⟩⟩
    · exact ⟨.lit,ninij,s,.inr ⟨h,rfl,rfl⟩⟩
  · exact fun ⟨_,_,s,_⟩ => s

def grammar : Pass Input Trigger Form := ⟨Domain,Evidence,run,sound_complete,progress⟩

/-- One traversal of the aligned pieces per test, one finite copy
pass and a single edit of the reduced occurrence. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  rw [run,List.length_map]
  exact CopyStem.bound _

theorem recover (x : Input) (w : Form) (h : w ∈ grammar.outputs x) :
    Technical.absent (event x) = true ↔ w = nenij := by
  rw [grammar.realizes] at h
  rw [disappearance]
  obtain ⟨t,k⟩ := h
  change Evidence x t w at k
  rcases k with ⟨s,⟨m,_,rfl⟩ | ⟨m,_,rfl⟩⟩
  · exact iff_of_true ⟨m,s⟩ rfl
  · simp [m,show ninij ≠ nenij by decide]

theorem contrast :
    run ⟨.present,[[],[]]⟩ = [(.slu,nenij)] ∧
    run ⟨.perfect,[[],[]]⟩ = [(.lit,ninij)] := ⟨rfl,rfl⟩

theorem controls :
    nenij ∉ grammar.outputs ⟨.perfect,[]⟩ ∧
    ninij ∉ grammar.outputs ⟨.present,[]⟩ ∧
    run ⟨.present,[[],[.a]]⟩ = [] ∧
    run ⟨.perfect,[[.a],[]]⟩ = [] ∧
    (read .present {event ⟨.present,[]⟩ with command := .named .luk}).outside = .other := by
  exact ⟨by decide,by decide,rfl,rfl,rfl⟩

end Panini.Whole.BasisAbsent
