import Panini.Whole.Pass
import Panini.Whole.Agreement
import Panini.Certified.ActiveChoice
import Panini.Certified.RemainingVoices
import Panini.Certified.AgreementEndings
import Panini.Derivation.LetEndings

/-!
# Who can use this leṭ ending of yaj?

Take an independently licensed Vedic leṭ position of simple unprefixed
agentive yaj 'sacrifice', ordinary agreement and no other voice grounds.
A complete analysis gives the principal results, payment and linked words
for the event. It also gives at most one relevant pronoun (possibly
understood). Other event reports do not affect this occurrence.

LetEndings starts with a supplied slot. Here the agent, the beneficiary
and a word indicating the same principal result determine the available
series. The counted controller determines the row and column. The output
omits all those labels. An inverse theorem recovers the conditions on
the event from any regular leṭ ending at this stage. The optional choice
of series can admit both i loss and se → sai for the same request.

The output is the initial augment and the ending body as phones, before
joining. Exclude Vedic exchanges, further changes to jh, sip insertion
before leṭ, the stem, accent, and word-final changes. These are structural
predictions, with no claim that every combination occurs in a mantra.

Kāśikā on yaj, principal fruit versus the priest's fee, a linked word,
and the residual series
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.72.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.77.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.78.htm
Kāśikā 3.4.78–80, 94–98 and Nyāsa on protecting āṭ and excluding
optional e → ai in the two ā-initial middle duals
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.95.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.96.htm
-/

namespace Panini.Whole.MoodEnding
open Batch Certified Grammar Derivation
open B018 (Pada)
open B062 (Sounds)
open LetEndings (Slot)
open ActiveChoice (Fact)

structure Event where
  actor : Personal.Party
  pronoun : Option B018.Associate
  token : Nat
  facts : List (Nat × Fact)

def Principal (x : Event) :=
  ∃ r, (x.token,Fact.principal r x.actor.id) ∈ x.facts

def Linked (x : Event) :=
  ∃ r, (x.token,Fact.principal r x.actor.id) ∈ x.facts ∧
    (x.token,Fact.cue r x.actor.id) ∈ x.facts

def Voice (x : Event) : Pada → Prop
  | .atmane => Principal x
  | .parasmai => ¬Principal x ∨ Linked x

def ask (x : Event) (a : Personal.Agreement) : ActiveChoice.Query :=
  {stem := .plain .other, actor := x.actor.id, event := x.token, facts := x.facts,
   marks := (B011.mark .yaj).toList.map fun
     | .svarita => .svarita
     | .nya => .nya
   candidate := .ting (Agreement.make .atmane a.person a.number).index}

def direct (x : Event) (a : Personal.Agreement) :=
  ActiveChoice.benefitMiddle ActiveChoice.marked (ask x a)

def byWord (x : Event) (a : Personal.Agreement) :=
  ActiveChoice.both ActiveChoice.explicitWord (ask x a)

open ActiveChoice in
theorem grants (x : Event) (a : Personal.Agreement) :
    (direct x a = true ↔ Principal x ∧ ¬Linked x) ∧
    (byWord x a = true ↔ Linked x) := by
  have m : Middle (ask x a) := by
    refine ⟨rfl,.inl ⟨_,rfl,?_⟩⟩
    rcases a with ⟨h,n⟩
    change 9 ≤ (B018.selectTing .atmane h n).val
    cases h <;> cases n <;> decide
  have b : MarkedBase (ask x a) := .inl (.head _)
  rw [direct,exactMarked.iff_spec,ForActor,byWord,exactWord.iff_spec,Explicit]
  simp only [m,b,true_or,or_true,and_true,true_and]
  exact ⟨Iff.rfl,Iff.rfl⟩

def residue (x : Event) (a : Personal.Agreement) : RemainingVoices.Residual :=
  ⟨{occurrence := x.token, facts := [],
    grounds := if direct x a then [⟨x.token,72,.atmane,[]⟩] else []},
   {member := .ting (Agreement.make .parasmai a.person a.number).index}⟩

theorem residue_iff (x : Event) (a : Personal.Agreement) :
    RemainingVoices.defaultRun (residue x a) = true ↔ ¬direct x a = true := by
  have p : RemainingVoices.acceptP (residue x a).test := by
    refine ⟨rfl,rfl,.inl ⟨_,rfl,?_⟩⟩
    rcases a with ⟨h,n⟩
    change (B018.selectTing .parasmai h n).val < 9
    cases h <;> cases n <;> decide
  rw [RemainingVoices.exactResidual.iff_spec,RemainingVoices.defaultSpec,and_iff_left p]
  cases h : direct x a <;> simp [RemainingVoices.valid,residue,h]

def series (x : Event) (a : Personal.Agreement) : List Pada :=
  if RemainingVoices.defaultRun (residue x a) then
    if byWord x a then [.parasmai,.atmane] else [.parasmai]
  else [.atmane]

-- connects: Panini.Certified.ActiveChoice | Panini.Certified.RemainingVoices | voice_iff | Only an obligatory grant blocks the default at the counted slot. A matching word independently admits the middle.
theorem voice_iff (x : Event) (a : Personal.Agreement) (p : Pada) :
    p ∈ series x a ↔ Voice x p := by
  classical
  have e : Linked x → Principal x := fun ⟨r,h,_⟩ => ⟨r,h⟩
  unfold series
  simp only [residue_iff,(grants x a).1,(grants x a).2]
  cases p <;> by_cases b : Principal x <;> by_cases c : Linked x <;>
    simp_all [Voice]

def cell (i : Slot) : AgreementEndings.Cell :=
  ⟨.letV,Personal.to62 i.pada,Personal.person62 i.person,Personal.number62 i.number⟩

def Fits (x : Event) (i : Slot) :=
  Voice x i.pada ∧ i.person = B018.agree x.actor.id x.pronoun ∧
  Personal.CountFits x.actor.count i.number

def Seat (x : Event) (e : Agreement.Ending) (i : Slot) :=
  Voice x i.pada ∧ Agreement.CertifiedChoice x.actor x.pronoun i.pada e ∧
  e.person = i.person ∧ e.number = i.number ∧
  AgreementEndings.assignment ⟨cell i,e.citation⟩

def marked (i : Slot) := Agreement.make i.pada i.person i.number

-- connects: Panini.Whole.Agreement | Panini.Certified.AgreementEndings | seat_iff | The pronoun and cardinality tests constrain the very same marked citation at the leṭ position.
theorem seat_iff (x : Event) (e : Agreement.Ending) (i : Slot) :
    Seat x e i ↔ Fits x i ∧ e = marked i := by
  rw [Seat,Agreement.controls]
  constructor
  · rintro ⟨v,⟨a,b⟩,p,n,_⟩
    rw [p,n] at a b
    exact ⟨⟨v,(Personal.controller_iff ..).mp a⟩,b⟩
  · rintro ⟨⟨v,h⟩,rfl⟩
    refine ⟨v,⟨(Personal.controller_iff ..).mpr h,rfl⟩,rfl,rfl,
      (AgreementEndings.exactTing.iff_spec _).mp ?_⟩
    rcases i with ⟨p,r,n⟩
    cases p <;> cases r <;> cases n <;> rfl

def assign (x : Event) :=
  (Personal.controller x.actor x.pronoun).toList.flatMap fun a =>
    (series x a).map fun p =>
      let i : Slot := ⟨p,a.person,a.number⟩
      (marked i,i)

theorem assign_iff (x : Event) (e : Agreement.Ending) (i : Slot) :
    (e,i) ∈ assign x ↔ Seat x e i := by
  simp only [assign,List.mem_flatMap,Option.mem_toList,Option.mem_def,List.mem_map,
    voice_iff,Prod.mk.injEq,seat_iff]
  constructor
  · rintro ⟨⟨r,n⟩,h,p,v,rfl,rfl⟩
    exact ⟨⟨v,(Personal.controller_iff ..).mp h⟩,rfl⟩
  · rcases i with ⟨p,r,n⟩
    rintro ⟨⟨v,h⟩,rfl⟩
    exact ⟨⟨r,n⟩,(Personal.controller_iff ..).mpr h,p,v,rfl,rfl⟩

def selection : Pass Event Agreement.Ending Slot where
  accepts x := x.actor.count ≠ 0
  allows := Seat
  run := assign
  checked := assign_iff
  progress x := by
    rw [Ne,← Personal.controller_missing x.actor x.pronoun]
    constructor
    · intro h
      cases c : Personal.controller x.actor x.pronoun with
      | none => contradiction
      | some a =>
        obtain ⟨r,n⟩ := a
        have w : ∃ p, Voice x p := by
          by_cases b : Principal x
          · exact ⟨.atmane,b⟩
          · exact ⟨.parasmai,.inl b⟩
        obtain ⟨p,v⟩ := w
        exact ⟨_,⟨p,r,n⟩,(seat_iff ..).mpr ⟨⟨v,(Personal.controller_iff ..).mp c⟩,rfl⟩⟩
    · rintro ⟨e,i,k⟩ c
      have h := (Personal.controller_iff ..).mpr ((seat_iff ..).mp k).1.2
      rw [c] at h
      contradiction

/-! Give the trace the actual augmented string before the changes in
95–98. Only its tail enters the comparison. The head is reattached once. -/

open AgreementEndings in
def First (i : Slot) (z : Sounds) :=
  letSpec ⟨cell i,z⟩ ∧
    (i.pada = .atmane →
      middleSpec .thas ⟨cell i,spell z.tail⟩ ∨ middleSpec .ti ⟨cell i,spell z.tail⟩)

open AgreementEndings in
theorem first_iff (i : Slot) (z : Sounds) :
    z ∈ addA (cell i) ↔ First i z := by
  have h := exactInitialA.iff_spec ⟨cell i,z⟩
  rw [test_iff] at h
  refine h.trans ⟨fun g => ⟨g,?_⟩,And.left⟩
  intro d
  have tail : z.tail = letBody (cell i) := g.2.2.1
  rw [← exactThas.iff_spec,← exactTi.iff_spec,tail]
  rcases i with ⟨p,r,n⟩
  change p = .atmane at d
  subst p
  cases r <;> cases n <;> decide

def modifyBody (i : Slot) (body : Sounds) : List Sounds :=
  match i.pada with
  | .atmane =>
    match body with
    | .aa :: rest => [.ai :: rest]
    | _ => [body,body.dropLast ++ [.ai]]
  | .parasmai =>
    if body.getLast? = some .i ∨ (i.person = .uttama ∧ body.getLast? = some .s)
    then [body,body.dropLast] else [body]

/-- The three unchanged active cells have no licensed deletion. -/
def Fixed (i : Slot) :=
  i.pada = .parasmai ∧
    ((i.person = .prathama ∧ i.number = .dvi) ∨
     (i.person = .madhyama ∧ i.number ≠ .eka))

instance (i : Slot) : Decidable (Fixed i) := by unfold Fixed; infer_instance

open AgreementEndings in
def Body (i : Slot) (y : Sounds) :=
  editSpec .raiseA ⟨cell i,y⟩ ∨ editSpec .raiseE ⟨cell i,y⟩ ∨
  editSpec .loseI ⟨cell i,y⟩ ∨ editSpec .loseS ⟨cell i,y⟩ ∨
  (Fixed i ∧ y = letBody (cell i))

open AgreementEndings in
private def options (i : Slot) (a : Edit) : List Sounds :=
  let c := cell i
  if dispatch a c.mode c.pada then candidates a c.person c.number else []

open AgreementEndings in
private theorem options_iff (i : Slot) (a : Edit) (y : Sounds) :
    y ∈ options i a ↔ editRun a ⟨cell i,y⟩ = true := by
  simp only [options,editRun,Bool.and_eq_true,decide_eq_true_eq]
  split <;> simp_all

open AgreementEndings in
theorem body_iff (i : Slot) (y : Sounds) :
    y ∈ modifyBody i (letBody (cell i)) ↔ Body i y := by
  have h : modifyBody i (letBody (cell i)) =
      options i .raiseA ++ (options i .raiseE ++ (options i .loseI ++
      (options i .loseS ++ (if Fixed i then [letBody (cell i)] else [])))) := by
    rcases i with ⟨p,r,n⟩
    cases p <;> cases r <;> cases n <;> rfl
  rw [h,Body,← exactLetA.iff_spec,← exactLetE.iff_spec,
    ← exactLetI.iff_spec,← exactLetS.iff_spec]
  simp only [List.mem_append,options_iff]
  split <;> simp_all

def EditPath (i : Slot) (z w : Sounds) :=
  First i z ∧ ∃ y, Body i y ∧ w = z.take 1 ++ y

def inflect (i : Slot) :=
  (AgreementEndings.addA (cell i)).flatMap fun z =>
    (modifyBody i z.tail).map fun y => (z,z.take 1 ++ y)

theorem inflect_iff (i : Slot) (z w : Sounds) :
    (z,w) ∈ inflect i ↔ EditPath i z w := by
  simp only [inflect,List.mem_flatMap,List.mem_map,Prod.mk.injEq,first_iff]
  constructor
  · rintro ⟨z,h,y,b,rfl,rfl⟩
    rw [h.1.2.2.1] at b
    exact ⟨h,y,(body_iff ..).mp b,rfl⟩
  · rintro ⟨h,y,b,rfl⟩
    exact ⟨z,h,y,by rw [h.1.2.2.1,body_iff]; exact b,rfl,rfl⟩

-- connects: Panini.Certified.AgreementEndings | Panini.Derivation.LetEndings | inventory_eq | Reading the protected augment and the actual ending edges reproduces precisely the effective leṭ alternatives.
theorem inventory_eq (i : Slot) :
    (inflect i).map Prod.snd =
    (LetEndings.variants i).map fun t => LetEndings.vedic i t.1 t.2 := by
  rcases i with ⟨p,h,n⟩
  cases p <;> cases h <;> cases n <;> rfl

theorem count (i : Slot) :
    (inflect i).length = if (LetEndings.optional i).isSome then 4 else 2 := by
  have h := (LetEndings.counts i).2
  rw [← inventory_eq,List.length_map] at h
  exact h

def ending : Pass Slot Sounds Sounds where
  accepts _ := True
  allows := EditPath
  run := inflect
  checked := inflect_iff
  progress i := by
    have h := count i
    cases r : inflect i with
    | nil =>
      rw [r,List.length_nil] at h
      split at h <;> contradiction
    | cons p ps =>
      exact iff_of_true trivial ⟨p.1,p.2,(inflect_iff ..).mp (r ▸ List.mem_cons_self)⟩

def machine := selection.chain ending (fun _ _ _ _ => trivial)

theorem chooses (x : Event) (i : Slot) :
    i ∈ selection.outputs x ↔ Fits x i := by
  rw [Pass.realizes]
  change (∃ e, Seat x e i) ↔ _
  simp only [seat_iff,exists_and_left,exists_eq,and_true]

theorem finished (i : Slot) (w : Sounds) :
    w ∈ ending.outputs i ↔ ∃ z, EditPath i z w := ending.realizes i w

def Reading (x : Event) (w : Sounds) :=
  ∃ i z, Fits x i ∧ EditPath i z w

-- connects: Panini.Whole.Agreement | Panini.Certified.AgreementEndings | complete | The event and its counted controller license exactly these unlabeled leṭ phone sequences through the two successive middle priorities and the active losses.
theorem complete (x : Event) (w : Sounds) :
    w ∈ machine.outputs x ↔ Reading x w := by
  rw [machine,Pass.outputs_chain,List.mem_flatMap]
  simp only [chooses,finished,Reading,exists_and_left]

theorem progress (x : Event) : machine.run x ≠ [] ↔ x.actor.count ≠ 0 :=
  (machine.productive x).symm

theorem continues (x : Event) (e : Agreement.Ending) (i : Slot) (h : Seat x e i) :
    ∃ z w, ((e,i,z),w) ∈ machine.run x :=
  Pass.continues selection ending (fun _ _ _ _ => trivial) ((assign_iff ..).mpr h)

/-- Finite scans over the evidence, at most two series, two augment
lengths and at most two internal edits. No feedback or unbounded search. -/
theorem bound (x : Event) : (machine.run x).length ≤ 8 := by
  have k (i : Slot) : (ending.outputs i).length ≤ 4 := by
    change ((inflect i).map Prod.snd).length ≤ 4
    rw [List.length_map,count]
    split <;> decide
  suffices h : (machine.outputs x).length ≤ 8 by simpa [Pass.outputs] using h
  rw [machine,Pass.outputs_chain]
  cases c : Personal.controller x.actor x.pronoun with
  | none => simp [Pass.outputs,selection,assign,c]
  | some a =>
    have u := k ⟨.parasmai,a.person,a.number⟩
    have v := k ⟨.atmane,a.person,a.number⟩
    have q : selection.outputs x =
        (series x a).map fun p => ⟨p,a.person,a.number⟩ := by
      simp [selection,Pass.outputs,assign,c,Function.comp_def]
    rw [q,series]
    split
    · split <;> simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.length_append] <;> omega
    · simpa using Nat.le_trans v (by decide : 4 ≤ 8)

/-! With leṭ given, even short am has just one source. The ambiguity
with laṅ in the larger inventory cannot license another leṭ slot. -/

open LetEndings in
private theorem one_slot {i j : Slot} {w : Sounds}
    (a : w ∈ ending.outputs i) (b : w ∈ ending.outputs j) : i = j := by
  change w ∈ (inflect i).map Prod.snd at a
  change w ∈ (inflect j).map Prod.snd at b
  rw [inventory_eq,List.mem_map] at a b
  obtain ⟨⟨l,u⟩,hi,rfl⟩ := a
  obtain ⟨⟨r,v⟩,hj,h⟩ := b
  have m := (admit_subj i l u).mpr hi
  have p := (recover _ m _).mp ⟨m,rfl⟩
  have q := (recover _ m (.subj j r v)).mp ⟨(admit_subj ..).mpr hj,h⟩
  unfold readings at p q
  split at q
  · rename_i e
    rw [if_pos e] at p
    simp at p q
    exact p.1.trans q.1.symm
  · split at q
    · simp at q
    · simp at q
      exact q.1.symm

-- connects: Panini.Derivation.LetEndings | Panini.Certified.ActiveChoice | read_back | Each admissible leṭ record identifies exactly the permitted benefit or residual condition and the required person and cardinality.
theorem read_back (x : Event) (i : Slot) (w : Sounds) (h : ∃ z, EditPath i z w) :
    w ∈ machine.outputs x ↔ Fits x i := by
  rw [machine,Pass.outputs_chain,List.mem_flatMap]
  constructor
  · rintro ⟨j,s,r⟩
    rw [one_slot ((finished ..).mpr h) r]
    exact (chooses ..).mp s
  · exact fun s => ⟨i,(chooses ..).mpr s,(finished ..).mpr h⟩

def rite : Event :=
  ⟨⟨5,1⟩,some ⟨.yusmad,5,.understood⟩,7,[(7,.principal 3 5)]⟩

def explicitRite : Event := {rite with facts := (7,.cue 3 5) :: rite.facts}
def paid : Event := {rite with facts := [(7,.principal 3 2),(7,.incidental 4 5)]}
def pair : Event := {rite with actor := ⟨5,2⟩}
def speakers : Event :=
  {paid with actor := ⟨5,2⟩,pronoun := some ⟨.asmad,5,.spoken⟩}

theorem contrast :
    machine.outputs paid = [[.a,.s,.i],[.a,.s],[.aa,.s,.i],[.aa,.s]] ∧
    machine.outputs rite = [[.a,.s,.e],[.a,.s,.ai],[.aa,.s,.e],[.aa,.s,.ai]] ∧
    machine.outputs explicitRite = machine.outputs paid ++ machine.outputs rite ∧
    machine.outputs pair = [[.a,.ai,.th,.e],[.aa,.ai,.th,.e]] ∧
    machine.outputs speakers =
      [[.a,.v,.a,.s],[.a,.v,.a],[.aa,.v,.a,.s],[.aa,.v,.a]] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    machine.outputs {rite with actor := ⟨5,0⟩} = [] ∧
    machine.outputs {rite with facts := (8,.cue 3 5) :: rite.facts} = machine.outputs rite ∧
    machine.outputs {rite with facts := (7,.cue 4 5) :: rite.facts} = machine.outputs rite ∧
    machine.outputs {pair with pronoun := some ⟨.yusmad,6,.understood⟩} =
      [[.a,.ai,.t,.e],[.aa,.ai,.t,.e]] ∧
    [.aa,.s,.ai] ∉ machine.outputs paid ∧
    [.a,.th,.e] ∉ machine.outputs rite ∧
    [.aa,.ai,.th,.ai] ∉ machine.outputs pair ∧
    [.ai,.ai,.th,.e] ∉ machine.outputs pair := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  rw [contrast.1,contrast.2.1,contrast.2.2.2.1]
  decide

end Panini.Whole.MoodEnding
