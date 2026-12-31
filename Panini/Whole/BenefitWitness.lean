import Panini.Derivation.VoiceBeneficiary
import Panini.Derivation.VerbalStem
import Panini.Certified.ActiveChoice
import Panini.Whole.Agreement
import Panini.Whole.Pass

/-!
# Faulty recitation, a linked result and the disappearing command ending

Kāśikā at 1.3.71, under abhyāsa and the last question "abhyāse iti kim?",
contrasts *padaṃ mithyā kārayate* (repeated) with *padaṃ mithyā kārayati*
(once). Its opening stipulates the ṇic reading even for another's benefit.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.71.htm

Compare the principal-result condition in Kāśikā at 1.3.74 and the five
grounds in Kāśikā at 1.3.77. In particular Nyāsa at the latter, in its
closing examples, has *svaṃ kaṭaṃ kārayate, kārayati vā* for a mat.
The present transfer of the word option to recitation and its competition
with the independent grant of 71 are predictions under VoiceBeneficiary's
priority convention. Mithyā itself supplies no evidence of self-benefit.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.74.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.77.htm

We predict a second singular loṭ contrast *kāraya* / *kārayasva*.
For hi, its loss after short a, and the middle alternative see Kāśikā at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.87.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.105.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.91.htm

Domain: ordinary agentive transitive causative kṛ in recitation only.
The analysed event supplies the thematic stem kāraya-, ordinary laṭ or
loṭ and up to one relevant associate. Occasion IDs identify performances,
including intended ones for loṭ. Evidence for the actor's principal
result is exhaustive. Other results and fees are immaterial. Assume no
other competing voices. We inflect the verb alone, before external sound
changes (including final s), without deriving the stem, proving time or
illocution, assigning accent, duplicating verbs or admitting tātaṅ.
Unlike plain-root NityaVoice or PrefixVoice, this checks whether two
different performances force the middle over a separately linked cue.
-/

namespace Panini.Whole.BenefitWitness

open Batch Grammar Derivation Certified
open B018 (Pada)
open ActiveChoice (Fact)

structure Request where
  mood : Personal.Mood
  agent : Personal.Party
  associate : Option B018.Associate := none
  event : Nat
  facts : List (Nat × Fact)

def Performed (x : Request) := ∃ i, (x.event, Fact.occasion i) ∈ x.facts

def Recurrent (x : Request) :=
  (x.event, Fact.mithya) ∈ x.facts ∧
  ∃ i, (x.event, Fact.occasion i) ∈ x.facts ∧
    ∃ j, (x.event, Fact.occasion j) ∈ x.facts ∧ i ≠ j

def Own (x : Request) := ∃ r, (x.event, Fact.principal r x.agent.id) ∈ x.facts

def Heard (x : Request) :=
  ∃ r, (x.event, Fact.principal r x.agent.id) ∈ x.facts ∧
    (x.event, Fact.cue r x.agent.id) ∈ x.facts

def Permitted (x : Request) : Pada → Prop
  | .atmane => Recurrent x ∨ Own x
  | .parasmai => ¬Recurrent x ∧ (Own x → Heard x)

def Domain (x : Request) := x.agent.count ≠ 0 ∧ Performed x

/-- A representative taṅ occurrence tests membership of the series only.
The actual tiṅ occurrence is selected from the counted controller below. -/
def probe (x : Request) : ActiveChoice.Query :=
  {stem := .nic .kr, actor := x.agent.id, event := x.event, facts := x.facts}

private theorem middle (x : Request) : ActiveChoice.Middle (probe x) :=
  ⟨rfl, .inl ⟨9, rfl, by decide⟩⟩

private theorem nic (x : Request) : ActiveChoice.NicBase (probe x) := ⟨.kr, rfl⟩

def cued (x : Request) := ActiveChoice.both ActiveChoice.explicitWord (probe x)
def unspoken (x : Request) := ActiveChoice.benefitMiddle ActiveChoice.hasNic (probe x)

theorem cued_iff (x : Request) : cued x = true ↔ Heard x := by
  rw [cued, ActiveChoice.exactWord.iff_spec, ActiveChoice.Explicit]
  simp only [nic, middle, true_or, or_true, true_and, and_true]
  rfl

theorem unspoken_iff (x : Request) : unspoken x = true ↔ Own x ∧ ¬Heard x := by
  rw [unspoken, ActiveChoice.exactNic.iff_spec, ActiveChoice.ForActor,
    and_iff_right (nic x), and_iff_left (middle x)]
  rfl

/-- In this use only equality with the actor is observable. The successor
represents the class of all other recipients. -/
def scene (x : Request) : VoiceBeneficiary.Scene :=
  {agent := x.agent, associate := x.associate, expressed := cued x,
   beneficiary := if cued x || unspoken x then x.agent.id else x.agent.id + 1}

theorem recipient (x : Request) : (scene x).beneficiary = x.agent.id ↔ Own x := by
  have h : Heard x → Own x := fun ⟨r,h,_⟩ => ⟨r,h⟩
  simp only [scene]
  split <;> rename_i e <;> simp only [Bool.or_eq_true, cued_iff, unspoken_iff] at e
  · exact iff_of_true rfl (e.elim h And.left)
  ·
    have f : ¬Own x := fun a => e (.inr ⟨a,fun b => e (.inl b)⟩)
    simp [f]

/-- Saturate at two, the highest threshold inspected by the old derivation.
Duplicate reports alone cannot advance a single performance to two. -/
def frequency (ids : List Nat) :=
  if ids.isEmpty then 0
  else if ids.any (fun i => ids.any (fun j => decide (i ≠ j))) then 2 else 1

private theorem happens (ids : List Nat) :
    frequency ids ≠ 0 ↔ ∃ i, i ∈ ids := by
  cases ids with
  | nil => simp [frequency]
  | cons h t =>
    refine iff_of_true ?_ ⟨h,by simp⟩
    simp only [frequency,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte]
    split <;> decide

private theorem several (ids : List Nat) :
    2 ≤ frequency ids ↔ ∃ i ∈ ids, ∃ j ∈ ids, i ≠ j := by
  cases ids with
  | nil => simp [frequency]
  | cons h t =>
    simp only [frequency, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.any_eq_true, decide_eq_true_eq]
    split
    · next e => exact iff_of_true (by decide) e
    · next e => exact iff_of_false (by decide) e

private theorem occasion (x : Request) (i : Nat) :
    i ∈ ActiveChoice.repetitions (probe x) ↔ (x.event, Fact.occasion i) ∈ x.facts := by
  rw [ActiveChoice.repetitions, List.mem_filterMap]
  constructor
  · rintro ⟨f,h,k⟩
    cases f <;> simp at k
    subst_vars
    obtain ⟨⟨e,g⟩,u,v⟩ := List.mem_filterMap.mp h
    simp [probe] at v
    obtain ⟨rfl,rfl⟩ := v
    exact u
  · intro h
    exact ⟨.occasion i, List.mem_filterMap.mpr ⟨_,h,by simp [probe]⟩, rfl⟩

def reading (x : Request) : VoiceBeneficiary.Reading :=
  .recite (decide ((x.event, Fact.mithya) ∈ x.facts))
    (frequency (ActiveChoice.repetitions (probe x)))

theorem scope_iff (x : Request) :
    VoiceBeneficiary.inScope (scene x) (reading x) = true ↔ Performed x := by
  have h : (!(scene x).expressed || (scene x).beneficiary == (scene x).agent.id) = true := by
    by_cases e : cued x = true <;> simp [scene,e]
  simp only [VoiceBeneficiary.inScope,reading,h,Bool.true_and,bne_iff_ne,
    happens,occasion,Performed]

-- connects: Panini.Certified.ActiveChoice | Panini.Derivation.VoiceBeneficiary | independent | The full event ledger and threshold projection give the same independent ground for this transitive causative.
theorem independent (x : Request) :
    VoiceBeneficiary.Independent x.agent.id (reading x) ↔ Recurrent x := by
  simp only [reading, VoiceBeneficiary.Independent, decide_eq_true_eq, several,
    occasion, Recurrent]

theorem ledger_agrees (x : Request) :
    ActiveChoice.middle ActiveChoice.repeatWrong (probe x) = true ↔
      VoiceBeneficiary.Independent x.agent.id (reading x) := by
  rw [ActiveChoice.exactRepetition.iff_spec, ActiveChoice.WrongAgain, independent,
    and_iff_left (middle x), and_iff_right (show (probe x).stem = .nic .kr from rfl)]
  rfl

def series (x : Request) := VoiceBeneficiary.series x.mood (scene x) (reading x)

private theorem injective (m : Personal.Mood) (a : Personal.Agreement) (d p : Pada) :
    Personal.suffix m a d = Personal.suffix m a p ↔ d = p := by
  have e := Personal.series_separated m a
  cases d <;> cases p <;> simp [e,Ne.symm e]

-- connects: Panini.Certified.ActiveChoice | Panini.Derivation.VoiceBeneficiary | series_iff | Only a cue linked to a principal result for this actor can reopen the active series, and never over a repeated mithyā performance.
theorem series_iff (x : Request) (a : Personal.Agreement) (p : Pada)
    (h : Personal.controller x.agent x.associate = some a) :
    p ∈ series x ↔ Performed x ∧ Permitted x p := by
  have hs : Personal.controller (scene x).agent (scene x).associate = some a := h
  have t : Personal.suffix x.mood a p ∈
      VoiceBeneficiary.texts x.mood (scene x) (reading x) ↔ p ∈ series x := by
    simp [VoiceBeneficiary.texts, hs, List.mem_map, injective, series]
  rw [← t]
  have hi : VoiceBeneficiary.Independent (scene x).agent.id (reading x) ↔
      Recurrent x := independent x
  have hb : (scene x).beneficiary = (scene x).agent.id ↔ Own x := recipient x
  have hw : (scene x).expressed = true ↔ Heard x := cued_iff x
  have ht : VoiceBeneficiary.sensitive (reading x) = true := rfl
  cases p
  · rw [VoiceBeneficiary.active_iff x.mood _ hs]
    simp only [scope_iff, hi, ht, hb, hw, true_and, Permitted]
  · rw [VoiceBeneficiary.middle_iff x.mood _ hs]
    simp only [scope_iff, hi, ht, hb, true_and, Permitted]

abbrev Trace := Personal.Agreement × Pada

def chosen (x : Request) (a : Personal.Agreement) (p : Pada) :=
  Agreement.CertifiedChoice x.agent x.associate p (Agreement.make p a.person a.number)

theorem chosen_iff (x : Request) (a : Personal.Agreement) (p : Pada) :
    chosen x a p ↔ Personal.controller x.agent x.associate = some a := by
  rw [chosen, Agreement.controls]
  exact and_iff_left rfl

def run (x : Request) : List (Trace × String) :=
  match Personal.controller x.agent x.associate with
  | none => []
  | some a => (series x).map fun p =>
      ((a,p), "kāray" ++ VerbalStem.boundary (Personal.realize x.mood a p))

def Realizes (x : Request) (t : Trace) (w : String) :=
  chosen x t.1 t.2 ∧ Performed x ∧ Permitted x t.2 ∧
    w = "kāray" ++ VerbalStem.expected x.mood t.1 t.2

-- connects: Panini.Whole.Agreement | Panini.Derivation.VerbalStem | sound_complete | The counted controller licenses the same tiṅ as that realized at the thematic boundary, including zero hi and nontrivial middle dual contacts.
-- connects: Panini.Derivation.VoiceBeneficiary | Panini.Derivation.VerbalStem | sound_complete | The voice of the actual recitation ending governs the whole inflected form across both moods.
theorem sound_complete (x : Request) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Realizes x t w := by
  rcases t with ⟨a,p⟩
  simp only [Realizes,chosen_iff,run]
  cases h : Personal.controller x.agent x.associate with
  | none => simp
  | some b =>
    simp only [List.mem_map, Prod.mk.injEq, Option.some.injEq]
    constructor
    · rintro ⟨d,hd,⟨rfl,rfl⟩,rfl⟩
      obtain ⟨k,f⟩ := (series_iff _ _ _ h).mp hd
      exact ⟨rfl,k,f,by rw [(VerbalStem.boundary_grid ..).2.2]⟩
    · rintro ⟨rfl,k,f,rfl⟩
      exact ⟨p,(series_iff _ _ _ h).mpr ⟨k,f⟩,⟨rfl,rfl⟩,
        by rw [(VerbalStem.boundary_grid ..).2.2]⟩

theorem progress (x : Request) : Domain x ↔ ∃ t w, Realizes x t w := by
  constructor
  · rintro ⟨n,h⟩
    cases hc : Personal.controller x.agent x.associate with
    | none => exact (n ((Personal.controller_missing ..).mp hc)).elim
    | some a =>
      have grant : ∃ p, Permitted x p := by
        by_cases e : Recurrent x ∨ Own x
        · exact ⟨.atmane,e⟩
        · exact ⟨.parasmai,fun z => e (.inl z),fun z => (e (.inr z)).elim⟩
      obtain ⟨p,hp⟩ := grant
      exact ⟨(a,p),_,(chosen_iff ..).mpr hc,h,hp,rfl⟩
  · rintro ⟨⟨a,p⟩,_,ha,h,_⟩
    have k := (chosen_iff _ a p).mp ha
    exact ⟨fun n => by rw [(Personal.controller_missing ..).mpr n] at k; contradiction,h⟩

def inflect : Pass Request Trace String where
  accepts := Domain
  allows := Realizes
  run := run
  checked := sound_complete
  progress := progress

theorem words_iff (x : Request) (w : String) :
    w ∈ inflect.outputs x ↔ ∃ a p, chosen x a p ∧ Performed x ∧ Permitted x p ∧
      w = "kāray" ++ VerbalStem.expected x.mood a p := by
  rw [Pass.realizes]
  exact Prod.exists

theorem rejection (x : Request) : run x = [] ↔ x.agent.count = 0 ∨ ¬Performed x := by
  have h : Domain x ↔ run x ≠ [] := inflect.productive x
  by_cases z : x.agent.count = 0 <;> simpa [Domain,z] using (not_congr h).symm

/-- Each finite scan is over the given ledger or its occurrence projection.
At most two thematic joins follow, with no recursive derivation search. -/
theorem bound (x : Request) : (run x).length ≤ 2 := by
  unfold run
  split
  · decide
  · simp only [List.length_map, series, VoiceBeneficiary.series]
    split
    · rw [List.length_map]
      generalize VoiceBeneficiary.basis _ _ _ = b
      generalize (scene x).fruit = f
      cases b <;> cases f <;> decide
    · decide

private theorem width (x : Request) :
    (run x).length =
      (VoiceBeneficiary.texts x.mood (scene x) (reading x)).length := by
  have u : Personal.controller (scene x).agent (scene x).associate =
      Personal.controller x.agent x.associate := rfl
  rw [run, VoiceBeneficiary.texts,u]
  cases Personal.controller x.agent x.associate <;> simp [series]

-- connects: Panini.Derivation.VoiceBeneficiary | Panini.Certified.ActiveChoice | two_iff | A fully linked benefit cue produces two analyses exactly when there is a performance but no overriding repeated fault.
theorem two_iff (x : Request) : (run x).length = 2 ↔
    Domain x ∧ ¬Recurrent x ∧ Heard x := by
  rw [width, VoiceBeneficiary.branches, scope_iff]
  change (x.agent.count ≠ 0 ∧ Performed x ∧ ¬VoiceBeneficiary.Independent x.agent.id
    (reading x) ∧ true = true ∧ (scene x).beneficiary = x.agent.id ∧ cued x = true) ↔ _
  have h : Heard x → Own x := fun ⟨r,h,_⟩ => ⟨r,h⟩
  simp only [independent, recipient, cued_iff, Domain, and_assoc, true_and, eq_self_iff_true]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨And.right,fun e => ⟨h e,e⟩⟩

private theorem bare (m : Personal.Mood) (a : Personal.Agreement) (p : Pada) :
    "kāraya" = "kāray" ++ VerbalStem.expected m a p ↔
      m = .lot ∧ a = ⟨.madhyama,.eka⟩ ∧ p = .parasmai := by
  have h := VerbalStem.hi_only m a p
  have e : "kāraya" = "kāray" ++ VerbalStem.expected m a p ↔
      VerbalStem.expected m a p = "a" := by
    constructor
    · intro k
      change "kāray" ++ "a" = _ at k
      have v := congrArg String.data k.symm
      simp only [String.data_append] at v
      exact congrArg String.mk (List.append_cancel_left v)
    · intro k
      rw [k]
      rfl
  rw [e, ← (VerbalStem.boundary_grid m a p).2.2]
  exact h.1.trans h.2

-- connects: Panini.Derivation.VerbalStem | Panini.Whole.Agreement | zero_iff | A bare kāraya recovers second singular command agreement and the residual or explicitly licensed parasmai route despite complete loss of hi.
theorem zero_iff (x : Request) :
    "kāraya" ∈ inflect.outputs x ↔
      x.mood = .lot ∧ Personal.controller x.agent x.associate = some ⟨.madhyama,.eka⟩ ∧
      Performed x ∧ ¬Recurrent x ∧ (Own x → Heard x) := by
  simp only [words_iff, chosen_iff, bare]
  constructor
  · rintro ⟨a,p,h,k,t,m,rfl,rfl⟩
    exact ⟨m,h,k,t⟩
  · rintro ⟨m,h,k,t⟩
    exact ⟨_,.parasmai,h,k,t,m,rfl,rfl⟩

def recital (j : Nat) : Request :=
  {mood := .lat, agent := ⟨7,1⟩, event := 4,
   facts := [(4,.principal 8 3),(4,.mithya),(4,.occasion 1),(4,.occasion j)]}

theorem cited :
    inflect.outputs (recital 2) = ["kārayate"] ∧
    inflect.outputs (recital 1) = ["kārayati"] := by decide

def command (j r : Nat) : Request :=
  {recital j with
   mood := .lot, associate := some ⟨.yusmad,7,.understood⟩,
   facts := [(4,.principal 8 7),(4,.cue r 7),(4,.mithya),(4,.occasion 1),(4,.occasion j)]}

theorem predicted :
    inflect.outputs (command 1 8) = ["kāraya","kārayasva"] ∧
    inflect.outputs (command 2 8) = ["kārayasva"] ∧
    inflect.outputs (command 1 9) = ["kārayasva"] ∧
    inflect.outputs {recital 2 with agent := ⟨7,2⟩} = ["kārayete"] ∧
    inflect.outputs {recital 2 with agent := ⟨7,3⟩} = ["kārayante"] := by decide

theorem controls :
    inflect.outputs {recital 2 with facts :=
      [(4,.mithya),(4,.occasion 1),(5,.occasion 2)]} = ["kārayati"] ∧
    inflect.outputs {recital 2 with facts :=
      [(5,.mithya),(4,.occasion 1),(4,.occasion 2)]} = ["kārayati"] ∧
    inflect.outputs {recital 2 with facts := [(4,.mithya),(5,.occasion 1)]} = [] ∧
    inflect.outputs {recital 2 with agent := ⟨7,0⟩} = [] := by decide

end Panini.Whole.BenefitWitness
