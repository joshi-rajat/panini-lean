import Panini.Grammar.Personal

/-!
# Which observations distinguish the two readings of pari?

Follow the Kāśikā on 1.3.74–83. At 82 it reports that some readers
carry vah forward from 81. We compare that analysis with B012's narrow
reading. At 79 the exception defeats both the result condition and the
independent gandhana group of 32. A linked word in 77 makes the
result-based grant optional. It does not remove an independent grant.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.32.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.74.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.75.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.76.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.77.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.78.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.79.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.80.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.81.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.82.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.83.htm

The input is a licensed ordinary non-reciprocal agent reading or a
negative role control. One preverb at most. Use transitive yam and jñā,
excluding specialized senses and competing prescriptions, kṛ with only
the independent grants of B009, mṛṣ in the sense of enduring, and ṇic
on transitive pac with the causer as agent. Keep B012's upa-ram
conditions at the edge of the fragment. No claim of attestation for
arbitrary combinations of inputs. Empty output denotes rejection by this
fragment. Strings are Personal's intermediate laṭ or ordinary loṭ endings
including any separate augment, before combination with a stem.
-/

namespace Panini.Derivation.VoiceAlternatives

open Batch
open Grammar.Personal (Party Mood Agreement controller suffix from12)
open B012 (Preverb Basis Role Fruit Pada)

inductive Reading where
  | narrow | carryVah
  deriving DecidableEq

inductive Use where
  | causePac
  | yam (p : Preverb) (t : B012.Topic)
  | jna (p : Preverb)
  | kr (p : Preverb) (s : B009.Sense)
  | ksip (p : Preverb)
  | vah (p : Preverb)
  | mrs (p : Preverb)
  | ram (p : Preverb) (v : B012.Valency)
  deriving DecidableEq

def formation : Use → B012.Formation
  | .causePac => .nic .pac .bare ⟨.person, some .thing, false⟩
  | .yam p t => .simple (.yam t) p
  | .jna p => .simple .jna p
  | .kr p _ => .simple .kr p
  | .ksip p => .simple .ksip p
  | .vah p => .simple .vah p
  | .mrs p => .simple .mrs p
  | .ram p v => .simple (.ram v) p

def independent : Use → Bool
  | .kr _ s => B009.krSense s
  | _ => false

/-- The older kṛ prescription can strengthen the fruit-dependent choice.
If a prefix has already blocked that choice, it blocks this one too. -/
def policy (r : Reading) (u : Use) : Basis :=
  let b := B012.basis (formation u)
  if r = .carryVah ∧ u = .vah .pari then .residual
  else if b = .fruitDependent ∧ independent u then .fixedMiddle
  else b

/-- A direct input test, independent of the batch classifier. -/
def sensitive (r : Reading) : Use → Prop
  | .causePac => True
  | .yam p t => t = .ordinary ∧ (p = .sam ∨ p = .ud ∨ p = .aa)
  | .jna p => p = .bare
  | .kr p s => p ≠ .anu ∧ p ≠ .paraa ∧ B009.krSense s = false
  | .ksip p => p ≠ .abhi ∧ p ≠ .prati ∧ p ≠ .ati
  | .vah p => p ≠ .pra ∧ (p ≠ .pari ∨ r = .narrow)
  | .mrs p => p ≠ .pari
  | .ram .. => False

-- coverage: 1.3.75 | sensitive_iff | Transitive yam responds to the result only for three prefixes outside grantha.
-- coverage: 1.3.76 | sensitive_iff | The transitive jñā use requires no preverb for result sensitivity.
-- coverage: 1.3.80 | sensitive_iff | Three kṣip prefixes exclude result sensitivity.
-- coverage: 1.3.81 | sensitive_iff | Pra blocks the vah grant on both readings, pari on just one.
-- coverage: 1.3.82 | sensitive_iff | Pari blocks the result test for mṛṣ meaning endure on both readings.
theorem sensitive_iff (r : Reading) (u : Use) :
    policy r u = .fruitDependent ↔ sensitive r u := by
  cases u with
  | causePac => cases r <;> simp [sensitive] <;> rfl
  | yam p t => cases p <;> cases t <;>
      simp [policy, formation, B012.basis, B012.simpleBasis, independent, sensitive]
  | kr p s => cases p <;> cases h : B009.krSense s <;>
      simp [policy, formation, B012.basis, B012.simpleBasis, independent, sensitive, h]
  | ram p v => cases p <;> cases v <;>
      simp [policy, formation, B012.basis, B012.simpleBasis, independent, sensitive]
  | vah p => cases r <;> cases p <;>
      simp [policy, formation, B012.basis, B012.simpleBasis, independent, sensitive]
  | jna p | ksip p | mrs p => cases p <;>
      simp [policy, formation, B012.basis, B012.simpleBasis, independent, sensitive]

def series (r : Reading) (u : Use) (role : Role) (f : Fruit) : List Pada :=
  if role = .agent then B012.realize (policy r u) f else []

-- coverage: 1.3.32 | kr_survival | An earlier kṛ grant evaluated at an arbitrary B009 slot fixes the middle unless blocked by 79.
-- coverage: 1.3.79 | kr_survival | Anu and parā take priority even over kṛ senses independently granted the middle in B009.
-- connects: Panini.Batch.B009 | Panini.Batch.B012 | kr_survival | The fate of an earlier ordinary agent kṛ offer under the later prefix test.
theorem kr_survival (r : Reading) (p : Preverb) (s : B009.Sense) (slot : B009.Slot)
    (grant : B009.plain .krDo {sense := s} slot = some (B009.ending slot)) (f : Fruit) :
    series r (.kr p s) .agent f =
      if p = .anu ∨ p = .paraa then [.parasmai] else [.atmane] := by
  have h : B009.krSense s = true :=
    (B009.krSense_iff s).mpr ((B009.kr_do _ _).mp grant)
  cases p <;> simp [series, policy, formation, B012.basis, B012.simpleBasis,
    independent, h, B012.realize]

/-- B012 treats simple kṛ as ordinary. Even in a special sense,
unmarked self-benefit can hide the effect of restoring the earlier rule. -/
-- connects: Panini.Batch.B009 | Panini.Batch.B012 | enrichment_changes | Exact departure from the ordinary kṛ baseline when lexical information is restored.
theorem enrichment_changes (p : Preverb) (s : B009.Sense) (f : Fruit) :
    series .narrow (.kr p s) .agent f ≠ B012.choices (.simple .kr p) f ↔
      B009.krSense s = true ∧ p ≠ .anu ∧ p ≠ .paraa ∧ f ≠ .agent := by
  have base : B012.basis (.simple .kr p) =
      if p = .anu ∨ p = .paraa then .residual else .fruitDependent := by
    cases p <;> rfl
  by_cases h : p = .anu ∨ p = .paraa
  · rcases h with rfl | rfl <;>
      simp [series, policy, formation, B012.choices, base, B012.realize]
  · obtain ⟨ha, hp⟩ := not_or.mp h
    cases hs : B009.krSense s <;> cases f <;>
      simp [series, policy, formation, B012.choices, base, independent, hs,
        ha, hp, B012.realize, B012.byFruit]

-- coverage: 1.3.83 | ram_middle | Vi, āṅ and pari exclude the middle for either ram valency, with upa treated separately.
theorem ram_middle (r : Reading) (p : Preverb) (v : B012.Valency) (f : Fruit) :
    Pada.atmane ∈ series r (.ram p v) .agent f ↔
      p ≠ .vi ∧ p ≠ .aa ∧ p ≠ .pari ∧ (p = .upa → v = .intransitive) := by
  cases p <;> cases v <;>
    simp [series, policy, formation, B012.basis, B012.simpleBasis, independent, B012.realize]

/-- A prior analysis assigns a word to an event and the intended
recipient of its principal result. Incidental benefits are separate. -/
inductive Signal where
  | principal (event who : Nat)
  | incidental (event who : Nat)
  deriving DecidableEq

structure Scene where
  agent : Party
  event : Nat
  recipient : Nat
  words : List Signal := []
  role : Role := .agent
  associate : Option B018.Associate := none

def Scene.mark (x : Scene) : Signal := .principal x.event x.agent.id

def Scene.fruit (x : Scene) : Fruit :=
  if x.recipient = x.agent.id then
    if x.mark ∈ x.words then .byWord else .agent
  else .other

def Scene.frame (x : Scene) : B011.Frame :=
  { actor := x.agent.id, action := x.event, beneficiary := x.recipient }

-- coverage: 1.3.74 | causative_middle | For ṇic on transitive pac the middle remains available exactly at the earlier beneficiary test.
-- connects: Panini.Batch.B011 | Panini.Batch.B012 | causative_middle | For an original pac object and no transfer, the B011 choice tests middle availability after the explicit-word option.
theorem causative_middle (r : Reading) (x : Scene) :
    Pada.atmane ∈ series r .causePac x.role x.fruit ↔
      x.role = .agent ∧ B011.choose .pac x.frame (.ni none) = .atmane := by
  have hp : policy r .causePac = .fruitDependent := (sensitive_iff _ _).mpr trivial
  by_cases h : x.recipient = x.agent.id <;>
    by_cases w : x.mark ∈ x.words <;> by_cases a : x.role = .agent <;>
      simp [series, hp, B012.realize, B012.byFruit, Scene.fruit, Scene.frame, a,
        B011.choose, B011.licensed, B011.specialNi, h, w]

def render (m : Mood) (a : Agreement) (b : Basis) (f : Fruit) : List String :=
  (B012.realize b f).map (fun p => suffix m a (from12 p))

def endings (r : Reading) (u : Use) (x : Scene) (m : Mood) : List String :=
  if x.role = .agent then
    match controller x.agent x.associate with
    | none => []
    | some a => render m a (policy r u) x.fruit
  else []

open Grammar.Personal (controller_missing series_separated)

theorem empty_iff (r : Reading) (u : Use) (x : Scene) (m : Mood) :
    endings r u x m = [] ↔ x.role ≠ .agent ∨ x.agent.count = 0 := by
  rw [← controller_missing x.agent x.associate]
  by_cases h : x.role = .agent
  · simp only [endings, h, if_true]
    cases controller x.agent x.associate <;> cases policy r u <;> cases x.fruit <;>
      simp [render, B012.realize, B012.byFruit]
  · simp [endings, h]

-- coverage: 1.3.78 | residual_iff | With agreement, the lone parasmai ending requires a kartari reading and no surviving middle license.
theorem residual_iff (r : Reading) (u : Use) (x : Scene) (m : Mood) (a : Agreement)
    (ha : controller x.agent x.associate = some a) :
    endings r u x m = [suffix m a .parasmai] ↔
      x.role = .agent ∧ Pada.atmane ∉ series r u x.role x.fruit := by
  by_cases h : x.role = .agent
  · simp only [series, endings, h, ha, if_true]
    cases policy r u <;> cases x.fruit <;>
      simp [render, B012.realize, B012.byFruit, from12, series_separated]
  · simp [endings, h]

theorem no_duplicate (r : Reading) (u : Use) (x : Scene) (m : Mood) :
    (endings r u x m).Nodup := by
  unfold endings
  split
  · cases controller x.agent x.associate with
    | none => simp
    | some a =>
      cases policy r u <;> cases x.fruit <;>
        simp [render, B012.realize, B012.byFruit, from12, (series_separated m a).symm]
  · simp

private theorem mark_changes (m : Mood) (a : Agreement) (b : Basis) (x : Scene) :
    render m a b ({x with words := x.mark :: x.words} : Scene).fruit ≠
        render m a b x.fruit ↔
      b = .fruitDependent ∧ x.recipient = x.agent.id ∧ x.mark ∉ x.words := by
  unfold Scene.fruit
  have hm : ({x with words := x.mark :: x.words} : Scene).mark = x.mark := rfl
  rw [hm]
  by_cases h : x.recipient = x.agent.id <;> by_cases w : x.mark ∈ x.words <;>
    cases b <;> simp [render, B012.realize, B012.byFruit, h, w]

-- coverage: 1.3.77 | linked_word_changes | A new word changes the ending inventory exactly on an unmarked self-benefiting use still sensitive to the result.
-- connects: Panini.Batch.B012 | Panini.Grammar.Personal | linked_word_changes | The prefix, semantic and role exclusions survive ordinary laṭ and loṭ realization.
theorem linked_word_changes (r : Reading) (u : Use) (x : Scene) (m : Mood) :
    endings r u {x with words := x.mark :: x.words} m ≠ endings r u x m ↔
      x.role = .agent ∧ x.agent.count ≠ 0 ∧ sensitive r u ∧
        x.recipient = x.agent.id ∧ x.mark ∉ x.words := by
  rw [← sensitive_iff, ne_eq (a := x.agent.count), ← controller_missing x.agent x.associate]
  by_cases h : x.role = .agent
  · simp only [endings, h, if_true, true_and]
    cases controller x.agent x.associate with
    | none => simp
    | some a => simpa using mark_changes m a (policy r u) x
  · simp [endings, h]

theorem same_elsewhere (u : Use) (h : u ≠ .vah .pari) (x : Scene) (m : Mood) :
    endings .narrow u x m = endings .carryVah u x m := by
  simp [endings, policy, h]

-- coverage: 1.3.82 | readings_differ | Carrying forward vah changes the inventory exactly at pari-vah with agent benefit and licensed agreement.
theorem readings_differ (u : Use) (x : Scene) (m : Mood) :
    endings .narrow u x m ≠ endings .carryVah u x m ↔
      u = .vah .pari ∧ x.role = .agent ∧ x.agent.count ≠ 0 ∧
        x.recipient = x.agent.id := by
  by_cases hu : u = .vah .pari
  · subst u
    rw [ne_eq (a := x.agent.count), ← controller_missing x.agent x.associate]
    by_cases h : x.role = .agent
    · simp only [endings, h, if_true, true_and]
      cases controller x.agent x.associate with
      | none => simp
      | some a =>
        have hn : policy .narrow (.vah .pari) = .fruitDependent := rfl
        have hc : policy .carryVah (.vah .pari) = .residual := rfl
        by_cases b : x.recipient = x.agent.id <;> by_cases w : x.mark ∈ x.words <;>
          simp [hn, hc, Scene.fruit, b, w, render, B012.realize, B012.byFruit, from12,
            series_separated]
    · simp [endings, h]
  · simp [same_elsewhere u hu, hu]

/-- Retain every reading licensing one observed ending in a known scene.
An observed token supplies less information than the entire inventory. -/
def compatible (u : Use) (x : Scene) (m : Mood) (t : String) : List Reading :=
  [Reading.narrow, .carryVah].filter (fun r => decide (t ∈ endings r u x m))

theorem compatible_iff (r : Reading) (u : Use) (x : Scene) (m : Mood) (t : String) :
    r ∈ compatible u x m t ↔ t ∈ endings r u x m := by
  cases r <;> simp [compatible, List.mem_filter]

private theorem singleton_test (u : Use) (x : Scene) (m : Mood) (t : String) :
    (compatible u x m t = [.narrow] ↔
      t ∈ endings .narrow u x m ∧ t ∉ endings .carryVah u x m) ∧
    (compatible u x m t = [.carryVah] ↔
      t ∈ endings .carryVah u x m ∧ t ∉ endings .narrow u x m) := by
  by_cases hn : t ∈ endings .narrow u x m <;>
    by_cases hc : t ∈ endings .carryVah u x m <;> simp [compatible, hn, hc]

/-- Observing the middle in a self-benefiting pari-vah use always
distinguishes the narrow reading. Observing parasmai in such a use
distinguishes the extended reading only without an explicit cue. -/
-- coverage: 1.3.77 | identify | With overtly signalled benefit, observing parasmai alone no longer identifies the extended interpretation.
-- coverage: 1.3.82 | identify | Exact distinguishing observations for the two interpretations at fixed agreement and mood.
-- connects: Panini.Batch.B012 | Panini.Grammar.Personal | identify | The inventory difference gives an asymmetric test on one realized suffix for every laṭ and loṭ slot.
theorem identify (u : Use) (x : Scene) (m : Mood) (t : String) (a : Agreement)
    (ha : controller x.agent x.associate = some a) :
    (compatible u x m t = [.narrow] ↔ u = .vah .pari ∧ x.role = .agent ∧
      x.recipient = x.agent.id ∧ t = suffix m a .atmane) ∧
    (compatible u x m t = [.carryVah] ↔ u = .vah .pari ∧ x.role = .agent ∧
      x.recipient = x.agent.id ∧ x.mark ∉ x.words ∧ t = suffix m a .parasmai) := by
  rw [(singleton_test u x m t).1, (singleton_test u x m t).2]
  by_cases hu : u = .vah .pari
  · subst u
    have hn : policy .narrow (.vah .pari) = .fruitDependent := rfl
    have hc : policy .carryVah (.vah .pari) = .residual := rfl
    by_cases h : x.role = .agent
    · have sep := series_separated m a
      by_cases b : x.recipient = x.agent.id <;> by_cases w : x.mark ∈ x.words <;>
        by_cases ht : t = suffix m a .atmane <;>
        simp [endings, h, ha, hn, hc, Scene.fruit, b, w, render,
          B012.realize, B012.byFruit, from12, ht, sep]
    · simp [endings, h]
  · simp [same_elsewhere u hu, hu]

/-! The speaker addresses one agent. The pre-existing cues concern an
incidental benefit and two other actions, one with a different beneficiary. -/

private def addressed : Scene :=
  { agent := ⟨4, 1⟩, event := 8, recipient := 4,
    words := [.incidental 8 4, .principal 7 4, .principal 9 5],
    associate := some ⟨.yusmad, 4, .understood⟩ }

private def explicitSelf : Scene :=
  { addressed with words := addressed.mark :: addressed.words }

theorem evidence_contrast :
    compatible (.vah .pari) addressed .lat "se" = [.narrow] ∧
    compatible (.vah .pari) addressed .lat "si" = [.carryVah] ∧
    compatible (.vah .pari) explicitSelf .lat "si" = [.narrow, .carryVah] ∧
    compatible (.vah .pari) explicitSelf .lat "se" = [.narrow] ∧
    compatible (.vah .pari) explicitSelf .lat "sva" = [] ∧
    compatible (.vah .pari) explicitSelf .lot "sva" = [.narrow] := by decide

theorem lexical_controls :
    endings .narrow (.yam .sam .ordinary) explicitSelf .lat = ["si", "se"] ∧
    endings .narrow (.yam .sam .grantha) explicitSelf .lat = ["si"] ∧
    endings .narrow (.kr .bare .rebuke) explicitSelf .lat = ["se"] ∧
    endings .narrow (.kr .anu .rebuke) explicitSelf .lat = ["si"] ∧
    endings .narrow (.kr .anu .rebuke)
      {explicitSelf with role := .karmaKartari} .lat = [] ∧
    endings .narrow (.ram .upa .intransitive) addressed .lot = ["hi", "sva"] ∧
    endings .narrow (.ram .pari .intransitive) addressed .lot = ["hi"] := by decide

end Panini.Derivation.VoiceAlternatives
