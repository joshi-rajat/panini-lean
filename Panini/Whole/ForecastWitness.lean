import Panini.Derivation.FutureSpeech
import Panini.Certified.Mood
import Panini.Whole.Pass

/-!
# When can an ability judgment retain the forecast of cooking?

An ordinary, unprefixed, transitive pac in the third singular, with its
pada already licensed. Take the plain prospective reading of FutureSpeech
as a candidate, before applying 3.3.154–155. The initial spelling records
the ordinary alternative for comparison before final selection.
No separate beneficiary, counterfactual, lamentation, temporal transfer,
habit, other particle or other modal construction. Times and the final
tick of today have the B049 half-muhūrta convention. Bare words at pause,
without accent. Only the complement is realized.

Checked against the sources of FutureSpeech:
* https://sanskrit.uohyd.ac.in/scl/dhaatupaatha/files/mA646.html
  ḍupacaṣ, pāke, first parenthesis. Attested paradigm cells include
  paktā in both series, pakṣyati / pakṣyate and pacet / paceta.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.15.htm
  Kāśikā after the two śvas examples, adya śvo vā bhaviṣyati.
  The mixed forecast escapes luṭ. Agreement with FutureSpeech.alternatives
  is restricted to this plain future contrast.
* https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/तृतीयः_पादः
  Kāśikā 3.3.154, the two questions after the droṇapāka example, and
  3.3.155, first pair and the final ayadīti kim. Attested for bhuj:
  sambhāvayāmi bhuñjīta bhavān, sambhāvayāmi bhokṣyate bhavān,
  and with yad, sambhāvayāmi yad bhuñjīta bhavān (words separated).

Here we predict the *combinations* for pac. With implicit sufficiency
and a linked assessment verb, a mixed forecast permits paceta and
pakṣyate, a wholly later one paceta and paktā. Linking yad to this
very event removes the temporal alternative. Unlike WishMood.simpleOrAble
on bhuj, the regular candidate is recovered from a separate time analysis.
NearTime's objections and BenefitWitness's voice environments are excluded.
-/

namespace Panini.Whole.ForecastWitness
open Panini.Batch Panini.Certified Panini.Derivation
open B049 (Forecast Pada Lakara)

inductive Particle where
  | alam | yad
  deriving DecidableEq

def Particle.word : Particle → Mood.Word
  | .alam => .alam
  | .yad => .yad

/-- The alternatives are confidence in sufficient ability and mere
probability. The governor, if given, is lexically analysed. An unrelated
governor or a particle attached to another event cannot relax the rule. -/
structure Scene where
  event : Nat
  sufficient : Bool
  governor : Option Mood.Governor := none
  particles : List (Nat × Particle) := []

structure Input where
  time : Forecast
  today : Nat
  pada : Pada
  scene : Scene

inductive Basis where
  | simple | periphrastic
  deriving DecidableEq

def Basis.lakara : Basis → Lakara
  | .simple => .lrt
  | .periphrastic => .lut

def Basis.tense : Basis → Mood.Tense
  | .simple => .lrt
  | .periphrastic => .lut

structure Seed where
  scene : Scene
  pada : Pada
  basis : Basis

def Prospective (x : Input) := ∀ d ∈ B049.delays x.time, 0 < d

def Window (x : Input) : Basis → Prop
  | .simple => ∃ d ∈ B049.delays x.time, d ≤ x.today
  | .periphrastic => ∀ d ∈ B049.delays x.time, x.today < d

def Implicit (c : Scene) := c.sufficient = true ∧ (c.event, .alam) ∉ c.particles

def Relaxed (c : Scene) :=
  (∃ g, c.governor = some g ∧ g.base = .assessmentVerb ∧ g.content = c.event) ∧
    (c.event, .yad) ∉ c.particles

def seed (x : Input) (b : Basis) : Seed := ⟨x.scene, x.pada, b⟩

def Original (x : Input) (w : String) (s : Seed) :=
  Prospective x ∧ ∃ b, Window x b ∧ w = FutureSpeech.hear x.pada b.lakara ∧ s = seed x b

/-- Only the two prospective cells of this pada can enter the modal pass.
In particular hearing paktā never supplies a new pada. -/
def identify (p : Pada) (w : String) : Option Basis :=
  if w = "paktā" then some .periphrastic
  else if w = FutureSpeech.hear p .lrt then some .simple else none

def inspect (x : Input) : List (String × Seed) :=
  (FutureSpeech.finite x.time x.today .plain x.pada).filterMap fun w =>
    (identify x.pada w).map fun b => (w, seed x b)

def regular (x : Input) : Basis :=
  if B049.beyond x.time x.today then .periphrastic else .simple

theorem window_iff (x : Input) (b : Basis) : Window x b ↔ b = regular x := by
  have early : (∃ d ∈ B049.delays x.time, d ≤ x.today) ↔
      ¬ B049.beyond x.time x.today = true := by simp [B049.beyond_iff]
  cases b <;> cases h : B049.beyond x.time x.today <;>
    simp [Window, early, regular, ← B049.beyond_iff, h]

theorem inspect_eq (x : Input) :
    inspect x = if B049.beyond x.time 0 then
      [(FutureSpeech.hear x.pada (regular x).lakara, seed x (regular x))] else [] := by
  rw [inspect, FutureSpeech.alternatives]
  cases hp : x.pada <;> cases hf : B049.beyond x.time 0 <;>
    cases ht : B049.beyond x.time x.today <;>
    simp [FutureSpeech.forces, FutureSpeech.conditionOfOrder, FutureSpeech.permits,
      B049.regular, regular, ht, identify, Basis.lakara, FutureSpeech.hear]

theorem inspect_iff (x : Input) (w : String) (s : Seed) :
    (w,s) ∈ inspect x ↔ Original x w s := by
  simp [inspect_eq, List.mem_ite_nil_right, Original, window_iff,
    Prospective, ← B049.beyond_iff]

def first : Pass Input String Seed where
  accepts := Prospective
  allows := Original
  run := inspect
  checked := inspect_iff
  progress := by
    intro x
    constructor
    · intro h
      exact ⟨_, _, h, regular x, (window_iff ..).mpr rfl, rfl, rfl⟩
    · rintro ⟨_, _, h, _⟩
      exact h

def query (s : Seed) (a : Mood.Affix) : Mood.Query :=
  { proposed := a, event := s.scene.event, governor := s.scene.governor,
    time := .future, ordinary := [s.basis.tense],
    sense := if s.scene.sufficient then .confidenceInAbility else .mereProbability,
    units := (s.scene.particles.filter (fun e => e.1 == s.scene.event)).map
      fun e => [e.2.word] }

private theorem occurs_iff (s : Seed) (a : Mood.Affix) (p : Particle) :
    Mood.Occurs (query s a) p.word ↔ (s.scene.event,p) ∈ s.scene.particles := by
  simp only [Mood.Occurs, query, List.mem_map, List.mem_filter, Prod.exists,
    beq_iff_eq, List.mem_singleton]
  constructor
  · rintro ⟨_, ⟨_,q,⟨h,rfl⟩,rfl⟩,he⟩
    have e : p = q := by cases p <;> cases q <;> simp_all [Particle.word]
    exact e.symm ▸ h
  · intro h
    exact ⟨[p.word], ⟨_,p,⟨h,rfl⟩,rfl⟩,by simp⟩

def demand (s : Seed) : Bool :=
  Mood.run .late Mood.confidence (Mood.single .ling) (query s .ling)

def restore (s : Seed) (b : Basis) : Bool :=
  Mood.run .late Mood.expressAssessment Mood.optionalLing (query s (.tense b.tense))

theorem demand_iff (s : Seed) : demand s = true ↔ Implicit s.scene := by
  have ha := occurs_iff s .ling .alam
  rw [demand, Mood.exactConfidence.iff_spec]
  simp only [Mood.Confidence, ← Particle.word.eq_1, ha]
  simp [Mood.Verb, Mood.Late, Mood.Interrupted, query, Implicit]

theorem restore_iff (s : Seed) (b : Basis) :
    restore s b = true ↔ Implicit s.scene ∧ Relaxed s.scene ∧ b = s.basis := by
  have ha := occurs_iff s (.tense b.tense) .alam
  have hy := occurs_iff s (.tense b.tense) .yad
  have eq : b.tense = s.basis.tense ↔ b = s.basis := by
    cases b <;> cases s.basis <;> decide
  rw [restore, Mood.exactAssessment.iff_spec]
  simp only [Mood.ExpressAssessment, ← Particle.word.eq_1, ← Particle.word.eq_2, ha, hy]
  simp [Mood.Verb, Mood.Governs, Mood.Late, Mood.Interrupted, Mood.Temporal,
    query, Implicit, Relaxed, eq, and_assoc]

/-- The special rule can only restore a tense from the original forecast.
Its failure leaves the general optative in force. -/
def menu (s : Seed) : List Lakara :=
  if demand s then
    .ling :: ([Basis.simple, .periphrastic].filter (restore s)).map Basis.lakara
  else [s.basis.lakara]

theorem menu_eq (s : Seed) :
    menu s = if demand s then
      .ling :: (if restore s s.basis then [s.basis.lakara] else [])
    else [s.basis.lakara] := by
  cases h : s.basis
  · have hn : restore s .periphrastic ≠ true := by simp [restore_iff, h]
    cases hr : restore s .simple <;> simp [menu, h, hn, hr]
  · have hn : restore s .simple ≠ true := by simp [restore_iff, h]
    cases hr : restore s .periphrastic <;> simp [menu, h, hn, hr]

def Licensed (s : Seed) (k : Lakara) :=
  (Implicit s.scene ∧ k = .ling) ∨
  ((¬ Implicit s.scene ∨ Relaxed s.scene) ∧ k = s.basis.lakara)

theorem menu_iff (s : Seed) (k : Lakara) : k ∈ menu s ↔ Licensed s k := by
  rw [menu_eq]
  by_cases h : Implicit s.scene <;>
    simp [Licensed, demand_iff, restore_iff, h, List.mem_ite_nil_right]

def realize (s : Seed) : List (Lakara × String) :=
  (menu s).flatMap fun k => (FutureSpeech.say s.pada k).map (k, ·)

def Spoken (s : Seed) (k : Lakara) (w : String) :=
  Licensed s k ∧ w = FutureSpeech.hear s.pada k

theorem realize_iff (s : Seed) (k : Lakara) (w : String) :
    (k,w) ∈ realize s ↔ Spoken s k w := by
  simp [realize, List.mem_flatMap, FutureSpeech.paradigm, menu_iff, Spoken]
  constructor
  · rintro ⟨_, h, rfl, rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨k,h,rfl,rfl⟩

def second : Pass Seed Lakara String where
  accepts := fun _ => True
  allows := Spoken
  run := realize
  checked := realize_iff
  progress := by
    intro s
    refine iff_of_true trivial ?_
    by_cases h : Implicit s.scene
    · exact ⟨.ling, _, Or.inl ⟨h,rfl⟩, rfl⟩
    · exact ⟨s.basis.lakara, _, Or.inr ⟨Or.inl h,rfl⟩, rfl⟩

theorem feeds : first.Feeds second := fun _ _ _ _ => trivial

def grammar := first.chain second feeds

theorem trace_iff (x : Input) (w : String) (s : Seed) (k : Lakara) (u : String) :
    ((w,s,k),u) ∈ grammar.run x ↔ Original x w s ∧ Spoken s k u :=
  grammar.checked x _ u

theorem continues (x : Input) (w : String) (s : Seed) (h : (w,s) ∈ inspect x) :
    ∃ k u, ((w,s,k),u) ∈ grammar.run x :=
  first.continues second feeds h

theorem progress (x : Input) : Prospective x ↔ grammar.run x ≠ [] :=
  grammar.productive x

-- connects: Panini.Derivation.FutureSpeech | Panini.Certified.Mood | complete | Supply only the actual plain future to the optional assessment rule, leaving liṅ alone when implicit sufficiency has no relaxation.
theorem complete (x : Input) (u : String) :
    u ∈ grammar.outputs x ↔ Prospective x ∧
      ((Implicit x.scene ∧ u = FutureSpeech.hear x.pada .ling) ∨
       ((¬ Implicit x.scene ∨ Relaxed x.scene) ∧
          ∃ b, Window x b ∧ u = FutureSpeech.hear x.pada b.lakara)) := by
  rw [Pass.realizes]
  change (∃ p : String × Seed × Lakara, Original x p.1 p.2.1 ∧ Spoken p.2.1 p.2.2 u) ↔ _
  simp only [Prod.exists, Original, Spoken, Licensed, seed, window_iff]
  constructor
  · rintro ⟨_, _, k, ⟨h, b, rfl, rfl, rfl⟩, (⟨hi,rfl⟩ | ⟨hr,rfl⟩), hu⟩
    · exact ⟨h, Or.inl ⟨hi,hu⟩⟩
    · exact ⟨h, Or.inr ⟨hr,_,rfl,hu⟩⟩
  · rintro ⟨h, ⟨hi,hu⟩ | ⟨hr,b,rfl,hu⟩⟩
    · exact ⟨_, _, .ling, ⟨h, _, rfl, rfl, rfl⟩, Or.inl ⟨hi,rfl⟩, hu⟩
    · exact ⟨_, _, _, ⟨h, _, rfl, rfl, rfl⟩, Or.inr ⟨hr,rfl⟩, hu⟩

/-- Two alternatives diagnose both a linked, unblocked assessment and
the original day condition, even when the latter cannot be heard in liṅ. -/
theorem pair_iff (x : Input) (b : Basis) :
    (FutureSpeech.hear x.pada .ling ∈ grammar.outputs x ∧
      FutureSpeech.hear x.pada b.lakara ∈ grammar.outputs x) ↔
      Prospective x ∧ Implicit x.scene ∧ Relaxed x.scene ∧ Window x b := by
  have diff (d : Basis) : d.lakara ≠ .ling := by cases d <;> decide
  have inj (d : Basis) : b.lakara = d.lakara ↔ b = d := by
    cases d <;> cases b <;> decide
  by_cases h : Implicit x.scene <;>
    simp [complete, FutureSpeech.homophones, diff, fun d => (diff d).symm,
      inj, h, and_assoc]

/-- A fixed sequence of finite traversals. One prior candidate, at most
two surviving hearings and no search fuel. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  have small (s : Seed) : (realize s).length ≤ 2 := by
    rw [realize, menu_eq]
    cases demand s <;> cases restore s s.basis <;> simp [FutureSpeech.paradigm]
  change ((inspect x).flatMap fun r => (realize r.2).map fun z =>
    ((r.1,r.2,z.1),z.2)).length ≤ 2
  rw [inspect_eq]
  split <;> simp [small]

private def mixed : Input :=
  { time := ⟨6,[4]⟩, today := 4, pada := .atmane,
    scene := { event := 7, sufficient := true, governor := some ⟨.assessmentVerb,2,7,none⟩ } }

theorem witness :
    grammar.outputs mixed = ["paceta","pakṣyate"] ∧
    grammar.outputs {mixed with time := ⟨6,[5]⟩} = ["paceta","paktā"] ∧
    grammar.outputs {mixed with pada := .parasmai} = ["pacet","pakṣyati"] := by decide

theorem controls :
    grammar.outputs {mixed with scene.particles := [(7,.yad)]} = ["paceta"] ∧
    grammar.outputs {mixed with scene.particles := [(8,.yad)]} = ["paceta","pakṣyate"] ∧
    grammar.outputs {mixed with scene.governor := some ⟨.assessmentVerb,2,8,none⟩} =
      ["paceta"] ∧
    grammar.outputs {mixed with scene.particles := [(7,.alam)]} = ["pakṣyate"] ∧
    grammar.outputs {mixed with scene.sufficient := false} = ["pakṣyate"] ∧
    grammar.outputs {mixed with time := ⟨6,[0]⟩} = [] := by decide

end Panini.Whole.ForecastWitness
