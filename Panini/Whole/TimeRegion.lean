import Panini.Certified.RegionalDerivation
import Panini.Whole.Pass

/-!
# Śaiṣika choices, followed by the substitutions they actually trigger

Scope: 4.3.1–3 and 4.3.11–24. One analyzed first source, with the
dependency, supporting case, meaning, register and time classification
of OriginSense. Normalized lexemes, homonyms, person count, the named
rains in the plural, and coherent time/indeclinable analysis are supplied
upstream. We separate non-temporal personal pronouns from temporal
sources. A time reading of either personal pronoun is outside both
branches. The spatial rules 4.3.4–10 are outside this fragment.

Kāśikā, Puṣpā text, ad 4.3.1–3, 11–24, 39:
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
We take the single-referent reading at 3. The exceptions at 12–13
override seasonal aṇ even though numbered earlier. At 15 all four marked
alternatives are available, including the two also possible under 23.
At 22 t-loss belongs to only one of the two aṇ branches. At 24 the
later locative aluk is a separate step.

Results are marked attachments with source occurrence, edited stem and
augment, or retention of the whole phrase. They precede sense-specific
overrides from 4.3.25 onward, accent, further substitutions and inflection.
In particular, cha retains the input at *this* step. The semantic tests
for those later headings are reused to determine eligibility, not their
later affix overrides.
-/

namespace Panini.Whole.TimeRegion

open Panini.Certified.OriginSense
open Panini.Certified.RegionalDerivation (Reference pronouns pronounSpec
  exactPronouns change several alone Replaces exactSeveral exactSingle)

structure Request where
  frame : Frame
  persons : Reference := .many

structure Packet where
  request : Request
  proposed : Action

/-! Precedence is over whole sets of proposals. A failed test for one
particular output cannot reinstate a displaced default. -/

def prefer (first rest : List Action) : List Action :=
  if first.isEmpty then rest else first

def Priority (higher lower : Action → Prop) (a : Action) : Prop :=
  higher a ∨ (¬ ∃ b, higher b) ∧ lower a

def Enumerates (xs : List Action) (P : Action → Prop) : Prop :=
  ∀ a, a ∈ xs ↔ P a

theorem prefer_exact {xs ys : List Action} {P Q : Action → Prop}
    (h : Enumerates xs P) (k : Enumerates ys Q) :
    Enumerates (prefer xs ys) (Priority P Q) := by
  intro a
  unfold Enumerates at h k
  simp only [Priority, ← h, ← k]
  cases xs with
  | nil => simp [prefer]
  | cons b bs =>
    have e : ∃ c, c ∈ b :: bs := ⟨b, by simp⟩
    rw [iff_true_intro e]
    simp [prefer]

theorem prefer_progress {xs ys : List Action} (h : ys ≠ []) : prefer xs ys ≠ [] := by
  cases xs <;> simp [prefer, h]

/-- A finite search envelope need only contain every independently
licensed action. The test decides which candidates survive. -/
private theorem filtered (xs : List Action) (test : Action → Bool) (P : Action → Prop)
    (agree : ∀ a, test a = true ↔ P a) (cover : ∀ a, P a → a ∈ xs) :
    Enumerates (xs.filter test) P := by
  intro a
  rw [List.mem_filter, agree]
  exact ⟨And.right, fun h => ⟨cover a h,h⟩⟩

def ordinary (f : Frame) : List Action :=
  [.defer f.order, plain f .«ṭhañ»].filter fun a => timeDefault ⟨f,a⟩

def seasonal (f : Frame) : List Action :=
  [.defer f.order, plain f .«aṇ»].filter fun a => seasonalDefault ⟨f,a⟩

def personal (f : Frame) : List Action :=
  [.defer f.order, plain f .«khañ», plain f .cha, plain f .«aṇ»].filter
    fun a => pronouns ⟨f,a⟩

theorem ordinary_exact (f : Frame) :
    Enumerates (ordinary f) (fun a => timeReading ⟨f,a⟩) := by
  apply filtered _ _ _ (fun _ => exactTime.iff_spec _)
  intro a h
  simpa [Offer, Retain] using h.2

theorem seasonal_exact (f : Frame) :
    Enumerates (seasonal f) (fun a => starOrSeason ⟨f,a⟩) := by
  apply filtered _ _ _ (fun _ => exactSeason.iff_spec _)
  intro a h
  simpa [Offer, Retain] using h.2.2

theorem personal_exact (f : Frame) :
    Enumerates (personal f) (fun a => pronounSpec ⟨f,a⟩) := by
  apply filtered _ _ _ (fun _ => exactPronouns.iff_spec _)
  intro a h
  simpa [Retain] using h.2.2

/-- The stipulated base is computed once from the source. Extracting
the result from the proposed output would reverse the dependency. -/
def adverbPool (f : Frame) : List Action :=
  match stipulated f with
  | none => []
  | some b => .defer f.order :: tana {f with stem := b}

def adverbial (f : Frame) : List Action :=
  (adverbPool f).filter fun a => adverb ⟨f,a⟩

theorem adverbial_exact (f : Frame) :
    Enumerates (adverbial f) (fun a => adverbReading ⟨f,a⟩) := by
  apply filtered _ _ _ (fun _ => exactAdverb.iff_spec _)
  rintro a ⟨_,b,s,h⟩
  have e := (shape_iff f b).mpr s
  simpa [adverbPool, e, tana, augmented, Retain, TanaChoice] using h

/-- Reserve the ṭhañ branch for 21. Only the two aṇ actions are
taken from 22, with the original and the edited stem distinguished. -/
def winterAn (q : Ask) : Bool :=
  winter q && (q.answer == plain q.input .«aṇ» ||
    q.answer == .attach q.input.source "hemana" [] .«aṇ»)

def WinterAn (q : Ask) : Prop :=
  TimeSource q.input ∧ q.input.stem = "hemanta" ∧
    (q.answer = plain q.input .«aṇ» ∨
      q.answer = .attach q.input.source "hemana" [] .«aṇ»)

theorem winterAn_iff (q : Ask) : winterAn q = true ↔ WinterAn q := by
  simp only [winterAn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    exactWinter.iff_spec, winterReading, WinterAn]
  constructor
  · exact fun ⟨⟨h,s,_⟩,a⟩ => ⟨h,s,a⟩
  · rintro ⟨h,s,a⟩
    refine ⟨⟨h,s,?_⟩,a⟩
    exact a.imp (fun e => Or.inr (Or.inr e)) id

def narrower (q : Ask) : Bool :=
  autumn false q || autumn true q || night q || tomorrow q || rainSeason q ||
  rains .ordinary q || rains .vedic q || coldMark false q || coldMark true q ||
  winterAn q || dayParts q

def Narrow (q : Ask) : Prop :=
  ritual q ∨ heat q ∨ nightReading q ∨ tomorrowReading q ∨ rainsReading q ∨
  ordinaryRains q ∨ vedicRains q ∨ vedicSpring q ∨ winterIka q ∨
  WinterAn q ∨ dayReading q

theorem narrower_iff (q : Ask) : narrower q = true ↔ Narrow q := by
  simp only [narrower, Bool.or_eq_true, exactAutumnRite.iff_spec,
    exactAutumnHeat.iff_spec, exactNight.iff_spec, exactTomorrow.iff_spec,
    exactRain.iff_spec, exactOrdinaryRains.iff_spec, exactVedicRains.iff_spec,
    exactSpring.iff_spec, exactWinterIka.iff_spec, winterAn_iff,
    exactDayParts.iff_spec, Narrow, or_assoc]

def narrowPool (f : Frame) : List Action :=
  [.defer f.order, plain f .«ṭhañ», plain f .«aṇ», plain f .«eṇya», plain f .«ṭhak»,
    .attach f.source "hemana" [] .«aṇ», augmented f .«ṭhañ», plain f .tyap,
    augmented f .«ṭyu», augmented f .«ṭyul»]

def narrow (f : Frame) : List Action :=
  (narrowPool f).filter fun a => narrower ⟨f,a⟩

theorem narrow_exact (f : Frame) :
    Enumerates (narrow f) (fun a => Narrow ⟨f,a⟩) := by
  apply filtered _ _ _ (fun _ => narrower_iff _)
  intro a h
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  · rcases h.2.2.2 with e|e
    all_goals simp [narrowPool, show a = _ from e]
  · rcases h.2.2.2 with e|e|e
    all_goals simp [narrowPool, show a = _ from e]
  · rcases h.2.2 with e|e|e
    all_goals simp [narrowPool, show a = _ from e]
  · rcases h.2.2 with e|e|e|e|e
    all_goals simp [narrowPool, augmented, show a = _ from e]
  · rcases h.2.2 with e|e
    all_goals simp [narrowPool, show a = _ from e]
  · rcases h.2.2.2 with e|e
    all_goals simp [narrowPool, show a = _ from e]
  · rcases h.2.2.2 with e|e
    all_goals simp [narrowPool, show a = _ from e]
  · rcases h.2.2.2 with e|e
    all_goals simp [narrowPool, show a = _ from e]
  · rcases h.2.2 with e|e
    all_goals simp [narrowPool, show a = _ from e]
  · rcases h.2.2 with e|e
    all_goals simp [narrowPool, show a = _ from e]
  · rcases h.2.2 with (e|e)|(e|e)
    all_goals simp [narrowPool, augmented, show a = _ from e]

/-- The first applicable *family* supplies every alternative. In
particular a form rejected by 12 cannot fall through to 16 or 11. -/
def calendar (f : Frame) : List Action :=
  prefer (narrow f) (prefer (adverbial f) (prefer (seasonal f) (ordinary f)))

def Calendar (f : Frame) : Action → Prop :=
  Priority (fun a => Narrow ⟨f,a⟩)
    (Priority (fun a => adverbReading ⟨f,a⟩)
      (Priority (fun a => starOrSeason ⟨f,a⟩) (fun a => timeReading ⟨f,a⟩)))

theorem calendar_exact (f : Frame) : Enumerates (calendar f) (Calendar f) :=
  prefer_exact (narrow_exact f) (prefer_exact (adverbial_exact f)
    (prefer_exact (seasonal_exact f) (ordinary_exact f)))

def Personal (f : Frame) := f.stem = "yuṣmad" ∨ f.stem = "asmad"

def Domain (f : Frame) : Prop :=
  Residual f ∧ ((Temporal f ∧ ¬ Personal f) ∨ (¬ Temporal f ∧ Personal f))

def enabled (f : Frame) : Bool :=
  active f && (temporal f != ["yuṣmad","asmad"].contains f.stem)

theorem enabled_iff (f : Frame) : enabled f = true ↔ Domain f := by
  have pr : ["yuṣmad","asmad"].contains f.stem = true ↔ Personal f := by
    simp [Personal]
  simp only [enabled, Bool.and_eq_true, active_iff, Domain, ← temporal_iff, ← pr]
  cases temporal f <;> cases ["yuṣmad","asmad"].contains f.stem <;> simp

def proposals (f : Frame) : List Action :=
  if enabled f then (if temporal f then calendar f else personal f) else []

def Proposed (f : Frame) (a : Action) : Prop :=
  Domain f ∧ ((Temporal f ∧ Calendar f a) ∨ (¬ Temporal f ∧ pronounSpec ⟨f,a⟩))

theorem proposals_exact (f : Frame) : Enumerates (proposals f) (Proposed f) := by
  intro a
  by_cases h : enabled f = true
  · by_cases t : temporal f = true <;>
      simp [proposals, Proposed, ← enabled_iff, ← temporal_iff, h, t,
        calendar_exact f a, personal_exact f a]
  · simp [proposals, Proposed, ← enabled_iff, h]

theorem proposals_progress (f : Frame) (h : Domain f) : proposals f ≠ [] := by
  rw [proposals, if_pos ((enabled_iff f).mpr h)]
  rcases h.2 with ⟨t,_⟩ | ⟨t,n⟩
  · rw [if_pos ((temporal_iff f).mpr t)]
    apply prefer_progress
    apply prefer_progress
    apply prefer_progress
    have e := (ordinary_exact f (.defer f.order)).mpr ⟨⟨h.1,t⟩,.inl rfl⟩
    exact List.ne_nil_of_mem e
  · rw [if_neg (mt (temporal_iff f).mp t)]
    have e := (personal_exact f (.defer f.order)).mpr ⟨h.1,n,.inl rfl⟩
    exact List.ne_nil_of_mem e

def select : Pass Request Action Packet where
  accepts x := Domain x.frame
  allows x a p := Proposed x.frame a ∧ p = ⟨x,a⟩
  run x := (proposals x.frame).map fun a => (a,⟨x,a⟩)
  checked := by
    intro x a p
    rw [List.mem_map]
    constructor
    · rintro ⟨b,h,e⟩
      have m := Prod.mk.inj e
      exact ⟨(proposals_exact x.frame a).mp (m.1 ▸ h),m.1 ▸ m.2.symm⟩
    · rintro ⟨h,rfl⟩
      exact ⟨a,(proposals_exact x.frame a).mpr h,rfl⟩
  progress := by
    intro x
    constructor
    · intro h
      obtain ⟨a,e⟩ := List.exists_mem_of_ne_nil _ (proposals_progress x.frame h)
      exact ⟨a,⟨x,a⟩,(proposals_exact x.frame a).mp e,rfl⟩
    · rintro ⟨_,_,p,_⟩
      exact p.1

/-! Only an accepted offer for the original source with the original
mark can trigger an edit. The new stem is searched for separately from
the first step, which knows nothing about the number of referents. -/

def turns (p : Packet) (m : Mark) (b : String) : Bool :=
  let q := Panini.Certified.RegionalDerivation.Change.mk
    p.request.frame p.request.persons m b
  change true q || change false q

def Substitution (p : Packet) (m : Mark) (b : String) : Prop :=
  let q := Panini.Certified.RegionalDerivation.Change.mk
    p.request.frame p.request.persons m b
  alone q ∨ several q

theorem turns_iff (p : Packet) (m : Mark) (b : String) :
    turns p m b = true ↔ Substitution p m b := by
  simp only [turns, Substitution, Bool.or_eq_true, exactSingle.iff_spec,
    exactSeveral.iff_spec]

def triggers : List Mark := [.«khañ»,.«aṇ»]
def replacements : List String := ["tavaka","mamaka","yuṣmāka","asmāka"]

theorem envelope {p : Packet} {m : Mark} {b : String} (h : Substitution p m b) :
    m ∈ triggers ∧ b ∈ replacements := by
  rcases h with ⟨_,_,m',hb⟩ | ⟨_,_,m',hb⟩
  all_goals
    constructor
    · simpa [triggers] using m'
    · rcases hb with ⟨_,e⟩ | ⟨_,e⟩ <;> simp [replacements, show b = _ from e]

def edits (p : Packet) : List Action :=
  (triggers.filter fun m => p.proposed == plain p.request.frame m).flatMap fun m =>
    (replacements.filter (turns p m)).map fun b => .attach p.request.frame.source b [] m

def Edited (p : Packet) (a : Action) : Prop :=
  ∃ m b, p.proposed = plain p.request.frame m ∧ Substitution p m b ∧
    a = .attach p.request.frame.source b [] m

theorem edits_exact (p : Packet) : Enumerates (edits p) (Edited p) := by
  intro a
  simp only [edits, List.mem_flatMap, List.mem_filter, List.mem_map,
    beq_iff_eq, turns_iff, Edited]
  constructor
  · rintro ⟨m,⟨_,hm⟩,b,⟨_,hb⟩,e⟩
    exact ⟨m,b,hm,hb,e.symm⟩
  · rintro ⟨m,b,hm,hb,e⟩
    obtain ⟨t,r⟩ := envelope hb
    exact ⟨m,⟨t,hm⟩,b,⟨r,hb⟩,e.symm⟩

def resolve (p : Packet) : List Action := prefer (edits p) [p.proposed]

def Resolved (p : Packet) : Action → Prop := Priority (Edited p) (· = p.proposed)

theorem resolve_exact (p : Packet) : Enumerates (resolve p) (Resolved p) :=
  prefer_exact (edits_exact p) (by intro a; simp)

def realize : Pass Packet Unit Action where
  accepts _ := True
  allows p _ a := Resolved p a
  run p := (resolve p).map fun a => ((),a)
  checked := by
    rintro p ⟨⟩ a
    simp [resolve_exact p a]
  progress := by
    intro p
    have ne : resolve p ≠ [] := prefer_progress (by simp)
    obtain ⟨a,e⟩ := List.exists_mem_of_ne_nil _ ne
    exact iff_of_true trivial ⟨(),a,(resolve_exact p a).mp e⟩

theorem feeds : select.Feeds realize := fun _ _ _ _ => trivial

def grammar := select.chain realize feeds

/-- A complete derivation must exhibit the actual proposal and may
leave it intact precisely when there is no triggered replacement. -/
def Derives (x : Request) (a : Action) : Prop :=
  ∃ first, Proposed x.frame first ∧ Resolved ⟨x,first⟩ a

-- connects: Panini.Certified.RegionalDerivation | Panini.Certified.OriginSense | complete | Select a winning family on the shared residual frame, then realize replacements only for the offered affix and the original reference.
theorem complete (x : Request) (a : Action) :
    a ∈ grammar.outputs x ↔ Derives x a := by
  rw [Pass.realizes]
  change (∃ path : Action × Packet × Unit,
    (Proposed x.frame path.1 ∧ path.2.1 = ⟨x,path.1⟩) ∧
      Resolved path.2.1 a) ↔ _
  constructor
  · rintro ⟨⟨first,p,_⟩,⟨h,e⟩,r⟩
    change p = ⟨x,first⟩ at e
    subst p
    exact ⟨first,h,r⟩
  · rintro ⟨first,h,r⟩
    exact ⟨⟨first,⟨x,first⟩,()⟩,⟨h,rfl⟩,r⟩

theorem productive (x : Request) : grammar.outputs x ≠ [] ↔ Domain x.frame := by
  change (grammar.run x).map Prod.snd ≠ [] ↔ grammar.accepts x
  rw [grammar.productive]
  simp

/-! Consequences without intermediate packets or proposal witnesses. -/

/-- In the prāyabhava heading neither mere frequency nor universality
licenses even the retention alternative in this construction. -/
theorem frequency (x : Request) (n : Frequency) (h : x.frame.relation = .occurs n) :
    grammar.outputs x ≠ [] ↔
      Supported x.frame ∧ x.frame.role = .loc ∧ n = .nearlyAll ∧
      ((Temporal x.frame ∧ ¬ Personal x.frame) ∨
        (¬ Temporal x.frame ∧ Personal x.frame)) := by
  rw [productive, Domain, ← active_iff, active, Option.isSome_iff_exists]
  simp only [dispatched, h]
  cases n <;> simp [classify, environment, and_assoc]

theorem temporal_result (x : Request) (t : Temporal x.frame) (a : Action) :
    a ∈ grammar.outputs x ↔
      Residual x.frame ∧ ¬ Personal x.frame ∧ Calendar x.frame a := by
  rw [complete]
  constructor
  · rintro ⟨first,⟨dom,c⟩,edit | ⟨_,rfl⟩⟩
    · have n : ¬ Personal x.frame := by simpa [Domain,t,dom.1] using dom
      obtain ⟨m,b,_,s,_⟩ := edit
      rcases s with ⟨_,_,_,d⟩ | ⟨_,_,_,d⟩ <;>
        exact (n (d.imp And.left And.left)).elim
    · simpa [Domain,t,and_assoc] using And.intro dom c
  · rintro ⟨r,n,c⟩
    refine ⟨a,⟨⟨r,.inl ⟨t,n⟩⟩,.inl ⟨t,c⟩⟩,.inr ⟨?_,rfl⟩⟩
    rintro ⟨_,m,b,_,s,_⟩
    rcases s with ⟨_,_,_,d⟩ | ⟨_,_,_,d⟩ <;> exact n (d.imp And.left And.left)

/-- A single specific license on this frame suppresses *all* lower
families, leaving exactly its own tier, including genuine alternatives. -/
theorem specific_wins (x : Request) (n : ¬ Personal x.frame)
    (w a : Action) (e : Narrow ⟨x.frame,w⟩) :
    a ∈ grammar.outputs x ↔ Narrow ⟨x.frame,a⟩ := by
  have h : TimeSource x.frame := by
    rcases e with e|e|e|e|e|e|e|e|e|e|e <;> exact e.1
  rw [temporal_result x h.2, Calendar, Priority]
  have yes : ∃ b, Narrow ⟨x.frame,b⟩ := ⟨w,e⟩
  rw [iff_true_intro yes]
  simp [h.1,n]

def ByReference (x : Request) (b : String) : Prop :=
  (x.persons = .one ∧
    ((x.frame.stem = "yuṣmad" ∧ b = "tavaka") ∨
     (x.frame.stem = "asmad" ∧ b = "mamaka"))) ∨
  ((x.persons = .two ∨ x.persons = .many) ∧
    ((x.frame.stem = "yuṣmad" ∧ b = "yuṣmāka") ∨
     (x.frame.stem = "asmad" ∧ b = "asmāka")))

theorem byReference_exists (x : Request) (n : Personal x.frame) :
    ∃ b, ByReference x b := by
  rcases n with n|n <;> cases h : x.persons <;> simp [ByReference,h,n]

theorem substitution_iff (x : Request) (r : Residual x.frame)
    (first : Action) (m : Mark) (b : String) :
    Substitution ⟨x,first⟩ m b ↔
      (m = .«khañ» ∨ m = .«aṇ») ∧ ByReference x b := by
  simp only [Substitution, alone, several, Replaces, r, true_and, ByReference]
  constructor
  · rintro (⟨h,k,e⟩|⟨h,k,e⟩)
    · exact ⟨k,.inl ⟨h,e⟩⟩
    · exact ⟨k,.inr ⟨h,e⟩⟩
  · rintro ⟨k,⟨h,e⟩|⟨h,e⟩⟩
    · exact .inl ⟨h,k,e⟩
    · exact .inr ⟨h,k,e⟩

/-- In particular the original forms with khañ and aṇ cannot survive
as extra alternatives. The trigger is determined by the actual suffix. -/
theorem personal_result (x : Request) (n : Personal x.frame) (a : Action) :
    a ∈ grammar.outputs x ↔
      Residual x.frame ∧ ¬ Temporal x.frame ∧
        (a = .defer x.frame.order ∨ a = plain x.frame .cha ∨
          ∃ m b, (m = .«khañ» ∨ m = .«aṇ») ∧ ByReference x b ∧
            a = .attach x.frame.source b [] m) := by
  rw [complete]
  constructor
  · rintro ⟨first,⟨dom,c⟩,out⟩
    have r := dom.1
    have nt : ¬ Temporal x.frame := by simpa [Domain,n,r] using dom
    refine ⟨r,nt,?_⟩
    rcases out with ⟨m,b,_,s,e⟩ | ⟨no,e⟩
    · obtain ⟨m',b'⟩ := (substitution_iff x r first m b).mp s
      exact .inr (.inr ⟨m,b,m',b',e⟩)
    · change a = first at e
      subst first
      obtain ⟨b,b'⟩ := byReference_exists x n
      have barred (m : Mark) (trigger : m = .«khañ» ∨ m = .«aṇ»)
          (hm : a = plain x.frame m) : False :=
        no ⟨_,m,b,hm,(substitution_iff x r a m b).mpr ⟨trigger,b'⟩,rfl⟩
      rcases c with ⟨t,_⟩ | ⟨_,_,_,h|h|h|h⟩
      · exact (nt t).elim
      · exact .inl h
      · exact (barred .«khañ» (.inl rfl) h).elim
      · exact .inr (.inl h)
      · exact (barred .«aṇ» (.inr rfl) h).elim
  · rintro ⟨r,nt,a'⟩
    have offer (first : Action)
        (e : first = .defer x.frame.order ∨ first = plain x.frame .«khañ» ∨
          first = plain x.frame .cha ∨ first = plain x.frame .«aṇ») :
        Proposed x.frame first :=
      ⟨⟨r,.inr ⟨nt,n⟩⟩,.inr ⟨nt,r,n,e⟩⟩
    rcases a' with e|e|⟨m,b,k,d,e⟩
    · refine ⟨a,offer a (.inl e),.inr ⟨?_,rfl⟩⟩
      rintro ⟨_,m,_,h,_⟩
      change a = plain x.frame m at h
      simp [e,plain] at h
    · refine ⟨a,offer a (.inr (.inr (.inl e))),.inr ⟨?_,rfl⟩⟩
      rintro ⟨_,m,b,h,s,_⟩
      change a = plain x.frame m at h
      rcases ((substitution_iff x r a m b).mp s).1 with h'|h' <;>
        simp [e,plain,h'] at h
    · refine ⟨plain x.frame m,offer _ ?_,.inl ⟨m,b,rfl,?_,e⟩⟩
      · rcases k with rfl|rfl <;> simp
      · exact (substitution_iff x r _ m b).mpr ⟨k,d⟩

/-! No fuel or repeated search. All recursion is structural on supplied
finite data or fixed candidate lists. The bound below is deliberately
loose: it counts all four possible names against both possible triggers
even though one proposal can never use both marks. -/

private theorem prefer_le {xs ys : List Action} {n : Nat}
    (h : xs.length ≤ n) (k : ys.length ≤ n) : (prefer xs ys).length ≤ n := by
  unfold prefer
  split <;> assumption

theorem proposal_bound (f : Frame) : (proposals f).length ≤ 10 := by
  unfold proposals
  split
  · split
    · refine prefer_le ?_ (prefer_le ?_ (prefer_le ?_ ?_))
      · exact Nat.le_trans (List.length_filter_le _ _) (by simp [narrowPool])
      · refine Nat.le_trans (List.length_filter_le _ _) ?_
        unfold adverbPool
        cases stipulated f <;> simp [tana]
      · exact Nat.le_trans (List.length_filter_le _ _) (by simp)
      · exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    · exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  · simp

private theorem collect_le {α β : Type} (xs : List α) (g : α → List β) (n : Nat)
    (h : ∀ a, (g a).length ≤ n) :
    (xs.flatMap g).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.add_comm _ n]
    exact Nat.add_le_add (h a) ih

theorem resolve_bound (p : Packet) : (resolve p).length ≤ 8 := by
  refine prefer_le ?_ (by simp)
  unfold edits
  refine Nat.le_trans (collect_le _ _ 4 ?_) ?_
  · intro a
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp [replacements])
  · exact Nat.le_trans (Nat.mul_le_mul_right 4 (List.length_filter_le _ _)) (by simp [triggers])

theorem bound (x : Request) : (grammar.outputs x).length ≤ 80 := by
  rw [grammar, Pass.outputs_chain]
  refine Nat.le_trans (collect_le _ _ 8 ?_) ?_
  · intro p
    simpa [Pass.outputs,realize] using resolve_bound p
  · have h : (select.outputs x).length ≤ 10 := by
      simpa [Pass.outputs,select] using proposal_bound x.frame
    exact Nat.mul_le_mul_right 8 h

/-! Positive and rejecting controls inspect the entire result list,
including the undisturbed source, original order and all markers. -/

private def owner (w : String) (n : Reference) : Request :=
  ⟨{stem := w, role := .gen, relation := .remaining .gen},n⟩

theorem pronoun_controls :
    grammar.outputs (owner "asmad" .one) =
      [.defer [1,2],.attach 1 "mamaka" [] .«khañ»,.attach 1 "asmad" [] .cha,
       .attach 1 "mamaka" [] .«aṇ»] ∧
    grammar.outputs (owner "yuṣmad" .two) =
      [.defer [1,2],.attach 1 "yuṣmāka" [] .«khañ»,.attach 1 "yuṣmad" [] .cha,
       .attach 1 "yuṣmāka" [] .«aṇ»] ∧
    grammar.outputs (owner "tad" .one) = [] := by
  exact ⟨rfl,rfl,rfl⟩

private def autumnUse (d : Denotation) : Request :=
  {frame := {stem := "śarad", relation := .remaining .loc, time := .season, target := d}}

theorem autumn_controls :
    grammar.outputs (autumnUse .rite) =
      [.defer [1,2],.attach 1 "śarad" [] .«ṭhañ»] ∧
    grammar.outputs (autumnUse .sunshine) =
      [.defer [1,2],.attach 1 "śarad" [] .«ṭhañ»,.attach 1 "śarad" [] .«aṇ»] ∧
    grammar.outputs (autumnUse .devotee) =
      [.defer [1,2],.attach 1 "śarad" [] .«aṇ»] := by
  exact ⟨rfl,rfl,rfl⟩

private def earlyWinter (n : Frequency) : Request :=
  {frame := {stem := "hemanta", relation := .occurs n, time := .season,
             source := 7, head := 9, order := [7,5,9], links := [(7,9)]}}

theorem winter_controls :
    grammar.outputs (earlyWinter .nearlyAll) =
      [.defer [7,5,9],.attach 7 "hemanta" [] .«ṭhañ»,.attach 7 "hemanta" [] .«aṇ»,
       .attach 7 "hemana" [] .«aṇ»] ∧
    grammar.outputs (earlyWinter .all) = [] ∧ grammar.outputs (earlyWinter .frequent) = [] ∧
    grammar.outputs {frame := {(earlyWinter .nearlyAll).frame with links := [(9,7)]}} = [] ∧
    grammar.outputs {frame := {(earlyWinter .nearlyAll).frame with role := .gen}} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private def seasonUse (s : String) (r : Panini.Batch.B080.Register) : Request :=
  {frame := {stem := s, relation := .suitable, time := .season, style := r}}

theorem register_controls :
    grammar.outputs (seasonUse "varṣā" .ordinary) =
      [.defer [1,2],.attach 1 "varṣā" [] .«ṭhak»] ∧
    grammar.outputs (seasonUse "varṣā" .vedic) =
      [.defer [1,2],.attach 1 "varṣā" [] .«ṭhañ»] ∧
    grammar.outputs (seasonUse "vasanta" .ordinary) =
      [.defer [1,2],.attach 1 "vasanta" [] .«aṇ»] ∧
    grammar.outputs (seasonUse "vasanta" .vedic) =
      [.defer [1,2],.attach 1 "vasanta" [] .«ṭhañ»] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem augment_controls :
    grammar.outputs {frame :=
      {stem := "śvas", time := .direct, indecl := true,
       relation := .remaining .loc}} =
      [.defer [1,2],.attach 1 "śvas" ['t'] .«ṭhañ»,.attach 1 "śvas" [] .tyap,
       .attach 1 "śvas" ['t'] .«ṭyu»,.attach 1 "śvas" ['t'] .«ṭyul»] ∧
    grammar.outputs {frame :=
      {stem := "prāhṇa", time := .direct,
       relation := .accustomed .gen, role := .nom}} =
      [.defer [1,2],.attach 1 "prāhṇe" ['t'] .«ṭyu»,.attach 1 "prāhṇe" ['t'] .«ṭyul»] ∧
    grammar.outputs {frame :=
      {stem := "aparāhṇa", time := .direct,
       relation := .accustomed .gen, role := .nom}} =
      [.defer [1,2],.attach 1 "aparāhṇa" [] .«ṭhañ»,
       .attach 1 "aparāhṇa" ['t'] .«ṭyu»,.attach 1 "aparāhṇa" ['t'] .«ṭyul»] := by
  exact ⟨rfl,rfl,rfl⟩

end Panini.Whole.TimeRegion
