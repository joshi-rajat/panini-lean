import Panini.Certified.OriginUsage
import Panini.Whole.Pass

/-!
# From the meaning of a source to the fate of its suffix

The input is an analysed śaiṣika construction on the derivation branch of
4.1.82. It includes the dependency graph, intended lexical senses and
gender of the derivative. Chapter 4.3.25–52 supplies readings and narrower
instructions. Work on the same source may thus inherit an affix which
birth replaces or deletes. We retain the source occurrence, changed base
and marked suffix, including the identity of an elided affix.

Scope is the ordinary register and the vocabulary in `lexicon`. The
non-temporal examples have the unexceptional aṇ prior (B081), with the
nonhuman reading at sindhu. We admit kośa only on the conventional
cloth-from-cocoon analysis. For 28 we take pradoṣa and avaskara, avoiding
the separate day-part augment and the overlap with star-time naming.
For 35 we take the two named shelters. Star times use the distribution
of 37 in OriginUsage, including gender-specific replacements. This is
before feminine suffix loss, vṛddhi, accent and inflection.

Sources are the Kāśikā on 4.3.11, 14, 16–17 and 25–52 and the readings
of Nyāsa and Padamañjarī documented in OriginSense and OriginUsage.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.37.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.42.htm
-/

namespace Panini.Whole.BirthPlace

open Panini.Certified
open OriginSense
open OriginUsage (Slot)

structure Request where
  frame : Frame
  gender : Materials.Gender := .masculine
  container : Container := .other
  products : List (Nat × Nat) := []

def lexicon : TimeKind → List String
  | .star => "svātī" :: Batch.B081.stars ++
      ["citrā","revatī","rohiṇī","mṛgaśiras","abhijit","aśvayuj","śatabhiṣaj"]
  | .season => ["prāvṛṣ","śarad","grīṣma","vasanta","śiśira"]
  | .direct => ["amāvāsyā","amāvasyā","āśvayujī","māsa","ardhamāsa",
      "saṃvatsara","āgrahāyaṇī","avarasamā","niśā","pradoṣa"]
  | .associated => ["kalāpin","aśvattha","yavabusa","niśā","pradoṣa"]
  | .nonTemporal => ["avaskara","pathi","sindhu","apakara","gośāla","gośālā",
      "kharaśāla","kharaśālā","vatsaśāla","vatsaśālā","srughna","mathurā",
      "upajānu","upakarṇa","upanīvi","kośa"]

def Vocabulary (x : Request) : Prop :=
  let f := x.frame
  f.style = .ordinary ∧ f.indecl = false ∧ f.stem ∈ lexicon f.time ∧
  (f.stem = "śarad" → f.target = .other) ∧
  (f.stem ∈ ["pathi","sindhu","apakara"] → f.relation = .birth) ∧
  (f.stem = "kośa" → f.relation = .possible ∧ x.container = .cocoon ∧
    f.target = .silkCloth ∧ (f.source,f.head) ∈ x.products)

def vocabulary (x : Request) : Bool :=
  let f := x.frame
  f.style == .ordinary && !f.indecl && (lexicon f.time).contains f.stem &&
    (f.stem != "śarad" || f.target == .other) &&
    (!["pathi","sindhu","apakara"].contains f.stem || f.relation == .birth) &&
    (f.stem != "kośa" || (f.relation == .possible && x.container == .cocoon &&
      f.target == .silkCloth && x.products.contains (f.source,f.head)))

theorem vocabulary_iff (x : Request) : vocabulary x = true ↔ Vocabulary x := by
  have alt (A B : Prop) : (¬ A ∨ B) ↔ (A → B) := by
    rw [Classical.or_iff_not_imp_left, Classical.not_not]
  simp only [vocabulary,Vocabulary,Bool.and_eq_true,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq,List.contains_iff_mem,← Bool.not_eq_true,
    alt,and_assoc]
  simp
  simp only [← not_or, alt, implies_true]

def Meaning (f : Frame) : Prop :=
  Born f ∨ workSense f ∨ Prevalence f ∨ Fits f ∨ seasonalSense f ∨
  Sowing f ∨ Repayment f ∨ callingSense f ∨ practiceSense f

def recognized (f : Frame) : Bool :=
  openFor .born f || openFor .work f || openFor .prevalence f ||
  openFor .fits f || openFor .seasonal f || openFor .sowing f ||
  openFor .repayment f || openFor .calling f || openFor .practice f

theorem recognized_iff (f : Frame) : recognized f = true ↔ Meaning f := by
  simp only [recognized,Meaning,Bool.or_eq_true,exactBirth.iff_spec,exactWork.iff_spec,
    exactUsual.iff_spec,exactPossible.iff_spec,exactSeasonal.iff_spec,exactSowing.iff_spec,
    exactRepayment.iff_spec,exactCall.iff_spec,exactHabit.iff_spec,or_assoc]

def Domain (x : Request) := Vocabulary x ∧ Meaning x.frame
def admitSource (x : Request) := vocabulary x && recognized x.frame

theorem admitted (x : Request) : admitSource x = true ↔ Domain x := by
  rw [admitSource, Bool.and_eq_true, vocabulary_iff, recognized_iff, Domain]

/-! Priority is decided over *all* the proposed outputs for an occurrence.
Failure of one individual affix test cannot reinstate the default. -/

def Wins {α : Type} (higher lower : α → Prop) (a : α) :=
  higher a ∨ (¬ ∃ b, higher b) ∧ lower a

def prefer {α : Type} (xs ys : List α) := if xs.isEmpty then ys else xs

theorem prefer_iff {α : Type} {xs ys : List α} {P Q : α → Prop}
    (p : ∀ a, a ∈ xs ↔ P a) (q : ∀ a, a ∈ ys ↔ Q a) (a : α) :
    a ∈ prefer xs ys ↔ Wins P Q a := by
  simp only [prefer,Wins,← p,← q]
  cases xs <;> simp

theorem productive_prefer {α : Type} (xs ys : List α) (h : ys ≠ []) :
    prefer xs ys ≠ [] := by
  cases xs <;> simp [prefer,h]

def proposal (f : Frame) (m : Mark) : Ask := ⟨f, plain f m⟩

def temporalBase (f : Frame) : Mark :=
  if timeDefault (proposal f .«ṭhañ») then .«ṭhañ» else .«aṇ»

def Baseline (f : Frame) (m : Mark) : Prop :=
  (TimeSource f ∧ m = .«ṭhañ») ∨ (¬ TimeSource f ∧ m = .«aṇ»)

theorem baseline_iff (f : Frame) (m : Mark) : m ∈ [temporalBase f] ↔ Baseline f m := by
  have eq : timeDefault (proposal f .«ṭhañ») = true ↔ TimeSource f := by
    rw [exactTime.iff_spec]
    simp [timeReading, proposal, Offer]
  unfold temporalBase
  split <;> rename_i h <;> rw [eq] at h <;> simp [Baseline, h]

def seasonal (f : Frame) : List Mark :=
  if seasonalDefault (proposal f .«aṇ») then [.«aṇ»] else []

def Season (f : Frame) (m : Mark) := starOrSeason (proposal f m)

theorem season_iff (f : Frame) (m : Mark) : m ∈ seasonal f ↔ Season f m := by
  unfold seasonal
  split <;> rename_i h <;> rw [exactSeason.iff_spec] at h <;>
    simp only [starOrSeason,proposal,Offer,or_true,and_true] at h
  · simp [Season,starOrSeason,proposal,Offer,Retain,plain,h.1,h.2]
  · have n : ¬ Season f m := fun e => h ⟨e.1,e.2.1⟩
    simp [n]

def overrides (f : Frame) : List Mark :=
  [Mark.«ṭhañ»,.«aṇ»,.«eṇya»].filter fun m =>
    night (proposal f m) || rainSeason (proposal f m)

def Override (f : Frame) (m : Mark) :=
  nightReading (proposal f m) ∨ rainsReading (proposal f m)

theorem overrides_iff (f : Frame) (m : Mark) : m ∈ overrides f ↔ Override f m := by
  rw [overrides, List.mem_filter, Bool.or_eq_true, exactNight.iff_spec, exactRain.iff_spec]
  refine and_iff_right_of_imp ?_
  simp only [nightReading,rainsReading,Pair,Offer,Retain,proposal,plain,Action.attach.injEq,
    reduceCtorEq, true_and,false_or]
  rintro (⟨_,_,rfl | rfl⟩ | ⟨_,_,rfl⟩) <;> simp

def inherited (f : Frame) : List Mark :=
  prefer (overrides f) (prefer (seasonal f) [temporalBase f])

def Prior (f : Frame) := Wins (Override f) (Wins (Season f) (Baseline f))

theorem inherited_iff (f : Frame) (m : Mark) : m ∈ inherited f ↔ Prior f m :=
  prefer_iff (overrides_iff f) (prefer_iff (season_iff f) (baseline_iff f)) m

theorem inherited_exists (f : Frame) : inherited f ≠ [] :=
  productive_prefer _ _ (productive_prefer _ _ (List.cons_ne_nil _ _))

/-! The test pools below bound search, never the specification. Each
coverage proof in the reverse direction recovers the tested mark from
the relevant meaning and action. `p` is the actual prior, so that taking
the non-replacement branch of 46 cannot introduce a third suffix. -/

def earlyBirth (f : Frame) : List Mark :=
  [Mark.«ṭhap»,.«vuñ»,.vun].filter fun m =>
    let q := proposal f m
    rainBirth q || autumnName q || sixNames q

def EarlyBirth (f : Frame) (m : Mark) :=
  let q := proposal f m
  birthInRains q ∨ autumnReading q ∨ sixReading q

theorem early_iff (f : Frame) (m : Mark) : m ∈ earlyBirth f ↔ EarlyBirth f m := by
  simp only [earlyBirth, List.mem_filter, Bool.or_eq_true,exactRainBirth.iff_spec,
    exactAutumnName.iff_spec,exactSixNames.iff_spec,or_assoc,EarlyBirth]
  refine and_iff_right_of_imp ?_
  simp only [birthInRains,autumnReading,sixReading,Offer,Retain,proposal,plain,
    Action.attach.injEq,reduceCtorEq,true_and,false_or]
  rintro (⟨_,_,rfl⟩ | ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩) <;> simp

/-- 30 selects the two retained possibilities. 31 is queried only for
the extra unmarked a. The same staging keeps kan separate from the
ordered additions of 33. -/
def moonAndRiver (f : Frame) : List Mark :=
  ([Mark.vun,.«aṇ»].filter fun m => moon false (proposal f m)) ++
  ([Mark.plainA].filter fun m => moon true (proposal f m)) ++
  ([Mark.kan].filter fun m => riverStage false (proposal f m)) ++
  ([Mark.«aṇ»,.«añ»].filter fun m => riverStage true (proposal f m))

def Additional (f : Frame) (m : Mark) :=
  thirdMoon (proposal f m) ∨ parallelReading (proposal f m)

theorem additional_iff (f : Frame) (m : Mark) : m ∈ moonAndRiver f ↔ Additional f m := by
  simp only [moonAndRiver, List.mem_append, List.mem_filter, exactMoonOption.iff_spec,
    exactThirdMoon.iff_spec,exactKan.iff_spec,exactOrdered.iff_spec,Additional]
  have grow : ∀ a, kanReading (proposal f a) → parallelReading (proposal f a) := by
    simp only [kanReading,parallelReading,Offer,Pair,proposal,Retain,plain,reduceCtorEq,false_or]
    rintro a ⟨h,b|b,e⟩
    · exact ⟨h,Or.inl ⟨b,Or.inr e⟩⟩
    · exact ⟨h,Or.inr ⟨b,Or.inr e⟩⟩
  constructor
  · rintro (((⟨_,h⟩|⟨_,h⟩)|⟨_,h⟩)|⟨_,h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (grow _ h)
    · exact Or.inr h
  · rintro ((h|h)|h)
    · refine Or.inl (Or.inl (Or.inl ⟨?_,h⟩))
      simpa [Pair,proposal,Retain,plain] using h.2
    · refine Or.inl (Or.inl (Or.inr ⟨?_,Or.inr h⟩))
      simpa [proposal,plain] using h.2
    · by_cases k : m = .kan
      · subst m
        refine Or.inl (Or.inr ⟨by simp,h.1,?_,Or.inr rfl⟩)
        exact h.2.imp (fun b => b.1) (fun b => b.1)
      · refine Or.inr ⟨?_,h⟩
        rcases h.2 with ⟨_,hh⟩|⟨_,hh⟩
        · simp [show m = .«aṇ» by simpa [Pair,proposal,Retain,plain,k] using hh]
        · simp [show m = .«añ» by simpa [Pair,proposal,Retain,plain,k] using hh]

def clothUse (x : Request) (m : Mark) : MaterialUse :=
  ⟨proposal x.frame m, x.container, x.products⟩

def location (x : Request) : List Mark :=
  [Mark.«ṭhak»,.«ḍhañ»].filter fun m => bodyRegion (proposal x.frame m) || silk (clothUse x m)

def Location (x : Request) (m : Mark) :=
  regionReading (proposal x.frame m) ∨ clothReading (clothUse x m)

theorem location_iff (x : Request) (m : Mark) : m ∈ location x ↔ Location x m := by
  rw [location, List.mem_filter, Bool.or_eq_true,exactRegion.iff_spec,exactSilk.iff_spec]
  refine and_iff_right_of_imp ?_
  simp only [regionReading,clothReading,clothUse,Offer,Retain,proposal,plain,
    Action.attach.injEq,reduceCtorEq,true_and,false_or]
  rintro (⟨_,_,rfl⟩|⟨_,_,_,_,_,_,rfl⟩) <;> simp

def crops (f : Frame) (p : Mark) : List Mark :=
  [Mark.«vuñ»,p].filter fun m =>
    fullMoon (proposal f m) || seasonSeed ⟨proposal f m,p⟩

def Crops (f : Frame) (p m : Mark) :=
  ashvayuja (proposal f m) ∨ optionalSeed ⟨proposal f m,p⟩

theorem crops_iff (f : Frame) (p m : Mark) : m ∈ crops f p ↔ Crops f p m := by
  rw [crops,List.mem_filter,Bool.or_eq_true,exactFullMoon.iff_spec,exactSeasonSeed.iff_spec]
  refine and_iff_right_of_imp ?_
  simp only [ashvayuja,optionalSeed,Offer,Retain,proposal,plain,
    Action.attach.injEq,reduceCtorEq,true_and,false_or]
  rintro (⟨_,_,rfl⟩|⟨_,_,rfl | rfl⟩) <;> simp

def debts (f : Frame) : List Mark :=
  [Mark.vun,.«vuñ»,.«ṭhañ»].filter fun m =>
    let q := proposal f m
    dueVun q || dueVunj q || dueTwo q

def Debts (f : Frame) (m : Mark) :=
  let q := proposal f m
  peacockTime q ∨ yearTime q ∨ twoDates q

theorem debts_iff (f : Frame) (m : Mark) : m ∈ debts f ↔ Debts f m := by
  simp only [debts,List.mem_filter,Bool.or_eq_true,exactPeacock.iff_spec,
    exactYear.iff_spec,exactAnnualPair.iff_spec,or_assoc,Debts]
  refine and_iff_right_of_imp ?_
  simp only [peacockTime,yearTime,twoDates,Offer,Pair,Retain,proposal,plain,
    Action.attach.injEq,reduceCtorEq,true_and,false_or]
  rintro (⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl | rfl⟩) <;> simp

abbrev Edit := String × Mark

def trial (f : Frame) (e : Edit) : Ask := ⟨f,.attach f.source e.1 [] e.2⟩

def changes (x : Request) (p : Mark) : List Edit :=
  let f := x.frame
  let same := earlyBirth f ++ moonAndRiver f ++ location x ++ crops f p ++ debts f
  (same.map fun m => (f.stem,m)) ++
    [("pantha",Mark.vun)].filter fun e => road (trial f e)

def Change (x : Request) (p : Mark) (e : Edit) : Prop :=
  let f := x.frame
  (e.1 = f.stem ∧ (EarlyBirth f e.2 ∨ Additional f e.2 ∨ Location x e.2 ∨
    Crops f p e.2 ∨ Debts f e.2)) ∨ roadReading (trial f e)

theorem changes_iff (x : Request) (p : Mark) (e : Edit) :
    e ∈ changes x p ↔ Change x p e := by
  rcases e with ⟨b,m⟩
  simp only [changes, List.mem_append, List.mem_map, List.mem_filter, List.mem_singleton,
    early_iff,additional_iff,location_iff,crops_iff,debts_iff,Prod.mk.injEq,
    exactRoad.iff_spec,Change,or_assoc]
  apply or_congr
  · constructor
    · rintro ⟨_,h,rfl,rfl⟩
      exact ⟨rfl,h⟩
    · rintro ⟨rfl,h⟩
      exact ⟨m,h,rfl,rfl⟩
  · refine and_iff_right_of_imp ?_
    simp [roadReading,Retain,trial]

def select (x : Request) (p : Mark) := prefer (changes x p) [(x.frame.stem,p)]

def Selected (x : Request) (p : Mark) :=
  Wins (Change x p) (fun e => e = (x.frame.stem,p))

theorem select_iff (x : Request) (p : Mark) (e : Edit) :
    e ∈ select x p ↔ Selected x p e :=
  prefer_iff (changes_iff x p) (fun _ => List.mem_singleton) e

/-! Resolve the suffix slot once. 34 removes retention from the search
pool, even though a feminine replacement or additional chaṇ may still
survive 37. The regular star distribution takes precedence over the
shelter path. In particular the stars also named by 36 cannot create
two copies of the same deletion. -/

def loss (x : Request) (m : Mark) (v : Option Mark) : Loss :=
  {input := x.frame,prior := m,visible := v}

def sky (x : Request) (m : Mark) (s : Slot) : OriginUsage.Birth :=
  ⟨x.frame,m,x.gender,s⟩

def Astral (x : Request) (m : Mark) (s : Slot) :=
  OriginUsage.BirthReading (sky x m s)

def starSlots (x : Request) (m : Mark) : List Slot :=
  let pool := [Slot.luk m,.«ṭa»,.an,.«chaṇ»] ++
    (if starLoss (loss x m none) then [] else [.keep m])
  pool.filter fun s => OriginUsage.stars (sky x m s)

theorem starSlots_iff (x : Request) (m : Mark) (s : Slot) :
    s ∈ starSlots x m ↔ Astral x m s := by
  simp only [starSlots,List.mem_filter,OriginUsage.exactStars.iff_spec,Astral]
  refine and_iff_right_of_imp ?_
  intro h
  have survives (e : ¬ OriginUsage.NoRetention (sky x m s)) :
      ¬ starLoss (loss x m none) = true := by
    rw [OriginSense.exactStars.iff_spec]
    exact fun a => e (Or.inl a.2.2.1)
  rcases h.2.2 with (⟨_,p⟩ | ⟨_,p⟩ | ⟨_,_,p|⟨p,a⟩⟩) | ⟨p,_⟩
  · change s = .«ṭa» at p
    simp [p]
  · change s = .an at p
    simp [p]
  · change s = .luk m at p
    simp [p]
  · change s = .keep m at p
    simp [survives a,p]
  · change s = .«chaṇ» at p
    simp [p]

theorem star_domain (x : Request) (m : Mark) :
    (∃ s, Astral x m s) ↔ Born x.frame ∧ x.frame.time = .star := by
  constructor
  · rintro ⟨_,h,t,_⟩
    exact ⟨h,t⟩
  · rintro ⟨h,t⟩
    obtain ⟨s,p⟩ : ∃ s, s ∈ OriginUsage.ordinary (sky x m (.luk m)) := by
      simp only [OriginUsage.ordinary]
      repeat' split
      all_goals simp
    exact ⟨s,h,t,Or.inl ((OriginUsage.ordinary_iff (sky x m s)).mp p)⟩

def expose (m : Mark) : Option Mark → Slot
  | none => .luk m
  | some n => .keep n

def siteSlots (x : Request) (m : Mark) : List Slot :=
  ([none,some m].filter fun v =>
    shelterLoss (loss x m v) || calfLoss (loss x m v)).map (expose m)

def Site (x : Request) (m : Mark) (s : Slot) :=
  ∃ v, (shelterReading (loss x m v) ∨ calfReading (loss x m v)) ∧ expose m v = s

theorem siteSlots_iff (x : Request) (m : Mark) (s : Slot) :
    s ∈ siteSlots x m ↔ Site x m s := by
  simp only [siteSlots,List.mem_map,List.mem_filter,Bool.or_eq_true,
    exactShelters.iff_spec,exactCalf.iff_spec,Site]
  apply exists_congr
  intro v
  apply and_congr_left
  intro _
  refine and_iff_right_of_imp ?_
  rintro (h | h)
  · simp [show v = none from h.2.2]
  · simpa [loss] using h.2.2

def slots (x : Request) (m : Mark) :=
  prefer (starSlots x m) (prefer (siteSlots x m) [.keep m])

def Fate (x : Request) (m : Mark) (s : Slot) :=
  Astral x m s ∨
  (¬ (Born x.frame ∧ x.frame.time = .star)) ∧ Wins (Site x m) (fun t => t = .keep m) s

theorem slots_iff (x : Request) (m : Mark) (s : Slot) :
    s ∈ slots x m ↔ Fate x m s := by
  unfold slots
  rw [prefer_iff (starSlots_iff x m)
    (prefer_iff (siteSlots_iff x m) (fun t => List.mem_singleton))]
  simp only [Wins,star_domain,Fate]

theorem slots_exist (x : Request) (m : Mark) : slots x m ≠ [] :=
  productive_prefer _ _ (productive_prefer _ _ (List.cons_ne_nil _ _))

/-- Loss is licensed precisely for a supported birth, excluding the
two feminine replacement cases. The mark on luk is forced by its
input, even when the normal exponent will be invisible. -/
def LossGround (x : Request) : Prop :=
  Born x.frame ∧
    ((x.frame.time = .star ∧
      ¬ (x.gender = .feminine ∧ x.frame.stem = "phalgunī") ∧
      ¬ (x.gender = .feminine ∧ x.frame.stem = "aṣāḍhā")) ∨
    (x.frame.time ≠ .star ∧ x.frame.stem ∈
      ["gośāla","gośālā","kharaśāla","kharaśālā","vatsaśāla","vatsaśālā"]))

theorem loss_iff (x : Request) (m n : Mark) :
    Fate x m (.luk n) ↔ m = n ∧ LossGround x := by
  have a : Astral x m (.luk n) ↔ Born x.frame ∧ x.frame.time = .star ∧
      ¬ (x.gender = .feminine ∧ x.frame.stem = "phalgunī") ∧
      ¬ (x.gender = .feminine ∧ x.frame.stem = "aṣāḍhā") ∧ n = m := by
    simp [Astral, OriginUsage.BirthReading, OriginUsage.Primary, OriginUsage.Special, sky]
  have b : Site x m (.luk n) ↔
      (shelterReading (loss x m none) ∨ calfReading (loss x m none)) ∧ m = n := by
    constructor
    · rintro ⟨_|v,h,e⟩
      · exact ⟨h,Slot.luk.inj e⟩
      · contradiction
    · rintro ⟨h,rfl⟩
      exact ⟨none,h,rfl⟩
  by_cases birth : Born x.frame
  · by_cases time : x.frame.time = .star
    · simp [Fate,a,birth,time,LossGround,eq_comm,and_assoc,and_comm,and_left_comm]
    · simp [Fate,a,Wins,b,shelterReading,calfReading,loss,birth,time,LossGround,
        or_assoc,and_comm]
  · simp [Fate,a,Wins,b,shelterReading,calfReading,loss,birth,LossGround]

/-! The pipeline is acyclic. The first stage scans at most the three
marks of `overrides` and a singleton fallback. For each prior the
second stage tests 17 candidate edits (3+6+2+2+3+1) and then at most
five star and two site candidates per selected edit. All tests on the
input lists are structural traversals. There is no recursion on results.
Alternative prior histories can have the same effective outcome. -/

private theorem witness {α : Type} {xs : List α} (ne : xs ≠ []) : ∃ a, a ∈ xs := by
  cases xs with
  | nil => contradiction
  | cons a rest => exact ⟨a,by simp⟩

def start : Pass Request Mark (Request × Mark) where
  accepts := Domain
  allows x p y := Domain x ∧ Prior x.frame p ∧ y = (x,p)
  run x := if admitSource x then (inherited x.frame).map (fun p => (p,x,p)) else []
  checked := by
    intro x p y
    split <;> rename_i h <;> rw [admitted] at h
    · simp [h,inherited_iff,and_assoc,and_left_comm,and_comm,eq_comm]
    · simp [h]
  progress := by
    intro x
    constructor
    · intro d
      obtain ⟨p,h⟩ := witness (inherited_exists x.frame)
      exact ⟨p,(x,p),d,(inherited_iff _ _).mp h,rfl⟩
    · rintro ⟨_,_,d,_⟩
      exact d

structure Result where
  source : Nat
  base : String
  slot : Slot
  deriving DecidableEq

def finish : Pass (Request × Mark) Edit Result where
  accepts _ := True
  allows y e o := Selected y.1 y.2 e ∧ o.source = y.1.frame.source ∧
    o.base = e.1 ∧ Fate y.1 e.2 o.slot
  run y := (select y.1 y.2).flatMap fun e =>
    (slots y.1 e.2).map fun s => (e,⟨y.1.frame.source,e.1,s⟩)
  checked := by
    rintro ⟨x,p⟩ e ⟨i,b,s⟩
    simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq,Result.mk.injEq,
      select_iff,slots_iff]
    constructor
    · rintro ⟨_,k,_,f,rfl,rfl,rfl,rfl⟩
      exact ⟨k,rfl,rfl,f⟩
    · rintro ⟨k,rfl,rfl,f⟩
      exact ⟨e,k,s,f,rfl,rfl,rfl,rfl⟩
  progress := by
    rintro ⟨x,p⟩
    refine iff_of_true trivial ?_
    have ne : select x p ≠ [] := productive_prefer _ _ (List.cons_ne_nil _ _)
    obtain ⟨e,k⟩ := witness ne
    obtain ⟨s,f⟩ := witness (slots_exist x e.2)
    exact ⟨e,⟨x.frame.source,e.1,s⟩,(select_iff _ _ _).mp k,rfl,rfl,(slots_iff _ _ _).mp f⟩

theorem feeds : start.Feeds finish := fun _ _ _ _ => trivial

def pipeline := start.chain finish feeds

def derive (x : Request) := pipeline.outputs x

/-- Independent evidence for the affix on a particular resulting base.
The winning prescription must be applied to the prior of this request. -/
def Affix (x : Request) (b : String) (m : Mark) :=
  ∃ p, Prior x.frame p ∧ Selected x p (b,m)

def Licensed (x : Request) (o : Result) :=
  Domain x ∧ o.source = x.frame.source ∧
    ∃ m, Affix x o.base m ∧ Fate x m o.slot

-- connects: Panini.Certified.OriginSense | Panini.Certified.OriginUsage | complete | A supported meaning selects its prior, resolves changing or retaining the affix, then determines the slot of that same source including gender-sensitive star loss.
theorem complete (x : Request) (o : Result) : o ∈ derive x ↔ Licensed x o := by
  rw [derive,Pass.realizes]
  constructor
  · rintro ⟨⟨p,y,⟨b,m⟩⟩,⟨d,k,e⟩,s,i,r,f⟩
    change y = (x,p) at e
    subst y
    change o.base = b at r
    subst b
    exact ⟨d,i,m,⟨p,k,s⟩,f⟩
  · rintro ⟨d,i,m,⟨p,k,s⟩,f⟩
    exact ⟨⟨p,(x,p),(o.base,m)⟩,⟨d,k,rfl⟩,s,i,rfl,f⟩

theorem productive (x : Request) : Domain x ↔ derive x ≠ [] := by
  simpa [derive,Pass.outputs] using pipeline.productive x

theorem all_priors_continue (x : Request) (p : Mark) (d : Domain x)
    (hp : Prior x.frame p) : ∃ e o, ((p,(x,p),e),o) ∈ pipeline.run x :=
  start.continues finish feeds ((start.checked _ _ _).mpr ⟨d,hp,rfl⟩)

/-- Exact inverse for a deleted suffix, including the identity of the
invisible mark. Production on the same input cannot inherit this loss. -/
theorem deletion (x : Request) (i : Nat) (b : String) (m : Mark) :
    ⟨i,b,.luk m⟩ ∈ derive x ↔
    Domain x ∧ i = x.frame.source ∧ Affix x b m ∧ LossGround x := by
  rw [complete]
  simp only [Licensed,loss_iff]
  constructor
  · rintro ⟨d,s,_,a,rfl,g⟩
    exact ⟨d,s,a,g⟩
  · rintro ⟨d,s,a,g⟩
    exact ⟨d,s,m,a,rfl,g⟩

theorem production_keeps (x : Request) (h : workSense x.frame)
    (i : Nat) (b : String) (m : Mark) : ⟨i,b,.luk m⟩ ∉ derive x := by
  intro e
  have hb := ((deletion _ _ _ _).mp e).2.2.2.1.2
  rcases h.2 with w|w|w|w <;> rw [w] at hb <;> contradiction

/-! Computed examples pin down complete output lists, including absent
defaults, alternatives and rejections. -/

private def simple (s : String) (r : Sense := .birth) (t : TimeKind := .nonTemporal) :
    Request := {frame := {stem := s,relation := r,time := t}}

theorem rain_priority :
    derive (simple "prāvṛṣ" .birth .season) = [⟨1,"prāvṛṣ",.keep .«ṭhap»⟩] ∧
    derive (simple "prāvṛṣ" .made .season) = [⟨1,"prāvṛṣ",.keep .«eṇya»⟩] := by
  exact ⟨rfl,rfl⟩

theorem name_priority :
    derive {frame := {stem := "śarad",time := .season,name := true}} =
      [⟨1,"śarad",.keep .«vuñ»⟩] ∧
    derive (simple "śarad" .birth .season) = [⟨1,"śarad",.keep .«aṇ»⟩] ∧
    derive {frame := {stem := "avaskara",name := true}} = [⟨1,"avaskara",.keep .vun⟩] :=
  ⟨rfl,rfl,rfl⟩

theorem shift :
    derive {frame := {stem := "pathi",source := 17,order := [17,2],links := [(17,2)]}} =
      [⟨17,"pantha",.keep .vun⟩] ∧
    derive (simple "amāvāsyā" .birth .direct) =
      [⟨1,"amāvāsyā",.keep .vun⟩,⟨1,"amāvāsyā",.keep .«aṇ»⟩,⟨1,"amāvāsyā",.keep .plainA⟩] ∧
    derive (simple "sindhu") = [⟨1,"sindhu",.keep .kan⟩,⟨1,"sindhu",.keep .«aṇ»⟩] ∧
    derive (simple "apakara") = [⟨1,"apakara",.keep .kan⟩,⟨1,"apakara",.keep .«añ»⟩] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem loss_contrasts :
    derive (simple "gośālā") = [⟨1,"gośālā",.luk .«aṇ»⟩] ∧
    derive (simple "gośālā" .made) = [⟨1,"gośālā",.keep .«aṇ»⟩] ∧
    derive (simple "vatsaśālā") = [⟨1,"vatsaśālā",.luk .«aṇ»⟩,⟨1,"vatsaśālā",.keep .«aṇ»⟩] ∧
    derive (simple "abhijit" .birth .star) = [⟨1,"abhijit",.luk .«aṇ»⟩,⟨1,"abhijit",.keep .«aṇ»⟩] ∧
    derive (simple "aṣāḍhā" .birth .star) = [⟨1,"aṣāḍhā",.luk .«aṇ»⟩,⟨1,"aṣāḍhā",.«chaṇ»⟩] ∧
    derive {frame := {stem := "aṣāḍhā",time := .star},gender := .feminine} =
      [⟨1,"aṣāḍhā",.an⟩,⟨1,"aṣāḍhā",.«chaṇ»⟩] := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private def silkFrame : Frame :=
  {stem := "kośa",relation := .possible,target := .silkCloth}

theorem local_ground :
    derive (simple "upakarṇa" (.occurs .nearlyAll)) = [⟨1,"upakarṇa",.keep .«ṭhak»⟩] ∧
    derive (simple "upakarṇa" (.occurs .all)) = [] ∧
    derive {frame := silkFrame,container := .cocoon,products := [(1,2)]} =
      [⟨1,"kośa",.keep .«ḍhañ»⟩] ∧
    derive {frame := silkFrame,container := .cocoon,products := [(2,1)]} = [] ∧
    derive {frame := silkFrame,container := .sheath,products := [(1,2)]} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem summer :
    derive (simple "grīṣma" .ripening .season) = [⟨1,"grīṣma",.keep .«aṇ»⟩] ∧
    derive (simple "grīṣma" .sown .season) =
      [⟨1,"grīṣma",.keep .«vuñ»⟩,⟨1,"grīṣma",.keep .«aṇ»⟩] ∧
    derive (simple "grīṣma" (.payable .debt) .season) = [⟨1,"grīṣma",.keep .«vuñ»⟩] ∧
    derive (simple "grīṣma" (.payable .alms) .season) = [] ∧
    derive (simple "āśvayujī" .sown .direct) = [⟨1,"āśvayujī",.keep .«vuñ»⟩] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem fruit_debt :
    derive {frame := {stem := "saṃvatsara",relation := .payable .debt,time := .direct,target := .fruit}} =
      [⟨1,"saṃvatsara",.keep .«vuñ»⟩,⟨1,"saṃvatsara",.keep .«ṭhañ»⟩] ∧
    derive (simple "kalāpin" (.payable .debt) .associated) = [⟨1,"kalāpin",.keep .vun⟩] :=
  ⟨rfl,rfl⟩

theorem boundary :
    derive (simple "niśā" (.utters .mrga) .direct) =
      [⟨1,"niśā",.keep .«ṭhañ»⟩,⟨1,"niśā",.keep .«aṇ»⟩] ∧
    derive (simple "niśā" (.utters .bird) .direct) = [] ∧
    derive (simple "niśā" (.accustomed .gen) .associated) = [] ∧
    derive {frame := {stem := "niśā",time := .associated,role := .nom,relation := .accustomed .gen}} =
      [⟨1,"niśā",.keep .«ṭhañ»⟩,⟨1,"niśā",.keep .«aṇ»⟩] ∧
    derive {frame := {stem := "pathi",role := .abl}} = [] ∧
    derive {frame := {stem := "gośāla",links := [(2,1)]}} = [] ∧
    derive {frame := {stem := "hasta",time := .nonTemporal}} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.BirthPlace
