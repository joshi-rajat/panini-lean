import Panini.Certified.Fields
import Panini.Certified.StemEndings
import Panini.Certified.EndingChanges
import Panini.Whole.Pass

/-!
# From a paraphrase to a secondary suffix and the exposed boundary

The choice to derive has been made. Inputs carry the semantic and case
analyses of Fields, including particular grain identity, lexical senses,
dates, contract terms and adequacy of motion. The proposal does not include
a rule or an affix. The first pass selects unique technical alternatives
in 5.2.1–17. For example the khañ surviving at 5.2.4 is the very option
of 5.2.1. The second pass processes the chosen affix, preserving its identity
even when kha and khañ give the same sequence. It also settles the competing
ṭi loss on adhvan in the road reading, and distinguishes stipulated stems
from productive attachments.

Readings as in the Kāśikā, including bhaṅgā, the accusative analysis at 12
and the imminent-birth reading at 13, with the additional qualifications
of Certified.Fields (in particular the game interpretation and case at 15).
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
The two distinct protections for adhvan are expressly adduced at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.16.htm
For the expansions of affix initials see
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm

Bases use IAST lexical members. The exposed suffix uses SLP1, with one
character per sound. The marker-free inputs to 7.1.2 are lexical data.
Only the road case joins base and suffix here. Elsewhere the output is
a boundary, before independent base changes, grading, ṇatva, accent or
inflection. A stipulated form is already a stem. No broader derivability
or parsing claim is made.
-/

namespace Panini.Whole.FieldUse

open Certified
open Fields
open CompoundGender (check)

inductive Source where
  | plot (f : Farm)
  | phrase (e : Expression)
  | cycle (c : Calendar)
  | delivery (n : Near)
  | contract (w : Worker)
  | motion (t : TravelSite)

inductive Mark where
  | kha | khaNy | dhak | yat | cha | fixed
  deriving DecidableEq, Repr

def Mark.label : Mark → String
  | .kha => "kha"
  | .khaNy => "khañ"
  | .dhak => "ḍhak"
  | .yat => "yat"
  | .cha => "cha"
  | .fixed => ""

def cropName (f : Farm) : String :=
  match f.crop with
  | .particular n _ => n
  | _ => ""

theorem identifies {f : Farm} {n : String} (h : Plantation f n) : cropName f = n := by
  obtain ⟨_,_,_,e,_,_⟩ := h
  simp [cropName,e]

/-- One optional grant and the default are coalesced by testing each
technical choice only once. A name does not establish a growing site. -/
def grainTest (f : Farm) (m : Mark) :=
  let q : CompoundGender.Query Farm Product := ⟨f,.affix (cropName f) m.label⟩
  match m with
  | .khaNy => check (fieldPlan ordinary ["khañ"]) q
  | .dhak => check (fieldPlan rice.contains ["ḍhak"]) q
  | .yat => check (fieldPlan barley.contains ["yat"]) q ||
            check (fieldPlan seeds.contains ["yat","khañ"]) q
  | _ => false

def Grain (f : Farm) (m : Mark) :=
  ∃ n, Plantation f n ∧
    ((m = .khaNy ∧ ¬ Rice n ∧ ¬ Barley n) ∨
     (m = .dhak ∧ Rice n) ∨ (m = .yat ∧ (Barley n ∨ Seed n)))

private theorem field_test (f : Farm) (m : Mark) :
    grainTest f m = true ↔ Grain f m := by
  have normalize : Grain f m ↔ Plantation f (cropName f) ∧
      ((m = .khaNy ∧ ¬ Rice (cropName f) ∧ ¬ Barley (cropName f)) ∨
       (m = .dhak ∧ Rice (cropName f)) ∨
       (m = .yat ∧ (Barley (cropName f) ∨ Seed (cropName f)))) := by
    constructor
    · rintro ⟨n,h,s⟩
      rw [identifies h]
      exact ⟨h,s⟩
    · exact fun h => ⟨_,h⟩
  rw [normalize]
  cases m <;> simp [grainTest, Mark.label, exactField.iff_spec, exactSeeds.iff_spec,
    exactRice.iff_spec, exactBarley.iff_spec, FieldAnswer, ← and_or_left]

def animalTest (w : Worker) := check hired ⟨w,.fixed "āgavīna"⟩
def birthTest (n : Near) := check imminent ⟨n,.fixed "adyaśvīna"⟩
def durationTest (c : Calendar) := check yearly ⟨c,.affix "samāṃsamā" "kha"⟩

def HiredUntilReturn (w : Worker) :=
  w.paid = true ∧ w.particle = "āṅ" ∧ w.animal = "go" ∧
    ∃ i, w.stopEvent = .returnOf i ∧ w.animalId = i

def Due (n : Near) :=
  n.event = .birth true ∧ n.alternatives = true ∧ n.today = "adya" ∧ n.tomorrow = "śvas"

def AllYear (c : Calendar) :=
  c.event = .gestation true ∧ c.distributed = true ∧
    c.terms = ["samā","samā"] ∧ c.role = .acc

/-- All three motion checks use the same stem, case, route and degree
of motion. An inherited affix therefore cannot bypass those gates. -/
def movingTest (t : TravelSite) (m : Mark) :=
  let q : CompoundGender.Query TravelSite Product := ⟨t,.affix t.stem m.label⟩
  check (move "anugu" .following ["kha"]) q ||
  check (move "adhvan" .road ["yat","kha"]) q ||
  check (move "abhyamitra" .toward ["cha","yat","kha"]) q

def Follows (t : TravelSite) := t.stem = "anugu" ∧ t.route = .following
def OnRoad (t : TravelSite) := t.stem = "adhvan" ∧ t.route = .road
def Enemy (t : TravelSite) := t.stem = "abhyamitra" ∧ t.route = .toward

def Sufficient (t : TravelSite) :=
  t.role = .acc ∧ t.adequate = true ∧ (Follows t ∨ OnRoad t ∨ Enemy t)

/-- Nested alternatives. The shared kha is available throughout, yat
has the smaller domain, and cha requires the directional reading. -/
def TravelGrant (t : TravelSite) (m : Mark) :=
  Sufficient t ∧ (m = .kha ∨ (m = .yat ∧ (OnRoad t ∨ Enemy t)) ∨
    (m = .cha ∧ Enemy t))

private theorem moving_test (t : TravelSite) (m : Mark) :
    movingTest t m = true ↔ TravelGrant t m := by
  cases m <;>
    simp [movingTest, exactCow.iff_spec, exactRoad.iff_spec, exactEnemy.iff_spec,
      Mark.label, Motion, TravelGrant, Sufficient, Follows, OnRoad, Enemy, and_assoc,
      ← and_or_left, or_assoc] <;> cases hr : t.route <;> simp

/-- The two special mirror shapes and the two irregular pairs are
constructed *before* comparison with the compound certificates. -/
def members (e : Expression) : List String :=
  match e.meaning with
  | .reflection .likeness => ["yathāmukha"]
  | .reflection .entireFace => ["saṃmukha"]
  | .experiences =>
    if e.base = ["para","avara"] then ["parovara"]
    else if e.base = ["para","paratara"] then ["parampara"]
    else e.base
  | _ => e.base

def compoundTest (e : Expression) (m : Mark) :=
  let q : Test := ⟨e,(members e,m.label)⟩
  match m with
  | .kha => check leather q || check mirror q || check spread q || check foot q ||
            check paired q || check experience q || check journey q
  | .khaNy => check leather q
  | _ => false

def Hide (e : Expression) :=
  e.meaning = .made true ∧ e.role = .inst ∧ e.base = ["sarva","carman"]

def Reflect (e : Expression) :=
  e.role = .gen ∧
    ((e.base = ["yathā","mukha"] ∧ e.meaning = .reflection .likeness) ∨
     (e.base = ["sama","mukha"] ∧ e.meaning = .reflection .entireFace))

def Extent (e : Expression) :=
  e.role = .acc ∧ e.meaning = .pervades ∧
  (∃ xs, e.base = "sarva" :: xs) ∧
  (∃ init z, e.base = init ++ [z] ∧
    (z = "pathin" ∨ z = "aṅga" ∨ z = "karman" ∨ z = "patra" ∨ z = "pātra"))

def Reach (e : Expression) :=
  e.role = .acc ∧ e.meaning = .reaches .forefoot ∧ e.base = ["āṅ","prapada"]

def Pairing (e : Expression) :=
  e.role = .acc ∧
  ((e.base = ["anu","pada"] ∧
    (e.meaning = .fastened .extent ∨ e.meaning = .fastened .likeness)) ∨
   (e.base = ["sarva","anna"] ∧ e.meaning = .eating) ∨
   (e.base = ["ayānaya"] ∧ (∃ b, e.meaning = .boardMove b ∧ Defended b)))

def Experiencing (e : Expression) :=
  e.role = .acc ∧ e.meaning = .experiences ∧
  (e.base = ["para","avara"] ∨ e.base = ["para","paratara"] ∨ e.base = ["putra","pautra"])

def Future (e : Expression) :=
  e.role = .acc ∧
  ((e.meaning = .journey .future .shore ∧
    (e.base = ["avāra","pāra"] ∨ e.base = ["pāra","avāra"] ∨
     e.base = ["avāra"] ∨ e.base = ["pāra"])) ∨
   (e.meaning = .journey .future .intensity ∧ e.base = ["atyanta"]) ∨
   (e.meaning = .journey .future .asDesired ∧ e.base = ["anu","kāma"]))

def CompoundUse (e : Expression) :=
  (((((Hide e ∨ Reflect e) ∨ Extent e) ∨ Reach e) ∨ Pairing e) ∨ Experiencing e) ∨ Future e

def CompoundGrant (e : Expression) (m : Mark) :=
  (m = .kha ∧ CompoundUse e) ∨ (m = .khaNy ∧ Hide e)

private theorem leather_test (e : Expression) (a : String)
    (ha : a = "kha" ∨ a = "khañ") :
    check leather ⟨e,(members e,a)⟩ = true ↔ Hide e := by
  rcases ha with rfl | rfl <;>
    simp [exactLeather.iff_spec,Leather,Hide] <;>
    exact fun h _ _ => by simp [members,h]

private theorem mirror_test (e : Expression) :
    check mirror ⟨e,(members e,"kha")⟩ = true ↔ Reflect e := by
  simp only [exactMirror.iff_spec,Mirror,Reflect,Prod.mk.injEq,and_true]
  refine and_congr_right fun _ => or_congr ?_ ?_
  · exact and_congr_right fun _ => (and_iff_left_of_imp fun h => by simp [members,h])
  · exact and_congr_right fun _ => (and_iff_left_of_imp fun h => by simp [members,h])

private theorem experience_test (e : Expression) :
    check experience ⟨e,(members e,"kha")⟩ = true ↔ Experiencing e := by
  simp only [exactExperience.iff_spec,Experience,Experiencing,true_and]
  refine and_congr_right fun _ => and_congr_right fun h =>
    or_congr (and_iff_left_of_imp ?_) (or_congr (and_iff_left_of_imp ?_) (and_iff_left_of_imp ?_))
  all_goals intro hb; simp [members,h,hb]

private theorem paired_test (e : Expression) :
    check paired ⟨e,(members e,"kha")⟩ = true ↔ Pairing e := by
  simp only [exactPairs.iff_spec,Paired,Pairing,Prod.mk.injEq,and_true]
  refine and_congr_right fun _ => and_iff_left_of_imp ?_
  rintro (⟨_,h|h⟩|⟨_,h⟩|⟨_,_,h,_⟩) <;> simp [members,h]

private theorem journey_test (e : Expression) :
    check journey ⟨e,(members e,"kha")⟩ = true ↔ Future e := by
  simp only [exactJourney.iff_spec,Journey,Future,Prod.mk.injEq,and_true]
  refine and_congr_right fun _ => and_iff_left_of_imp ?_
  rintro (⟨h,_⟩|⟨h,_⟩|⟨h,_⟩) <;> simp [members,h]

private theorem compound_test (e : Expression) (m : Mark) :
    compoundTest e m = true ↔ CompoundGrant e m := by
  have s : check spread ⟨e,(members e,"kha")⟩ = true ↔ Extent e := by
    simp only [exactSpread.iff_spec,Spread,Extent,Prod.mk.injEq,and_true]
    exact and_congr_right fun _ => and_congr_right fun h => and_congr_right fun _ =>
      and_iff_left (by simp [members,h])
  have f : check foot ⟨e,(members e,"kha")⟩ = true ↔ Reach e := by
    simp only [exactFoot.iff_spec,FootLimit,Reach,Prod.mk.injEq,and_true]
    exact and_congr_right fun _ => and_congr_right fun h => and_iff_left (by simp [members,h])
  cases m <;> simp [compoundTest,CompoundGrant,CompoundUse,Mark.label,
    leather_test e "kha" (.inl rfl),leather_test e "khañ" (.inr rfl),
    mirror_test,s,f,paired_test,experience_test,journey_test]


/-! ## The shared selection pass -/

def menu : Source → List Mark
  | .plot _ => [.dhak,.yat,.khaNy]
  | .phrase _ => [.kha,.khaNy]
  | .cycle _ => [.kha]
  | .delivery _ | .contract _ => [.fixed]
  | .motion _ => [.cha,.yat,.kha]

def test : Source → Mark → Bool
  | .plot f => grainTest f
  | .phrase e => compoundTest e
  | .cycle c => fun m => m == .kha && durationTest c
  | .delivery n => fun m => m == .fixed && birthTest n
  | .contract w => fun m => m == .fixed && animalTest w
  | .motion t => movingTest t

def Licensed : Source → Mark → Prop
  | .plot f => Grain f
  | .phrase e => CompoundGrant e
  | .cycle c => fun m => m = .kha ∧ AllYear c
  | .delivery n => fun m => m = .fixed ∧ Due n
  | .contract w => fun m => m = .fixed ∧ HiredUntilReturn w
  | .motion t => TravelGrant t

def Domain : Source → Prop
  | .plot f => ∃ n, Plantation f n
  | .phrase e => CompoundUse e
  | .cycle c => AllYear c
  | .delivery n => Due n
  | .contract w => HiredUntilReturn w
  | .motion t => Sufficient t

def select (x : Source) := (menu x).filter (test x)

theorem select_iff (x : Source) (m : Mark) :
    m ∈ select x ↔ Licensed x m := by
  have h : test x m = true ↔ Licensed x m := by
    cases x <;>
      simp [test, Licensed, field_test, compound_test, moving_test,
        animalTest, birthTest, durationTest, exactYear.iff_spec, exactImminent.iff_spec,
        exactHiring.iff_spec, Yearly, Imminent, Hired, AllYear, Due, HiredUntilReturn]
  rw [select, List.mem_filter, h]
  apply and_iff_right_of_imp
  cases x <;> cases m <;>
    simp [menu,Licensed,Grain,CompoundGrant,TravelGrant]

theorem selection_progress (x : Source) : Domain x ↔ ∃ m, Licensed x m := by
  cases x with
  | plot f =>
    constructor
    · rintro ⟨n,h⟩
      by_cases r : Rice n
      · exact ⟨.dhak,n,h,.inr (.inl ⟨rfl,r⟩)⟩
      by_cases b : Barley n
      · exact ⟨.yat,n,h,.inr (.inr ⟨rfl,.inl b⟩)⟩
      exact ⟨.khaNy,n,h,.inl ⟨rfl,r,b⟩⟩
    · rintro ⟨_,n,h,_⟩
      exact ⟨n,h⟩
  | phrase e =>
    constructor
    · exact fun h => ⟨.kha,.inl ⟨rfl,h⟩⟩
    · rintro ⟨_,⟨_,h⟩|⟨_,h⟩⟩
      · exact h
      · exact .inl (.inl (.inl (.inl (.inl (.inl h)))))
  | motion t =>
    exact ⟨fun h => ⟨.kha,h,.inl rfl⟩, fun ⟨_,h,_⟩ => h⟩
  | _ => simp [Domain,Licensed]

/-! ## Suffix expansion and priority at the road boundary -/

abbrev Sounds := List Char

def raw : Mark → Sounds
  | .kha | .khaNy => ['K','a']
  | .dhak => ['Q','a']
  | .cha => ['C','a']
  | .yat => ['y','a']
  | .fixed => []

def change (m : Mark) (b : Sounds) : EndingChanges.Initial :=
  ⟨.otherAffix,raw m,[],b⟩

def expose (m : Mark) : Sounds :=
  if EndingChanges.initialRun (change m ['I','n','a']) then ['I','n','a']
  else if EndingChanges.initialRun (change m ['e','y','a']) then ['e','y','a']
  else if EndingChanges.initialRun (change m ['I','y','a']) then ['I','y','a']
  else raw m

def Exposed (m : Mark) (b : Sounds) :=
  EndingChanges.InitialChange (change m b) ∨
  ((∀ s, ¬ EndingChanges.InitialChange (change m s)) ∧ b = raw m)

/-- The fallback retains the live suffix only if no expansion at all is
licensed, including expansions outside the three trials. -/
theorem expose_iff (m : Mark) (b : Sounds) : b = expose m ↔ Exposed m b := by
  simp only [Exposed, ← EndingChanges.exactInitial.iff_spec]
  cases m <;> simp [expose,EndingChanges.initialRun,EndingChanges.targets,
    List.any_cons,change,raw]

def following (m : Mark) (b : Sounds) : StemEndings.Next :=
  { tag := match m with
      | .kha => .kha
      | .dhak => .dhaInitial
      | .cha => .cha
      | _ => .any
    exposed := b }

def nominal (m : Mark) (b : Sounds) : StemEndings.Nominal :=
  { last := "aDvan".toList, following := following m b, sense := .other, out := "aDvan".toList }

def cutting (m : Mark) (b : Sounds) : StemEndings.Junction :=
  ⟨true,"aDva".toList,'n',following m b,"aDv".toList⟩

def ByY (m : Mark) (b : Sounds) :=
  let x := nominal m b
  StemEndings.Uncut x ∧ (∃ p, x.stem = p ++ ['a','n']) ∧
    x.following.exposed.head? = some 'y' ∧ x.sense ≠ .state ∧ x.sense ≠ .activity

def ByKha (m : Mark) (b : Sounds) :=
  let x := nominal m b
  StemEndings.Uncut x ∧ x.following.tag = .kha ∧
    (x.stem = StemEndings.w "Atman" ∨ x.stem = StemEndings.w "aDvan")

def Loss (m : Mark) (b : Sounds) :=
  let x := cutting m b
  x.bha ∧ x.following.taddhita ∧ x.final = 'n' ∧
    StemEndings.RemovedTi (x.before ++ [x.final]) x.out

theorem deletion_candidate (m : Mark) (b : Sounds) : Loss m b := by
  apply (StemEndings.exactNasalCut.iff_spec (cutting m b)).mp
  rfl

inductive Fate where
  | keepY | keepKha | dropTi
  deriving DecidableEq, Repr

def settle (m : Mark) (b : Sounds) :=
  if StemEndings.withY (nominal m b) then Fate.keepY
  else if StemEndings.withKha (nominal m b) then .keepKha
  else .dropTi

def Prevails (m : Mark) (b : Sounds) (f : Fate) :=
  (ByY m b ∧ f = .keepY) ∨
  (¬ ByY m b ∧ ByKha m b ∧ f = .keepKha) ∨
  (¬ ByY m b ∧ ¬ ByKha m b ∧ Loss m b ∧ f = .dropTi)

theorem settle_iff (m : Mark) (b : Sounds) (f : Fate) :
    f = settle m b ↔ Prevails m b f := by
  have hy : StemEndings.withY (nominal m b) = true ↔ ByY m b :=
    StemEndings.exactWithY.iff_spec _
  have hk : StemEndings.withKha (nominal m b) = true ↔ ByKha m b :=
    StemEndings.exactWithKha.iff_spec _
  by_cases y : ByY m b <;> by_cases k : ByKha m b <;>
    simp [settle,Prevails,hy,hk,y,k,deletion_candidate]

def roadText (f : Fate) (b : Sounds) :=
  (if f = .dropTi then "aDv".toList else "aDvan".toList) ++ b

inductive Form where
  | boundary (base : List String) (body : Sounds)
  | stipulated (word : String)
  | road (reason : Fate) (stem : Sounds)
  deriving DecidableEq, Repr

def finish (x : Source) (m : Mark) : Form :=
  let b := expose m
  match x with
  | .plot f => .boundary [cropName f] b
  | .phrase e => .boundary (members e) b
  | .cycle _ => .boundary ["samāṃsamā"] b
  | .delivery _ => .stipulated "adyaśvīna"
  | .contract _ => .stipulated "āgavīna"
  | .motion t =>
    if t.stem == "adhvan" && t.route == .road then
      let f := settle m b
      .road f (roadText f b)
    else .boundary [t.stem] b

def Boundary (m : Mark) (terms : List String) (z : Form) :=
  ∃ b, Exposed m b ∧ z = .boundary terms b

def Realization (x : Source) (m : Mark) (z : Form) : Prop :=
  match x with
  | .plot f => Boundary m [cropName f] z
  | .phrase e => Boundary m (members e) z
  | .cycle _ => Boundary m ["samāṃsamā"] z
  | .delivery _ => z = .stipulated "adyaśvīna"
  | .contract _ => z = .stipulated "āgavīna"
  | .motion t =>
    (OnRoad t ∧ ∃ b f, Exposed m b ∧ Prevails m b f ∧ z = .road f (roadText f b)) ∨
    (¬ OnRoad t ∧ Boundary m [t.stem] z)

private theorem finish_iff (x : Source) (m : Mark) (z : Form) :
    z = finish x m ↔ Realization x m z := by
  cases x with
  | motion t =>
    by_cases h : OnRoad t <;>
      simp [finish,Realization,Boundary,← expose_iff,← settle_iff,← show
        OnRoad t ↔ t.stem = "adhvan" ∧ t.route = .road from Iff.rfl,h]
  | _ => simp [finish,Realization,Boundary,← expose_iff]

def derive (x : Source) := (select x).map fun m => (m, finish x m)

-- connects: Panini.Certified.Fields | Panini.Certified.EndingChanges | derivation_iff | The lexical and semantic choice feeds the actual taddhita expansion, with both retained road bases and both fixed stems distinguished.
theorem derivation_iff (x : Source) (m : Mark) (z : Form) :
    (m,z) ∈ derive x ↔ Licensed x m ∧ Realization x m z := by
  rw [← finish_iff]
  simp only [derive,List.mem_map,select_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,rfl,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨m,h,rfl,rfl⟩

theorem progress (x : Source) :
    Domain x ↔ ∃ m z, Licensed x m ∧ Realization x m z := by
  simp [selection_progress,← finish_iff]

def grammar : Pass Source Mark Form where
  accepts := Domain
  allows x m z := Licensed x m ∧ Realization x m z
  run := derive
  checked := derivation_iff
  progress := progress

theorem productive (x : Source) : Domain x ↔ derive x ≠ [] :=
  grammar.productive x

/-- One traversal of at most three candidates, one expansion per survivor,
no re-entry. Lookups in semantic evidence lists are structural. -/
theorem bounded (x : Source) : (derive x).length ≤ 3 ∧ ((derive x).map Prod.fst).Nodup := by
  have h : (menu x).length ≤ 3 ∧ (menu x).Nodup := by cases x <;> simp only [menu] <;> decide
  simp only [derive,List.length_map,List.map_map,Function.comp_def,List.map_id']
  exact ⟨Nat.le_trans (List.length_filter_le ..) h.1,h.2.filter _⟩

-- connects: Panini.Certified.Fields | Panini.Certified.StemEndings | road_protection | The two suffixes actually selected on adhvan each defeat a licensed deletion but keep the base for distinct reasons.
theorem road_protection (t : TravelSite) (h : OnRoad t) (m : Mark) (z : Form)
    (step : (m,z) ∈ derive (.motion t)) :
    Loss m (expose m) ∧
      ((m = .yat ∧ z = .road .keepY "aDvanya".toList) ∨
       (m = .kha ∧ z = .road .keepKha "aDvanIna".toList)) := by
  obtain ⟨a,b⟩ := (derivation_iff ..).mp step
  rw [← finish_iff] at b
  subst z
  have he : ¬ Enemy t := by simp [Enemy,h.1]
  have hm : m = .kha ∨ m = .yat := by
    simpa [Licensed,TravelGrant,h,he] using a.2
  refine ⟨deletion_candidate ..,?_⟩
  rcases hm with rfl | rfl <;> simp [finish,h.1,h.2] <;> decide

-- connects: Panini.Certified.Fields | Panini.Certified.EndingChanges | seed_alternation | Two exposed field endings coexist exactly on the optional crops in their growing field.
theorem seed_alternation (f : Farm) :
    ((.yat,.boundary [cropName f] ['y','a']) ∈ derive (.plot f) ∧
     (.khaNy,.boundary [cropName f] ['I','n','a']) ∈ derive (.plot f)) ↔
    ∃ n, Plantation f n ∧ Seed n := by
  have v : expose .yat = ['y','a'] := rfl
  have k : expose .khaNy = ['I','n','a'] := rfl
  simp only [derivation_iff,← finish_iff,finish,v,k,and_true]
  constructor
  · rintro ⟨⟨n,h,s⟩,⟨p,hp,r⟩⟩
    simp only [reduceCtorEq,false_and,false_or,true_and,or_false] at s r
    have e : p = n := (identifies hp).symm.trans (identifies h)
    subst p
    exact ⟨n,h,s.resolve_left r.2⟩
  · rintro ⟨n,h,s⟩
    have ok : ¬ Rice n ∧ ¬ Barley n := by
      rcases s with rfl|rfl|rfl|rfl|rfl <;> simp [Rice,Barley]
    exact ⟨⟨n,h,.inr (.inr ⟨rfl,.inr s⟩)⟩,⟨n,h,.inl ⟨rfl,ok⟩⟩⟩

/-! ## Worked contrasts -/

private def land (name : String) (ids : List Nat := [5,7]) : Source :=
  .plot ⟨.particular name 7,.field ids,.gen⟩

example : derive (land "tila") =
    [(.yat,.boundary ["tila"] ['y','a']),(.khaNy,.boundary ["tila"] ['I','n','a'])] := by decide
example : derive (land "vrīhi") = [(.dhak,.boundary ["vrīhi"] ['e','y','a'])] := by decide
example : derive (land "yava") = [(.yat,.boundary ["yava"] ['y','a'])] := by decide
example : derive (land "mudga" [5,8]) = [] := by decide
example : derive (.plot ⟨.particular "tila" 7,.granary [7],.gen⟩) = [] := by decide

example : derive (.phrase ⟨["sarva","carman"],.inst,.made true⟩) =
    [(.kha,.boundary ["sarva","carman"] ['I','n','a']),
     (.khaNy,.boundary ["sarva","carman"] ['I','n','a'])] := by decide
example : derive (.phrase ⟨["sarva","carman"],.inst,.made false⟩) = [] := by decide
example : derive (.phrase ⟨["para","paratara"],.acc,.experiences⟩) =
    [(.kha,.boundary ["parampara"] ['I','n','a'])] := by decide
example : derive (.phrase ⟨["parampara"],.acc,.experiences⟩) = [] := by decide

example : derive (.contract ⟨"go",7,"āṅ",true,.returnOf 7⟩) =
    [(.fixed,.stipulated "āgavīna")] := by decide
example : derive (.contract ⟨"go",7,"āṅ",true,.returnOf 8⟩) = [] := by decide

example : derive (.motion ⟨"adhvan",.road,.acc,true⟩) =
    [(.yat,.road .keepY "aDvanya".toList),(.kha,.road .keepKha "aDvanIna".toList)] := by decide
example : derive (.motion ⟨"adhvan",.road,.acc,false⟩) = [] := by decide
example : derive (.motion ⟨"abhyamitra",.toward,.acc,true⟩) =
    [(.cha,.boundary ["abhyamitra"] ['I','y','a']),
     (.yat,.boundary ["abhyamitra"] ['y','a']),
     (.kha,.boundary ["abhyamitra"] ['I','n','a'])] := by decide
example : derive (.motion ⟨"abhyamitra",.following,.acc,true⟩) = [] := by decide

end Panini.Whole.FieldUse
