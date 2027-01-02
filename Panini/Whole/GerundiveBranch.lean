import Panini.Certified.Obligation
import Panini.Whole.YuVuStem

/-!
# What survives of a marked prescription across the end of kṛtya?

The input proposes an ordered reduction of a mixed base slot and one
analysis to use from that slot. The result retains the entire marked
proposal (including any local change of radical) alongside the body of
its suffix, the lost sounds, kṛtya status and the primary classification
under 3.4.113–114. In particular agent reference alone does not settle
kṛtya status, nor does an audible a settle the primary classification.

Use the analyses and local readings of Certified.KrtFormation for the
listed grants. The number identifies the local grant even where one
alternative is available elsewhere. Compare just the two pairs for
which that file supplies a priority reading. The repeated kyap of 109
protects stu against 125, and 144 supersedes 143 in the dwelling and
associated spouse senses. Otherwise collect proposals before further
competition. This is a partial inventory, with neither general defaults
nor a claim that every proposal wins all later conflicts.

The three ya citations follow Derivation.Krtya, the four short agent
citations Derivation.AgentNouns. As in Whole.YuVuStem, the recitation
supplies nasal positions on the marker-free suffix independently of its
spelling. For ṣvun and ṇyuṭ we seek specifically the substituted branch.
No grade, intervening stem formative, accent, Vedic reclassification,
junction, or inflection. The result ends at suffix analysis.

* Kāśikā on the heading, scope, options and exceptions in 3.1
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
* Kāśikā on the two primary classes
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
* Kāśikā and Nyāsa on the nasal glide of the suffix body
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
-/

namespace Panini.Whole.GerundiveBranch
open Certified Batch Derivation KrtFormation
open B008 (Phone oral)

abbrev Proposal := Nat × Output

def cite (n : Nat) (ys : List Output) : List Proposal := ys.map (n, ·)

theorem cite_iff (n m : Nat) (q : Query) (f : Input → List Output) :
    (n,q.y) ∈ cite m (f q.x) ↔ n = m ∧ run f q = true := by
  simp only [cite,List.mem_map,Prod.mk.injEq,run_iff]
  constructor
  · rintro ⟨_,h,rfl,rfl⟩
    exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨_,h,rfl,rfl⟩

/-- Choose the source before looking at the requested outcome. An
unsuccessful match against the stronger grant never reopens its rival. -/
def priority (x : Input) : List Proposal :=
  let earlier := listed six "kyap" x
  if earlier.isEmpty then cite 125 (needed x) else cite 109 earlier

def Protected (n : Nat) (q : Query) :=
  (n = 109 ∧ Six q.x ∧ Regular q "kyap") ∨ (n = 125 ∧ ¬Six q.x ∧ Needed q)

theorem priority_iff (n : Nat) (q : Query) :
    (n,q.y) ∈ priority q.x ↔ Protected n q := by
  have e : (listed six "kyap" q.x).isEmpty = true ↔ ¬Six q.x := by
    simp [listed,select,six,Six]
  by_cases h : Six q.x
  · have k := mt e.mp (not_not_intro h)
    simp only [priority,k,Bool.false_eq_true,if_false,cite_iff n 109 q (listed six "kyap"),
      exactSix.iff_spec,Protected,h,not_true_eq_false,true_and,false_and,and_false,or_false]
  · simp only [priority,e.mpr h,if_true,cite_iff n 125 q needed,
      exactNecessary.iff_spec,Protected,h,false_and,and_false,false_or,not_false_eq_true,true_and]

def taking (x : Input) : List Proposal :=
  if (house x).isEmpty then cite 143 (grasp x) else cite 144 (house x)

def Dwelling (x : Input) := x.meaning = .house ∨ x.meaning = .spouse

def Grasping (n : Nat) (q : Query) :=
  (n = 144 ∧ q.x.key = "grah" ∧ Dwelling q.x ∧ Parses q .agent "ka") ∨
  (n = 143 ∧ ¬Dwelling q.x ∧ Grasp q)

theorem taking_iff (n : Nat) (q : Query) :
    (n,q.y) ∈ taking q.x ↔ Grasping n q := by
  have e : (house q.x).isEmpty = true ↔ ¬(q.x.key = "grah" ∧ Dwelling q.x) := by
    simp [house,select,Dwelling]
  by_cases h : q.x.key = "grah" ∧ Dwelling q.x
  · have k := mt e.mp (not_not_intro h)
    have d : q.x.meaning = .house ∨ q.x.meaning = .spouse := h.2
    simp only [taking,k,Bool.false_eq_true,if_false,cite_iff n 144 q house,exactHouse.iff_spec,
      Grasping,Dwelling,d,true_and,not_true_eq_false,false_and,and_false,or_false]
  · simp only [taking,e.mpr h,if_true,cite_iff n 143 q grasp,exactGrasp.iff_spec,Grasping]
    by_cases key : q.x.key = "grah"
    · simp [key,show ¬Dwelling q.x from fun d => h ⟨key,d⟩]
    · simp [key,Grasp]

def first (x : Input) :=
  cite 105 (enduring x) ++ cite 106 (saying x) ++ cite 107 (becoming x) ++
  cite 108 (killing x) ++ priority x ++ cite 112 (supporting x)

def First (n : Nat) (q : Query) :=
  (n = 105 ∧ q.x.key = "jṝ.age" ∧ q.x.preverbs = [] ∧
    q.x.companion = some (.particle "nañ") ∧ q.x.meaning = .association ∧
    Parses q .agent "yat") ∨
  (n = 106 ∧ Nominal q.x ∧ q.x.key = "vad" ∧
    (Parses q .action "kyap" ∨ Parses q .action "yat")) ∨
  (n = 107 ∧ Nominal q.x ∧ q.x.key = "bhū" ∧ Parses q .action "kyap") ∨
  (n = 108 ∧ Nominal q.x ∧ q.x.key = "han" ∧ Parses q .action "kyap" (some "hat")) ∨
  Protected n q ∨
  (n = 112 ∧ .name ∉ q.x.features ∧ q.x.key = "bhṛñ.1" ∧ Regular q "kyap")

theorem first_iff (n : Nat) (q : Query) :
    (n,q.y) ∈ first q.x ↔ First n q := by
  simp only [first,List.mem_append,cite_iff n 105 q enduring,cite_iff n 106 q saying,
    cite_iff n 107 q becoming,cite_iff n 108 q killing,priority_iff n q,
    cite_iff n 112 q supporting,exactEnduring.iff_spec,exactSaying.iff_spec,
    exactBecoming.iff_spec,exactKilling.iff_spec,exactSupporting.iff_spec,First,or_assoc]

def middle (x : Input) :=
  cite 115 (rivers x) ++ cite 116 (stars x) ++ cite 119 (specialTaking x) ++
  cite 120 (optionalKyap ["kṛñ","vṛṣ.rain"] x) ++ cite 122 (conjunction x)

def Middle (n : Nat) (q : Query) :=
  (n = 115 ∧ Rivers q) ∨
  (n = 116 ∧ q.x.meaning = .lunarMansion ∧ q.x.preverbs = [] ∧
    (q.x.key = "puṣ.nourish" ∨ q.x.key = "sidh.accomplish") ∧ Parses q .locus "kyap") ∨
  (n = 119 ∧ SpecialTaking q) ∨
  (n = 120 ∧ (q.x.key = "kṛñ" ∨ q.x.key = "vṛṣ.rain") ∧
    (Regular q "kyap" ∨ Regular q "ṇyat")) ∨
  (n = 122 ∧ Conjunction q)

theorem middle_iff (n : Nat) (q : Query) :
    (n,q.y) ∈ middle q.x ↔ Middle n q := by
  simp only [middle,List.mem_append,cite_iff n 115 q rivers,cite_iff n 116 q stars,
    cite_iff n 119 q specialTaking,cite_iff n 120 q (optionalKyap ["kṛñ","vṛṣ.rain"]),
    cite_iff n 122 q conjunction,exactRivers.iff_spec,exactStars.iff_spec,
    exactSpecialTaking.iff_spec,exactOptional.iff_spec,exactMoon.iff_spec,Middle,or_assoc]

def lastYa (x : Input) :=
  cite 127 (broughtFire x) ++ cite 128 (led x) ++
  cite 130 (sacrifices x) ++ cite 131 (altars x)

def LastYa (n : Nat) (q : Query) :=
  (n = 127 ∧ BroughtFire q) ∨ (n = 128 ∧ Led q) ∨
  (n = 130 ∧ Sacrifices q) ∨ (n = 131 ∧ Altars q)

theorem lastYa_iff (n : Nat) (q : Query) :
    (n,q.y) ∈ lastYa q.x ↔ LastYa n q := by
  simp only [lastYa,List.mem_append,cite_iff n 127 q broughtFire,cite_iff n 128 q led,
    cite_iff n 130 q sacrifices,cite_iff n 131 q altars,exactFire.iff_spec,
    exactLed.iff_spec,exactSacrifices.iff_spec,exactAltars.iff_spec,LastYa,or_assoc]

def later (x : Input) :=
  cite 139 (givePlace x) ++ cite 142 (painLeading x) ++ taking x ++
  cite 145 (artisan x) ++ cite 148 (yearRice x)

def Later (n : Nat) (q : Query) :=
  (n = 139 ∧ q.x.preverbs = [] ∧ (q.x.key = "dāñ" ∨ q.x.key = "dhāñ") ∧
    (Parses q .agent "śa" ∨ Parses q .agent "ṇa")) ∨
  (n = 142 ∧ q.x.preverbs = [] ∧ (q.x.key = "du.pain" ∨ q.x.key = "nīñ") ∧
    Parses q .agent "ṇa") ∨
  Grasping n q ∨ (n = 145 ∧ Artisan q) ∨
  (n = 148 ∧ ((q.x.key = "hāk" ∧ q.x.meaning = .rice) ∨
    (q.x.key = "hāṅ" ∧ q.x.meaning = .time)) ∧ Parses q .agent "ṇyuṭ")

theorem later_iff (n : Nat) (q : Query) :
    (n,q.y) ∈ later q.x ↔ Later n q := by
  simp only [later,List.mem_append,cite_iff n 139 q givePlace,cite_iff n 142 q painLeading,
    taking_iff n q,cite_iff n 145 q artisan,cite_iff n 148 q yearRice,
    exactGiving.iff_spec,exactPainLeading.iff_spec,exactArtisan.iff_spec,
    exactYearRice.iff_spec,Later,or_assoc]

def proposals (x : Input) := first x ++ middle x ++ lastYa x ++ later x

def Granted (n : Nat) (q : Query) :=
  First n q ∨ Middle n q ∨ LastYa n q ∨ Later n q

theorem grants (n : Nat) (q : Query) :
    (n,q.y) ∈ proposals q.x ↔ Granted n q := by
  simp only [proposals,List.mem_append,first_iff n q,middle_iff n q,
    lastYa_iff n q,later_iff n q,Granted,or_assoc]

/-! ## The slot of the actual prescription -/

structure Request where
  x : Input
  candidates : List Obligation.Basis
  kept : List Obligation.Basis
  nasalAt : List Nat := []

def Gate (s : Request) :=
  Obligation.Selected s.candidates s.kept ∧
    Obligation.Basis.verbal s.x.key ∈ s.candidates

def gate (s : Request) (n : Nat) :=
  Obligation.selectBases ⟨⟨3,1,n⟩,s.candidates,s.kept⟩ &&
    s.kept.contains (.verbal s.x.key)

theorem survives {xs ys : List Obligation.Basis} (h : Obligation.Selected xs ys) (k : String) :
    Obligation.Basis.verbal k ∈ ys ↔ Obligation.Basis.verbal k ∈ xs := by
  induction h with
  | nil => rfl
  | keep _ _ ih => simp only [List.mem_cons,ih]
  | @skip b _ _ no _ ih =>
    have ne : Obligation.Basis.verbal k ≠ b := fun e => no ⟨k,e.symm⟩
    simp only [List.mem_cons,ne,false_or,ih]

theorem bounds {n : Nat} {q : Query} (h : Granted n q) : 96 ≤ n ∧ n ≤ 150 := by
  rcases h with h|h|h|h
  · rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|(⟨rfl,_⟩|⟨rfl,_⟩)|⟨rfl,_⟩ <;> decide
  · rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  · rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  · rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|(⟨rfl,_⟩|⟨rfl,_⟩)|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

theorem in_scope {n : Nat} {q : Query} (h : Granted n q) :
    Obligation.AfterHeading ⟨3,1,n⟩ := by
  have h' := bounds h
  refine ⟨⟨?_,?_,?_,?_,?_,h'.2⟩,rfl,fun _ => ?_⟩ <;> dsimp <;> omega

theorem gate_iff (s : Request) {n : Nat} {y : Output} (h : Granted n ⟨s.x,y⟩) :
    gate s n = true ↔ Gate s := by
  simp only [gate,Gate,Bool.and_eq_true,Obligation.exactBases.iff_spec,
    in_scope h,true_and,List.contains_iff_mem]
  exact and_congr_right fun hs => survives hs _

/-! ## Read the actual suffix, once, before losing any markers. -/

inductive Ending where
  | yat | kyap | nyat | sha | na | ac | ka | svun | nyut
  deriving DecidableEq

def endings : List Ending :=
  [.yat,.kyap,.nyat,.sha,.na,.ac,.ka,.svun,.nyut]

def citation : Ending → List Phone
  | .yat => [.c .y,oral .a,.c (.stop .dental .voiceless)]
  | .kyap => [.c (.stop .velar .voiceless),.c .y,oral .a,.c (.stop .labial .voiceless)]
  | .nyat => [.c (.stop .retroflex .nasal),.c .y,oral .a,.c (.stop .dental .voiceless)]
  | .sha => [.c .sh,oral .a]
  | .na => [.c (.stop .retroflex .nasal),oral .a]
  | .ac => [oral .a,.c (.stop .palatal .voiceless)]
  | .ka => [.c (.stop .velar .voiceless),oral .a]
  | .svun => [.c .ss,.c .v,oral .u,.c (.stop .dental .nasal)]
  | .nyut => [.c (.stop .retroflex .nasal),.c .y,oral .u,.c (.stop .retroflex .voiceless)]

def label : Ending → String
  | .yat => "yat" | .kyap => "kyap" | .nyat => "ṇyat" | .sha => "śa" | .na => "ṇa"
  | .ac => "ac" | .ka => "ka" | .svun => "ṣvun" | .nyut => "ṇyuṭ"

def indicators : Ending → String
  | .yat => "t" | .kyap => "kp" | .nyat => "ṇt" | .sha => "ś" | .na => "ṇ"
  | .ac => "c" | .ka => "k" | .svun => "ṣn" | .nyut => "ṇṭ"

def log (a : Ending) := Markers.parse (.affix false false) (citation a)
def lost (a : Ending) := Markers.spell (Markers.deleted (log a))
def heard (a : Ending) := Markers.spell (Markers.audible (log a))

theorem parsed (a : Ending) :
    Markers.spell (citation a) = label a ∧ lost a = indicators a ∧
    heard a = match a with
      | .yat | .kyap | .nyat => "ya"
      | .svun => "vu" | .nyut => "yu"
      | _ => "a" := by
  cases a <;> decide

def designation (a : Ending) (c : B063.Class) : Absolutives.Designation :=
  {basis := .dhatoh, personal := none, markers := (lost a).toList, out := [c]}

def classes (a : Ending) :=
  [B063.Class.sarvadhatuka,.ardhadhatuka].filter fun c =>
    Absolutives.assigns (designation a c) c

def kind (a : Ending) : B063.Class :=
  if a = .sha then .sarvadhatuka else .ardhadhatuka

theorem classes_iff (a : Ending) (c : B063.Class) : c ∈ classes a ↔ c = kind a := by
  have marks : 'ś' ∈ (lost a).toList ↔ a = .sha := by cases a <;> decide
  cases c with
  | sarvadhatuka =>
    simp only [classes,List.mem_filter,Absolutives.exactSarva.iff_spec,
      Absolutives.SarvaSpec,designation,marks]
    by_cases h : a = .sha <;> simp [kind,h]
  | ardhadhatuka =>
    simp only [classes,List.mem_filter,Absolutives.exactRemainder.iff_spec,
      Absolutives.RemainderSpec,designation,marks]
    by_cases h : a = .sha <;> simp [kind,h]

def bodies (ns : List Nat) (a : Ending) : List String :=
  if ["yu","vu"].contains (heard a) then
    ["ana","aka"].filter fun w =>
      EndingChanges.glideRun ⟨.afterRoot,(heard a).toList,ns,w.toList⟩
  else [heard a]

def Body (ns : List Nat) (a : Ending) (b : String) : Prop :=
  match a with
  | .yat | .kyap | .nyat => b = "ya"
  | .svun => 0 ∈ ns ∧ b = "aka"
  | .nyut => 0 ∈ ns ∧ b = "ana"
  | _ => b = "a"

theorem bodies_iff (ns : List Nat) (a : Ending) (b : String) :
    b ∈ bodies ns a ↔ Body ns a b := by
  cases a <;> simp only [bodies,(parsed _).2.2,Body] <;>
    first | exact List.mem_singleton | skip
  all_goals
    rw [if_pos (by decide)]
    rw [List.mem_filter,EndingChanges.exactYuVu.iff_spec]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨rfl|rfl,h⟩ <;> simp [EndingChanges.YuVu,String.toList] at h <;> simp [h]
    · rintro ⟨h,rfl⟩
      simp [EndingChanges.YuVu,String.toList,h]

def special (n : Nat) (a : Ending) :=
  let item : Obligation.Affix := ⟨Markers.spell (citation a),⟨3,1,n⟩,false⟩
  Obligation.classifySpecial ⟨item,.krtya,item⟩

theorem special_eq {n : Nat} {q : Query} (h : Granted n q) (a : Ending) :
    special n a = decide (n ≤ 132) := by
  apply Bool.eq_iff_iff.mpr
  simp only [special,Obligation.exactKrtya.iff_spec,Obligation.Special,Obligation.Krt,
    in_scope h,(bounds h).1,true_and,and_true,decide_eq_true_eq]

structure Profile where
  markers : String
  body : String
  primary : B063.Class
  krtya : Bool
  deriving DecidableEq

def profiles (ns : List Nat) (n : Nat) (y : Output) : List Profile :=
  endings.flatMap fun a =>
    if y.chain.reverse.head? == some (.affix (Markers.spell (citation a))) then
      (classes a).flatMap fun c =>
        (bodies ns a).map fun b => ⟨lost a,b,c,special n a⟩
    else []

def Analysis (ns : List Nat) (n : Nat) (y : Output) (p : Profile) :=
  ∃ a, (∃ pre, y.chain = pre ++ [.affix (label a)]) ∧
    p.markers = indicators a ∧ Body ns a p.body ∧ p.primary = kind a ∧
    p.krtya = decide (n ≤ 132)

theorem tail_iff (y : Output) (a : Ending) :
    (y.chain.reverse.head? == some (.affix (Markers.spell (citation a)))) = true ↔
      ∃ pre, y.chain = pre ++ [.affix (label a)] := by
  rw [beq_iff_eq,(parsed a).1,List.head?_eq_some_iff]
  constructor
  · rintro ⟨xs,h⟩
    exact ⟨xs.reverse,by simpa using congrArg List.reverse h⟩
  · rintro ⟨xs,h⟩
    exact ⟨xs.reverse,by simp [h]⟩

theorem profiles_iff (ns : List Nat) {n : Nat} {x : Input} {y : Output}
    (h : Granted n ⟨x,y⟩) (p : Profile) :
    p ∈ profiles ns n y ↔ Analysis ns n y p := by
  rcases p with ⟨m,b,c,k⟩
  simp only [profiles,Analysis,List.mem_flatMap]
  refine exists_congr fun a => ?_
  have mem : a ∈ endings := by cases a <;> decide
  rw [and_iff_right mem,← tail_iff]
  split
  · rename_i e
    simp only [e,true_and,List.mem_flatMap,List.mem_map,classes_iff,bodies_iff,
      Profile.mk.injEq,(parsed a).2.1,special_eq h]
    constructor
    · rintro ⟨_,rfl,_,hb,rfl,rfl,rfl,rfl⟩
      exact ⟨rfl,hb,rfl,rfl⟩
    · rintro ⟨rfl,hb,rfl,rfl⟩
      exact ⟨_,rfl,_,hb,rfl,rfl,rfl,rfl⟩
  · rename_i e
    simp only [List.not_mem_nil,e,Bool.false_eq_true,false_and]

/-- Each result keeps the complete chain. Distinct histories of one
audible suffix and distinct radicals under one suffix remain separate. -/
def derive (s : Request) : List (Proposal × Profile) :=
  (proposals s.x).flatMap fun t =>
    if gate s t.1 then (profiles s.nasalAt t.1 t.2).map (t, ·) else []

def Licensed (s : Request) (n : Nat) (y : Output) (p : Profile) :=
  Granted n ⟨s.x,y⟩ ∧ Gate s ∧ Analysis s.nasalAt n y p

-- connects: Panini.Certified.Obligation | Panini.Certified.KrtFormation | derive_iff | Only a retained verb supplies a full marked chain, whose surviving source also fixes kṛtya status.
-- connects: Panini.Certified.KrtFormation | Panini.Certified.Absolutives | derive_iff | The lost ś of one of the two unprefixed agent options changes its primary classification.
-- connects: Panini.Certified.KrtFormation | Panini.Certified.EndingChanges | derive_iff | The artisan and year or rice grants feed different substitutions on the marker-free suffix body.
theorem derive_iff (s : Request) (n : Nat) (y : Output) (p : Profile) :
    ((n,y),p) ∈ derive s ↔ Licensed s n y p := by
  rw [derive,List.mem_flatMap,Licensed]
  constructor
  · rintro ⟨⟨j,z⟩,h,out⟩
    split at out
    · rename_i hg
      obtain ⟨w,hw,he⟩ := List.mem_map.mp out
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := (show (j = n ∧ z = y) ∧ w = p by simpa using he)
      have g := (grants _ ⟨s.x,_⟩).mp h
      exact ⟨g,(gate_iff s g).mp hg,(profiles_iff _ g _).mp hw⟩
    · contradiction
  · rintro ⟨h,hg,hp⟩
    refine ⟨(n,y),(grants _ ⟨s.x,y⟩).mpr h,?_⟩
    rw [if_pos ((gate_iff s h).mpr hg)]
    exact List.mem_map.mpr ⟨p,(profiles_iff _ h _).mpr hp,rfl⟩

/-- Either classification can be requested for audible a at 139. Both
are obtainable on exactly the same input, with distinct marked chains. -/
theorem giving (s : Request) (c : B063.Class) :
    (∃ y p, ((139,y),p) ∈ derive s ∧ p.primary = c ∧ p.body = "a") ↔
      Gate s ∧ s.x.preverbs = [] ∧ (s.x.key = "dāñ" ∨ s.x.key = "dhāñ") := by
  have source (y : Output) : Granted 139 ⟨s.x,y⟩ ↔
      s.x.preverbs = [] ∧ (s.x.key = "dāñ" ∨ s.x.key = "dhāñ") ∧
      (Parses ⟨s.x,y⟩ .agent "śa" ∨ Parses ⟨s.x,y⟩ .agent "ṇa") := by
    simp [Granted,First,Protected,Middle,LastYa,Later,Grasping]
  constructor
  · rintro ⟨y,p,h,_,_⟩
    obtain ⟨g,hg,_⟩ := (derive_iff _ _ _ _).mp h
    obtain ⟨hp,hk,_⟩ := (source y).mp g
    exact ⟨hg,hp,hk⟩
  · rintro ⟨hg,hp,hk⟩
    let pre := s.x.companion.toList.map Element.dependent ++
      s.x.preverbs.map Element.preverb ++ [.base s.x.key none]
    cases c with
    | sarvadhatuka =>
      refine ⟨assemble s.x .agent "śa",⟨"ś","a",.sarvadhatuka,false⟩,
        (derive_iff _ _ _ _).mpr ⟨(source _).mpr ⟨hp,hk,.inl ?_⟩,hg,
          .intro .sha ⟨⟨pre,?_⟩,rfl,rfl,rfl,rfl⟩⟩,rfl,rfl⟩
      · exact (parses_iff _ _ _ _ _).mp rfl
      · simp [assemble,pre,label]
    | ardhadhatuka =>
      refine ⟨assemble s.x .agent "ṇa",⟨"ṇ","a",.ardhadhatuka,false⟩,
        (derive_iff _ _ _ _).mpr ⟨(source _).mpr ⟨hp,hk,.inr ?_⟩,hg,
          .intro .na ⟨⟨pre,?_⟩,rfl,rfl,rfl,rfl⟩⟩,rfl,rfl⟩
      · exact (parses_iff _ _ _ _ _).mp rfl
      · simp [assemble,pre,label]

/-! Whole-list controls use the readings of Certified.KrtFormation.
The additional nominal homonym and discards are structural tests. -/

private def sample (x : Input) (ns : List Nat := []) : Request :=
  ⟨x,[.nominal x.key,.verbal x.key,.other "discard"],[.verbal x.key],ns⟩

private def praise : Input :=
  {key := "stu",sounds := [.c "s",.c "t",.u],features := [.necessary]}

private def cut : Input :=
  {key := "lū",sounds := [.c "l",.longU],features := [.necessary]}

example :
    run needed ⟨praise,assemble praise .object "ṇyat"⟩ = true ∧
    derive (sample praise) =
      [((109,assemble praise .object "kyap"),⟨"kp","ya",.ardhadhatuka,true⟩)] ∧
    derive (sample cut) =
      [((125,assemble cut .object "ṇyat"),⟨"ṇt","ya",.ardhadhatuka,true⟩)] := by decide

private def hold (r : Referent) : Input := {key := "grah",meaning := r}

example :
    derive (sample (hold .house)) =
      [((144,assemble (hold .house) .agent "ka"),⟨"k","a",.ardhadhatuka,false⟩)] ∧
    derive (sample (hold .unspecified)) =
      [((143,assemble (hold .unspecified) .agent "ṇa"),⟨"ṇ","a",.ardhadhatuka,false⟩),
       ((143,assemble (hold .unspecified) .agent "ac"),⟨"c","a",.ardhadhatuka,false⟩)] := by decide

private def river : Input := {key := "ujjh",meaning := .river}

example :
    derive (sample river) =
      [((115,⟨.give,.agent,[.base "ujjh" (some "uddh"),.affix "kyap"]⟩),
         ⟨"kp","ya",.ardhadhatuka,true⟩)] ∧
    derive {sample river with candidates := [.nominal "ujjh"],kept := []} = [] ∧
    derive {sample river with kept := [.verbal "ujjh",.verbal "ujjh"]} = [] := by decide

private def speech : Input :=
  {key := "vad",companion := some (.nominal "brahman" 6)}

example :
    derive (sample speech) =
      [((106,assemble speech .action "kyap"),⟨"kp","ya",.ardhadhatuka,true⟩),
       ((106,assemble speech .action "yat"),⟨"t","ya",.ardhadhatuka,true⟩)] ∧
    derive (sample {speech with preverbs := ["pra"]}) = [] := by decide

private def moon : Input :=
  {key := "vas.dwell",companion := some (.particle "amā"),meaning := .time,
    features := [.jointlyDwelling,.sunAndMoon],transitive := false}

example :
    derive (sample moon) =
      [((122,assemble moon .locus "ṇyat" (some "vas")),⟨"ṇt","ya",.ardhadhatuka,true⟩),
       ((122,assemble moon .locus "ṇyat" (some "vās")),⟨"ṇt","ya",.ardhadhatuka,true⟩)] := by decide

private def dye : Input := {key := "rañj",features := [.artisan]}
private def rice : Input := {key := "hāk",meaning := .rice}

example :
    derive (sample dye [0]) =
      [((145,assemble dye .agent "ṣvun" (some "raj")),⟨"ṣn","aka",.ardhadhatuka,false⟩)] ∧
    derive (sample rice [0]) =
      [((148,assemble rice .agent "ṇyuṭ"),⟨"ṇṭ","ana",.ardhadhatuka,false⟩)] ∧
    derive (sample rice [1]) = [] := by decide

end Panini.Whole.GerundiveBranch
