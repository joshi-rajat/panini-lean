import Panini.Whole.AoristWitness
import Panini.Certified.ItMarkers

/-!
# How the two optional middle iṭ grants diverge

Ordinary unprefixed luṅ, third person with one counted controller.
Take vṛṅ (Dhātupāṭha 9.45, agent expressed) or transitive smṛ 'remember'
(patient expressed). Only the ordinary sic branch is requested. Thus the
singular patient is rejected when ciṇ wins. For the nonsingular patient
we follow the branch declining 6.4.62. We do not enumerate the independent
ciṇvat / vṛddhi alternative or the ciṇ forms. No other lexical overrides,
senses, prefixes, linked particles, Vedic options, accent or external sandhi.
The calendrical analysis is the ordinary past contrast of PastContext.

StudyStem took an aniṭ sic and AoristWitness supplied five seṭ entries.
Here the original lexical shape decides whether *the same* iṭ option
also admits lengthening. Both lengths block the jhal-initial kit grant.
Only the unaugmented path retains ṛ, and only before ta does this make
sic disappear. The order is observable in the contrast avṛta / avariṣṭa,
where short i belongs to the suffix, unlike short ṛ.

Kāśikā 7.2.38,42–43 lists avṛta, avariṣṭa, avarīṣṭa and
asmṛṣātām, asmariṣātām. The other cells below are predictions.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
* https://sanskritdocuments.org/doc_z_misc_major_works/dhatupatha.html
* 1.3.12–13 https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
* 3.2.110–111 https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
* 3.1.43–44,66 https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.62.htm
* 6.4.71 https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* 8.2.27 including Nyāsa https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.27.htm
* 8.3.57–59 https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
* 8.4.41 https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
-/

namespace Panini.Whole.LongAugment
open Batch Certified Grammar
open B018 (Vacana)
open B126 (Phone)

inductive Entry where
  | vr | smr
  deriving DecidableEq

def Entry.root : Entry → Retention.Root
  | .vr => {entry := .other, first := .v, rest := [.«ṛ»]}
  | .smr => {entry := .other, first := .s, rest := [.m,.«ṛ»]}

def Entry.raw (r : Entry) := r.root.tokens.map B175.code
def Entry.initial (r : Entry) := r.raw.dropLast

structure Input where
  entry : Entry
  count : Nat
  time : Tense.Calendar

def scene (x : Input) : PastContext.Input :=
  ⟨0,[],x.time,fun _ => ⟨.p x.entry.root.first,x.entry.root.rest.map Phone.p⟩⟩

def dated (x : Input) := (PastContext.select (scene x)).contains .aorist
def Date (x : Input) := Tense.Past x.time ∧ ¬ Tense.Earlier x.time

theorem dated_iff (x : Input) : dated x = true ↔ Date x := by
  rw [dated,List.contains_iff_mem,PastContext.select_iff,PastContext.Licensed]
  have no : ¬ PastContext.Linked (scene x) := by
    rintro ⟨l,r,h⟩
    cases l <;> cases h
  exact or_iff_right no

def series : ItMarkers.Selection := ⟨.series,.atmanepada⟩

def middle : Entry → Bool
  | .vr => ItMarkers.inherent ⟨[.marker (.c (.stop .velar .nasal))],series⟩
  | .smr => ItMarkers.nonAgent ⟨.karman,series⟩

theorem licensed (r : Entry) : middle r = true := by
  have ok : ItMarkers.middle series := .inl ⟨rfl,rfl⟩
  cases r with
  | vr => exact (ItMarkers.exactInherent.iff_spec _).mpr ⟨.inl (.head _),ok⟩
  | smr => exact (ItMarkers.exactNonAgent.iff_spec ⟨.karman,series⟩).mpr ⟨.inr (.inl rfl),ok⟩

def site (r : Entry) (n : Vacana) : PastStems.Input :=
  {root := .lex (if r = .vr then "vṛṅ" else "smṛ"),
   form := .vocalized (if r = .vr then [.c "v"] else [.c "s",.c "m"]) .rv [],
   gana := if r = .vr then .kri else .bhu,
   meaning := if r = .vr then .agent else .object, current := none,
   next := .lung (if middle r then .middle else .para) .third (StudyStem.num n)}

def placed (r : Entry) (n : Vacana) : PastStems.Input :=
  let w := (PastStems.trial (site r n) .cli).out
  {site r n with current := some w.slot, root := w.source, next := w.next}

def sign (r : Entry) (n : Vacana) : Option PastStems.Word :=
  let x := placed r n
  if PastStems.run PastStems.cli (PastStems.trial (site r n) .cli) &&
      !PastStems.run PastStems.cin (PastStems.trial x .cin) &&
      PastStems.run PastStems.sic (PastStems.trial x .sic)
  then some (PastStems.trial x .sic).out else none

def signed (r : Entry) (n : Vacana) := (PastStems.trial (placed r n) .sic).out

-- connects: Panini.Certified.ItMarkers | Panini.Certified.PastStems | priority | The lexical and patient grants reach the same middle row, where only the patient before ta displaces general sic.
theorem priority (r : Entry) (n : Vacana) :
    sign r n = if r = .smr ∧ n = .eka then none else some (signed r n) := by
  have a : PastStems.Cli (PastStems.trial (site r n) .cli) :=
    ⟨⟨_,.third,StudyStem.num n,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have b : PastStems.Sic (PastStems.trial (placed r n) .sic) :=
    ⟨⟨⟨_,.third,StudyStem.num n,rfl⟩,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have c : PastStems.run PastStems.cin (PastStems.trial (placed r n) .cin) = true ↔
      r = .smr ∧ n = .eka := by
    rw [PastStems.exactCin.iff_spec,PastStems.Cin]
    have g : PastStems.Gives (PastStems.trial (placed r n) .cin) .cin :=
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rw [and_iff_left g]
    change (some PastStems.Marker.cli = some .cli ∧
      PastStems.Following.lung (if middle r then .middle else .para) .third (StudyStem.num n) =
        .lung .middle .third .sg) ∧ PastStems.ActionOrObject (site r n) ↔ _
    rw [licensed]
    cases r <;> cases n <;> simp [PastStems.ActionOrObject,site,StudyStem.num]
  simp only [sign,(PastStems.exactCli.iff_spec _).mpr a,
    (PastStems.exactSic.iff_spec _).mpr b,Bool.true_and,Bool.and_true,
    Bool.not_eq_true',Bool.eq_false_iff,c,signed,ite_not]

inductive Quantity where
  | bare | short | long
  deriving DecidableEq

def Quantity.onset : Quantity → List Char
  | .bare => [] | .short => ['i'] | .long => ['I']

def initial (r : Entry) (w : PastStems.Word) (d : Quantity) : AugmentChoices.Query :=
  {root := String.mk r.raw, markers := if w.source = .lex "vṛṅ" then ['N'] else [],
   affix := if w.slot = .sic then .sic else .other,
   pada := match w.next with | .lung .middle .. => .atma | _ => .other,
   category := if StudyStem.ardha then .ardha else .other,
   onset := 's', out := if d = .bare then ['s'] else ['i','s']}

def permitted (r : Entry) (w : PastStems.Word) (d : Quantity) : Bool :=
  let q := initial r w d
  let z := {q with prior := .ordinary, out := d.onset ++ AugmentChoices.body q}
  (AugmentChoices.vrMiddleRun q || AugmentChoices.clusterRRun q) &&
    (d != .long || (q.out == ['i','s'] && AugmentChoices.vrLengthsRun z))

/-- The first test examines an unaugmented affix. Lengthening has
a distinct site, where a short augment must already have been licensed. -/
theorem insertion (r : Entry) (n : Vacana) (d : Quantity) :
    let q := initial r (signed r n) d
    (AugmentChoices.vrMiddleRun q || AugmentChoices.clusterRRun q) = true := by
  let q := initial r (signed r n) d
  have pre : AugmentChoices.MidSite q := by
    refine ⟨⟨rfl,?_,by change AugmentChoices.Val 's'; unfold AugmentChoices.Val; decide⟩,
      ?_,.inr rfl⟩
    · simp [q,initial,StudyStem.ardha_true]
    · change (match (site r n).next with
        | .lung .middle .. => AugmentChoices.Pada.atma | _ => .other) = .atma
      simp [site,licensed]
  have endings : AugmentChoices.Bare q ∨ AugmentChoices.Short q := by
    cases d
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
  rw [Bool.or_eq_true]
  cases r with
  | vr =>
    apply Or.inl
    apply (AugmentChoices.exactVrMiddle.iff_spec _).mpr
    exact ⟨pre,.inl ⟨rfl,.inl (.head _)⟩,endings⟩
  | smr =>
    apply Or.inr
    apply (AugmentChoices.exactClusterR.iff_spec _).mpr
    exact ⟨pre,⟨'s','m',['f'],rfl,by decide,by decide⟩,⟨['s','m'],rfl⟩,endings⟩

theorem lengthening (r : Entry) (n : Vacana) :
    let q := initial r (signed r n) .long
    AugmentChoices.vrLengthsRun {q with prior := .ordinary, out := ['I'] ++ AugmentChoices.body q} = true ↔ r = .vr := by
  let q := initial r (signed r n) .long
  let z := {q with prior := AugmentChoices.Prior.ordinary, out := ['I'] ++ AugmentChoices.body q}
  change AugmentChoices.vrLengthsRun z = true ↔ _
  rw [AugmentChoices.exactVrLengths.iff_spec,AugmentChoices.VrLengths]
  have group : AugmentChoices.VrGroup z ↔ r = .vr := by
    rw [← AugmentChoices.vrGroup_iff]
    cases r
    · exact iff_of_true rfl rfl
    · exact iff_of_false (by change false ≠ true; decide) (by decide)
  have atSite : AugmentChoices.Existing z := by
    refine ⟨rfl,?_,by change AugmentChoices.Val 's'; unfold AugmentChoices.Val; decide⟩
    simp [z,q,initial,StudyStem.ardha_true]
  have outside : z.lakara ≠ AugmentChoices.Lakara.lit := by
    change AugmentChoices.Lakara.other ≠ .lit
    decide
  exact ⟨fun h => group.mp h.2.2.1,fun h => ⟨atSite,outside,group.mpr h,.inr rfl⟩⟩

-- connects: Panini.Whole.StudyStem | Panini.Certified.AugmentChoices | permitted_iff | An ārdhadhātuka sic receives the insertion option on both stems, but the cluster grant alone cannot lengthen that augment.
theorem permitted_iff (r : Entry) (n : Vacana) (d : Quantity) :
    permitted r (signed r n) d = true ↔ d ≠ .long ∨ r = .vr := by
  unfold permitted
  simp only [insertion,Bool.true_and]
  cases d with
  | bare => exact iff_of_true rfl (.inl (by decide))
  | short => exact iff_of_true rfl (.inl (by decide))
  | long => simpa only [ne_eq,not_true_eq_false,false_or] using lengthening r n

def alternatives (r : Entry) (n : Vacana) :=
  (sign r n).toList.flatMap fun w => [Quantity.bare,.short,.long].filter (permitted r w)

theorem alternatives_eq (r : Entry) (n : Vacana) :
    alternatives r n = if r = .smr ∧ n = .eka then []
      else if r = .vr then [.bare,.short,.long] else [.bare,.short] := by
  rw [alternatives,priority]
  split
  · rfl
  · cases r <;> simp [List.filter_cons,permitted_iff]

structure Frame where
  entry : Entry
  number : Vacana
  quantity : Quantity
  deriving DecidableEq

def start (x : Input) : List (Vacana × Frame) :=
  if dated x then (Personal.number x.count).toList.flatMap fun n =>
    (alternatives x.entry n).map fun d => (n,⟨x.entry,n,d⟩)
  else []

def Admits (x : Input) (n : Vacana) : Prop :=
  Date x ∧ Personal.CountFits x.count n ∧ ¬ (x.entry = .smr ∧ n = .eka)

def Domain (x : Input) : Prop :=
  Date x ∧ 0 < x.count ∧ ¬ (x.entry = .smr ∧ x.count = 1)

def Issues (x : Input) (n : Vacana) (f : Frame) : Prop :=
  Admits x n ∧ f.entry = x.entry ∧ f.number = n ∧
    (f.quantity ≠ .long ∨ x.entry = .vr)

theorem alternatives_iff (r : Entry) (n : Vacana) (d : Quantity) :
    d ∈ alternatives r n ↔ ¬ (r = .smr ∧ n = .eka) ∧ (d ≠ .long ∨ r = .vr) := by
  rw [alternatives_eq]
  cases r <;> cases n <;> cases d <;> simp

-- connects: Panini.Whole.PastContext | Panini.Certified.AugmentChoices | start_iff | A dated, counted event reaches the surviving sic before either iṭ decision can be taken.
theorem start_iff (x : Input) (n : Vacana) (f : Frame) :
    (n,f) ∈ start x ↔ Issues x n f := by
  simp only [start,List.mem_ite_nil_right,dated_iff,List.mem_flatMap,
    Option.mem_toList,Option.mem_def,StudyStem.number_iff,List.mem_map,alternatives_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨h,_,k,_,⟨u,v⟩,rfl,rfl⟩
    exact ⟨⟨h,k,u⟩,rfl,rfl,v⟩
  · rcases f with ⟨e,m,d⟩
    rintro ⟨⟨h,k,u⟩,he,hm,v⟩
    change e = x.entry at he
    change m = n at hm
    subst e m
    exact ⟨h,n,k,d,⟨u,v⟩,rfl,rfl⟩

theorem admission (x : Input) : Domain x ↔ ∃ n, Admits x n := by
  constructor
  · rintro ⟨h,k,j⟩
    obtain ⟨n,hn⟩ := (StudyStem.has_number _).mp k
    exact ⟨n,h,hn,by rintro ⟨a,rfl⟩; exact j ⟨a,hn⟩⟩
  · rintro ⟨n,h,hn,j⟩
    refine ⟨h,(StudyStem.has_number _).mpr ⟨n,hn⟩,?_⟩
    rintro ⟨a,b⟩
    apply j
    refine ⟨a,?_⟩
    have k := (StudyStem.number_iff ..).mpr hn
    rw [b] at k
    exact Option.some.inj k.symm

def opening : Pass Input Vacana Frame where
  accepts := Domain
  allows := Issues
  run := start
  checked := start_iff
  progress x := by
    rw [admission]
    constructor
    · rintro ⟨n,h⟩
      exact ⟨n,⟨x.entry,n,.bare⟩,h,rfl,rfl,.inl (by simp)⟩
    · rintro ⟨n,_,h,_⟩
      exact ⟨n,h⟩

/-! The onset is tested after the insertion decision. -/

def request (r : Entry) (d : Quantity) : Retention.Request :=
  {left := [some r.root], suffix := .sic, result := .asK,
   front := if d.onset.isEmpty then .ordinary .s else .itAugment,
   markers := [.c], pada := some .atmane}

def kit (r : Entry) (d : Quantity) := Retention.finite Retention.finalR [.asK] (request r d)

theorem kit_iff (r : Entry) (d : Quantity) : kit r d = true ↔ d = .bare := by
  rw [kit,Retention.exactFinalR.iff_spec,Retention.finiteSpec]
  constructor
  · rintro ⟨_,⟨_,⟨x,h,_⟩,_⟩,_⟩
    cases d <;> first | rfl | cases h
  · rintro rfl
    refine ⟨⟨[],r.root,rfl,?_⟩,⟨.inr rfl,⟨.s,rfl,by decide⟩,rfl⟩,rfl⟩
    cases r
    · exact ⟨[.v],.«ṛ»,rfl,rfl⟩
    · exact ⟨[.s,.m],.«ṛ»,rfl,rfl⟩

def trial (r : Entry) (d : Quantity) : VerbAlternation.Site :=
  {left := r.initial, trial := 'f', right := [],
   a := {cls := if StudyStem.ardha then .ardha else .other,
         marks := if kit r d then [.k] else [], text := d.onset ++ ['s']},
   out := r.initial ++ B175.guna 'f'}

def grade (r : Entry) (d : Quantity) :=
  if VerbAlternation.regularRun (trial r d) then (trial r d).out else r.raw

-- connects: Panini.Certified.Retention | Panini.Certified.VerbAlternation | grade_eq | Bare s alone keeps kit and final ṛ. Either iṭ onset restores ordinary ar.
theorem grade_eq (r : Entry) (d : Quantity) :
    grade r d = if d = .bare then r.raw else r.initial ++ ['a','r'] := by
  have graded : VerbAlternation.Graded (trial r d) :=
    ⟨['a','r'],.inr (.inr (.inl ⟨.inl rfl,rfl⟩)),rfl⟩
  have ready : VerbAlternation.regularRun (trial r d) = true ↔ d ≠ .bare := by
    rw [VerbAlternation.exactRegular.iff_spec,VerbAlternation.Regular,and_iff_left graded]
    cases d <;> simp [VerbAlternation.Free,VerbAlternation.Verbal,trial,kit_iff,StudyStem.ardha_true]
  by_cases h : d = .bare
  · rw [grade,if_neg (fun k => (ready.mp k) h),if_pos h]
  · rw [grade,if_pos (ready.mpr h),if_neg h]
    rfl

def base (r : Entry) (d : Quantity) : List Phone :=
  (r.root.tokens.dropLast.map Phone.p) ++
    (if d = .bare then [.p .«ṛ»] else [.p .a,.p .r])

def readBase (r : Entry) (d : Quantity) : Option (List Phone) :=
  (StudyStem.decodeHost (grade r d)).map fun h => h.first :: h.tail

theorem readBase_eq (r : Entry) (d : Quantity) : readBase r d = some (base r d) := by
  rw [readBase,grade_eq]
  cases r <;> cases d <;> rfl

def Quantity.phones : Quantity → List Phone
  | .bare => [] | .short => [.p .i] | .long => [.ii]

theorem same_segment (d : Quantity) : d.phones.map PastContext.code = d.onset := by
  cases d <;> rfl

/-- B186.Before.it records the provenance used in the 8.2.27 test.
The test uses only the distinction between suffix and aṅga. The vowel
for spelling and ṣatva stays in Quantity.phones at its actual length. -/
def before (stem : List Phone) (d : Quantity) : Option B186.Before :=
  let xs := stem.map AoristWitness.oldPhone
  if d = .bare then xs.getLast?.map fun y => .anga xs.dropLast y
  else some (.it xs)

def survives (stem : List Phone) (d : Quantity) (ts : List Phone) : Option Bool :=
  (before stem d).map fun b => AoristWitness.survives b ts

theorem bare_survives (xs : B186.Form) (n : Vacana) :
    AoristWitness.survives (.anga xs (.basic .«ṛ»)) (StudyStem.after n) =
      decide (n ≠ .eka) := by
  have cut (y : B186.Phone) (ys : B186.Form) :
      AoristWitness.loss (.anga xs (.basic .«ṛ»)) y ys = true ↔ y.base ∈ decode .jh 14 := by
    rw [AoristWitness.loss,FinalConsonants.exactShort.iff_spec]
    refine ⟨fun h => ?_,fun h => ⟨rfl,⟨xs,.«ṛ»,y,ys,rfl,rfl,by decide,h⟩,rfl⟩⟩
    rcases h.2.1 with ⟨_,_,_,_,_,e,_,k⟩
    cases e
    exact k
  cases n <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [StudyStem.after,AoristWitness.survives,Bool.not_eq_true',Bool.eq_false_iff,Ne,cut] <;>
    decide

-- connects: Panini.Whole.AoristWitness | Panini.Certified.FinalConsonants | survives_eq | In the unaugmented branch the exposed short vowel belongs to the stem and permits sic loss before ta.
theorem survives_eq (r : Entry) (d : Quantity) (n : Vacana) :
    survives (base r d) d (StudyStem.after n) =
      some (decide (¬ (d = .bare ∧ n = .eka))) := by
  cases d with
  | bare =>
    have h : before (base r .bare) .bare =
        some (.anga (r.root.tokens.dropLast.map B186.Phone.basic) (.basic .«ṛ»)) := by
      cases r <;> rfl
    simp [survives,h,bare_survives]
  | short | long =>
    simp [survives,before,(AoristWitness.loss_iff _ n).1]

def audible (r : Entry) (d : Quantity) := base r d ++ d.phones

theorem contact (r : Entry) (d : Quantity) (n : Vacana) :
    StudyStem.soundEnd (StudyStem.sibilant (audible r d) (StudyStem.after n))
      (StudyStem.after n) = StudyStem.finalPhones n := by
  have sharp : StudyStem.sibilant (audible r d) (StudyStem.after n) = .«ṣ» := by
    rw [StudyStem.sharp_iff,← Retroflexion.governs_iff]
    cases r <;> cases d <;> rfl
  have h := StudyStem.ending_eq ⟨.substitute,n,false⟩
  rw [StudyStem.sharp] at h
  rw [sharp]
  exact h

def render (f : Frame) : Option (Bool × String) := do
  let stem ← readBase f.entry f.quantity
  let ps := stem ++ f.quantity.phones
  let ts ← StudyStem.tail ps f.number
  let kept ← survives stem f.quantity ts
  let ending := if kept then StudyStem.soundEnd (StudyStem.sibilant ps ts) ts else ts
  let text ← Derivation.AoristOverrides.finish .ordinary "" (String.mk ((ps ++ ending).map PastContext.code))
  return (kept,text)

/-! The independent description is in IAST. It mentions neither the
SLP1 spelling of a suffix nor the tests for kit, guṇa, lopa or ṣatva. -/
def initialText : Entry → String
  | .vr => "av" | .smr => "asm"

def Word (r : Entry) (n : Vacana) : Quantity → String
  | .bare => initialText r ++ "ṛ" ++ (if n = .eka then "ta" else StudyStem.endingText n)
  | .short => initialText r ++ "ari" ++ StudyStem.endingText n
  | .long => initialText r ++ "arī" ++ StudyStem.endingText n

def Kept (f : Frame) : Prop := ¬ (f.quantity = .bare ∧ f.number = .eka)

def retained (f : Frame) := decide (¬ (f.quantity = .bare ∧ f.number = .eka))

-- connects: Panini.Whole.StudyStem | Panini.Derivation.AoristOverrides | render_eq | The surviving s meets the actual ending, then the ordinary past augment and transliterator finish the graded word.
theorem render_eq (f : Frame) :
    render f = some (retained f,Word f.entry f.number f.quantity) := by
  simp only [render,readBase_eq,Option.bind_eq_bind,Option.some_bind,StudyStem.tail_eq,survives_eq]
  change (do
    let ending := if retained f then
      StudyStem.soundEnd (StudyStem.sibilant (audible f.entry f.quantity) (StudyStem.after f.number))
        (StudyStem.after f.number) else StudyStem.after f.number
    let text ← Derivation.AoristOverrides.finish .ordinary ""
      (String.mk ((audible f.entry f.quantity ++ ending).map PastContext.code))
    pure (retained f,text)) = _
  rw [contact]
  rcases f with ⟨r,n,d⟩
  cases r <;> cases n <;> cases d <;> rfl

def closing : Pass Frame Bool String where
  accepts _ := True
  allows f k s := (k = true ↔ Kept f) ∧ s = Word f.entry f.number f.quantity
  run f := (render f).toList
  checked := by
    intro f k s
    have h : (k = true ↔ Kept f) ↔ k = retained f := by
      rw [Bool.eq_iff_iff (a := k) (b := retained f)]
      simp only [retained,Kept,decide_eq_true_eq]
    simp [render_eq,h]
  progress := by
    intro f
    exact iff_of_true trivial ⟨retained f,_,by simp only [retained,Kept,decide_eq_true_eq],rfl⟩

theorem feeds : opening.Feeds closing := fun _ _ _ _ => trivial

def grammar := opening.chain closing feeds

theorem trace_iff (x : Input) (n : Vacana) (f : Frame) (k : Bool) (w : String) :
    ((n,f,k),w) ∈ grammar.run x ↔ Issues x n f ∧ (k = true ↔ Kept f) ∧
      w = Word f.entry f.number f.quantity :=
  grammar.checked x (n,f,k) w

def Reading (x : Input) (w : String) : Prop :=
  ∃ n, Admits x n ∧ (w = Word x.entry n .bare ∨ w = Word x.entry n .short ∨
    (x.entry = .vr ∧ w = Word x.entry n .long))

theorem continues {x : Input} {n : Vacana} {f : Frame} (h : (n,f) ∈ start x) :
    ∃ k w, ((n,f,k),w) ∈ grammar.run x := opening.continues closing feeds h

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.Retention | output_iff | The lexical length option survives as an extra surface form, while the shared bare option alone prevents guṇa and exposes ṛ to the loss test.
theorem output_iff (x : Input) (w : String) : w ∈ grammar.outputs x ↔ Reading x w := by
  rw [grammar.realizes]
  change (∃ p : Vacana × Frame × Bool, Issues x p.1 p.2.1 ∧
    (p.2.2 = true ↔ Kept p.2.1) ∧ w = Word p.2.1.entry p.2.1.number p.2.1.quantity) ↔ _
  constructor
  · rintro ⟨⟨n,⟨r,m,d⟩,k⟩,⟨h,hr,hm,ok⟩,_,hw⟩
    change r = x.entry at hr
    change m = n at hm
    subst r m
    refine ⟨n,h,?_⟩
    cases d with
    | bare => exact .inl hw
    | short => exact .inr (.inl hw)
    | long => exact .inr (.inr ⟨ok.resolve_left (fun h => h rfl),hw⟩)
  · rintro ⟨n,h,a⟩
    have build (d : Quantity) (ok : d ≠ .long ∨ x.entry = .vr)
        (hw : w = Word x.entry n d) :
        ∃ p : Vacana × Frame × Bool, Issues x p.1 p.2.1 ∧
          (p.2.2 = true ↔ Kept p.2.1) ∧ w = Word p.2.1.entry p.2.1.number p.2.1.quantity := by
      let f : Frame := ⟨x.entry,n,d⟩
      exact ⟨(n,f,retained f),⟨h,rfl,rfl,ok⟩,by simp only [retained,Kept,decide_eq_true_eq],hw⟩
    rcases a with ha|hb|⟨hr,hc⟩
    · exact build .bare (.inl (by decide)) ha
    · exact build .short (.inl (by decide)) hb
    · exact build .long (.inr hr) hc

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  rw [admission]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨_,(output_iff ..).mpr ⟨n,h,.inl rfl⟩⟩
  · rintro ⟨w,h⟩
    obtain ⟨n,k,_⟩ := (output_iff ..).mp h
    exact ⟨n,k⟩

/-- A fixed chain of two passes, one number and at most three
quantities. The finite calendar scan has no dependency on the outputs. -/
theorem rows (x : Input) (n : Vacana) (h : Admits x n) :
    grammar.outputs x =
      (if x.entry = .vr then [Word x.entry n .bare,Word x.entry n .short,Word x.entry n .long]
       else [Word x.entry n .bare,Word x.entry n .short]) := by
  rw [grammar,Pass.outputs_chain]
  simp only [Pass.outputs,opening,closing,start,(dated_iff _).mpr h.1,if_true,
    (StudyStem.number_iff ..).mpr h.2.1,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,alternatives_eq,if_neg h.2.2]
  split <;> simp [render_eq,Pass.outputs]

theorem bound (x : Input) : (grammar.outputs x).length ≤ 3 ∧ (grammar.outputs x).Nodup := by
  by_cases h : Domain x
  · obtain ⟨n,hn⟩ := (admission x).mp h
    rw [rows x n hn]
    cases x.entry <;> cases n <;> decide
  · have nil : grammar.outputs x = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun w hw => h ((progress x).mpr ⟨w,hw⟩)
    simp [nil]

private def today (r : Entry) (c : Nat) : Input :=
  ⟨r,c,⟨100,70,80,⟨79,some 4⟩,[]⟩⟩

theorem cited :
    grammar.outputs (today .vr 1) = ["avṛta","avariṣṭa","avarīṣṭa"] ∧
    grammar.outputs (today .smr 2) = ["asmṛṣātām","asmariṣātām"] := by decide

theorem predictions :
    grammar.outputs (today .vr 2) = ["avṛṣātām","avariṣātām","avarīṣātām"] ∧
    grammar.outputs (today .smr 4) = ["asmṛṣata","asmariṣata"] := by decide

theorem controls :
    "avṛṣṭa" ∉ grammar.outputs (today .vr 1) ∧
    "avarita" ∉ grammar.outputs (today .vr 1) ∧
    "asmarīṣātām" ∉ grammar.outputs (today .smr 2) ∧
    grammar.outputs (today .smr 1) = [] ∧
    grammar.outputs (today .vr 0) = [] ∧
    grammar.outputs {today .vr 1 with time := ⟨100,70,80,⟨30,some 4⟩,[]⟩} = [] := by decide

end Panini.Whole.LongAugment
