import Panini.Whole.Pass
import Panini.Certified.Fitness
import Panini.Certified.FirstMembers

/-!
# Locative taddhitas from an interpreted expression to a marked stem

The interface takes the analyst's lexical key, use, case and intended
relation. A fitness request includes the inventory used for 4.4.99.
A shared-compound request gives the *unshortened* key and final member.
The caller does not select a rule, an abbreviated base, or an accent.

The scope is the conventional derivative branch of 4.4.98–112 on the
keys in fitKeys and PlaceScope, plus samāna with tīrtha or udara.
The finite vocabulary keeps the spelling operations within the worked
domains of B092.spell and B093.realize. The two latter compounds start
from 4.4.107–108, with yat in prospect. At the next pass 6.3.87–88
choose the first member. Only sa + udara then feeds the ya of 4.4.109.
The two a + u junctions are normalized to o here. No general sandhi,
gender, inflection, unrecorded accent, competing Vedic shortening
under 6.3.84 or older competing bhava derivations are inferred. Failure means outside this analysis.

Kāśikā on the change of meaning after sabhā, the two pariṣad affixes,
the scope of chandasi and the *prior* shortening under 4.4.109
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
Kāśikā on 6.3.87–88 and the intended yat
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
Nyāsa on benefit as the sole conventional reading of pratijana and
sarvajana, following Certified.Fitness
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.99.htm
-/

namespace Panini.Whole.Worthy

open Batch Certified Fitness
open B093 (Affix Form)

inductive Request where
  | fitness (x : Assessment)
  | shared (b : Base) (s : Shared)
  | occurrence (x : Location)

inductive Ground where
  | general | exception | each | school | womb
  deriving DecidableEq

/-- Keep the unshortened input and the prospective outer suffix together.
The default fitness yat uses the older spelling routine (e.g. karman). -/
inductive Pending where
  | defaultFit (word : String)
  | personal (word : String)
  | marked (word : String) (a : Affix)
  | sameBase (base : Base) (outer : Affix)

abbrev Proposal := Ground × Pending

def fitKeys := ["sāman", "karman", "śaraṇa", "pratijana", "sarvajana", "saṃyuga",
  "bhakta", "pariṣad", "kathā", "vikathā", "guḍa", "kulmāṣa", "saktu",
  "pathin", "atithi", "vasati", "svapati", "sabhā"]

def placeKeys := ["megha", "vidyut", "nadī", "veśanta", "himavat"]

def PlaceScope (x : Location) :=
  x.base.word ∈ placeKeys ∨ (x.base.word = "pāthas" ∧ x.value = .middleSpace)

private theorem issued {I O : Type} [DecidableEq O] {ref : String}
    {build : I → List O} {spec : Query I O → Prop}
    (law : RuleExact ref (run build) spec) (x : I) (y : O) :
    y ∈ build x ↔ spec ⟨x,y⟩ :=
  (run_iff build ⟨x,y⟩).symm.trans (law.iff_spec _)

/-! The two sets of stronger grounds are distinct. A lexical grant for
fitness can never count against the occurrence default, or vice versa. -/

def fitOffers (x : Assessment) :=
  exceptional ["bhakta"] [.«ṇa»] x ++
  exceptional ["pariṣad"] [.«ṇya»,.«ṇa»] x ++
  exceptional stories [.«ṭhak»] x ++ exceptional sugarList [.«ṭhañ»] x ++
  provisions x ++ assembly .ordinary x ++ assembly .vedic x

def FitException (x : Assessment) (a : Affix) :=
  riceSpec ⟨x,a⟩ ∨ councilSpec ⟨x,a⟩ ∨ storiesSpec ⟨x,a⟩ ∨ sugarSpec ⟨x,a⟩ ∨
  provisionsSpec ⟨x,a⟩ ∨ assemblySpec ⟨x,a⟩ ∨ vedicAssemblySpec ⟨x,a⟩

theorem fitOffers_iff (x : Assessment) (a : Affix) :
    a ∈ fitOffers x ↔ FitException x a := by
  simp only [fitOffers, List.mem_append, issued exactRice, issued exactCouncil,
    issued exactStories, issued exactSugar, issued exactProvisions, issued exactAssembly,
    issued exactVedicAssembly, FitException, or_assoc]

def placeOffers (x : Location) :=
  atmosphere x ++ onTerms ["veśanta","himavat"] [.«aṇ»] x

def PlaceException (x : Location) (a : Affix) :=
  atmosphereSpec ⟨x,a⟩ ∨ mountainSpec ⟨x,a⟩

theorem placeOffers_iff (x : Location) (a : Affix) :
    a ∈ placeOffers x ↔ PlaceException x a := by
  simp only [placeOffers, List.mem_append, issued exactAtmosphere,
    issued exactMountain, PlaceException]

/-- The entire stronger stratum survives. In particular a nonempty
list is never collapsed to its head. -/
def prefer (w : String) (xs : List Affix) (fallback : Pending) : List Proposal :=
  if xs.isEmpty then [(.general,fallback)]
  else xs.map fun a => (.exception,.marked w a)

def Winner (w : String) (strong : Affix → Prop) (fallback : Pending) (p : Proposal) :=
  (∃ a, strong a ∧ (.exception, Pending.marked w a) = p) ∨
  ((¬ ∃ a, strong a) ∧ (.general, fallback) = p)

private theorem prefer_iff (w : String) (xs : List Affix) (strong : Affix → Prop)
    (ok : ∀ a, a ∈ xs ↔ strong a) (d : Pending) (p : Proposal) :
    p ∈ prefer w xs d ↔ Winner w strong d p := by
  unfold Winner
  simp only [← ok]
  cases xs with
  | nil => simp [prefer, eq_comm]
  | cons a as =>
    have nonempty : ∃ b, b ∈ a :: as := ⟨a, by simp⟩
    simp only [prefer, List.isEmpty_cons, Bool.false_eq_true, if_false, List.mem_map,
      nonempty, not_true_eq_false, false_and, or_false]

private theorem hasWinner (w : String) (strong : Affix → Prop) (d : Pending) :
    ∃ p, Winner w strong d p := by
  by_cases h : ∃ a, strong a
  · obtain ⟨a,ha⟩ := h
    exact ⟨_, Or.inl ⟨a,ha,rfl⟩⟩
  · exact ⟨_, Or.inr ⟨h,rfl⟩⟩

/-- A missing reading in pratijanādi cannot re-enter through 4.4.98.
The other fitness exceptions compete only *after* the scope of sādhu
has been checked. Occurrence first needs the Vedic locative grant. -/
def propose : Request → List Proposal
  | .fitness x =>
    if x.base.word ∈ fitKeys then
      if x.base.word ∈ perPerson then
        give (run perPersonGrant ⟨x,.khanj⟩) [(.each,.personal x.base.word)]
      else
        give (run regular ⟨x,.yat⟩)
          (prefer x.base.word (fitOffers x) (.defaultFit x.base.word))
    else []
  | .occurrence x =>
    give ((placeKeys.contains x.base.word ||
      (x.base.word == "pāthas" && x.value == .middleSpace)) &&
      run (localGrant (fun _ => true) [.yat]) ⟨x,.yat⟩)
      (prefer x.base.word (placeOffers x) (.marked x.base.word .yat))
  | .shared b s =>
    (give (b.lastMember == some "tīrtha")
      (common "samānatīrtha" (.residence .teacher) .yat (b,s))).map
        (fun f => (.school, .sameBase b f.affix)) ++
    (give (b.lastMember == some "udara")
      (common "samānodara" .gestation .yat (b,s))).map
        (fun f => (.womb, .sameBase b f.affix))

def Pupil (b : Base) (s : Shared) :=
  b.lastMember = some "tīrtha" ∧ Named .loc b ∧ b.word = "samānatīrtha" ∧
  s = .residence .teacher

def Sibling (b : Base) (s : Shared) :=
  b.lastMember = some "udara" ∧ Named .loc b ∧ b.word = "samānodara" ∧
  s = .gestation

/-- Admissibility of the intended sense is tested before suffix selection.
The inventory is supplied except on the two benefit-only lexical entries. -/
def PersonalSense (x : Assessment) :=
  Named .loc x.base ∧ x.base.word ∈ perPerson ∧ x.sense ∈ acceptedReadings x ∧
  ((x.sense = .skilled ∨ x.sense = .suitable) ∨
   (x.sense = .beneficial ∧ ∀ s ∈ acceptedReadings x, s = .beneficial))

private theorem personalSense_iff (x : Assessment) :
    perPersonSpec ⟨x,.khanj⟩ ↔ PersonalSense x := by
  simp [perPersonSpec, PersonalSense]

def Supports : Request → Proposal → Prop
  | .fitness x, p =>
    x.base.word ∈ fitKeys ∧
    (if x.base.word ∈ perPerson then
      PersonalSense x ∧ p = (.each,.personal x.base.word)
    else Qualified x ∧ Winner x.base.word (FitException x) (.defaultFit x.base.word) p)
  | .occurrence x, p =>
    PlaceScope x ∧ Located x ∧
      Winner x.base.word (PlaceException x) (.marked x.base.word .yat) p
  | .shared b s, p =>
    (Pupil b s ∧ (.school, Pending.sameBase b .yat) = p) ∨
    (Sibling b s ∧ (.womb, Pending.sameBase b .yat) = p)

def Eligible : Request → Prop
  | .fitness x =>
    x.base.word ∈ fitKeys ∧
      (if x.base.word ∈ perPerson then PersonalSense x else Qualified x)
  | .occurrence x => PlaceScope x ∧ Located x
  | .shared b s => Pupil b s ∨ Sibling b s

theorem propose_iff (q : Request) (p : Proposal) :
    p ∈ propose q ↔ Supports q p := by
  cases q with
  | fitness x =>
    by_cases k : x.base.word ∈ fitKeys
    · by_cases v : x.base.word ∈ perPerson
      · simp [propose, Supports, k, v, give_iff, exactEach.iff_spec, personalSense_iff]
      · simp only [propose, Supports, k, v, if_true, if_false, give_iff, true_and,
          exactFitness.iff_spec, regularSpec, and_true,
          prefer_iff _ _ _ (fitOffers_iff x)]
    · simp [propose, Supports, k]
  | occurrence x =>
    simp [propose, Supports, give_iff, exactBhava.iff_spec, generalSpec,
      prefer_iff _ _ _ (placeOffers_iff x), PlaceScope, and_assoc]
  | shared b s =>
    simp [propose, Supports, List.mem_map, give_iff, issued exactStudent,
      issued exactFull, studentSpec, fullSpec, Pupil, Sibling, and_assoc]

theorem eligible_iff (q : Request) : Eligible q ↔ ∃ p, Supports q p := by
  cases q with
  | fitness x =>
    by_cases h : x.base.word ∈ perPerson
    · simp [Eligible, Supports, h]
    · simp [Eligible, Supports, h, -Prod.exists, hasWinner]
  | occurrence x => simp [Eligible, Supports, -Prod.exists, hasWinner]
  | shared b s => simp [Eligible, Supports, exists_or]

def choose : Pass Request Ground Pending where
  accepts := Eligible
  allows q t d := Supports q (t,d)
  run := propose
  checked q t d := propose_iff q (t,d)
  progress q := by simpa only [Prod.exists] using eligible_iff q

/-! ## Realization

B093 has no constructor for khañ, so keep it distinct. A marked form
records the technical suffix as well as the accent information. -/

inductive Stem where
  | khanj (spelling : String)
  | marked (f : Form)
  deriving DecidableEq

inductive Edit where
  | plain | retain | shorten
  deriving DecidableEq

abbrev Product := Edit × Stem

def frame (b : Base) (a : Affix) : FirstMembers.Frame :=
  { left := "samāna", right := b.lastMember.getD "",
    outer := if a = .yat then "yat" else "", vedic := b.register == .vedic }

def inSchool (b : Base) (a : Affix) :=
  FirstMembers.form "samāna" (FirstMembers.inYat "tīrtha") "sa" false
    ⟨frame b a,"sa"⟩

def inWomb (b : Base) (a : Affix) (left : String) :=
  FirstMembers.form "samāna" (FirstMembers.inYat "udara") "sa" true
    ⟨frame b a,left⟩

private theorem school_iff (b : Base) (a : Affix) :
    inSchool b a ↔ a = .yat ∧ b.lastMember = some "tīrtha" := by
  rw [inSchool, FirstMembers.exactSchool.iff_spec]
  cases h : b.lastMember <;> by_cases ha : a = .yat <;>
    simp [FirstMembers.School, FirstMembers.Takes, FirstMembers.Inside, frame, ha, h]

private theorem womb_iff (b : Base) (a : Affix) (left : String) :
    inWomb b a left ↔ (left = "sa" ∨ left = "samāna") ∧
      a = .yat ∧ b.lastMember = some "udara" := by
  rw [inWomb, FirstMembers.exactWomb.iff_spec]
  cases h : b.lastMember <;> by_cases ha : a = .yat <;>
    simp [FirstMembers.Womb, FirstMembers.Allows, FirstMembers.Inside, frame, ha, h]

/-- Only applied to sa and samāna, both ending in a. -/
def withUdara (left : String) := left.dropRight 1 ++ "odara"

def sharedForms (b : Base) (a : Affix) : List Product :=
  give (nameAt .loc b) (
    give (inSchool b a)
      [(.shorten,.marked (B093.realize ("sa" ++ "tīrtha") a))] ++
    give (inWomb b a "samāna")
      [(.retain,.marked (B093.realize (withUdara "samāna") a))] ++
    give (inWomb b a "sa")
      ((common "sodara" .gestation .ya ({b with word := withUdara "sa"},.gestation)).map
        (fun f => (.shorten, .marked f))))

def pupilStem := Stem.marked ⟨.yat,"satīrthya",.unspecified⟩
def fullStem := Stem.marked ⟨.yat,"samānodarya",.highOnO⟩
def shortStem := Stem.marked ⟨.ya,"sodarya",.finalHigh⟩

def SharedProduct (b : Base) (a : Affix) (y : Product) :=
  Named .loc b ∧ a = .yat ∧
  ((b.lastMember = some "tīrtha" ∧ y = (.shorten,pupilStem)) ∨
   (b.lastMember = some "udara" ∧ (y = (.retain,fullStem) ∨ y = (.shorten,shortStem))))

theorem sharedForms_iff (b : Base) (a : Affix) (y : Product) :
    y ∈ sharedForms b a ↔ SharedProduct b a y := by
  have school : Stem.marked (B093.realize "satīrtha" .yat) = pupilStem := by decide
  have full : Stem.marked (B093.realize (withUdara "samāna") .yat) = fullStem := by decide
  have short : withUdara "sa" = "sodara" := by decide
  have same : Named .loc {b with word := "sodara"} ↔ Named .loc b := Iff.rfl
  by_cases ha : a = .yat
  · subst a
    simp [sharedForms, give_iff, named_iff, school_iff, womb_iff, List.mem_map,
      issued exactShort, shortSpec, school, full, short, same, SharedProduct, shortStem]
    intro n
    simp [n, and_or_left, eq_comm]
  · simp [sharedForms, give_iff, SharedProduct, school_iff, womb_iff, ha]

def spelling : Pending → List Product
  | .defaultFit w => [(.plain,.marked ⟨.yat,B092.spell w .yat,.unspecified⟩)]
  | .personal w => [(.plain,.khanj (B092.spell w .khanj))]
  | .marked w a => [(.plain,.marked (B093.realize w a))]
  | .sameBase b a => sharedForms b a

def Realizes : Pending → Product → Prop
  | .defaultFit w, y => y = (.plain,.marked ⟨.yat,B092.spell w .yat,.unspecified⟩)
  | .personal w, y => y = (.plain,.khanj (B092.spell w .khanj))
  | .marked w a, y => y = (.plain,.marked (B093.realize w a))
  | .sameBase b a, y => SharedProduct b a y

def Prepared : Pending → Prop
  | .sameBase b a =>
    Named .loc b ∧ a = .yat ∧ (b.lastMember = some "tīrtha" ∨ b.lastMember = some "udara")
  | _ => True

def finish : Pass Pending Edit Stem where
  accepts := Prepared
  allows d e o := Realizes d (e,o)
  run := spelling
  checked := by
    intro d e o
    cases d <;> simp only [spelling, Realizes, List.mem_singleton, sharedForms_iff]
  progress := by
    intro d
    cases d <;> simp [Prepared, Realizes, SharedProduct, exists_or, and_or_left]

private theorem winner_prepared {w : String} {strong : Affix → Prop}
    {fallback : Pending} {p : Proposal} (good : Prepared fallback)
    (h : Winner w strong fallback p) : Prepared p.2 := by
  rcases h with ⟨a,_,rfl⟩ | ⟨_,rfl⟩
  · trivial
  · exact good

theorem handoff : choose.Feeds finish := by
  intro q t d h
  change Supports q (t,d) at h
  change Prepared d
  cases q with
  | fitness x =>
    simp only [Supports] at h
    split at h
    · have hd : d = .personal x.base.word := congrArg Prod.snd h.2.2
      rw [hd]
      trivial
    · exact winner_prepared (by trivial) h.2.2
  | occurrence x => exact winner_prepared (by trivial) h.2.2
  | shared b s =>
    rcases h with ⟨⟨hl,hn,_,_⟩,eq⟩ | ⟨⟨hl,hn,_,_⟩,eq⟩
    · cases eq
      exact ⟨hn,rfl,Or.inl hl⟩
    · cases eq
      exact ⟨hn,rfl,Or.inr hl⟩

/-- Two acyclic passes. The first tests finite lexical lists, traverses
the supplied sense inventory, and enumerates the stronger grants.
The second uses a bounded set of member edits and terminating string
operations. There is no repeated attempt at the shortened branch. -/
def pipeline := choose.chain finish handoff

abbrev Path := Ground × Pending × Edit

theorem history_iff (q : Request) (h : Path) (o : Stem) :
    (h,o) ∈ pipeline.run q ↔
      Supports q (h.1,h.2.1) ∧ Realizes h.2.1 (h.2.2,o) :=
  pipeline.checked q h o

theorem no_lost_branch {q : Request} {g : Ground} {d : Pending}
    (h : (g,d) ∈ propose q) :
    ∃ e o, ((g,d,e),o) ∈ pipeline.run q :=
  choose.continues finish handoff h

theorem productive (q : Request) : Eligible q ↔ pipeline.run q ≠ [] :=
  pipeline.productive q

def derive (q : Request) := pipeline.outputs q

-- connects: Panini.Certified.Fitness | Panini.Certified.FirstMembers | complete | Only surviving locative proposals reach the spelling pass, including the outer yat which licenses the member edits.
theorem complete (q : Request) (o : Stem) :
    o ∈ derive q ↔ ∃ p : Proposal, Supports q p ∧ ∃ e, Realizes p.2 (e,o) := by
  rw [derive, pipeline.realizes]
  constructor
  · rintro ⟨⟨g,d,e⟩,h,k⟩
    exact ⟨(g,d),h,e,k⟩
  · rintro ⟨⟨g,d⟩,h,e,k⟩
    exact ⟨(g,d,e),h,k⟩

/-! ## Evidential characterizations with all intermediate data hidden -/

private theorem winner_stem (w : String) (strong : Affix → Prop) (d : Pending)
    (o : Stem) :
    (∃ p : Proposal, Winner w strong d p ∧ ∃ e, Realizes p.2 (e,o)) ↔
    (∃ a, strong a ∧ o = .marked (B093.realize w a)) ∨
    ((¬ ∃ a, strong a) ∧ ∃ e, Realizes d (e,o)) := by
  constructor
  · rintro ⟨p,h,e,r⟩
    rcases h with ⟨a,ha,rfl⟩ | ⟨n,rfl⟩
    · exact Or.inl ⟨a,ha,congrArg Prod.snd r⟩
    · exact Or.inr ⟨n,e,r⟩
  · rintro (⟨a,ha,rfl⟩ | ⟨n,e,r⟩)
    · exact ⟨_,Or.inl ⟨a,ha,rfl⟩,.plain,rfl⟩
    · exact ⟨_,Or.inr ⟨n,rfl⟩,e,r⟩

theorem fitness_iff (x : Assessment) (o : Stem) :
    o ∈ derive (.fitness x) ↔ x.base.word ∈ fitKeys ∧
      (if x.base.word ∈ perPerson then
        PersonalSense x ∧ o = .khanj (B092.spell x.base.word .khanj)
      else Qualified x ∧
        ((∃ a, FitException x a ∧ o = .marked (B093.realize x.base.word a)) ∨
        ((¬ ∃ a, FitException x a) ∧
          o = .marked ⟨.yat,B092.spell x.base.word .yat,.unspecified⟩))) := by
  rw [complete]
  by_cases h : x.base.word ∈ perPerson <;>
    simp [Supports, h, -Prod.exists, and_assoc, winner_stem] <;> simp [Realizes]

theorem occurrence_iff (x : Location) (o : Stem) :
    o ∈ derive (.occurrence x) ↔ PlaceScope x ∧ Located x ∧
      ((∃ a, PlaceException x a ∧ o = .marked (B093.realize x.base.word a)) ∨
      ((¬ ∃ a, PlaceException x a) ∧ o = .marked (B093.realize x.base.word .yat))) := by
  rw [complete]
  simp [Supports, -Prod.exists, and_assoc, winner_stem] <;> simp [Realizes]

-- connects: Panini.Certified.Fitness | Panini.Certified.FirstMembers | shared_iff | From the same full compound recover exactly the contracted student or both uterine forms with distinct technical suffix and pitch.
theorem shared_iff (b : Base) (s : Shared) (o : Stem) :
    o ∈ derive (.shared b s) ↔
      (Pupil b s ∧ o = pupilStem) ∨
      (Sibling b s ∧ (o = fullStem ∨ o = shortStem)) := by
  rw [complete]
  constructor
  · rintro ⟨p,h,e,r⟩
    rcases h with ⟨school,rfl⟩ | ⟨womb,rfl⟩
    · change SharedProduct b .yat (e,o) at r
      simp [SharedProduct, school.1] at r
      exact Or.inl ⟨school,r.2.2⟩
    · change SharedProduct b .yat (e,o) at r
      simp [SharedProduct, womb.1] at r
      exact Or.inr ⟨womb,r.2.imp And.right And.right⟩
  · rintro (⟨hs,rfl⟩ | ⟨hw,rfl | rfl⟩)
    · exact ⟨_,Or.inl ⟨hs,rfl⟩,.shorten,hs.2.1,rfl,Or.inl ⟨hs.1,rfl⟩⟩
    · exact ⟨_,Or.inr ⟨hw,rfl⟩,.retain,hw.2.1,rfl,Or.inr ⟨hw.1,Or.inl rfl⟩⟩
    · exact ⟨_,Or.inr ⟨hw,rfl⟩,.shorten,hw.2.1,rfl,Or.inr ⟨hw.1,Or.inr rfl⟩⟩

/-- Exclusion is about the actual affix of the finished stem, even if
a future renderer were to give some other suffix the same spelling. -/
theorem excludes_fit_yat (x : Assessment) (h : ∃ a, FitException x a)
    (sp : String) (pitch : B093.Accent) :
    .marked ⟨.yat,sp,pitch⟩ ∉ derive (.fitness x) := by
  intro member
  obtain ⟨_,k⟩ := (fitness_iff x _).mp member
  split at k
  · cases k.2
  · rcases k.2 with ⟨a,ha,eq⟩ | ⟨no,_⟩
    · have aff : Affix.yat = a := congrArg Form.affix (Stem.marked.inj eq)
      subst a
      simp [FitException, riceSpec, councilSpec, storiesSpec, sugarSpec,
        provisionsSpec, assemblySpec, vedicAssemblySpec] at ha
    · exact no h

theorem excludes_place_yat (x : Location) (h : ∃ a, PlaceException x a)
    (sp : String) (pitch : B093.Accent) :
    .marked ⟨.yat,sp,pitch⟩ ∉ derive (.occurrence x) := by
  intro member
  obtain ⟨_,_,k⟩ := (occurrence_iff x _).mp member
  rcases k with ⟨a,ha,eq⟩ | ⟨no,_⟩
  · have aff : Affix.yat = a := congrArg Form.affix (Stem.marked.inj eq)
    subst a
    simp [PlaceException, atmosphereSpec, mountainSpec] at ha
  · exact no h

/-! ## Tests of actual stem lists, including rejected readings -/

def schoolBase : Base := {term "samānatīrtha" .loc with lastMember := some "tīrtha"}
def wombBase : Base := {term "samānodara" .loc with lastMember := some "udara"}

example : derive (.fitness (assess "karman" .skilled)) =
    [.marked ⟨.yat,"karmaṇya",.unspecified⟩] := by decide
example : derive (.fitness (assess "karman" .beneficial)) = [] := by decide

example : derive (.fitness (assess "pratijana" .beneficial)) =
    [.khanj "prātijanīna"] := by decide
example : derive (.fitness (assess "pratijana" .skilled)) = [] := by decide
example : derive (.fitness {assess "saṃyuga" .beneficial with readings := [.beneficial]}) =
    [.khanj "sāṃyugīna"] := by decide
example : derive (.fitness {assess "saṃyuga" .beneficial with
    readings := [.beneficial,.suitable]}) = [] := by decide

example : derive (.fitness (assess "bhakta" .suitable)) =
    [.marked ⟨.«ṇa»,"bhākta",.unspecified⟩] := by decide
example : derive (.fitness (assess "pariṣad" .skilled)) =
    [.marked ⟨.«ṇya»,"pāriṣadya",.unspecified⟩,
     .marked ⟨.«ṇa»,"pāriṣada",.unspecified⟩] := by decide
example : derive (.fitness {base := term "pariṣad" .gen, sense := .skilled}) = [] := by decide
example : derive (.fitness (assess "kathā" .skilled)) =
    [.marked ⟨.«ṭhak»,"kāthika",.unspecified⟩] := by decide
example : derive (.fitness (assess "guḍa" .suitable)) =
    [.marked ⟨.«ṭhañ»,"gauḍika",.unspecified⟩] := by decide
example : derive (.fitness (assess "pathin" .suitable)) =
    [.marked ⟨.«ḍhañ»,"pātheya",.unspecified⟩] := by decide
example : derive (.fitness (assess "sabhā" .skilled)) =
    [.marked ⟨.ya,"sabhya",.finalHigh⟩] := by decide
example : derive (.fitness (assess "sabhā" .skilled .vedic)) =
    [.marked ⟨.«ḍha»,"sabheya",.unspecified⟩] := by decide
example : derive (.fitness {base := {term "sabhā" .loc with use := .description}, sense := .skilled}) = [] := by decide

example : derive (.shared schoolBase (.residence .teacher)) = [pupilStem] := by decide
example : derive (.shared schoolBase (.residence .ford)) = [] := by decide
example : derive (.shared wombBase .gestation) = [fullStem,shortStem] := by decide
example : derive (.shared {wombBase with lastMember := some "tīrtha"} .gestation) =
    [] := by decide
example : derive (.shared {wombBase with word := "sodara"} .gestation) = [] := by decide
example : sharedForms wombBase .ya = [] := by decide
example : .marked ⟨.yat,"sodarya",.highOnO⟩ ∉ derive (.shared wombBase .gestation) := by decide

example : derive (.occurrence (inPlace "megha")) =
    [.marked ⟨.yat,"meghya",.unspecified⟩] := by decide
example : derive (.occurrence (inPlace "pāthas" .middleSpace)) =
    [.marked ⟨.«ḍyaṇ»,"pāthya",.unspecified⟩] := by decide
example : derive (.occurrence (inPlace "pāthas" .food)) = [] := by decide
example : derive (.occurrence (inPlace "himavat")) =
    [.marked ⟨.«aṇ»,"haimavata",.unspecified⟩] := by decide
example : derive (.occurrence {base := term "himavat" .loc}) = [] := by decide
example : derive (.occurrence {inPlace "himavat" with sense := .given}) = [] := by decide

end Panini.Whole.Worthy
