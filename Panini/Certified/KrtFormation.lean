import Panini.RuleExact

/-!
# Marked suffixes from 3.1.96 to the end of the pāda

We follow [Kāśikā III.1](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/) in the numbering of the pinned text.
Where commentators distinguish constructions the individual readings
below specify the choice.

The operation here is local. Given the analysis of a dhātu and its
construction, produce a complete marked sequence with a referent.
Ordinary kṛtya proposals use the object of a transitive use or the
action of an intransitive use. Other kṛts default to the agent. See
[Kāśikā III.4](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/) on 67, 69 and 70.
Special referents specified in these rules are built directly.
The further agent readings of 3.4.68 are the contribution of that rule.

General grants precede competition with exceptions. A rule explicitly
prescribing alternatives includes each, even where the alternative is
the ordinary affix that survives on declining a special one. We keep
the markers so even homophonous outputs can be distinguished. Local
exceptional substitutions are visible on the radical. Regular changes
such as guṇa, marker deletion, samprasāraṇa under a separate rule,
phonological combination, accent assignment, compounding and inflection
are subsequent. Supplements are separate unless expressly included.
-/

namespace Panini.Certified.KrtFormation

/-- Each segment represents one sound of the dhātu at affix selection,
apart from preverbs, other words and markers. Vowel lengths remain
distinct. The key of a consonant is its IAST name, e.g. ph is one. -/
inductive Sound where
  | a | longA | i | longI | u | longU | rv | longR | lv | e | ai | o | au
  | c (id : String)
  deriving DecidableEq

inductive Companion where
  | nominal (stem : String) (caseNo : Nat)
  | particle (key : String)
  deriving DecidableEq

inductive Gender where
  | m | f | n
  deriving DecidableEq

inductive Referent where
  | unspecified | association | river | lunarMansion | munja | kalka | plough
  | animal | vehicle | time | sacrifice | fireAltar | altarConstruction | southernFire
  | aquaticAnimal | celestialBody | house | spouse | rice | word | dependant | partisan
  deriving DecidableEq

inductive Feature where
  | name | necessary | ripe | firstConception | outside | jointlyDwelling
  | sunAndMoon | esteemed | unesteemed | desireless
  | intermittent | fromHouseholdFire | offeringFireFromSameSource | soma
  | artisan | proficient | repeated
  deriving DecidableEq

/-- A key denotes the resolved lexical entry with its traditional
meaning, or an entire derived verbal analysis. Preverbs have been
identified as such and are in ordinary order. The companion, if any,
is the associated non-preverb upapada, with its case where applicable.
Features are semantic facts about the actual predication.
Phonological tests take their data from the analyzed segment sequence,
which is immaterial to purely lexical tests. -/
structure Input where
  key : String
  sounds : List Sound := []
  preverbs : List String := []
  companion : Option Companion := none
  transitive : Bool := true
  gender : Gender := .n
  meaning : Referent := .unspecified
  features : List Feature := []
  vedic : Bool := false

inductive Role where
  | agent | object | action | instrument | locus
  deriving DecidableEq

inductive Element where
  | dependent (word : Companion)
  | preverb (id : String)
  | base (key : String) (change : Option String)
  | affix (id : String)
  deriving DecidableEq

inductive Decision where
  | give | veto
  deriving DecidableEq

structure Output where
  force : Decision
  role : Role
  chain : List Element
  deriving DecidableEq

structure Query where
  x : Input
  y : Output

def run (f : Input → List Output) (q : Query) : Bool :=
  (f q.x).contains q.y

theorem run_iff (f : Input → List Output) (q : Query) :
    run f q = true ↔ q.y ∈ f q.x := by simp [run]

def select (b : Bool) (xs : List Output) := if b then xs else []

theorem select_iff (b : Bool) (xs : List Output) (y : Output) :
    y ∈ select b xs ↔ b = true ∧ y ∈ xs := by cases b <;> simp [select]

def assemble (x : Input) (r : Role) (a : String)
    (change : Option String := none) (d : Decision := .give) : Output :=
  ⟨d,r, x.companion.toList.map Element.dependent ++ x.preverbs.map Element.preverb ++
     [.base x.key change, .affix a]⟩

/-- The reference relation parses a proposed formation from its right
edge. The remaining material must exhaust the preverbs and companion. -/
def Parses (q : Query) (r : Role) (a : String)
    (change : Option String := none) (d : Decision := .give) : Prop :=
  q.y.force = d ∧ q.y.role = r ∧
  q.y.chain.reverse = .affix a :: .base q.x.key change ::
    (q.x.preverbs.reverse.map Element.preverb ++ q.x.companion.toList.map Element.dependent)

theorem parses_iff (q : Query) (r : Role) (a : String) (c : Option String)
    (d : Decision) :
    q.y = assemble q.x r a c d ↔ Parses q r a c d := by
  rcases q with ⟨x,⟨d',r',ys⟩⟩
  cases h : x.companion <;>
    simp only [assemble,Parses,h,Output.mk.injEq] <;>
    apply and_congr_right <;> intro _ <;>
    apply and_congr_right <;> intro _ <;>
    constructor <;> intro eq <;> simpa [List.map_reverse] using congrArg List.reverse eq

def ordinary (x : Input) := if x.transitive then Role.object else Role.action

def Regular (q : Query) (a : String) (c : Option String := none)
    (d : Decision := .give) :=
  (q.x.transitive = true ∧ Parses q .object a c d) ∨
  (q.x.transitive = false ∧ Parses q .action a c d)

theorem regular_iff (q : Query) (a : String) (c : Option String) (d : Decision) :
    q.y = assemble q.x (ordinary q.x) a c d ↔ Regular q a c d := by
  cases h : q.x.transitive <;> simp [ordinary,h,Regular,parses_iff]

def choose (x : Input) (r : Role) (choices : List String) :=
  choices.map (fun a => assemble x r a)

theorem choose_iff (q : Query) (r : Role) (xs : List String) :
    q.y ∈ choose q.x r xs ↔ ∃ a ∈ xs, Parses q r a := by
  simp only [choose,List.mem_map,← parses_iff]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem normal_iff (q : Query) (xs : List String) :
    q.y ∈ choose q.x (ordinary q.x) xs ↔ ∃ a ∈ xs, Regular q a := by
  simp only [choose,List.mem_map,← regular_iff]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

private def regularCase (x : Input) (a : String) (c : Option String := none) : Query :=
  ⟨x,assemble x (ordinary x) a c⟩

private def actorCase (x : Input) (a : String) : Query := ⟨x,assemble x .agent a⟩

/-! ## The general three and the first yat rules

Tavyat and tavya keep their distinct marker status. The added
prescription for vas and the supplement kelimar are independent.
For 97 we adopt the Bālamanoramā order of operations, in which loss
of a triggered by an ārdhadhātuka occurs after the affix is present.
Thus an analyzed desiderative such as ditsa is still vowel-final at
the point of selection. The Nyāsa also describes a different order
requiring an appeal to the earlier ending.
-/
def general (x : Input) := choose x (ordinary x) ["tavyat","tavya","anīyar"]

-- coverage: 3.1.96 | exactGeneral | Add each of the three marked kṛtya affixes to any verb in its ordinary construction.
-- reading: 3.1.96 | exactGeneral | Kāśikā on the general prescription with both tavya variants distinguished before accent assignment | Verbal analysis, transitivity, preceding material and proposed full marked word with role | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactGeneral : RuleExact "3.1.96" (run general)
    (fun q => Regular q "tavyat" ∨ Regular q "tavya" ∨ Regular q "anīyar") := by
  refine ⟨?_,⟨regularCase {key := "kṛñ"} "tavyat",by decide⟩,
    ⟨actorCase {key := "kṛñ"} "tavya",by decide⟩⟩
  intro q
  simp [run_iff,general,normal_iff,or_and_right,exists_or]

def last (xs : List Sound) := xs.reverse.head?

theorem last_iff (xs : List Sound) (v : Sound) :
    last xs = some v ↔ ∃ ys, xs = ys ++ [v] := by
  rw [last,List.head?_eq_some_iff]
  constructor
  · rintro ⟨ys,h⟩
    exact ⟨ys.reverse,by simpa using congrArg List.reverse h⟩
  · rintro ⟨ys,h⟩
    exact ⟨ys.reverse,by simp [h]⟩

def vocalic : Sound → Bool
  | .c _ => false
  | _ => true

def vowelYat (x : Input) :=
  select ((last x.sounds).any vocalic) [assemble x (ordinary x) "yat"]

def VowelEnd (xs : List Sound) := ∃ ys v, xs = ys ++ [v] ∧ ∀ k, v ≠ .c k

theorem matches_iff {T : Type} (v : Option T) (p : T → Bool) :
    v.any p = true ↔ ∃ a, v = some a ∧ p a = true := by cases v <;> simp

theorem vowel_iff (xs : List Sound) :
    (last xs).any vocalic = true ↔ VowelEnd xs := by
  have hv (v : Sound) : vocalic v = true ↔ ∀ k, v ≠ .c k := by
    cases v <;> simp [vocalic]
  simp only [matches_iff,hv,last_iff,VowelEnd]
  constructor
  · rintro ⟨v,⟨ys,h⟩,e⟩
    exact ⟨ys,v,h,e⟩
  · rintro ⟨ys,v,h,e⟩
    exact ⟨v,⟨ys,h⟩,e⟩

-- coverage: 3.1.97 | exactVowel | Offer yat precisely for a vowel-final verbal base before affix-dependent a-loss.
-- reading: 3.1.97 | exactVowel | Bālamanoramā taking the ending at selection before the subsequent a-lopa and separating the additional lexical supplements | Analyzed base phonemes at this stage, transitivity and complete marked proposal | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.97.htm
theorem exactVowel : RuleExact "3.1.97" (run vowelYat)
    (fun q => VowelEnd q.x.sounds ∧ Regular q "yat") := by
  refine ⟨?_,⟨regularCase {key := "ditsa",sounds := [.c "d",.i,.c "t",.c "s",.a]} "yat",
      by decide⟩,
    ⟨regularCase {key := "pac",sounds := [.c "p",.a,.c "c"]} "yat",by decide⟩⟩
  intro q
  simp [run_iff,vowelYat,select_iff,vowel_iff,regular_iff]

/-- Upadhā is the immediately penultimate phoneme. -/
def penultimate (xs : List Sound) := xs.reverse.tail.head?

theorem penultimate_iff (xs : List Sound) (v : Sound) :
    penultimate xs = some v ↔ ∃ ys z, xs = ys ++ [v,z] := by
  constructor
  · unfold penultimate
    cases h : xs.reverse with
    | nil => simp
    | cons z zs =>
      simp only [List.tail_cons,List.head?_eq_some_iff]
      rintro ⟨ys,rfl⟩
      exact ⟨ys.reverse,z,by simpa using congrArg List.reverse h⟩
  · rintro ⟨ys,z,h⟩
    simp [penultimate,h]

def labials : List Sound := ["p","ph","b","bh","m"].map Sound.c

def labialYat (x : Input) :=
  select (penultimate x.sounds == some .a && (last x.sounds).any labials.contains)
    [assemble x (ordinary x) "yat"]

def Labial (xs : List Sound) :=
  ∃ ys k, xs = ys ++ [.a,.c k] ∧
    (k = "p" ∨ k = "ph" ∨ k = "b" ∨ k = "bh" ∨ k = "m")

theorem labial_iff (xs : List Sound) :
    (penultimate xs = some .a ∧ (last xs).any labials.contains = true) ↔ Labial xs := by
  rw [penultimate_iff]
  constructor
  · rintro ⟨⟨ys,z,rfl⟩,h⟩
    simp [last,labials] at h
    cases z <;> simp_all [Labial]
    exact ⟨ys,_,rfl,h⟩
  · rintro ⟨ys,k,rfl,h⟩
    exact ⟨⟨ys,.c k,rfl⟩, by simpa [last,labials] using h⟩

private def yam (ps : List String) : Input :=
  {key := "yam", sounds := [.c "y",.a,.c "m"], preverbs := ps}

-- coverage: 3.1.98 | exactLabial | Propose yat for short a followed by a single final member of the labial stop series, including m.
-- reading: 3.1.98 | exactLabial | Kāśikā on the short upadhā and final pavarga test before the yam restriction of 100 | Analyzed sound sequence, verbal analysis, preverbs, transitivity and marked proposal | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactLabial : RuleExact "3.1.98" (run labialYat)
    (fun q => Labial q.x.sounds ∧ Regular q "yat") := by
  refine ⟨?_,⟨regularCase (yam []) "yat",by decide⟩,
    ⟨regularCase {key := "āp",sounds := [.longA,.c "p"]} "yat",by decide⟩⟩
  intro q
  simp only [run_iff,labialYat,select_iff,Bool.and_eq_true,beq_iff_eq,labial_iff,
    List.mem_singleton,regular_iff]

def listed (xs : List String) (a : String) (x : Input) :=
  select (xs.contains x.key) [assemble x (ordinary x) a]

theorem listed_iff (xs : List String) (a : String) (q : Query) :
    run (listed xs a) q = true ↔ q.x.key ∈ xs ∧ Regular q a := by
  simp [run_iff,listed,select_iff,regular_iff]

-- coverage: 3.1.99 | exactAbility | Give yat on śak of ability or sah of endurance without the preceding sound test.
-- reading: 3.1.99 | exactAbility | Kāśikā specifying śakḷ in śakti and ṣah in marṣaṇa as two additional lexical entries | Resolved lexical entry, preverbs, transitivity and complete candidate | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactAbility : RuleExact "3.1.99" (run (listed ["śakḷ","sah.endure"] "yat"))
    (fun q => (q.x.key = "śakḷ" ∨ q.x.key = "sah.endure") ∧ Regular q "yat") := by
  refine ⟨?_,⟨regularCase {key := "śakḷ"} "yat",by decide⟩,
    ⟨regularCase {key := "śaṅk"} "yat",by decide⟩⟩
  intro q
  simp [listed_iff]

/- The four entries are gad of speech, madī of joy, car of motion
or eating, and yam of restraint. For yam the repetition restricts
the result already obtainable by 98. The separate vārttika for
ā-car outside the teacher sense is not part of this rule. -/
def restrictYat (x : Input) :=
  if x.preverbs.isEmpty then listed ["gad","madī","car","yam"] "yat" x
  else select (x.key == "yam") ((labialYat x).map fun y => {y with force := .veto})

def Restricted (q : Query) :=
  (q.x.preverbs = [] ∧
    (q.x.key = "gad" ∨ q.x.key = "madī" ∨ q.x.key = "car" ∨ q.x.key = "yam") ∧
    Regular q "yat") ∨
  (q.x.preverbs ≠ [] ∧ q.x.key = "yam" ∧ Labial q.x.sounds ∧
    Regular q "yat" none .veto)

private def prefixedYam : Query :=
  ⟨yam ["pra"],assemble (yam ["pra"]) .object "yat" none .veto⟩

theorem veto_iff (q : Query) :
    q.y ∈ (labialYat q.x).map (fun y => {y with force := .veto}) ↔
      Labial q.x.sounds ∧ Regular q "yat" none .veto := by
  unfold labialYat
  rw [show ∀ (b : Bool) (x : Output),
        (select b [x]).map (fun y => {y with force := .veto}) =
        select b [{x with force := .veto}] from by
          intro b x
          cases b <;> rfl]
  change q.y ∈ select _ [assemble q.x (ordinary q.x) "yat" none .veto] ↔ _
  simp only [select_iff,Bool.and_eq_true,beq_iff_eq,labial_iff,
    List.mem_singleton,regular_iff]

-- coverage: 3.1.100 | exactRestriction | Offer yat for the four unprefixed entries and veto precisely the preceding labial proposal on prefixed yam.
-- reading: 3.1.100 | exactRestriction | Kāśikā on yam as niyama, prior to supplements and further lexical exceptions | Resolved verbal entry and phonemes, preverbs, transitivity and actual proposal to give or veto | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactRestriction : RuleExact "3.1.100" (run restrictYat) Restricted := by
  refine ⟨?_,⟨prefixedYam,by decide⟩,⟨regularCase (yam ["pra"]) "yat",by decide⟩⟩
  intro q
  by_cases h : q.x.preverbs = []
  · simp [run_iff,restrictYat,h,Restricted,listed,select_iff,regular_iff]
  · simp [run_iff,restrictYat,h,Restricted,select_iff,veto_iff]

theorem prefixChangesYam :
    run labialYat (regularCase (yam ["pra"]) "yat") = true ∧
    run restrictYat prefixedYam = true ∧
    run restrictYat (regularCase (yam []) "yat") = true := by decide

/-! ## Special referents and nominal companions

At 102 we retain the bare-base condition recorded in the pinned
anuvṛtti. At 104 the lexical key sṛ covers both the sarati and
sarti entries, following the Padamañjarī. The Bālamanoramā identifies
the female animal. Kāśikā specifies that the conception is the first.
At 105 the negative particle is still present in the analysis, before
regular n-loss in the compound. The key jṝ.age identifies jīryati.
-/
def instrument (x : Input) :=
  select (x.preverbs.isEmpty && x.key == "vah") [assemble x .instrument "yat"]

-- coverage: 3.1.102 | exactInstrument | Give instrument-denoting yat to unprefixed vah in the exceptional formation vahya.
-- reading: 3.1.102 | exactInstrument | Kāśikā taking karaṇa as the instrument by which one transports, retaining anupasarge from 100 | Resolved entry, prefix sequence and proposed word with referent role | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactInstrument : RuleExact "3.1.102" (run instrument)
    (fun q => q.x.key = "vah" ∧ q.x.preverbs = [] ∧ Parses q .instrument "yat") := by
  let x : Input := {key := "vah"}
  refine ⟨?_,⟨⟨x,assemble x .instrument "yat"⟩,by decide⟩,⟨regularCase x "yat",by decide⟩⟩
  intro q
  simp [run_iff,instrument,select_iff,parses_iff,and_assoc,and_left_comm]

def firstMating (x : Input) :=
  select ((x.preverbs,x.key) == (["upa"],"sṛ") &&
    x.meaning == .animal && x.gender == .f &&
    [Feature.ripe,.firstConception].all x.features.contains)
    [assemble x .object "yat"]

def FirstMating (q : Query) : Prop :=
  q.x.key = "sṛ" ∧ q.x.preverbs = ["upa"] ∧ q.x.gender = .f ∧ q.x.meaning = .animal ∧
    .ripe ∈ q.x.features ∧ .firstConception ∈ q.x.features ∧ Parses q .object "yat"

private def mare : Input :=
  {key := "sṛ",preverbs := ["upa"],meaning := .animal,gender := .f,
    features := [.ripe,.firstConception]}

-- coverage: 3.1.104 | exactMating | Form upasaryā with object yat for a female animal ready for first conception.
-- reading: 3.1.104 | exactMating | Kāśikā on first conception, Padamañjarī on both sṛ sources and Bālamanoramā on the female animal | Lexical family and preverbs, sex and referent, time relative to first conception and full marked word | https://ashtadhyayi.github.io/sutra-details/?sutra=3.1.104
theorem exactMating : RuleExact "3.1.104" (run firstMating) FirstMating := by
  refine ⟨?_,⟨regularCase mare "yat",by decide⟩,
    ⟨regularCase {mare with features := [.ripe]} "yat",by decide⟩⟩
  intro q
  simp [run_iff,firstMating,FirstMating,select_iff,parses_iff,and_assoc,and_left_comm]

def enduring (x : Input) :=
  select (x.key == "jṝ.age" && x.preverbs.isEmpty &&
    x.companion == some (.particle "nañ") && x.meaning == .association)
    [assemble x .agent "yat"]

private def friendship : Input :=
  {key := "jṝ.age",companion := some (.particle "nañ"),meaning := .association,
    transitive := false}

-- coverage: 3.1.105 | exactEnduring | Affix agentive yat to jīryati with nañ for an enduring association.
-- reading: 3.1.105 | exactEnduring | Kāśikā on saṅgata as coming together, with the special agent replacing the expected action reading | Lexical entry, preceding particle and absence of preverbs, meaning and marked word | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactEnduring : RuleExact "3.1.105" (run enduring)
    (fun q => q.x.key = "jṝ.age" ∧ q.x.preverbs = [] ∧
      q.x.companion = some (.particle "nañ") ∧ q.x.meaning = .association ∧
      Parses q .agent "yat") := by
  refine ⟨?_,⟨actorCase friendship "yat",by decide⟩,
    ⟨actorCase {friendship with meaning := .unspecified} "yat",by decide⟩⟩
  intro q
  simp [run_iff,enduring,select_iff,parses_iff,and_assoc]

/- For vad we take the first Bālamanoramā reading, drawing bhāva
back from 107. Its alternative object reading is distinct. A companion
marked nominal bears an actual supplied sup analysis. Preverbs are
separate, since a preverb alone does not witness this condition.
The same environment gives only kyap on bhū and requires a final
replacement as well as kyap on han. -/
def withNominal (x : Input) :=
  x.preverbs.isEmpty && match x.companion with
    | some (.nominal _ _) => true
    | _ => false

def Nominal (x : Input) :=
  x.preverbs = [] ∧ ∃ s n, x.companion = some (.nominal s n)

theorem nominal_iff (x : Input) : withNominal x = true ↔ Nominal x := by
  cases h : x.companion with
  | none => simp [withNominal,Nominal,h]
  | some w => cases w <;> simp [withNominal,Nominal,h]

def saying (x : Input) :=
  select (withNominal x && x.key == "vad") (choose x .action ["kyap","yat"])

private def brahma (r : String) : Input :=
  {key := r,companion := some (.nominal "brahman" 6)}

-- coverage: 3.1.106 | exactSaying | Offer both kyap and yat for the action of unprefixed vad with a sup companion.
-- reading: 3.1.106 | exactSaying | First Bālamanoramā interpretation of bhāva carried back from 107 with ca adding yat | Lexical entry, associated nominal with case, preverbs and proposed action-denoting sequence | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.106.htm
theorem exactSaying : RuleExact "3.1.106" (run saying)
    (fun q => Nominal q.x ∧ q.x.key = "vad" ∧
      (Parses q .action "kyap" ∨ Parses q .action "yat")) := by
  let x := brahma "vad"
  refine ⟨?_,⟨⟨x,assemble x .action "yat"⟩,by decide⟩,
    ⟨⟨{x with preverbs := ["pra"]},assemble {x with preverbs := ["pra"]} .action "yat"⟩,
      by decide⟩⟩
  intro q
  simp [run_iff,saying,select_iff,nominal_iff,choose_iff,or_and_right,exists_or,and_assoc]

def becoming (x : Input) :=
  select (withNominal x && x.key == "bhū") [assemble x .action "kyap"]

-- coverage: 3.1.107 | exactBecoming | Add kyap alone to unprefixed bhū with a sup companion denoting the action or state.
-- reading: 3.1.107 | exactBecoming | Kāśikā retaining supi and anupasarge but ending the additional yat prescription | Lexical entry, preverb and nominal analysis, role and full marked result | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactBecoming : RuleExact "3.1.107" (run becoming)
    (fun q => Nominal q.x ∧ q.x.key = "bhū" ∧ Parses q .action "kyap") := by
  let x := {brahma "bhū" with transitive := false}
  refine ⟨?_,⟨regularCase x "kyap",by decide⟩,⟨regularCase x "yat",by decide⟩⟩
  intro q
  simp [run_iff,becoming,select_iff,nominal_iff,parses_iff,and_assoc]

def substituteFinal (s : String) (v : Char) := String.mk (s.toList.dropLast ++ [v])

def killing (x : Input) :=
  select (withNominal x && x.key == "han")
    [assemble x .action "kyap" (some (substituteFinal "han" 't'))]

-- coverage: 3.1.108 | exactKilling | Replace the final of han by t and add action-denoting kyap with a sup companion and no preverb.
-- reading: 3.1.108 | exactKilling | Kāśikā carrying the preceding bhāva and both nominal and prefix conditions into the double operation | Lexical entry, preverbs and nominal companion and proposed sequence with changed radical | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactKilling : RuleExact "3.1.108" (run killing)
    (fun q => Nominal q.x ∧ q.x.key = "han" ∧ Parses q .action "kyap" (some "hat")) := by
  let x := brahma "han"
  refine ⟨?_,⟨⟨x,assemble x .action "kyap" (some "hat")⟩,by decide⟩,
    ⟨⟨x,assemble x .action "kyap"⟩,by decide⟩⟩
  intro q
  have h : substituteFinal "han" 't' = "hat" := by decide
  simp [run_iff,killing,select_iff,nominal_iff,parses_iff,h,and_assoc]

/-! ## Kyap independently of the preceding environment

Iṇ is eti, distinct from īṅ of upeya. The other keys are stu of
praising, śāsu of instruction, vṛñ (excluding vṛṅ), dṛṅ of respect
and juṣī of liking or service. The repeated kyap protects stu against
the later necessity prescription. A comparison using both executable
grants follows 125. The vārttikas for śaṃs etc. are independent.
-/

def six := ["iṇ","stu","śāsu","vṛñ","dṛṅ","juṣī"]
def Six (x : Input) :=
  x.key = "iṇ" ∨ x.key = "stu" ∨ x.key = "śāsu" ∨ x.key = "vṛñ" ∨
  x.key = "dṛṅ" ∨ x.key = "juṣī"

-- coverage: 3.1.109 | exactSix | Give kyap to the six cited roots without the nominal companion, prefix and bhāva restrictions of 108.
-- reading: 3.1.109 | exactSix | Kāśikā and Nyāsa distinguishing iṇ from īṅ and vṛñ from vṛṅ and maintaining kyap even for necessary stu | Lexical root identity and any preverbs or companion, transitivity and marked proposal | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.109.htm
theorem exactSix : RuleExact "3.1.109" (run (listed six "kyap"))
    (fun q => Six q.x ∧ Regular q "kyap") := by
  refine ⟨?_,⟨regularCase {key := "vṛñ"} "kyap",by decide⟩,
    ⟨regularCase {key := "vṛṅ"} "kyap",by decide⟩⟩
  intro q
  simp [listed_iff,six,Six]

/- The test precedes the later substitution of l for r. Thus kṛp
(kḷp) really needs exclusion, even on the phonological test.
The second exclusion is cṛtī in cutting or stringing. -/
def shortR (x : Input) :=
  select (penultimate x.sounds == some .rv && !["kṛp","cṛtī"].contains x.key)
    [assemble x (ordinary x) "kyap"]

def ShortR (q : Query) :=
  (∃ ys z, q.x.sounds = ys ++ [.rv,z]) ∧ q.x.key ≠ "kṛp" ∧ q.x.key ≠ "cṛtī" ∧
    Regular q "kyap"

-- coverage: 3.1.110 | exactShortR | Add kyap on short ṛ in penultimate position except for kṛp and cṛtī.
-- reading: 3.1.110 | exactShortR | Kāśikā on the short vowel and Nyāsa on evaluating kḷp before the later l substitution, before supplements on sṛj | Base segments at selection, root entry, transitivity and proposed marked word | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.110.htm
theorem exactShortR : RuleExact "3.1.110" (run shortR) ShortR := by
  refine ⟨?_,⟨regularCase {key := "vṛt",sounds := [.c "v",.rv,.c "t"], transitive := false} "kyap",by decide⟩,
    ⟨regularCase {key := "kṛp",sounds := [.c "k",.rv,.c "p"]} "kyap",by decide⟩⟩
  intro q
  simp [run_iff,shortR,ShortR,select_iff,regular_iff,penultimate_iff,and_assoc]

def digging (x : Input) :=
  select (x.key == "khan")
    [assemble x (ordinary x) "kyap" (some (substituteFinal "khan" 'ī'))]

-- coverage: 3.1.111 | exactDigging | Replace the final nasal of khan by long ī and give kyap, ruling out a change to ā in this operation.
-- reading: 3.1.111 | exactDigging | Kāśikā on the double prescription, retaining the long substitute before ordinary vowel combination | Lexical root, preverbs, transitivity and marked proposal with changed base | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.111.htm
theorem exactDigging : RuleExact "3.1.111" (run digging)
    (fun q => q.x.key = "khan" ∧ Regular q "kyap" (some "khaī")) := by
  refine ⟨?_,⟨regularCase {key := "khan"} "kyap" (some "khaī"),by decide⟩,
    ⟨regularCase {key := "khan"} "kyap" (some "khā"),by decide⟩⟩
  intro q
  have h : substituteFinal "khan" 'ī' = "khaī" := by decide
  simp [run_iff,digging,select_iff,h,regular_iff]

/- Śabdakaustubha's alternative explanation distinguishes bhvādi bhṛñ
from the juhotyādi entry ḍubhṛñ. We take that lexical analysis.
Saṃjñā means use as a fixed designation. The further prescription
for sam-bhṛ and the rules on feminine action nouns are separate. -/
def supporting (x : Input) :=
  select (!x.features.contains .name) (listed ["bhṛñ.1"] "kyap" x)

-- coverage: 3.1.112 | exactSupporting | Supply kyap on bhvādi bhṛñ outside use as a fixed designation.
-- reading: 3.1.112 | exactSupporting | Śabdakaustubha's reading distinguishing the two bhṛ roots, before the separate option with sam | Resolved lexical entry, naming use, preceding elements, transitivity and proposed word | https://sa.wikisource.org/wiki/शब्दकौस्तुभः/अध्यायः_३-पादः_१/आह्निकम्_६
theorem exactSupporting : RuleExact "3.1.112" (run supporting)
    (fun q => .name ∉ q.x.features ∧ q.x.key = "bhṛñ.1" ∧ Regular q "kyap") := by
  refine ⟨?_,⟨regularCase {key := "bhṛñ.1"} "kyap",by decide⟩,
    ⟨regularCase {key := "bhṛñ.1",features := [.name]} "kyap",by decide⟩⟩
  intro q
  simp [run_iff,supporting,select_iff,listed,regular_iff]

def optionalKyap (roots : List String) (x : Input) :=
  select (roots.contains x.key) (choose x (ordinary x) ["kyap","ṇyat"])

theorem optional_iff (roots : List String) (q : Query) :
    run (optionalKyap roots) q = true ↔
      q.x.key ∈ roots ∧ (Regular q "kyap" ∨ Regular q "ṇyat") := by
  simp [run_iff,optionalKyap,select_iff,normal_iff,or_and_right,exists_or]

private def wipe : Input :=
  {key := "mṛj",preverbs := ["pari"],sounds := [.c "m",.rv,.c "j"]}

-- coverage: 3.1.113 | exactWipe | Make the previously available kyap optional on mṛj, licensing ṇyat as the other outcome.
-- reading: 3.1.113 | exactWipe | Kāśikā on prāptavibhāṣā after 110 and both forms of pari-mṛj | Lexical entry, preceding elements, transitivity and marked proposal | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactWipe : RuleExact "3.1.113" (run (optionalKyap ["mṛj"]))
    (fun q => q.x.key = "mṛj" ∧ (Regular q "kyap" ∨ Regular q "ṇyat")) := by
  refine ⟨?_,⟨regularCase wipe "ṇyat",by decide⟩,⟨regularCase wipe "yat",by decide⟩⟩
  intro q
  simp [optional_iff]

theorem wipeChangesChoice :
    run shortR (regularCase wipe "kyap") = true ∧
    run shortR (regularCase wipe "ṇyat") = false ∧
    run (optionalKyap ["mṛj"]) (regularCase wipe "kyap") = true ∧
    run (optionalKyap ["mṛj"]) (regularCase wipe "ṇyat") = true := by decide

/-! ## Special settings for kyap

For 115–117 the prescribed forms are the actual lexical combinations
shown, with no extra preverb. The string uddh records the specified dh
and its preceding stop together in the spelling of the nipātana.
In 116 puṣ of nourishment and sidh of accomplishment designate the
locus. In 117 the three referents are muñja grass, the medicinal
paste kalka and the large plough hali.
-/

def rivers (x : Input) :=
  select (x.meaning == .river && x.preverbs.isEmpty)
    (select (x.key == "bhid") [assemble x .agent "kyap"] ++
     select (x.key == "ujjh") [assemble x .agent "kyap" (some "uddh")])

def Rivers (q : Query) :=
  q.x.meaning = .river ∧ q.x.preverbs = [] ∧
    ((q.x.key = "bhid" ∧ Parses q .agent "kyap") ∨
     (q.x.key = "ujjh" ∧ Parses q .agent "kyap" (some "uddh")))

-- coverage: 3.1.115 | exactRivers | Form bhidya and uddhya for river agents with kyap, enforcing the changed stop group in the second.
-- reading: 3.1.115 | exactRivers | Kāśikā and Nyāsa on the two river designations, the agent and dh in the prescribed second form | Root entry, preverbs, river referent and proposed radical with suffix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.115.htm
theorem exactRivers : RuleExact "3.1.115" (run rivers) Rivers := by
  let x : Input := {key := "ujjh",meaning := .river}
  refine ⟨?_,⟨⟨x,assemble x .agent "kyap" (some "uddh")⟩,by decide⟩,
    ⟨actorCase x "kyap",by decide⟩⟩
  intro q
  simp [run_iff,rivers,Rivers,select_iff,parses_iff,and_assoc]

def stars (x : Input) :=
  select (x.meaning == .lunarMansion && x.preverbs.isEmpty &&
    ["puṣ.nourish","sidh.accomplish"].contains x.key) [assemble x .locus "kyap"]

-- coverage: 3.1.116 | exactStars | Give locus-denoting kyap to puṣ and sidh when naming the lunar mansion.
-- reading: 3.1.116 | exactStars | Kāśikā on adhikaraṇa and Nyāsa identifying puṣ in puṣṭi and ṣidhu in saṃrāddhi | Lexical entry and preverbs, lunar mansion referent and full marked word with role | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.116.htm
theorem exactStars : RuleExact "3.1.116" (run stars)
    (fun q => q.x.meaning = .lunarMansion ∧ q.x.preverbs = [] ∧
     (q.x.key = "puṣ.nourish" ∨ q.x.key = "sidh.accomplish") ∧
     Parses q .locus "kyap") := by
  let x : Input := {key := "puṣ.nourish",meaning := .lunarMansion,transitive := false}
  refine ⟨?_,⟨⟨x,assemble x .locus "kyap"⟩,by decide⟩,⟨regularCase x "kyap",by decide⟩⟩
  intro q
  simp [run_iff,stars,select_iff,parses_iff,and_assoc]

def threeContexts (x : Input) :=
  let entries : List (Referent × List String × String) :=
    [(.munja,["vi"],"pūṅ"),(.kalka,["vi"],"nīñ"),(.plough,[],"ji.win")]
  select (entries.contains (x.meaning,x.preverbs,x.key)) [assemble x .object "kyap"]

def ThreeContexts (q : Query) :=
  ((q.x.meaning = .munja ∧ q.x.preverbs = ["vi"] ∧ q.x.key = "pūṅ") ∨
   (q.x.meaning = .kalka ∧ q.x.preverbs = ["vi"] ∧ q.x.key = "nīñ") ∨
   (q.x.meaning = .plough ∧ q.x.preverbs = [] ∧ q.x.key = "ji.win")) ∧
   Parses q .object "kyap"

-- coverage: 3.1.117 | exactThree | Add object kyap to vi-pūṅ, vi-nīñ and ji in their respective senses of grass, paste and plough.
-- reading: 3.1.117 | exactThree | Pinned vipūya and Kāśikā's ordered correspondence with Nyāsa on the two vi combinations and Bālamanoramā on pūṅ | Resolved verb, actual preverbs, object interpretation and proposed marked word | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.117.htm
theorem exactThree : RuleExact "3.1.117" (run threeContexts) ThreeContexts := by
  let x : Input := {key := "pūṅ",meaning := .munja,preverbs := ["vi"]}
  refine ⟨?_,⟨regularCase x "kyap",by decide⟩,
    ⟨regularCase {x with meaning := .kalka} "kyap",by decide⟩⟩
  intro q
  simp [run_iff,threeContexts,ThreeContexts,select_iff,parses_iff]

def withPrefix (x : Input) (s : String) := ∃ xs, x.preverbs = xs ++ [s]

theorem lastPreverb (x : Input) (s : String) :
    x.preverbs.reverse.head? = some s ↔ withPrefix x s := by
  rw [List.head?_eq_some_iff]
  constructor
  · rintro ⟨xs,h⟩
    exact ⟨xs.reverse,by simpa using congrArg List.reverse h⟩
  · rintro ⟨xs,h⟩
    exact ⟨xs.reverse,by simp [h]⟩

/- Pratyapibhyām is a separate ablative condition. We take
Kāśikā's evaṃpūrvāt with the following-base convention of
[1.1.67](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/).
The immediately governing preverb of grah must be prati or api.
No condition is imposed here on material outside that unit.
Compare [Padamañjarī on 3.2.142](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः),
which explains the exclusion of other preverbs there by the explicit
citation of whole combinations, contrasted with naming the preverb
separately. The controls below concern structural inputs and make
no claim of Vedic attestation for additional examples. -/
def vedicTaking (x : Input) :=
  select (x.vedic && [some "prati",some "api"].contains x.preverbs.reverse.head?)
    (listed ["grah"] "kyap" x)

-- coverage: 3.1.118 | exactVedicTaking | Supply kyap to Vedic grah immediately governed by prati or api, retaining earlier preverbs.
-- reading: 3.1.118 | exactVedicTaking | Kāśikā on the ablative pair as a condition on the following grah, using the nearest preverb in the analysis | Register, preverb sequence, lexical entry, transitivity and complete proposal | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactVedicTaking : RuleExact "3.1.118" (run vedicTaking)
    (fun q => q.x.vedic = true ∧ (withPrefix q.x "prati" ∨ withPrefix q.x "api") ∧
      q.x.key = "grah" ∧ Regular q "kyap") := by
  let x : Input := {key := "grah",preverbs := ["api"],vedic := true}
  refine ⟨?_,⟨regularCase x "kyap",by decide⟩,
    ⟨regularCase {x with vedic := false} "kyap",by decide⟩⟩
  intro q
  simp [run_iff,vedicTaking,select_iff,listed,regular_iff,lastPreverb,
    -List.head?_reverse,and_assoc]

private def stack (ps : List String) : Input :=
  {key := "grah",preverbs := ps,vedic := true}

theorem outerPreverbs :
    run vedicTaking (regularCase (stack ["sam","prati"]) "kyap") = true ∧
    run vedicTaking (regularCase (stack ["sam","api"]) "kyap") = true ∧
    run vedicTaking (regularCase (stack ["prati","sam"]) "kyap") = false ∧
    run vedicTaking ⟨stack ["sam","prati"],
      assemble (stack ["prati"]) .object "kyap"⟩ = false := by decide

/- Only grah and kyap continue. Pada means the linguistic word
as affected by taking or separating in recitation, e.g. pragṛhyaṃ
padam. A dependant is controlled by someone else. The outside
relation (e.g. troops outside the town) is specifically feminine.
Partisan denotes one attached to a side. -/
def specialTaking (x : Input) :=
  select ([Referent.word,.dependant,.partisan].contains x.meaning ||
    (x.gender == .f && x.features.contains .outside)) (listed ["grah"] "kyap" x)

def SpecialTaking (q : Query) :=
  (q.x.meaning = .word ∨ q.x.meaning = .dependant ∨ q.x.meaning = .partisan ∨
    (q.x.gender = .f ∧ .outside ∈ q.x.features)) ∧ q.x.key = "grah" ∧ Regular q "kyap"

-- coverage: 3.1.119 | exactSpecialTaking | Give kyap on grah for the four semantic conditions, requiring feminine gender in the outside sense.
-- reading: 3.1.119 | exactSpecialTaking | Kāśikā on pada, dependence, feminine externality and affiliation, without the Vedic or preverb restriction of 118 | Word meaning, gender and spatial relation, verbal analysis, transitivity and proposed formation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactSpecialTaking : RuleExact "3.1.119" (run specialTaking) SpecialTaking := by
  let x : Input :=
    {key := "grah",companion := some (.nominal "grāma" 5),gender := .f,features := [.outside]}
  refine ⟨?_,⟨regularCase x "kyap",by decide⟩,
    ⟨regularCase {x with gender := .m} "kyap",by decide⟩⟩
  intro q
  simp [run_iff,specialTaking,SpecialTaking,select_iff,listed,regular_iff,or_assoc]

-- coverage: 3.1.120 | exactOptional | Permit kyap and ṇyat on both kṛñ and vṛṣ, including the alternative to the short ṛ rule.
-- reading: 3.1.120 | exactOptional | Kāśikā on the different defaults for karoti and varṣati and the two alternatives for each | Verbal entry with accompanying elements, transitivity and marked candidate | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactOptional : RuleExact "3.1.120" (run (optionalKyap ["kṛñ","vṛṣ.rain"]))
    (fun q => (q.x.key = "kṛñ" ∨ q.x.key = "vṛṣ.rain") ∧
      (Regular q "kyap" ∨ Regular q "ṇyat")) := by
  refine ⟨?_,⟨regularCase {key := "kṛñ"} "kyap",by decide⟩,
    ⟨regularCase {key := "kṛñ"} "yat",by decide⟩⟩
  intro q
  simp [optional_iff]

def vehicle (x : Input) :=
  select (x.key == "yuj.join" && x.preverbs.isEmpty && x.meaning == .vehicle)
    [assemble x .object "kyap" (some (substituteFinal "yuj" 'g'))]

-- coverage: 3.1.121 | exactVehicle | Form yugya for a conveyance with kyap and g in place of the last consonant of yuj.
-- reading: 3.1.121 | exactVehicle | Kāśikā taking patra as a conveyance including a draft animal, with Nyāsa on yujir in joining | Lexical entry, preverbs, referent and proposed object word with modified stem | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.121.htm
theorem exactVehicle : RuleExact "3.1.121" (run vehicle)
    (fun q => q.x.key = "yuj.join" ∧ q.x.preverbs = [] ∧ q.x.meaning = .vehicle ∧
      Parses q .object "kyap" (some "yug")) := by
  let x : Input := {key := "yuj.join",meaning := .vehicle}
  refine ⟨?_,⟨regularCase x "kyap" (some "yug"),by decide⟩,
    ⟨regularCase x "kyap",by decide⟩⟩
  intro q
  have h : substituteFinal "yuj" 'g' = "yug" := by decide
  simp [run_iff,vehicle,select_iff,h,parses_iff,and_assoc]

/- The two outcomes carry the very same ṇyat. Marking either
grade directly on the base records the local option in the spelling
of the radical. The later feminine ending is not added here. -/
def conjunction (x : Input) :=
  select (x.key == "vas.dwell" && x.preverbs.isEmpty &&
    x.companion == some (.particle "amā") && x.meaning == .time &&
    [Feature.jointlyDwelling,.sunAndMoon].all x.features.contains)
    (["vas","vās"].map fun s => assemble x .locus "ṇyat" (some s))

def Conjunction (q : Query) :=
  q.x.key = "vas.dwell" ∧ q.x.preverbs = [] ∧
  q.x.companion = some (.particle "amā") ∧ q.x.meaning = .time ∧
  .jointlyDwelling ∈ q.x.features ∧ .sunAndMoon ∈ q.x.features ∧
    (Parses q .locus "ṇyat" (some "vas") ∨ Parses q .locus "ṇyat" (some "vās"))

private def moon : Input :=
  {key := "vas.dwell",companion := some (.particle "amā"),meaning := .time,
   features := [.jointlyDwelling,.sunAndMoon],transitive := false}

-- coverage: 3.1.122 | exactMoon | Give locative ṇyat with optional absence of vṛddhi in amā plus vas for the time of solar and lunar conjunction.
-- reading: 3.1.122 | exactMoon | Kāśikā taking amā as together, the dwelling root and time as locus with the same suffix in both grades | Preceding particle, root, participants and meaning of their relation, proposed formation with grade | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactMoon : RuleExact "3.1.122" (run conjunction) Conjunction := by
  refine ⟨?_,⟨⟨moon,assemble moon .locus "ṇyat" (some "vas")⟩,by decide⟩,
    ⟨⟨moon,assemble moon .locus "yat" (some "vas")⟩,by decide⟩⟩
  intro q
  simp [run_iff,conjunction,Conjunction,select_iff,parses_iff,and_assoc]

/-! ## Ṇyat and the intersection with the earlier kyap grant -/

def wantsNyat : Sound → Bool
  | .rv | .longR | .c _ => true
  | _ => false

def basicNyat (x : Input) :=
  select ((last x.sounds).any wantsNyat) [assemble x (ordinary x) "ṇyat"]

def NyatEnd (xs : List Sound) :=
  (∃ ys, xs = ys ++ [.rv]) ∨ (∃ ys, xs = ys ++ [.longR]) ∨
    ∃ k ys, xs = ys ++ [.c k]

theorem wants_iff (s : Sound) :
    wantsNyat s = true ↔ s = .rv ∨ s = .longR ∨ ∃ k, s = .c k := by
  cases s <;> simp [wantsNyat]

-- coverage: 3.1.124 | exactBasicNyat | Propose ṇyat on consonant-final bases and on bases ending in short or long vocalic r.
-- reading: 3.1.124 | exactBasicNyat | Kāśikā on ṛvarṇa and hal and the source sense of the genitive, before special prescriptions | Base phonemes, preceding elements, transitivity and marked word | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactBasicNyat : RuleExact "3.1.124" (run basicNyat)
    (fun q => NyatEnd q.x.sounds ∧ Regular q "ṇyat") := by
  refine ⟨?_,⟨regularCase {key := "kṛñ",sounds := [.c "k",.rv]} "ṇyat",by decide⟩,
    ⟨regularCase {key := "ji.win",sounds := [.c "j",.i]} "ṇyat",by decide⟩⟩
  intro q
  have h (xs : List Sound) : (last xs).any wantsNyat = true ↔ NyatEnd xs := by
    simp only [matches_iff,wants_iff,and_or_left,exists_or,NyatEnd,← last_iff]
    constructor
    · rintro (⟨_,h,rfl⟩ | ⟨_,h,rfl⟩ | ⟨_,h,k,rfl⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨k,h⟩)
    · rintro (h | h | ⟨k,h⟩)
      · exact .inl ⟨_,h,rfl⟩
      · exact .inr (.inl ⟨_,h,rfl⟩)
      · exact .inr (.inr ⟨_,h,k,rfl⟩)
  simp [run_iff,basicNyat,select_iff,h,regular_iff]

def needed (x : Input) :=
  select (x.features.contains .necessary &&
    [Sound.u,.longU].any (fun v => last x.sounds == some v))
    [assemble x (ordinary x) "ṇyat"]

def Needed (q : Query) :=
  .necessary ∈ q.x.features ∧
    ((∃ ys, q.x.sounds = ys ++ [.u]) ∨ (∃ ys, q.x.sounds = ys ++ [.longU])) ∧
    Regular q "ṇyat"

private def cutting : Input :=
  {key := "lū",sounds := [.c "l",.longU],features := [.necessary]}

-- coverage: 3.1.125 | exactNecessary | Propose ṇyat instead of the general vowel-final yat when a u or ū base conveys necessity.
-- reading: 3.1.125 | exactNecessary | Kāśikā and Nyāsa on necessity conveyed without a required companion word, prior to priority for stu under 109 | Semantic features of the predication, base phonemes, transitivity and proposed word | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.125.htm
theorem exactNecessary : RuleExact "3.1.125" (run needed) Needed := by
  refine ⟨?_,⟨regularCase cutting "ṇyat",by decide⟩,
    ⟨regularCase {cutting with features := []} "ṇyat",by decide⟩⟩
  intro q
  simp [run_iff,needed,Needed,select_iff,List.any_eq_true,or_and_right,exists_or,
    last_iff,regular_iff,and_assoc]

/-- Resolution of the two particular proposals in 109 and 125. -/
def protectedKyap (x : Input) :=
  let proposed := listed six "kyap" x
  if proposed.isEmpty then needed x else proposed

theorem protected_iff (q : Query) :
    run protectedKyap q = true ↔
      (Six q.x ∧ Regular q "kyap") ∨ (¬ Six q.x ∧ Needed q) := by
  have h : (listed six "kyap" q.x).isEmpty = true ↔ ¬ Six q.x := by
    unfold listed
    cases e : six.contains q.x.key
    · have hn : ¬ Six q.x := by simpa [six,Six] using e
      simp [select,hn]
    · have hp : Six q.x := by simpa [six,Six] using e
      simp [select,hp]
  by_cases hx : Six q.x
  · have no : (listed six "kyap" q.x).isEmpty ≠ true := mt h.mp (by exact not_not_intro hx)
    simp only [run_iff,protectedKyap,no,if_false]
    simpa [hx,run_iff] using exactSix.iff_spec q
  · simp only [run_iff,protectedKyap,h.mpr hx,if_true]
    simpa [hx,run_iff] using exactNecessary.iff_spec q

private def praise : Input :=
  {key := "stu",sounds := [.c "s",.c "t",.u],features := [.necessary]}

theorem necessaryPraise :
    run needed (regularCase praise "ṇyat") = true ∧
    run protectedKyap (regularCase praise "ṇyat") = false ∧
    run protectedKyap (regularCase praise "kyap") = true ∧
    run protectedKyap (regularCase cutting "ṇyat") = true := by decide

/-! ## Exceptional formations with preverbs

The first two prescriptions give the specified āy outcome before
the marked affix in nī. At 127 the gārhapatya is the household fire
from which both the southern and the offering fire are drawn.
Intermittent means that the southern fire is not continuously tended.
An origin in a merchant household or a furnace does not suffice.
At 128 the two negative senses are lack of esteem from others and
lack of desire in the person, illustrated by the thief and the
desireless pupil respectively.
-/

def broughtFire (x : Input) :=
  select ((x.preverbs,x.key) == (["ā"],"nīñ") && x.meaning == .southernFire &&
    [Feature.intermittent,.fromHouseholdFire,.offeringFireFromSameSource].all
      x.features.contains)
    [assemble x .object "ṇyat" (some "nāy")]

def BroughtFire (q : Query) :=
  q.x.preverbs = ["ā"] ∧ q.x.key = "nīñ" ∧ q.x.meaning = .southernFire ∧
    .intermittent ∈ q.x.features ∧ .fromHouseholdFire ∈ q.x.features ∧
    .offeringFireFromSameSource ∈ q.x.features ∧ Parses q .object "ṇyat" (some "nāy")

private def southern : Input :=
  {key := "nīñ",preverbs := ["ā"],meaning := .southernFire,
   features := [.intermittent,.fromHouseholdFire,.offeringFireFromSameSource]}

-- coverage: 3.1.127 | exactFire | Give ā-nī the changed nāy and ṇyat for the intermittent southern fire with the specified common origin.
-- reading: 3.1.127 | exactFire | Kāśikā narrowing anitya to the southern fire brought from gārhapatya sharing its origin with āhavanīya | Root and preverb, fire identification, maintenance and source relations, marked proposal | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactFire : RuleExact "3.1.127" (run broughtFire) BroughtFire := by
  refine ⟨?_,⟨regularCase southern "ṇyat" (some "nāy"),by decide⟩,
    ⟨regularCase {southern with features := [.intermittent]} "ṇyat" (some "nāy"),by decide⟩⟩
  intro q
  simp [run_iff,broughtFire,BroughtFire,select_iff,parses_iff,and_assoc]

def led (x : Input) :=
  select ((x.preverbs,x.key) == (["pra"],"nīñ") &&
    [Feature.unesteemed,.desireless].any x.features.contains)
    [assemble x .object "ṇyat" (some "nāy")]

def Led (q : Query) :=
  q.x.preverbs = ["pra"] ∧ q.x.key = "nīñ" ∧
    (.unesteemed ∈ q.x.features ∨ .desireless ∈ q.x.features) ∧
    Parses q .object "ṇyat" (some "nāy")

-- coverage: 3.1.128 | exactLed | Form praṇāyya from pra-nī with nāy and ṇyat for either specified absence of saṃmati.
-- reading: 3.1.128 | exactLed | Kāśikā on both lack of esteem and absence of desire in its interpretation of the Upaniṣadic example | Lexical entry, preverb, interpreted attitudes and proposed object formation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactLed : RuleExact "3.1.128" (run led) Led := by
  let x : Input := {key := "nīñ",preverbs := ["pra"],features := [.desireless]}
  refine ⟨?_,⟨regularCase x "ṇyat" (some "nāy"),by decide⟩,
    ⟨regularCase {x with features := [.esteemed]} "ṇyat" (some "nāy"),by decide⟩⟩
  intro q
  simp [run_iff,led,Led,select_iff,List.any_eq_true,or_and_right,exists_or,parses_iff,and_assoc]

/-! ## Names of sacrifices and the fire altar

In 130 both examples denote the sacrifice as the locus of the Soma
act. The Kāśikā's first derivation uses yat with yuk, preserving
the distinction from the ṇyat of the second. The instrumental case
of kuṇḍa remains available until the compound operation. In 131
agni refers here to the sacrificial fire altar. The sam-vah formation
has both the special samprasāraṇa and lengthening, hence ūh.
-/
def sacrifices (x : Input) :=
  select (x.meaning == .sacrifice && x.features.contains .soma)
    (select ((x.key,x.preverbs,x.companion) == ("pā.drink",[],some (.nominal "kuṇḍa" 3)))
       [assemble x .locus "yat" (some "pāy")] ++
     select ((x.key,x.preverbs,x.companion) == ("ciñ",["sam"],none))
       [assemble x .locus "ṇyat" (some "cāy")])

def Sacrifices (q : Query) :=
  q.x.meaning = .sacrifice ∧ .soma ∈ q.x.features ∧
   ((q.x.key = "pā.drink" ∧ q.x.preverbs = [] ∧
     q.x.companion = some (.nominal "kuṇḍa" 3) ∧ Parses q .locus "yat" (some "pāy")) ∨
    (q.x.key = "ciñ" ∧ q.x.preverbs = ["sam"] ∧ q.x.companion = none ∧
     Parses q .locus "ṇyat" (some "cāy")))

-- coverage: 3.1.130 | exactSacrifices | Produce the two Soma sacrifice names with instrumental kuṇḍa and pāy plus yat or sam and cāy plus ṇyat.
-- reading: 3.1.130 | exactSacrifices | Kāśikā on the two locus derivations with yuk on pibati and the different affix on cinoti | Root entry, preceding material and case, Soma act and sacrifice referent, proposed full formation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.130.htm
theorem exactSacrifices : RuleExact "3.1.130" (run sacrifices) Sacrifices := by
  let x : Input :=
    {key := "pā.drink",meaning := .sacrifice,features := [.soma],
     companion := some (.nominal "kuṇḍa" 3)}
  refine ⟨?_,⟨⟨x,assemble x .locus "yat" (some "pāy")⟩,by decide⟩,
    ⟨⟨x,assemble x .locus "ṇyat" (some "pāy")⟩,by decide⟩⟩
  intro q
  simp [run_iff,sacrifices,Sacrifices,select_iff,parses_iff,and_assoc]

def altars (x : Input) :=
  select (x.meaning == .fireAltar)
    (select (x.key == "ciñ" && [["pari"],["upa"]].contains x.preverbs)
       [assemble x .object "ṇyat" (some "cāy")] ++
     select ((x.key,x.preverbs) == ("vah",["sam"]))
       [assemble x .object "ṇyat" (some "ūh")])

def Altars (q : Query) :=
  q.x.meaning = .fireAltar ∧
    ((q.x.key = "ciñ" ∧ (q.x.preverbs = ["pari"] ∨ q.x.preverbs = ["upa"]) ∧
        Parses q .object "ṇyat" (some "cāy")) ∨
     (q.x.key = "vah" ∧ q.x.preverbs = ["sam"] ∧ Parses q .object "ṇyat" (some "ūh")))

-- coverage: 3.1.131 | exactAltars | Form the three altar terms with āy for pari-ci and upa-ci and exceptional long ū in sam-vah, all with ṇyat.
-- reading: 3.1.131 | exactAltars | Kāśikā with Nyāsa on the two special changes for vah and Bālamanoramā on agni as the altar | Resolved verbal base, prefix sequence, altar reference and proposed changed word | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.131.htm
theorem exactAltars : RuleExact "3.1.131" (run altars) Altars := by
  let x : Input := {key := "vah",preverbs := ["sam"],meaning := .fireAltar}
  refine ⟨?_,⟨regularCase x "ṇyat" (some "ūh"),by decide⟩,
    ⟨regularCase x "ṇyat" (some "uh"),by decide⟩⟩
  intro q
  simp [run_iff,altars,Altars,select_iff,parses_iff,and_assoc]

/- Following Tattvabodhinī, the first word has kyap with ordinary
subsequent tuk. The second, feminine, has the action suffix ya with
explicit tuk. Only the first denotes the altar itself. -/
def building (x : Input) :=
  select (x.key == "ciñ" && x.preverbs.isEmpty)
    (select (x.meaning == .fireAltar && x.companion.isNone)
       [assemble x .object "kyap"] ++
     select (x.meaning == .altarConstruction && x.gender == .f &&
       x.companion == some (.nominal "agni" 6))
       [assemble x .action "ya" (some ("ci" ++ "t"))])

def Building (q : Query) :=
  q.x.key = "ciñ" ∧ q.x.preverbs = [] ∧
   ((q.x.meaning = .fireAltar ∧ q.x.companion = none ∧ Parses q .object "kyap") ∨
    (q.x.meaning = .altarConstruction ∧ q.x.gender = .f ∧
      q.x.companion = some (.nominal "agni" 6) ∧ Parses q .action "ya" (some "cit")))

-- coverage: 3.1.132 | exactBuilding | Distinguish object citya for the altar from feminine action agnicityā with explicit tuk and ya.
-- reading: 3.1.132 | exactBuilding | Tattvabodhinī on kyap for the first and the Śabdakaustubha analysis it reports for the second, with genitive agni | Root, companions and case, referent and gender, proposed marked formation before regular changes | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.132.htm
theorem exactBuilding : RuleExact "3.1.132" (run building) Building := by
  let x : Input :=
    {key := "ciñ",meaning := .altarConstruction,gender := .f,companion := some (.nominal "agni" 6)}
  refine ⟨?_,⟨⟨x,assemble x .action "ya" (some "cit")⟩,by decide⟩,
    ⟨⟨x,assemble x .action "kyap"⟩,by decide⟩⟩
  intro q
  have h : "ci" ++ "t" = "cit" := by decide
  simp [run_iff,building,Building,select_iff,parses_iff,h,and_assoc]

/-! ## The agent prescriptions

The kṛtya heading has ended. In the following rules, agent reference
is independent of transitivity and time. For 135, ik includes both
lengths where available. The three additional roots are jñā of knowing,
prīñ of satisfaction and kṝ of scattering (kirati).
-/

def agents (x : Input) := choose x .agent ["ṇvul","tṛc"]

-- coverage: 3.1.133 | exactAgents | Give both marked agent suffixes ṇvul and tṛc on arbitrary verbal bases.
-- reading: 3.1.133 | exactAgents | Kāśikā on sarvadhātubhyaḥ in the general agent default of 3.4.67 before particular alternatives | Analyzed verbal base, accompanying material and proposal with semantic role | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactAgents : RuleExact "3.1.133" (run agents)
    (fun q => Parses q .agent "ṇvul" ∨ Parses q .agent "tṛc") := by
  refine ⟨?_,⟨actorCase {key := "kṛñ"} "tṛc",by decide⟩,
    ⟨regularCase {key := "kṛñ"} "tṛc",by decide⟩⟩
  intro q
  simp [run_iff,agents,choose_iff,or_and_right,exists_or]

def ik : Sound → Bool
  | .i | .longI | .u | .longU | .rv | .longR | .lv => true
  | _ => false

def Ik (v : Sound) :=
  v = .i ∨ v = .longI ∨ v = .u ∨ v = .longU ∨ v = .rv ∨ v = .longR ∨ v = .lv

theorem ik_iff (v : Sound) : ik v = true ↔ Ik v := by cases v <;> simp [ik,Ik]

def simpleKa (x : Input) :=
  select ((penultimate x.sounds).any ik || ["jñā","prīñ","kṝ.scatter"].contains x.key)
    [assemble x .agent "ka"]

def SimpleKa (q : Query) :=
  ((∃ v, (∃ ys z, q.x.sounds = ys ++ [v,z]) ∧ Ik v) ∨
    q.x.key = "jñā" ∨ q.x.key = "prīñ" ∨ q.x.key = "kṝ.scatter") ∧
    Parses q .agent "ka"

-- coverage: 3.1.135 | exactSimpleKa | Give ka on ik in the upadhā position or on the three additional lexical entries.
-- reading: 3.1.135 | exactSimpleKa | Kāśikā with Nyāsa on prīñ and kirati before particular assignments in the pacādi group compete | Verbal entry and phoneme sequence at selection, preceding material and agentive word | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.135.htm
theorem exactSimpleKa : RuleExact "3.1.135" (run simpleKa) SimpleKa := by
  refine ⟨?_,⟨actorCase {key := "jñā",sounds := [.c "j",.c "ñ",.longA]} "ka",by decide⟩,
    ⟨actorCase {key := "pac",sounds := [.c "p",.a,.c "c"]} "ka",by decide⟩⟩
  intro q
  simp [run_iff,simpleKa,SimpleKa,select_iff,matches_iff,ik_iff,penultimate_iff,parses_iff]

def prefixedKa (x : Input) :=
  select (!x.preverbs.isEmpty && last x.sounds == some .longA) [assemble x .agent "ka"]

private def stand : Input :=
  {key := "sthā",sounds := [.c "s",.c "th",.longA],preverbs := ["pra"],transitive := false}

-- coverage: 3.1.136 | exactPrefixedKa | Give ka to long ā-final verbal bases with an upasarga.
-- reading: 3.1.136 | exactPrefixedKa | Kāśikā on the agentive prefix construction before the specific counterexceptions in 141 | Phonemes at selection, analyzed preverbs and complete agentive proposal | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactPrefixedKa : RuleExact "3.1.136" (run prefixedKa)
    (fun q => q.x.preverbs ≠ [] ∧ (∃ ys, q.x.sounds = ys ++ [.longA]) ∧
      Parses q .agent "ka") := by
  refine ⟨?_,⟨actorCase stand "ka",by decide⟩,⟨actorCase {stand with preverbs := []} "ka",by decide⟩⟩
  intro q
  simp [run_iff,prefixedKa,select_iff,last_iff,parses_iff,and_assoc]

/- We take the first reading, inheriting upasarge, and include the
explicitly reported restriction on ghrā in a fixed designation. The
known alternative with no prefix requirement is not this reading.
Pā means pibati. The roots for smelling, blowing, drinking (dheṭ)
and seeing are the other four. -/
def prefixedSha (x : Input) :=
  select (!x.preverbs.isEmpty &&
    ["pā.drink","ghrā","dhmā","dheṭ","dṛś"].contains x.key &&
    !(x.key == "ghrā" && x.features.contains .name)) [assemble x .agent "śa"]

def PrefixedSha (q : Query) :=
  q.x.preverbs ≠ [] ∧
    (q.x.key = "pā.drink" ∨ q.x.key = "ghrā" ∨ q.x.key = "dhmā" ∨
      q.x.key = "dheṭ" ∨ q.x.key = "dṛś") ∧
    (q.x.key = "ghrā" → .name ∉ q.x.features) ∧ Parses q .agent "śa"

-- coverage: 3.1.137 | exactPrefixedSha | Affix agent śa on the five prefixed bases, excluding the naming use of ghrā.
-- reading: 3.1.137 | exactPrefixedSha | First Kāśikā reading retaining upasarge, with its reported prohibition for ghrā in names and Nyāsa on pā of drinking | Resolved verbal entry, preverbs, naming use and marked sequence with its role | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.137.htm
theorem exactPrefixedSha : RuleExact "3.1.137" (run prefixedSha) PrefixedSha := by
  let x : Input := {key := "ghrā",preverbs := ["vi","ā"]}
  refine ⟨?_,⟨actorCase x "śa",by decide⟩,⟨actorCase {x with features := [.name]} "śa",by decide⟩⟩
  intro q
  simp [run_iff,prefixedSha,PrefixedSha,select_iff,parses_iff,and_assoc]
  intro _ _ _
  by_cases e : q.x.key = "ghrā" <;> simp [e]

/-! ## Two agent alternatives, then general and special ṇa

In 139 the unprefixed alternatives are śa and the ṇa of 141.
The latter rule stops carrying both optionality and the absence
of a preverb. Following the first Nyāsa account of ava-sā,
the special mentions of śyaiṅ and ava-ṣo (both ā-final at this
stage) protect their ṇa against the conflicting ka of 136.
The other lexical keys identify vyadh of striking, sru of motion,
iṇ, hṛñ of taking, lih of taste, śliṣ of embracing and śvas of
breathing. Named preverbs refer to the governing preverb, nearest
the verbal base, while preverbs are unrestricted on the bare entries.
-/

def givePlace (x : Input) :=
  select (x.preverbs.isEmpty && ["dāñ","dhāñ"].contains x.key)
    (choose x .agent ["śa","ṇa"])

-- coverage: 3.1.139 | exactGiving | Offer either śa or ṇa for the unprefixed agent of dāñ or dhāñ.
-- reading: 3.1.139 | exactGiving | Kāśikā and Nyāsa retaining anupasargāt with the option against the later ṇa | Specific verbal entry, preceding preverbs and marked proposal with semantic role | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.139.htm
theorem exactGiving : RuleExact "3.1.139" (run givePlace)
    (fun q => q.x.preverbs = [] ∧ (q.x.key = "dāñ" ∨ q.x.key = "dhāñ") ∧
      (Parses q .agent "śa" ∨ Parses q .agent "ṇa")) := by
  refine ⟨?_,⟨actorCase {key := "dāñ"} "śa",by decide⟩,
    ⟨actorCase {key := "dāñ",preverbs := ["pra"]} "śa",by decide⟩⟩
  intro q
  simp [run_iff,givePlace,select_iff,choose_iff,or_and_right,exists_or,and_assoc]

def overridesKa (x : Input) :=
  x.key == "śyaiṅ" || (x.key == "ṣo.end" && x.preverbs.reverse.head? == some "ava")

def otherPairs : List (String × Option String) :=
  [("sru",some "ā"),("sru",some "sam"),("iṇ",some "ati"),("hṛñ",some "ava")]

def broadNa (x : Input) :=
  select (overridesKa x || last x.sounds == some .longA ||
    ["vyadh","lih","śliṣ","śvas"].contains x.key ||
    otherPairs.contains (x.key,x.preverbs.reverse.head?))
    [assemble x .agent "ṇa"]

def Overrides (x : Input) :=
  x.key = "śyaiṅ" ∨ (x.key = "ṣo.end" ∧ withPrefix x "ava")

def NaClass (x : Input) :=
  Overrides x ∨ (∃ ys, x.sounds = ys ++ [.longA]) ∨
    x.key = "vyadh" ∨ x.key = "lih" ∨ x.key = "śliṣ" ∨ x.key = "śvas" ∨
    (x.key = "sru" ∧ (withPrefix x "ā" ∨ withPrefix x "sam")) ∨
    (x.key = "iṇ" ∧ withPrefix x "ati") ∨ (x.key = "hṛñ" ∧ withPrefix x "ava")

private def dew : Input :=
  {key := "śyaiṅ",preverbs := ["ava"],sounds := [.c "ś",.c "y",.longA]}

theorem overrides_iff (x : Input) : overridesKa x = true ↔ Overrides x := by
  simp [overridesKa,Overrides,lastPreverb,-List.head?_reverse]

-- coverage: 3.1.141 | exactBroadNa | Give ṇa for ā-final bases and all specified roots and combinations, including the two protected against 136.
-- reading: 3.1.141 | exactBroadNa | Kāśikā and Nyāsa ending both restrictions of 140 and identifying ava-ṣo with śyaiṅ as counterexceptions | Root identities, sounds after ā substitution, governing preverbs and proposed agent formation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.141.htm
theorem exactBroadNa : RuleExact "3.1.141" (run broadNa)
    (fun q => NaClass q.x ∧ Parses q .agent "ṇa") := by
  refine ⟨?_,⟨actorCase dew "ṇa",by decide⟩,
    ⟨actorCase {key := "sru",sounds := [.c "s",.c "r",.u]} "ṇa",by decide⟩⟩
  intro q
  simp [run_iff,broadNa,NaClass,overrides_iff,select_iff,otherPairs,lastPreverb,-List.head?_reverse,
    last_iff,parses_iff,and_or_left,or_assoc]

/-- Compare just 136 and 141. Specific mention protects ṇa.
For an ordinary ā-final base with preverb, ka wins instead. -/
def kaAgainstNa (x : Input) :=
  if overridesKa x || (prefixedKa x).isEmpty then broadNa x else prefixedKa x

theorem contraryResolutions :
    run broadNa (actorCase stand "ṇa") = true ∧
    run prefixedKa (actorCase dew "ka") = true ∧
    run kaAgainstNa (actorCase stand "ka") = true ∧
    run kaAgainstNa (actorCase stand "ṇa") = false ∧
    run kaAgainstNa (actorCase dew "ṇa") = true ∧
    run kaAgainstNa (actorCase dew "ka") = false := by decide

def painLeading (x : Input) :=
  select (x.preverbs.isEmpty && ["du.pain","nīñ"].contains x.key)
    [assemble x .agent "ṇa"]

-- coverage: 3.1.142 | exactPainLeading | Add agentive ṇa on the two unprefixed entries dunoti and nayati.
-- reading: 3.1.142 | exactPainLeading | Nyāsa and Bālamanoramā selecting ṭudu of distress to the exclusion of du of movement | Resolved verbal entry, preverb list and complete proposed agent noun | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.142.htm
theorem exactPainLeading : RuleExact "3.1.142" (run painLeading)
    (fun q => q.x.preverbs = [] ∧ (q.x.key = "du.pain" ∨ q.x.key = "nīñ") ∧
      Parses q .agent "ṇa") := by
  refine ⟨?_,⟨actorCase {key := "du.pain"} "ṇa",by decide⟩,
    ⟨actorCase {key := "du.move"} "ṇa",by decide⟩⟩
  intro q
  simp [run_iff,painLeading,select_iff,parses_iff,and_assoc]

/- Only the root grah carries on to 144. We take the 143 option
as distributed by meaning before this further exception intervenes.
The addition for bhū is a separate supplement. -/
def grasp (x : Input) :=
  select (x.key == "grah") <| choose x .agent <|
    match x.meaning with
    | .aquaticAnimal => ["ṇa"]
    | .celestialBody => ["ac"]
    | _ => ["ṇa","ac"]

def Grasp (q : Query) :=
  q.x.key = "grah" ∧
    ((q.x.meaning ≠ .celestialBody ∧ Parses q .agent "ṇa") ∨
     (q.x.meaning ≠ .aquaticAnimal ∧ Parses q .agent "ac"))

private def graspCase (r : Referent) (a : String) : Query :=
  actorCase {key := "grah",meaning := r} a

-- coverage: 3.1.143 | exactGrasp | Distribute ṇa and ac on grah with only ṇa for an aquatic animal and only ac for a heavenly body.
-- reading: 3.1.143 | exactGrasp | Kāśikā on vyavasthitavibhāṣā before the exception of 144, with the additional bhū prescription separate | Lexical entry, interpreted referent, preverbs and complete marked proposal | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.143.htm
theorem exactGrasp : RuleExact "3.1.143" (run grasp) Grasp := by
  refine ⟨?_,⟨graspCase .aquaticAnimal "ṇa",by decide⟩,
    ⟨graspCase .celestialBody "ṇa",by decide⟩⟩
  intro q
  cases h : q.x.meaning <;>
    simp [run_iff,grasp,Grasp,h,select_iff,choose_iff,or_and_right,exists_or]

/- Gṛha literally denotes the dwelling. Kāśikā also gives its use
for a spouse by association with that place. This secondary word
use is represented explicitly alongside the literal one. -/
def house (x : Input) :=
  select (x.key == "grah" && [Referent.house,.spouse].contains x.meaning)
    [assemble x .agent "ka"]

-- coverage: 3.1.144 | exactHouse | Supply ka on grah for the house, including the metonymic household use for a spouse.
-- reading: 3.1.144 | exactHouse | Kāśikā on gehe kartari with the explicitly explained secondary dārāḥ use through residence | Resolved verbal entry and lexical referent, accompanying material and proposed agent form | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.144.htm
theorem exactHouse : RuleExact "3.1.144" (run house)
    (fun q => q.x.key = "grah" ∧ (q.x.meaning = .house ∨ q.x.meaning = .spouse) ∧
      Parses q .agent "ka") := by
  refine ⟨?_,⟨graspCase .spouse "ka",by decide⟩,⟨graspCase .house "ac",by decide⟩⟩
  intro q
  simp [run_iff,house,select_iff,parses_iff,and_assoc]

def chooseGrah (x : Input) := if (house x).isEmpty then grasp x else house x

theorem differentGrasps :
    run chooseGrah (graspCase .aquaticAnimal "ṇa") = true ∧
    run chooseGrah (graspCase .celestialBody "ac") = true ∧
    run chooseGrah (graspCase .house "ka") = true ∧
    run chooseGrah (graspCase .house "ṇa") = false ∧
    run chooseGrah (graspCase .unspecified "ṇa") = true ∧
    run chooseGrah (graspCase .unspecified "ac") = true := by decide

/-! ## Artisans and the final agent readings

For 145 we take the Kāśikā construction with its explicit enumeration
and the loss of the nasal of rañj. Śilpin is the individual who
practises the activity as a craft. The separate proposals on the
singer use gai of singing, as distinguished from the going root gāṅ.
In 147 the additional affix is ṇyuṭ. The split between the two rules
allows just this affix to continue to 148.
-/

def artisan (x : Input) :=
  select (x.features.contains .artisan)
    (select (["nṛt","khan"].contains x.key) [assemble x .agent "ṣvun"] ++
     select (x.key == "rañj")
       [assemble x .agent "ṣvun" (some (String.mk ("rañj".toList.erase 'ñ')))])

def Artisan (q : Query) :=
  .artisan ∈ q.x.features ∧
    (((q.x.key = "nṛt" ∨ q.x.key = "khan") ∧ Parses q .agent "ṣvun") ∨
     (q.x.key = "rañj" ∧ Parses q .agent "ṣvun" (some "raj")))

private def craft (s : String) : Input := {key := s,features := [.artisan]}

-- coverage: 3.1.145 | exactArtisan | Give ṣvun to the artisan agent of nṛt, khan or rañj and delete the nasal of rañj.
-- reading: 3.1.145 | exactArtisan | Kāśikā following the three-root enumeration with its explicit nasal loss, as discussed by Nyāsa | Verbal entry, craft practice of the agent and proposed complete formation with possible changed radical | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.145.htm
theorem exactArtisan : RuleExact "3.1.145" (run artisan) Artisan := by
  let dye := craft "rañj"
  refine ⟨?_,⟨⟨dye,assemble dye .agent "ṣvun" (some "raj")⟩,by decide⟩,
    ⟨actorCase dye "ṣvun",by decide⟩⟩
  intro q
  have h : String.mk ("rañj".toList.erase 'ñ') = "raj" := by decide
  simp [run_iff,artisan,Artisan,select_iff,h,parses_iff]

def singer (a : String) (x : Input) :=
  select (x.key == "gai.sing" && x.features.contains .artisan)
    [assemble x .agent a]

theorem singer_iff (a : String) (q : Query) :
    run (singer a) q = true ↔
    q.x.key = "gai.sing" ∧ .artisan ∈ q.x.features ∧ Parses q .agent a := by
  simp [run_iff,singer,select_iff,parses_iff,and_assoc]

-- coverage: 3.1.146 | exactSinger | Give thakan to the artisan singer from gai.
-- reading: 3.1.146 | exactSinger | Kāśikā and Nyāsa retaining śilpini and taking gāyati to the exclusion of gāṅ of motion | Resolved verbal identity and craft practice, preceding material and proposed full agent noun | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.146.htm
theorem exactSinger : RuleExact "3.1.146" (run (singer "thakan"))
    (fun q => q.x.key = "gai.sing" ∧ .artisan ∈ q.x.features ∧
     Parses q .agent "thakan") := by
  refine ⟨singer_iff _,⟨actorCase (craft "gai.sing") "thakan",by decide⟩,
    ⟨actorCase (craft "gāṅ.move") "thakan",by decide⟩⟩

-- coverage: 3.1.147 | exactOtherSinger | Add the ṇyuṭ formation for the same artisan singer.
-- reading: 3.1.147 | exactOtherSinger | Kāśikā taking ca to continue the singing base, adding ṇyuṭ alongside the thakan of the preceding rule | Lexical root and craft practice, accompanying material and marked agent noun | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.147.htm
theorem exactOtherSinger : RuleExact "3.1.147" (run (singer "ṇyuṭ"))
    (fun q => q.x.key = "gai.sing" ∧ .artisan ∈ q.x.features ∧
     Parses q .agent "ṇyuṭ") := by
  refine ⟨singer_iff _,⟨actorCase (craft "gai.sing") "ṇyuṭ",by decide⟩,
    ⟨actorCase {key := "gai.sing"} "ṇyuṭ",by decide⟩⟩

def singerChoices (x : Input) := singer "thakan" x ++ singer "ṇyuṭ" x

theorem bothSingers (q : Query) :
    run singerChoices q = true ↔
    q.x.key = "gai.sing" ∧ .artisan ∈ q.x.features ∧
      (Parses q .agent "thakan" ∨ Parses q .agent "ṇyuṭ") := by
  rw [run_iff,singerChoices,List.mem_append,← run_iff,← run_iff]
  simp only [singer_iff,and_or_left]

/- Hāk of abandoning is used of rice that gives up water.
Hāṅ of motion is used of time passing things by. Neither needs an
artisan. The semantic pairings are those of Kāśikā and Nyāsa. -/
def yearRice (x : Input) :=
  let pairs : List (String × Referent) := [("hāk",.rice),("hāṅ",.time)]
  select (pairs.contains (x.key,x.meaning)) [assemble x .agent "ṇyuṭ"]

-- coverage: 3.1.148 | exactYearRice | Carry only ṇyuṭ to hāk for rice and hāṅ for time.
-- reading: 3.1.148 | exactYearRice | Kāśikā and Nyāsa distinguishing jahāti and jihīte by the sense of their agent | Homonymous entry, rice or time reference, preceding material and proposed sequence | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.148.htm
theorem exactYearRice : RuleExact "3.1.148" (run yearRice)
    (fun q => ((q.x.key = "hāk" ∧ q.x.meaning = .rice) ∨
      (q.x.key = "hāṅ" ∧ q.x.meaning = .time)) ∧ Parses q .agent "ṇyuṭ") := by
  refine ⟨?_,⟨actorCase {key := "hāk",meaning := .rice} "ṇyuṭ",by decide⟩,
    ⟨actorCase {key := "hāṅ",meaning := .rice} "ṇyuṭ",by decide⟩⟩
  intro q
  simp [run_iff,yearRice,select_iff,parses_iff]

def skilled (x : Input) :=
  select (x.features.contains .proficient && ["pru","sṛ","lū"].contains x.key)
    [assemble x .agent "vun"]

-- coverage: 3.1.149 | exactSkilled | Give vun to the skilled agent of pru, sṛ or lū, even at a single performance.
-- reading: 3.1.149 | exactSkilled | Kāśikā and Nyāsa on samabhihāra as excellence in this use, excluding repetition alone | Resolved root, performance quality and repetition, associated words and marked proposal | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.149.htm
theorem exactSkilled : RuleExact "3.1.149" (run skilled)
    (fun q => .proficient ∈ q.x.features ∧
      (q.x.key = "pru" ∨ q.x.key = "sṛ" ∨ q.x.key = "lū") ∧ Parses q .agent "vun") := by
  refine ⟨?_,⟨actorCase {key := "lū",features := [.proficient]} "vun",by decide⟩,
    ⟨actorCase {key := "lū",features := [.repeated]} "vun",by decide⟩⟩
  intro q
  simp [run_iff,skilled,select_iff,parses_iff,and_assoc]

/- At 150 a benediction is a wish expressed by the speaker that the
referent perform the very act expressed by the verbal analysis.
The discourse input identifies acts independently of lexical identity.
For example, two occasions of living or rejoicing could be separately
at issue. Wishes about one do not license the other. -/

structure Wish where
  speaker : Nat
  actor : Nat
  act : Nat
  deriving DecidableEq

structure Discourse where
  q : Query
  utterer : Nat
  referent : Nat
  actOfVerb : Nat
  blessings : List Wish

def bless (d : Discourse) :=
  d.blessings.contains ⟨d.utterer,d.referent,d.actOfVerb⟩ &&
    d.q.y == assemble d.q.x .agent "vun"

def Blessed (d : Discourse) :=
  (∃ w ∈ d.blessings, w.speaker = d.utterer ∧ w.actor = d.referent ∧
    w.act = d.actOfVerb) ∧ Parses d.q .agent "vun"

private def life : Discourse :=
  ⟨actorCase {key := "jīv",transitive := false} "vun",2,3,4,[⟨2,3,4⟩]⟩

-- coverage: 3.1.150 | exactBlessing | Affix vun to any verbal base when the speaker wishes this very action of the designated agent.
-- reading: 3.1.150 | exactBlessing | Kāśikā on dhātumātra and Tattvabodhinī on the benediction belonging to the speaker, with the agent as referent | Identified speaker, agent and verbal event, actual discourse wishes, verbal analysis and proposed word | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.150.htm
theorem exactBlessing : RuleExact "3.1.150" bless Blessed := by
  refine ⟨?_,⟨life,by decide⟩,⟨{life with utterer := 1},by decide⟩⟩
  intro d
  simp only [bless,Blessed,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,parses_iff]
  apply and_congr_left
  intro _
  constructor
  · intro h
    exact ⟨_,h,rfl,rfl,rfl⟩
  · rintro ⟨⟨s,a,e⟩,h,hs,ha,he⟩
    change s = _ at hs
    change a = _ at ha
    change e = _ at he
    simpa [hs,ha,he] using h

end Panini.Certified.KrtFormation
