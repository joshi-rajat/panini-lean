import Std

/-!
# Local case selection in Aṣṭādhyāyī 2.3.20–39

Text from rows 481–500 (one-based) of the pinned panini-3983 data.
Readings and example contrasts follow the Kāśikāvṛtti on the individual rules.
See https://sanskritvidya.com/panini/2/3/20 and the Sanskrit Documents edition,
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.21.htm
through https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.39.htm .

Each function receives one parsed construction with semantic roles and lexical
senses already resolved. Lists enumerate local alternatives, with no ranking.
An empty list means the construction supplies no case here. All inputs concern
relations still to be expressed (2.3.1), except where this is an explicit input.
We do not infer roles from a string, realize inflectional endings, or decide
competition with rules elsewhere. The lexica contain normalized lemmas.
-/

namespace Panini.Batch.B025

inductive Case where
  | nom | acc | ins | dat | abl | gen | loc
  deriving DecidableEq, Repr

open Case

/-- Agreement gives one pair per alternative, excluding mixed pairs. -/
def agree (xs : List Case) : List (Case × Case) :=
  xs.map fun c => (c, c)

theorem agree_iff (xs : List Case) (u v : Case) :
    (u, v) ∈ agree xs ↔ u ∈ xs ∧ u = v := by
  simp [agree]
  constructor <;> rintro ⟨h, rfl⟩ <;> exact ⟨h, rfl⟩

/-! ## 2.3.20–22. Signs and the object of sam-jñā

For a bodily defect the property of a part is predicated of its owner.
The separate sign of a class or state excludes marks absorbed in a compound,
as in the Kāśikā on 2.3.21. The verb fragment uses finite transitive
non-recollective readings with ordinary object marking under 2.3.2.
-/

inductive Evidence where
  | limb (part owner subject : Nat) (impaired : Bool)
  | sign (identifiesKind inCompound : Bool)

def evidenceCases : Evidence → List Case
  | .limb part owner subject impaired =>
      if impaired = true ∧ owner = subject ∧ part ≠ owner then [ins] else []
  | .sign identifiesKind inCompound =>
      if identifiesKind && !inCompound then [ins] else []

-- coverage: 2.3.20 | limb_instrumental | A distinct impaired part characterizes its owner, excluding predication of the part itself.
theorem limb_instrumental (part owner subject : Nat) (impaired : Bool) :
    ins ∈ evidenceCases (.limb part owner subject impaired) ↔
      impaired = true ∧ owner = subject ∧ part ≠ subject := by
  unfold evidenceCases
  split <;> simp_all

-- coverage: 2.3.21 | free_sign | A separate mark indicating a class or state is instrumental, excluding a compounded mark.
theorem free_sign (kind compounded : Bool) :
    ins ∈ evidenceCases (.sign kind compounded) ↔ kind = true ∧ compounded = false := by
  cases kind <;> cases compounded <;> decide

-- Contrast akṣṇā kāṇaḥ with akṣi kāṇam asya, using 1 for the eye and 2 for its owner.
example : evidenceCases (.limb 1 2 2 true) = [ins] ∧
          evidenceCases (.limb 1 2 1 true) = [] := by decide

def objectCases (preverb : Option String) (root : String) : List Case :=
  if preverb = some "सम्" ∧ root = "ज्ञा" then [acc, ins] else [acc]

-- coverage: 2.3.22 | object_alternative | Finite non-recollective objects retain accusative and gain instrumental precisely for sam plus jñā.
theorem object_alternative (p : Option String) (r : String) :
    acc ∈ objectCases p r ∧
    (ins ∈ objectCases p r ↔ p = some "सम्" ∧ r = "ज्ञा") := by
  unfold objectCases
  split <;> simp_all

example : objectCases none "ज्ञा" = [acc] ∧
    objectCases (some "सम्") "ज्ञा" = [acc, ins] ∧
    objectCases (some "सम्") "गम्" = [acc] := by decide

/-! ## 2.3.23–27. Causal expressions

The bare construction distinguishes an ordinary cause from a debt and a
quality. An agentive cause already takes the instrumental under 2.3.18.
We follow the direct gender restriction of 2.3.25, excluding extensions
via rule splitting. The separate construction with explicit hetu models
the agreeing pairs in annasya hetoḥ, kena hetunā and kasya hetoḥ.
The broader usage note on near-synonyms and further cases is outside scope.
See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.24.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.27.htm .
-/

inductive Reason where
  | ordinary | debt | quality (feminine : Bool)
  deriving DecidableEq

def bareReason (r : Reason) (agent : Bool) : List Case :=
  if agent then [ins] else
    match r with
    | .debt => [abl]
    | .quality false => [ins, abl]
    | _ => [ins]

-- coverage: 2.3.23 | cause_default | Instrumental survives for bare causes except the non-agentive debt in this fragment.
theorem cause_default (r : Reason) (agent : Bool) :
    ins ∈ bareReason r agent ↔ agent = true ∨ r ≠ .debt := by
  cases agent <;> cases r with
  | quality f => cases f <;> decide
  | _ => decide

-- coverage: 2.3.24 | debt_exception | A non-agentive causal debt alone replaces the ordinary instrumental by ablative.
theorem debt_exception (r : Reason) (agent : Bool) :
    bareReason r agent = [abl] ↔ r = .debt ∧ agent = false := by
  cases agent <;> cases r with
  | quality f => cases f <;> decide
  | _ => decide

-- coverage: 2.3.25 | quality_choice | Bare non-agentive quality nouns allow both instrumental and ablative exactly when non-feminine.
theorem quality_choice (r : Reason) :
    (ins ∈ bareReason r false ∧ abl ∈ bareReason r false) ↔ r = .quality false := by
  cases r with
  | quality f => cases f <;> decide
  | _ => decide

def namedReason (head : String) (pronominal : Bool) : List (Case × Case) :=
  if head = "हेतु" then agree (if pronominal then [gen, ins] else [gen]) else []

-- coverage: 2.3.26 | explicit_hetu | A non-pronominal cause paired with the overt lemma hetu receives matching genitives.
theorem explicit_hetu (head : String) (u v : Case) :
    (u, v) ∈ namedReason head false ↔ head = "हेतु" ∧ u = gen ∧ v = gen := by
  by_cases h : head = "हेतु" <;> simp [namedReason, h, agree_iff, eq_comm]
  rintro rfl
  exact eq_comm

-- coverage: 2.3.27 | pronoun_hetu | Adding a pronoun to hetu enables a second agreeing pair without allowing mixed cases.
theorem pronoun_hetu (pronoun : Bool) (u v : Case) :
    (u, v) ∈ namedReason "हेतु" pronoun ↔
      u = v ∧ (u = gen ∨ (pronoun = true ∧ u = ins)) := by
  cases pronoun <;> simp [namedReason, agree_iff, and_comm]

example : (ins, gen) ∉ namedReason "हेतु" true ∧
    (ins, ins) ∉ namedReason "हेतु" false := by decide

/-! ## 2.3.28 and 2.3.36. Spatial roles

Use only a departure between distinct places and a stay at a place.
Input place identifiers select the queried participant. The departure is
viewed as separation, and the stay as spatial support. Other sources, goals,
times, intervals and the locative uses of distance expressions are separate.
-/

inductive Scene where
  | depart (start finish : Nat)
  | stay (site : Nat)

def placeCases (e : Scene) (place : Nat) (expressed : Bool) : List Case :=
  if expressed then [] else
    match e with
    | .depart start finish => if start ≠ finish ∧ place = start then [abl] else []
    | .stay site => if place = site then [loc] else []

-- coverage: 2.3.28 | departure_source | Ablative is licensed for an unexpressed point of departure between distinct places.
theorem departure_source (start finish site : Nat) (expressed : Bool) :
    abl ∈ placeCases (.depart start finish) site expressed ↔
      expressed = false ∧ start ≠ finish ∧ site = start := by
  cases expressed <;> simp [placeCases]

-- coverage: 2.3.36 | stay_locus | A stationary event licenses locative at its unexpressed locus, with the distance extension proved separately.
theorem stay_locus (site place : Nat) (expressed : Bool) :
    loc ∈ placeCases (.stay site) place expressed ↔ expressed = false ∧ place = site := by
  cases expressed <;> simp [placeCases]

example : placeCases (.depart 5 9) 9 false = [] ∧
    placeCases (.depart 5 9) 5 true = [] ∧ placeCases (.stay 5) 5 false = [loc] := by
  decide

/-! ## 2.3.29–32, 34 and 39. Government by an associated word

The query concerns the **dependent** of a licensed governor. The lexical list
for 2.3.29 samples literal and synonymous readings plus a directional word.
Derived forms use just dakṣiṇa and uttara, with a supplied derivational
suffix. No ending is inferred from spelling. We follow the Kāśikā's division
of 2.3.31 to retain genitive with enap, and of 2.3.32 to include accusative.
See the Nyāsa and Bālamanoramā on
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.29.htm
and the Kāśikā on
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.31.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.32.htm .
-/

def offer (words : List String) (word : String) (choices : List Case) : List Case :=
  if word ∈ words then choices else []

theorem offer_iff (words : List String) (word : String) (choices : List Case) (c : Case) :
    c ∈ offer words word choices ↔ word ∈ words ∧ c ∈ choices := by
  unfold offer
  split <;> simp_all

def contrasts := ["अन्य", "भिन्न", "आरात्", "इतर", "ऋते", "पूर्व"]
def separatives := ["पृथक्", "विना", "नाना"]
def distances := ["दूर", "विप्रकृष्ट", "अन्तिक", "अभ्याश"]
def relations := ["स्वामिन्", "ईश्वर", "अधिपति", "दायाद", "साक्षिन्", "प्रतिभू", "प्रसूत"]
def directions := ["दक्षिण", "उत्तर"]

inductive Ending where
  | ac | ahi | atasuc | enap
  deriving DecidableEq

inductive Governor where
  | plain (word : String)
  | derived (stem : String) (ending : Ending)

def dependentCases : Governor → List Case
  | .plain w =>
      offer contrasts w [abl] ++
      (offer separatives w [acc, ins, abl] ++
      (offer distances w [abl, gen] ++ offer relations w [gen, loc]))
  | .derived stem ending =>
      offer directions stem (match ending with
        | .ac | .ahi => [abl]
        | .atasuc => [gen]
        | .enap => [acc, gen])

-- coverage: 2.3.29 | directional_ablative | The dependent of dakṣiṇa or uttara in āc or āhi takes ablative, unlike atasuc and enap.
theorem directional_ablative (stem : String) (ending : Ending) :
    abl ∈ dependentCases (.derived stem ending) ↔
      stem ∈ directions ∧ (ending = .ac ∨ ending = .ahi) := by
  cases ending <;> simp [dependentCases, offer_iff]

theorem plain_ablative (word : String) :
    abl ∈ dependentCases (.plain word) ↔
      word ∈ contrasts ∨ word ∈ separatives ∨ word ∈ distances := by
  simp [dependentCases, offer_iff]

-- coverage: 2.3.30 | directional_genitive | Atasuc licenses genitive on the dependent, retained with enap in this two-stem model.
theorem directional_genitive (stem : String) (ending : Ending) :
    gen ∈ dependentCases (.derived stem ending) ↔
      stem ∈ directions ∧ (ending = .atasuc ∨ ending = .enap) := by
  cases ending <;> simp [dependentCases, offer_iff]

-- coverage: 2.3.31 | enap_choice | Only enap among four directional suffixes permits both accusative and genitive on the dependent.
theorem enap_choice (stem : String) (ending : Ending) :
    (acc ∈ dependentCases (.derived stem ending) ∧
      gen ∈ dependentCases (.derived stem ending)) ↔
      stem ∈ directions ∧ ending = .enap := by
  cases ending <;> simp [dependentCases, offer_iff]

-- Compare dakṣiṇā grāmāt, dakṣiṇato grāmasya, dakṣiṇena grāmam / grāmasya.
example : dependentCases (.derived "दक्षिण" .ac) = [abl] ∧
    dependentCases (.derived "दक्षिण" .atasuc) = [gen] ∧
    dependentCases (.derived "दक्षिण" .enap) = [acc, gen] ∧
    dependentCases (.plain "ऋते") = [abl] := by decide

-- coverage: 2.3.32 | separation_choices | The three plain governors yielding instrumental also grant accusative and ablative in this lexicon.
theorem separation_choices (word : String) :
    (ins ∈ dependentCases (.plain word) ↔ word ∈ separatives) ∧
    (word ∈ separatives → dependentCases (.plain word) = [acc, ins, abl]) := by
  constructor
  · simp [dependentCases, offer_iff]
  · simp only [separatives, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl) <;> decide

/-! ## 2.3.33. A quality functioning as a means

The extra ablative requires both a non-substantial reading and the role of
instrument. This distinguishes stokena muktaḥ from stokena viṣeṇa hataḥ
and the adverbial accusative stokaṃ muñcati in the Kāśikā.
See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.33.htm .
-/

def smallQuantities := ["स्तोक", "अल्प", "कृच्छ्र", "कतिपय"]

inductive Use where
  | means | adverbialObject
  deriving DecidableEq

def quantityCases (word : String) (substantive : Bool) : Use → List Case
  | .means => [ins] ++ (if substantive then [] else offer smallQuantities word [abl])
  | .adverbialObject => [acc]

-- coverage: 2.3.33 | quantity_ablative | An extra ablative requires one of four words, non-substantial reference and instrumental function.
theorem quantity_ablative (word : String) (subst : Bool) (role : Use) :
    abl ∈ quantityCases word subst role ↔
      word ∈ smallQuantities ∧ subst = false ∧ role = .means := by
  cases role <;> cases subst <;> simp [quantityCases, offer_iff]

theorem quantity_keeps_instrumental (word : String) (subst : Bool) :
    ins ∈ quantityCases word subst .means := by
  simp [quantityCases]

example : quantityCases "स्तोक" false .means = [ins, abl] ∧
    quantityCases "स्तोक" true .means = [ins] ∧
    quantityCases "स्तोक" false .adverbialObject = [acc] := by decide

/-! ## 2.3.34–36. A distance expression has two distinct case slots

The first slot is the non-substantival expression of distance itself, the
second the point of reference. The choices are combined independently in
this local model. A substantive adjective agreeing with its noun (e.g.
dūraḥ panthāḥ) would need ordinary agreement and is excluded.
See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.35.htm
and https://sanskritvidya.com/panini/2/3/36 .
-/

-- coverage: 2.3.34 | distance_reference | The reference point takes ablative or genitive for four listed far and near governors.
theorem distance_reference (word : String) (hw : word ∈ distances) :
    dependentCases (.plain word) = [abl, gen] := by
  simp only [distances, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> decide

def distanceBase (word : String) (substantive : Bool) : List Case :=
  if substantive then [] else offer distances word [acc, ins, abl]

-- coverage: 2.3.35 | distance_head | Non-substantival distance words receive accusative, instrumental and ablative before the locative extension.
theorem distance_head (word : String) (subst : Bool) (c : Case) :
    c ∈ distanceBase word subst ↔
      subst = false ∧ word ∈ distances ∧ (c = acc ∨ c = ins ∨ c = abl) := by
  cases subst <;> simp [distanceBase, offer_iff]

def independent (heads deps : List Case) : List (Case × Case) :=
  heads.flatMap fun x => deps.map fun y => (x, y)

theorem independent_iff (heads deps : List Case) (h d : Case) :
    (h, d) ∈ independent heads deps ↔ h ∈ heads ∧ d ∈ deps := by
  simp [independent]

def distancePhrase (word : String) (substantive : Bool) : List (Case × Case) :=
  let heads := distanceBase word substantive ++
    (if substantive then [] else offer distances word [loc])
  independent heads (dependentCases (.plain word))

theorem distance_with_locative (word : String) (hw : word ∈ distances) (h d : Case) :
    (h, d) ∈ distancePhrase word false ↔
      (h = acc ∨ h = ins ∨ h = abl ∨ h = loc) ∧ (d = abl ∨ d = gen) := by
  simp only [distancePhrase, independent_iff]
  simp [distanceBase, offer, hw, distance_reference word hw]

theorem eight_distance_pairs (word : String) (hw : word ∈ distances) :
    (distancePhrase word false).length = 8 ∧ (distancePhrase word false).Nodup := by
  simp only [distancePhrase, distanceBase, Bool.false_eq_true, if_false, offer, if_pos hw,
    distance_reference word hw]
  decide

theorem substantive_excluded (word : String) : distancePhrase word true = [] := by
  simp [distancePhrase, distanceBase, independent]

example : (loc, gen) ∈ distancePhrase "दूर" false ∧
    (gen, loc) ∉ distancePhrase "दूर" false ∧
    (ins, abl) ∈ distancePhrase "अन्तिक" false := by decide

/-! ## 2.3.37–38. Absolute constructions

Inputs describe a directed indication relation, whose first endpoint
characterizes the second. The relation itself is supplied, so two events
merely co-occurring do not entail an absolute. Both endpoints must be
actions and the actions must be distinct. The output pair concerns the
participant of the indicating action and its agreeing participle.
The ordinary temporal use and the extra sense of disregard follow
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.37.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.38.htm .
For the agreeing participle see https://prakrit.info/vrddhi/grammar/chapter-6/ .
-/

inductive Referent where
  | entity (id : Nat)
  | action (id : Nat)
  deriving DecidableEq

def absoluteCases (indicator indicated : Referent) (disregard : Bool) :
    List (Case × Case) :=
  match indicator, indicated with
  | .action a, .action b =>
      if a = b then [] else agree ([loc] ++ if disregard then [gen] else [])
  | _, _ => []

-- coverage: 2.3.37 | locative_absolute | Within a reference relation, a locative pair requires two distinct actions and survives disregard.
theorem locative_absolute (x y : Referent) (disregard : Bool) :
    (loc, loc) ∈ absoluteCases x y disregard ↔
      ∃ a b, x = .action a ∧ y = .action b ∧ a ≠ b := by
  cases x <;> cases y <;> simp [absoluteCases, agree_iff]

-- coverage: 2.3.38 | genitive_absolute | Disregard adds a matching genitive pair only where the locative absolute is already available.
theorem genitive_absolute (x y : Referent) (disregard : Bool) :
    (gen, gen) ∈ absoluteCases x y disregard ↔
      (loc, loc) ∈ absoluteCases x y disregard ∧ disregard = true := by
  cases x <;> cases y <;> cases disregard <;> simp [absoluteCases, agree_iff]
  all_goals split <;> simp_all [agree_iff]

theorem absolute_agreement (x y : Referent) (disregard : Bool) (u v : Case)
    (h : (u, v) ∈ absoluteCases x y disregard) : u = v := by
  cases x <;> cases y <;> simp [absoluteCases, agree_iff] at h
  exact h.2.2

example : absoluteCases (.entity 1) (.action 2) true = [] ∧
    absoluteCases (.action 1) (.entity 2) false = [] ∧
    absoluteCases (.action 1) (.action 1) true = [] ∧
    absoluteCases (.action 1) (.action 2) true = [(loc, loc), (gen, gen)] := by decide

/-! ## 2.3.39. Genitive and locative as alternatives for a dependent

Use the seven literal relational lemmas in the Kāśikā's examples, such as
gavāṃ svāmī and goṣu svāmī. These are plain heads in the shared lexicon.
See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.39.htm .
-/

-- coverage: 2.3.39 | relational_choice | Exactly seven relational lemmas give their dependent the genitive and locative pair in the plain lexicon.
theorem relational_choice (word : String) :
    dependentCases (.plain word) = [gen, loc] ↔ word ∈ relations := by
  constructor
  · intro h
    have hloc : loc ∈ dependentCases (.plain word) := by simp [h]
    simpa [dependentCases, offer_iff] using hloc
  · intro hw
    simp only [relations, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

example : dependentCases (.plain "स्वामिन्") = [gen, loc] ∧
    loc ∉ dependentCases (.plain "दूर") ∧
    gen ∉ dependentCases (.plain "विना") := by decide

end Panini.Batch.B025
