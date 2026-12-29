import Std

/-!
# Aṣṭādhyāyī 3.3.24–43 • local nominal derivations

Text: ashtadhyayi-com/data, 1ad4bfdf, sūtras 33024–33043.
Interpretation and contrasts follow the Kāśikāvṛtti ad loc.
<https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/तृतीयः_पादः>.
See also the Nyāsa on the coordinated lists in 3.3.37 and the interpretation
of hand-taking in 3.3.40, respectively
<https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.37.htm> and
<https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.40.htm>.

Assume the relevant bhāva or non-agent naming use under 3.3.18–19.
A successful selection in the first section contributes ghañ. Failure
means only that this fragment supplies no such derivation. In particular
other preverbs have their own rules, and 3.3.113 can allow alternatives.
Inputs have at most one preverb, one lexeme and one intended sense.
For ci only the preverb contexts exemplified in the commentary are used.
Forms are unaccented SLP1 stems (or the two metrical compounds), without
case endings. Joins, grades and retroflexion cover just these examples.
-/

namespace Panini.Batch.B050

inductive Preverb where
  | bare | vi | ava | ud | pra | nir | abhi | ni | sam | pari | upa | aa
  deriving DecidableEq, Repr

/-- The two gṝ readings are distinguished, as are the two kṝ readings.
    The two pū roots share one input, and stṛ/stṝ is normalized as the
    covering root here. The two śru/sru roots have distinct onsets. -/
inductive Root where
  | shri | nii | bhu | kshu | hear | dru | stu | flow | puu | luu
  | sound | swallow | scatter | harm | cover | grah | go | lie | ci
  deriving DecidableEq, Repr

def spelling : Root → String
  | .shri => "Sri"
  | .nii => "nI"
  | .bhu => "BU"
  | .kshu => "kzu"
  | .hear => "Sru"
  | .dru => "dru"
  | .stu => "stu"
  | .flow => "sru"
  | .puu => "pU"
  | .luu => "lU"
  | .sound | .swallow => "gF"
  | .scatter | .harm => "kF"
  | .cover => "stf"
  | .grah => "grah"
  | .go => "i"
  | .lie => "SI"
  | .ci => "ci"

inductive Metre where
  | pankti | brhati
  deriving DecidableEq, Repr

/-- Extent of speech differs from physical breadth. The fist denotes a
    grip, distinct from a unit of measure. "Proper" models abhreṣa and
    "turn" models an uninterrupted succession. A group may be described
    by membership or by the physical arrangement of bodies. -/
inductive Sense where
  | ordinary | grain | sacrifice | extent (ofSpeech : Bool) | metre (m : Metre)
  | fist | dice | proper | turn | picking (withinReach theft : Bool)
  | residence | altar | body | heaping | multitude | group (living stacked : Bool)
  deriving DecidableEq, Repr

/-- Each case uses ghañ. The latter two record additional operations. -/
inductive Plan where
  | regular | initialK | metric (m : Metre)
  deriving DecidableEq, Repr

def allow (b : Bool) : Option Plan := if b then some .regular else none

/-- The inherited ud/ni pair licenses both readings of gṝ and the more
    restricted scattering kṝ. -/
def udNi : Preverb → Bool
  | .ud | .ni => true
  | _ => false

def chooseCi (p : Preverb) (s : Sense) : Option Plan :=
  match p, s with
  | .pra, .picking near theft => allow (near && !theft)
  | .ni, .residence | .aa, .altar | .bare, .body | .ni, .heaping => some .initialK
  | .ni, .group living stacked =>
      if living && !stacked then some .initialK else none
  | _, _ => none

def selectGhan (p : Preverb) (r : Root) (s : Sense) : Option Plan :=
  match r with
  | .shri | .bhu => allow (p == .bare)
  | .nii => allow (p == .bare || p == .ava || p == .ud || (p == .pari && s == .dice))
  | .kshu | .hear => allow (p == .vi)
  | .dru | .flow => allow (p == .pra)
  | .stu => allow (p == .pra || (p == .sam && s == .sacrifice))
  | .puu => allow (p == .nir)
  | .luu => allow (p == .abhi)
  | .sound | .swallow => allow (udNi p)
  | .scatter => allow (udNi p && s == .grain)
  | .harm => none
  | .cover =>
      match p, s with
      | .pra, .sacrifice => none
      | .pra, _ | .vi, .extent false => some .regular
      | .vi, .metre m => some (.metric m)
      | _, _ => none
  | .grah => allow (p == .ud || (p == .sam && s == .fist))
  | .go => allow ((p == .ni && s == .proper) || (p == .pari && s == .turn))
  | .lie => allow ((p == .vi || p == .upa) && s == .turn)
  | .ci => chooseCi p s

/-! ## Realization

The strong grade plus a gives the local ghañ realization. The weak grade
is provided separately for contrast with ac/ap examples. This comparison
does not decide whether ac or ap is independently licensed.
-/

def beforeA (strong : Bool) (base : String) : String :=
  let a := if strong then "A" else "a"
  match base.toList.reverse with
  | 'i' :: rest | 'I' :: rest => String.mk rest.reverse ++ a ++ "y"
  | 'u' :: rest | 'U' :: rest => String.mk rest.reverse ++ a ++ "v"
  | 'f' :: rest | 'F' :: rest => String.mk rest.reverse ++ a ++ "r"
  | c :: 'u' :: rest => String.mk rest.reverse ++ "o" ++ String.singleton c
  | c :: 'i' :: rest => String.mk rest.reverse ++ "e" ++ String.singleton c
  | c :: 'a' :: rest => String.mk rest.reverse ++ a ++ String.singleton c
  | _ => base

/-- Only the first consonant can change under 3.3.41–42. -/
def initialK (xs : List Char) : List Char :=
  match xs with
  | 'c' :: rest => 'k' :: rest
  | _ => xs

theorem initialK_preserves_tail (xs : List Char) : (initialK xs).tail = xs.tail := by
  cases xs with
  | nil => rfl
  | cons c rest =>
      by_cases h : c = 'c'
      · subst c; rfl
      · simp [initialK, h]

/-- In the metrical compounds use the specific spelling of 8.3.94
    (<https://sanskritdocuments.org/~sanskrit/learning_tools/sarvanisutrani/8.3.94.htm>). -/
def metricOnset : List Char → List Char
  | 's' :: 't' :: rest => 'z' :: 'w' :: rest
  | xs => xs

def adjust (plan : Plan) (base : String) : String :=
  match plan with
  | .regular => base
  | .initialK => String.mk (initialK base.toList)
  | .metric _ => String.mk (metricOnset base.toList)

def retroN : List Char → List Char
  | 'n' :: rest => 'R' :: rest
  | xs => xs

def join (p : Preverb) (base : String) : String :=
  let first := base.toList.head?
  let vowel := first == some 'a' || first == some 'A'
  match p with
  | .bare => base
  | .vi => "vi" ++ base
  | .ava => "ava" ++ base
  | .ud => (if first == some 'n' then "un" else if first == some 'k' then "ut" else "ud") ++ base
  | .pra => "pra" ++ String.mk (retroN base.toList)
  | .nir => (if first == some 'p' then "niz" else "nir") ++ base
  | .abhi => "aBi" ++ base
  | .ni => (if vowel then "ny" else "ni") ++ base
  | .sam => (if first == some 'g' then "saN" else "saM") ++ base
  | .pari => (if vowel then "pary" else "pari") ++ String.mk (retroN base.toList)
  | .upa => "upa" ++ base
  | .aa => "A" ++ base

def endMember : Plan → String
  | .metric .pankti => "paNkti"
  | .metric .brhati => "bfhatI"
  | _ => ""

def realize (p : Preverb) (r : Root) (plan : Plan) : String :=
  join p (beforeA true (adjust plan (spelling r)) ++ "a") ++ endMember plan

def stem (p : Preverb) (r : Root) (s : Sense) : Option String :=
  (selectGhan p r s).map (realize p r)

def weak (p : Preverb) (r : Root) : String :=
  join p (beforeA false (spelling r) ++ "a")

theorem stem_present_iff (p : Preverb) (r : Root) (s : Sense) :
    (stem p r s).isSome = true ↔ ∃ plan, selectGhan p r s = some plan := by
  unfold stem
  cases selectGhan p r s <;> simp

theorem allow_regular (b : Bool) : allow b = some .regular ↔ b = true := by
  cases b <;> decide

theorem allow_never_K (b : Bool) : allow b ≠ some .initialK := by
  cases b <;> decide

/-- Any initial k instruction in this fragment must belong to ci.
    Homophonous or already velar-initial roots cannot trigger it. -/
theorem initialK_only_ci (p : Preverb) (r : Root) (s : Sense)
    (h : selectGhan p r s = some .initialK) : r = .ci := by
  cases r <;> simp only [selectGhan] at h
  all_goals first | exact False.elim (allow_never_K _ h) | contradiction | rfl | skip
  split at h <;> simp at h

/-! ## Preverb contrasts, 3.3.24–30 -/

-- coverage: 3.3.24 | bareThree | Bare śri, nī and bhū generate strong stems, pra blocks this derivation.
theorem bareThree (s : Sense) :
    [stem .bare .shri s, stem .bare .nii s, stem .bare .bhu s] =
      [some "SrAya", some "nAya", some "BAva"] ∧
    [stem .pra .shri s, stem .pra .nii s, stem .pra .bhu s] = [none, none, none] ∧
    [weak .pra .shri, weak .pra .nii, weak .pra .bhu] = ["praSraya", "praRaya", "praBava"] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 3.3.25 | viTwo | Only vi yields the strong kṣu and śru stems among the modeled preverbs.
theorem viTwo (p : Preverb) (s : Sense) :
    (stem p .kshu s, stem p .hear s) =
      if p = .vi then (some "vikzAva", some "viSrAva") else (none, none) := by
  cases p <;> rfl

-- coverage: 3.3.26 | leadWithAvaUd | Contrast ava and ud with pra for nī, including nasal assimilation.
theorem leadWithAvaUd (s : Sense) :
    [stem .ava .nii s, stem .ud .nii s, stem .pra .nii s] =
      [some "avanAya", some "unnAya", none] := by
  rfl

-- coverage: 3.3.27 | praThree | Pra selects dru, stu and flowing sru, excluding the hearing root śru.
theorem praThree (s : Sense) :
    [stem .pra .dru s, stem .pra .stu s, stem .pra .flow s, stem .pra .hear s] =
      [some "pradrAva", some "prastAva", some "prasrAva", none] ∧
    [stem .bare .dru s, stem .bare .stu s, stem .bare .flow s] = [none, none, none] := by
  exact ⟨rfl, rfl⟩

-- coverage: 3.3.28 | respectPairing | Nir-pū and abhi-lū yield strong stems, the two crossed pairs fail.
theorem respectPairing (s : Sense) :
    [stem .nir .puu s, stem .abhi .luu s, stem .abhi .puu s, stem .nir .luu s] =
      [some "nizpAva", some "aBilAva", none, none] := by
  rfl

-- coverage: 3.3.29 | twoReadings | Both gṝ lexemes yield udgāra and nigāra only for the shared preverb pair.
theorem twoReadings (p : Preverb) (s : Sense) :
    stem p .sound s = stem p .swallow s ∧
    stem p .sound s =
      if p = .ud then some "udgAra" else if p = .ni then some "nigAra" else none := by
  constructor
  · rfl
  · cases p <;> rfl

-- coverage: 3.3.30 | grainScattering | Grain and inherited ud or ni are jointly necessary for scattering kṝ, harming kṝ excluded.
theorem grainScattering (p : Preverb) (s : Sense) :
    (selectGhan p .scatter s = some .regular ↔
      (p = .ud ∨ p = .ni) ∧ s = .grain) ∧
    stem p .harm s = none := by
  constructor
  · change allow (udNi p && s == .grain) = some .regular ↔ _
    rw [allow_regular]
    cases p <;> simp [udNi]
  · rfl

theorem scatteringContrasts :
    [stem .ud .scatter .grain, stem .ni .scatter .grain, stem .ni .scatter .ordinary] =
      [some "utkAra", some "nikAra", none] ∧
    (weak .ud .scatter, weak .ni .scatter) = ("utkara", "nikara") := by
  exact ⟨rfl, rfl⟩

/-! ## Reversed sacrifice polarity, metre, and grip -/

-- coverage: 3.3.31 | samPraise | Sam-stu generates saṃstāva just for the sacrifice reading.
theorem samPraise (s : Sense) :
    stem .sam .stu s = (if s = .sacrifice then some "saMstAva" else none) := by
  cases s <;> rfl

-- coverage: 3.3.32 | praCover | Pra with the covering root gives prastāra outside sacrifice in this sense inventory.
theorem praCover (s : Sense) :
    stem .pra .cover s = (if s = .sacrifice then none else some "prastAra") := by
  cases s <;> rfl

theorem oppositeSacrifice (s : Sense) :
    (stem .sam .stu s).isSome = !(stem .pra .cover s).isSome := by
  rw [samPraise, praCover]
  by_cases h : s = .sacrifice <;> simp [h]

-- coverage: 3.3.33 | physicalExtent | Vi with the covering root gives vistāra for physical extent, excluding expansion of speech.
theorem physicalExtent (speech : Bool) :
    stem .vi .cover (.extent speech) = (if speech then none else some "vistAra") ∧
    stem .vi .cover .ordinary = none ∧ weak .vi .cover = "vistara" := by
  cases speech <;> exact ⟨rfl, rfl, rfl⟩

-- coverage: 3.3.34 | metreMember | Viṣṭāra is the initial member in two metre names, with the 8.3.94 spelling.
theorem metreMember (m : Metre) :
    stem .vi .cover (.metre m) = some ("vizwAra" ++
      (match m with | .pankti => "paNkti" | .brhati => "bfhatI")) ∧
    stem .vi .cover (.metre m) ≠ some "vistAra" := by
  cases m <;> decide

-- coverage: 3.3.35 | udGrasp | Ud-grah forms udgrāha for all modeled senses, bare grah receives no contribution.
theorem udGrasp (s : Sense) :
    (stem .ud .grah s, stem .bare .grah s) = (some "udgrAha", none) := by
  rfl

-- coverage: 3.3.36 | fistGrasp | Sam-grah distinguishes a fist grip from other senses including gathering grain.
theorem fistGrasp (s : Sense) :
    stem .sam .grah s = (if s = .fist then some "saNgrAha" else none) ∧
    weak .sam .grah = "saNgraha" := by
  cases s <;> exact ⟨rfl, rfl⟩

/-! ## Paired preverbs, roots and meanings, 3.3.37–39 -/

-- coverage: 3.3.37 | pairedMeanings | Pari-nī requires dice and ni-i requires proper conduct, without interchange.
theorem pairedMeanings (s : Sense) :
    stem .pari .nii s = (if s = .dice then some "pariRAya" else none) ∧
    stem .ni .go s = (if s = .proper then some "nyAya" else none) ∧
    stem .ni .nii s = none := by
  cases s <;> exact ⟨rfl, rfl, rfl⟩

-- coverage: 3.3.38 | orderlyTurn | Pari-i gives paryāya in regular succession, distinct from the weak paryaya comparison.
theorem orderlyTurn (s : Sense) :
    stem .pari .go s = (if s = .turn then some "paryAya" else none) ∧
    weak .pari .go = "paryaya" := by
  cases s <;> exact ⟨rfl, rfl⟩

-- coverage: 3.3.39 | lyingByTurns | Vi-śī and upa-śī yield viśāya and upaśāya only in the turn reading.
theorem lyingByTurns (s : Sense) :
    (stem .vi .lie s, stem .upa .lie s) =
      if s = .turn then (some "viSAya", some "upaSAya") else (none, none) := by
  cases s <;> rfl

theorem lyingPreverbs (p : Preverb) (s : Sense) :
    selectGhan p .lie s = some .regular ↔
      (p = .vi ∨ p = .upa) ∧ s = .turn := by
  simp [selectGhan, allow_regular]

/-! ## Different outcomes for ci -/

-- coverage: 3.3.40 | handPicking | Pra-ci retains c in pracāya for things within reach when taking is not theft.
theorem handPicking (near theft : Bool) :
    stem .pra .ci (.picking near theft) =
      (if near && !theft then some "pracAya" else none) ∧
    weak .pra .ci = "pracaya" := by
  cases near <;> cases theft <;> exact ⟨rfl, rfl⟩

-- coverage: 3.3.41 | fourVelarSenses | Initial k and strong grade in four ci examples, with mere multitude excluded.
theorem fourVelarSenses :
    [stem .ni .ci .residence, stem .aa .ci .altar, stem .bare .ci .body,
     stem .ni .ci .heaping, stem .ni .ci .multitude] =
    [some "nikAya", some "AkAya", some "kAya", some "nikAya", none] ∧
    weak .ni .ci = "nicaya" := by
  exact ⟨rfl, rfl⟩

-- coverage: 3.3.42 | livingGroup | Ni-ci inherits k for an animate association, excluding superposition and inanimate sets.
theorem livingGroup (living stacked : Bool) :
    (stem .ni .ci (.group living stacked) = some "nikAya" ↔
        living = true ∧ stacked = false) ∧
    (stem .ni .ci (.group living stacked) = none ↔
        living = false ∨ stacked = true) := by
  cases living <;> cases stacked <;> decide

/-! ## 3.3.43 • feminine action nouns in ṇac

The domain is two occurrences of the same verb with ordered pairs of
participants. An edge records the actor first. In this two-party model
reciprocity requires the return action and distinct parties. Each root is
read with vi + ava, as in the three Kāśikā examples. This is a sample,
not a general preverb restriction on ṇac.

See the Nyāsa at
<https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.43.htm>
and the worked derivation at
<https://ashtadhyayi.github.io/sutra-details/?sutra=5.4.14>.
The pair contains the ṇac intermediate and a feminine stem. The latter
compresses the later añ (5.4.14), initial vṛddhi and ṅīp operations.
Competition with other suffixes in additional roots is beyond this sample.
-/

inductive ExchangeVerb where
  | call | write | laugh
  deriving DecidableEq, Repr

inductive Denotation where
  | action | participant
  deriving DecidableEq, Repr

inductive Gender where
  | feminine | masculine | neuter
  deriving DecidableEq, Repr

def exchangeSpelling : ExchangeVerb → String
  | .call => "kruS"
  | .write => "liK"
  | .laugh => "has"

def nacForms (r : ExchangeVerb) : String × String :=
  let base := beforeA true (exchangeSpelling r)
  ("vyava" ++ base ++ "a", "vyAva" ++ base ++ "I")

def nac (r : ExchangeVerb) (d : Denotation) (g : Gender)
    (a b : Nat × Nat) : Option (String × String) :=
  if d = .action ∧ g = .feminine ∧ a.1 ≠ a.2 ∧ b = a.swap then
    some (nacForms r)
  else none

-- coverage: 3.3.43 | reciprocalAction | For three vi-ava verbs, feminine action ṇac requires distinct parties and reversed roles.
theorem reciprocalAction (r : ExchangeVerb) (d : Denotation) (g : Gender) (x y z w : Nat) :
    (nac r d g (x,y) (z,w)).isSome = true ↔
      d = .action ∧ g = .feminine ∧ x ≠ y ∧ z = y ∧ w = x := by
  simp [nac, Prod.swap]

theorem exchangeSymmetric (r : ExchangeVerb) (d : Denotation) (g : Gender)
    (x y z w : Nat) :
    nac r d g (x,y) (z,w) = nac r d g (z,w) (x,y) := by
  simp only [nac, Prod.swap, Prod.mk.injEq]
  have reversal : (x ≠ y ∧ z = y ∧ w = x) ↔ (z ≠ w ∧ x = w ∧ y = z) := by
    constructor
    · rintro ⟨ne, rfl, rfl⟩
      exact ⟨Ne.symm ne, rfl, rfl⟩
    · rintro ⟨ne, rfl, rfl⟩
      exact ⟨Ne.symm ne, rfl, rfl⟩
  simp only [reversal]

theorem feminineExamples (x y : Nat) (h : x ≠ y) :
    [ExchangeVerb.call, .write, .laugh].map
      (fun r => nac r .action .feminine (x,y) (y,x)) =
    [some ("vyavakroSa", "vyAvakroSI"), some ("vyavaleKa", "vyAvaleKI"),
     some ("vyavahAsa", "vyAvahAsI")] := by
  simp [nac, Prod.swap, h]
  exact ⟨rfl, rfl, rfl⟩

theorem repeatedDirectionFails (r : ExchangeVerb) (x y : Nat) :
    nac r .action .feminine (x,y) (x,y) = none := by
  unfold nac
  apply if_neg
  intro h
  exact h.2.2.1 (congrArg Prod.fst h.2.2.2)

theorem exchangeExclusions (r : ExchangeVerb) (a b : Nat × Nat) :
    nac r .participant .feminine a b = none ∧
    nac r .action .masculine a b = none ∧
    nac r .action .neuter a b = none := by
  exact ⟨rfl, rfl, rfl⟩

end Panini.Batch.B050
