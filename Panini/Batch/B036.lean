import Std

/-!
# Local decisions in Aṣṭādhyāyī 3.1.82–101

Rule numbering and inherited terms follow the pinned sūtrapāṭha
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
and the Kāśikā with Padamañjarī on the corresponding rules
https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/प्रथमः_पादः .

Inputs are parsed. A sound list uses one SLP1 character per phoneme, with it
markers of the root already removed. The caller identifies the intended root,
reading, register, argument roles and suffix environment. Empty output means
no contribution by the indicated rules. These local stages neither validate
the lexicon nor compute a complete inflected Sanskrit word.
-/

namespace Panini.Batch.B036

abbrev Sounds := List Char

def vowels : Sounds := "aAiIuUfFxXeEoO".toList
def consonants : Sounds := "kKgGNcCjJYwWqQRtTdDnpPbBmyrlvSzsh".toList

def endsIn (xs alphabet : Sounds) : Bool :=
  xs.getLast?.any (fun x => alphabet.contains x)

theorem endsIn_final (xs alphabet : Sounds) (c : Char) :
    endsIn (xs ++ [c]) alphabet = true ↔ c ∈ alphabet := by
  simp [endsIn, List.getLast?_concat]

/-!
## Marker choices and substitutions

For 3.1.82–85 see Vasu on the five roots and on the Vedic example *bhedati*
https://brijs.github.io/ashtadhyayi-explorer/sutra/3.1.82/
https://brijs.github.io/ashtadhyayi-explorer/sutra/3.1.85/
and the consonant-final imperative environment at
https://sanskritdictionary.com/panini/3-1-83
https://sanskritvidya.com/panini/3/1/84 .
We compare śnā with śnu before further stem phonology and hi deletion.
For 3.1.84 we only claim the consonant-final case. For 3.1.85 we add one
attested Vedic alternative, with no free interchange of arbitrary markers.
For 3.1.86 the Kāśikā and Nyāsa give the seven stems below and explain
the sārvadhātuka reading via 3.4.117. We omit the extra proposal for dṛś.
https://sanskritdocuments.org/~sanskrit/learning_tools/sarvanisutrani/3.1.86.htm
-/

inductive Ending where
  | hi | presentThirdSingularTip | ling | other
  deriving DecidableEq, Repr

structure Environment where
  agent : Bool
  sarva : Bool
  vedic : Bool
  ending : Ending
  blessing : Bool
  deriving Repr

inductive Marker where
  | snu | sna | sanac | sayac | snam | sap | ang
  deriving DecidableEq, Repr

def fiveRoots : List Sounds :=
  ["stamB".toList, "stumB".toList, "skamB".toList, "skumB".toList, "sku".toList]

def pairedMarkers (e : Environment) (r : Sounds) : List Marker :=
  if e.agent && e.sarva && fiveRoots.contains r then [.snu, .sna] else []

-- coverage: 3.1.82 | pairedMarkers_iff | Both śnu and śnā for the five stems in the agent sārvadhātuka environment.
theorem pairedMarkers_iff (e : Environment) (r : Sounds) (m : Marker) :
    m ∈ pairedMarkers e r ↔ e.agent = true ∧ e.sarva = true ∧
      r ∈ fiveRoots ∧ (m = .snu ∨ m = .sna) := by
  simp [pairedMarkers, and_assoc]

def imperative (vedic : Bool) (ending : Ending) (r : Sounds) (m : Marker) :
    List Marker :=
  if m = .sna ∧ ending = .hi ∧ endsIn r consonants = true then
    if vedic then [.sanac, .sayac] else [.sanac]
  else [m]

-- coverage: 3.1.83 | classicalHi | Classical substitution after a consonant before hi, preserving the independent śnu branch.
theorem classicalHi (r : Sounds) (c : Char) (hc : c ∈ consonants) (m : Marker) :
    imperative false .hi (r ++ [c]) m = [if m = .sna then .sanac else m] := by
  have ht := (endsIn_final r consonants c).mpr hc
  by_cases h : m = .sna <;> simp [imperative, ht, h]

theorem awayFromHi (vedic : Bool) (ending : Ending) (h : ending ≠ .hi)
    (r : Sounds) (m : Marker) : imperative vedic ending r m = [m] := by
  simp [imperative, h]

def pairedDerivation (e : Environment) (r : Sounds) : List Marker :=
  (pairedMarkers e r).flatMap (imperative e.vedic e.ending r)

-- coverage: 3.1.84 | vedicHi | At the consonant-final intersection with 3.1.82, śāyac is added to the śānac substitution for śnā.
theorem vedicHi (r : Sounds) (hr : r ∈ fiveRoots) (hc : endsIn r consonants = true) :
    pairedDerivation ⟨true, true, true, .hi, false⟩ r = [.snu, .sanac, .sayac] ∧
    pairedDerivation ⟨true, true, false, .hi, false⟩ r = [.snu, .sanac] := by
  simp [pairedDerivation, pairedMarkers, hr, imperative, hc]

example : pairedDerivation ⟨true, true, false, .hi, false⟩ "sku".toList =
    [.snu, .sna] := by decide

example : pairedDerivation ⟨false, true, true, .hi, false⟩ "stamB".toList =
    [] := by decide

/-- A sample from the bahulam rule. We keep the ordinary rudhādi śnam
analysis alongside the Vedic alternative in the sampled construction. -/
def bhidPresent (e : Environment) : List Marker :=
  if e.agent && e.sarva && e.ending == .presentThirdSingularTip then
    [.snam] ++ (if e.vedic then [.sap] else [])
  else []

-- coverage: 3.1.85 | bhidPresent_vedic | The bhid present third singular example admits the exceptional śap branch in Vedic usage.
theorem bhidPresent_vedic (e : Environment) :
    .sap ∈ bhidPresent e ↔ e.agent = true ∧ e.sarva = true ∧
      e.ending = .presentThirdSingularTip ∧ e.vedic = true := by
  cases h : e.vedic <;> simp [bhidPresent, h, and_assoc]

def blessingRoots : List Sounds :=
  ["sTA".toList, "gA".toList, "gam".toList, "vac".toList,
   "vid".toList, "Sak".toList, "ruh".toList]

def blessingMarker (e : Environment) (r : Sounds) : Option Marker :=
  if e.agent && e.sarva && e.vedic && e.blessing && e.ending == .ling &&
      blessingRoots.contains r then some .ang else none

-- coverage: 3.1.86 | blessingMarker_iff | The seven Kāśikā stems with Vedic benedictive liṅ on its sārvadhātuka reading.
theorem blessingMarker_iff (e : Environment) (r : Sounds) :
    blessingMarker e r = some .ang ↔ e.agent = true ∧ e.sarva = true ∧
      e.vedic = true ∧ e.blessing = true ∧ e.ending = .ling ∧ r ∈ blessingRoots := by
  simp [blessingMarker, and_assoc]

example : blessingMarker ⟨true, true, true, .ling, false⟩ "gam".toList = none ∧
    blessingMarker ⟨true, true, true, .ling, true⟩ "gam".toList = some .ang := by
  decide

/-!
## An agent receiving object operations

We compare two observations of the affected participant. The input is
already in agent use. Equality of event records is a conservative model
of similarity, with the same participant and effect. An instrument or
location in the first observation cannot trigger ordinary transfer.
The extra tap case follows the Kāśikā's treatment as a separate grant.
https://brijs.github.io/ashtadhyayi-explorer/sutra/3.1.87/
https://sanskritdocuments.org/~sanskrit/learning_tools/sarvanisutrani/3.1.88.htm

We track ONLY operations inherited in this way. An absent marker leaves
the middle ending in place. In particular the separate optional ciṇ for
duh in 3.1.63 lies outside this filter, as do the aorist rules for tap.
The eastern substitution is confined to the yak slot.
https://sanskritdictionary.com/panini/3-1-89
https://sanskritvidya.com/panini/3/1/90
-/

inductive Verb where
  | bhid | tap | duh | snu | nam | kus | ranj
  deriving DecidableEq, Repr

inductive Role where
  | patient | tool | location
  deriving DecidableEq, Repr

inductive Effect where
  | split | bend | flow | pain | attain | heat | remove | colour
  deriving DecidableEq, Repr

structure Event where
  participant : Nat
  effect : Effect
  deriving DecidableEq, Repr

inductive ObjectNoun where
  | tapas | gold | ascetic | other
  deriving DecidableEq, Repr

structure Comparison where
  priorRole : Role
  prior : Event
  now : Event
  directObject : Option ObjectNoun
  deriving Repr

def transfer (v : Verb) (s : Comparison) : Bool :=
  if v = .tap then s.directObject == some .tapas
  else s.priorRole == .patient && s.prior == s.now

inductive Slot where
  | present | aoristThirdSingular
  deriving DecidableEq, Repr

inductive Inherited where
  | yak | cin | syan
  deriving DecidableEq, Repr

inductive Pada where
  | atmane | parasmai
  deriving DecidableEq, Repr

def ordinary : Slot → Inherited
  | .present => .yak
  | .aoristThirdSingular => .cin

def blocked : List Verb := [.duh, .snu, .nam]
def easternPair : List Verb := [.kus, .ranj]

def operations (v : Verb) (s : Comparison) (slot : Slot) (eastern : Bool) :
    Option (Option Inherited × Pada) :=
  if transfer v s then
    if v ∈ blocked then some (none, .atmane)
    else if eastern = true ∧ v ∈ easternPair ∧ slot = .present then
      some (some .syan, .parasmai)
    else some (some (ordinary slot), .atmane)
  else none

-- coverage: 3.1.87 | bhid_transfer_iff | Object-like operations for bhid require a former patient with matching participant and effect.
theorem bhid_transfer_iff (s : Comparison) (slot : Slot) (east : Bool) :
    operations .bhid s slot east = some (some (ordinary slot), .atmane) ↔
      s.priorRole = .patient ∧ s.prior = s.now := by
  simp [operations, transfer, blocked, easternPair]

example (e : Event) :
    operations .bhid ⟨.tool, e, e, none⟩ .present false = none ∧
    operations .bhid ⟨.location, e, e, none⟩ .present false = none := by
  simp [operations, transfer]

example (n : Nat) :
    operations .bhid ⟨.patient, ⟨n, .split⟩, ⟨n, .bend⟩, none⟩ .present false =
      none := by
  simp [operations, transfer]

-- coverage: 3.1.88 | tap_present_iff | On the Kāśikā reading tap with object tapas receives present yak and middle even across different effects.
theorem tap_present_iff (s : Comparison) (east : Bool) :
    operations .tap s .present east = some (some .yak, .atmane) ↔
      s.directObject = some .tapas := by
  simp [operations, transfer, blocked, easternPair, ordinary]

example : operations .tap ⟨.patient, ⟨0, .pain⟩, ⟨0, .attain⟩, some .tapas⟩
    .present false = some (some .yak, .atmane) ∧
    operations .tap ⟨.patient, ⟨0, .heat⟩, ⟨0, .heat⟩, some .gold⟩
    .present false = none := by decide

-- coverage: 3.1.89 | block_inherited | For duh, snu and nam both inherited marker slots are blocked while the middle survives.
theorem block_inherited (v : Verb) (hv : v ∈ blocked) (e : Event)
    (obj : Option ObjectNoun) (slot : Slot) (east : Bool) :
    operations v ⟨.patient, e, e, obj⟩ slot east = some (none, .atmane) := by
  have ht : v ≠ .tap := by
    intro h
    subst v
    contradiction
  simp [operations, transfer, ht, hv]

-- coverage: 3.1.90 | eastern_present_only | For kuṣ and rañj the eastern śyan and parasmaipada replace yak and middle together, leaving ciṇ alone.
theorem eastern_present_only (v : Verb) (hv : v ∈ easternPair) (e : Event) :
    let s : Comparison := ⟨.patient, e, e, none⟩
    operations v s .present true = some (some .syan, .parasmai) ∧
    operations v s .present false = some (some .yak, .atmane) ∧
    operations v s .aoristThirdSingular true = some (some .cin, .atmane) := by
  simp [easternPair] at hv
  rcases hv with rfl | rfl <;>
    simp [operations, transfer, blocked, easternPair, ordinary]

/-!
## Scope, upapada, designations and competition

Numbers use the source's decimal key, for example 31096 for 3.1.96.
Only valid rule positions are intended. The second dhātoḥ heading
extends to the end of chapter 3. The kṛtya block ends before ṇvul
and tṛc at 3.1.133 (Padamañjarī on 3.1.95). We use first introduction
of an affix in the sampled use. This excludes substitute histories.
For the two headings and the locative reference see
https://sanskritvidya.com/panini/3/1/91
https://sanskritvidya.com/panini/3/1/92
and the Padamañjarī on 3.1.92–95 at the chapter link above.
The comparison of competing kṛt affixes takes a supplied relation of
general rule to exception. We exclude independent restrictions on 3.1.94.
The feminine condition concerns the striyām section of prescriptions.
-/

def underDhato (i : Nat) : Bool := decide (31091 < i ∧ i ≤ 34117)

inductive Base where
  | dhatu (r : Sounds)
  | nominal (n : Sounds)
  deriving DecidableEq, Repr

/-- A finite inventory with two tiṅ controls, the earlier śap and
material on both sides of the 3.1.133 boundary. -/
inductive Affix where
  | sap | tavyat | tavya | aniyar | yat | kyap | nyat | nvul | trc | an | tip | ta
  deriving DecidableEq, Repr

def Affix.origin : Affix → Nat
  | .sap => 31068
  | .tavyat | .tavya | .aniyar => 31096
  | .yat => 31097
  | .kyap => 31106
  | .nyat => 31124
  | .nvul | .trc => 31133
  | .an => 32001
  | .tip | .ta => 34078

def Affix.ting : Affix → Bool
  | .tip | .ta => true
  | _ => false

/-- Recording the ordered pair keeps a root and its affix separate.
Success checks the inherited base requirement only. -/
def attach (b : Base) (a : Affix) : Option (Sounds × Affix) :=
  match b with
  | .dhatu r => if underDhato a.origin then some (r, a) else none
  | .nominal _ => none

-- coverage: 3.1.91 | attach_iff | The second dhātoḥ heading requires the supplied left base to be a root for prescriptions in its scope.
theorem attach_iff (b : Base) (a : Affix) (r : Sounds) :
    attach b a = some (r, a) ↔
      b = .dhatu r ∧ 31091 < a.origin ∧ a.origin ≤ 34117 := by
  cases b <;> simp [attach, underDhato, and_comm, and_left_comm, and_assoc]

example : underDhato 31090 = false ∧ underDhato 34117 = true ∧
    underDhato 41001 = false := by decide

inductive CaseForm where
  | accusative | locative | instrumental | ablative
  deriving DecidableEq, Repr

structure Argument where
  word : Sounds
  role : Role
  surfaceCase : CaseForm
  deriving DecidableEq, Repr

/-- The pāda of the rule refers to a role by a specified case.
We restrict to references to nominal participants, such as karmaṇi
in 3.2.1. A metalinguistic locative need not be an upapada condition. -/
def upapadas (i : Nat) (ruleCase : CaseForm) (role : Role)
    (args : List Argument) : List Argument :=
  if underDhato i && ruleCase == .locative then
    args.filter (fun arg => arg.role == role)
  else []

-- coverage: 3.1.92 | upapada_iff | For participant references the rule's locative selects an actual role bearer independently of its surface case.
theorem upapada_iff (i : Nat) (ruleCase : CaseForm) (role : Role)
    (args : List Argument) (a : Argument) :
    a ∈ upapadas i ruleCase role args ↔ underDhato i = true ∧
      ruleCase = .locative ∧ a ∈ args ∧ a.role = role := by
  simp [upapadas, and_assoc]

/-- The matching object kumbha is accusative in the paraphrase. -/
example :
    let pot : Argument := ⟨"kumBa".toList, .patient, .accusative⟩
    let site : Argument := ⟨"grAma".toList, .location, .locative⟩
    upapadas Affix.an.origin .locative .patient [site, pot] = [pot] ∧
    upapadas Affix.an.origin .ablative .patient [site, pot] = [] := by
  decide

def krt (b : Base) (a : Affix) : Bool := (attach b a).isSome && !a.ting

def krtya (b : Base) (a : Affix) : Bool :=
  krt b a && decide (31095 < a.origin ∧ a.origin < 31133)

-- coverage: 3.1.93 | krt_in_inventory | In the sampled root suffixes both tiṅ examples and earlier śap fall outside kṛt.
theorem krt_in_inventory (r : Sounds) (a : Affix) :
    krt (.dhatu r) a = true ↔ a ≠ .tip ∧ a ≠ .ta ∧ a ≠ .sap := by
  cases a <;> simp [krt, attach, Affix.origin, Affix.ting, underDhato]

/-- Residue after deleting markers, prior to substitutions like vu → aka. -/
def Affix.residue : Affix → String
  | .sap | .an => "a"
  | .tavyat | .tavya => "tavya"
  | .aniyar => "anIya"
  | .yat | .kyap | .nyat => "ya"
  | .nvul => "vu"
  | .trc => "tf"
  | .tip => "ti"
  | .ta => "ta"

def compete (b : Base) (striyam : Bool) (general special : Affix) : List Affix :=
  if krt b general && krt b special then
    if striyam || general.residue == special.residue then [special]
    else [special, general]
  else []

-- coverage: 3.1.94 | both_survive_iff | For a supplied kṛt competition the general option survives exactly outside striyām with unequal markerless residues.
theorem both_survive_iff (b : Base) (striyam : Bool) (general special : Affix) :
    compete b striyam general special = [special, general] ↔
    krt b general = true ∧ krt b special = true ∧ striyam = false ∧
      general.residue ≠ special.residue := by
  by_cases h : general.residue = special.residue <;>
    cases striyam <;> simp [compete, h, and_assoc] <;> split <;> simp

/-- Different marker sets cannot save ṇyat against yat for śap. -/
example : compete (.dhatu "Sap".toList) false .nyat .yat = [.yat] := by decide

-- coverage: 3.1.95 | krtya_in_inventory | The sampled kṛtya designations form the bounded subclass before ṇvul and tṛc.
theorem krtya_in_inventory (r : Sounds) (a : Affix) :
    krtya (.dhatu r) a = true ↔
      a ∈ [.tavyat, .tavya, .aniyar, .yat, .kyap, .nyat] := by
  cases a <;> simp [krtya, krt, attach, Affix.origin, Affix.ting, underDhato]

theorem krtya_implies_krt (b : Base) (a : Affix) (h : krtya b a = true) :
    krt b a = true := (Bool.and_eq_true_iff.mp h).1

/-!
## General kṛtya choices and the local yat extension

The candidates are the contributions of 3.1.96–100, prior to later
exceptions (e.g. 3.1.124) and further accent and phonology. Only a
current vowel ending is tested. For śak and sah we use the Kāśikā's
śak in the sense of ability and sah of endurance. Upasargas are a list
supplied separately from the root. We follow the Padamañjarī's niyama
for yam at 3.1.100. Its final m would otherwise trigger 3.1.98 even
when prefixed. We omit the extra vārttika about ā + car.
https://sanskritvidya.com/panini/3/1/96
https://sanskritvidya.com/panini/3/1/97
https://brijs.github.io/ashtadhyayi-explorer/sutra/3.1.98/
https://sanskritdictionary.com/panini/3-1-99
https://ashtadhyayi.com/sutraani/3/1/100
-/

def pu : Sounds := "pPbBm".toList

def shortAPu (r : Sounds) : Bool :=
  match r.reverse with
  | last :: penult :: _ => penult == 'a' && pu.contains last
  | _ => false

def permission99 : List Sounds := ["Sak".toList, "sah".toList]
def bare100 : List Sounds := ["gad".toList, "mad".toList, "car".toList, "yam".toList]

def offersYat (r : Sounds) (preverbs : List Sounds) : Bool :=
  endsIn r vowels || (shortAPu r && r != "yam".toList) ||
    permission99.contains r || (preverbs.isEmpty && bare100.contains r)

def proposals (b : Base) (preverbs : List Sounds) : List Affix :=
  let extra :=
    match b with
    | .dhatu r => if offersYat r preverbs then [Affix.yat] else []
    | .nominal _ => []
  ([Affix.tavyat, .tavya, .aniyar] ++ extra).filter (krtya b)

theorem proposals_root (r : Sounds) (ps : List Sounds) :
    proposals (.dhatu r) ps =
      [.tavyat, .tavya, .aniyar] ++ (if offersYat r ps then [.yat] else []) := by
  cases h : offersYat r ps <;> simp [proposals, h, krtya_in_inventory]

theorem proposals_nominal (n : Sounds) (ps : List Sounds) :
    proposals (.nominal n) ps = [] := by
  simp [proposals, krtya, krt, attach]

-- coverage: 3.1.96 | general_three | Three distinct initial root alternatives survive filtering with two distinct residues irrespective of the yat branch.
theorem general_three (r : Sounds) (ps : List Sounds) :
    (proposals (.dhatu r) ps).take 3 = [.tavyat, .tavya, .aniyar] ∧
    ((proposals (.dhatu r) ps).take 3).map Affix.residue =
      ["tavya", "tavya", "anIya"] := by
  rw [proposals_root]
  cases offersYat r ps <;> decide

theorem proposed_yat_iff (r : Sounds) (ps : List Sounds) :
    .yat ∈ proposals (.dhatu r) ps ↔ offersYat r ps = true := by
  rw [proposals_root]
  cases offersYat r ps <;> decide

-- coverage: 3.1.97 | vowel_yat | A currently vowel-final root produces an additional yat candidate independently of preverbs in this block.
theorem vowel_yat (xs : Sounds) (v : Char) (hv : v ∈ vowels) (ps : List Sounds) :
    .yat ∈ proposals (.dhatu (xs ++ [v])) ps := by
  rw [proposed_yat_iff]
  simp [offersYat, (endsIn_final xs vowels v).mpr hv]

theorem shortAPu_iff (xs : Sounds) (p c : Char) :
    shortAPu (xs ++ [p, c]) = true ↔ p = 'a' ∧ c ∈ pu := by
  simp [shortAPu]

-- coverage: 3.1.98 | labial_yat | Short a immediately before a p-varga final licenses yat apart from yam under its own restriction.
theorem labial_yat (xs : Sounds) (c : Char) (hc : c ∈ pu)
    (hne : xs ++ ['a', c] ≠ "yam".toList) (ps : List Sounds) :
    .yat ∈ proposals (.dhatu (xs ++ ['a', c])) ps := by
  rw [proposed_yat_iff]
  simp at hne
  simp [offersYat, shortAPu_iff, hc, hne]

example : .yat ∈ proposals (.dhatu "laB".toList) [] ∧
    .yat ∉ proposals (.dhatu "Ap".toList) [] ∧
    .yat ∉ proposals (.dhatu "kup".toList) [] ∧
    .yat ∉ proposals (.dhatu "pac".toList) [] := by decide

-- coverage: 3.1.99 | lexical_yat | Śak and sah gain yat despite satisfying neither the vowel nor the short-a labial test.
theorem lexical_yat (r : Sounds) (hr : r ∈ permission99) (ps : List Sounds) :
    endsIn r vowels = false ∧ shortAPu r = false ∧
    .yat ∈ proposals (.dhatu r) ps := by
  refine ⟨?_, ?_, ?_⟩
  · simp [permission99] at hr
    rcases hr with rfl | rfl <;> decide
  · simp [permission99] at hr
    rcases hr with rfl | rfl <;> decide
  · rw [proposed_yat_iff]
    simp [offersYat, hr]

-- coverage: 3.1.100 | unprefixed_iff | Gad, mad, car and yam require absence of preverbs, overriding the competing labial test for yam.
theorem unprefixed_iff (r : Sounds) (hr : r ∈ bare100) (ps : List Sounds) :
    .yat ∈ proposals (.dhatu r) ps ↔ ps = [] := by
  rw [proposed_yat_iff]
  have h : offersYat r ps = ps.isEmpty := by
    simp [bare100] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> cases ps <;> rfl
  rw [h]
  simp

example : shortAPu "yam".toList = true ∧
    .yat ∉ proposals (.dhatu "yam".toList) ["ni".toList] ∧
    .yat ∈ proposals (.dhatu "yam".toList) [] := by decide

/-- Compare the local yat branch with an independently applicable ṇyat
default in a consonant-final case. The premise of this comparison is
external. We do not implement 3.1.124 here. See the marker discussion at
https://sanskritdictionary.com/panini/3-1-98 . -/
def againstNyat (r : Sounds) (ps : List Sounds) : List Affix :=
  if .yat ∈ proposals (.dhatu r) ps then compete (.dhatu r) false .nyat .yat
  else [.nyat]

theorem labial_blocks_nyat (xs : Sounds) (c : Char) (hc : c ∈ pu)
    (hne : xs ++ ['a', c] ≠ "yam".toList) (ps : List Sounds) :
    againstNyat (xs ++ ['a', c]) ps = [.yat] := by
  rw [againstNyat, if_pos (labial_yat xs c hc hne ps)]
  rfl

/-- The same markerless residue does not give a free choice of sources.
The presence of a preverb switches the winning affix even for yam. -/
theorem bare100_switch (r : Sounds) (hr : r ∈ bare100) (ps : List Sounds) :
    againstNyat r ps = [if ps = [] then .yat else .nyat] := by
  have h := unprefixed_iff r hr ps
  by_cases hps : ps = []
  · rw [againstNyat, if_pos (h.mpr hps), if_pos hps]
    rfl
  · rw [againstNyat, if_neg (mt h.mp hps), if_neg hps]

example (p : Sounds) (more : List Sounds) :
    againstNyat "yam".toList [] = [.yat] ∧
    againstNyat "yam".toList (p :: more) = [.nyat] := by
  have h : "yam".toList ∈ bare100 := by decide
  rw [bare100_switch _ h, bare100_switch _ h]
  simp

/-!
## Lexicalized outcomes

We follow the Padamañjarī on 3.1.101 for the feminine reading varyā
with vṛṅ and the contrast with vṛñ. See also Bālamanoramā at
https://sanskritdictionary.com/panini/3-1-101 .
The three nipātanas are stored bases, including the negative element in
avadya. This query does not generate alternate formations for other senses,
such as anudya. In particular it is not an exhaustive test for yat.
-/

inductive Lexeme where
  | vad (withNan : Bool)
  | pan | vrng | vrny
  deriving DecidableEq, Repr

inductive Sense where
  | blameworthy | forSale | unrestricted | other
  deriving DecidableEq, Repr

def fixedBase (ps : List Sounds) (l : Lexeme) (s : Sense) (fem : Bool) :
    Option String :=
  if ps.isEmpty then
    match l with
    | .vad neg => if neg && s == .blameworthy then some "avadya" else none
    | .pan => if s == .forSale then some "paRya" else none
    | .vrng => if fem && s == .unrestricted then some "varyA" else none
    | .vrny => none
  else none

-- coverage: 3.1.101 | fixedBase_iff | In the unprefixed sample the three fixed bases require their respective senses, nañ for avadya and feminine vṛṅ for varyā.
theorem fixedBase_iff (ps : List Sounds) (l : Lexeme) (s : Sense) (fem : Bool) :
    (fixedBase ps l s fem).isSome = true ↔ ps = [] ∧
      ((l = .vad true ∧ s = .blameworthy) ∨ (l = .pan ∧ s = .forSale) ∨
       (l = .vrng ∧ fem = true ∧ s = .unrestricted)) := by
  cases l <;> simp [fixedBase, apply_ite Option.isSome, and_assoc]

example : fixedBase [] (.vad true) .blameworthy false = some "avadya" ∧
    fixedBase [] .pan .forSale false = some "paRya" ∧
    fixedBase [] .vrng .unrestricted true = some "varyA" ∧
    fixedBase [] .vrny .unrestricted true = none ∧
    fixedBase [] (.vad false) .blameworthy true = none ∧
    fixedBase [] .pan .blameworthy true = none := by decide

end Panini.Batch.B036
