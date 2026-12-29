import Panini.Table

/-!
# Visarga at a single junction, 8.3.36–54

The input is a saṃhitā junction already analysed as ending in ḥ. Use
unaccented IAST, with the **one** final ḥ stripped from the left. The
right member is a stem, affix or form as specified in the examples.
Segmentation, compound structure, case, meaning and gati status are inputs.
A list enumerates local substitutes, not a ranked choice. We stop before
8.4.40–41, so the intermediate s in front of ś or ṣ is intentional.
An empty list means that the onset is outside this model.

Text: https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
Readings and contrastive examples follow the Kāśikā-vṛtti with Nyāsa.
See the individual entries under
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.36.htm
through https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.54.htm
and https://avg-sanskrit.org/sutras/8-3-51.html .
The classifiers describe local rules on the stated subdomains, without
claiming a general priority algorithm, a complete lexicon or a Vedic corpus.
-/

namespace Panini.Batch.B193

inductive Mark where
  | keep | dental | retroflex | jihvamuliya | upadhmaniya
  deriving DecidableEq, Repr

def Mark.spelling : Mark → String
  | .keep => "ḥ"
  | .dental => "s"
  | .retroflex => "ṣ"
  | .jihvamuliya => "ẖ"
  | .upadhmaniya => "ḫ"

def shar : List Sound := [.«ś», .«ṣ», .s]

theorem shar_decoded : shar = decode .«ś» 13 := by decide

def stops : List Sound := [.k, .kh, .p, .ph]

/-- Just the first two sounds relevant to 8.3.35–37. Aspirates consume
two characters. No vārttika on deletion before a sibilant plus khar. -/
def onset : List Char → Option (Sound × List Char)
  | 'k' :: 'h' :: cs => some (.kh, cs)
  | 'p' :: 'h' :: cs => some (.ph, cs)
  | 'k' :: cs => some (.k, cs)
  | 'p' :: cs => some (.p, cs)
  | 'ś' :: cs => some (.«ś», cs)
  | 'ṣ' :: cs => some (.«ṣ», cs)
  | 's' :: cs => some (.s, cs)
  | _ => none

def beforeStop (x : Sound) : List Mark :=
  if x ∈ [Sound.k, .kh] then [.keep, .jihvamuliya] else [.keep, .upadhmaniya]

/-- The 8.3.35 block is kept for kṣ-, ps- and like clusters. A special
s/ṣ rule can replace the ordinary 8.3.37 choice only at an open stop site. -/
def resolve (x : Sound) (rest : List Char) (special : Option (List Mark)) : List Mark :=
  if x ∈ shar then [.keep, .dental]
  else if x ∈ stops then
    if rest.head? ∈ [some 'ś', some 'ṣ', some 's'] then [.keep]
    else special.getD (beforeStop x)
  else []

-- coverage: 8.3.36 | sharChoice | Intermediate s and retained visarga before each decoded sibilant, without deletion
theorem sharChoice (x : Sound) (cs : List Char) (override : Option (List Mark))
    (hx : x ∈ decode .«ś» 13) :
    resolve x cs override = [.keep, .dental] := by
  rw [← shar_decoded] at hx
  simp [resolve, hx]

-- coverage: 8.3.37 | placeChoice | Velar versus labial allophones alongside visarga at simple stop onsets
theorem placeChoice (x : Sound) (hx : x ∈ stops) :
    resolve x [] none =
      (if x = .k ∨ x = .kh then [.keep, .jihvamuliya] else [.keep, .upadhmaniya]) := by
  simp [stops] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

theorem sharCluster (x : Sound) (hx : x ∈ stops) (cs : List Char)
    (rule : Option (List Mark)) : resolve x ('ṣ' :: cs) rule = [.keep] := by
  have disjoint : ∀ x ∈ stops, x ∉ shar := by decide
  simp [resolve, hx, disjoint _ hx]

/-- Even a change of register cannot distinguish two special treatments
unless the inherited stop requirement holds and 8.3.35 is inactive. -/
theorem changeNeedsOpenStop (x : Sound) (cs : List Char) (a b : Option (List Mark))
    (h : resolve x cs a ≠ resolve x cs b) :
    x ∈ stops ∧ cs.head? ∉ [some 'ś', some 'ṣ', some 's'] := by
  by_cases hs : x ∈ shar
  · simp [resolve, hs] at h
  by_cases hp : x ∈ stops
  · refine ⟨hp, ?_⟩
    intro hbar
    simp only [resolve, if_neg hs, if_pos hp, if_pos hbar, ne_eq, not_true_eq_false] at h
  · simp [resolve, hs, hp] at h

inductive Link where
  | free | dependent | gati | frequency | compound | affix | repetition
  deriving DecidableEq, Repr

/-- Origin of the visarga. For bare forms we restrict to simple
uncoalesced lexical endings such as niḥ and duḥ. The two uṇādi endings
are grouped, with their short i or u still visible in the input. -/
inductive Origin where
  | bare | isUs | affixal
  deriving DecidableEq, Repr

structure Site where
  left : String
  right : String
  link : Link := .free
  origin : Origin := .affixal
  prior : List String := []
  indeclinable : Bool := false
  fromRu : Bool := true
  deriving Repr

/-- The vowel domain for the iṇ contrast here is short a, i, u. -/
def iu (w : String) : Bool := decide (w.toList.getLast? ∈ [some 'i', some 'u'])

def sibilant (w : String) : Mark := if iu w then .retroflex else .dental

def affixes : List String := ["pāśa", "kalpa", "ka", "kāmya"]

/-- The four exemplar non-pada beginnings in the Kāśikā, including its
restrictions on indeclinables and non-ru visarga before kāmya. -/
def suffixChange (j : Site) : Option (List Mark) :=
  if j.right ∈ affixes ∧ j.indeclinable = false ∧ (j.right ≠ "kāmya" ∨ j.fromRu = true)
  then some [sibilant j.left] else none

def namedSeconds : List String := ["kāra", "kāma", "kaṃsa", "kumbha", "pātra", "kuśā", "karṇī"]

/-- Only four explicitly cited compound pairs of the open kaskādi group.
Here śunaḥ is the retained case form in the proper name. -/
def kaskadi : List (String × String) :=
  [("śuna", "karṇa"), ("bhrātu", "putra"), ("aya", "kāṇḍa"), ("meda", "piṇḍa")]

/-- A nonempty prior list makes the visarga-bearing constituent an
uttarapada in an inner compound. For 8.3.46 the first two right members
are representative derivatives of kṛ and kam. -/
def inCompound (j : Site) : Option (List Mark) :=
  if j.prior ≠ [] then none
  else if (j.left, j.right) ∈ kaskadi then some [sibilant j.left]
  else if j.origin = .isUs ∧ iu j.left then some [.retroflex]
  else if j.left.toList.getLast? = some 'a' ∧ j.indeclinable = false ∧
          j.right ∈ namedSeconds then some [.dental]
  else if j.left ∈ ["adha", "śira"] ∧ j.right = "pada" then some [.dental]
  else none

/-- At a stop, the optional special rules show the ordinary ḥ branch
and the added sibilant. We do not further expand a retained ḥ in these
branches into phonetic variants. Frequency is tested before the bare
ending in order to distinguish the two uses of catuḥ. -/
def classical (j : Site) : Option (List Mark) :=
  if j.link = .affix then suffixChange j
  else if j.link = .gati ∧ j.left ∈ ["nama", "pura"] then some [.dental]
  else if j.link = .gati ∧ j.left = "tira" then some [.keep, .dental]
  else if j.link = .frequency ∧ j.left ∈ ["dvi", "tri", "catu"] then some [.keep, .retroflex]
  else if j.origin = .bare ∧ iu j.left ∧ j.left ∉ ["muhu", "puṃ"] then some [.retroflex]
  else if j.link = .dependent ∧ j.origin = .isUs ∧ iu j.left then some [.keep, .retroflex]
  else if j.link = .compound then inCompound j
  else if j.link = .repetition ∧ j.left = "ka" ∧ j.right = "ka" then some [.dental]
  else none

def readings (j : Site) (change : Site → Option (List Mark) := classical) : List Mark :=
  match onset j.right.toList with
  | none => []
  | some (x, cs) => resolve x cs (change j)

def forms (j : Site) (change : Site → Option (List Mark) := classical) : List String :=
  (readings j change).map fun m =>
    String.join j.prior ++ j.left ++ m.spelling ++ j.right

theorem onsetExamples :
    forms {left := "vṛkṣa", right := "śete"} = ["vṛkṣaḥśete", "vṛkṣasśete"] ∧
    forms {left := "vṛkṣa", right := "khanati"} = ["vṛkṣaḥkhanati", "vṛkṣaẖkhanati"] ∧
    forms {left := "vṛkṣa", right := "phalati"} = ["vṛkṣaḥphalati", "vṛkṣaḫphalati"] ∧
    forms {left := "vāsa", right := "kṣaumam"} = ["vāsaḥkṣaumam"] ∧
    forms {left := "adbhi", right := "psātam"} = ["adbhiḥpsātam"] := by decide

/-! ## Non-pada beginnings and lexical conditions, 8.3.38–43
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.38.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.41.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.43.htm
-/

def suffixSite (w r : String) : Site := {left := w, right := r, link := .affix}

theorem iu_iff (w : String) : iu w = true ↔
    w.toList.getLast? = some 'i' ∨ w.toList.getLast? = some 'u' := by
  simp only [iu, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]

-- coverage: 8.3.38 | payasAffixes | Dental s on payaḥ at four suffix boundaries, excluded at a separate word
theorem payasAffixes :
    (∀ r ∈ affixes, readings (suffixSite "paya" r) = [.dental]) ∧
    forms {left := "paya", right := "pibati"} = ["payaḥpibati", "payaḫpibati"] ∧
    readings {suffixSite "puna" "kalpa" with indeclinable := true} = [.keep, .jihvamuliya] ∧
    readings {suffixSite "gī" "kāmya" with fromRu := false} = [.keep, .jihvamuliya] := by
  decide

-- coverage: 8.3.39 | suffixVowel | Short i and u give ṣ in place of s at the same four affix joins
theorem suffixVowel (w r : String) (h : r ∈ affixes) :
    readings (suffixSite w r) = [.retroflex] ↔
      w.toList.getLast? = some 'i' ∨ w.toList.getLast? = some 'u' := by
  have atSuffix : readings (suffixSite w r) = [sibilant w] := by
    simp [affixes] at h
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  rw [atSuffix, ← iu_iff]
  cases hv : iu w <;> simp [sibilant, hv]

theorem suffixWitnesses :
    forms (suffixSite "sarpi" "kalpa") = ["sarpiṣkalpa"] ∧
    forms (suffixSite "yaju" "pāśa") = ["yajuṣpāśa"] ∧
    forms {left := "agni", right := "karoti"} = ["agniḥkaroti", "agniẖkaroti"] := by decide

-- coverage: 8.3.40 | gatiOnly | Mandatory dental at namaḥ and puraḥ as gati before k, opposed to free puraḥ
theorem gatiOnly :
    forms {left := "nama", right := "kartā", link := .gati} = ["namaskartā"] ∧
    forms {left := "pura", right := "karoti", link := .gati} = ["puraskaroti"] ∧
    readings {left := "pura", right := "karoti"} = [.keep, .jihvamuliya] := by decide

/-- Non-affixal short i/u vs. a case ending. This is a statement about
the special rule before checking the following onset. -/
theorem bareChoice (w r : String) (he : w ∉ ["muhu", "puṃ"]) :
    classical {left := w, right := r, origin := .bare} = some [.retroflex] ↔
      w.toList.getLast? = some 'i' ∨ w.toList.getLast? = some 'u' := by
  rw [← iu_iff]
  simp [classical, he]

-- coverage: 8.3.41 | bareIU | Simple non-affixal short i or u before k or p versus inflectional agniḥ and vāyuḥ
theorem bareIU :
    (∀ w ∈ ["ni", "du", "bahi", "āvi", "catu", "prādu"],
      readings {left := w, right := "kṛtam", origin := .bare} = [.retroflex]) ∧
    forms {left := "ni", right := "pītam", origin := .bare} = ["niṣpītam"] ∧
    readings {left := "agni", right := "karoti"} = [.keep, .jihvamuliya] ∧
    readings {left := "vāyu", right := "pacati"} = [.keep, .upadhmaniya] ∧
    readings {left := "muhu", right := "kāmā", origin := .bare} = [.keep, .jihvamuliya] := by
  decide

-- coverage: 8.3.42 | tirasGati | Optional dental for gati tiraḥ, excluded in a free use
theorem tirasGati :
    forms {left := "tira", right := "kartā", link := .gati} = ["tiraḥkartā", "tiraskartā"] ∧
    readings {left := "tira", right := "kṛtvā"} = [.keep, .jihvamuliya] := by decide

-- coverage: 8.3.43 | frequencyOverrides | Frequency use adds optional ṣ for dviḥ and triḥ and relaxes catuḥ
theorem frequencyOverrides :
    (∀ w ∈ ["dvi", "tri"], readings {left := w, right := "karoti", link := .frequency}
      = [.keep, .retroflex]) ∧
    forms {left := "catu", right := "karoti", link := .frequency, origin := .bare}
      = ["catuḥkaroti", "catuṣkaroti"] ∧
    forms {left := "catu", right := "kapālam", link := .compound, origin := .bare}
      = ["catuṣkapālam"] ∧
    readings {left := "pañcakṛtva", right := "karoti", link := .frequency}
      = [.keep, .jihvamuliya] := by decide

/-! ## Dependency and compound structure, 8.3.44–48
The Kāśikā on 8.3.45 distinguishes parama-sarpiḥ as a word in a
sentence from an inner compound within a larger compound. We use this
reading, excluding the rival kaskādi expansion discussed on 8.3.48.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.45.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.46.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.48.htm
-/

def isUsSite (w r : String) (link : Link) (prior : List String := []) : Site :=
  {left := w, right := r, link, origin := .isUs, prior}

-- coverage: 8.3.44 | relatedWords | Dependent is and us forms have optional ṣ even with an earlier member, unlike unrelated words
theorem relatedWords (earlier : List String) :
    readings (isUsSite "sarpi" "karoti" .dependent earlier) = [.keep, .retroflex] ∧
    readings (isUsSite "yaju" "karoti" .dependent earlier) = [.keep, .retroflex] ∧
    readings (isUsSite "sarpi" "piba" .free earlier) = [.keep, .upadhmaniya] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 8.3.45 | compoundDepth | Simple sarpiḥ and dhanuḥ compounds require ṣ while embedded finals lose even the optional ṣ
theorem compoundDepth (earlier : List String) :
    readings (isUsSite "sarpi" "kuṇḍikā" .compound earlier) =
      (if earlier = [] then [.retroflex] else [.keep, .jihvamuliya]) ∧
    readings (isUsSite "dhanu" "phalam" .compound earlier) =
      (if earlier = [] then [.retroflex] else [.keep, .upadhmaniya]) := by
  cases earlier <;> exact ⟨rfl, rfl⟩

theorem depthContrast :
    forms (isUsSite "sarpi" "kuṇḍikā" .compound) = ["sarpiṣkuṇḍikā"] ∧
    forms (isUsSite "sarpi" "kuṇḍikā" .compound ["parama"]) =
      ["paramasarpiḥkuṇḍikā", "paramasarpiẖkuṇḍikā"] := by decide

def compound (w r : String) : Site := {left := w, right := r, link := .compound}

-- coverage: 8.3.46 | namedCompounds | Seven right members after simple short aḥ, with length, indeclinability and embedding controls
theorem namedCompounds :
    (∀ r ∈ namedSeconds, readings (compound "paya" r) = [.dental]) ∧
    forms (compound "aya" "pātra") = ["ayaspātra"] ∧
    readings (compound "bhā" "kāra") = [.keep, .jihvamuliya] ∧
    readings {compound "puna" "kāra" with indeclinable := true} = [.keep, .jihvamuliya] ∧
    readings {compound "paya" "kāra" with prior := ["parama"]} = [.keep, .jihvamuliya] ∧
    readings {left := "paya", right := "karoti"} = [.keep, .jihvamuliya] := by decide

-- coverage: 8.3.47 | literalPada | Dental s before the literal member pada for adhaḥ and śiraḥ, including indeclinable adhaḥ
theorem literalPada :
    forms {compound "adha" "pada" with indeclinable := true} = ["adhaspada"] ∧
    forms (compound "śira" "pada") = ["śiraspada"] ∧
    readings (compound "paya" "pada") = [.keep, .upadhmaniya] ∧
    readings {compound "śira" "pada" with prior := ["parama"]} = [.keep, .upadhmaniya] := by decide

-- coverage: 8.3.48 | listedPairs | Short a versus u in selected kaskādi pairs with a same-right negative control
theorem listedPairs :
    forms {left := "ka", right := "ka", link := .repetition} = ["kaska"] ∧
    forms (compound "bhrātu" "putra") = ["bhrātuṣputra"] ∧
    forms (compound "śuna" "karṇa") = ["śunaskarṇa"] ∧
    forms (compound "aya" "kāṇḍa") = ["ayaskāṇḍa"] ∧
    forms (compound "meda" "piṇḍa") = ["medaspiṇḍa"] ∧
    readings (compound "aya" "karṇa") = [.keep, .jihvamuliya] := by decide

/-! ## Vedic override sites, 8.3.49–54

Here the special substitutes are evaluated separately from the classical
ones, on the Kāśikā's selected contexts. The right forms are normalized
to the labels cited by the rules (pātu is the attested imperative).
We reserve the specific right-hand lists for 8.3.50–54 and examine the
general 8.3.49 only outside them, on short-a examples. Failure of a
specific condition makes no assertion about other Vedic possibilities.
In particular, the examples for bahulam do not license free optionality.
See Kāśikā with Nyāsa on
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.49.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.52.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.54.htm
-/

inductive Ending where
  | ablative | genitive | other
  deriving DecidableEq, Repr

inductive Sense where
  | above | around | ordinary
  deriving DecidableEq, Repr

def krForms : List String := ["kaḥ", "karat", "karati", "kṛdhi", "kṛta"]

def patiGroup : List String := ["pati", "putra", "pṛṣṭha", "pāra", "pada", "payas", "poṣa"]

def vedic (ending : Ending) (sense : Sense) (j : Site) : Option (List Mark) :=
  if j.right ∈ krForms then
    if j.left = "aditi" then none else some [.dental]
  else if j.right = "pari" then
    if ending = .ablative ∧ sense = .above then some [.dental] else none
  else if j.right = "pātu" then
    if ending ≠ .ablative then none
    else if j.left ∈ ["diva", "rājña"] then some [.dental]
    else if j.left = "pariṣada" then some [.keep] else none
  else if j.right ∈ patiGroup then
    if ending ≠ .genitive then none
    else if j.left = "iḍāyā" then some [.keep, .dental] else some [.dental]
  else if j.left.toList.getLast? = some 'a' ∧ j.right ≠ "pra" ∧ j.link ≠ .repetition then
    some [.keep, .dental]
  else none

-- coverage: 8.3.49 | vedicOption | Vedic short aḥ before pātra contrasted with classical 8.3.46 and with pra and reduplication exclusions
theorem vedicOption :
    forms (compound "aya" "pātra") = ["ayaspātra"] ∧
    forms (compound "aya" "pātra") (vedic .other .ordinary) = ["ayaḥpātra", "ayaspātra"] ∧
    vedic .other .ordinary {left := "paruṣa", right := "paruṣa", link := .repetition} = none ∧
    vedic .other .ordinary {left := "nara", right := "pra"} = none := by decide

-- coverage: 8.3.50 | citedKrForms | Mandatory s before five normalized Vedic kṛ forms with an Aditi exclusion
theorem citedKrForms :
    (∀ r ∈ krForms,
      readings {left := "viśvata", right := r} (vedic .other .ordinary) = [.dental]) ∧
    forms {left := "paya", right := "karati"} (vedic .other .ordinary) = ["payaskarati"] ∧
    vedic .other .ordinary {left := "aditi", right := "karat"} = none := by decide

-- coverage: 8.3.51 | overPari | Vedic pari gives dental substitution exactly for ablative plus the sense above
theorem overPari (lhs : String) (e : Ending) (meaning : Sense) :
    vedic e meaning {left := lhs, right := "pari"} = some [.dental] ↔
      e = .ablative ∧ meaning = .above := by
  have h : "pari" ∉ krForms := by decide
  simp [vedic, h]

theorem pariExamples :
    forms {left := "diva", right := "pari"} (vedic .ablative .above) = ["divaspari"] ∧
    vedic .ablative .around {left := "pṛthivyā", right := "pari"} = none ∧
    vedic .other .above {left := "bhogai", right := "pari"} = none := by decide

-- coverage: 8.3.52 | patuAttestations | Two positive ablative junctions and one retained ḥ before pātu, restricted to the cited examples
theorem patuAttestations :
    forms {left := "diva", right := "pātu"} (vedic .ablative .ordinary) = ["divaspātu"] ∧
    forms {left := "rājña", right := "pātu"} (vedic .ablative .ordinary) = ["rājñaspātu"] ∧
    forms {left := "pariṣada", right := "pātu"} (vedic .ablative .ordinary) = ["pariṣadaḥpātu"] ∧
    vedic .genitive .ordinary {left := "diva", right := "pātu"} = none := by decide

/-- On the pati group the genitive guard and the lexically exceptional
form are independent. No kṛ or ablative branch can take this junction. -/
theorem patiGroupContrast (w r : String) (hr : r ∈ patiGroup) (e : Ending) :
    vedic e .ordinary {left := w, right := r} =
      if e ≠ .genitive then none
      else if w = "iḍāyā" then some [.keep, .dental] else some [.dental] := by
  have disjoint : ∀ x ∈ patiGroup, x ∉ krForms ∧ x ≠ "pari" ∧ x ≠ "pātu" := by decide
  obtain ⟨hkr, hpari, hpatu⟩ := disjoint r hr
  simp only [vedic, if_neg hkr, if_neg hpari, if_neg hpatu, if_pos hr]

-- coverage: 8.3.53 | genitiveSeries | The seven Vedic pati-group members with their cited genitives and a nominative contrast
theorem genitiveSeries :
    (∀ pair ∈ [("vāca", "pati"), ("diva", "putra"), ("diva", "pṛṣṭha"),
      ("tamasa", "pāra"), ("ila", "pada"), ("diva", "payas"), ("rāya", "poṣa")],
      readings {left := pair.1, right := pair.2} (vedic .genitive .ordinary) = [.dental]) ∧
    vedic .other .ordinary {left := "manu", right := "putra"} = none := by decide

-- coverage: 8.3.54 | idaOptional | Genitive iḍāyāḥ relaxes the mandatory dental to a two-way choice across the seven members
theorem idaOptional :
    (∀ r ∈ patiGroup, readings {left := "iḍāyā", right := r} (vedic .genitive .ordinary)
      = [.keep, .dental]) ∧
    vedic .ablative .ordinary {left := "iḍāyā", right := "pati"} = none ∧
    forms {left := "iḍāyā", right := "pati"} (vedic .genitive .ordinary)
      = ["iḍāyāḥpati", "iḍāyāspati"] := by decide

end Panini.Batch.B193
