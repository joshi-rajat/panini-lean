import Std

/-!
# Selected upapada compounds of Aṣṭādhyāyī 3.2.32–51

Sources

* [Sūtrapāṭha and anuvṛtti](https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt),
  entries 32032–32051.
* [Kāśikāvṛtti, 3.2](https://ashtadhyayi.com/kashika/11?scroll=kashika-32032),
  especially 32–37 on the object conditions and nipātana, and 48–51 on han and gam.
* [Siddhāntakaumudī with Bālamanoramā](https://www.premabase.com/siddhanta-kaumudi/p67/index.html),
  2947–2968, including the eight-root reading of 2963 and the distinction
  between the causative tāpi and simple tap. See also
  [Padamañjarī, 3.2](https://ashtadhyayi.com/padamanjari/11?scroll=padamanjari-32048).

The input is a parsed relation to an IAST nominal base. The caller supplies the
meaning, verbal lexeme, and presence of apa. A query considers one construction
in isolation. In particular, an ordinary object query has no vow, wish or
naming condition. An empty result means only that this fragment offers nothing.
It does not exclude other affixes or readings. No priority between overlapping
contexts, general aṇ fallback, vārttika extensions, or tadantavidhi is inferred.

Outputs are pairs of technical affix and uninflected base before feminine
formation, case endings and accent. Later sound changes are local realizations
for the cited examples. Theorems about arbitrary strings in the open classes
of names and wishes concern selection, not the spelling of arbitrary words.
-/
namespace Panini.Batch.B041

inductive Root where
  | lih | pac | tud | drs | tap | mad | dhma
  | vad | tapi | yam | dari | sah | kas | kr | bhu
  | bhr | tr | vr | ji | dhari | dam | gam | han
  deriving DecidableEq, Repr

inductive Affix where
  | khash | khac | an | da | nini
  deriving DecidableEq, Repr

inductive Preverb where
  | bare | apa
  deriving DecidableEq, Repr

/-- In negation the verb is negated, with a positive object supplied.
The exceptional readings of 3.2.37 are distinguished by the relation
of the first member (manner, instrument, subject in a locus derivation).
The instrument of 3.2.45 is the *denotation of the result*. -/
inductive Reading where
  | object | negatedVerb | manner | byInstrument | locusOfSubject
  | vow | denotesInstrument | denotesAction | designation | wish
  deriving DecidableEq, Repr

def measures := ["prastha", "droṇa", "khārī"]
def twoGrades := ["kṣema", "priya", "madra"]
def destinations := ["anta", "atyanta", "adhvan", "dūra", "pāra", "sarva", "ananta"]
def nameRoots : List Root := [.bhr, .tr, .vr, .ji, .dhari, .sah, .tap, .dam]

private def offer (condition : Bool) (a : Affix) : List Affix :=
  if condition then [a] else []

/-- Ordinary agent reading with an unprefixed root and an object.
The parimāṇa class is represented by three units. For nakha, pac
is construed as heating. The list for kṛ preserves both affixes. -/
def ordinary (u : String) : Root → List Affix
  | .lih => offer (["vaha", "abhra"].contains u) .khash
  | .pac => offer (measures.contains u || ["mita", "nakha"].contains u) .khash
  | .tud => offer (["vidhu", "arus"].contains u) .khash
  | .tap => offer (u == "lalāṭa") .khash
  | .vad => offer (["priya", "vaśa"].contains u) .khac
  | .tapi => offer (["dviṣat", "para"].contains u) .khac
  | .dari => offer (u == "pur") .khac
  | .sah => offer (u == "sarva") .khac
  | .kas => offer (["sarva", "kūla", "abhra", "karīṣa"].contains u) .khac
  | .kr => if twoGrades.contains u then [.khac, .an]
           else offer (["megha", "ṛti", "bhaya"].contains u) .khac
  | .gam => offer (destinations.contains u) .da
  | .han => offer (["kumāra", "śiras"].contains u) .nini
  | _ => []

/-- Alternatives contributed by the selected rules in a single reading.
Designations presuppose a suitable subanta, wishes an object. The apa
branch isolates the non-wish use of 3.2.50. -/
def select (u : String) (r : Root) : Reading → Preverb → List Affix
  | .object, .apa => offer (r == .han && ["kleśa", "tamas"].contains u) .da
  | _, .apa => []
  | .object, .bare => ordinary u r
  | .negatedVerb, .bare => offer (r == .drs && u == "sūrya") .khash
  | .manner, .bare => offer (r == .drs && u == "ugra") .khash
  | .byInstrument, .bare => offer (r == .mad && u == "irā") .khash
  | .locusOfSubject, .bare => offer (r == .dhma && u == "pāṇi") .khash
  | .vow, .bare => offer (r == .yam && u == "vāc") .khac
  | .denotesInstrument, .bare | .denotesAction, .bare =>
      offer (r == .bhu && u == "āśita") .khac
  | .designation, .bare => offer (nameRoots.contains r || r == .gam) .khac
  | .wish, .bare => offer (r == .han) .da

/-! ## Local realization

The outputs use a homorganic nasal before the represented stops. Shortening
and mum follow 6.3.66–67, with the cluster simplification of arus and dviṣat
collapsed. The am of vāc and pur is separate (6.3.69). In the three
nipātanas of 3.2.37 the given allomorphs include mad without śyan.
-/

private def nasal (right : String) : String :=
  match right.toList.head? with
  | some 'k' | some 'g' => "ṅ"
  | some 'j' => "ñ"
  | some 't' | some 'd' => "n"
  | some 'p' | some 'b' | some 'm' => "m"
  | _ => "ṃ"

private def trimFinal (u : String) (n : Nat) : String :=
  String.mk ((u.toList.reverse.drop n).reverse)

private def beforeNasal (u : String) : String :=
  if u == "vāc" || u == "pur" then u ++ "a"
  else if u == "arus" || u == "dviṣat" then trimFinal u 1
  else match u.toList.reverse with
    | 'ī' :: xs => String.mk (xs.reverse ++ ['i'])
    | 'ā' :: xs => String.mk (xs.reverse ++ ['a'])
    | _ => u

/-- Local effect of khaci hrasvaḥ (6.4.94) followed by ṇi deletion
on tāpi, dāri and dhāri. -/
private def shortCausative (base : String) : String :=
  String.mk ((trimFinal base 1).toList.map fun c => if c == 'ā' then 'a' else c)

/-- The ending after it deletion. -/
def ending : Affix → String
  | .nini => "in"
  | _ => "a"

/-- Verb material before the ending, used only on licensed pairs.
Ḍa deletes the ṭi of gam or han (respectively am, an). The short and
long grades of kṛ are selected by khac and aṇ respectively. -/
def verbalBase (r : Root) (a : Affix) : String :=
  match r with
  | .lih => "lih"
  | .pac => "pac"
  | .tud => "tud"
  | .drs => "paśy"
  | .tap => "tap"
  | .mad => "mad"
  | .dhma => "dham"
  | .vad => "vad"
  | .tapi => shortCausative "tāpi"
  | .yam => "yam"
  | .dari => shortCausative "dāri"
  | .sah => "sah"
  | .kas => "kaṣ"
  | .kr => if a == .an then "kār" else "kar"
  | .bhu => "bhav"
  | .bhr => "bhar"
  | .tr => "tar"
  | .vr => "var"
  | .ji => "jay"
  | .dhari => shortCausative "dhāri"
  | .dam => "dam"
  | .gam => if a == .da then trimFinal "gam" 2 else "gam"
  | .han => if a == .da then trimFinal "han" 2 else "ghāt"

private def firstMember (u : String) (q : Reading) (p : Preverb)
    (a : Affix) (right : String) : String :=
  match a with
  | .khash | .khac =>
      let left := if q == .negatedVerb then "a" ++ u else u
      beforeNasal left ++ nasal right
  | .an => u
  | .da =>
      match p with
      | .bare => if u == "adhvan" then trimFinal u 1 else u
      | .apa => if u == "tamas" then trimFinal u 2 ++ "opa"
                else trimFinal u 1 ++ "āpa"
  | .nini => if u == "śiras" then "śīrṣa" else u

def spell (u : String) (r : Root) (q : Reading) (p : Preverb) (a : Affix) : String :=
  let right := verbalBase r a ++ ending a
  firstMember u q p a right ++ right

def derive (u : String) (r : Root) (q : Reading := .object)
    (p : Preverb := .bare) : List (Affix × String) :=
  (select u r q p).map fun a => (a, spell u r q p a)

/-- Soundness and completeness of realization with respect to selection.
This applies even when the list of choices contains two alternatives. -/
theorem derivation_iff (u : String) (r : Root) (q : Reading) (p : Preverb)
    (a : Affix) (s : String) :
    (a, s) ∈ derive u r q p ↔ a ∈ select u r q p ∧ spell u r q p a = s := by
  simp only [derive, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h, rfl, hs⟩
    exact ⟨h, hs⟩
  · rintro ⟨h, hs⟩
    exact ⟨a, h, rfl, hs⟩

theorem unique_for_affix {u : String} {r : Root} {q : Reading} {p : Preverb}
    {a : Affix} {s t : String}
    (hs : (a, s) ∈ derive u r q p) (ht : (a, t) ∈ derive u r q p) : s = t := by
  rw [derivation_iff] at hs ht
  exact hs.2.symm.trans ht.2

private theorem offer_short (c : Bool) (a : Affix) : (offer c a).length ≤ 1 := by
  cases c <;> simp [offer]

/-- All branches are single-valued or empty, apart from a specific
ordered pair. This excludes any implicit mixing of affix domains. -/
theorem selection_shape (u : String) (r : Root) (q : Reading) (p : Preverb) :
    (select u r q p).length ≤ 1 ∨ select u r q p = [.khac, .an] := by
  cases p <;> cases q <;> simp [select, offer_short]
  cases r <;> simp [ordinary, offer_short]
  split <;> simp_all [offer_short]

theorem at_most_two (u : String) (r : Root) (q : Reading) (p : Preverb) :
    (derive u r q p).length ≤ 2 := by
  simp only [derive, List.length_map]
  rcases selection_shape u r q p with h | h
  · exact Nat.le_trans h (by decide)
  · simp [h]

private theorem offer_ne_two (c : Bool) (a : Affix) : (offer c a).length ≠ 2 := by
  exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (offer_short c a) (by decide))

/-- Exactly the object environment of 3.2.44 yields two alternatives.
In particular the inherited khac of 3.2.43 alone does not entail aṇ. -/
theorem two_choices_iff (u : String) (r : Root) (q : Reading) (p : Preverb) :
    (derive u r q p).length = 2 ↔
      q = .object ∧ p = .bare ∧ r = .kr ∧ u ∈ twoGrades := by
  simp only [derive, List.length_map]
  cases p <;> cases q <;> simp [select, offer_ne_two]
  cases r <;> simp [ordinary, offer_ne_two]
  split <;> simp_all [offer_ne_two]

/-! ## Khaś, including the exceptional forms -/

-- coverage: 3.2.32 | lih_objects | Bare lih with vaha and abhra, excluding the kaṣ object kūla.
theorem lih_objects :
    derive "vaha" .lih = [(.khash, "vahaṃliha")] ∧
    derive "abhra" .lih = [(.khash, "abhraṃliha")] ∧
    derive "kūla" .lih = [] := by decide

-- coverage: 3.2.33 | pac_measures | Three measures with pac, with shortening of khārī and a non-measure control.
theorem pac_measures :
    derive "prastha" .pac = [(.khash, "prasthampaca")] ∧
    derive "droṇa" .pac = [(.khash, "droṇampaca")] ∧
    derive "khārī" .pac = [(.khash, "khārimpaca")] ∧
    derive "vaha" .pac = [] := by decide

-- coverage: 3.2.34 | pac_extension | Mita and nakha extend the modeled measure class, the latter with pac in the heating sense.
theorem pac_extension :
    "mita" ∉ measures ∧ "nakha" ∉ measures ∧
    derive "mita" .pac = [(.khash, "mitampaca")] ∧
    derive "nakha" .pac = [(.khash, "nakhampaca")] ∧
    derive "nakha" .tud = [] := by decide

-- coverage: 3.2.35 | tud_objects | Vidhu and arus with tud, including loss of the final s in the latter compound.
theorem tud_objects :
    derive "vidhu" .tud = [(.khash, "vidhuntuda")] ∧
    derive "arus" .tud = [(.khash, "aruntuda")] ∧
    derive "arus" .pac = [] := by decide

-- coverage: 3.2.36 | seeing_and_heating | Negation of seeing the sun, literal forehead heating, and exclusion of crossed pairings.
theorem seeing_and_heating :
    derive "sūrya" .drs .negatedVerb = [(.khash, "asūryampaśya")] ∧
    derive "lalāṭa" .tap = [(.khash, "lalāṭantapa")] ∧
    derive "sūrya" .drs = [] ∧ derive "sūrya" .tap .negatedVerb = [] ∧
    derive "lalāṭa" .drs = [] := by decide

-- coverage: 3.2.37 | fixed_readings | Three lexicalized khaś forms with their adverbial, instrumental and locus readings.
theorem fixed_readings :
    derive "ugra" .drs .manner = [(.khash, "ugrampaśya")] ∧
    derive "irā" .mad .byInstrument = [(.khash, "irammada")] ∧
    derive "pāṇi" .dhma .locusOfSubject = [(.khash, "pāṇindhama")] ∧
    derive "ugra" .drs = [] ∧ derive "irā" .mad = [] ∧ derive "pāṇi" .dhma = [] := by
  decide

/-! ## Khac and the additional aṇ -/

-- coverage: 3.2.38 | vad_objects | Priya and vaśa select khac with vad in the ordinary object construction.
theorem vad_objects :
    derive "priya" .vad = [(.khac, "priyaṃvada")] ∧
    derive "vaśa" .vad = [(.khac, "vaśaṃvada")] ∧
    derive "priya" .pac = [] := by decide

-- coverage: 3.2.39 | causative_tap | Khac with tāpi and the dviṣat and para objects, distinguishing simple tap.
theorem causative_tap :
    derive "dviṣat" .tapi = [(.khac, "dviṣantapa")] ∧
    derive "para" .tapi = [(.khac, "parantapa")] ∧
    derive "para" .tap = [] ∧ derive "lalāṭa" .tapi = [] := by decide

-- coverage: 3.2.40 | vow_of_silence | Khac with vāc and yam precisely in the vow reading among the isolated bare constructions.
theorem vow_of_silence (q : Reading) :
    derive "vāc" .yam q = [(.khac, "vācaṃyama")] ↔ q = .vow := by
  cases q <;> decide

-- coverage: 3.2.41 | city_and_all | Pair pur with causative dāri and sarva with sah outside the designation reading.
theorem city_and_all :
    derive "pur" .dari = [(.khac, "purandara")] ∧
    derive "sarva" .sah = [(.khac, "sarvaṃsaha")] ∧
    derive "pur" .sah = [] ∧ derive "sarva" .dari = [] := by decide

-- coverage: 3.2.42 | scraping | Four objects with kaṣ, contrasting abhra with its separate lih formation.
theorem scraping :
    derive "sarva" .kas = [(.khac, "sarvaṅkaṣa")] ∧
    derive "kūla" .kas = [(.khac, "kūlaṅkaṣa")] ∧
    derive "abhra" .kas = [(.khac, "abhraṅkaṣa")] ∧
    derive "karīṣa" .kas = [(.khac, "karīṣaṅkaṣa")] ∧
    derive "abhra" .kas ≠ derive "abhra" .lih ∧ derive "vaha" .kas = [] := by decide

-- coverage: 3.2.43 | makers | Khac alone for bare kṛ with megha, ṛti and bhaya within the fragment.
theorem makers :
    derive "megha" .kr = [(.khac, "meghaṅkara")] ∧
    derive "ṛti" .kr = [(.khac, "ṛtiṅkara")] ∧
    derive "bhaya" .kr = [(.khac, "bhayaṅkara")] ∧
    derive "megha" .kas = [] := by decide

-- coverage: 3.2.44 | two_choices_iff | Exactly three ordinary object inputs for kṛ have two outputs in the fragment.
theorem alternatives :
    derive "kṣema" .kr = [(.khac, "kṣemaṅkara"), (.an, "kṣemakāra")] ∧
    derive "priya" .kr = [(.khac, "priyaṅkara"), (.an, "priyakāra")] ∧
    derive "madra" .kr = [(.khac, "madraṅkara"), (.an, "madrakāra")] := by decide

-- coverage: 3.2.45 | satiation | The identical āśitambhava base represents means and action, excluding agentive readings.
theorem satiation (q : Reading) :
    derive "āśita" .bhu q = [(.khac, "āśitambhava")] ↔
      q = .denotesInstrument ∨ q = .denotesAction := by
  cases q <;> decide

/-- The name condition extends from the eight roots of 3.2.46 to
gam in 3.2.47. This statement quantifies over all supplied subantas. -/
theorem designation_iff (u : String) (r : Root) :
    .khac ∈ select u r .designation .bare ↔ r ∈ nameRoots ∨ r = .gam := by
  simp [select, offer]

-- coverage: 3.2.46 | named_bases | Eight illustrative names use khac including separate vṛ and ji, with an ordinary object contrast.
theorem named_bases :
    derive "viśva" .bhr .designation = [(.khac, "viśvambhara")] ∧
    derive "ratha" .tr .designation = [(.khac, "rathantara")] ∧
    derive "pati" .vr .designation = [(.khac, "patiṃvara")] ∧
    derive "śatru" .ji .designation = [(.khac, "śatruñjaya")] ∧
    derive "yuga" .dhari .designation = [(.khac, "yugandhara")] ∧
    derive "śatru" .sah .designation = [(.khac, "śatruṃsaha")] ∧
    derive "śatru" .tap .designation = [(.khac, "śatruntapa")] ∧
    derive "ari" .dam .designation = [(.khac, "arindama")] ∧
    derive "viśva" .bhr = [] := by decide

-- coverage: 3.2.47 | name_with_gam | The designation reading licenses khac with gam even beyond the eight roots.
theorem name_with_gam :
    Root.gam ∉ nameRoots ∧
    derive "suta" .gam .designation = [(.khac, "sutaṅgama")] ∧
    derive "suta" .gam = [] := by decide

/-! ## Ḍa and ṇini -/

theorem ordinary_gam_iff (u : String) :
    .da ∈ select u .gam .object .bare ↔ u ∈ destinations := by
  simp [select, ordinary, offer]

-- coverage: 3.2.48 | going | Seven non-designation object compounds of gam with ḍa, contrasting the retained root of khac.
theorem going :
    derive "anta" .gam = [(.da, "antaga")] ∧
    derive "atyanta" .gam = [(.da, "atyantaga")] ∧
    derive "adhvan" .gam = [(.da, "adhvaga")] ∧
    derive "dūra" .gam = [(.da, "dūraga")] ∧
    derive "pāra" .gam = [(.da, "pāraga")] ∧
    derive "sarva" .gam = [(.da, "sarvaga")] ∧
    derive "ananta" .gam = [(.da, "anantaga")] ∧
    verbalBase .gam .da ≠ verbalBase .gam .khac ∧
    derive "anta" .bhr = [] := by decide

-- coverage: 3.2.49 | wish_with_han | For any supplied object, bare han has ḍa precisely in the wish construction.
theorem wish_with_han (u : String) (q : Reading) :
    .da ∈ select u .han q .bare ↔ q = .wish := by
  cases q <;> simp [select, ordinary, offer, nameRoots]

theorem wish_example :
    derive "śatru" .han .wish = [(.da, "śatruha")] ∧
    derive "śatru" .han = [] := by decide

-- coverage: 3.2.50 | apa_han | For the two objects apa permits ḍa in the absence of a wish, with both junctions computed.
theorem apa_han :
    derive "kleśa" .han .object .apa = [(.da, "kleśāpaha")] ∧
    derive "tamas" .han .object .apa = [(.da, "tamopaha")] ∧
    derive "kleśa" .han = [] ∧ derive "tamas" .han = [] ∧
    derive "śatru" .han .object .apa = [] ∧
    derive "kleśa" .gam .object .apa = [] := by decide

-- coverage: 3.2.51 | child_and_head | Unprefixed han takes ṇini with kumāra and underlying śiras, realized with śīrṣa.
theorem child_and_head :
    derive "kumāra" .han = [(.nini, "kumāraghātin")] ∧
    derive "śiras" .han = [(.nini, "śīrṣaghātin")] ∧
    derive "śiras" .han .object .apa = [] ∧
    derive "kumāra" .gam = [] := by decide

end Panini.Batch.B041
