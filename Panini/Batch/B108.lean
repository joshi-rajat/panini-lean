import Std

/-!
# Possessive derivatives in Aṣṭādhyāyī 5.2.120–139

Assume the possessive or locative relation of 5.2.94 and an already analyzed
prātipadika. The caller supplies the intended meaning, segmentation and locus.
Each selector returns the contributions of the indicated rules only. An empty
list is silence in that part of the grammar. There is no global resolution of
competition with matup, ṭhan or other rules. In particular the -as test and
the arśas group are separate queries. Gaṇa samples are deliberately small.

Inputs are unaccented IAST. Outputs are intermediate stems before gender,
case and general phonology such as ṇatva. For instance puṣkarin is the input
to later operations yielding puṣkariṇī. Selected changes at the affix boundary
are included. There is no claim of a general sandhi or it-marker algorithm.

Sources for the readings and contrasts are the Kāśikāvṛtti, chapter 5,
second pāda, under each rule at
https://sa.wikisource.org/wiki/काशिकावृत्तिः/पञ्चमोध्यायः
and the indexed commentaries at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/ .
Sūtra numbering and text follow the project's pinned sūtrapāṭha.
-/

namespace Panini.Batch.B108

/-- A formation records the suffix and, where needed, its accompanying
operation. The two ini routes differ in whether kuk augments the base. -/
inductive Route where
  | yap | vini | longVini | yus | gmini | alac | atac | amin | ac
  | ini | kukIni | matup | ba | bha | ti | tu | ta | yas
  deriving DecidableEq, Repr

/-- Test an ending on a list of IAST characters. -/
def ends (s part : String) : Bool :=
  part.toList.reverse.isPrefixOf s.toList.reverse

/-- The -man examples lose -an before -in. The other examples here have
a final short a, which drops except when kuk intervenes. -/
def iniBase (s : String) : String :=
  if ends s "man" then s.dropRight 2 else s.dropRight 1

/-- Local realization on the inputs licensed below. For the final two
rules the m of kam and śam is retained before labials, replaced by n
before dentals and expressed as anusvāra before y. -/
def realize (s : String) : Route → String
  | .yap => s.dropRight 1 ++ "ya"
  | .vini => (if s = "sraj" then s.dropRight 1 ++ "g" else s) ++ "vin"
  | .longVini => s.dropRight 1 ++ "āvin"
  | .yus => (if ends s "m" then s.dropRight 1 ++ "ṃ" else s) ++ "yu"
  | .gmini => s.dropRight 1 ++ "gmin"
  | .alac => s ++ "āla"
  | .atac => s ++ "āṭa"
  | .amin => s.dropRight 1 ++ "āmin"
  | .ac => s ++ "a"
  | .ini => iniBase s ++ "in"
  | .kukIni => s ++ "k" ++ "in"
  | .matup => s ++ "vat"
  | .ba => s ++ "ba"
  | .bha => s ++ "bha"
  | .ti => s.dropRight 1 ++ "nti"
  | .tu => s.dropRight 1 ++ "ntu"
  | .ta => s.dropRight 1 ++ "nta"
  | .yas => s.dropRight 1 ++ "ṃya"

def forms (s : String) (routes : List Route) := routes.map (realize s)

/-! ## 5.2.120–127

For 5.2.122 the supplement includes three long-ā bases and the lengthened
variants of three short-a examples in the Kāśikā's discussion of bahulam.
The model makes no universal prediction of Vedic usage. For 5.2.123 we
test the Vedic use only, leaving the disputed classical scope open.
For 5.2.125 the Kāśikā takes disparagement as a further condition.
See https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.2.122.htm
and https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.2.125.htm .
-/

inductive Sense where
  | neutral | struck | praised | authority | speech (much disparaged : Bool)
  deriving DecidableEq, Repr

/-- Special senses of rūpa and sva, the split of vāc, and two members of
the open arśas class. -/
def special (s : String) (u : Sense) : List Route :=
  if s = "rūpa" then
    if u = .struck ∨ u = .praised then [.yap] else []
  else if s = "vāc" then
    if u = .speech true true then [.alac, .atac] else [.gmini]
  else if s = "sva" then
    if u = .authority then [.amin] else []
  else if s ∈ ["arśas", "uras"] then [.ac]
  else []

def specialForms (s : String) (u : Sense) := forms s (special s u)

-- coverage: 5.2.120 | rupa_conditions | Stamping or praise licenses rūpya from rūpa, excluding neutral possession.
theorem rupa_conditions (u : Sense) :
    specialForms "rūpa" u = ["rūpya"] ↔ u = .struck ∨ u = .praised := by
  by_cases h : u = .struck ∨ u = .praised
  · simp [specialForms, special, h, forms]
    rfl
  · simp [specialForms, special, h, forms]

/-- Isolate suffix shape from the three lexical additions. -/
def ordinaryVini (s : String) : List Route :=
  if ends s "as" || ["māyā", "medhā", "sraj"].contains s then [.vini] else []

-- coverage: 5.2.121 | vini_domain | Exact ordinary vini trigger on IAST stems, independently of other affixes.
theorem vini_domain (s : String) :
    .vini ∈ ordinaryVini s ↔
      ends s "as" = true ∨ s = "māyā" ∨ s = "medhā" ∨ s = "sraj" := by
  simp [ordinaryVini, apply_ite (fun xs : List Route => Route.vini ∈ xs)]

theorem as_final (xs : List Char) :
    .vini ∈ ordinaryVini (String.mk (xs ++ ['a', 's'])) := by
  apply (vini_domain _).mpr
  left
  unfold ends
  change (['s', 'a'] : List Char).isPrefixOf (xs ++ ['a', 's']).reverse = true
  simp [List.isPrefixOf]

theorem vini_examples :
    ["yaśas", "payas", "māyā", "medhā", "sraj", "vāta"].map
      (fun s => forms s (ordinaryVini s)) =
    [["yaśasvin"], ["payasvin"], ["māyāvin"], ["medhāvin"], ["sragvin"], []] := by
  decide

def vedicSupplement (s : String) (vedic : Bool) : List Route :=
  if vedic then
    if s ∈ ["dvaya", "ubhaya", "hṛdaya"] then [.longVini]
    else if s ∈ ["aṣṭrā", "mekhalā", "rujā"] then [.vini]
    else if s = "ūrṇā" then [.yus] else []
  else []

theorem vedic_extension :
    let words := ["aṣṭrā", "mekhalā", "rujā"]
    words.map (fun s => forms s (vedicSupplement s true)) =
      [["aṣṭrāvin"], ["mekhalāvin"], ["rujāvin"]] ∧
    words.map ordinaryVini = [[], [], []] ∧
    words.map (fun s => vedicSupplement s false) = [[], [], []] := by
  decide

-- coverage: 5.2.122 | lengthened_vedic | Three Vedic long-vowel vini examples discussed under bahulam, outside ordinary eligibility.
theorem lengthened_vedic :
    let words := ["dvaya", "ubhaya", "hṛdaya"]
    words.map (fun s => forms s (vedicSupplement s true)) =
      [["dvayāvin"], ["ubhayāvin"], ["hṛdayāvin"]] ∧
    words.map ordinaryVini = [[], [], []] ∧
    words.map (fun s => vedicSupplement s false) = [[], [], []] := by
  decide

-- coverage: 5.2.123 | wool_yus | Vedic ūrṇā takes yus with the stem-final long vowel retained.
theorem wool_yus :
    forms "ūrṇā" (vedicSupplement "ūrṇā" true) = ["ūrṇāyu"] ∧
    vedicSupplement "ūrṇa" true = [] := by
  decide

-- coverage: 5.2.124 | speech_default | Vāc gives vāgmin even for abundant speech when there is no disparagement.
theorem speech_default (much : Bool) :
    specialForms "vāc" (.speech much false) = ["vāgmin"] := by
  cases much <;> decide

-- coverage: 5.2.125 | speech_override | Exactly the disparaged abundant speech reading replaces gmini with ālac and āṭac in this model.
theorem speech_override (much disparaged : Bool) :
    specialForms "vāc" (.speech much disparaged) =
      (if much && disparaged then ["vācāla", "vācāṭa"] else ["vāgmin"]) := by
  cases much <;> cases disparaged <;> decide

-- coverage: 5.2.126 | master | The lexical āmin formation is selected for sva with authority, absent in the neutral use.
theorem master :
    specialForms "sva" .authority = ["svāmin"] ∧
    specialForms "sva" .neutral = [] ∧ specialForms "rūpa" .authority = [] := by
  decide

-- coverage: 5.2.127 | arsas_ac | Two members of arśa-ādi form ac derivatives, contrasting payas with the same ending.
theorem arsas_ac :
    specialForms "arśas" .neutral = ["arśasa"] ∧
    specialForms "uras" .neutral = ["urasa"] ∧
    specialForms "payas" .neutral = [] ∧ ordinaryVini "payas" = [.vini] := by
  decide

/-! ## 5.2.128–137

The Kāśikā on 5.2.128 carries forward short a, excludes body parts, and
contrasts a dvandva borne by a living being with one on a tree. On 5.2.129
it distinguishes vāta as an illness from wind in a cave. The augment is an
adjustment of an already available ini derivation.

Compound members are supplied in their joining forms. In this fragment
ordinals have an independently established pūraṇa analysis. A name is a
reading of the whole derivative. The two endings -man and -ma are tested
on the input itself, as in the Kāśikā on 5.2.137.
-/

inductive Base where
  | simple (s : String)
  | dvandva (left right : String)
  | compound (left right : String)
  | ordinal (s : String)
  deriving DecidableEq, Repr

def Base.stem : Base → String
  | .simple s | .ordinal s => s
  | .dvandva l r | .compound l r => l ++ r

def Base.paired : Base → Bool
  | .dvandva _ _ => true
  | _ => false

inductive Reading where
  | ordinary | disease | reproach | age | species | student | place | name
  deriving DecidableEq, Repr

inductive Locus where
  | onLiving | bodyPart | elsewhere
  deriving DecidableEq, Repr

def onLiving (b : Base) (u : Reading) (l : Locus) : Bool :=
  l == .onLiving && ends b.stem "a" && (b.paired || u == .disease || u == .reproach)

/-- Restricted gaṇa samples plus the ordinal, compound and semantic
conditions of the ordinary ini series. A simple varṇa is kept apart from
the final member of a compound. -/
def plainIni (b : Base) (u : Reading) : Bool :=
  (u == .name && (ends b.stem "man" || ends b.stem "ma")) ||
    match b with
    | .ordinal s => u == .age && ends s "a"
    | .compound first last =>
        first != "" && ["dharma", "śīla", "varṇa"].contains last
    | .simple s =>
        ["sukha", "duḥkha", "śīla"].contains s ||
        (s == "hasta" && u == .species) ||
        (s == "varṇa" && u == .student) ||
        (["puṣkara", "padma", "utpala"].contains s && u == .place)
    | .dvandva _ _ => false

def balaSample (b : Base) : Bool :=
  [.simple "bala", .simple "utsāha"].contains b

def iniRoutes (b : Base) (u : Reading) (l : Locus) : List Route :=
  if onLiving b u l then
    if u = .disease ∧ (b = .simple "vāta" ∨ b = .simple "atisāra") then
      [.kukIni]
    else [.ini]
  else if plainIni b u then [.ini]
  else if balaSample b then [.matup, .ini]
  else []

def iniForms (b : Base) (u : Reading) (l : Locus := .elsewhere) :=
  forms b.stem (iniRoutes b u l)

-- coverage: 5.2.128 | living_condition | The short-a dvandva, illness or reproach branch requires a living locus distinct from a body part.
theorem living_condition (b : Base) (u : Reading) (l : Locus) :
    onLiving b u l = true ↔ l = .onLiving ∧ ends b.stem "a" = true ∧
      (b.paired = true ∨ u = .disease ∨ u = .reproach) := by
  simp [onLiving, and_assoc, or_assoc]

/-- Being in this class suffices for ini, independently of membership
in the lists of the later rules. The augment is the only variation. -/
theorem living_routes (b : Base) (u : Reading) (l : Locus)
    (hl : l = .onLiving) (ha : ends b.stem "a" = true)
    (hc : b.paired = true ∨ u = .disease ∨ u = .reproach) :
    iniRoutes b u l = [.ini] ∨ iniRoutes b u l = [.kukIni] := by
  have h := (living_condition b u l).mpr ⟨hl, ha, hc⟩
  unfold iniRoutes
  rw [if_pos h]
  split <;> simp

theorem living_examples :
    iniForms (.dvandva "kaṭaka" "valaya") .ordinary .onLiving = ["kaṭakavalayin"] ∧
    iniForms (.simple "kuṣṭha") .disease .onLiving = ["kuṣṭhin"] ∧
    iniForms (.simple "kākatāluka") .reproach .onLiving = ["kākatālukin"] ∧
    iniForms (.dvandva "puṣpa" "phala") .ordinary .elsewhere = [] ∧
    iniForms (.dvandva "pāṇi" "pāda") .ordinary .bodyPart = [] ∧
    iniForms (.dvandva "citra" "lalāṭikā") .ordinary .onLiving = [] := by
  decide

-- coverage: 5.2.129 | kuk_domain | Only vāta and atisāra as illnesses in a living being take the augmented ini route.
theorem kuk_domain (b : Base) (u : Reading) (l : Locus) :
    .kukIni ∈ iniRoutes b u l ↔ l = .onLiving ∧ u = .disease ∧
      (b = .simple "vāta" ∨ b = .simple "atisāra") := by
  constructor
  · intro h
    unfold iniRoutes at h
    split at h
    next hLiving =>
      split at h
      next hDisease => exact ⟨((living_condition b u l).mp hLiving).1, hDisease⟩
      next => simp at h
    next => split at h <;> simp at h
  · rintro ⟨rfl, rfl, h | h⟩ <;> subst b <;> decide

theorem kuk_examples :
    iniForms (.simple "vāta") .disease .onLiving = ["vātakin"] ∧
    iniForms (.simple "atisāra") .disease .onLiving = ["atisārakin"] ∧
    iniForms (.simple "vāta") .ordinary .elsewhere = [] := by
  decide

-- coverage: 5.2.130 | age_ordinals | Short-a pūraṇa stems take ini in the age reading, with a contrasting non-age use.
theorem age_ordinals (s : String) (ha : ends s "a" = true) :
    iniForms (.ordinal s) .age = [s.dropRight 1 ++ "in"] ∧
    iniForms (.ordinal s) .ordinary = [] := by
  have hm : ends s "man" = false := by
    unfold ends at ha ⊢
    cases hr : s.toList.reverse with
    | nil => rfl
    | cons c rest =>
      rw [hr] at ha
      change (['a'] : List Char).isPrefixOf (c :: rest) = true at ha
      simp [List.isPrefixOf] at ha
      subst c
      rfl
  simp [iniForms, iniRoutes, plainIni, onLiving, balaSample, Base.stem,
    ha, forms, realize, iniBase, hm]

theorem ordinal_examples :
    iniForms (.ordinal "pañcama") .age = ["pañcamin"] ∧
    iniForms (.ordinal "navama") .age = ["navamin"] ∧
    iniForms (.simple "pañcama") .age = [] := by
  decide

-- coverage: 5.2.131 | sukha_group | Three sukha-ādi members take ini without an age or living-locus condition, excluding matup here.
theorem sukha_group :
    ["sukha", "duḥkha", "śīla"].map (fun s => iniForms (.simple s) .ordinary) =
      [["sukhin"], ["duḥkhin"], ["śīlin"]] ∧
    iniForms (.simple "dharma") .ordinary = [] := by
  decide

-- coverage: 5.2.132 | final_member | Each of dharma, śīla and varṇa independently conditions ini as the last member of a compound.
theorem final_member (first last : String) :
    iniRoutes (.compound first last) .ordinary .elsewhere = [.ini] ↔
    first ≠ "" ∧ (last = "dharma" ∨ last = "śīla" ∨ last = "varṇa") := by
  simp [iniRoutes, plainIni, onLiving, balaSample]
  intro _
  by_cases hd : last = "dharma" <;> by_cases hs : last = "śīla" <;> simp [hd, hs]

theorem compound_examples :
    ["dharma", "śīla", "varṇa"].map
      (fun s => iniForms (.compound "brāhmaṇa" s) .ordinary) =
    [["brāhmaṇadharmin"], ["brāhmaṇaśīlin"], ["brāhmaṇavarṇin"]] := by
  decide

-- coverage: 5.2.133 | hasta_species | Hastin as a species designation contrasts with ordinary possession of a hand.
theorem hasta_species :
    iniForms (.simple "hasta") .species = ["hastin"] ∧
    iniForms (.simple "hasta") .ordinary = [] := by
  decide

-- coverage: 5.2.134 | varna_student | Simple varṇa needs the brahmacārin reading here, unlike compound-final varṇa.
theorem varna_student :
    iniForms (.simple "varṇa") .student = ["varṇin"] ∧
    iniForms (.simple "varṇa") .ordinary = [] ∧
    iniForms (.compound "brāhmaṇa" "varṇa") .ordinary = ["brāhmaṇavarṇin"] := by
  decide

-- coverage: 5.2.135 | lotus_places | Three puṣkara-ādi bases in the place reading yield pre-retroflexion ini stems.
theorem lotus_places :
    ["puṣkara", "padma", "utpala"].map (fun s => iniForms (.simple s) .place) =
      [["puṣkarin"], ["padmin"], ["utpalin"]] ∧
    iniForms (.simple "puṣkara") .ordinary = [] ∧
    iniForms (.simple "hasta") .place = [] := by
  decide

-- coverage: 5.2.136 | bala_options | Matup and ini both yield stems for bala and utsāha in ordinary possession.
theorem bala_options :
    iniForms (.simple "bala") .ordinary = ["balavat", "balin"] ∧
    iniForms (.simple "utsāha") .ordinary = ["utsāhavat", "utsāhin"] ∧
    iniRoutes (.simple "sukha") .ordinary .elsewhere = [.ini] := by
  decide

theorem matup_domain (b : Base) (l : Locus) :
    .matup ∈ iniRoutes b .ordinary l ↔ b = .simple "bala" ∨ b = .simple "utsāha" := by
  constructor
  · intro h
    unfold iniRoutes at h
    split at h
    · split at h <;> simp at h
    · split at h
      · simp at h
      · split at h
        next hb => simpa [balaSample] using hb
        next => simp at h
  · rintro (rfl | rfl) <;> cases l <;> decide

-- coverage: 5.2.137 | name_endings | Name use licenses ini after -man and -ma in the Kāśikā examples before feminine formation.
theorem name_endings :
    ["prathiman", "dāman", "homa", "soma"].map (fun s => iniForms (.simple s) .name) =
      [["prathimin"], ["dāmin"], ["homin"], ["somin"]] ∧
    iniForms (.simple "soma") .ordinary = [] ∧
    iniForms (.simple "homa") .ordinary = [] ∧
    iniForms (.simple "hasta") .name = [] := by
  decide

/-! ## 5.2.138–139

For the first pair the bare inputs kam and śam are the m-final lexical
items for water and happiness. The seven affixes and the nasal contrasts
follow the Kāśikā at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.2.138.htm .
For the next three bases we follow the project's vali spelling, also in
the Bālamanoramā under Siddhāntakaumudī 1945 at
https://www.premabase.com/siddhanta-kaumudi/p39/index.html .
-/

def seven : List Route := [.ba, .bha, .yus, .ti, .tu, .ta, .yas]

def rareRoutes (s : String) : List Route :=
  if s ∈ ["kam", "śam"] then seven
  else if s ∈ ["tundi", "vali", "vaṭi"] then [.bha]
  else []

def rareForms (s : String) := forms s (rareRoutes s)

-- coverage: 5.2.138 | seven_realizations | All seven suffixes on each of kam and śam with the three distinct nasal contexts.
theorem seven_realizations :
    rareForms "kam" = ["kamba", "kambha", "kaṃyu", "kanti", "kantu", "kanta", "kaṃya"] ∧
    rareForms "śam" = ["śamba", "śambha", "śaṃyu", "śanti", "śantu", "śanta", "śaṃya"] ∧
    (rareForms "kam").Nodup ∧ (rareForms "śam").Nodup := by
  decide

-- coverage: 5.2.139 | bha_alone | Exactly the three i-final items receive bha alone in the combined 5.2.138–139 selector.
theorem bha_alone (s : String) :
    rareRoutes s = [.bha] ↔ s = "tundi" ∨ s = "vali" ∨ s = "vaṭi" := by
  unfold rareRoutes
  split
  next h =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  next =>
    split <;> simp_all

theorem bha_examples :
    ["tundi", "vali", "vaṭi", "tunda"].map rareForms =
      [["tundibha"], ["valibha"], ["vaṭibha"], []] ∧
    .bha ∈ rareRoutes "kam" ∧ rareRoutes "kam" ≠ [.bha] := by
  decide

end Panini.Batch.B108
