import Std

/-!
# Aṣṭādhyāyī 5.1.56–75, selected taddhita derivations

The Kāśikā ad 5.1.18–22, 27 and 56–76 supplies the examples, case frames,
inheritance and the distinction between lexicalized forms and affix choices.
* https://ashtadhyayi.com/kashika/18?scroll=kashika-51056
* https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/प्रथमः_पादः
* https://sanskritvidya.com/panini/5/1/59 (lexicalized numerals)
* https://sanskritvidya.com/panini/5/1/64 (chedādi list and virāga substitution)
* https://sanskritvidya.com/panini/5/1/66 (inherited yat in the short reading)
* https://sanskritvidya.com/panini/5/1/68 (the two readings of pātra)
* https://sanskritvidya.com/panini/5/1/69 (kaḍaṅkara and long final ā in dakṣiṇā)
* https://sanskritvidya.com/panini/5/1/71 (ordered pairing)

Inputs are already parsed, semantically connected constituents. The case
is the role of the base in the paraphrase. Names and measures describe
the intended referent. The output is a list of permissible operations,
with a small IAST stem renderer for the attested examples. An empty list
only indicates a gap in this fragment. No general compound analysis,
accent, inflection, optional paraphrase, or vārttika extensions are inferred.
-/

namespace Panini.Batch.B098

inductive Sup where
  | nom | acc | other
  deriving DecidableEq, Repr

inductive Register where
  | ordinary | vedic
  deriving DecidableEq, Repr

/-- The first argument denotes a simple lexeme, a lexeme used as a unit
of measure, or a count of tens (daśat) for the special formations. -/
inductive Base where
  | word (s : String)
  | unit (s : String)
  | tens (n : Nat)
  deriving DecidableEq, Repr

inductive Relation where
  | share | price | wage | measure | other
  deriving DecidableEq, Repr

/-- The saṅgha interpretation specifically counts living members. The
varga interpretation is a class as such. Brāhmaṇa is the denotatum. -/
inductive CountUse where
  | name | association | sutra | study | metre | varga
  | brahmana (named : Bool)
  | other
  deriving DecidableEq, Repr

inductive Reading where
  | ofIt (relation : Relation)
  | counting (use : CountUse)
  | deserves (always : Bool)
  | conducts | hasEntered | goes (always : Bool)
  deriving DecidableEq, Repr

def Reading.source : Reading → Sup
  | .ofIt _ | .counting _ => .nom
  | _ => .acc

/-- ṭhak and ṭhañ remain distinguishable even when both give -ika.
The fixed constructor stores a nipātana, including 5.1.60's optional one. -/
inductive Choice where
  | kan | thak | thanj | an | anj | dan | yat | ghan | cha | gha | khanj | skan
  | fixed (stem : String)
  deriving DecidableEq, Repr

/-- Restricted earlier defaults. The last two clauses are for the
non-numerical bases admitted by the lexical filters below. -/
def inherited : Base → List Choice
  | .word "sahasra" => [.an]
  | .word "pañcan" | .word "saptan" | .word "aṣṭan" | .word "daśan" => [.kan]
  | .word _ => [.thak]
  | .unit _ => [.thanj]
  | .tens _ => []

def possess (b : Base) (rel : Relation) : List Choice :=
  match rel, b with
  | .measure, .unit "prastha" | .measure, .unit "kuḍava"
  | .measure, .word "sahasra" => inherited b
  | .other, _ | .measure, _ => []
  | _, .word "pañcan" | _, .word "saptan" | _, .word "sahasra" => inherited b
  | _, _ => []

/-- The order is by number of tens, starting with two. These are
conventional stems. No productive concatenation of daśat is assumed. -/
def decadeStems : List String :=
  ["viṃśati", "triṃśat", "catvāriṃśat", "pañcāśat", "ṣaṣṭi",
   "saptati", "aśīti", "navati", "śata"]

def decade? (n : Nat) : Option String :=
  if 2 ≤ n then decadeStems[n - 2]? else none

/-- Interpret a conventional decade stem by its position in the list. -/
def readDecade (s : String) : Option Nat :=
  if s ∈ decadeStems then some (10 * (decadeStems.idxOf s + 2)) else none

def count (reg : Register) (b : Base) (u : CountUse) : List Choice :=
  match u, b with
  | .metre, .word "pañcan" => [.fixed "paṅkti"]
  | .association, .tens n => (decade? n).toList.map Choice.fixed
  | .varga, .word "pañcan" => .fixed "pañcat" :: inherited b
  | .varga, .word "daśan" => .fixed "daśat" :: inherited b
  | .varga, .word "saptan" => if reg = .vedic then [.anj] else []
  | .brahmana true, .word "triṃśat" | .brahmana true, .word "catvāriṃśat" => [.dan]
  | .name, _ | .association, _ | .sutra, _ | .study, _ =>
    match b with
    | .word "pañcan" | .word "saptan" | .word "aṣṭan" | .word "daśan" => inherited b
    | _ => []
  | _, _ => []

/-- Gaṇa lists follow the Kāśikā text reproduced at Sanskrit Vidya on
5.1.64 and 66. Other recensions of the lists are outside this fragment. -/
def chedadi : List String :=
  ["cheda", "bheda", "droha", "doha", "varta", "karṣa", "saṃprayoga",
   "viprayoga", "preṣaṇa", "saṃpraśna", "viprakarṣa", "virāga"]

def dandadi : List String :=
  ["daṇḍa", "musala", "madhuparka", "kaśā", "argha", "medhā", "megha",
   "yuga", "udaka", "vadha", "guhā", "bhāga", "ibha"]

def otherDeserving (b : Base) (always : Bool) : List Choice :=
  match b with
  | .word "śvetacchatra" | .word "sahasra"
  | .word "yūpa" | .word "garta" => inherited b
  | .word "śiraścheda" => if always then .yat :: inherited b else []
  | .word "pātra" | .unit "pātra" => [.ghan, .yat]
  | .word "kaḍaṅkara" | .word "dakṣiṇā" | .word "sthālībila" => [.cha, .yat]
  | .word "yajña" => [.gha]
  | .word "ṛtvij" => [.khanj]
  | _ => []

/-- Only the Kāśikā's nityam reading is modeled for chedādi. The
Vedic override is tested on two bases outside the special lexical lists.
Intersections between Vedic use and subsequent exceptions are left open. -/
def deserves (reg : Register) (b : Base) (always : Bool) : List Choice :=
  match reg, b with
  | .vedic, .word "yūpa" | .vedic, .word "garta" => [.yat]
  | .vedic, _ => []
  | .ordinary, .word w =>
      if w ∈ chedadi then (if always then inherited b else [])
      else if w ∈ dandadi then [.yat]
      else otherDeserving b always
  | .ordinary, _ => otherDeserving b always

/-- ṭhañ resumes after 5.1.71. A habitual path traveler is left to
5.1.76, outside this batch. -/
def select (sup : Sup) (reg : Register) (b : Base) (r : Reading) : List Choice :=
  if sup = r.source then
    match r with
    | .ofIt rel => possess b rel
    | .counting u => count reg b u
    | .deserves always => deserves reg b always
    | .conducts =>
        if b ∈ [Base.word "pārāyaṇa", .word "turāyaṇa", .word "cāndrāyaṇa"]
        then [.thanj] else []
    | .hasEntered => if b = .word "saṃśaya" then [.thanj] else []
    | .goes always =>
        if b = .word "yojana" then [.thanj]
        else if b = .word "pathin" ∧ always = false then [.skan] else []
  else []

/-- Vṛddhi of the first simple vowel, on precisely the IAST inventory
encountered here. The represented inputs have no initial diphthongs. -/
def strengthen : List Char → List Char
  | [] => []
  | 'a' :: cs | 'ā' :: cs => 'ā' :: cs
  | 'i' :: cs | 'ī' :: cs | 'e' :: cs => 'a' :: 'i' :: cs
  | 'u' :: cs | 'ū' :: cs | 'o' :: cs => 'a' :: 'u' :: cs
  | 'ṛ' :: cs => 'ā' :: 'r' :: cs
  | c :: cs => c :: strengthen cs

def grade (s : String) : String := String.mk (strengthen s.toList)

def trimA (s : String) : String :=
  match s.toList.reverse with
  | 'a' :: cs | 'ā' :: cs => String.mk cs.reverse
  | _ => s

/-- Stem operations are defined for the combinations licensed by select.
In particular ḍaṇ removes final -at here, and the n-final small numerals
lose n before -ka. The śiras alternation is confined to a derived stem. -/
def render (b : Base) (op : Choice) : String :=
  let s := match b with
    | .word "śiraścheda" => "śīrṣaccheda"
    | .word "virāga" => "viraṅga"
    | .word s | .unit s => s
    | .tens _ => "daśat"
  match op with
  | .fixed x => x
  | .kan | .skan => s.dropRight 1 ++ "ka"
  | .thak | .thanj => grade (trimA s) ++ "ika"
  | .an => grade (trimA s) ++ "a"
  | .anj | .dan => grade (s.dropRight 2) ++ "a"
  | .yat => trimA s ++ "ya"
  | .ghan | .gha => trimA s ++ "iya"
  | .cha => trimA s ++ "īya"
  | .khanj => grade s ++ "īna"

def stems (sup : Sup) (reg : Register) (b : Base) (r : Reading) : List String :=
  (select sup reg b r).map (render b)

theorem source_of_derivation {sup : Sup} {reg : Register} {b : Base} {r : Reading}
    {s : String} (h : s ∈ stems sup reg b r) : sup = r.source := by
  by_cases hs : sup = r.source
  · exact hs
  · simp [stems, select, hs] at h

/-! ## The nominative base and the possessor -/

-- coverage: 5.1.56 | five_as_due | The three financial readings of five yield pañcaka only from a nominative base.
theorem five_as_due (sup : Sup) (rel : Relation) :
    stems sup .ordinary (.word "pañcan") (.ofIt rel) = ["pañcaka"] ↔
    sup = .nom ∧ (rel = .share ∨ rel = .price ∨ rel = .wage) := by
  cases sup <;> cases rel <;> decide

-- coverage: 5.1.57 | measures_of_a_possessor | Two capacity units take ṭhañ, while the numeral sahasra retains aṇ in the same sense.
theorem measures_of_a_possessor :
    select .nom .ordinary (.unit "prastha") (.ofIt .measure) = [.thanj] ∧
    stems .nom .ordinary (.unit "prastha") (.ofIt .measure) = ["prāsthika"] ∧
    stems .nom .ordinary (.unit "kuḍava") (.ofIt .measure) = ["kauḍavika"] ∧
    select .nom .ordinary (.word "sahasra") (.ofIt .measure) = [.an] ∧
    stems .nom .ordinary (.word "sahasra") (.ofIt .measure) = ["sāhasra"] ∧
    stems .acc .ordinary (.unit "prastha") (.ofIt .measure) = [] := by decide

-- coverage: 5.1.58 | eight_counting_uses | Aṣṭan produces aṣṭaka in the four modeled numeral contexts, including counting chapters.
theorem eight_counting_uses (u : CountUse) :
    stems .nom .ordinary (.word "aṣṭan") (.counting u) = ["aṣṭaka"] ↔
    u = .name ∨ u = .association ∨ u = .sutra ∨ u = .study := by
  cases u <;> first | decide | rename_i b; cases b <;> decide

theorem decade_domain (n : Nat) :
    (decade? n).isSome = true ↔ 2 ≤ n ∧ n ≤ 10 := by
  by_cases h : 2 ≤ n
  · have hlen : decadeStems.length = 9 := by decide
    rw [decade?, if_pos h, isSome_getElem?, hlen]
    omega
  · simp [decade?, h]

-- coverage: 5.1.59 | association_decades | Lexical decade stems are available exactly for two through ten tens in the collective reading.
theorem association_decades (n : Nat) :
    stems .nom .ordinary (.tens n) (.counting .association) ≠ [] ↔
    2 ≤ n ∧ n ≤ 10 := by
  rw [← decade_domain]
  change (((decade? n).toList.map Choice.fixed).map (render (.tens n)) ≠ []) ↔ _
  cases decade? n <;> simp

/-- Every emitted stem can be read back as the correct cardinality.
The arithmetic conclusion holds even though the spellings are lexical. -/
theorem decade_round_trip {n : Nat} {s : String}
    (h : s ∈ stems .nom .ordinary (.tens n) (.counting .association)) :
    readDecade s = some (10 * n) := by
  change s ∈ ((decade? n).toList.map Choice.fixed).map (render (.tens n)) at h
  have heq : decade? n = some s := by
    cases hx : decade? n with
    | none => simp [hx] at h
    | some x =>
      simp [hx, render] at h
      simp [h]
  have range := (decade_domain n).mp (by simp [heq])
  rw [decade?, if_pos range.1] at heq
  have hm := List.mem_of_getElem? heq
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp heq
  have idx : ∀ i : Fin decadeStems.length,
      decadeStems.idxOf decadeStems[i.val] = i.val := by decide
  rw [readDecade, if_pos hm, idx ⟨n - 2, hlt⟩]
  simp [Nat.sub_add_cancel range.1]

theorem five_and_five_tens :
    stems .nom .ordinary (.word "pañcan") (.counting .metre) = ["paṅkti"] ∧
    stems .nom .ordinary (.tens 5) (.counting .association) = ["pañcāśat"] ∧
    stems .nom .ordinary (.tens 5) (.counting .study) = [] := by decide

-- coverage: 5.1.60 | optional_varga | Five and ten in the class reading each preserve kan alongside a special stem.
theorem optional_varga :
    stems .nom .ordinary (.word "pañcan") (.counting .varga) = ["pañcat", "pañcaka"] ∧
    stems .nom .ordinary (.word "daśan") (.counting .varga) = ["daśat", "daśaka"] ∧
    stems .nom .ordinary (.word "daśan") (.counting .sutra) = ["daśaka"] := by decide

-- coverage: 5.1.61 | vedic_seven | Saptan yields sāpta by añ only for the Vedic class reading among the modeled contexts.
theorem vedic_seven (reg : Register) (u : CountUse) :
    "sāpta" ∈ stems .nom reg (.word "saptan") (.counting u) ↔
    reg = .vedic ∧ u = .varga := by
  cases reg <;> cases u <;> first | decide | rename_i b; cases b <;> decide

-- coverage: 5.1.62 | named_brahmanas | Thirty and forty give the two ḍaṇ stems for named Brāhmaṇa texts independently of speech register.
theorem named_brahmanas (reg : Register) (named : Bool) :
    (stems .nom reg (.word "triṃśat") (.counting (.brahmana named)) = ["traiṃśa"] ∧
     stems .nom reg (.word "catvāriṃśat") (.counting (.brahmana named)) = ["cātvāriṃśa"])
    ↔ named = true := by
  cases reg <;> cases named <;> decide

/-! ## The accusative base in the sense of deserving -/

-- coverage: 5.1.63 | deserves_default | Accusative śvetacchatra takes ṭhak and sahasra takes aṇ in the deserving sense.
theorem deserves_default (sup : Sup) :
    (select sup .ordinary (.word "śvetacchatra") (.deserves false) = [.thak] ∧
     stems sup .ordinary (.word "śvetacchatra") (.deserves false) = ["śvaitacchatrika"] ∧
     stems sup .ordinary (.word "sahasra") (.deserves false) = ["sāhasra"])
    ↔ sup = .acc := by
  cases sup <;> decide

-- coverage: 5.1.64 | cheda_regular | Nityam gates ṭhak for every member of the twelve-entry chedādi list in the ordinary register.
theorem cheda_regular (w : String) (hw : w ∈ chedadi) (always : Bool) :
    select .acc .ordinary (.word w) (.deserves always) =
      (if always then [.thak] else []) := by
  have d : ∀ s ∈ chedadi, inherited (.word s) = [.thak] := by decide
  simp [select, Reading.source, deserves, hw, d w hw]

theorem cheda_examples (always : Bool) :
    stems .acc .ordinary (.word "cheda") (.deserves always) =
        (if always then ["chaidika"] else []) ∧
    stems .acc .ordinary (.word "bheda") (.deserves always) =
        (if always then ["bhaidika"] else []) ∧
    stems .acc .ordinary (.word "virāga") (.deserves always) =
        (if always then ["vairaṅgika"] else []) := by
  cases always <;> decide

-- coverage: 5.1.65 | head_cutting | With nityam the special śīrṣa base gives both yat and the inherited ṭhak stem.
theorem head_cutting :
    select .acc .ordinary (.word "śiraścheda") (.deserves true) = [.yat, .thak] ∧
    stems .acc .ordinary (.word "śiraścheda") (.deserves true) =
      ["śīrṣacchedya", "śairṣacchedika"] ∧
    stems .acc .ordinary (.word "śiraścheda") (.deserves false) = [] := by decide

-- coverage: 5.1.66 | danda_exception | Every member of the thirteen-entry daṇḍādi list replaces ṭhak by yat without a nityam condition.
theorem danda_exception (w : String) (hw : w ∈ dandadi) (always : Bool) :
    inherited (.word w) = [.thak] ∧
    select .acc .ordinary (.word w) (.deserves always) = [.yat] := by
  have check : ∀ s ∈ dandadi, s ∉ chedadi ∧ inherited (.word s) = [.thak] := by decide
  obtain ⟨hne, d⟩ := check w hw
  exact ⟨d, by simp [select, Reading.source, deserves, hne, hw]⟩

theorem danda_examples (always : Bool) :
    select .acc .ordinary (.word "daṇḍa") (.deserves always) = [.yat] ∧
    stems .acc .ordinary (.word "daṇḍa") (.deserves always) = ["daṇḍya"] ∧
    stems .acc .ordinary (.word "musala") (.deserves always) = ["musalya"] ∧
    stems .acc .ordinary (.word "vadha") (.deserves always) = ["vadhya"] := by
  cases always <;> decide

-- coverage: 5.1.67 | vedic_deserving | In the Vedic register yat overrides the ordinary affix for yūpa and garta.
theorem vedic_deserving (reg : Register) :
    select .acc reg (.word "yūpa") (.deserves false) =
        (if reg = .vedic then [.yat] else [.thak]) ∧
    (stems .acc reg (.word "yūpa") (.deserves false) = ["yūpya"] ↔ reg = .vedic) ∧
    (stems .acc reg (.word "garta") (.deserves false) = ["gartya"] ↔ reg = .vedic) := by
  cases reg <;> decide

-- coverage: 5.1.68 | patra_override | Ghan and yat override distinct defaults for pātra as a vessel and as a measure.
theorem patra_override :
    inherited (.word "pātra") = [.thak] ∧ inherited (.unit "pātra") = [.thanj] ∧
    select .acc .ordinary (.word "pātra") (.deserves false) = [.ghan, .yat] ∧
    select .acc .ordinary (.unit "pātra") (.deserves false) = [.ghan, .yat] ∧
    stems .acc .ordinary (.word "pātra") (.deserves false) = ["pātriya", "pātrya"] ∧
    stems .acc .ordinary (.unit "pātra") (.deserves false) = ["pātriya", "pātrya"] := by
  decide

-- coverage: 5.1.69 | shared_alternatives | Kaḍaṅkara and dakṣiṇā each take both cha and yat with their corresponding stem operations.
theorem shared_alternatives :
    stems .acc .ordinary (.word "kaḍaṅkara") (.deserves false) =
      ["kaḍaṅkarīya", "kaḍaṅkarya"] ∧
    stems .acc .ordinary (.word "dakṣiṇā") (.deserves false) =
      ["dakṣiṇīya", "dakṣiṇya"] ∧
    stems .acc .ordinary (.word "dakṣiṇa") (.deserves false) = [] := by decide

-- coverage: 5.1.70 | pot_opening | Sthālībila inherits the same pair of affixes as dakṣiṇā and produces two stems.
theorem pot_opening (always : Bool) :
    select .acc .ordinary (.word "sthālībila") (.deserves always) =
      select .acc .ordinary (.word "dakṣiṇā") (.deserves always) ∧
    stems .acc .ordinary (.word "sthālībila") (.deserves always) =
      ["sthālībilīya", "sthālībilya"] := by
  cases always <;> decide

-- coverage: 5.1.71 | ordered_pair | Yajña takes gha alone and ṛtvij takes khañ alone with initial vṛddhi.
theorem ordered_pair :
    select .acc .ordinary (.word "yajña") (.deserves false) = [.gha] ∧
    select .acc .ordinary (.word "ṛtvij") (.deserves false) = [.khanj] ∧
    stems .acc .ordinary (.word "yajña") (.deserves false) = ["yajñiya"] ∧
    stems .acc .ordinary (.word "ṛtvij") (.deserves false) = ["ārtvijīna"] := by decide

/-! ## Accusative retained beyond the ārhīya limits

These characterizations quantify over arbitrary input strings, measure
readings and counts. The travel clauses separate two senses with the same
governing verb, and exclude habitual path travel from this fragment.
-/

-- coverage: 5.1.72 | conducts_iff | Ṭhañ in the conducts frame requires the accusative and one of the three named undertakings.
theorem conducts_iff (sup : Sup) (reg : Register) (b : Base) :
    select sup reg b .conducts = [.thanj] ↔
    sup = .acc ∧ (b = .word "pārāyaṇa" ∨ b = .word "turāyaṇa" ∨ b = .word "cāndrāyaṇa") := by
  simp only [select, Reading.source]
  split
  · split <;> simp_all
  · simp_all

-- coverage: 5.1.73 | entered_iff | In the āpanna frame only an accusative saṃśaya selects ṭhañ.
theorem entered_iff (sup : Sup) (reg : Register) (b : Base) :
    select sup reg b .hasEntered = [.thanj] ↔ sup = .acc ∧ b = .word "saṃśaya" := by
  simp only [select, Reading.source]
  split
  · split <;> simp_all
  · simp_all

-- coverage: 5.1.74 | distance_iff | The modeled ṭhañ travel derivation requires yojana and the accusative.
theorem distance_iff (sup : Sup) (reg : Register) (b : Base) (always : Bool) :
    select sup reg b (.goes always) = [.thanj] ↔ sup = .acc ∧ b = .word "yojana" := by
  simp only [select, Reading.source]
  split
  · split
    · simp_all
    · split <;> simp_all
  · simp_all

-- coverage: 5.1.75 | path_iff | Nonhabitual travel with accusative pathin selects ṣkan in place of ṭhañ.
theorem path_iff (sup : Sup) (reg : Register) (b : Base) (always : Bool) :
    select sup reg b (.goes always) = [.skan] ↔
    sup = .acc ∧ b = .word "pathin" ∧ always = false := by
  simp only [select, Reading.source]
  split
  · split
    · subst b
      simp
    · split <;> simp_all
  · simp_all

theorem returned_thanj_stems :
    stems .acc .ordinary (.word "pārāyaṇa") .conducts = ["pārāyaṇika"] ∧
    stems .acc .ordinary (.word "turāyaṇa") .conducts = ["taurāyaṇika"] ∧
    stems .acc .ordinary (.word "cāndrāyaṇa") .conducts = ["cāndrāyaṇika"] ∧
    stems .acc .ordinary (.word "saṃśaya") .hasEntered = ["sāṃśayika"] := by decide

theorem travel_stems :
    stems .acc .ordinary (.word "yojana") (.goes false) = ["yaujanika"] ∧
    stems .acc .ordinary (.word "pathin") (.goes false) = ["pathika"] ∧
    stems .acc .ordinary (.word "pathin") (.goes true) = [] := by decide

end Panini.Batch.B098
