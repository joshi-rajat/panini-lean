import Std

/-!
# Taddhita selection across the ṭhak / yat boundary (4.4.60–79)

The pinned text and its anuvṛtti fields are at
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt .
Readings and sample vocabulary follow the Kāśikāvṛtti, ad 4.4.60–79,
https://sa.wikisource.org/wiki/काशिकावृत्तिः/चतुर्थोध्यायः and the per-rule
commentaries at https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.60.htm
through https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.79.htm .
For the three-vowel threshold see https://ashtadhyayi.com/sutraani/4/4/64 .
For the physical senses of yuga and prāsaṅga see the Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.76.htm .

We start from a parsed paraphrase, with a semantically connected first
constituent, and assume that a taddhita derivation has been requested.
The case input belongs to the base in that paraphrase. The choice between
a derivative and a free paraphrase, inflection, accent, it deletion and
stem changes are outside this model. An empty list means no derivation
here. Lexical samples are closed, except for the stated structural tests.
In particular we do not exhaust the chatrādi list, the vārttikas on
ratha-compounds or the yogavibhāga extending 4.4.78 to other directions.
-/

namespace Panini.Batch.B091

/-- Normalized IAST before internal sandhi. In a compound the two fields
are respectively the initial and final constituent. -/
inductive Base where
  | simple (lemma : String)
  | compound (first last : String)
  deriving DecidableEq, Repr

inductive Case where
  | nom | acc | loc | other
  deriving DecidableEq, Repr

inductive Topic where
  | hereafter | evidence | other
  deriving DecidableEq, Repr

/-- Relations in the paraphrase, independently of base and case.
The booleans distinguish such readings as a one-off gift and a fixed grant. -/
inductive Reading where
  | opinion (topic : Topic)
  | conduct (habitual : Bool)
  | lapse (duringStudy : Bool)
  | beneficial
  | gift (fixed : Bool)
  | appointed
  | studies
  | transacts
  | dwells (proximityRequired : Bool)
  | carries (physical : Bool)
  deriving DecidableEq, Repr

def sourceCase : Reading → Case
  | .opinion _ | .conduct _ | .lapse _ | .beneficial | .gift _ => .nom
  | .appointed | .studies | .transacts | .dwells _ => .loc
  | .carries _ => .acc

/-- Preserve marker distinctions, even when two affixes can both yield -ika. -/
inductive Affix where
  | «ṭhak» | «ṇa» | «ṭhac» | «ṭiṭhan» | «aṇ» | «ṭhan» | «ṣṭhal» | yat | «ḍhak» | kha
  deriving DecidableEq, Repr

/-- Luk retains the identity of the affix it suppresses. -/
inductive Outcome where
  | overt (a : Affix)
  | luk (a : Affix)
  deriving DecidableEq, Repr

/-- Local projection of the two governing rules to this batch. The heading
4.4.75 itself licenses no derivative. No upper boundary beyond 79 is inferred. -/
def inherited (n : Nat) : List Outcome :=
  if 60 ≤ n ∧ n < 75 then [.overt .«ṭhak»]
  else if 75 < n ∧ n ≤ 79 then [.overt .yat]
  else []

/-- An optional exception retains the inherited alternative. An obligatory
exception replaces it. The explicit pair in 77 needs no default. -/
inductive Plan where
  | blocked
  | regular (n : Nat)
  | replace (a : Affix)
  | optional (n : Nat) (a : Affix)
  | both (a b : Affix)
  | optionalLuk (a : Affix)
  deriving DecidableEq, Repr

def realize : Plan → List Outcome
  | .blocked => []
  | .regular n => inherited n
  | .replace a => [.overt a]
  | .optional n a => .overt a :: inherited n
  | .both a b => [.overt a, .overt b]
  | .optionalLuk a => [.overt a, .luk a]

/-- Count IAST vowels, treating ai and au as single nuclei. Inputs have
no transliteration separators or cross-word vowel sequences. -/
def nuclei : List Char → Nat
  | [] => 0
  | 'a' :: 'i' :: rest | 'a' :: 'u' :: rest => nuclei rest + 1
  | c :: rest =>
      if c ∈ "aāiīuūṛṝḷḹeo".toList then nuclei rest + 1 else nuclei rest

def snacks : List Base :=
  [.simple "apūpa", .simple "śaṣkulī", .simple "modaka"]

/-- Sample of the gaṇa, including prefixed sthā forms only.
See https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.62.htm . -/
def chatradi : List Base :=
  [.simple "chatra", .simple "śikṣā", .simple "āsthā", .simple "saṃsthā",
   .simple "avasthā", .simple "tapas", .simple "satya"]

def forbiddenPlaces : List Base := [.simple "śmaśāna", .simple "catuṣpatha"]
def forbiddenTimes : List Base := [.simple "caturdaśī", .simple "amāvāsyā"]

def endsIn (s : String) : Base → Bool
  | .compound _ last => decide (last = s)
  | .simple _ => false

/-- In 63–64 assume the first member denotes the count of lapses. Anya
denotes the departure from the prescribed reading. -/
def lapsePlan : Base → Plan
  | .compound first last =>
      if last = "anya" then
        if 3 ≤ nuclei first.toList then .replace .«ṭhac» else .regular 63
      else .blocked
  | .simple _ => .blocked

/-- Follow the two-base reading of 67, leaving aside the additional
analysis with separate māṃsa and odana. -/
def giftPlan (b : Base) : Plan :=
  if b = .simple "śrāṇā" ∨ b = .compound "māṃsa" "odana" then .replace .«ṭiṭhan»
  else if b = .simple "bhakta" then .optional 68 .«aṇ»
  else .regular 66

def equipment : List Base := [.simple "ratha", .simple "yuga", .simple "prāsaṅga"]

def carryPlan (b : Base) : Plan :=
  if b ∈ equipment then .regular 76
  else if b = .simple "dhur" then .both .yat .«ḍhak»
  else if b = .compound "sarva" "dhurā" then .replace .kha
  else if b = .compound "eka" "dhurā" then .optionalLuk .kha
  else .blocked

/-- Selection within a semantic domain. The restrictions on opinions,
study sites and prescribed proximity follow the Kāśikā on 60, 71 and 73. -/
def select (b : Base) : Reading → Plan
  | .opinion t =>
      if ((b = .simple "asti" ∨ b = .simple "nāsti") ∧ t = .hereafter) ∨
          (b = .simple "diṣṭa" ∧ t = .evidence) then .regular 60 else .blocked
  | .conduct true =>
      if b ∈ chatradi then .replace .«ṇa»
      else if b ∈ snacks then .regular 61 else .blocked
  | .lapse true => lapsePlan b
  | .beneficial => if b ∈ snacks then .regular 65 else .blocked
  | .gift true => giftPlan b
  | .appointed => if endsIn "agāra" b then .replace .«ṭhan» else .regular 69
  | .studies =>
      if b ∈ forbiddenPlaces ∨ b ∈ forbiddenTimes then .regular 71 else .blocked
  | .transacts =>
      if endsIn "kaṭhina" b ∨ b = .simple "prastāra" ∨ b = .simple "saṃsthāna"
      then .regular 72 else .blocked
  | .dwells required =>
      if b = .simple "āvasatha" then .replace .«ṣṭhal»
      else if b = .simple "nikaṭa" ∧ required then .regular 73 else .blocked
  | .carries true => carryPlan b
  | .conduct false | .lapse false | .gift false | .carries false => .blocked

def derive (k : Case) (b : Base) (r : Reading) : List Outcome :=
  if k = sourceCase r then realize (select b r) else []

theorem successful_case {k : Case} {b : Base} {r : Reading} {o : Outcome}
    (h : o ∈ derive k b r) : k = sourceCase r := by
  by_cases right : k = sourceCase r
  · exact right
  · simp [derive, right] at h

theorem inherited_bound (n : Nat) : (inherited n).length ≤ 1 := by
  unfold inherited
  split
  · decide
  · split <;> decide

theorem at_most_two (k : Case) (b : Base) (r : Reading) :
    (derive k b r).length ≤ 2 := by
  unfold derive
  split
  · cases select b r with
    | regular n => exact Nat.le_trans (inherited_bound n) (by decide)
    | optional n _ => exact Nat.succ_le_succ (inherited_bound n)
    | _ => simp [realize]
  · decide

-- coverage: 4.4.60 | opinion_domain | The three nominative bases take ṭhak only on the corresponding Kāśikā readings.
theorem opinion_domain (b : Base) (t : Topic) :
    derive .nom b (.opinion t) = [.overt .«ṭhak»] ↔
      ((b = .simple "asti" ∨ b = .simple "nāsti") ∧ t = .hereafter) ∨
      (b = .simple "diṣṭa" ∧ t = .evidence) := by
  simp only [derive, sourceCase, if_true, select]
  split <;> simp_all [realize, inherited]

-- coverage: 4.4.61 | eating_habit | In three eating examples the habitual reading is necessary and sufficient for ṭhak.
theorem eating_habit (b : Base) (h : b ∈ snacks) (regular : Bool) :
    derive .nom b (.conduct regular) = [.overt .«ṭhak»] ↔ regular = true := by
  simp [snacks] at h
  rcases h with rfl | rfl | rfl <;> cases regular <;> decide

-- coverage: 4.4.62 | habitual_exception | For the sampled chatrādi stems, ṇa alone replaces ṭhak under the habit reading.
theorem habitual_exception (b : Base) (h : b ∈ chatradi) :
    derive .nom b (.conduct true) = [.overt .«ṇa»] ∧
    derive .nom b (.conduct false) = [] := by
  simp [derive, sourceCase, select, h, realize]

example : derive .nom (.simple "sthā") (.conduct true) = [] ∧
    derive .nom (.simple "āsthā") (.conduct true) = [.overt .«ṇa»] := by decide

-- coverage: 4.4.63 | short_lapse | In numeral plus anya, a study lapse takes ṭhak exactly below the three-vowel threshold.
theorem short_lapse (first : String) :
    derive .nom (.compound first "anya") (.lapse true) = [.overt .«ṭhak»] ↔
      nuclei first.toList < 3 := by
  simp [derive, sourceCase, select, lapsePlan]
  split <;> simp_all [realize, inherited] <;> omega

-- coverage: 4.4.64 | long_lapse | Three or more nuclei in the first member force ṭhac, only in a study context.
theorem long_lapse (first : String) (study : Bool) :
    derive .nom (.compound first "anya") (.lapse study) = [.overt .«ṭhac»] ↔
      study = true ∧ 3 ≤ nuclei first.toList := by
  cases study
  · simp [derive, sourceCase, select, realize]
  · simp [derive, sourceCase, select, lapsePlan]
    split <;> simp_all [realize, inherited]

example : derive .nom (.compound "eka" "anya") (.lapse true) = [.overt .«ṭhak»] ∧
    derive .nom (.compound "dvādaśa" "anya") (.lapse true) = [.overt .«ṭhac»] ∧
    nuclei "aikya".toList = 2 := by decide

-- coverage: 4.4.65 | beneficial_food | The beneficial eating reading is restricted to the sample foods and agrees in affix with the habitual reading.
theorem beneficial_food (b : Base) :
    (derive .nom b .beneficial = [.overt .«ṭhak»] ↔ b ∈ snacks) ∧
    (b ∈ snacks → derive .nom b .beneficial = derive .nom b (.conduct true)) := by
  have h : derive .nom b .beneficial = [.overt .«ṭhak»] ↔ b ∈ snacks := by
    simp only [derive, sourceCase, if_true, select]
    split <;> simp_all [realize, inherited]
  exact ⟨h, fun hb => (h.mpr hb).trans ((eating_habit b hb true).mpr rfl).symm⟩

-- coverage: 4.4.66 | ordinary_gift | Outside the two special foods and bhakta, a fixed grant is required for ṭhak.
theorem ordinary_gift (b : Base) (fixed : Bool)
    (h₁ : b ≠ .simple "śrāṇā") (h₂ : b ≠ .compound "māṃsa" "odana")
    (h₃ : b ≠ .simple "bhakta") :
    derive .nom b (.gift fixed) = [.overt .«ṭhak»] ↔ fixed = true := by
  cases fixed <;> simp [derive, sourceCase, select, giftPlan, h₁, h₂, h₃, realize, inherited]

-- coverage: 4.4.67 | special_gift | Ṭiṭhan replaces the default exactly for śrāṇā and the māṃsa plus odana compound in fixed grants.
theorem special_gift (b : Base) :
    derive .nom b (.gift true) = [.overt .«ṭiṭhan»] ↔
      b = .simple "śrāṇā" ∨ b = .compound "māṃsa" "odana" := by
  simp only [derive, sourceCase, if_true, select, giftPlan]
  split
  · simp_all [realize]
  · split <;> simp_all [realize, inherited]

-- coverage: 4.4.68 | optional_gift | Only a fixed grant of bhakta has both aṇ and the inherited ṭhak in the gift domain.
theorem optional_gift (b : Base) (fixed : Bool) :
    derive .nom b (.gift fixed) = [.overt .«aṇ», .overt .«ṭhak»] ↔
      fixed = true ∧ b = .simple "bhakta" := by
  cases fixed
  · simp [derive, sourceCase, select, realize]
  · simp only [derive, sourceCase, if_true, select, giftPlan]
    split
    · rename_i h
      rcases h with rfl | rfl <;> decide
    · split <;> simp_all [realize, inherited]

-- coverage: 4.4.69 | ordinary_post | Appointment at a simple location or a non-agāra compound uses locative ṭhak.
theorem ordinary_post (b : Base) (h : endsIn "agāra" b = false) (k : Case) :
    derive k b .appointed = [.overt .«ṭhak»] ↔ k = .loc := by
  cases k <;> simp [derive, sourceCase, select, h, realize, inherited]

-- coverage: 4.4.70 | agara_post | The final constituent alone determines the ṭhan override for locative appointment compounds.
theorem agara_post (first last : String) :
    derive .loc (.compound first last) .appointed = [.overt .«ṭhan»] ↔ last = "agāra" := by
  simp [derive, sourceCase, select, endsIn]
  split <;> simp_all [realize, inherited]

-- coverage: 4.4.71 | prohibited_study | Four Kāśikā examples of prohibited places or times are exactly the study triggers in the sample.
theorem prohibited_study (b : Base) :
    derive .loc b .studies = [.overt .«ṭhak»] ↔
      b ∈ forbiddenPlaces ∨ b ∈ forbiddenTimes := by
  simp only [derive, sourceCase, if_true, select]
  split <;> simp_all [realize, inherited]

example : derive .loc (.simple "srughna") .studies = [] ∧
    derive .loc (.simple "pūrvāhṇa") .studies = [] ∧
    derive .loc (.simple "amāvāsyā") .studies = [.overt .«ṭhak»] := by decide

-- coverage: 4.4.72 | transaction_domain | Locative transactions use ṭhak for kaṭhina compounds and the two simple stems only.
theorem transaction_domain (b : Base) :
    derive .loc b .transacts = [.overt .«ṭhak»] ↔
      endsIn "kaṭhina" b = true ∨ b = .simple "prastāra" ∨ b = .simple "saṃsthāna" := by
  simp only [derive, sourceCase, if_true, select]
  split <;> simp_all [realize, inherited]

-- coverage: 4.4.73 | prescribed_residence | For nikaṭa, ṭhak requires locative case and prescribed proximity.
theorem prescribed_residence (k : Case) (required : Bool) :
    derive k (.simple "nikaṭa") (.dwells required) = [.overt .«ṭhak»] ↔
      k = .loc ∧ required = true := by
  cases k <;> cases required <;> decide

-- coverage: 4.4.74 | avasatha_residence | Residence at āvasatha gives ṣṭhal regardless of the nikaṭa restriction.
theorem avasatha_residence (k : Case) (required : Bool) :
    derive k (.simple "āvasatha") (.dwells required) = [.overt .«ṣṭhal»] ↔
      k = .loc := by
  cases k <;> cases required <;> decide

-- coverage: 4.4.75 | governing_boundary | Within this batch only, the inherited affix changes after the heading, which itself produces no affix.
theorem governing_boundary (n : Nat) (lo : 60 ≤ n) (hi : n ≤ 79) :
    (inherited n = [.overt .«ṭhak»] ↔ n < 75) ∧
    (inherited n = [] ↔ n = 75) ∧
    (inherited n = [.overt .yat] ↔ 75 < n) := by
  unfold inherited
  split
  · simp <;> omega
  · split <;> simp <;> omega

-- coverage: 4.4.76 | carrying_equipment | For ratha, yuga and prāsaṅga, yat alone requires physical carrying and accusative case.
theorem carrying_equipment (b : Base) (hb : b ∈ equipment) (k : Case) (physical : Bool) :
    derive k b (.carries physical) = [.overt .yat] ↔ k = .acc ∧ physical = true := by
  cases k <;> cases physical <;> simp [derive, sourceCase, select, carryPlan, hb, realize, inherited]

-- coverage: 4.4.77 | carrying_dhur | In physical carrying only bare dhur gives both yat and ḍhak.
theorem carrying_dhur (b : Base) :
    derive .acc b (.carries true) = [.overt .yat, .overt .«ḍhak»] ↔ b = .simple "dhur" := by
  simp only [derive, sourceCase, if_true, select, carryPlan]
  split
  · rename_i h
    simp [equipment] at h
    rcases h with rfl | rfl | rfl <;> decide
  · split
    · simp_all [realize]
    · split
      · simp_all [realize]
      · split <;> simp_all [realize]

-- coverage: 4.4.78 | carrying_all | For a two-member dhurā compound only sarva as first member yields obligatory overt kha.
theorem carrying_all (first : String) :
    derive .acc (.compound first "dhurā") (.carries true) = [.overt .kha] ↔
      first = "sarva" := by
  simp [derive, sourceCase, select, carryPlan, equipment]
  split
  · simp_all [realize]
  · split <;> simp_all [realize]

-- coverage: 4.4.79 | carrying_one | Optional luk of kha is confined to eka plus dhurā among physical loads in this fragment.
theorem carrying_one (b : Base) (a : Affix) :
    .luk a ∈ derive .acc b (.carries true) ↔
      b = .compound "eka" "dhurā" ∧ a = .kha := by
  by_cases e : b = .compound "eka" "dhurā"
  · subst b
    cases a <;> decide
  · simp only [derive, sourceCase, if_true, select, carryPlan, e, if_false]
    split
    · simp [realize, inherited]
    · split
      · simp [realize]
      · split <;> simp [realize]

example : derive .acc (.compound "eka" "dhurā") (.carries true) =
    [.overt .kha, .luk .kha] := by decide

end Panini.Batch.B091
