import Panini.Batch.B064
import Panini.Batch.B065
import Panini.Batch.B082
import Panini.Batch.B132
import Panini.Batch.B134
import Panini.Derivation.StudyForms
import Panini.Grammar.Paradigm

/-!
# What does the derivative tell us about its source?

A 4.3.66–77, with a comparison to 4.2.59–60, 4.3.53 and 4.3.78.
The input is a connected paraphrase. In the two title uses, the genitive
indicates a subject of exposition and the locative something occurring
in it. Contrast the accusative object of study, or an ablative source
of arrival. The cases below belong to the paraphrase even when we
inflect the resulting adjective as a nominative.

Only the listed bases, meanings and simple study objects are in scope.
We assume an ordinary unblocked derivative has been requested. A verse
is the non-chapter control for sage titles in B083. The use as a name
of a subject is a semantic input, independently of the sounds. Accents
are used to select affixes, but the visible spellings omit accent. The
feminine examples are limited to those specified below.

Kāśikā and Nyāsa, with the accompanying teaching examples
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.69.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.73.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.74.htm
* https://sanskritvidya.com/panini/4/3/74 (sraughna in the Siddhāntakaumudī)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.75.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.76.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.41.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.60.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.53.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.223.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.51.htm
-/

namespace Panini.Derivation.TextTopics

open Batch Grammar
open B083 (Reading CaseRole Use TextUnit Affix SourceRole)

/-- Extension of the study examples' SLP1 display to these words. -/
def display (xs : List Char) : String :=
  String.join (xs.map fun c => match c with
    | 'f' => "ṛ" | 'G' => "gh" | 'C' => "ch" | 'W' => "ṭh" | 'Y' => "ñ"
    | 'J' => "jh" | 'K' => "kh"
    | x => StudyForms.display [x])

inductive Lesson where
  | vajapeya | chandas | grammar
  deriving Repr, DecidableEq

inductive Topic where
  | lesson (b : Lesson)
  | sup | ting | satvaNatva | samhita
  | rajasuya | pakayajna | navayajna
  | vasistha | visvamitra | paurodasa | purodasa
  | isti | pasu | caturhotr | rc | naman | rgayana | siksa
  deriving Repr, DecidableEq

def spelling : Topic → String
  | .lesson .vajapeya => "vAjapeya" | .lesson .chandas => "Candas"
  | .lesson .grammar => "vyAkaraRa"
  | .sup => "sup" | .ting => "tiN" | .satvaNatva => "zatvaRatva" | .samhita => "saMhitA"
  | .rajasuya => "rAjasUya" | .pakayajna => "pAkayajYa" | .navayajna => "navayajYa"
  | .vasistha => "vasizWa" | .visvamitra => "viSvAmitra"
  | .paurodasa => "pOroqASa" | .purodasa => "puroqASa"
  | .isti => "izwi" | .pasu => "paSu" | .caturhotr => "caturhotf"
  | .rc => "fc" | .naman => "nAman" | .rgayana => "fgayana" | .siksa => "SikzA"

def name (t : Topic) : String := display (spelling t).toList

/-- The two monosyllables and saṃhitā are initially accented. For
ṣatva + ṇatva use the regular dvandva accent. The competing earlier
rules for the two offering names follow Nyāsa on 4.3.70. For the
non-final accent of puroḍāśa the position is representative. Only
the distinction between medial and final will matter. Other titles
are settled by B083 before the general calculation is queried. -/
def accent : Topic → Option B134.Accent
  | .satvaNatva => some (B134.assign {kind := .other} "ṣatva" "ṇatva" none)
  | .sup | .ting | .samhita => some (B134.acute 1)
  | .paurodasa => some (B134.acute 4)
  | .purodasa => some (B134.acute 2)
  | _ => none

def tier (pos : Nat) (i : Nat) : List Char → List B082.Sound
  | [] => []
  | x :: xs =>
    if B132.isVowel x then .vowel (i == pos) :: tier pos (i + 1) xs
    else .consonant :: tier pos i xs

theorem vowel_count (pos i : Nat) (xs : List Char) :
    (B082.vowelAccents (tier pos i xs)).length = (xs.filter B132.isVowel).length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    unfold B082.vowelAccents at ih ⊢
    cases h : B132.isVowel x <;> simp [tier, h, ih]

def case82 : CaseRole → B082.Case
  | .locative => .loc | .genitive => .gen | _ => .other

def sense82 : Reading → B082.Relation
  | .commentary => .commentary | .occurringIn => .present .other

def lift82 : B082.Affix → Option Affix
  | .«aṇ» => some .«aṇ» | .«ṭhañ» => some .«ṭhañ» | _ => none

def background (c : CaseRole) (r : Reading) (t : Topic) : List Affix :=
  match accent t with
  | some a =>
    let base := B082.Base.topic (tier a.pos 1 (spelling t).toList)
    (B082.select base (case82 c) (sense82 r)).filterMap lift82
  | none => []

/-- Test lexical priority before the source-case guard. Thus supplying
a wrong case can never reactivate the earlier rule. -/
def choose (c : CaseRole) (r : Reading) (use : Use) (t : Topic) (u : TextUnit) : List Affix :=
  if B083.textChoices (name t) u = [] then
    if use = .nameOfText then background c r t else []
  else B083.onText c r use (name t) u

def options (t : Topic) (u : TextUnit) :=
  choose .genitive .commentary .nameOfText t u

private theorem earlier (c : CaseRole) (r : Reading) (t : Topic) :
    background c r t =
    if c = r.required then background .genitive .commentary t else [] := by
  unfold background
  cases h : accent t <;> cases c <;> cases r <;> rfl

-- coverage: 4.3.66 | case_gate | Genitive exposition and locative occurrence inherit exactly the same options. A literal object and all mismatched cases fail.
-- connects: Panini.Batch.B082 | Panini.Batch.B083 | case_gate | Priority between the general accented titles and lexical exceptions respects both inherited case frames.
theorem case_gate (c : CaseRole) (r : Reading) (use : Use) (t : Topic) (u : TextUnit) :
    choose c r use t u = if use = .nameOfText ∧ c = r.required then options t u else [] := by
  unfold options choose
  rw [earlier c r]
  split <;> cases use <;> simp [B083.onText, B083.governed, B083.Reading.required]

-- coverage: 6.1.223 | before_exceptions | Ordinary compound-final udātta on ṣatvaṇatva supplies a qualifying long subject.
-- coverage: 4.3.67 | before_exceptions | Contrast the polysyllabic oxytone, one-vowel sup and tiṅ, and initially accented saṃhitā.
-- connects: Panini.Batch.B134 | Panini.Batch.B082 | before_exceptions | The computed accent on the fourth vowel of the dvandva feeds the ṭhañ test in either reading.
theorem before_exceptions (r : Reading) :
    background r.required r .satvaNatva = [.«ṭhañ»] ∧
    background r.required r .sup = [.«aṇ»] ∧ background r.required r .ting = [.«aṇ»] ∧
    background r.required r .samhita = [.«aṇ»] ∧
    background r.required r .paurodasa = [.«ṭhañ»] ∧
    background r.required r .purodasa = [.«aṇ»] := by
  cases r <;> decide

/-! Arrivals and study share a surface generator with the title readings.
We restrict persons to three non-ṛ terms and two ṛ-final controls, so
the further specific rule for pitṛ does not enter. -/
inductive Origin where
  | srughna | toll | mine | sundika | well | teacher | grandfather | uncle | hotr | mother
  deriving Repr, DecidableEq

def Origin.source : Origin → B083.Source
  | .srughna => .place .srughna | .toll => .place .sulkasala | .mine => .place .akara
  | .sundika => .place .sundika | .well => .place .udapana
  | .teacher => .person .upadhyaya | .grandfather => .person .pitamaha
  | .uncle => .person .matula | .hotr => .person .hotr | .mother => .person .matr

def Origin.base : Origin → String
  | .srughna => "sruGna" | .toll => "SulkaSAlA" | .mine => "Akara"
  | .sundika => "SuRqika" | .well => "udapAna" | .teacher => "upADyAya"
  | .grandfather => "pitAmaha" | .uncle => "mAtula" | .hotr => "hotf" | .mother => "mAtf"

inductive Request where
  | text (t : Topic) (r : Reading) (u : TextUnit) (use : Use)
  | learner (b : Lesson) (recites understands : Bool)
  | located
  | origin (o : Origin) (role : SourceRole)
  deriving Repr, DecidableEq

def Request.base : Request → String
  | .text t _ _ _ => spelling t
  | .learner b _ _ => spelling (.lesson b)
  | .located => Origin.srughna.base
  | .origin o _ => o.base

def Request.required : Request → CaseRole
  | .text _ r _ _ => r.required
  | .learner .. => .accusative
  | .located => .locative
  | .origin .. => .ablative

def Request.eligible : Request → Bool
  | .text _ _ _ use => use == .nameOfText
  | .learner _ x y => x || y
  | .located => true
  | .origin _ role => role == .principal

def lift75 : B075.Analysis → Option Affix
  | .overt .aR => some .«aṇ»
  | .overt .Wak => some .«ṭhak»
  | _ => none

def selected (c : CaseRole) : Request → List Affix
  | .text t r u use => choose c r use t u
  | .learner b x y =>
    let v : B075.Vibhakti := if c = .accusative then .acc else .other
    ((B075.study (.simple (name (.lesson b))) v x y).bind lift75).toList
  | .located =>
    let place := B082.Base.nominal (display Origin.srughna.base.toList) false
    (B082.select place (case82 c) (.present .other)).filterMap lift82
  | .origin o role => B083.fromSource c role o.source

theorem productive (t : Topic) (u : TextUnit) : options t u ≠ [] := by
  cases t <;> try (cases u <;> decide)
  rename_i b
  cases b <;> cases u <;> decide

-- connects: Panini.Batch.B075 | Panini.Batch.B083 | selected_iff | The three study objects require the accusative and a study act, while the text and arrival senses have separate case and semantic tests.
theorem selected_iff (c : CaseRole) (q : Request) :
    selected c q ≠ [] ↔ c = q.required ∧ q.eligible = true := by
  cases q with
  | text t r u use =>
    rw [selected, case_gate]
    by_cases h : use = .nameOfText ∧ c = r.required <;>
      simp [h, Request.required, Request.eligible, productive, and_comm]
  | origin o role =>
    rw [selected, B083.principal_source]
    simp [Request.required, Request.eligible]
  | learner b x y => cases b <;> cases x <;> cases y <;> cases c <;> decide
  | located => cases c <;> decide

def marker : Affix → B170.Marker
  | .«aṇ» => .nit
  | .«ṭhañ» | .«vuñ» => .nyit
  | .«ṭhak» => .kit
  | _ => .plain

/-- Affix expansion on the original base. The range of selected
options below is confined to these six technical affixes. -/
def exponent (base : String) : Affix → List Char
  | .«aṇ» => ['a']
  | .«ṭhak» | .«ṭhañ» | .«ṣṭhan» => B173.thaSuffix base "" ['W', 'a']
  | .yat => ['y', 'a']
  | .«vuñ» => B159.glideAffix true ['v', 'u']
  | _ => []

/-- Only vyākaraṇa has the internal y boundary in this inventory.
The k substitution after u or ṛ starts with a consonant and does
not induce bha operations. -/
def spell (base : String) (a : Affix) : String :=
  let x := B170.strengthen (.taddhita (marker a) (base == "vyAkaraRa")) base.toList
  let tail := exponent base a
  let front := match tail.head? with
    | some 'a' | some 'i' | some 'y' =>
      B158.aiEdit (.tad .other) (B158.nEdit (.tad .other) x)
    | _ => x
  display (front ++ tail)

abbrev Form := Affix × String

def derive (c : CaseRole) (q : Request) : List Form :=
  (selected c q).map fun a => (a, spell q.base a)

theorem derive_iff (c : CaseRole) (q : Request) (a : Affix) (s : String) :
    (a, s) ∈ derive c q ↔ a ∈ selected c q ∧ spell q.base a = s := by
  simp [derive, and_left_comm, and_assoc]

theorem output_iff (c : CaseRole) (q : Request) :
    derive c q ≠ [] ↔ c = q.required ∧ q.eligible = true := by
  simp [derive, selected_iff]

def titles (t : Topic) (u : TextUnit := .chapter) : List Form :=
  derive .genitive (.text t .commentary u .nameOfText)

theorem titles_eq (t : Topic) (r : Reading) (u : TextUnit) :
    derive r.required (.text t r u .nameOfText) = titles t u := by
  unfold titles derive
  rw [selected, case_gate]
  simp [Request.base, selected, options]

-- coverage: 4.3.66 | general_titles | The one-vowel names of the two ending systems yield saupa and taiṅa under both readings.
-- coverage: 4.3.67 | general_titles | Compound-final udātta feeds ṭhañ in ṣātvaṇatvika and saṃhitā retains aṇ.
-- connects: Panini.Batch.B082 | Panini.Batch.B170 | general_titles | The vowel-tier calculation selects the marker that conditions strengthening.
theorem general_titles :
    titles .sup = [(.«aṇ», "saupa")] ∧ titles .ting = [(.«aṇ», "taiṅa")] ∧
    titles .satvaNatva = [(.«ṭhañ», "ṣātvaṇatvika")] ∧
    titles .samhita = [(.«aṇ», "sāṃhita")] := by decide

-- coverage: 4.3.68 | rites | Two kratu and two yajña titles all take ṭhañ, with vṛddhi visible on navayajña.
theorem rites :
    titles (.lesson .vajapeya) = [(.«ṭhañ», "vājapeyika")] ∧
    titles .rajasuya = [(.«ṭhañ», "rājasūyika")] ∧
    titles .pakayajna = [(.«ṭhañ», "pākayajñika")] ∧
    titles .navayajna = [(.«ṭhañ», "nāvayajñika")] := by decide

/-- The ṅīp and ṅīṣ branches are deliberately kept distinct through
selection. Only aṇ in the verse examples and ṣṭhan in the offerings
are considered here. -/
def feminine (f : Form) : List B065.Form :=
  let front := f.2.dropRight 1
  match f.1 with
  | .«aṇ» =>
    let route := B064.aChoice false .general .ordinary {stem := f.2, suffixName := "aṇ"}
    if route = .ngip then [B065.nip front] else []
  | .«ṣṭhan» => B065.markedOrGaura front (some 'ṣ')
  | _ => []

-- coverage: 4.3.69 | chapter_or_verse | The chapter gets ṭhañ while the verse has aṇ followed by feminine ṅīp.
-- connects: Panini.Batch.B083 | Panini.Batch.B064 | chapter_or_verse | The non-chapter path alone retains the aṇ required by this feminine branch.
theorem chapter_or_verse (t : Topic) (h : t = .vasistha ∨ t = .visvamitra) :
    let front := if t = .vasistha then "vāsiṣṭh" else "vaiśvāmitr"
    titles t .chapter = [(.«ṭhañ», front ++ "ika")] ∧
    titles t .verse = [(.«aṇ», front ++ "a")] ∧
    B065.stems ((titles t .verse).flatMap feminine) = [front ++ "ī"] := by
  rcases h with rfl | rfl <;> decide +kernel

-- coverage: 4.3.70 | offerings | Ṣṭhan replaces the background ṭhañ or aṇ, retaining pau and pu respectively before ika.
-- coverage: 4.1.41 | offerings | The preserved ṣ marker of each offering derivative supplies ṅīṣ for the feminine form.
-- connects: Panini.Batch.B083 | Panini.Batch.B065 | offerings | The selected ṣṭhan reaches the marker test even after ik has replaced its ṭh.
theorem offerings (t : Topic) (h : t = .paurodasa ∨ t = .purodasa) (u : TextUnit) :
    let front := if t = .paurodasa then "pauroḍāśik" else "puroḍāśik"
    titles t u = [(.«ṣṭhan», front ++ "a")] ∧
    (titles t u).flatMap feminine = [B065.nis front] ∧
    B065.stems ((titles t u).flatMap feminine) = [front ++ "ī"] ∧
    B065.markedOrGaura front none = [] := by
  rcases h with rfl | rfl <;> cases u <;> decide +kernel

-- coverage: 4.3.71 | short_title_exceptions | Chandas admits ungraded chandasya and strengthened chāndasa in place of disyllabic ṭhak.
-- coverage: 4.3.73 | short_title_exceptions | Śikṣā is also disyllabic but the ṛgayanādi exception supplies aṇ alone.
-- connects: Panini.Batch.B083 | Panini.Batch.B170 | short_title_exceptions | Distinguish surviving initial a in the yat branch from initial ā in the aṇ branch at the same stem.
theorem short_title_exceptions :
    B083.ordinaryThak (name (.lesson .chandas)) ∧ B083.ordinaryThak (name .siksa) ∧
    titles (.lesson .chandas) = [(.yat, "chandasya"), (.«aṇ», "chāndasa")] ∧
    titles .siksa = [(.«aṇ», "śaikṣa")] ∧ titles .rgayana = [(.«aṇ», "ārgayana")] ∧
    titles (.lesson .grammar) = [(.«aṇ», "vaiyākaraṇa")] := by decide

-- coverage: 4.3.72 | ordinary_titles | Ṭhak for two disyllables, final ṛ in caturhotṛ, and the listed ṛc and nāman.
-- coverage: 7.3.51 | ordinary_titles | Paśu and caturhotṛ get k alone where iṣṭi and ṛc have ik.
-- connects: Panini.Batch.B173 | Panini.Batch.B158 | ordinary_titles | The original boundary controls the k allomorph. Ika triggers vowel loss in iṣṭi and ṭi loss in nāman.
theorem ordinary_titles :
    titles .isti = [(.«ṭhak», "aiṣṭika")] ∧ titles .pasu = [(.«ṭhak», "pāśuka")] ∧
    titles .caturhotr = [(.«ṭhak», "cāturhotṛka")] ∧
    titles .rc = [(.«ṭhak», "ārcika")] ∧ titles .naman = [(.«ṭhak», "nāmika")] := by decide

def arrival (o : Origin) : List Form :=
  derive .ablative (.origin o .principal)

-- coverage: 4.3.74 | two_places | Locative presence and the principal ablative of Srughna both produce sraughna. Incidental source status blocks the latter reading.
-- coverage: 4.3.53 | two_places | Srughna as a location takes aṇ, matching the arrival formation.
-- connects: Panini.Batch.B082 | Panini.Batch.B083 | two_places | The two distinct case frames produce the same derivative under a shared spelling.
theorem two_places (c : CaseRole) :
    derive c .located = (if c = .locative then [(.«aṇ», "sraughna")] else []) ∧
    derive c (.origin .srughna .principal) =
      (if c = .ablative then [(.«aṇ», "sraughna")] else []) ∧
    derive c (.origin .srughna .incidental) = [] := by cases c <;> decide

-- coverage: 4.3.75 | receipts | The toll house and mine receive ṭhak under the revenue reading.
-- coverage: 4.3.76 | receipts | Śuṇḍika and udapāna override the revenue rule and take aṇ. The visible ik in śauṇḍika is already present in the source.
theorem receipts :
    arrival .toll = [(.«ṭhak», "śaulkaśālika")] ∧ arrival .mine = [(.«ṭhak», "ākarika")] ∧
    arrival .sundika = [(.«aṇ», "śauṇḍika")] ∧ arrival .well = [(.«aṇ», "audapāna")] := by decide

-- coverage: 4.3.77 | relations | Vuñ gives aka after three non-ṛ terms of teaching and kinship.
-- coverage: 4.3.78 | relations | Hotṛ and mātṛ instead take ṭhañ, realized as ka after vocalic ṛ.
-- connects: Panini.Batch.B159 | Panini.Batch.B173 | relations | Contrast expansion of vu with the short allomorph of ṭh in the same arrival construction.
theorem relations :
    arrival .teacher = [(.«vuñ», "aupādhyāyaka")] ∧
    arrival .grandfather = [(.«vuñ», "paitāmahaka")] ∧
    arrival .uncle = [(.«vuñ», "mātulaka")] ∧ arrival .hotr = [(.«ṭhañ», "hautṛka")] ∧
    arrival .mother = [(.«ṭhañ», "mātṛka")] := by decide

/-! Inversion for a specified masculine a-stem cell. Source case,
output case and suffix identity are distinct pieces of evidence.
A text-related masculine reading can modify a grantha or adhyāya.
A study reading denotes the student or knower. -/

open B063 (Case Count)

def inflect (s : String) (c : Case) (n : Count) :=
  Paradigm.forms (s.dropRight 1) .masc c n

def words (q : Request) (c : Case) (n : Count) : List String :=
  (derive q.required q).flatMap fun f => inflect f.2 c n

def recover (pool : List Request) (c : Case) (n : Count) (w : String) :
    List (Request × Affix) :=
  pool.flatMap fun q =>
    ((derive q.required q).filter fun f => decide (w ∈ inflect f.2 c n)).map fun f => (q, f.1)

theorem recover_iff (qs : List Request) (q : Request) (c : Case) (n : Count)
    (w : String) (a : Affix) :
    (q, a) ∈ recover qs c n w ↔ q ∈ qs ∧
      a ∈ selected q.required q ∧ w ∈ inflect (spell q.base a) c n := by
  simp [recover, derive, List.mem_flatMap, List.mem_map, and_assoc]
  constructor
  · rintro ⟨_, hq, _, _, ⟨_, ha, rfl, rfl⟩, hw, rfl, rfl⟩
    exact ⟨hq, ha, hw⟩
  · rintro ⟨hq, ha, hw⟩
    exact ⟨q, hq, a, spell q.base a, ⟨a, ha, rfl, rfl⟩, hw, rfl, rfl⟩

theorem read_iff (qs : List Request) (q : Request) (c : Case) (n : Count) (w : String) :
    (∃ a, (q, a) ∈ recover qs c n w) ↔ q ∈ qs ∧ w ∈ words q c n := by
  simp only [recover_iff, words, derive, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, hq, ha, hw⟩
    exact ⟨hq, (a, spell q.base a), ⟨a, ha, rfl⟩, hw⟩
  · rintro ⟨hq, _, ⟨a, ha, rfl⟩, hw⟩
    exact ⟨a, hq, ha, hw⟩

def exposition (b : Lesson) (r : Reading) : Request :=
  .text (.lesson b) r .chapter .nameOfText

def student (b : Lesson) : Request := .learner b true false

def pool (b : Lesson) : List Request :=
  [exposition b .commentary, exposition b .occurringIn, student b]

def common : Lesson → String
  | .vajapeya => "vājapeyika" | .chandas => "chāndasa" | .grammar => "vaiyākaraṇa"

def studySuffix : Lesson → Affix
  | .vajapeya => .«ṭhak» | _ => .«aṇ»

def topicSuffix : Lesson → Affix
  | .vajapeya => .«ṭhañ» | _ => .«aṇ»

-- coverage: 4.2.59 | common_stem | The accusative of a subject of study has a derivative shared by both topic readings in the three examples.
-- coverage: 4.2.60 | common_stem | Vājapeya has ṭhak for the learner and ṭhañ for the commentary but both give vājapeyika.
-- coverage: 7.3.3 | common_stem | The y boundary of vyākaraṇa supplies ai before y in the independent derivations.
-- connects: Panini.Batch.B075 | Panini.Batch.B083 | common_stem | The same typed lesson indexes the study affix and both textual readings. Only Vājapeya changes the marker.
theorem common_stem (b : Lesson) (r : Reading) :
    derive .accusative (student b) = [(studySuffix b, common b)] ∧
    (topicSuffix b, common b) ∈ derive r.required (exposition b r) ∧
    (studySuffix b = topicSuffix b ↔ b ≠ .vajapeya) := by
  cases b <;> cases r <;> decide

-- connects: Panini.Derivation.StudyForms | Panini.Grammar.Paradigm | study_check | Reproduces the earlier agent nominatives in every number for the two shared SLP1 spellings.
theorem study_check (b : Lesson) (h : b ≠ .chandas) (n : Count) :
    words (student b) .nom n =
      StudyForms.forms (.work (spelling (.lesson b))) .acc false true n := by
  cases b <;> first | contradiction | rfl

/-- Every inflection of the common adjective is at least three ways
ambiguous in this pool, including both ablative singular variants. -/
-- connects: Panini.Batch.B075 | Panini.Grammar.Paradigm | ambiguous | Even a specified output case and number leave the three source cases recoverable as distinct histories.
theorem ambiguous (b : Lesson) (c : Case) (n : Count) (w : String)
    (hw : w ∈ inflect (common b) c n) :
    (student b, studySuffix b) ∈ recover (pool b) c n w ∧
    ∀ r : Reading, (exposition b r, topicSuffix b) ∈ recover (pool b) c n w := by
  have lift (q : Request) (a : Affix) (hq : q ∈ pool b)
      (hs : (a, common b) ∈ derive q.required q) : (q, a) ∈ recover (pool b) c n w := by
    obtain ⟨ha, he⟩ := (derive_iff ..).mp hs
    exact (recover_iff ..).mpr ⟨hq, ha, he.symm ▸ hw⟩
  constructor
  · apply lift _ _ (by simp [pool])
    change (_, _) ∈ derive .accusative (student b)
    rw [(common_stem b .commentary).1]
    exact List.mem_singleton_self _
  · intro r
    exact lift _ _ (by cases r <;> simp [pool]) (common_stem b r).2.1

theorem witnesses :
    recover (pool .vajapeya) .nom .sg "vājapeyikaḥ" =
      [(exposition .vajapeya .commentary, .«ṭhañ»),
       (exposition .vajapeya .occurringIn, .«ṭhañ»), (student .vajapeya, .«ṭhak»)] ∧
    recover (pool .chandas) .nom .sg "chandasyaḥ" =
      [(exposition .chandas .commentary, .yat), (exposition .chandas .occurringIn, .yat)] ∧
    recover (pool .chandas) .nom .sg "chāndasikaḥ" = [] ∧
    recover [.located, .origin .srughna .incidental, .origin .srughna .principal]
      .nom .sg "sraughnaḥ" = [(.located, .«aṇ»), (.origin .srughna .principal, .«aṇ»)] := by
  decide +kernel

/-- Certify that no branch of the generator can fall through to the
empty exponent used outside this inventory. -/
theorem overt (c : CaseRole) (q : Request) :
    ∀ a ∈ selected c q, exponent q.base a ≠ [] := by
  have gate : (∀ a ∈ selected q.required q, exponent q.base a ≠ []) →
      ∀ a ∈ selected c q, exponent q.base a ≠ [] := by
    intro h a ha
    have hc := ((selected_iff c q).mp (List.ne_nil_of_mem ha)).1
    rw [hc] at ha
    exact h a ha
  apply gate
  cases q with
  | text t r u use =>
    simp only [Request.required, selected, case_gate, Request.base, and_true]
    cases use with
    | literalObject => simp
    | nameOfText =>
      simp only [↓reduceIte]
      cases t <;> try (cases u <;> decide +kernel)
      rename_i b
      cases b <;> cases u <;> decide +kernel
  | learner b x y => cases b <;> cases x <;> cases y <;> decide +kernel
  | located => decide +kernel
  | origin o role => cases o <;> cases role <;> decide +kernel

end Panini.Derivation.TextTopics
