import Panini.Batch.B069
import Panini.Batch.B093
import Panini.Batch.B132
import Panini.Batch.B141
import Panini.Batch.B159
import Panini.Batch.B173
import Panini.Batch.B175
import Panini.Derivation.ContextAgreement
import Panini.Derivation.Feminine
import Panini.Derivation.NamedRelation
import Panini.Grammar.Phonemes

/-!
# Instrumental sources of adjectives at A 4.2.1–9

Inputs are already analysed paraphrases in B072. A garment receives a
new colour from a dye. A mansion designates the moon in its vicinity
when a time is associated with it. A seer perceives a sāman. No attempt
is made to infer these relations from isolated words. The selection of a
derivative is assumed. Output words are in isolation at pause.

Sources for the lexical scope and examples are the Kāśikā and the
accompanying discussions at
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.2.htm
* https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/द्वितीयः_पादः
  (follow this reading kārdamam for the additional aṇ option)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.4.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.7.htm
* https://sanskritvidya.com/panini/4/2/8
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.9.htm

The inventory of dyes, mansions, pairs and seers is B072's. Other
vārttika extensions and the following wrapping sense are outside the
fragment. Only the two homophonous ya derivatives carry a pitch analysis.
This is lexical accent before inflection, with low unmarked syllables.
See also
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.185.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.156.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.146.htm
-/

namespace Panini.Derivation.DyesAndStars

open Batch Grammar
open B072 (CaseForm Base Sense Result Dye Star StarPair Seer Interval Use)

def pigment : Dye → String
  | .kasaya => "kazAya" | .manjistha => "maYjizWA" | .kusumbha => "kusumBa"
  | .laksa => "lAkzA" | .rocana => "rocanA" | .sakala => "Sakala" | .kardama => "kardama"

def sage : Seer → String
  | .vasistha => "vasizWa" | .visvamitra => "viSvAmitra"
  | .kali => "kali" | .vamadeva => "vAmadeva"

def joint : StarPair → List Char
  | .radhaAnuradha => B128.homogeneous "rAD".toList .a .long .a .short "nurADA".toList
  | .tisyaPunarvasu => "tizya".toList ++ "punarvasu".toList

/-- Guṇa of final u creates the o subject to 6.1.78 before īya.
The other pair ends in ā and loses it before the same suffix. -/
def joinedStem (p : StarPair) : List Char :=
  let graded := B158.uEdit (.tad .cha) (joint p)
  let front := if graded.getLast? = some 'o' then
    graded.dropLast ++ ((B126.beforeVowel (.p .o)).map fun v => B175.code v.radical)
    else B158.aiEdit (.tad .cha) graded
  front ++ B159.expandInitial ['C', 'a']

def graded (m : B170.Marker) (w : String) (e : List Char) : List Char :=
  B158.aiEdit (.tad .other) (B170.strengthen (.taddhita m false) w.toList) ++ e

/-- The visible material ya stays the same after ṭi loss. Only the
citation still contains the optional final marker. -/
def ya (w : String) (marked : Bool) : List Char × Option B132.Pattern :=
  let front := B158.ditEdit true w.toList
  let citation := if marked then "qyat" else "qya"
  (front ++ "ya".toList,
    some (B132.byMarker (B132.nuclei (String.mk front) - 1) (B132.nuclei "ya") citation))

def material : Base → Result → Option (List Char × Option B132.Pattern)
  | .pigment d, .keep .«aṇ» => some (graded .nit (pigment d) ['a'], none)
  | .pigment d, .keep .«ṭhak» =>
    some (graded .kit (pigment d) (B173.thaSuffix (pigment d) "" ['W','a']), none)
  | .star s, a => some (NamedRelation.timeStem s a, none)
  | .pair p, .keep .cha => some (joinedStem p, none)
  | .seer s, .keep .«aṇ» => some (graded .nit (sage s) ['a'], none)
  | .seer s, .keep .«ḍhak» => some (graded .kit (sage s) (B159.expandInitial ['Q','a']), none)
  | .seer s, .keep .«ḍyat» => some (ya (sage s) true)
  | .seer s, .keep .«ḍya» => some (ya (sage s) false)
  | _, _ => none

structure Path where
  source : Result
  stem : String
  pitch : Option B132.Pattern := none
  deriving DecidableEq, Repr

def realize (b : Base) (a : Result) : Option Path := do
  let (xs, accent) ← material b a
  return ⟨a, ← Phonemes.slpToIAST? (String.mk xs), accent⟩

def paths (c : CaseForm) (b : Base) (s : Sense) : List Path :=
  (B072.derive c b s .masculine).filterMap (realize b)

-- connects: Panini.Batch.B072 | Panini.Grammar.Phonemes | path_iff | Each path has a licensed source and its exact successfully decoded stem and pitch.
theorem path_iff (c : CaseForm) (b : Base) (s : Sense) (p : Path) :
    p ∈ paths c b s ↔
      p.source ∈ B072.derive c b s .masculine ∧ realize b p.source = some p := by
  rw [paths, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    have : a = p.source := by
      unfold realize at h
      cases hx : material b a with
      | none => simp [hx] at h
      | some z =>
        rcases z with ⟨xs, tone⟩
        cases hd : Phonemes.slpToIAST? (String.mk xs) <;> simp [hx, hd] at h
        subst p
        rfl
    exact this ▸ ⟨ha, h⟩
  · rintro ⟨ha, h⟩
    exact ⟨p.source, ha, h⟩

def stems (c : CaseForm) (b : Base) (s : Sense) : List String :=
  (paths c b s).map Path.stem

def dyeStems : Dye → List String
  | .kasaya => ["kāṣāya"] | .manjistha => ["māñjiṣṭha"] | .kusumbha => ["kausumbha"]
  | .laksa => ["lākṣika"] | .rocana => ["raucanika"]
  | .sakala => ["śākalika", "śākala"] | .kardama => ["kārdamika", "kārdama"]

-- coverage: 4.2.1 | colour_stems | All seven pigment readings produce the strengthened dye adjectives only in the instrumental cloth reading.
-- coverage: 4.2.2 | colour_stems | Ṭhak supplies ika in four cases and only the śakala and kardama entries retain a second result with aṇ.
-- connects: Panini.Batch.B072 | Panini.Batch.B173 | colour_stems | Selection of ṭhak feeds the ik substitution before the final vowel is lost.
-- connects: Panini.Batch.B170 | Panini.Batch.B158 | colour_stems | Both kit and ṇit grade the first vowel before the last vowel is removed.
theorem colour_stems (d : Dye) (c : CaseForm) (s : Sense) :
    stems c (.pigment d) s =
      if c = .instrumental ∧ s = .dyedCloth then dyeStems d else [] := by
  cases c <;> cases s <;> try rfl
  cases d <;> decide +kernel

/-- Nominal forms of a derivative with an a-stem, for a neuter cloth,
day, or sāman, or for a masculine muhūrta. -/
def declined (g : Paradigm.Gender) (w : String) : List String :=
  Paradigm.forms (w.dropRight 1) g .nom .sg

/-- For the two cited cases of 4.2.4 carry gender and number together
by ordinary lup agreement. The neuter singular is the competing time
designation as in the undivided pair examples at 4.2.6. The selector is
used here for the two ordinary cells only. -/
def transferred (f : B007.Features) (p : Path) : List String :=
  let e : B007.Loss := match p.source with
    | .lup _ => .taddhitaLup | .luk _ => .taddhitaLuk | _ => .none
  match B007.agree e f ⟨.neuter, .singular⟩ with
  | ⟨.masculine, .singular⟩ => declined .masc p.stem
  | ⟨.feminine, .plural⟩ => Feminine.inflect (p.stem.dropRight 1) .tap .nom .pl
  | ⟨.neuter, .singular⟩ => declined .neuter p.stem
  | _ => []

/-- The proper name śravaṇā is stipulated as in the commentary. Do not
apply ordinary lup agreement to it. In the naming exception for
aśvattha we exhibit the muhūrta alone. Other single-mansion lup uses
outside the examples of 4.2.4–5 are left without a nominative here. -/
def single (s : Star) (i : Interval) (p : Path) : List String :=
  match i, p.source with
  | .whole, .lup _ =>
    match s with
    | .pusya => transferred ⟨.masculine, .singular⟩ p
    | .krttika => transferred ⟨.feminine, .plural⟩ p
    | _ => []
  | .night, .lup _ =>
    if s = .sravana then Feminine.inflect (p.stem.dropRight 1) .tap .nom .sg else []
  | .night, .keep _ =>
    let w := (NamedRelation.night s p.source).citation
    if w.toList.getLast? = some 'ī' then Feminine.inflect (w.dropRight 1) .ngip .nom .sg else []
  | .day, .keep _ => declined .neuter p.stem
  | .muhurta, .keep _ => declined .masc p.stem
  | .muhurta, .lup _ => if s = .asvattha then declined .masc p.stem else []
  | _, _ => []

def nominative : Base → Sense → Path → List String
  | .star s, .linked (.time i) _, p => single s i p
  | .pair _, .linked (.time .night) _, p => Feminine.inflect (p.stem.dropRight 1) .tap .nom .sg
  | .pair _, .linked (.time .muhurta) _, p => declined .masc p.stem
  | _, _, p => declined .neuter p.stem

def words (c : CaseForm) (b : Base) (s : Sense) : List String :=
  (paths c b s).flatMap (nominative b s)

-- connects: Panini.Batch.B072 | Panini.Grammar.Paradigm | cloth | The two affix choices are preserved under neuter singular inflection of the cloth adjective.
theorem cloth (d : Dye) :
    words .instrumental (.pigment d) .dyedCloth =
      (dyeStems d).map (· ++ "m") ∧
    words .instrumental .devadatta .dyedCloth = [] := by
  cases d <;> decide +kernel

def time (b : Base) (i : Interval) (u : Use := .descriptive) : List String :=
  words .instrumental b (.linked (.time i) u)

-- coverage: 4.2.3 | daylight | Specified day and night differ in gender and ending. Neither taking the moon as the source nor applying the derivative to the moon is licensed.
-- connects: Panini.Derivation.NamedRelation | Panini.Grammar.Paradigm | daylight | The same lunar grade and puṣya y-loss feed the neuter day and the feminine night.
theorem daylight (s : Star) (i : Interval) (u : Use) :
    time (.star .pusya) .day = ["pauṣam"] ∧ time (.star .pusya) .night = ["pauṣī"] ∧
    time (.star .magha) .day = ["māgham"] ∧ time (.star .magha) .night = ["māghī"] ∧
    time .moon i u = [] ∧ words .instrumental (.star s) (.linked .moon u) = [] := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl⟩

-- coverage: 4.2.4 | whole_time | Unspecified day and night together give puṣyaḥ and kṛttikāḥ even without a naming request.
-- coverage: 1.2.51 | whole_time | Ordinary lup transmits masculine singular or feminine plural to the time designation of these two mansions.
-- connects: Panini.Batch.B007 | Panini.Derivation.Feminine | whole_time | A plural controller from the mansion supplies the feminine plural inflection rather than the singular of a specified night.
theorem whole_time (u : Use) :
    time (.star .pusya) .whole u = ["puṣyaḥ"] ∧
    time (.star .krttika) .whole u = ["kṛttikāḥ"] ∧
    time (.star .krttika) .night u = ["kārttikī"] := by
  cases u <;> decide +kernel

-- coverage: 4.2.5 | special_names | Śravaṇā names a night and aśvatthaḥ names a muhūrta. The same subdivisions have graded descriptions outside naming.
-- connects: Panini.Derivation.NamedRelation | Panini.Derivation.Feminine | special_names | Preserve the exceptional śravaṇā citation and contrast it with productive feminine ī in descriptions.
theorem special_names (u : Use) :
    time (.star .sravana) .night u = [if u = .name then "śravaṇā" else "śrāvaṇī"] ∧
    time (.star .asvattha) .muhurta u = [if u = .name then "aśvatthaḥ" else "āśvatthaḥ"] ∧
    time (.star .asvattha) .night .descriptive = ["āśvatthī"] := by
  cases u <;> decide +kernel

def pairFront : StarPair → String
  | .radhaAnuradha => "rādhānurādhīy"
  | .tisyaPunarvasu => "tiṣyapunarvasavīy"

def endOfTime : Interval → String
  | .whole | .day => "am"
  | .night => "ā"
  | .muhurta => "aḥ"

-- coverage: 4.2.6 | pair_words | Both stellar dvandvas retain īya even for the whole interval, with different endings for night and muhūrta.
-- coverage: 6.4.146 | pair_words | Final u of the Tiṣya pair undergoes guṇa before cha and gives av before īya.
-- connects: Panini.Batch.B158 | Panini.Batch.B126 | pair_words | The output of final u guṇa undergoes the pre-vowel glide change.
-- connects: Panini.Batch.B072 | Panini.Batch.B159 | pair_words | The licensed cha feeds expansion to īya even when the interval is undivided.
theorem pair_words (p : StarPair) (i : Interval) (u : Use) :
    time (.pair p) i u = [pairFront p ++ endOfTime i] := by
  cases p <;> cases i <;> cases u <;> decide +kernel

def fromCompound (j : ContextAgreement.Joint) (i : Interval) (u : Use) : List String :=
  let b := Base.pair .tisyaPunarvasu
  ((ContextAgreement.timeSuffix false j i u).filterMap (realize b)).flatMap
    (nominative b (.linked (.time i) u))

-- connects: Panini.Derivation.ContextAgreement | Panini.Batch.B159 | homophones | Only the stellar dvandva passes through to īya despite the coinciding sound sequence of the two controls.
theorem homophones (i : Interval) (u : Use) :
    fromCompound (.stars .tisya .itaretara) i u = [pairFront .tisyaPunarvasu ++ endOfTime i] ∧
    fromCompound .pupils i u = [] ∧ fromCompound .possessive i u = [] := by
  obtain ⟨h, k, l⟩ := ContextAgreement.time_suffix false i u
  unfold fromCompound
  rw [h, k, l]
  exact ⟨pair_words .tisyaPunarvasu i u, rfl, rfl⟩

def contour (t : B132.Tone) : B132.Pattern := [.low, .low, .low, t]

def seen : Seer → List Path
  | .vasistha => [⟨.keep .«aṇ», "vāsiṣṭha", none⟩]
  | .visvamitra => [⟨.keep .«aṇ», "vaiśvāmitra", none⟩]
  | .kali => [⟨.keep .«ḍhak», "kāleya", none⟩]
  | .vamadeva => [⟨.keep .«ḍyat», "vāmadevya", some (contour .svarita)⟩,
                   ⟨.keep .«ḍya», "vāmadevya", some (contour .udatta)⟩]

-- coverage: 4.2.7 | seer_paths | Instrumental seers qualify only in the sāman reading, with the regular aṇ stems vāsiṣṭha and vaiśvāmitra.
-- coverage: 4.2.8 | seer_paths | Kali takes ḍhak, realized as eya after initial strengthening and final i loss.
-- coverage: 4.2.9 | seer_paths | Vāmadeva gives the same stem with ḍyat or ḍya and distinct pitch patterns.
-- coverage: 6.1.185 | seer_paths | The t-marked alternative gives svarita at the ya vowel where the other has udātta.
-- connects: Panini.Batch.B072 | Panini.Batch.B132 | seer_paths | The suffix choice determines the accent at the vowel following the three surviving base nuclei.
-- connects: Panini.Batch.B159 | Panini.Batch.B170 | seer_paths | The same ḍhak that selects vṛddhi expands to eya after Kali.
theorem seer_paths (r : Seer) (c : CaseForm) (s : Sense) :
    paths c (.seer r) s =
      if c = .instrumental ∧ s = .seen .saman then seen r else [] := by
  cases c <;> cases s <;> try rfl
  rename_i work
  cases work <;> try rfl
  cases r <;> decide +kernel

/-- An independent summary using the affix-based renderer for ordinary
taddhitas in B093. We use its renderer alone, without importing the
distinct senses which license those suffixes later in the grammar. -/
def summary (p : Path) : String × B093.Accent :=
  let a := match p.pitch.bind List.getLast? with
    | some .svarita => B093.Accent.finalSvarita
    | some .udatta => .finalHigh
    | _ => .unspecified
  (p.stem, a)

-- connects: Panini.Batch.B093 | Panini.Batch.B132 | independent_pitch | The marked and unmarked contours agree in order with the alternative accent summaries computed by the IAST renderer.
theorem independent_pitch :
    (paths .instrumental (.seer .vamadeva) (.seen .saman)).map summary =
    [B093.Affix.«ḍyat», .«ḍya»].map (fun a =>
      let f := B093.realize "vāmadeva" a
      (f.stem, f.accent)) := by
  rw [seer_paths]
  decide

/-! Compare the genitive offspring interpretation of the *same*
name. Vasiṣṭha is in B069's sample of sages. We supply Viśvāmitra's
membership from the same passage. Kali here is a simple disyllabic
i-stem without previous iñ. No genealogical claim is intended.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.114.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.122.htm
-/

def offspring : Seer → List String
  | .vasistha => B069.nameForms "vasiṣṭha"
  | .visvamitra => B069.forms "viśvāmitra" [B069.plain .aN]
  | .kali => B069.nameForms "kali"
  | .vamadeva => []

-- coverage: 4.1.114 | shared_stems | The offspring aṇ of the two cited sages coincides with the instrumental sāman stem.
-- coverage: 4.1.122 | shared_stems | For simple disyllabic Kali even the ḍhak derivative coincides across senses.
-- connects: Panini.Batch.B069 | Panini.Batch.B072 | shared_stems | Compare the independent genitive and instrumental formation procedures on three names.
theorem shared_stems (r : Seer) (h : r ≠ .vamadeva) :
    stems .instrumental (.seer r) (.seen .saman) = offspring r ∧
    (offspring r).length = 1 := by
  unfold stems
  rw [seer_paths]
  cases r <;> first | contradiction | decide

open B063 (Case Count)

def coincides (c : Case) (n : Count) : Prop :=
  c ≠ .nom ∧ (c ≠ .acc ∨ n = .sg)

instance (c : Case) (n : Count) : Decidable (coincides c n) :=
  inferInstanceAs (Decidable (c ≠ .nom ∧ (c ≠ .acc ∨ n = .sg)))

private theorem tails_agree (c : Case) (n : Count) (live : Bool) :
    ∀ t ∈ Paradigm.tails .neuter live c n,
      t ∈ Paradigm.tails .masc live c n ↔ coincides c n := by
  cases c <;> cases n <;> cases live <;> decide +kernel

theorem masculine_reading (front : String) (c : Case) (n : Count) (w : String)
    (h : w ∈ Paradigm.forms front .neuter c n) :
    w ∈ Paradigm.forms front .masc c n ↔ coincides c n := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
  rw [← tails_agree c n _ t ht]
  constructor
  · intro hm
    obtain ⟨v, hv, hvw⟩ := List.mem_map.mp hm
    have hd := congrArg String.data hvw
    simp only [String.data_append] at hd
    have he : v = t := congrArg String.mk (List.append_inj_right hd rfl)
    exact he ▸ hv
  · exact fun hm => List.mem_map_of_mem hm

def inflected (st : List String) (g : Paradigm.Gender) (c : Case) (n : Count) : List String :=
  st.flatMap fun w => Paradigm.forms (w.dropRight 1) g c n

/-- At a fixed case and number, every output (including either pause
variant in the ablative singular) has the masculine offspring reading
exactly in the five obliques or the accusative singular. The two
paraphrases have different *source* cases. -/
-- connects: Panini.Batch.B069 | Panini.Grammar.Paradigm | meaning_ambiguity | Derivational homophony persists in exactly sixteen of twenty-one cells for each of the three common stems.
theorem meaning_ambiguity (r : Seer) (hr : r ≠ .vamadeva) (c : Case) (n : Count)
    (w : String)
    (hw : w ∈ inflected (stems .instrumental (.seer r) (.seen .saman)) .neuter c n) :
    w ∈ inflected (offspring r) .masc c n ↔ coincides c n := by
  obtain ⟨hs, hl⟩ := shared_stems r hr
  rw [hs] at hw
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
  simp only [ha, inflected, List.flatMap_singleton] at hw ⊢
  exact masculine_reading _ _ _ _ hw

/-- B141 distinguishes ḍya and has a residual class for ḍyat.
Compare the incorrect classification one would get by erasing the
initial marker while retaining any final one. -/
def classification (ignoreInitial : Bool) : Result → B141.Taddhita
  | .keep .«ḍya» => if ignoreInitial then .ya else .dya
  | .keep .«ḍyat» => if ignoreInitial then .yat else .other
  | _ => .other

def negation (p : Path) (ignoreInitial : Bool) (l r : B141.Accent) :=
  B141.negativeAccent "nañ" .quality (.secondary (classification ignoreInitial p.source) .other) l r

-- coverage: 6.2.156 | marker_matters | Neither Vāmadeva suffix supplies the ya or yat needed for the nañ accent here. Erasing ḍ would incorrectly admit both.
-- connects: Panini.Batch.B072 | Panini.Batch.B141 | marker_matters | Inspect affix identity on each actual derivation when testing a later compound accent rule.
theorem marker_matters (p : Path)
    (h : p ∈ paths .instrumental (.seer .vamadeva) (.seen .saman)) (l r : B141.Accent) :
    negation p false l r = none ∧ negation p true l r = some (B141.anta l r) := by
  rw [seer_paths] at h
  simp [seen] at h
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-! Inversion of the nominative display. The search range is supplied
by the caller and may include wrong-case and wrong-sense controls.
An absent observation admits all lexical accents. A supplied observation
requires an explicit matching contour. -/
structure Request where
  sourceCase : CaseForm
  base : Base
  sense : Sense
  deriving DecidableEq, Repr

def recover (pool : List Request) (word : String) (pitch : Option B132.Pattern := none) :
    List (Request × Path) :=
  pool.flatMap fun q =>
    let ps := paths q.sourceCase q.base q.sense
    let hits := ps.filter fun p =>
      decide (word ∈ nominative q.base q.sense p ∧ (pitch = none ∨ p.pitch = pitch))
    hits.map (q, ·)

theorem recover_iff (pool : List Request) (q : Request) (p : Path) (word : String)
    (pitch : Option B132.Pattern) :
    (q, p) ∈ recover pool word pitch ↔
      q ∈ pool ∧ p.source ∈ B072.derive q.sourceCase q.base q.sense .masculine ∧
      realize q.base p.source = some p ∧ word ∈ nominative q.base q.sense p ∧
      (pitch = none ∨ p.pitch = pitch) := by
  simp [recover, List.mem_flatMap, List.mem_map, path_iff, and_assoc]
  constructor
  · rintro ⟨_, hq, _, h1, h2, h3, h4, rfl, rfl⟩
    exact ⟨hq, h1, h2, h3, h4⟩
  · rintro ⟨hq, h1, h2, h3, h4⟩
    exact ⟨q, hq, p, h1, h2, h3, h4, rfl, rfl⟩

def candidates (pool : List Request) (word : String) (pitch : Option B132.Pattern := none) :=
  (recover pool word pitch).map (fun x => (x.1, x.2.source))

def work (r : Seer) : Request := ⟨.instrumental, .seer r, .seen .saman⟩

def moment (i : Interval) : Request :=
  ⟨.instrumental, .pair .tisyaPunarvasu, .linked (.time i) .descriptive⟩

def colour (d : Dye) : Request := ⟨.instrumental, .pigment d, .dyedCloth⟩

/-- A comparison set with the distinct ambiguities of lexical and
temporal designation, a dye with two alternatives and two near misses. -/
def sample : List Request :=
  [colour .sakala, work .kali, work .vamadeva, moment .day, moment .whole, moment .night,
   ⟨.instrumental, .seer .vamadeva, .seen .other⟩,
   ⟨.genitive, .pigment .sakala, .dyedCloth⟩]

theorem read_accent :
    candidates sample "vāmadevyam" =
      [(work .vamadeva, .keep .«ḍyat»), (work .vamadeva, .keep .«ḍya»)] ∧
    candidates sample "vāmadevyam" (some (contour .svarita)) =
      [(work .vamadeva, .keep .«ḍyat»)] ∧
    candidates sample "vāmadevyam" (some (contour .udatta)) =
      [(work .vamadeva, .keep .«ḍya»)] ∧
    candidates sample "vāmadevyam" (some (contour .low)) = [] := by
  decide +kernel

theorem read_sense :
    candidates sample "kāleyam" = [(work .kali, .keep .«ḍhak»)] ∧
    candidates sample "śākalikam" = [(colour .sakala, .keep .«ṭhak»)] ∧
    candidates sample "śākalam" = [(colour .sakala, .keep .«aṇ»)] ∧
    candidates sample "tiṣyapunarvasavīyam" =
      [(moment .day, .keep .cha), (moment .whole, .keep .cha)] ∧
    candidates sample "tiṣyapunarvasavīyā" = [(moment .night, .keep .cha)] ∧
    candidates sample "tiṣyapunarvasīyam" = [] := by
  decide +kernel

end Panini.Derivation.DyesAndStars
