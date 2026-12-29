import Panini.Batch.B075
import Panini.Batch.B098
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B173
import Panini.Grammar.VowelJunction
import Panini.Derivation.Collective
import Panini.Derivation.Possessor
import Panini.Derivation.Provenance

/-!
# Deriving and recognizing names for students and knowers

The outer relation is selected separately from the formation of the
text title. An agent suffix lost by luk does not grade the input, but
the derivation still requires the appropriate accusative object.
The teacher and chapter-count descriptions can qualify the same people.

Scope: unaccented masculine nominatives at pause, regular thematic
and selected -in stems. Text names are supplied with their readings,
e.g. uktha is the discipline and vasanta is the associated text.
Only the tested bases and their specified uses are intended. The
kramādi cases use the vun branch. No assertion of uniqueness among
other lexical lists, optional paraphrases or accents is intended.
We follow the Kāśikā on the exclusion of kalpasūtra and on the numeral
source of a k-penultimate sūtra title. The remaining sections compare
nominative (55–58) and genitive (52–54) sources with this accusative
construction.

Kāśikā and Nyāsa:
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.59.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.60.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.61.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.62.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.63.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.64.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.65.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.66.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.58.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.3.htm
-/

namespace Panini.Derivation.StudyForms

open Batch Grammar
open B063 (Count)
open B075 (Vibhakti Affix Analysis)
open Possessor (Stem)

/-- SLP1 to IAST on the consonants and vowels used here. -/
def display (xs : List Char) : String :=
  String.join (xs.map fun x => match x with
    | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'E' => "ai" | 'O' => "au"
    | 'D' => "dh" | 'B' => "bh" | 'T' => "th" | 'w' => "ṭ" | 'q' => "ḍ"
    | 'z' => "ṣ" | 'S' => "ś" | 'R' => "ṇ" | 'N' => "ṅ" | 'M' => "ṃ"
    | _ => String.singleton x)

/-- Input words and titles are in SLP1. A title also records its
independent source in B075's normalized IAST spelling. -/
inductive Text where
  | work (slp : String)
  | sutra (first : String)
  | title (isSutra : Bool) (source slp : String)
  deriving DecidableEq, Repr

def Text.base : Text → String
  | .work x | .title _ _ x => x
  | .sutra first => first ++ "sUtra"

def Text.book : Text → B075.Book
  | .work x => .simple (display x.data)
  | .sutra first => .compound (display first.data) "sūtra"
  | .title f source x => .title f source x

/-- The n of vun is not the retroflex marker of aṇ. The technical
labels Ra and Ya refer to the initial markers of ṇa and ña. -/
def mark : Affix → B170.Marker
  | .aR | .Ra => .nit
  | .Wak => .kit
  | .Ya | .aY | .vuY => .nyit
  | _ => .plain

def exponent (base : String) : Affix → List Char
  | .Wak => B173.thaSuffix base "" ['W', 'a']
  | .vun | .vuY => B159.glideAffix true ['v', 'u']
  | .ini => ['i', 'n']
  | .viDal => "viDa".data
  | .Baktal => "Bakta".data
  | _ => ['a']

/-- The internal word boundary in vi + ā ... is supplied with the
grammar example. For the other sampled inputs ordinary grading applies.
The original base determines the exponent and its vowel onset. -/
def overt (base : String) (a : Affix) : List Char :=
  let x := B170.strengthen (.taddhita (mark a) (base == "vyAkaraRa")) base.data
  let e := exponent base a
  let y := match e.head? with
    | some 'a' | some 'i' => B158.aiEdit (.tad .other) (B158.nEdit (.tad .other) x)
    | _ => x
  y ++ e

/-- Elision bypasses both vṛddhi and the bha edit. The surviving
text title has final a. In the sole ini case the last two segments are
the exponent which the inflection program realizes for each number. -/
def stem (base : String) : Analysis → Stem
  | .overt .ini => .ini ((display (overt base .ini)).dropRight 2)
  | .overt a => .thematic ((display (overt base a)).dropRight 1)
  | .elided _ | .independent => .thematic ((display base.data).dropRight 1)

structure Reading where
  choice : Analysis
  form : Stem
  deriving DecidableEq, Repr

def study (t : Text) (v : Vibhakti) (r u : Bool) : Option Reading :=
  (B075.study t.book v r u).map fun a => ⟨a, stem t.base a⟩

def result (t : Text) : Reading :=
  let a := B075.inflect t.book
  ⟨a, stem t.base a⟩

def forms (t : Text) (v : Vibhakti) (r u : Bool) (n : Count) : List String :=
  (study t v r u).toList.flatMap fun x => x.form.nominatives n

theorem study_eq (t : Text) (v : Vibhakti) (r u : Bool) :
    study t v r u = if v = .acc ∧ (r = true ∨ u = true) then some (result t) else none := by
  unfold study B075.study B075.license
  split <;> rfl

-- coverage: 4.2.59 | word_iff | Recitation and knowledge each license the same agent form, including on the elided branches, only with an accusative object.
-- connects: Panini.Batch.B075 | Panini.Derivation.Possessor | word_iff | The selected affix and luk decision determine a typed stem, whose nominative program sees the requested number.
theorem word_iff (t : Text) (v : Vibhakti) (r u : Bool) (n : Count) (w : String) :
    w ∈ forms t v r u n ↔
    (v = .acc ∧ (r = true ∨ u = true)) ∧ w ∈ (result t).form.nominatives n := by
  unfold forms
  rw [study_eq]
  split <;> simp_all

theorem indistinguishable (t : Text) (v : Vibhakti) (n : Count) :
    forms t v true false n = forms t v false true n ∧
    forms t v false true n = forms t v true true n := by
  simp [forms, study_eq]

def singular (t : Text) := forms t .acc true false .sg

-- coverage: 7.3.3 | grammar | The supplied y boundary in vyākaraṇa gives ai before y and preserves ā on the aṇ path.
-- connects: Panini.Batch.B075 | Panini.Batch.B170 | grammar | The ordinary study affix triggers the internal-boundary augment. Discarding the boundary would fail.
theorem grammar :
    (result (.work "vyAkaraRa")).choice = .overt .aR ∧
    singular (.work "vyAkaraRa") = ["vaiyākaraṇaḥ"] ∧
    B170.strengthen (.taddhita .nit false) "vyAkaraRa".data = "vyAkaraRa".data ∧
    singular (.work "nirukta") = ["nairuktaḥ"] ∧
    forms (.work "nimitta") .acc false true .sg = ["naimittaḥ"] ∧
    forms (.work "muhUrta") .gen false true .sg = [] := by decide

-- coverage: 4.2.60 | thak | A sacrifice, ukthādi and the sūtra compound take ṭhak. Kalpasūtra instead retains aṇ.
-- connects: Panini.Batch.B075 | Panini.Batch.B173 | thak | Ṭhak is expanded against the original stem before deletion of the last vowel.
theorem thak :
    [Text.work "agnizwoma", .work "vAjapeya", .work "ukTa", .work "lokAyata",
      .sutra "vArttika", .sutra "kalpa"].map singular =
      [["āgniṣṭomikaḥ"], ["vājapeyikaḥ"], ["aukthikaḥ"], ["laukāyatikaḥ"],
       ["vārttikasūtrikaḥ"], ["kālpasūtraḥ"]] ∧
    (result (.sutra "kalpa")).choice = .overt .aR ∧
    (result (.sutra "vArttika")).choice = .overt .Wak := by decide

-- coverage: 4.2.61 | vun | Vun gives aka without initial strengthening on krama and pada. Replacing dental n with a palatal marker changes the stem.
-- connects: Panini.Batch.B159 | Panini.Batch.B170 | vun | The same expanded vu has different grading effects in vun and vuñ.
theorem vun :
    singular (.work "krama") = ["kramakaḥ"] ∧
    singular (.work "pada") = ["padakaḥ"] ∧
    exponent "krama" .vun = exponent "krama" .vuY ∧
    display (overt "krama" .vuY) = "krāmaka" ∧
    (result (.work "krama")).choice = .overt .vun := by decide

-- coverage: 4.2.63 | seasons | The three season names are read as associated texts. The first nucleus alone strengthens before ṭhak.
theorem seasons :
    [Text.work "vasanta", .work "hemanta", .work "SiSira"].map singular =
      [["vāsantikaḥ"], ["haimantikaḥ"], ["śaiśirikaḥ"]] ∧
    (result (.work "vasanta")).choice = .overt .Wak := by decide


/-- The ini exponent is shared with a possessive formation. The study
rule does not inherit the possessive choice between ini and ṭhan. -/
-- coverage: 4.2.62 | ini | Anubrāhmaṇa selects ini under either reading, with lengthening and loss of n only in the singular nominative.
-- connects: Panini.Batch.B075 | Panini.Batch.B107 | ini | Compare the actual study stem to the separate ini renderer, retaining the study-only suffix choice.
-- connects: Panini.Batch.B075 | Panini.Derivation.Possessor | ini | The independently selected ini stem passes through the same consonant-stem nominative rules.
theorem ini (v : Vibhakti) (r u : Bool) (n : Count) :
    (result (.work "anubrAhmaRa")).form.text = B107.realize "anubrāhmaṇa" .ini ∧
    (result (.work "anubrAhmaRa")).choice = .overt .ini ∧
    forms (.work "anubrAhmaRa") v r u n =
      if v = .acc ∧ (r = true ∨ u = true) then
        [match n with
          | .sg => "anubrāhmaṇī" | .du => "anubrāhmaṇinau" | .pl => "anubrāhmaṇinaḥ"]
      else [] := by
  refine ⟨rfl, rfl, ?_⟩
  unfold forms
  rw [study_eq]
  split <;> cases n <;> rfl

private theorem inNumber (pre w : String) (n m : Count)
    (h : w ∈ (Stem.ini pre).nominatives n) (k : w ∈ (Stem.ini pre).nominatives m) :
    n = m := by
  rw [(Possessor.in_nominatives _ _).2.2, List.mem_singleton] at h k
  have eq := congrArg String.data (h.symm.trans k)
  rw [String.data_append, String.data_append] at eq
  have he := List.append_cancel_left eq
  cases n <;> cases m <;> first | rfl | revert he; decide

/-- With a fixed text there is no ambiguity in number. Both the verbal
reading and the input case are allowed to vary between the two parses. -/
-- connects: Panini.Derivation.Possessor | Panini.Grammar.Paradigm | unique_number | The ini and thematic paths have disjoint nominative numbers within each fixed lexical input.
theorem unique_number (t : Text) (v v' : Vibhakti) (r u r' u' : Bool)
    (n m : Count) (w : String) (h : w ∈ forms t v r u n) (k : w ∈ forms t v' r' u' m) :
    n = m := by
  have hn := ((word_iff ..).mp h).2
  have hm := ((word_iff ..).mp k).2
  have shape : (∃ p, (result t).form = .thematic p) ∨ (∃ p, (result t).form = .ini p) := by
    simp only [result]
    cases B075.inflect t.book with
    | overt a => cases a <;> simp [stem]
    | _ => simp [stem]
  rcases shape with ⟨p, hp⟩ | ⟨p, hp⟩
  · rw [hp] at hn hm
    exact Paradigm.masculine_number (base := p) (c := .nom) (c' := .nom) hn hm
  · rw [hp] at hn hm
    exact inNumber p w n m hn hm

def readings (t : Text) (word : String) : List Count :=
  ([.sg, .du, .pl] : List Count).filter fun n => decide (word ∈ forms t .acc true false n)

theorem read_iff (t : Text) (w : String) (n : Count) :
    n ∈ readings t w ↔ ∃ v r u, w ∈ forms t v r u n := by
  unfold readings
  rw [List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨.acc, true, false, h.2⟩
  · rintro ⟨v,r,u,h⟩
    exact ⟨by cases n <;> simp, (word_iff ..).mpr ⟨by simp, ((word_iff ..).mp h).2⟩⟩

/-! ## Counted sūtra titles

A nominative numeral produces a title under 5.1.58. The second step
takes that title as the accusative object. Its numeral source is the
original base normalized for B075 by removing final n. The actual
derived title is transliterated and tested independently. -/

inductive Chapters where
  | eight | ten
  deriving DecidableEq, Repr

def Chapters.base : Chapters → String
  | .eight => "aṣṭan" | .ten => "daśan"

def Chapters.body : Chapters → String
  | .eight => "aṣṭak" | .ten => "daśak"

def encode (s : String) : String :=
  String.mk (s.data.map fun c => match c with
    | 'ṣ' => 'z' | 'ṭ' => 'w' | 'ś' => 'S' | 'ṅ' => 'N' | _ => c)

def titles (b : Chapters) (source : B098.Sup) : List Text :=
  (B098.stems source .ordinary (.word b.base) (.counting .sutra)).map
    (fun w => .title true (b.base.dropRight 1) (encode w))

def counted (b : Chapters) (source : B098.Sup) (v : Vibhakti) (r u : Bool)
    (n : Count) : List String :=
  (titles b source).flatMap fun t => forms t v r u n

-- coverage: 5.1.58 | chapter_title | The nominative chapter count gives aṣṭaka or daśaka, with original numeral and k-upadhā both available to the next stage.
-- connects: Panini.Batch.B098 | Panini.Batch.B075 | chapter_title | Both generated numeral titles pass the luk check on the actual chapter-count spelling.
theorem chapter_title (b : Chapters) :
    titles b .nom = [.title true (b.base.dropRight 1) (encode (b.body ++ "a"))] ∧
    (titles b .nom).map (fun t => B075.penultimateK t.base) = [true] ∧
    (titles b .nom).map result = [⟨.elided .aR, .thematic b.body⟩] := by
  cases b <;> exact ⟨rfl, rfl, rfl⟩

-- coverage: 4.2.65 | counted_eq | Elide aṇ on both sūtra titles while retaining the two distinct source-case tests and either agent reading.
-- connects: Panini.Batch.B098 | Panini.Grammar.Paradigm | counted_eq | A chapter-count title supplies the full ungraded base of the masculine nominative in any number.
theorem counted_eq (b : Chapters) (s : B098.Sup) (v : Vibhakti) (r u : Bool) (n : Count) :
    counted b s v r u n =
    if s = .nom ∧ v = .acc ∧ (r = true ∨ u = true)
    then Paradigm.forms b.body .masc .nom n else [] := by
  cases s with
  | nom =>
    simp only [counted, (chapter_title b).1, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, forms, study_eq, true_and, eq_self]
    split
    · simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases b <;> rfl
    · rfl
  | acc | other => rfl

theorem title_controls :
    counted .eight .nom .acc true false .pl = ["aṣṭakāḥ"] ∧
    counted .ten .nom .acc false true .pl = ["daśakāḥ"] ∧
    singular (.title true "mahāvārttika" "mahAvArttika") = ["māhāvārttikaḥ"] ∧
    singular (.title true "catur" "catuzwaya") = ["cātuṣṭayaḥ"] ∧
    (result (.title false "aṣṭa" "azwaka")).choice = .overt .aR ∧
    display (overt "azwaka" .aR) = "āṣṭaka" ∧
    counted .eight .acc .acc true false .pl = [] ∧
    counted .ten .nom .nom false true .pl = [] := by decide


/-- Search both input numerals and all numbers of students. The choice
of recitation as the search witness loses no answers by counted_eq. -/
def recover (w : String) : List (Chapters × Count) :=
  ([.eight, .ten] : List Chapters).flatMap fun b =>
    (([.sg, .du, .pl] : List Count).filter fun n =>
      decide (w ∈ counted b .nom .acc true false n)).map (b, ·)

theorem recover_iff (b : Chapters) (n : Count) (w : String) :
    (b, n) ∈ recover w ↔ ∃ s v r u, w ∈ counted b s v r u n := by
  unfold recover
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, _, h⟩
    obtain ⟨m, hm, eq⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨.nom, .acc, true, false, of_decide_eq_true (List.mem_filter.mp hm).2⟩
  · rintro ⟨s,v,r,u,h⟩
    rw [counted_eq] at h
    split at h
    · refine ⟨b, by cases b <;> simp, List.mem_map.mpr ⟨n, ?_, rfl⟩⟩
      exact List.mem_filter.mpr ⟨by cases n <;> simp, by simp [counted_eq, h]⟩
    · contradiction

def countedWord (b : Chapters) (n : Count) : String :=
  b.body ++ match n with | .sg => "aḥ" | .du => "au" | .pl => "āḥ"

theorem read_counted (b : Chapters) (n : Count) :
    counted b .nom .acc true false n = [countedWord b n] ∧
    recover (countedWord b n) = [(b, n)] := by
  cases b <;> cases n <;> exact ⟨rfl, rfl⟩

theorem recover_only (w : String) (b : Chapters) (n : Count)
    (h : (b,n) ∈ recover w) : recover w = [(b,n)] := by
  obtain ⟨s,v,r,u,hw⟩ := (recover_iff ..).mp h
  rw [counted_eq] at hw
  split at hw
  · have he := (read_counted b n).1
    rw [counted_eq, if_pos (by simp)] at he
    rw [he, List.mem_singleton] at hw
    exact hw.symm ▸ (read_counted b n).2
  · contradiction

/-! ## Qualifying the same agents by a teacher -/

def teacher (k : Provenance.Course) (p : B075.Purpose) : Option Provenance.Teaching :=
  Provenance.teaching k .instr .promulgate p

/-- Here the two teacher examples already end in a. The student or
knower suffix is separately selected and invisible. -/
def pupils (k : Provenance.Course) (v : Vibhakti) (r u : Bool) (n : Count) : List String :=
  (teacher k (.agent v r u)).toList.flatMap fun x =>
    if x.useOfText = .elided .aR ∧ x.text.stem.data.getLast? = some 'a' then
      Paradigm.forms (x.text.stem.dropRight 1) .masc .nom n
    else []

-- coverage: 4.2.64 | pupils_eq | Propagate the actual transmitted a-final stem through luk of the study suffix to a masculine nominative.
-- connects: Panini.Derivation.Provenance | Panini.Grammar.Paradigm | pupils_eq | The inner teacher derivation, including its possible own luk, supplies the stem to be inflected.
theorem pupils_eq (k : Provenance.Course) (hv : Provenance.valid k)
    (ha : (Provenance.expected k).data.getLast? = some 'a')
    (v : Vibhakti) (r u : Bool) (n : Count) :
    pupils k v r u n = if v = .acc ∧ (r = true ∨ u = true) then
      Paradigm.forms ((Provenance.expected k).dropRight 1) .masc .nom n else [] := by
  unfold pupils teacher Provenance.teaching
  rw [Provenance.transmit_eq, Provenance.outer_eq]
  simp [hv, Provenance.allowed, Provenance.usage, Provenance.result, ha]
  split <;> simp_all [Provenance.usage]

-- coverage: 4.2.66 | standalone | Kaṭha lacks the independent use here despite the licensed plural kaṭhāḥ. Pāṇini's grammar is independently nameable.
theorem standalone :
    teacher .katha .alone = none ∧
    pupils .katha .acc true false .pl = ["kaṭhāḥ"] ∧
    (teacher (.grammar .«pāṇini») .alone).map (fun x => x.text.stem) = some "pāṇinīya" ∧
    pupils (.grammar .«pāṇini») .acc false true .pl = ["pāṇinīyāḥ"] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Aṣṭaka and Pāṇinīya refer to one class. Return the two agreeing
nominatives separately, without external sandhi. -/
def className (v : Vibhakti) (r u : Bool) (n : Count) : List (String × String) :=
  (counted .eight .nom v r u n).flatMap fun x =>
    (pupils (.grammar .«pāṇini») v r u n).map (x, ·)

-- connects: Panini.Batch.B098 | Panini.Derivation.Provenance | joint | The two independently derived descriptions of a pupil agree in number, with separate reasons for loss of the agent suffix.
theorem joint (v : Vibhakti) (r u : Bool) (n : Count) :
    className v r u n =
      if v = .acc ∧ (r = true ∨ u = true) then
        [(countedWord .eight n, "pāṇinīy" ++ match n with
          | .sg => "aḥ" | .du => "au" | .pl => "āḥ")]
      else [] := by
  unfold className
  rw [counted_eq, pupils_eq _ (by decide) (by decide)]
  simp only [true_and, eq_self]
  split <;> cases n <;> rfl

theorem both_descriptions :
    className .acc true false .pl = [("aṣṭakāḥ", "pāṇinīyāḥ")] ∧
    className .acc false false .pl = [] ∧
    recover "āṣṭakāḥ" = [] ∧ readings (.work "anubrAhmaRa") "anubrāhmaṇinau" = [.du] := by
  exact ⟨rfl, rfl, rfl, rfl⟩


/-! ## The change of source case at 4.2.59

The same aṇ renderer serves two preceding constructions with nominative
source. For 57–58 we distinguish ṇa and ña, and return the feminine
stem in ā after ṭāp. Only the cited implement and ghañ action readings
are illustrated. No action noun, ghañ provenance or metrical status
is inferred from spelling.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.59.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.55.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.56.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.57.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.58.htm
-/

def describe (slp : String) (v : Vibhakti) (e : B075.Referent) : List String :=
  (B075.soAsya v (display slp.data) e).toList.flatMap fun a =>
    (stem slp (.overt a)).nominatives .sg

def five (s : B098.Sup) (v : Vibhakti) (song : Bool)
    (seq : List B075.Designator) : List String :=
  (B098.stems s .ordinary (.word "pañcan") (.counting .metre)).flatMap fun m =>
    describe (encode m) v (.song song seq)

-- coverage: 5.1.59 | opening | Use the paṅkti metre obtained from five as a candidate initial designator of a pragātha.
-- coverage: 4.2.55 | opening | The opening metre alone supplies pāṅktaḥ in the five-based derivation. Identical letters parsed as a word do not.
-- connects: Panini.Batch.B098 | Panini.Batch.B075 | opening | The nominalized count identifies the required metre in a sequence of arbitrary length.
theorem opening (s : B098.Sup) (v : Vibhakti) (song : Bool) (seq : List B075.Designator) :
    five s v song seq =
      if s = .nom ∧ v = .nom ∧ song = true ∧ seq.head? = some (.metre "paṅkti")
      then ["pāṅktaḥ"] else [] := by
  cases s with
  | nom =>
    rw [five, B098.five_and_five_tens.1]
    have back : display (encode "paṅkti").data = "paṅkti" := rfl
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, describe, back,
      B075.soAsya, B075.license, true_and, eq_self]
    split <;> rfl
  | _ => rfl

-- coverage: 4.2.56 | battle | Both the actual goal and the actual fighter yield a battle name. An unrelated participant does not.
theorem battle (slp : String) (v : Vibhakti) (b : Bool) (goals fighters : List String) :
    describe slp v (.event b goals fighters) =
      if v = .nom ∧ b = true ∧ (display slp.data ∈ goals ∨ display slp.data ∈ fighters)
      then (stem slp (.overt .aR)).nominatives .sg else [] := by
  simp only [describe, B075.soAsya, B075.license]
  split <;> simp

theorem contrasts :
    five .nom .nom true [.word "paṅkti", .metre "paṅkti"] = [] ∧
    five .nom .nom true [.metre "paṅkti", .metre "anuṣṭubh"] = ["pāṅktaḥ"] ∧
    describe "anuzwuB" .nom (.song true [.metre "anuṣṭubh"]) = ["ānuṣṭubhaḥ"] ∧
    describe "suBadrA" .nom (.event true ["subhadrā"] []) = ["saubhadraḥ"] ∧
    describe "Barata" .nom (.event true ["subhadrā"] ["bharata"]) = ["bhārataḥ"] ∧
    describe "suBadrA" .nom (.event true [] ["bharata"]) = [] ∧
    describe "suBadrA" .acc (.event true ["subhadrā"] []) = [] := by decide

def feminine (s : String) (a : Affix) : List String :=
  let w := display (overt s a)
  let marks := if a = .Ra then ['ṇ'] else ['ñ']
  (B063.proposals .feminine (.regular w marks)).flatMap fun
    | .extended base .tap =>
      if base.data.getLast? = some 'a' then
        (VowelJunction.primary .internal .a .aa).map fun x => x.surface (base.dropRight 1) ""
      else []
    | _ => []

def inWhich (s : String) (v : Vibhakti) (f game ghan : Bool) (role : B075.Role) :
    List (Affix × String) :=
  (B075.asyam v f game ghan role).toList.flatMap fun a =>
    (feminine s a).map (a, ·)

/-- The surface form of the exponent before ṭāp cannot decide the
game and action readings. The marker is retained for that reason. -/
theorem same_exponent (s : String) :
    overt s .Ra = overt s .Ya ∧ overt s .Ya = overt s .aR := by
  exact ⟨rfl, rfl⟩

-- coverage: 4.2.57 | which_iff | An implement requires the game reading for ṇa, independent of ghañ. The resulting stem must admit ṭāp.
-- coverage: 4.2.58 | which_iff | For ña require an action with ghañ, even outside a game. Neither route licenses an object.
-- connects: Panini.Batch.B075 | Panini.Batch.B063 | which_iff | Both locative readings feed their separately marked a-stems to the feminine proposal.
theorem which_iff (s : String) (v : Vibhakti) (f game ghan : Bool) (role : B075.Role)
    (a : Affix) (w : String) :
    (a,w) ∈ inWhich s v f game ghan role ↔
      v = .nom ∧ f = true ∧ w ∈ feminine s a ∧
      ((a = .Ra ∧ role = .strikingInstrument ∧ game = true) ∨
       (a = .Ya ∧ role = .action ∧ ghan = true)) := by
  have aux : (a,w) ∈ inWhich s v f game ghan role ↔
      B075.asyam v f game ghan role = some a ∧ w ∈ feminine s a := by
    unfold inWhich
    cases B075.asyam v f game ghan role <;> simp [eq_comm]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨h, rfl⟩
  rw [aux]
  cases role <;> simp [B075.asyam] <;> simp [and_assoc, and_left_comm, and_comm, eq_comm]

-- connects: Panini.Batch.B075 | Panini.Grammar.VowelJunction | game_date | The selected ṭāp joins the derivative's final a on both the game and non-game branches.
theorem game_date :
    inWhich "daRqa" .nom true true false .strikingInstrument = [(.Ra, "dāṇḍā")] ∧
    inWhich "muzwi" .nom true true false .strikingInstrument = [(.Ra, "mauṣṭā")] ∧
    inWhich "daRqa" .nom true false false .strikingInstrument = [] ∧
    inWhich "daRqapAta" .nom true false true .action = [(.Ya, "dāṇḍapātā")] ∧
    inWhich "musalapAta" .nom true false true .action = [(.Ya, "mausalapātā")] ∧
    inWhich "daRqapAta" .nom true false false .action = [] ∧
    inWhich "prAkAra" .nom true true true .object = [] := by decide

/-! ## The genitive frame

Reuse Collective's nine territorial entries in the masculine frame.
Map the actual selected suffix to B075's marked alphabet, and run the
same operations as for a title. The crucial contrast is vuñ versus vun:
the former is graded even though both supply aka. The two consonant-
initial alternatives preserve the base's last vowel.

https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.52.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.53.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.54.htm
-/

def translate : Collective.Suffix → Option Affix
  | .aN => some .aR
  | .vuJ => some .vuY
  | .vidhal => some .viDal
  | .bhaktal => some .Baktal
  | _ => none

def place (b : Collective.Base) (v : Vibhakti) (land : Bool) (n : Count) : List String :=
  ((Collective.choose b v (.domain land)).filterMap translate).flatMap fun a =>
    (stem (Collective.slp b) (.overt a)).nominatives n

-- coverage: 4.2.52 | place_eq | The same stem operations realize all genitive country entries of Collective in every masculine nominative number.
-- connects: Panini.Derivation.Collective | Panini.Derivation.Possessor | place_eq | The title renderer and typed nominal program agree with the separate territorial renderer, including negative cases.
theorem place_eq (b : Collective.Base) (v : Vibhakti) (land : Bool) (n : Count) :
    place b v land n = Collective.words b v (.domain land) .nom n := by
  unfold place Collective.words
  rw [Collective.country_exact]
  split
  · cases b <;> rfl
  · rfl

theorem place_iff (b : Collective.Base) (v : Vibhakti) (land : Bool)
    (n : Count) (w : String) :
    w ∈ place b v land n ↔
      ∃ a, (.domain land, a, B063.Case.nom, n) ∈ Collective.analyze b v w := by
  rw [place_eq, Collective.generate_iff]

-- coverage: 4.2.53 | visible_grade | Territorial Devayāna takes vuñ, distinguished from the same visible aka on the study reading of krama.
-- coverage: 4.2.54 | visible_grade | The ordered vidhal and bhaktal cases each preserve final i in the illustrated singular.
theorem visible_grade :
    place .devayana .gen true .sg = ["daivayānakaḥ"] ∧
    display (overt (Collective.slp .devayana) .vun) = "devayānaka" ∧
    singular (.work "krama") = ["kramakaḥ"] ∧
    display (overt "krama" .vuY) = "krāmaka" ∧
    place .bhauriki .gen true .sg = ["bhaurikividhaḥ"] ∧
    place .aishukari .gen true .sg = ["aiṣukāribhaktaḥ"] ∧
    place .devayana .acc true .sg = [] ∧
    forms (.work "krama") .gen true false .sg = [] := by decide

end Panini.Derivation.StudyForms
