import Panini.Batch.B021
import Panini.Batch.B023
import Panini.Derivation.Register
import Panini.Derivation.PlaceSuffix
import Panini.Derivation.WordAccent
import Panini.Derivation.Feminine
import Panini.Grammar.Paradigm
import Panini.Batch.B148
import Panini.Batch.B194

/-!
# Vedic locatives, 4.4.110–119

Kāśikā and Nyāsa give examples, the scopes of bhava and chandas,
the competing suffixes and their accent contrasts.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.117.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.119.htm
* [Padamañjarī on is in barhis](https://ashtadhyayi.github.io/sutra-details/?sutra=4.4.119)

Assume an interpreted conventional designation in the locative domain of
4.4.98. The input case is that of the paraphrase. We test it separately
from the case of an inflected derivative. The inventory is B093's sample,
including two witnesses to the productive 110. A negative result here
does not exclude a different attested Vedic prescription, or an ordinary
derivative such as one under 4.3.53. No reconstruction of the source
verses, external sandhi or sentence accent is attempted. The project
numbering is used where commentaries differ.
-/

namespace Panini.Derivation.VedicPlaces

open Batch Grammar
open B093 (Affix)
abbrev Mode := B093.Register

inductive Sense where | occurs | given
  deriving DecidableEq, Repr

def Sense.rule : Sense → B093.Sense
  | .occurs => .occurring | .given => .given

inductive Member where | garbha | yutha | nuta
  deriving DecidableEq, Repr

def Member.slp : Member → String
  | .garbha => "garBa" | .yutha => "yUTa" | .nuta => "nuta"

inductive Site where
  | megha | vidyut | pathas | nadi | vesanta | himavat | srotas
  | shared (m : Member) | tugra | agra | samudra | abhra | barhis
  deriving DecidableEq, Repr

def Site.slp : Site → String
  | .megha => "meGa" | .vidyut => "vidyut" | .pathas => "pATas" | .nadi => "nadI"
  | .vesanta => "veSanta" | .himavat => "himavat" | .srotas => "srotas"
  | .shared m => "sa" ++ m.slp
  | .tugra => "tugra" | .agra => "agra" | .samudra => "samudra"
  | .abhra => "aBra" | .barhis => "barhis"

def spell (s : String) := (Phonemes.slpToIAST? s).getD ""

def Site.reading : Site → Sense
  | .barhis => .given
  | _ => .occurs

/-- The compound is formed before the derivative. Start with samāna,
using the selected register on the bare compound. -/
def inputs (r : Mode) : Site → List String
  | .shared m =>
    let right := spell m.slp
    let reg : B148.Register := if r = .vedic then .vedic else .ordinary
    (B148.samanaLeft (.bare reg) right).map (· ++ right)
  | s => [spell s.slp]

def choices (r : Mode) (c : B063.Case) (u : Sense) (s : Site) :=
  if c = .loc then (inputs r s).flatMap (B093.choices r u.rule) else []

/-- Independent expectation at each normalized site. The list order
follows B093. In particular both versions of the short srotya stem
and both of agriya must be retained. -/
def Site.expected : Site → List Affix
  | .megha | .vidyut | .barhis => [.yat]
  | .pathas | .nadi => [.«ḍyaṇ»]
  | .vesanta | .himavat => [.«aṇ»]
  | .srotas => [.yat,.«ḍyat»,.«ḍya»]
  | .shared _ => [.yan]
  | .tugra => [.ghan]
  | .agra => [.yat,.gha,.cha,.ghan]
  | .samudra | .abhra => [.gha]

-- coverage: 6.3.84 | shared_base | The Vedic compound shortens samāna before garbha, yūtha and nuta and the ordinary control keeps samāna.
-- coverage: 4.4.114 | shared_base | The three Vedic outputs of the compound operation qualify for yan in the locative occurrence reading.
-- connects: Panini.Batch.B148 | Panini.Batch.B093 | shared_base | Shortening in the bare compound supplies the actual key for yan, with the long base excluded.
theorem shared_base (m : Member) :
    inputs .vedic (.shared m) = ["sa" ++ spell m.slp] ∧
    inputs .ordinary (.shared m) = ["samāna" ++ spell m.slp] ∧
    choices .vedic .loc .occurs (.shared m) = [.yan] ∧
    B093.choices .vedic .occurring ("samāna" ++ spell m.slp) = [] := by
  cases m <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem normalized (s : Site) :
    inputs .vedic s = [spell s.slp] ∧ spell s.slp ≠ "" := by
  cases s <;> first | exact ⟨rfl,by decide⟩ | (rename_i m; cases m <;> exact ⟨rfl,by decide⟩)

-- coverage: 4.4.110 | choices_exact | Exact occurrence domain for fifteen sites, including the two default yat witnesses and the boundary of the bhava heading.
-- coverage: 4.4.119 | choices_exact | Only barhis changes to the given sense in this inventory. Both Vedic register and a locative source remain necessary.
-- connects: Panini.Batch.B148 | Panini.Batch.B093 | choices_exact | The compound input stage and all lexical options are tested across both registers and every supporting case.
theorem choices_exact (r : Mode) (c : B063.Case) (u : Sense) (s : Site) :
    choices r c u s =
      if r = .vedic ∧ c = .loc ∧ u = s.reading then s.expected else [] := by
  by_cases hc : c = .loc
  · subst c
    cases r <;> cases u <;> cases s <;> first | rfl | (rename_i m; cases m <;> rfl)
  · simp [choices,hc]

theorem domain (r : Mode) (c : B063.Case) (u : Sense) (s : Site) :
    choices r c u s ≠ [] ↔ r = .vedic ∧ c = .loc ∧ u = s.reading := by
  have h : s.expected ≠ [] := by cases s <;> exact List.cons_ne_nil _ _
  rw [choices_exact]
  split <;> simp_all

/-!
## A single phonological trace

Register's projection is segmental. It can share ya of yan with yat,
because the marker survives independently in the affix label. The ḍit
set instead needs ṭi loss. For barhis assume the is analysis of the
Padamañjarī. Its s is internal before ya, immediately after i. The
selected ending supplies the right context of the phonological operation.
-/

def projection : Affix → Option Register.Suffix
  | .yat | .yan => some .yat
  | .«aṇ» => some .an
  | .gha => some .gha
  | .ghan => some .ghan
  | .cha => some .cha
  | _ => none

/-- The ordinary branch delegates both parts of the junction. When
projection fails, only the three ḍ-marked affixes are in our domain. -/
def junction (s : Site) (a : Affix) : List Char × List Char :=
  match projection a with
  | some v =>
    let h := Register.attach s.slp v
    (h.beforeContact,h.ending)
  | none =>
    let it := if a = .«ḍyaṇ» then B170.Marker.nit else .plain
    let graded := B170.strengthen (.taddhita it false) s.slp.toList
    (B158.ditEdit true graded,['y','a'])

def joint (src : B194.Source) (left right : List Char) : List Char :=
  match left.reverse, right with
  | 's' :: 'i' :: rest, ['y','a'] =>
    let tail := B194.inflect src [.sound .i] [.sound .y,.sound .a]
    rest.reverse ++ tail.filterMap (fun
      | .sound x => some (B175.code x)
      | _ => none)
  | _, _ => Register.join left right

def raw (s : Site) (a : Affix) : String :=
  let (l,r) := junction s a
  String.mk (joint (if s = .barhis then .affix else .ordinary) l r)

def phones (s : Site) (a : Affix) := (Phonemes.readSLP? (raw s a)).getD []

def stem (s : Site) (a : Affix) := Integration.Nasal.spell (phones s a)

-- coverage: 6.4.143 | different_deletions | Before ḍyaṇ the entire as or ī disappears. On srotas only the two ḍ-marked alternatives lose as.
-- coverage: 4.4.111 | different_deletions | Vedic pāthas and nadī select precisely ḍyaṇ, with overt strengthening on nadī.
-- connects: Panini.Batch.B170 | Panini.Batch.B158 | different_deletions | The same ḍyaṇ calls for initial vṛddhi and ṭi loss, distinguishing pāthas and nadī from the ungraded short srotas branches.
theorem different_deletions :
    choices .vedic .loc .occurs .pathas = [.«ḍyaṇ»] ∧
    choices .vedic .loc .occurs .nadi = [.«ḍyaṇ»] ∧
    junction .pathas .«ḍyaṇ» = ("pAT".toList,['y','a']) ∧
    junction .nadi .«ḍyaṇ» = ("nAd".toList,['y','a']) ∧
    stem .pathas .«ḍyaṇ» = "pāthya" ∧ stem .nadi .«ḍyaṇ» = "nādya" ∧
    Site.srotas.expected.map (fun a => String.mk (junction .srotas a).1) =
      ["srotas","srot","srot"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- coverage: 8.3.59 | barhis_junction | Internal s of is becomes ṣ before the overt ya. An ordinary s control with the same neighbors remains s.
-- connects: Panini.Batch.B093 | Panini.Batch.B194 | barhis_junction | The new meaning supplies yat, creating the nonfinal s environment in barhis.
theorem barhis_junction :
    choices .vedic .loc .given .barhis = [.yat] ∧
    junction .barhis .yat = ("barhis".toList,['y','a']) ∧
    stem .barhis .yat = "barhiṣya" ∧
    joint .ordinary "barhis".toList ['y','a'] = "barhisya".toList ∧
    joint .affix "barhis".toList [] = "barhis".toList := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-!
## Independent accent on the stem

Use only the distinctions marked by B093. The two srotya endings
differ by t. The n of yan or ghan moves the accent to the first vowel.
Follow the Nyāsa specifically for final accent of gha on agra. Do not
infer this accent on samudra or abhra from that one contrast.
-/

open WordAccent (Reading contour erase aligned width)
open B132 (Pattern)

def predicted (s : Site) (a : Affix) : Option Pattern :=
  let n := width (phones s a)
  match a with
  | .«ḍyat» => some (B132.byMarker (n - 2) 1 "qyat")
  | .«ḍya» => some (B132.byMarker (n - 2) 1 "qya")
  | .yan => some (B132.byMarker (n - 2) 1 "yan")
  | .ghan => some (B132.byMarker (n - 3) 2 "Gan")
  | .gha => if s = .agra then some (B132.acute (n - 1) 0) else none
  | _ => none

def marked (s : Site) (a : Affix) : Option Reading :=
  (predicted s a).bind (WordAccent.attach (phones s a))

theorem marked_iff (s : Site) (a : Affix) (w : Reading) :
    marked s a = some w ↔ predicted s a = some (contour w) ∧
      erase w = phones s a ∧ aligned w := by
  simp only [marked,Option.bind_eq_some,WordAccent.attach_iff]
  constructor
  · rintro ⟨_,hp,he,rfl,ha⟩
    exact ⟨hp,he,ha⟩
  · rintro ⟨hp,he,ha⟩
    exact ⟨_,hp,he,rfl,ha⟩

def position (ts : Pattern) : B093.Accent :=
  if ts.head? = some .udatta then .initialHigh
  else if ts.getLast? = some .udatta then .finalHigh
  else if ts.getLast? = some .svarita then .finalSvarita
  else .unspecified

def report (s : Site) (a : Affix) : B093.Form :=
  ⟨a,stem s a,((marked s a).map (position ∘ contour)).getD .unspecified⟩

-- connects: Panini.Batch.B093 | Panini.Derivation.WordAccent | agrees | All fifteen lexical entries reproduce the earlier stems and partial accent labels via actual sound sequences and their aligned vowel readings.
-- connects: Panini.Derivation.Register | Panini.Batch.B093 | agrees | Reuse the grade, exponent and junction operations on the common inventory, extended to the three ḍit affixes.
theorem agrees (s : Site) :
    s.expected.map (report s) = B093.derive .vedic s.reading.rule (spell s.slp) := by
  cases s with
  | shared m => cases m <;> rfl
  | _ => rfl

-- connects: Panini.Grammar.Phonemes | Panini.Derivation.WordAccent | no_loss | Neither decoding the stem nor attaching the supplied partial accent loses an analysis.
theorem no_loss (s : Site) :
    s.expected.map (fun a => (Phonemes.readSLP? (raw s a), (marked s a).map contour)) =
      s.expected.map (fun a => (some (phones s a), predicted s a)) := by
  cases s with
  | shared m => cases m <;> rfl
  | _ => rfl

/-!
## From the stem to selected cells

Use the segmental endings shared with the ordinary paradigm in the
particular cells below, without extending that paradigm to all Vedic
speech. We use pause spellings where the quotation has external sandhi.
The aṇ examples in 112 require a feminine extension before bhyas. The
citation context with svāhā indicates a dative, but the ending by itself
would also allow an ablative. For nadī and samudra we give normalized
test cells (masculine nominative and genitive respectively), without
assigning these features to the words of the verse.
-/

def beforeBhyas (w : String) (c : B063.Case) : List String :=
  let src : B064.AStem := {stem := w, suffixName := "aṇ"}
  if B064.aChoice false .general .ordinary src = .ngip then
    match w.toList.reverse, B063.attach c .pl (.extended w .ngip) with
    | 'a' :: pre, some (_, .nominal e) =>
      if e = "bhyas" then Paradigm.pause (Feminine.stem (String.mk pre.reverse) .ngip ++ e)
      else []
    | _,_ => []
  else []

def cell (s : Site) (a : Affix) (w : String) : List String :=
  if a = .«aṇ» then beforeBhyas w .dat
  else match s with
    | .megha | .vidyut => (Paradigm.derive? w .masc .dat 1).getD []
    | .tugra => (Paradigm.derive? w .masc .gen 3).getD []
    | .agra => (Paradigm.derive? w .neuter .nom 1).getD []
    | .samudra | .abhra => (Paradigm.derive? w .masc .gen 1).getD []
    | .barhis => (Paradigm.derive? w .masc .loc 3).getD []
    | _ => (Paradigm.derive? w .masc .nom 1).getD []

def citations (r : Mode) (c : B063.Case) (u : Sense) (s : Site) :=
  (choices r c u s).flatMap fun a => (cell s a (stem s a)).map (a, ·)

def exampleForms (s : Site) := citations .vedic .loc s.reading s

set_option maxHeartbeats 600000 in
-- connects: Panini.Batch.B093 | Panini.Grammar.Paradigm | preserve_choices | The selected inflection or feminine extension preserves every chosen suffix exactly once, for every register, supporting case and meaning.
theorem preserve_choices (r : Mode) (c : B063.Case) (u : Sense) (s : Site) :
    (citations r c u s).map Prod.fst = choices r c u s := by
  unfold citations
  rw [choices_exact]
  split
  · cases s with
    | shared m => cases m <;> rfl
    | _ => rfl
  · rfl

-- coverage: 4.4.110 | default_yat | The two retained yat formations supply the dative singulars meghyāya and vidyutyāya, with a locative source.
-- connects: Panini.Batch.B093 | Panini.Grammar.Paradigm | default_yat | Changing the source to the dative of the output disables the very same derivation.
theorem default_yat :
    exampleForms .megha = [(.yat,"meghyāya")] ∧
    exampleForms .vidyut = [(.yat,"vidyutyāya")] ∧
    citations .vedic .dat .occurs .megha = [] ∧
    citations .ordinary .loc .occurs .vidyut = [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Compare two rule windows for a locative presence paraphrase.
The śaiṣika route supplies the background derivative. We do not assert
that it is independently attested in the Vedic passage. -/
-- connects: Panini.Derivation.PlaceSuffix | Panini.Batch.B093 | river_competition | Same nadī and locative relation, with ḍhak in the earlier residual window and ḍyaṇ here.
theorem river_competition :
    PlaceSuffix.Site.nadi.slp = Site.nadi.slp ∧
    PlaceSuffix.localForms .nadi = [(.dhak,"nādeya")] ∧
    PlaceSuffix.inflect (PlaceSuffix.localForms .nadi) .masc = [(.dhak,"nādeyaḥ")] ∧
    exampleForms .nadi = [(.«ḍyaṇ»,"nādyaḥ")] ∧
    exampleForms .pathas = [(.«ḍyaṇ»,"pāthyaḥ")] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

-- coverage: 4.4.112 | feminine_plurals | The two Vedic aṇ outputs receive ṅīp and bhyas, yielding vaiśantībhyaḥ and haimavatībhyaḥ.
-- coverage: 4.1.15 | feminine_plurals | A principal aṇ suffix licenses ṅīp on both strengthened stems before the dative plural.
-- connects: Panini.Batch.B064 | Panini.Derivation.Feminine | feminine_plurals | Feminine selection on the aṇ derivative leads to vowel loss before the surviving ī.
-- connects: Panini.Batch.B063 | Panini.Grammar.Paradigm | feminine_plurals | Exactly dative and ablative plural offer bhyas, whose final s is processed at pause.
theorem feminine_plurals (c : B063.Case) :
    exampleForms .vesanta = [(.«aṇ»,"vaiśantībhyaḥ")] ∧
    exampleForms .himavat = [(.«aṇ»,"haimavatībhyaḥ")] ∧
    beforeBhyas (stem .himavat .«aṇ») c =
      (if c = .dat ∨ c = .abl then ["haimavatībhyaḥ"] else []) := by
  refine ⟨rfl,rfl,?_⟩
  cases c <;> rfl

-- coverage: 4.4.113 | stream | The optional affixes and surviving yat yield three distinct analyses of two masculine nominatives.
theorem stream :
    exampleForms .srotas =
      [(.yat,"srotasyaḥ"),(.«ḍyat»,"srotyaḥ"),(.«ḍya»,"srotyaḥ")] := by rfl

-- coverage: 4.4.115 | ghan_and_gha | Tugra with ghan gives tugriyāṇām, contrasted with gha on the two bases of 118.
-- coverage: 4.4.118 | ghan_and_gha | The two gha formations samudriya and abhriya reach the same genitive singular cell without any extra agra alternatives.
-- connects: Panini.Batch.B159 | Panini.Grammar.Paradigm | ghan_and_gha | After gha expansion, ṇatva reaches across the intervening sounds of tugriya to the genitive plural ending.
theorem ghan_and_gha :
    exampleForms .tugra = [(.ghan,"tugriyāṇām")] ∧
    exampleForms .samudra = [(.gha,"samudriyasya")] ∧
    exampleForms .abhra = [(.gha,"abhriyasya")] := by
  exact ⟨rfl,rfl,rfl⟩

-- coverage: 4.4.116 | front_four | Explicit yat yields agryam alongside three additional paths in the selected neuter cell.
-- coverage: 4.4.117 | front_four | Carry ghan beside gha and cha, preserving the two separate analyses of agriyam.
theorem front_four :
    exampleForms .agra =
      [(.yat,"agryam"),(.gha,"agriyam"),(.cha,"agrīyam"),(.ghan,"agriyam")] := by rfl

-- coverage: 4.4.119 | two_sibilants | The given reading produces locative plural barhiṣyeṣu with two ṣ sites. The old occurrence reading and an ordinary-register control both fail.
-- connects: Panini.Batch.B194 | Panini.Grammar.Paradigm | two_sibilants | The stem-internal change of s to ṣ precedes the locative plural -eṣu supplied by the paradigm.
theorem two_sibilants :
    exampleForms .barhis = [(.yat,"barhiṣyeṣu")] ∧
    citations .vedic .loc .occurs .barhis = [] ∧
    citations .ordinary .loc .given .barhis = [] ∧
    citations .vedic .loc .given .abhra = [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-!
## Inverse observations

A query can supply a citation alone or both a citation and independent
information about the accent of the *stem*. A request for a definite
pitch needs positive evidence. Missing information in the source is
never a match to a guessed contour.
-/

def trace (s : Site) (a : Affix) := (marked s a).map contour

def evidence (s : Site) :=
  (exampleForms s).map fun x => (x.2, trace s x.1)

-- coverage: 6.1.185 | stream_evidence | The remaining vowel of ḍyat takes svarita, while ḍya receives the ordinary acute, although the two nominatives coincide.
-- connects: Panini.Batch.B132 | Panini.Derivation.WordAccent | stream_evidence | The t marker discriminates two otherwise identical outputs by the second vowel of the stem.
theorem stream_evidence :
    evidence .srotas =
      [("srotasyaḥ",none),("srotyaḥ",some [.low,.svarita]),
       ("srotyaḥ",some [.low,.udatta])] := by
  rw [evidence,stream]
  rfl

-- coverage: 6.1.197 | front_evidence | The carried n-marked ghan gives initial accent against the local final accent of gha in agriya.
-- connects: Panini.Grammar.Paradigm | Panini.Derivation.WordAccent | front_evidence | The coinciding neuter agriyam citations separate with the corresponding stem contours.
theorem front_evidence :
    evidence .agra =
      [("agryam",none),("agriyam",some [.low,.low,.udatta]),
       ("agrīyam",none),("agriyam",some [.udatta,.low,.low])] := by
  rw [evidence,front_four]
  rfl

/-- At a fixed site and its selected cell, stem accent suffices to
disambiguate all homophonous suffixes. The two sites with ambiguity
are characterized without reference to an uninflected spelling. -/
-- connects: Panini.Grammar.Paradigm | Panini.Derivation.WordAccent | ambiguity | Classify precisely the two sources of homophony after inflection and prove that full available stem evidence distinguishes all affixes.
theorem ambiguity (s : Site) :
    (¬ ((exampleForms s).map Prod.snd).Nodup ↔ s = .srotas ∨ s = .agra) ∧
    (evidence s).Nodup := by
  by_cases hs : s = .srotas
  · subst s
    rw [stream_evidence,stream]
    decide
  by_cases ha : s = .agra
  · subst s
    rw [front_evidence,front_four]
    decide
  have one : (exampleForms s).length = 1 := by
    have h := congrArg List.length (preserve_choices .vedic .loc s.reading s)
    rw [List.length_map,choices_exact,if_pos ⟨rfl,rfl,rfl⟩] at h
    rw [exampleForms,h]
    cases s <;> first | rfl | contradiction
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp one
  simp [evidence,hx,hs,ha]

def compatible (s : Site) (a : Affix) (o : Option Pattern) : Bool :=
  o.isNone || (trace s a == o)

def recover (r : Mode) (c : B063.Case) (u : Sense) (s : Site)
    (w : String) (o : Option Pattern) :=
  ((citations r c u s).filter (fun x => x.2 == w && compatible s x.1 o)).map Prod.fst

theorem citation_iff (r : Mode) (c : B063.Case) (u : Sense)
    (s : Site) (w : String) (a : Affix) :
    (a,w) ∈ citations r c u s ↔
      a ∈ choices r c u s ∧ w ∈ cell s a (stem s a) := by
  simp [citations,List.mem_flatMap,Prod.mk.injEq]

theorem compatible_iff (s : Site) (a : Affix) (o : Option Pattern) :
    compatible s a o = true ↔
      ∀ ts, o = some ts → ∃ v, marked s a = some v ∧ contour v = ts := by
  cases o <;> simp [compatible,trace]

-- connects: Panini.Batch.B093 | Panini.Derivation.WordAccent | recover_iff | A recovered affix satisfies all licensing and inflection tests and every observed accent has an actual aligned reading.
theorem recover_iff (r : Mode) (c : B063.Case) (u : Sense)
    (s : Site) (w : String) (o : Option Pattern) (a : Affix) :
    a ∈ recover r c u s w o ↔
      r = .vedic ∧ c = .loc ∧ u = s.reading ∧ a ∈ s.expected ∧
      w ∈ cell s a (stem s a) ∧
      ∀ ts, o = some ts → ∃ v, marked s a = some v ∧ contour v = ts := by
  have h : a ∈ recover r c u s w o ↔ (a,w) ∈ citations r c u s ∧ compatible s a o = true := by
    unfold recover
    simp only [List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨⟨_,_⟩,⟨hp,rfl,ho⟩,rfl⟩
      exact ⟨hp,ho⟩
    · exact fun h => ⟨(a,w),⟨h.1,rfl,h.2⟩,rfl⟩
  rw [h,citation_iff,choices_exact,compatible_iff]
  split
  · rename_i hc
    simp [hc.1,hc.2.1,hc.2.2,and_assoc]
  · rename_i hc
    simp only [List.not_mem_nil,false_and,false_iff]
    exact fun h => hc ⟨h.1,h.2.1,h.2.2.1⟩

def resolve (s : Site) (w : String) (p : Option Pattern := none) :=
  recover .vedic .loc s.reading s w p

theorem stream_inverse :
    resolve .srotas "srotyaḥ" = [.«ḍyat»,.«ḍya»] ∧
    resolve .srotas "srotyaḥ" (some [.low,.svarita]) = [.«ḍyat»] ∧
    resolve .srotas "srotyaḥ" (some [.low,.udatta]) = [.«ḍya»] ∧
    resolve .srotas "srotyaḥ" (some [.udatta,.low]) = [] ∧
    resolve .srotas "srotasyaḥ" = [.yat] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem front_inverse :
    resolve .agra "agriyam" = [.gha,.ghan] ∧
    resolve .agra "agriyam" (some [.low,.low,.udatta]) = [.gha] ∧
    resolve .agra "agriyam" (some [.udatta,.low,.low]) = [.ghan] ∧
    resolve .agra "agrīyam" = [.cha] ∧
    resolve .agra "agrīyam" (some [.udatta,.low,.low]) = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-!
## What even a marked stem leaves open

The Nyāsa ad 114 lists the karmadhāraya analysis for each member
and also a possessive bahuvrīhi for nuta. The numbers are identifiers
for the modifier's locus, its head's locus and a possible external
possessor. In the possessive paraphrase the two inner terms still
describe the same thing. The genitive belongs to that possessor, quite
separate from the locative governing the derivative. The two analyses
are parallel. Neither requires a prior derivation of the other.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.114.htm
* [Kāśikā heading 2.1.58](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.57.htm)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.24.htm
-/

inductive Origin where | karmadharaya | bahuvrihi
  deriving DecidableEq, Repr

def modifier (m : Member) (x y : Nat) :=
  B021.specialModifier (B021.word "samāna" x) (B021.word (spell m.slp) y)

def possible (m : Member) (x y owner : Nat) : Origin → Bool
  | .karmadharaya => (modifier m x y).isSome
  | .bahuvrihi =>
    decide (m = .nuta ∧ x = y ∧
      B023.analyze (.description [x,y] owner .gen) = some (.bahuvrihi,.optional))

-- coverage: 2.1.58 | origin_test | The sampled samāna modifier compounds require identity of the two inner loci.
-- coverage: 2.2.24 | origin_test | The second reading of sanuta requires a distinct external possessor in the genitive description.
-- connects: Panini.Batch.B021 | Panini.Batch.B023 | origin_test | Shared internal loci and a separate owner give parallel analyses of samāna plus nuta.
theorem origin_test (m : Member) (x y owner : Nat) (k : Origin) :
    possible m x y owner k = true ↔
      x = y ∧ (k = .karmadharaya ∨ (m = .nuta ∧ owner ≠ x)) := by
  cases k with
  | karmadharaya =>
    rw [possible,modifier,B021.specialModifier,B021.offer_exists]
    have h : "samāna" ∈ B021.initialModifiers := by decide
    simp [B021.word,h]
  | bahuvrihi =>
    simp only [possible,decide_eq_true_eq,B023.external_description]
    by_cases h : x = y
    · subst y
      simp
    · simp [h]

def commonWord : Member → String
  | .garbha => "sagarbhyaḥ" | .yutha => "sayūthyaḥ" | .nuta => "sanutyaḥ"

-- coverage: 4.4.114 | shared_words | The three shortened compounds keep yan and initial udātta before the nominative singular.
-- connects: Panini.Batch.B148 | Panini.Derivation.WordAccent | shared_words | The compound selection joins the n-marker accent calculation for each shortened base.
theorem shared_words (m : Member) :
    evidence (.shared m) = [(commonWord m,some [.udatta,.low,.low])] ∧
    exampleForms (.shared m) = [(.yan,commonWord m)] := by
  cases m <;> exact ⟨rfl,rfl⟩

def origins (m : Member) (x y owner : Nat) (w : String) (o : Option Pattern) :=
  [Origin.karmadharaya,.bahuvrihi].filter fun k =>
    possible m x y owner k && (resolve (.shared m) w o).contains .yan

-- connects: Panini.Batch.B023 | Panini.Derivation.WordAccent | origins_iff | An independently recovered yan licenses the two underlying parses only with the corresponding reference conditions.
theorem origins_iff (m : Member) (x y owner : Nat) (k : Origin)
    (w : String) (o : Option Pattern) :
    k ∈ origins m x y owner w o ↔
    x = y ∧ (k = .karmadharaya ∨ (m = .nuta ∧ owner ≠ x)) ∧
      w = commonWord m ∧ (o = none ∨ o = some [.udatta,.low,.low]) := by
  have h : k ∈ [Origin.karmadharaya,.bahuvrihi] := by cases k <;> decide
  have ht : trace (.shared m) .yan = some [.udatta,.low,.low] := by
    cases m <;> rfl
  have hs : citations .vedic .loc (Site.shared m).reading (.shared m) =
      [(.yan,commonWord m)] := (shared_words m).2
  have hw : (resolve (.shared m) w o).contains .yan = true ↔
      commonWord m = w ∧ compatible (.shared m) .yan o = true := by
    rw [resolve, recover, hs, List.contains_iff_mem, List.mem_map]
    simp only [List.mem_filter,List.mem_singleton,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨_,⟨rfl,hw,ho⟩,_⟩
      exact ⟨hw,ho⟩
    · exact fun h => ⟨_,⟨rfl,h⟩,rfl⟩
  have hp : compatible (.shared m) .yan o = true ↔
      o = none ∨ o = some [.udatta,.low,.low] := by
    unfold compatible
    rw [ht]
    cases o with
    | none => exact iff_of_true rfl (Or.inl rfl)
    | some ts =>
      change (some [B132.Tone.udatta,.low,.low] == some ts) = true ↔ _
      rw [beq_iff_eq]
      exact ⟨fun e => Or.inr e.symm, fun he => he.elim (by intro h; contradiction) Eq.symm⟩
  rw [origins,List.mem_filter,and_iff_right h,Bool.and_eq_true,origin_test,hw,hp,and_assoc]
  rw [eq_comm (a := commonWord m) (b := w)]

theorem ambiguity_remains :
    origins .nuta 1 1 2 "sanutyaḥ" (some [.udatta,.low,.low]) =
      [.karmadharaya,.bahuvrihi] ∧
    origins .nuta 1 1 1 "sanutyaḥ" (some [.udatta,.low,.low]) = [.karmadharaya] ∧
    origins .nuta 1 2 3 "sanutyaḥ" none = [] ∧
    origins .garbha 1 1 2 "sagarbhyaḥ" (some [.udatta,.low,.low]) = [.karmadharaya] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Panini.Derivation.VedicPlaces
