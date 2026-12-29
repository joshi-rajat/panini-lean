import Std

/-!
# Local iṭ decisions in Aṣṭādhyāyī 7.2.22–41

Text and inherited terms from rows 3301–3320 of the project's pinned
`panini-3983.json`. Examples and grammatical readings follow the Kāśikāvṛtti
on [7.2](https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः),
also [available here](https://www.ashtadhyayi.com/kashika/27).

This is a local operation on analyzed material. The lexicon supplies the
root, sense, prefix and the allomorphs on either side of an iṭ decision.
No general parsing, accent, sandhi, or generation of complete verbal systems
is attempted. Alternative lists describe allowed paths, in display order.
-/

namespace Panini.Batch.B166

inductive Augment where
  | zero | i | longI
  deriving DecidableEq

/-- Surface contribution of iṭ after removing its indicatory consonant. -/
def Augment.vowel : Augment → String
  | .zero => ""
  | .i => "i"
  | .longI => "ī"

def joinAt (stem : String) (aug : Augment) (tail : String) : String :=
  stem ++ aug.vowel ++ tail

/-! ## Niṣṭhā, restricted to kta

The lexicon gives a stem and a local realization of kta for the unaugmented
branch, and a stem before -ita for the augmented branch. For example, the
change of the ending after ṣ and the stem alternations in causatives are
supplied here. The decision about the licensed branch is independent of them.
See also the Kāśikā on [7.2.27](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.27.htm)
and [7.2.28](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.28.htm).
-/

structure KtaPair where
  plain : String
  ending : String
  beforeI : String

def realize (pair : KtaPair) (aug : Augment) : String :=
  match aug with
  | .zero => joinAt pair.plain .zero pair.ending
  | other => joinAt pair.beforeI other "ta"

inductive KashSense where
  | suffering | hardToEnter | rubbing
  deriving DecidableEq

inductive GhushPrefix where
  | bare | ava | sam
  deriving DecidableEq

inductive ArdPrefix where
  | bare | sam | ni | vi | abhi
  deriving DecidableEq

inductive Causative where
  | dam | sham | pur | das | spash | chad | jnap
  deriving DecidableEq

inductive HrshRoot where
  | alika | tushti
  deriving DecidableEq

inductive Subject where
  | headHair | bodyHair | person
  deriving DecidableEq

/-- Only the named lexical entries are in scope. The am entry is the motion
root. The two hṛṣ readings outside a hair context are the ordinary personal
examples, excluding the supplementary cases of surprise and impact. -/
inductive KtaInput where
  | kash (sense : KashSense)
  | ghush (pre : GhushPrefix) (proclamation : Bool)
  | ard (pre : ArdPrefix) (nearby : Bool)
  | vrtNic (study : Bool)
  | caus (root : Causative)
  | rush | am | tvar | aSvan
  | hrsh (root : HrshRoot) (subject : Subject)
  | cay (apa : Bool)
  deriving DecidableEq

def causativePair : Causative → KtaPair
  | .dam  => ⟨"dān", "ta", "dam"⟩
  | .sham  => ⟨"śān", "ta", "śam"⟩
  | .pur  => ⟨"pūr", "ṇa", "pūr"⟩
  | .das  => ⟨"das", "ta", "dās"⟩
  | .spash => ⟨"spaṣ", "ṭa", "spāś"⟩
  | .chad => ⟨"chan", "na", "chād"⟩
  | .jnap => ⟨"jñap", "ta", "jñap"⟩

def ardPre : ArdPrefix → String
  | .bare => ""
  | .sam => "sam"
  | .ni => "ny"
  | .vi => "vy"
  | .abhi => "abhy"

def ghushPre : GhushPrefix → String
  | .bare => ""
  | .ava => "ava"
  | .sam => "saṅ"

def ktaPair : KtaInput → KtaPair
  | .kash _ => ⟨"kaṣ", "ṭa", "kaṣ"⟩
  | .ghush pre _ =>
      let stem := ghushPre pre ++ "ghuṣ"
      ⟨stem, "ṭa", stem⟩
  | .ard pre _ => ⟨ardPre pre ++ "ar", "ṇa", ardPre pre ++ "ard"⟩
  | .vrtNic _ => ⟨"vṛt", "ta", "vart"⟩
  | .caus r => causativePair r
  | .rush => ⟨"ruṣ", "ṭa", "ruṣ"⟩
  | .am => ⟨"ān", "ta", "am"⟩
  | .tvar => ⟨"tūr", "ṇa", "tvar"⟩
  | .aSvan => ⟨"āsvān", "ta", "āsvan"⟩
  | .hrsh _ _ => ⟨"hṛṣ", "ṭa", "hṛṣ"⟩
  | .cay apa =>
      let p := if apa then "apa" else ""
      ⟨p ++ "ci", "ta", p ++ "cāy"⟩

/-- In 7.2.26 use the reading excluding vartita in the study context.
The Kāśikā also reports another view allowing it. In 7.2.30 use its
derivation from apa + cāy, with ci replacing cāy on the bare branch. -/
def ktaChoices : KtaInput → List Augment
  | .kash .rubbing => [.i]
  | .kash _ => [.zero]
  | .ghush .sam _ => [.zero, .i]
  | .ghush _ proclamation => if proclamation then [.i] else [.zero]
  | .ard .bare _ => [.i]
  | .ard .abhi nearby => if nearby then [.zero] else [.i]
  | .ard _ _ => [.zero]
  | .vrtNic study => if study then [.zero] else [.i]
  | .caus _ | .rush | .am | .tvar | .aSvan => [.zero, .i]
  | .hrsh .alika .person => [.zero]
  | .hrsh .tushti .person => [.i]
  | .hrsh _ _ => [.zero, .i]
  | .cay apa => if apa then [.zero, .i] else [.i]

def ktaForms (x : KtaInput) : List String :=
  (ktaChoices x).map (realize (ktaPair x))

-- coverage: 7.2.22 | kash_senses | The two marked kaṣ senses take bare kta, contrasting with rubbing gold.
theorem kash_senses (s : KashSense) :
    (ktaForms (.kash s) = ["kaṣṭa"] ↔ s = .suffering ∨ s = .hardToEnter) ∧
    (ktaForms (.kash s) = ["kaṣita"] ↔ s = .rubbing) := by
  cases s <;> decide

-- coverage: 7.2.23 | ghush_block | Obligatory absence of iṭ for non-proclamatory ghuṣ outside the sam exception, among three prefix choices.
theorem ghush_block (pre : GhushPrefix) (declared : Bool) :
    (ktaChoices (.ghush pre declared) = [.zero] ↔
      pre ≠ .sam ∧ declared = false) := by
  cases pre <;> cases declared <;> decide

example : ktaForms (.ghush .bare false) = ["ghuṣṭa"] ∧
    ktaForms (.ghush .ava true) = ["avaghuṣita"] := by decide

-- coverage: 7.2.24 | ard_three | Sam, ni and vi block iṭ with ard in either modeled sense, unlike unprefixed ard.
theorem ard_three (nearby : Bool) :
    ktaForms (.ard .sam nearby) = ["samarṇa"] ∧
    ktaForms (.ard .ni nearby) = ["nyarṇa"] ∧
    ktaForms (.ard .vi nearby) = ["vyarṇa"] ∧
    ktaForms (.ard .bare nearby) = ["ardita"] := by
  cases nearby <;> decide

-- coverage: 7.2.25 | ard_abhi | Abhi with ard adds proximity as a condition for the same niṣṭhā inhibition.
theorem ard_abhi (nearby : Bool) :
    (ktaForms (.ard .abhi nearby) = ["abhyarṇa"] ↔ nearby = true) ∧
    (ktaForms (.ard .abhi nearby) = ["abhyardita"] ↔ nearby = false) := by
  cases nearby <;> decide

-- coverage: 7.2.26 | study_vrt | Causative vṛt takes the special bare stem for study under the restrictive reading of the Kāśikā.
theorem study_vrt (study : Bool) :
    ktaForms (.vrtNic study) = [if study then "vṛtta" else "vartita"] := by
  cases study <;> decide

-- coverage: 7.2.27 | causative_doublets | All seven listed ṇi entries yield distinct unaugmented and augmented kta stems.
theorem causative_doublets (r : Causative) :
    ktaForms (.caus r) =
      [realize (causativePair r) .zero, realize (causativePair r) .i] ∧
    realize (causativePair r) .zero ≠ realize (causativePair r) .i := by
  cases r <;> decide

example : ktaForms (.caus .dam) = ["dānta", "damita"] ∧
    ktaForms (.caus .spash) = ["spaṣṭa", "spāśita"] := by decide

-- coverage: 7.2.28 | five_doublets | Both kta paths for the five entries, with sam overriding the ghuṣ prohibition in either sense.
theorem five_doublets (declared : Bool) :
    ktaForms .rush = ["ruṣṭa", "ruṣita"] ∧
    ktaForms .am = ["ānta", "amita"] ∧
    ktaForms .tvar = ["tūrṇa", "tvarita"] ∧
    ktaForms (.ghush .sam declared) = ["saṅghuṣṭa", "saṅghuṣita"] ∧
    ktaForms .aSvan = ["āsvānta", "āsvanita"] := by
  cases declared <;> decide

-- coverage: 7.2.29 | hair_doublets | Both hṛṣ entries have a doublet with head or body hair, against distinct personal defaults.
theorem hair_doublets (r : HrshRoot) (s : Subject) :
    (ktaForms (.hrsh r s) = ["hṛṣṭa", "hṛṣita"] ↔ s ≠ .person) ∧
    ktaForms (.hrsh .alika .person) = ["hṛṣṭa"] ∧
    ktaForms (.hrsh .tushti .person) = ["hṛṣita"] := by
  cases r <;> cases s <;> decide

-- coverage: 7.2.30 | apa_cay | Apa licenses ci and suppresses iṭ together on one kta path, retaining the regular path.
theorem apa_cay :
    ktaForms (.cay true) = ["apacita", "apacāyita"] ∧
    ktaForms (.cay false) = ["cāyita"] ∧
    "apaciita" ∉ ktaForms (.cay true) ∧ "apacāyta" ∉ ktaForms (.cay true) := by
  decide

/-! ## Vedic prescriptions in 7.2.31–34

The hvar fragment distinguishes ordinary occurrences, including negative
forms, from the two specific frames cited by the Kāśikā. The plural
exception is the cited a-pari- form only. No general ban on hru after pari
is inferred. A citation stem stops before case inflection.
-/

inductive Register where
  | classical | vedic
  deriving DecidableEq

inductive HvarFrame where
  | ordinary (negative : Bool)
  | negPariPlural
  | soma (vi : Bool)
  deriving DecidableEq

def hvarPre : HvarFrame → String
  | .ordinary neg => if neg then "a" else ""
  | .negPariPlural => "apari"
  | .soma vi => if vi then "vi" else ""

def hvarChange : Register → HvarFrame → String × Augment
  | .classical, _ => ("hvṛ", .zero)
  | .vedic, .negPariPlural => ("hvṛ", .zero)
  | .vedic, .soma _ => ("hvar", .i)
  | .vedic, .ordinary _ => ("hru", .zero)

def hvarKta (reg : Register) (frame : HvarFrame) : String :=
  let change := hvarChange reg frame
  hvarPre frame ++ joinAt change.1 change.2 "ta"

-- coverage: 7.2.31 | hvar_vedic | Ordinary Vedic hvar before kta substitutes hru, with or without negation.
theorem hvar_vedic (neg : Bool) :
    hvarKta .vedic (.ordinary neg) = (if neg then "a" else "") ++ "hruta" ∧
    hvarKta .classical (.ordinary neg) = (if neg then "a" else "") ++ "hvṛta" := by
  cases neg <;> decide

-- coverage: 7.2.32 | apari_preserves | The cited Vedic negative pari plural retains hvṛ in contrast with plain negative hvar.
theorem apari_preserves :
    hvarKta .vedic .negPariPlural = "aparihvṛta" ∧
    hvarKta .vedic .negPariPlural ≠ "aparihruta" ∧
    hvarKta .vedic (.ordinary true) = "ahruta" := by decide

-- coverage: 7.2.33 | soma_gradation | In the cited Soma frames only Vedic hvar receives both guṇa and iṭ, including vi.
theorem soma_gradation (reg : Register) (frame : HvarFrame) :
    (hvarChange reg frame = ("hvar", .i) ↔
      reg = .vedic ∧ (frame = .soma true ∨ frame = .soma false)) ∧
    hvarKta .vedic (.soma true) = "vihvarita" ∧
    hvarKta .vedic (.soma false) = "hvarita" := by
  cases reg <;> cases frame <;> simp [hvarChange, hvarKta, hvarPre, joinAt, Augment.vowel]
  all_goals rename_i b; cases b <;> decide

/-! For 7.2.34 we first model the opening six kta entries. The two
directions of exception are distinct. E.g. Vedic gras gains iṭ while
vi + kas loses it. For other prefixes the local rule leaves a supplied
decision untouched. The last section returns to agent nouns and finite verbs
in this list after defining the classical iṭ length rules. -/

inductive VedicRoot where
  | gras | skabh | stabh | cat | kas
  deriving DecidableEq

inductive Upasarga where
  | bare | vi | ud | other
  deriving DecidableEq

def vedicKta (reg : Register) (r : VedicRoot) (pre : Upasarga)
    (prior : Augment) : Augment :=
  match reg, r, pre with
  | .vedic, .gras, .bare | .vedic, .skabh, .vi
  | .vedic, .stabh, .bare | .vedic, .stabh, .ud => .i
  | .vedic, .cat, .bare | .vedic, .kas, .vi => .zero
  | _, _, _ => prior

-- coverage: 7.2.34 | vedic_overrides | The six opening kta examples override ordinary iṭ choices in opposite directions in their cited Vedic frames.
theorem vedic_overrides (prior : Augment) :
    vedicKta .vedic .gras .bare prior = .i ∧
    vedicKta .vedic .skabh .vi prior = .i ∧
    vedicKta .vedic .stabh .bare prior = .i ∧
    vedicKta .vedic .stabh .ud prior = .i ∧
    vedicKta .vedic .cat .bare prior = .zero ∧
    vedicKta .vedic .kas .vi prior = .zero ∧
    vedicKta .vedic .stabh .vi prior = prior ∧
    vedicKta .vedic .kas .bare prior = prior := by
  cases prior <;> decide

theorem classical_preserves (r : VedicRoot) (pre : Upasarga) (prior : Augment) :
    vedicKta .classical r pre prior = prior := by rfl

example :
    realize ⟨"gras", "ta", "gras"⟩ (vedicKta .vedic .gras .bare .zero) = "grasita" ∧
    realize ⟨"gras", "ta", "gras"⟩ (vedicKta .classical .gras .bare .zero) = "grasta" ∧
    realize ⟨"vikas", "ta", "vikas"⟩ (vedicKta .vedic .kas .vi .i) = "vikasta" ∧
    realize ⟨"vikas", "ta", "vikas"⟩ (vedicKta .classical .kas .vi .i) = "vikasita" := by
  decide

/-! ## Ordinary iṭ, its restrictions, and its length

For [7.2.35](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm)
the suffix is segmented into IAST sound tokens after marker removal. An
aspirated stop occupies one token. The default does not settle cases with
other prohibitions. In 7.2.36 the source of ātmanepada is supplied by a
separate voice analysis. The supplementary rule for agent-denoting kṛt
with kram is outside this model.
-/

inductive SuffixClass where
  | ardha | sarva
  deriving DecidableEq

/-- The val pratyāhāra from v through the last h, without the markers. -/
def valSounds : List String :=
  ["v","r","l","ñ","m","ṅ","ṇ","n","jh","bh","gh","ḍh","dh","j","b","g","ḍ","d",
   "kh","ph","ch","ṭh","th","c","ṭ","t","k","p","ś","ṣ","s","h"]

def valadi : List String → Bool
  | [] => false
  | first :: _ => valSounds.contains first

def place (aug : Augment) (suffix : List String) : List String :=
  match aug with
  | .zero => suffix
  | .i => "i" :: suffix
  | .longI => "ī" :: suffix

def usualIt (kind : SuffixClass) (suffix : List String) : Augment :=
  if kind = .ardha ∧ valadi suffix = true then .i else .zero

-- coverage: 7.2.35 | default_insertion | The default prefixes i to an arbitrary tokenized suffix exactly for ārdhadhātuka and a val onset.
theorem default_insertion (kind : SuffixClass) (suffix : List String) :
    place (usualIt kind suffix) suffix = "i" :: suffix ↔
      kind = .ardha ∧ valadi suffix = true := by
  unfold usualIt
  split
  · simp [place, *]
  · simp [place, *]

example :
    usualIt .ardha ["t","u","m"] = .i ∧
    usualIt .ardha ["v","a"] = .i ∧
    usualIt .ardha ["y","a"] = .zero ∧
    usualIt .ardha ["a","n","ī","y","a"] = .zero ∧
    usualIt .sarva ["t","e"] = .zero ∧ usualIt .ardha [] = .zero := by decide

/-- The original lexical root and any relevant markers, before substitution
or strengthening. Distinct vṛ entries retain their markers ṅ and ñ. -/
structure Lexeme where
  base : String
  marker : String
  deriving DecidableEq

inductive MiddleCause where
  | noMiddle | thisRoot | elsewhere
  deriving DecidableEq

def restrictedIt (r : Lexeme) (cause : MiddleCause) (kind : SuffixClass)
    (suffix : List String) : Augment :=
  if (r.base = "snu" ∨ r.base = "kram") ∧ cause = .thisRoot then .zero
  else usualIt kind suffix

-- coverage: 7.2.36 | middle_source | Only snu and kram as the actual cause of ātmanepada block the eligible default in this local step.
theorem middle_source (r : Lexeme) (cause : MiddleCause) (suffix : List String)
    (eligible : valadi suffix = true) :
    restrictedIt r cause .ardha suffix = .zero ↔
      (r.base = "snu" ∨ r.base = "kram") ∧ cause = .thisRoot := by
  simp [restrictedIt, usualIt, eligible]

example : restrictedIt ⟨"snu", ""⟩ .elsewhere .ardha ["t","ṛ"] = .i ∧
    restrictedIt ⟨"snu", ""⟩ .thisRoot .ardha ["s","y","a"] = .zero ∧
    restrictedIt ⟨"kram", ""⟩ .noMiddle .ardha ["t","u","m"] = .i := by decide

/-! ## Length is conditional on a granted augment

See the Kāśikā on [7.2.37](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.37.htm),
[7.2.38](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.38.htm)
and [7.2.41](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.41.htm).
Here liṅ and sic refer to the **length** of iṭ when present. Optional
absence in further environments such as 7.2.42 is a separate operation.
The source distinction excludes ciṇvat iṭ from the grah prescription.
-/

inductive Source where
  | ordinary | cinvat
  deriving DecidableEq

inductive Environment where
  | other | lit | ling | sicParasmai | sicAtmane | san
  deriving DecidableEq

def vrFamily (r : Lexeme) : Bool :=
  (r.base == "vṛ" && (r.marker == "ṅ" || r.marker == "ñ")) ||
    r.base.toList.getLast? == some 'ṝ'

def lengths (r : Lexeme) (env : Environment) (src : Source) : List Augment :=
  if src = .cinvat ∨ env = .lit then [.i]
  else if vrFamily r then
    if env = .ling ∨ env = .sicParasmai then [.i] else [.i, .longI]
  else if r.base = "grah" then [.longI]
  else [.i]

theorem lengths_keep_it (r : Lexeme) (env : Environment) (src : Source) :
    .zero ∉ lengths r env src ∧ lengths r env src ≠ [] := by
  unfold lengths
  split
  · decide
  split
  · split <;> decide
  · split <;> decide

-- coverage: 7.2.37 | grah_length | An existing grah iṭ lengthens exactly for the ordinary source outside liṭ.
theorem grah_length (env : Environment) (src : Source) (marker : String) :
    lengths ⟨"grah", marker⟩ env src = [.longI] ↔
      src = .ordinary ∧ env ≠ .lit := by
  have noVr : vrFamily ⟨"grah", marker⟩ = false := by rfl
  cases env <;> cases src <;> simp [lengths, noVr]

-- coverage: 7.2.38 | vr_length | Vṛṅ, vṛñ and lexical ṝ-final roots allow both lengths outside liṭ and the two later exclusions.
theorem vr_length (r : Lexeme) (env : Environment) (vr : vrFamily r = true) :
    (lengths r env .ordinary = [.i, .longI] ↔
      env ≠ .lit ∧ env ≠ .ling ∧ env ≠ .sicParasmai) ∧
    lengths r .lit .ordinary = [.i] := by
  cases env <;> simp [lengths, vr]

example : vrFamily ⟨"vṛ", "ṅ"⟩ = true ∧ vrFamily ⟨"vṛ", "ñ"⟩ = true ∧
    vrFamily ⟨"tṝ", ""⟩ = true ∧ vrFamily ⟨"stṝ", ""⟩ = true ∧
    vrFamily ⟨"kṛ", ""⟩ = false ∧ vrFamily ⟨"hṛ", ""⟩ = false := by decide

-- coverage: 7.2.39 | ling_short | Liṅ eliminates the long alternative for existing ordinary iṭ in the vṛ and ṝ class.
theorem ling_short (r : Lexeme) (vr : vrFamily r = true) (tail : List String) :
    (lengths r .ling .ordinary).map (fun a => place a tail) = ["i" :: tail] ∧
    .longI ∈ lengths r .other .ordinary := by
  simp [lengths, vr, place]

-- coverage: 7.2.40 | sic_voice | Sic eliminates long iṭ in parasmaipada but retains the length choice in ātmanepada for the vṛ and ṝ class.
theorem sic_voice (r : Lexeme) (vr : vrFamily r = true) (tail : List String) :
    (lengths r .sicParasmai .ordinary).map (fun a => place a tail) = ["i" :: tail] ∧
    (lengths r .sicAtmane .ordinary).map (fun a => place a tail) =
      ["i" :: tail, "ī" :: tail] := by
  simp [lengths, vr, place]

/-- The local san rule replaces the earlier prohibition for the named
class, leaving other roots to their previously established alternatives.
Reduplication and later ṣatva are outside this affix operation. -/
def sanChoices (r : Lexeme) (prior : List Augment) : List Augment :=
  if vrFamily r then .zero :: lengths r .san .ordinary else prior

-- coverage: 7.2.41 | san_three | Optional insertion plus the independent length choice yields three distinct san onsets for lexical vṛṅ, vṛñ and ṝ-final roots.
theorem san_three (r : Lexeme) (vr : vrFamily r = true) (tail : List String) :
    (sanChoices r [.zero]).map (fun a => place a ("s" :: tail)) =
      ["s" :: tail, "i" :: "s" :: tail, "ī" :: "s" :: tail] ∧
    ((sanChoices r [.zero]).map (fun a => place a ("s" :: tail))).Nodup := by
  simp [sanChoices, vr, lengths, place]

theorem san_outside (r : Lexeme) (vr : vrFamily r = false) (prior : List Augment) :
    sanChoices r prior = prior := by simp [sanChoices, vr]

example : sanChoices ⟨"kṛ", ""⟩ [.zero] = [.zero] ∧
    sanChoices ⟨"hṛ", ""⟩ [.zero] = [.zero] ∧
    sanChoices ⟨"tṝ", ""⟩ [.zero] = [.zero, .i, .longI] := by decide

/-! ## Composition and further examples of 7.2.34

This combines only 7.2.35–40. For suffixes subject to further insertion or
blocking rules the result is provisional. Length selection cannot turn a
blocked decision into an augmented one, even for grah.
-/

def ordinaryPaths (r : Lexeme) (cause : MiddleCause) (kind : SuffixClass)
    (suffix : List String) (env : Environment) : List Augment :=
  match restrictedIt r cause kind suffix with
  | .i => lengths r env .ordinary
  | _ => [.zero]

theorem absence_iff (r : Lexeme) (cause : MiddleCause) (kind : SuffixClass)
    (suffix : List String) (env : Environment) :
    .zero ∈ ordinaryPaths r cause kind suffix env ↔
    (r.base = "snu" ∨ r.base = "kram") ∧ cause = .thisRoot ∨
    ¬ (kind = .ardha ∧ valadi suffix = true) := by
  by_cases block : (r.base = "snu" ∨ r.base = "kram") ∧ cause = .thisRoot
  · simp [ordinaryPaths, restrictedIt, block]
  · by_cases eligible : kind = .ardha ∧ valadi suffix = true
    · simp [ordinaryPaths, restrictedIt, block, usualIt, eligible, (lengths_keep_it r env .ordinary).1]
    · simp [ordinaryPaths, restrictedIt, block, usualIt, eligible]

example : ordinaryPaths ⟨"grah", ""⟩ .noMiddle .ardha ["t","u","m"] .other = [.longI] ∧
    ordinaryPaths ⟨"grah", ""⟩ .noMiddle .ardha ["y","a"] .other = [.zero] ∧
    ordinaryPaths ⟨"grah", ""⟩ .noMiddle .ardha ["v","a"] .lit = [.i] := by decide

/-- The selected agent noun entries have distinct grammatical operations
in the Vedic list. The first three lack an intervening vowel, while the
last three use uṭ or ūṭ in place of iṭ or its long counterpart.
The feminine varūtrī and case inflection are not covered. -/
inductive AgentRoot where
  | viShas | shams | shaas | cross | vrNg | vrNy
  deriving DecidableEq

def agentLexeme : AgentRoot → Lexeme
  | .viShas => ⟨"śas",""⟩
  | .shams => ⟨"śaṃs",""⟩
  | .shaas => ⟨"śās",""⟩
  | .cross => ⟨"tṝ",""⟩
  | .vrNg => ⟨"vṛ","ṅ"⟩
  | .vrNy => ⟨"vṛ","ñ"⟩

def agentStem : AgentRoot → String
  | .viShas => "viśas"
  | .shams => "śaṃs"
  | .shaas => "śās"
  | .cross => "tar"
  | .vrNg | .vrNy => "var"

def uVowel : Augment → String
  | .zero => ""
  | .i => "u"
  | .longI => "ū"

def agentForms (reg : Register) (root : AgentRoot) : List String :=
  let r := agentLexeme root
  let usual := ordinaryPaths r .noMiddle .ardha ["t","ṛ"] .other
  let vowels := match reg with
    | .classical => usual.map Augment.vowel
    | .vedic => if vrFamily r then usual.map uVowel else [""]
  vowels.map fun v => agentStem root ++ v ++ "tṛ"

theorem agent_vowels (root : AgentRoot) :
    (agentForms .vedic root).length = (agentForms .classical root).length ∧
    ∀ form ∈ agentForms .vedic root, form ∉ agentForms .classical root := by
  cases root <;> decide

theorem agent_examples :
    agentForms .vedic .viShas = ["viśastṛ"] ∧
    agentForms .vedic .shams = ["śaṃstṛ"] ∧ agentForms .vedic .shaas = ["śāstṛ"] ∧
    agentForms .vedic .cross = ["tarutṛ","tarūtṛ"] ∧
    agentForms .classical .cross = ["taritṛ","tarītṛ"] ∧
    agentForms .vedic .vrNg = ["varutṛ","varūtṛ"] ∧
    agentForms .vedic .vrNy = agentForms .vedic .vrNg ∧
    agentForms .classical .vrNg = ["varitṛ","varītṛ"] := by decide

/-- One Kāśikā analysis for the five cited tip forms replaces the vowel
of śap with i. The input already includes any prefix and junction changes.
This models the short-vowel examples only, without the additional long
variant mentioned in the commentary. -/
def tipBases : List String := ["ujjval","kṣar","kṣam","vam","am"]

def tipForm (reg : Register) (stem : String) : String :=
  stem ++ (if reg = .vedic ∧ stem ∈ tipBases then "i" else "a") ++ "ti"

theorem tip_examples :
    tipBases.map (tipForm .vedic) =
      ["ujjvaliti","kṣariti","kṣamiti","vamiti","amiti"] ∧
    tipBases.map (tipForm .classical) =
      ["ujjvalati","kṣarati","kṣamati","vamati","amati"] := by decide

theorem outside_tip (stem : String) (other : stem ∉ tipBases) :
    tipForm .vedic stem = tipForm .classical stem := by simp [tipForm, other]

end Panini.Batch.B166
