import Std

/-!
# Local substitutions in Aṣṭādhyāyī 7.3.104–120 and 7.4.1–3

Text keyed to the pinned sutraani/data.txt at
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt .
Reading of the nominal rules follows https://sanskritvidya.com/panini/7/3 .
For the locative, compare https://ashtadhyayi.com/sutraani/7/3/116 ,
https://ashtadhyayi.com/sutraani/7.3.117 and the Kāśikā on
https://ashtadhyayi.com/sutraani/7/3/118 . In particular, short feminine
i/u optionally have nadī status before a ṅit ending (1.4.6). The resulting
ām blocks au. The two sorts of au substitution differ on the stem side.

Inputs are segmented regular non-neuter stems and selected case slots.
Lexical status (āp, pronoun, ambā sense, nadī, ordinary eligibility for ghi)
is supplied. We exclude exceptional stems, compounds, and the separate nī
clause of 7.3.116. Short unclassified i is represented by independent pati.
The records give only this block's edits relative to marker-stripped
endings. A retained segment means no edit by these rules. The outputs
precede general sandhi, lengthening and final deletion. Only a small set
of locative joins is additionally implemented below.
-/

namespace Panini.Batch.B176

inductive IU where
  | i | u
  deriving DecidableEq, Repr

def IU.short : IU → String
  | .i => "i" | .u => "u"

def IU.long : IU → String
  | .i => "ī" | .u => "ū"

def IU.guna : IU → String
  | .i => "e" | .u => "o"

inductive Gender where
  | masc | fem
  deriving DecidableEq, Repr

inductive Ap where
  | ordinary | mother | pronoun
  deriving DecidableEq, Repr

inductive Noun where
  | thematic (base : String)
  | ap (base : String) (kind : Ap)
  | nadi (base : String) (v : IU)
  | short (base : String) (v : IU) (g : Gender)
  | pati
  | vocalicR (base : String)
  deriving Repr

inductive Os where
  | gen | loc
  deriving Repr

/-- The four ṅit singular case endings. -/
inductive Ngit where
  | dat | abl | gen | loc
  deriving Repr

def Ngit.sound : Ngit → String
  | .dat => "e" | .abl | .gen => "as" | .loc => "i"

/-- The special locative substitution precedes adding an augment. -/
def Ngit.afterApOrNadi : Ngit → String
  | .loc => "ām"
  | k => k.sound

inductive Slot where
  | nom | nomDual | jas | voc
  | acc | accDual | accPlural
  | instr | os (c : Os) | ngit (k : Ngit)
  deriving Repr

def Slot.sound : Slot → String
  | .nom | .voc => "s"
  | .nomDual | .accDual => "au"
  | .jas | .accPlural => "as"
  | .acc => "am"
  | .instr => "ā"
  | .os _ => "os"
  | .ngit k => k.sound

/-- The first five sup endings in the non-neuter domain, including
the special use of nominative singular in address. -/
def Slot.strong : Slot → Bool
  | .nom | .nomDual | .jas | .voc | .acc | .accDual => true
  | _ => false

structure Form where
  base : String
  last : String
  aug : String
  ending : String
  deriving DecidableEq, Repr

def nadiForm (b last : String) (k : Ngit) : Form :=
  ⟨b, last, "ā", k.afterApOrNadi⟩

/-- Choosing the pronominal augment and shortening are a single operation.
The two ordinals are recognized on their actual pre-final spelling. -/
def apForms (b : String) (a : Ap) (k : Ngit) : List Form :=
  let regular : Form := ⟨b, "ā", "yā", k.afterApOrNadi⟩
  let pronominal : Form := ⟨b, "a", "syā", k.afterApOrNadi⟩
  match a with
  | .pronoun => [pronominal]
  | .ordinary =>
    if b == "dvitīy" || b == "tṛtīy" then [regular, pronominal] else [regular]
  | .mother => [regular]

def ghiForm (b : String) (v : IU) : Ngit → Form
  | .loc => ⟨b, "a", "", "au"⟩
  | k => ⟨b, v.guna, "", k.sound⟩

def oblique (n : Noun) (k : Ngit) : List Form :=
  match n with
  | .ap b a => apForms b a k
  | .nadi b v => [nadiForm b v.long k]
  | .short b v .masc => [ghiForm b v k]
  | .short b v .fem => [ghiForm b v k, nadiForm b v.short k]
  | .pati => [⟨"pat", "i", "", match k with | .loc => "au" | _ => k.sound⟩]
  | .vocalicR b => [⟨b, (match k with | .loc => "ar" | _ => "ṛ"), "", k.sound⟩]
  | .thematic b => [⟨b, "a", "", k.sound⟩]

/-- Compute a single local edit outside the ṅit alternations. Vocative
shortening of nadī does not feed the guṇa of original short i/u. -/
private def plain (n : Noun) (s : Slot) : Form :=
  let keep := fun b v => Form.mk b v "" s.sound
  match n, s with
  | .thematic b, .os _ => keep b "e"
  | .thematic b, _ => keep b "a"
  | .ap b .mother, .voc => keep b "a"
  | .ap b _, .os _ | .ap b _, .instr | .ap b _, .voc => keep b "e"
  | .ap b _, _ => keep b "ā"
  | .nadi b v, .voc => keep b v.short
  | .nadi b v, _ => keep b v.long
  | .short b v .masc, .instr => ⟨b, v.short, "", "nā"⟩
  | .short b v _, .voc | .short b v _, .jas => keep b v.guna
  | .short b v _, _ => keep b v.short
  | .pati, .voc | .pati, .jas => keep "pat" "e"
  | .pati, _ => keep "pat" "i"
  | .vocalicR b, _ => keep b (if s.strong then "ar" else "ṛ")

def decline (n : Noun) : Slot → List Form
  | .ngit k => oblique n k
  | s => [plain n s]

-- coverage: 7.3.104 | thematicDual | Both os cases change ordinary final a to e, unlike the nominative dual.
theorem thematicDual (b : String) (c : Os) :
    decline (.thematic b) (.os c) = [⟨b, "e", "", "os"⟩] ∧
    decline (.thematic b) .nomDual = [⟨b, "a", "", "au"⟩] := by
  exact ⟨rfl, rfl⟩

-- coverage: 7.3.105 | apInstrumentAndDual | Instrumental singular and both os slots give e for the represented āp classes.
theorem apInstrumentAndDual (b : String) (a : Ap) (c : Os) :
    decline (.ap b a) .instr = [⟨b, "e", "", "ā"⟩] ∧
    decline (.ap b a) (.os c) = [⟨b, "e", "", "os"⟩] := by
  cases a <;> exact ⟨rfl, rfl⟩

-- coverage: 7.3.106 | apAddress | Ordinary āp takes e under vocative su alone of the two singular su uses.
theorem apAddress (b : String) :
    decline (.ap b .ordinary) .voc = [⟨b, "e", "", "s"⟩] ∧
    decline (.ap b .ordinary) .nom = [⟨b, "ā", "", "s"⟩] := by
  exact ⟨rfl, rfl⟩

-- coverage: 7.3.107 | specialAddress | Vocative shortening overrides āp e for mother terms and shortens long nadī ī or ū without guṇa.
theorem specialAddress (b : String) (v : IU) :
    decline (.ap b .mother) .voc = [⟨b, "a", "", "s"⟩] ∧
    decline (.nadi b v) .voc = [⟨b, v.short, "", "s"⟩] ∧
    decline (.nadi b v) .voc ≠ decline (.short b v .fem) .voc := by
  cases v <;> exact ⟨rfl, rfl, by simp [decline, plain, IU.short, IU.guna]⟩

-- coverage: 7.3.108 | shortAddress | Vocative su triggers e or o for original short i or u across both genders.
theorem shortAddress (b : String) (v : IU) (g : Gender) :
    decline (.short b v g) .voc = [⟨b, v.guna, "", "s"⟩] ∧
    decline (.short b v g) .nom = [⟨b, v.short, "", "s"⟩] := by
  cases g <;> exact ⟨rfl, rfl⟩

-- coverage: 7.3.109 | jasAgainstShas | The nominative plural causes guṇa of short i/u while homophonous marker-stripped śas does not.
theorem jasAgainstShas (b : String) (v : IU) (g : Gender) :
    decline (.short b v g) .jas = [⟨b, v.guna, "", "as"⟩] ∧
    decline (.short b v g) .accPlural = [⟨b, v.short, "", "as"⟩] := by
  cases g <;> exact ⟨rfl, rfl⟩

-- coverage: 7.3.110 | rGradeExactly | In the selected non-neuter slots, final ṛ becomes ar exactly in a strong slot or locative singular.
theorem rGradeExactly (b : String) (s : Slot) :
    decline (.vocalicR b) s = [⟨b, "ar", "", s.sound⟩] ↔
      s.strong = true ∨ s = .ngit .loc := by
  cases s with
  | ngit k => cases k <;> simp [decline, oblique, Slot.strong, Slot.sound]
  | _ => simp [decline, plain, Slot.strong, Slot.sound]

-- coverage: 7.3.111 | ghiGrade | Masculine ghi receives guṇa for dative, ablative and genitive, with locative superseded by 7.3.119.
theorem ghiGrade (b : String) (v : IU) (k : Ngit) (h : k ≠ .loc) :
    decline (.short b v .masc) (.ngit k) = [⟨b, v.guna, "", k.sound⟩] := by
  cases k <;> first | rfl | exact (h rfl).elim

-- coverage: 7.3.112 | nadiAugment | Long nadī takes āṭ in all four ṅit slots, with none before ṭā.
theorem nadiAugment (b : String) (v : IU) (k : Ngit) :
    decline (.nadi b v) (.ngit k) = [⟨b, v.long, "ā", k.afterApOrNadi⟩] ∧
    decline (.nadi b v) .instr = [⟨b, v.long, "", "ā"⟩] := by
  exact ⟨rfl, rfl⟩

-- coverage: 7.3.113 | apAugment | Non-ordinal ordinary āp keeps ā and inserts yāṭ for every ṅit slot.
theorem apAugment (b : String) (k : Ngit) (h₂ : b ≠ "dvitīy") (h₃ : b ≠ "tṛtīy") :
    decline (.ap b .ordinary) (.ngit k) = [⟨b, "ā", "yā", k.afterApOrNadi⟩] := by
  simp [decline, oblique, apForms, h₂, h₃]

-- coverage: 7.3.114 | pronounAugment | Pronominal āp couples shortening and syāṭ exclusively in the ṅit series.
theorem pronounAugment (b : String) (k : Ngit) :
    decline (.ap b .pronoun) (.ngit k) = [⟨b, "a", "syā", k.afterApOrNadi⟩] ∧
    decline (.ap b .pronoun) .instr = [⟨b, "e", "", "ā"⟩] := by
  exact ⟨rfl, rfl⟩

-- coverage: 7.3.115 | ordinalPair | Exactly the regular and pronominal paired edits for dvitīyā and tṛtīyā in every ṅit slot.
theorem ordinalPair (b : String) (k : Ngit) (h : b = "dvitīy" ∨ b = "tṛtīy") :
    decline (.ap b .ordinary) (.ngit k) =
      [⟨b, "ā", "yā", k.afterApOrNadi⟩, ⟨b, "a", "syā", k.afterApOrNadi⟩] := by
  rcases h with rfl | rfl <;> rfl

-- coverage: 7.3.116 | locativeAm | Every result for āp and long nadī has locative ām even across different augment choices.
theorem locativeAm (b : String) (a : Ap) (v : IU) :
    (∀ f ∈ decline (.ap b a) (.ngit .loc), f.ending = "ām") ∧
    decline (.nadi b v) (.ngit .loc) = [⟨b, v.long, "ā", "ām"⟩] := by
  refine ⟨?_, rfl⟩
  cases a <;> simp [decline, oblique, apForms, Ngit.afterApOrNadi]
  split <;> simp

-- coverage: 7.3.117 | shortFeminineLocative | The optional nadī branch on feminine short i/u keeps its vowel and gets ām with āṭ against the ghi branch.
theorem shortFeminineLocative (b : String) (v : IU) :
    decline (.short b v .fem) (.ngit .loc) =
      [⟨b, "a", "", "au"⟩, ⟨b, v.short, "ā", "ām"⟩] := by
  rfl

-- coverage: 7.3.118 | patiLocative | Independent pati has au substitution without simultaneous i to a replacement.
theorem patiLocative :
    decline .pati (.ngit .loc) = [⟨"pat", "i", "", "au"⟩] ∧
    decline .pati (.ngit .loc) ≠ decline (.short "pat" .i .masc) (.ngit .loc) := by
  decide

-- coverage: 7.3.119 | ghiLocative | Masculine ghi i/u changes to a together with locative au, excluding a regular guṇa variant.
theorem ghiLocative (b : String) (v : IU) :
    decline (.short b v .masc) (.ngit .loc) = [⟨b, "a", "", "au"⟩] ∧
    ⟨b, v.guna, "", "au"⟩ ∉ decline (.short b v .masc) (.ngit .loc) := by
  refine ⟨rfl, ?_⟩
  cases v <;> simp [decline, oblique, ghiForm, IU.guna]

-- coverage: 7.3.120 | instrumentalGender | In the regular i/u sample ṭā gives nā for masculine ghi but remains ā for feminine stems.
theorem instrumentalGender (b : String) (v : IU) :
    decline (.short b v .masc) .instr = [⟨b, v.short, "", "nā"⟩] ∧
    decline (.short b v .fem) .instr = [⟨b, v.short, "", "ā"⟩] ∧
    decline .pati .instr = [⟨"pat", "i", "", "ā"⟩] := by
  exact ⟨rfl, rfl, rfl⟩

/-!
Only the locative joins needed for these examples are included. In
particular āṭ + ām coalesces and a preceding i/ī or u/ū becomes y or v
(compare 6.1.90 and 6.1.77 in the derivation for 7.3.117 cited above).
For ordinary ghi we join a + au by 6.1.88. A missing case returns none.
-/

def joinLocative : Form → Option String
  | ⟨b, "i", "", "au"⟩ => some (b ++ "yau")
  | ⟨b, "a", "", "au"⟩ => some (b ++ "au")
  | ⟨b, "i", "ā", "ām"⟩ | ⟨b, "ī", "ā", "ām"⟩ => some (b ++ "yām")
  | ⟨b, "u", "ā", "ām"⟩ | ⟨b, "ū", "ā", "ām"⟩ => some (b ++ "vām")
  | ⟨b, "ā", "yā", "ām"⟩ => some (b ++ "āyām")
  | ⟨b, "a", "syā", "ām"⟩ => some (b ++ "asyām")
  | _ => none

def locatives (n : Noun) : Option (List String) :=
  (decline n (.ngit .loc)).mapM joinLocative

theorem feminineLocatives (b : String) :
    locatives (.short b .i .fem) = some [b ++ "au", b ++ "yām"] ∧
    locatives (.short b .u .fem) = some [b ++ "au", b ++ "vām"] := by
  exact ⟨rfl, rfl⟩

theorem locativeExamples :
    locatives (.short "mat" .i .fem) = some ["matau", "matyām"] ∧
    locatives (.nadi "nad" .i) = some ["nadyām"] ∧
    locatives (.short "har" .i .masc) = some ["harau"] ∧
    locatives .pati = some ["patyau"] ∧
    locatives (.ap "lat" .ordinary) = some ["latāyām"] ∧
    locatives (.ap "sarv" .pronoun) = some ["sarvasyām"] ∧
    locatives (.ap "dvitīy" .ordinary) = some ["dvitīyāyām", "dvitīyasyām"] ∧
    locatives (.ap "tṛtīy" .ordinary) = some ["tṛtīyāyām", "tṛtīyasyām"] := by
  decide

/-- No combination of an unshortened āp stem with syāṭ or of a
shortened one with yāṭ arises, even under the optional ordinal rule. -/
theorem apPairing (b : String) (a : Ap) (k : Ngit) :
    ∀ f ∈ decline (.ap b a) (.ngit k),
      (f.last = "ā" ∧ f.aug = "yā") ∨ (f.last = "a" ∧ f.aug = "syā") := by
  cases a <;> simp [decline, oblique, apForms]
  split <;> simp

/-!
## The pre-ṇi penult in the caṅ environment

See https://www.ashtadhyayi.com/kashika/29 (Kāśikā 7.4.1–3),
https://ashtadhyayi.com/sutraani/7/4/2 and
https://sanskritvidya.com/panini/7/4 . For shortening e/o compare 1.1.48,
https://www.ashtadhyayi.com/sutraani/1/1/48 .

We take the stem at the shortening stage, after any preceding grade
changes, without a preverb. It is split before its long penultimate
vowel and ends in a single consonant. The model recognizes the listed
roots by their unchanged IAST spelling here, excluding homonyms.
Loss of an ak vowel before ṇi and the ṛ marker are history supplied by
the caller. The suffix list retains morphological labels even if these
are subsequently elided. Only the local stem is returned, without
reduplication, tense augment, personal ending or further operations.
-/

inductive Penult where
  | longA | longI | longU | e | o
  deriving Repr

def Penult.full : Penult → String
  | .longA => "ā" | .longI => "ī" | .longU => "ū" | .e => "e" | .o => "o"

def Penult.short : Penult → String
  | .longA => "a" | .longI | .e => "i" | .longU | .o => "u"

structure Verbal where
  onset : String
  penult : Penult
  coda : Char
  deriving Repr

def Verbal.full (r : Verbal) : String :=
  r.onset ++ r.penult.full ++ String.singleton r.coda

def Verbal.short (r : Verbal) : String :=
  r.onset ++ r.penult.short ++ String.singleton r.coda

inductive History where
  | ordinary | akLoss | rMarked
  deriving Repr

inductive Morph where
  | ni | cang | other
  deriving Repr

def optionalRoots : List String := ["bhrāj", "bhās", "bhāṣ", "dīp", "jīv", "mīl", "pīḍ"]

def shorten (r : Verbal) : History → List Morph → List String
  | .ordinary, .ni :: .cang :: _ =>
    if r.full = "śās" then [r.full]
    else if r.full ∈ optionalRoots then [r.short, r.full]
    else [r.short]
  | _, _ => [r.full]

-- coverage: 7.4.1 | requiredShortening | Unmarked nonexceptional stems before adjacent ṇi and caṅ shorten just the represented long penultimate vowel.
theorem requiredShortening (r : Verbal) (rest : List Morph)
    (hs : r.full ≠ "śās") (ho : r.full ∉ optionalRoots) :
    shorten r .ordinary (.ni :: .cang :: rest) =
      [r.onset ++ r.penult.short ++ String.singleton r.coda] := by
  simp [shorten, hs, ho, Verbal.short]

theorem noAdjacency (r : Verbal) (h : History) (rest : List Morph) :
    shorten r h [.ni] = [r.full] ∧
    shorten r h (.cang :: rest) = [r.full] ∧
    shorten r h (.ni :: .other :: .cang :: rest) = [r.full] := by
  cases h <;> exact ⟨rfl, rfl, rfl⟩

-- coverage: 7.4.2 | threeExclusions | Pre-ṇi ak loss, ṛ-marking and śās each preserve the stem even in the ṇi-caṅ context.
theorem threeExclusions (r : Verbal) (rest : List Morph) :
    shorten r .akLoss (.ni :: .cang :: rest) = [r.full] ∧
    shorten r .rMarked (.ni :: .cang :: rest) = [r.full] ∧
    shorten ⟨"ś", .longA, 's'⟩ .ordinary (.ni :: .cang :: rest) = ["śās"] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 7.4.3 | sevenAlternants | Both shortened and retained penults are obtained for each of the seven spelled roots before ṇi-caṅ.
theorem sevenAlternants (rest : List Morph) :
    let run := fun r => shorten r .ordinary (.ni :: .cang :: rest)
    run ⟨"bhr", .longA, 'j'⟩ = ["bhraj", "bhrāj"] ∧
    run ⟨"bh", .longA, 's'⟩ = ["bhas", "bhās"] ∧
    run ⟨"bh", .longA, 'ṣ'⟩ = ["bhaṣ", "bhāṣ"] ∧
    run ⟨"d", .longI, 'p'⟩ = ["dip", "dīp"] ∧
    run ⟨"j", .longI, 'v'⟩ = ["jiv", "jīv"] ∧
    run ⟨"m", .longI, 'l'⟩ = ["mil", "mīl"] ∧
    run ⟨"p", .longI, 'ḍ'⟩ = ["piḍ", "pīḍ"] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem optionalExactly (r : Verbal) (rest : List Morph) :
    (shorten r .ordinary (.ni :: .cang :: rest)).length = 2 ↔
      r.full ∈ optionalRoots := by
  by_cases hs : r.full = "śās"
  · simp [shorten, hs, optionalRoots]
  · by_cases ho : r.full ∈ optionalRoots <;> simp [shorten, hs, ho]

theorem corExample :
    shorten ⟨"c", .o, 'r'⟩ .ordinary [.ni, .cang] = ["cur"] ∧
    shorten ⟨"c", .o, 'r'⟩ .ordinary [.ni] = ["cor"] := by
  decide

end Panini.Batch.B176
