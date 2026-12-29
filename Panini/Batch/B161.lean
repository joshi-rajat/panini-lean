import Std

/-!
# Restricted suffix substitutions from Aṣṭādhyāyī 7.1.25–44

The reference for each numbered operation is the Kāśikāvṛtti ad locum in
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.25.htm
through https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.44.htm .
The notes below specify readings where the commentators differ. Inputs are
already segmented, with number, case, suffix identity and register supplied.
The operations do not infer these from a surface word. They model individual
substitutions and selected local interactions, leaving accent, general sandhi,
stem alternations and the reconstruction of Vedic distribution outside scope.
-/

namespace Panini.Batch.B161

inductive Register where
  | ordinary | vedic
  deriving DecidableEq, Repr

inductive Case where
  | nom | acc | ins | dat | abl | gen | loc
  deriving DecidableEq, Repr

inductive Count where
  | sg | du | pl
  deriving DecidableEq, Repr

/-- Distinguish the two uses of bhyas by keeping case alongside the suffix.
    Technical source names include markers. Vocatives are outside the model. -/
inductive Sup where
  | su | au | jas | am | auT | shas | TA | bhyAm | bhis | nge | bhyas | ngasi
  | ngas | os | Am | ngi | sup
  deriving DecidableEq, Repr

def source : Case → Count → Sup
  | .nom, .sg => .su
  | .nom, .du => .au
  | .nom, .pl => .jas
  | .acc, .sg => .am
  | .acc, .du => .auT
  | .acc, .pl => .shas
  | .ins, .sg => .TA
  | .ins, .du | .dat, .du | .abl, .du => .bhyAm
  | .ins, .pl => .bhis
  | .dat, .sg => .nge
  | .dat, .pl | .abl, .pl => .bhyas
  | .abl, .sg => .ngasi
  | .gen, .sg => .ngas
  | .gen, .du | .loc, .du => .os
  | .gen, .pl => .Am
  | .loc, .sg => .ngi
  | .loc, .pl => .sup

/-! ## Neuter a-stems

Use the five example heads of the Kāśikā, with nema and ekatara as controls.
The latter reflects the further prohibition discussed under 7.1.26. The
trunks omit final a. In isolation they take at for adḍ, or am per 7.1.24.
This factors out final devoicing and the treatment of stem-final a.
-/

inductive AStem where
  | katara | katama | itara | anyatara | anya | nema | ekatara
  deriving DecidableEq, Repr

def AStem.trunk : AStem → String
  | .katara => "katar"
  | .katama => "katam"
  | .itara => "itar"
  | .anyatara => "anyatar"
  | .anya => "any"
  | .nema => "nem"
  | .ekatara => "ekatar"

def selectsAd (r : Register) : AStem → Bool
  | .katara | .katama | .anyatara | .anya => true
  | .itara => r == .ordinary
  | .nema | .ekatara => false

def aStemEnding (r : Register) (b : AStem) (neuter : Bool) (s : Sup) :
    Option String :=
  if neuter && (s == .su || s == .am) then
    some (if selectsAd r b then "at" else "am")
  else none

def citeNeuter (r : Register) (b : AStem) (c : Case) (n : Count) : Option String :=
  (aStemEnding r b true (source c n)).map (b.trunk ++ ·)

-- coverage: 7.1.25 | neuterAdDomain | Ordinary language, five example a-stems take isolated at in neuter nominative and accusative singular, with two controls.
theorem neuterAdDomain (b : AStem) (g : Bool) (c : Case) (n : Count) :
    aStemEnding .ordinary b g (source c n) = some "at" ↔
      g = true ∧ (c = .nom ∨ c = .acc) ∧ n = .sg ∧ b ≠ .nema ∧ b ≠ .ekatara := by
  have slot : (source c n = .su ∨ source c n = .am) ↔
      (c = .nom ∨ c = .acc) ∧ n = .sg := by
    cases c <;> cases n <;> decide
  have heads : selectsAd .ordinary b = true ↔ b ≠ .nema ∧ b ≠ .ekatara := by
    cases b <;> decide
  simp [aStemEnding, slot, heads, and_assoc]

-- coverage: 7.1.26 | vedicItara | Vedic itara alone changes the selected ending on the two neuter singular inputs in this lexicon.
theorem vedicItara (b : AStem) (s : Sup) :
    aStemEnding .vedic b true s ≠ aStemEnding .ordinary b true s ↔
      b = .itara ∧ (s = .su ∨ s = .am) := by
  by_cases h : s = .su ∨ s = .am
  · simp [aStemEnding, h]
    cases b <;> decide
  · simp [aStemEnding, h]

example : citeNeuter .ordinary .katara .nom .sg = some "katarat" ∧
    citeNeuter .ordinary .itara .acc .sg = some "itarat" ∧
    citeNeuter .vedic .itara .acc .sg = some "itaram" ∧
    citeNeuter .vedic .anyatara .acc .sg = some "anyatarat" ∧
    citeNeuter .ordinary .katara .nom .du = none := by decide

/-! ## Personal pronouns

The edit applies to a marker-free suffix. In particular aś replaces the whole
genitive singular with a. Following the Nyāsa and Laghu-Siddhānta-Kaumudī on
7.1.29, n replaces initial a of as, with cluster simplification later.
7.1.30 uses the Kāśikā's bhyam reading. For 7.1.33 the source is the genitive
plural slot ām and replacement includes prospective suṭ (sām). No s survives.
-/

inductive Personal where
  | asmad | yusmad
  deriving DecidableEq, Repr

inductive Edit where
  | whole (text : String)
  | initial (sound : Char)
  deriving DecidableEq, Repr

def Edit.applyTo (e : Edit) (s : String) : String :=
  match e with
  | .whole text => text
  | .initial ch => String.mk (ch :: s.toList.drop 1)

def commonEdit : Sup → Option Edit
  | .ngas => some (.whole "a")
  | .nge | .su | .au | .jas | .am | .auT | .shas => some (.whole "am")
  | .bhyas => some (.whole "bhyam")
  | .Am => some (.whole "ākam")
  | _ => none

/-- Apply exceptions to the original input, retaining the case of bhyas.
    A head outside the pair is represented by none. -/
def pronounEdit : Option Personal → Case → Count → Option Edit
  | none, _, _ => none
  | some _, c, n =>
    match c, source c n with
    | _, .shas => some (.initial 'n')
    | .abl, .bhyas | .abl, .ngasi => some (.whole "at")
    | _, s => commonEdit s

theorem outsidePair (c : Case) (n : Count) : pronounEdit none c n = none := rfl

-- coverage: 7.1.27 | wholeGenitive | Genitive singular alone selects a from whole-suffix replacement by aś for the personal pair.
theorem wholeGenitive (p : Personal) (c : Case) (n : Count) :
    pronounEdit (some p) c n = some (.whole "a") ↔ c = .gen ∧ n = .sg := by
  simp only [pronounEdit]
  cases c <;> cases n <;> decide

-- coverage: 7.1.28 | amDomain | Both pronouns select am in the first two cases except accusative plural, and also in dative singular.
theorem amDomain (p : Personal) (c : Case) (n : Count) :
    pronounEdit (some p) c n = some (.whole "am") ↔
      c = .nom ∨ (c = .acc ∧ n ≠ .pl) ∨ (c = .dat ∧ n = .sg) := by
  simp only [pronounEdit]
  cases c <;> cases n <;> decide

-- coverage: 7.1.29 | accusativeException | For śas the initial n edit overrides am and yields ns before cluster simplification.
theorem accusativeException (p : Personal) :
    commonEdit (source .acc .pl) = some (.whole "am") ∧
    (pronounEdit (some p) .acc .pl).map (·.applyTo "as") = some "ns" ∧
    (pronounEdit (some p) .nom .pl).map (·.applyTo "as") = some "am" := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 7.1.30 | bhyamDomain | The surviving bhyam substitution on the personal pair is confined to the dative plural.
theorem bhyamDomain (p : Personal) (c : Case) (n : Count) :
    pronounEdit (some p) c n = some (.whole "bhyam") ↔ c = .dat ∧ n = .pl := by
  simp only [pronounEdit]
  cases c <;> cases n <;> decide

-- coverage: 7.1.31 | splitBhyas | A shared bhyas suffix receives at for the ablative and bhyam for the dative of both pronouns.
theorem splitBhyas (p : Personal) :
    source .abl .pl = source .dat .pl ∧
    commonEdit (source .abl .pl) = some (.whole "bhyam") ∧
    pronounEdit (some p) .abl .pl = some (.whole "at") ∧
    pronounEdit (some p) .dat .pl = some (.whole "bhyam") :=
  ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 7.1.32 | atDomain | The extension to ablative singular and exclusion of dual are exact across the personal case grid.
theorem atDomain (p : Personal) (c : Case) (n : Count) :
    pronounEdit (some p) c n = some (.whole "at") ↔ c = .abl ∧ n ≠ .du := by
  simp only [pronounEdit]
  cases c <;> cases n <;> decide

def Personal.pluralTrunk : Personal → String
  | .asmad => "asm"
  | .yusmad => "yuṣm"

/-- Trunks are given, so this tests the fate of sām and the length of ā. -/
def genitivePlural (p : Personal) : Option String :=
  (pronounEdit (some p) .gen .pl).map fun e => p.pluralTrunk ++ e.applyTo "sām"

-- coverage: 7.1.33 | genitivePluralAkam | Whole ākam with no retained s gives asmākam and yuṣmākam on supplied trunks, excluding dual.
theorem genitivePluralAkam (p : Personal) :
    genitivePlural p = some (p.pluralTrunk ++ "ākam") ∧
    pronounEdit (some p) .gen .du = none ∧
    genitivePlural .asmad = some "asmākam" ∧ genitivePlural .yusmad = some "yuṣmākam" :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Cross-check against the citation forms of the personal pair

The left-hand factors are supplied from the examples ad 7.1.27–33. They
abstract the separate stem operations of 7.2.87–97. For the local join,
retain the preceding a or ā before short a, retain the long vowel before
ākam, and reduce the final cluster ns to n. These conventions apply only
at the boundaries below. Missing forms are slots outside this fragment.
-/

def preparedBase (p : Personal) (c : Case) (n : Count) : Option String :=
  let pick := fun x y : String => if p == .asmad then x else y
  match c, n with
  | .nom, .sg => some (pick "aha" "tva")
  | .nom, .du | .acc, .du => some (pick "āvā" "yuvā")
  | .nom, .pl => some (pick "vaya" "yūya")
  | .acc, .sg => some (pick "mā" "tvā")
  | .acc, .pl => some (p.pluralTrunk ++ "ā")
  | .dat, .sg => some (pick "mahya" "tubhya")
  | .dat, .pl | .abl, .pl | .gen, .pl => some (p.pluralTrunk ++ "a")
  | .abl, .sg => some (pick "ma" "tva")
  | .gen, .sg => some (pick "mama" "tava")
  | _, _ => none

def boundary (a suffix : String) : String :=
  match a.toList.getLast?, suffix.toList with
  | _, ['n', 's'] => a ++ "n"
  | some 'a', 'a' :: xs | some 'ā', 'a' :: xs => a ++ String.mk xs
  | some 'a', 'ā' :: _ => String.mk a.toList.dropLast ++ suffix
  | _, _ => a ++ suffix

def citePersonal (p : Personal) (c : Case) (n : Count) : Option String := do
  let e ← pronounEdit (some p) c n
  let a ← preparedBase p c n
  match e, source c n with
  | .whole text, _ => some (boundary a text)
  | .initial _, .shas => some (boundary a (e.applyTo "as"))
  | .initial _, _ => none

theorem allEditedSlotsRealized (p : Personal) (c : Case) (n : Count) :
    (citePersonal p c n).isSome = (pronounEdit (some p) c n).isSome := by
  cases p <;> cases c <;> cases n <;> decide

def row (p : Personal) (c : Case) : List (Option String) :=
  [.sg, .du, .pl].map (citePersonal p c)

theorem asmadCitations :
    row .asmad .nom = [some "aham", some "āvām", some "vayam"] ∧
    row .asmad .acc = [some "mām", some "āvām", some "asmān"] ∧
    row .asmad .dat = [some "mahyam", none, some "asmabhyam"] ∧
    row .asmad .abl = [some "mat", none, some "asmat"] ∧
    row .asmad .gen = [some "mama", none, some "asmākam"] := by decide

theorem yusmadCitations :
    row .yusmad .nom = [some "tvam", some "yuvām", some "yūyam"] ∧
    row .yusmad .acc = [some "tvām", some "yuvām", some "yuṣmān"] ∧
    row .yusmad .dat = [some "tubhyam", none, some "yuṣmabhyam"] ∧
    row .yusmad .abl = [some "tvat", none, some "yuṣmat"] ∧
    row .yusmad .gen = [some "tava", none, some "yuṣmākam"] := by decide

/-! ## Perfect, imperative and participial suffixes

Operate before reduplication and contraction for ṇal, and before any separate
loss of hi for the imperative. Optional outputs list both suffix choices.
The ending inventory also records provenance for the Vedic operations below.
-/

def perfectEdit (anga : List Char) (ending : String) : Option Edit :=
  if anga.getLast? == some 'ā' && ending == "ṇal" then some (.whole "au") else none

-- coverage: 7.1.34 | finalLongA | Any nonempty segmented base triggers whole au exactly for a final long ā and perfect ṇal.
theorem finalLongA (xs : List Char) (v : Char) (e : String) :
    perfectEdit (xs ++ [v]) e = some (.whole "au") ↔ v = 'ā' ∧ e = "ṇal" := by
  simp [perfectEdit]

example : perfectEdit "pā".toList "ṇal" = some (.whole "au") ∧
    perfectEdit "pa".toList "ṇal" = none ∧ perfectEdit [] "ṇal" = none := by decide

inductive Ending where
  | tu | hi | taImperativePlural | dhvam | teMiddle | tiActive
  | taMiddleSingular | amFromMip | amFromSup
  deriving DecidableEq, Repr

def Ending.text : Ending → String
  | .tu => "tu"
  | .hi => "hi"
  | .taImperativePlural | .taMiddleSingular => "ta"
  | .dhvam => "dhvam"
  | .teMiddle => "te"
  | .tiActive => "ti"
  | .amFromMip | .amFromSup => "am"

/-- Local options under 7.1.35 only. Other licenses for tātaṅ are independent. -/
def blessingChoices (blessing : Bool) (e : Ending) : List String :=
  if blessing && (e == .tu || e == .hi) then [e.text, "tātaṅ"] else [e.text]

-- coverage: 7.1.35 | blessingOptionality | Under the blessing rule only tu and hi retain the original and gain tātaṅ as an alternative.
theorem blessingOptionality (b : Bool) (e : Ending) :
    blessingChoices b e = [e.text, "tātaṅ"] ↔ b = true ∧ (e = .tu ∨ e = .hi) := by
  cases b <;> cases e <;> decide

example : blessingChoices false .hi = ["hi"] ∧ blessingChoices true .tu = ["tu", "tātaṅ"]
    ∧ blessingChoices true .taImperativePlural = ["ta"] := by decide

inductive Root where
  | vidKnow | vidObtain | pac
  deriving DecidableEq, Repr

/-- Follow the optional reading that the Kāśikā records for 7.1.36
    and Laghu-Siddhānta-Kaumudī 836 adopts. Use technical suffix names. -/
def participleChoices (root : Root) (krt : String) : List String :=
  if root == .vidKnow && krt == "śatṛ" then [krt, "vasu"] else [krt]

-- coverage: 7.1.36 | vidAlternation | Optional vasu for śatṛ after vid meaning know, separating the homonym and a control root.
theorem vidAlternation (root : Root) (krt : String) :
    participleChoices root krt = [krt, "vasu"] ↔ root = .vidKnow ∧ krt = "śatṛ" := by
  simp [participleChoices]

example : participleChoices .vidObtain "śatṛ" = ["śatṛ"] ∧
    participleChoices .vidKnow "kta" = ["kta"] := by decide

/-! ## Absolutives

Only simple two-member formations ending in the absolutive are admitted.
The non-negative first members are a small sample of indeclinables. The
exceptional Vedic uncompounded lyap mentioned under 7.1.38 is outside scope.
-/

inductive First where
  | negation | pra | pari | prati | ud
  deriving DecidableEq, Repr

def absolutiveChoices (r : Register) (left : Option First) (krt : String) : List String :=
  if krt == "ktvā" && left.isSome && left != some .negation then
    match r with
    | .ordinary => ["lyap"]
    | .vedic => ["lyap", krt]
  else [krt]

-- coverage: 7.1.37 | classicalLyap | In the sample compounds ktvā changes only with an overt non-negative first member, obligatorily in ordinary language.
theorem classicalLyap (left : Option First) (krt : String) :
    (absolutiveChoices .ordinary left krt ≠ [krt] ∧
      absolutiveChoices .ordinary left krt = ["lyap"]) ↔
      krt = "ktvā" ∧ left ≠ none ∧ left ≠ some .negation := by
  by_cases h : krt = "ktvā"
  · subst krt
    cases left with
    | none => decide
    | some x => cases x <;> decide
  · simp [absolutiveChoices, h]

-- coverage: 7.1.38 | vedicKtva | Vedic compounds that require lyap in the ordinary sample also allow ktvā.
theorem vedicKtva (left : Option First) :
    absolutiveChoices .vedic left "ktvā" = ["lyap", "ktvā"] ↔
      absolutiveChoices .ordinary left "ktvā" = ["lyap"] := by
  cases left with
  | none => decide
  | some x => cases x <;> decide

example : absolutiveChoices .ordinary (some .pra) "ktvā" = ["lyap"] ∧
    absolutiveChoices .ordinary (some .negation) "ktvā" = ["ktvā"] ∧
    absolutiveChoices .ordinary none "ktvā" = ["ktvā"] ∧
    absolutiveChoices .vedic (some .pari) "ktvā" = ["lyap", "ktvā"] := by decide

/-! ## Vedic variants

The following return a possible special realization. They never assert that
every Vedic occurrence must have it. For 7.1.39 choose four operations from
the Kāśikā's examples. Restrict pūrvasavarṇa to instrumental i-stems with ī,
yā to two u-stems, luk to locative carman, and śe to nominative plural of
the personal pair with the unaltered plural trunks. No free interchange of
all case endings is presumed.
-/

inductive VedicHead where
  | personal (p : Personal)
  | carman | mati | dhiti | sustuti | uru | dhrsnu
  deriving DecidableEq, Repr

def VedicHead.stem : VedicHead → String
  | .personal p => p.pluralTrunk ++ "ad"
  | .carman => "carman"
  | .mati => "mati"
  | .dhiti => "dhīti"
  | .sustuti => "suṣṭuti"
  | .uru => "uru"
  | .dhrsnu => "dhṛṣṇu"

def specialSup (r : Register) (b : VedicHead) (s : Sup) : Option String :=
  match r, b, s with
  | .vedic, .personal p, .jas => some (p.pluralTrunk ++ "e")
  | .vedic, .carman, .ngi => some b.stem
  | .vedic, .mati, .TA | .vedic, .dhiti, .TA | .vedic, .sustuti, .TA =>
      some (String.mk (b.stem.toList.dropLast ++ ['ī']))
  | .vedic, .uru, .TA | .vedic, .dhrsnu, .TA => some (b.stem ++ "yā")
  | _, _, _ => none

theorem ordinarySupExcluded (b : VedicHead) (s : Sup) :
    specialSup .ordinary b s = none := rfl

theorem specialSupSlot (b : VedicHead) (s : Sup) :
    (specialSup .vedic b s).isSome = true ↔
      s = match b with
      | .personal _ => Sup.jas
      | .carman => Sup.ngi
      | _ => Sup.TA := by
  cases b with
  | personal p => cases p <;> cases s <;> decide
  | _ => cases s <;> decide

-- coverage: 7.1.39 | vedicSupExamples | Kāśikā samples of śe, luk, pūrvasavarṇa and yā on eight heads with specified case and number.
theorem vedicSupExamples (p : Personal) :
    pronounEdit (some p) .nom .pl = some (.whole "am") ∧
    specialSup .vedic (.personal p) (source .nom .pl) = some (p.pluralTrunk ++ "e") ∧
    specialSup .vedic .carman (source .loc .sg) = some "carman" ∧
    [.mati, .dhiti, .sustuti, .uru, .dhrsnu].map
        (fun b => specialSup .vedic b (source .ins .sg)) =
      [some "matī", some "dhītī", some "suṣṭutī", some "uruyā", some "dhṛṣṇuyā"] := by
  cases p <;> decide

/-! For 7.1.40–44 only the listed affixes are inspected. In particular
amFromMip is a verbal am, and the middle t-deletion sample is restricted to
te. The middle singular ta is included to test the restriction of 7.1.44 to
second-person plural loṭ. Absence of a result only excludes these branches.
-/

def vedicEnding (r : Register) (e : Ending) : Option String :=
  match r, e with
  | .vedic, .amFromMip => some ((Edit.whole "m").applyTo e.text)
  | .vedic, .teMiddle => some (String.mk (e.text.toList.drop 1))
  | .vedic, .dhvam => some "dhvāt"
  | .vedic, .taImperativePlural => some "tāt"
  | _, _ => none

def withStem (r : Register) (a : String) (e : Ending) : Option String :=
  (vedicEnding r e).map (a ++ ·)

theorem noOrdinaryVariant (a : String) (e : Ending) :
    withStem .ordinary a e = none := rfl

-- coverage: 7.1.40 | verbalAmOnly | The Vedic maś change removes the vowel of verbal am while homophonous accusative am is excluded.
theorem verbalAmOnly (r : Register) (e : Ending) :
    Ending.amFromMip.text = Ending.amFromSup.text ∧
    (vedicEnding r e = some "m" ↔ r = .vedic ∧ e = .amFromMip) := by
  cases r <;> cases e <;> decide

example : withStem .vedic "vadhī" .amFromMip = some "vadhīm" ∧
    withStem .vedic "vadhī" .amFromSup = none := by decide

-- coverage: 7.1.41 | middleDental | Initial t drops from the Vedic middle te sample, preserving e and excluding active ti.
theorem middleDental (r : Register) (a : String) :
    withStem r a .tiActive = none ∧
    (withStem r a .teMiddle = some (a ++ "e") ↔ r = .vedic) := by
  cases r <;> simp [withStem, vedicEnding, Ending.text]

-- coverage: 7.1.42 | dhvamVariant | The Vedic plural middle ending dhvam alone supplies dhvāt within the sample.
theorem dhvamVariant (r : Register) (e : Ending) :
    vedicEnding r e = some "dhvāt" ↔ r = .vedic ∧ e = .dhvam := by
  cases r <;> cases e <;> decide

example : withStem .vedic "vāraya" .dhvam = some "vārayadhvāt" ∧
    withStem .ordinary "vāraya" .dhvam = none := by decide

/-- Exact nipātana of 7.1.43. Retain v following the sūtra and
    Siddhāntakaumudī, as discussed in Vasu's note on the Kāśikā
    (https://vedicreader.com/v/s/7.1.43). Delete final m, then join a + e
    as ai. This operation takes the original dhvam, prior to any change. -/
def yajadhvainam (r : Register) (a : String) (e : Ending) (next : String) :
    Option String :=
  if r == .vedic && a == "yaja" && e == .dhvam && next == "enam" then
    let beforeVowel := (a ++ e.text).toList.dropLast
    some (String.mk (beforeVowel.dropLast ++ ['a', 'i'] ++ next.toList.drop 1))
  else none

-- coverage: 7.1.43 | exceptionalJoin | Final m loss and a plus e coalescence yield yajadhvainam only at the specified Vedic boundary.
theorem exceptionalJoin (r : Register) (a : String) (e : Ending) (next : String) :
    yajadhvainam r a e next = some "yajadhvainam" ↔
      r = .vedic ∧ a = "yaja" ∧ e = .dhvam ∧ next = "enam" := by
  unfold yajadhvainam
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    decide
  · rename_i h
    simpa [and_assoc] using h

example : yajadhvainam .vedic "yaja" .dhvam "etam" = none ∧
    yajadhvainam .vedic "vāraya" .dhvam "enam" = none ∧
    yajadhvainam .ordinary "yaja" .dhvam "enam" = none := by decide

-- coverage: 7.1.44 | pluralTaOnly | Vedic loṭ second plural ta permits tāt, excluding homophonous middle singular ta.
theorem pluralTaOnly (r : Register) (e : Ending) :
    Ending.taImperativePlural.text = Ending.taMiddleSingular.text ∧
    (vedicEnding r e = some "tāt" ↔ r = .vedic ∧ e = .taImperativePlural) := by
  cases r <;> cases e <;> decide

example : withStem .vedic "kṛṇu" .taImperativePlural = some "kṛṇutāt" ∧
    withStem .vedic "kṛṇu" .taMiddleSingular = none ∧
    withStem .ordinary "kṛṇu" .taImperativePlural = none := by decide

end Panini.Batch.B161
