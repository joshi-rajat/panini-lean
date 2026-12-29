import Std

namespace Panini.Batch.B168

/-!
# 7.2.62–81, local augment and suffix operations

The input is a licensed morphological analysis. SLP1 gives one character per
sound (f = ṛ, F = ṝ, A = ā, T = th, D = dh, Y = ñ, N = ṅ, q = ḍ).
Citation sounds exclude the indicatory letters. The optional second field
distinguishes homonyms when the distinction matters in this fragment.
The caller supplies the root reading, immediate aṅga, suffix and grammatical
environment. No parsing, accent, or general derivation of reduplication,
strengthening, sandhi or possible pada choices is attempted.

Text: https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
Commentaries, cited by sūtra below: Kāśikā and Nyāsa, also Laghu-Siddhānta-
Kaumudī on 7.2.63 and Siddhānta-Kaumudī on 7.2.75. See in particular
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.62.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.63.htm
https://sanskritvidya.com/panini/7/2/64 and https://sanskritvidya.com/panini/7/2/65
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.66.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.67.htm
https://avg-sanskrit.org/sutras/7-2-68.html and https://sanskritvidya.com/panini/7/2/69
-/

abbrev Sounds := List Char

structure Root where
  sounds : String
  reading : String := ""
  deriving BEq, DecidableEq

def plain (s : String) : Root := { sounds := s }

def ac (c : Char) : Bool := "aAiIuUfFxXeEoO".toList.contains c

/-- The two stems are supplied separately because the presence of iṭ can
change the preceding stem. Each Boolean choice realizes one boundary. -/
def combine (bare augmented ending : String) (choices : List Bool) : List String :=
  choices.map fun it => (if it then augmented ++ "i" else bare) ++ ending

/-! ### Perfect thal

In the regular domain take the combined readings of 7.2.61–63. The
prohibition for a short ṛ-final root which always lacks iṭ before tās is
retained in both readings. Other vowel finals and short-a-containing
citations with this tās behaviour allow both alternatives. Exclude competing
rules outside this fragment, including independent krādi restrictions.
Short a in the citation matters even when a later stem has a different vowel.
-/

/-- Account also for the local ṣ + th → ṣṭh contact in the bare forms
of 7.2.65. All other changes in these stems are assumed as input. -/
def attachThal (bare augmented : String) (choices : List Bool) : List String :=
  choices.map fun it =>
    if it then augmented ++ "iTa"
    else bare ++ (if bare.toList.getLast? == some 'z' then "Wa" else "Ta")

def regularThal (citation : Sounds) (tasAnit : Bool) : List Bool :=
  if !tasAnit then [true]
  else if citation.getLast? == some 'f' then [false]
  else if citation.contains 'a' || citation.getLast?.any ac then [false, true]
  else [true]

def thal (citation : String) (tasAnit : Bool) : List Bool :=
  if ["ad", "f", "vye"].contains citation then [true]
  else if ["sfj", "dfS"].contains citation then [false, true]
  else regularThal citation.toList tasAnit

-- coverage: 7.2.62 | shortACitation | In the combined readings, a short a in a regular consonant-final citation with invariably bare tās allows bare thal.
theorem shortACitation (u v : Sounds) (c : Char) (hc : c ≠ 'f') :
    regularThal ((u ++ 'a' :: v) ++ [c]) true = [false, true] := by
  have h : ((u ++ 'a' :: v) ++ [c]).getLast? = some c := by
    exact List.getLast?_concat
  unfold regularThal
  rw [h]
  simp [List.contains_iff_mem, hc]

theorem pacAndControls :
    attachThal "papak" "pec" (thal "pac" true) = ["papakTa", "peciTa"] ∧
    thal "kfz" true = [true] ∧ thal "rAD" true = [true] ∧
    thal "aYj" false = [true] := by decide

-- coverage: 7.2.63 | bharadvajaRestriction | A regular short ṛ final retains bare thal alone with invariably bare tās.
theorem bharadvajaRestriction (u : Sounds) :
    regularThal (u ++ ['f']) true = [false] ∧
    regularThal (u ++ ['f']) false = [true] := by
  simp [regularThal]

/-- Three fixed thal sites of 7.2.64 with separately supplied stem
allomorphs. The preverb ā is part of the tan site. The third citation
has a different ending and is omitted here. Compare the pinned जगृम्भ
with जगृभ्म in the Kāśikā on 7.2.64.
The Vedic branch selects the cited usage alone. -/
inductive Site where
  | bhu | aTan | vr

def citedThal (site : Site) (nigama : Bool) : List String :=
  let stems := match site with
    | .bhu => ("baBU", "baBUv")
    | .aTan => ("Atatan", "Aten")
    | .vr => ("vavar", "vavar")
  attachThal stems.1 stems.2 [!nigama]

-- coverage: 7.2.64 | nigamaContrasts | Three cited Vedic thal forms omit iṭ against their bhāṣā counterparts, given the stem alternants.
theorem nigamaContrasts :
    [Site.bhu, .aTan, .vr].map (fun s => citedThal s true) =
      [["baBUTa"], ["AtatanTa"], ["vavarTa"]] ∧
    [Site.bhu, .aTan, .vr].map (fun s => citedThal s false) =
      [["baBUviTa"], ["AteniTa"], ["vavariTa"]] := by decide

-- coverage: 7.2.65 | optionalThal | Sṛj and dṛś give two thal forms apiece using the appropriate stem for each branch.
theorem optionalThal (t : Bool) :
    attachThal "sasraz" "sasarj" (thal "sfj" t) = ["sasrazWa", "sasarjiTa"] ∧
    attachThal "dadraz" "dadarS" (thal "dfS" t) = ["dadrazWa", "dadarSiTa"] := by
  cases t <;> decide

-- coverage: 7.2.66 | compulsoryThal | Ad, ṛ and vye override the regular thal test and require the augmented ending.
theorem compulsoryThal (t : Bool) :
    attachThal "Ad" "Ad" (thal "ad" t) = ["AdiTa"] ∧
    attachThal "Ar" "Ar" (thal "f" t) = ["AriTa"] ∧
    attachThal "vivyay" "vivyay" (thal "vye" t) = ["vivyayiTa"] := by
  cases t <;> decide

/-! ### Perfect participle

Test ekāc on the reduplicated aṅga at the decision point, with any prior
coalescence or loss of the reduplicant already effected. Separate the final
surface stem alternants in examples. Exclude the additional dṛś vārttika.
-/

def vasu (r : Root) (anga : Sounds) : List Bool :=
  if [plain "gam", plain "han", ⟨"vid", "gain"⟩, plain "viS"].contains r then
    [false, true]
  else if (anga.filter ac).length == 1 || anga.getLast? == some 'A' || r == plain "Gas" then
    [true]
  else [false]

-- coverage: 7.2.67 | vasuShape | Count vowels after reduplication, and test final ā and ghas separately, with a two-vowel negative control.
theorem vasuShape (a : Sounds) :
    ((a.filter ac).length = 1 → vasu (plain "pac") a = [true]) ∧
    vasu (plain "sTA") (a ++ ['A']) = [true] ∧
    vasu (plain "Gas") a = [true] ∧
    vasu (plain "Bid") "biBid".toList = [false] := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro h
    change (if (a.filter ac).length == 1 || a.getLast? == some 'A' || false
      then [true] else [false]) = [true]
    simp [h]
  · simp +decide [vasu, plain]
  · simp +decide [vasu, plain]

/-- On a nonempty aṅga, prepending a consonant cannot affect either
the ekāc test or the ā-final test. The root reading stays fixed. -/
theorem vasuOnsetInvariant (r : Root) (c d : Char) (a : Sounds) (h : ac c = false) :
    vasu r (c :: d :: a) = vasu r (d :: a) := by
  have hf : (c :: d :: a).filter ac = (d :: a).filter ac := by
    simp [List.filter_cons, h]
  unfold vasu
  rw [hf]
  rfl

-- coverage: 7.2.68 | vasuOption | Both iṭ choices for gam, han, vid meaning gain and viś, distinguished from vid meaning know.
theorem vasuOption (a : Sounds) :
    vasu (plain "gam") a = [false, true] ∧
    vasu (plain "han") a = [false, true] ∧
    vasu ⟨"vid", "gain"⟩ a = [false, true] ∧
    vasu (plain "viS") a = [false, true] ∧
    vasu ⟨"vid", "know"⟩ "vivid".toList = [false] := by
  exact ⟨rfl, rfl, rfl, rfl, by decide⟩

theorem gamNominative :
    combine "jagan" "jagm" "vAn" (vasu (plain "gam") "jagam".toList) =
      ["jaganvAn", "jagmivAn"] := by decide

/-- Restricted to the masculine accusative singular of san. The exception
simultaneously keeps the reduplicant and permits iṭ on this disyllable. -/
def sanAccusative (vedic : Bool) (previous : String) : List String :=
  if vedic && previous == "saniM" then combine "sasan" "sasan" "vAMsam" [true]
  else combine "sen" "sen" "vAMsam" (vasu (plain "san") "sen".toList)

-- coverage: 7.2.69 | sanAccusativeContrast | The cited Vedic context preserves reduplication and inserts iṭ even though the retained stem has two vowels.
theorem sanAccusativeContrast :
    vasu (plain "san") "sasan".toList = [false] ∧
    sanAccusative true "saniM" = ["sasanivAMsam"] ∧
    sanAccusative true "" = ["senivAMsam"] ∧
    sanAccusative false "saniM" = ["senivAMsam"] := by decide

/-! ### 7.2.70–78

Here an output pair separates the two hosts, the aṅga on the left and the
suffix on the right. Thus sak and iṭ remain distinguishable. A missing
result leaves the case to other rules, e.g. the independent optional iṭ
of dhūñ with middle endings. The suffix has already lost its markers.

For the lexical lists and pada conditions see Kāśikā on 7.2.70–74 and
Siddhānta-Kaumudī 2611. In these lists plain su is suñ (press), DU is
dhūñ, smi is smiṅ, aYj is añjū and aS is aśū. The N / Y keys on pū
distinguish the two roots in the Kāśikā's counterexample. The two short
ṛ finals in the second san group are the tudādi readings.

https://avg-sanskrit.org/sutras/7-2-70.html
https://sanskritvidya.com/panini/7/2/71
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.72.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.73.htm
https://sanskritvidya.com/panini/7/2/74
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.75.htm
https://www.premabase.com/siddhanta-kaumudi/p55/textbook/index.html (SK 2611)

For 7.2.76–78 take direct sārvadhātuka endings in the three listed
lakāras. Jan stands for the reading with immediate contact already licensed.
Follow Kāśikā's inclusion of īś + dhve and the distinction between loṭ
dhvam derived through dhve and laṅ dhvam. The necessary stem and ending
substitutions are external.

https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.76.htm
https://sanskritvidya.com/panini/7/2/77
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.78.htm
-/

inductive Pada where
  | para | atma

inductive Tense where
  | present | imperative | imperfect

inductive Affix where
  | sya
  | sic (p : Pada)
  | san
  | sarva (t : Tense) (body : Sounds)
  | other (body : Sounds)

def Affix.body : Affix → Sounds
  | .sya => ['s', 'y', 'a']
  | .sic _ => ['s']
  | .san => ['s', 'a']
  | .sarva _ w | .other w => w

def valSound (c : Char) : Bool :=
  "vrlYmNRnJBGQDjbgqdKPCWTcwtkpSzsh".toList.contains c

def secondMiddle : Tense → Sounds → Bool
  | .present, w => w == "se".toList || w == "Dve".toList
  | .imperative, w => w == "sva".toList || w == "Dvam".toList
  | .imperfect, _ => false

def sanRoots : List Root :=
  [plain "smi", ⟨"pU", "N"⟩, plain "f", plain "aYj", plain "aS",
   plain "kF", plain "gF", ⟨"df", "tud"⟩, ⟨"Df", "tud"⟩, plain "pracC"]

def itAlone (r : Root) : Affix → Bool
  | .sya => r.sounds.toList.getLast? == some 'f' || r == plain "han"
  | .sic .atma => r == plain "aYj"
  | .sic .para => [plain "aYj", plain "stu", plain "su", plain "DU"].contains r
  | .san => sanRoots.contains r
  | .sarva t w =>
    w.head?.any valSound &&
      ([plain "rud", plain "svap", plain "Svas", plain "an", plain "jakz"].contains r ||
        ([plain "IS", plain "Iq", plain "jan"].contains r && secondMiddle t w))
  | .other _ => false

def withSak (r : Root) (a : Sounds) : Affix → Bool
  | .sic .para =>
    [plain "yam", plain "ram", plain "nam"].contains r || a.getLast? == some 'A'
  | _ => false

def augment (r : Root) (a : Sounds) (k : Affix) : Option (Sounds × Sounds) :=
  if withSak r a k then some (a ++ ['s'], 'i' :: k.body)
  else if itAlone r k then some (a, 'i' :: k.body)
  else none

/-- Every successful application prefixes exactly one i to the suffix.
Only parasmaipada sic can also change the stem, by appending s. -/
theorem augmentPlacement {r : Root} {a x y : Sounds} {k : Affix}
    (h : augment r a k = some (x, y)) :
    y = 'i' :: k.body ∧ (x = a ∨ (k = .sic .para ∧ x = a ++ ['s'])) := by
  unfold augment at h
  split at h
  · rename_i hs
    cases h
    refine ⟨rfl, Or.inr ⟨?_, rfl⟩⟩
    cases k with
    | sic p => cases p <;> simp_all [withSak]
    | _ => simp [withSak] at hs
  · split at h
    · cases h
      exact ⟨rfl, Or.inl rfl⟩
    · contradiction

-- coverage: 7.2.70 | futureInsertion | Sya after short ṛ-final roots and han receives iṭ, with no such license here for long ṝ alone.
theorem futureInsertion (u a : Sounds) :
    augment (plain (String.mk (u ++ ['f']))) a .sya = some (a, "isya".toList) ∧
    augment (plain "han") a .sya = some (a, "isya".toList) ∧
    augment (plain "kF") a .sya = none := by
  refine ⟨?_, rfl, rfl⟩
  simp [augment, withSak, itAlone, plain, Affix.body]

-- coverage: 7.2.71 | anjSic | In both pada branches añj selects iṭ before sic on its ordinary consonant-final stem.
theorem anjSic (u : Sounds) (p : Pada) :
    augment (plain "aYj") (u ++ ['j']) (.sic p) = some (u ++ ['j'], ['i', 's']) := by
  cases p <;> simp +decide [augment, withSak, itAlone, Affix.body]

-- coverage: 7.2.72 | sicPada | The special sic insertion for stu, suñ and dhūñ is limited to parasmaipada.
theorem sicPada (r : Root) (h : r ∈ [plain "stu", plain "su", plain "DU"]) :
    augment r r.sounds.toList (.sic .para) = some (r.sounds.toList, ['i', 's']) ∧
    augment r r.sounds.toList (.sic .atma) = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

-- coverage: 7.2.73 | pairedAugments | Yam, ram, nam and ā-final stems receive sak on the left and iṭ on sic in parasmaipada.
theorem pairedAugments (a : Sounds) (r : Root) :
    augment r (a ++ ['A']) (.sic .para) = some (a ++ ['A', 's'], ['i', 's']) ∧
    augment (plain "yam") a (.sic .para) = some (a ++ ['s'], ['i', 's']) ∧
    augment (plain "ram") a (.sic .para) = some (a ++ ['s'], ['i', 's']) ∧
    augment (plain "nam") a (.sic .para) = some (a ++ ['s'], ['i', 's']) ∧
    augment (plain "ram") a (.sic .atma) = none := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp [augment, withSak, Affix.body]

-- coverage: 7.2.74 | sanInsertion | Five specified readings take iṭ in san, with pūñ distinguished from pūṅ and ṛ from kṛ.
theorem sanInsertion (a : Sounds) :
    augment (plain "smi") a .san = some (a, "isa".toList) ∧
    augment ⟨"pU", "N"⟩ a .san = some (a, "isa".toList) ∧
    augment (plain "f") a .san = some (a, "isa".toList) ∧
    augment (plain "aYj") a .san = some (a, "isa".toList) ∧
    augment (plain "aS") a .san = some (a, "isa".toList) ∧
    augment ⟨"pU", "Y"⟩ a .san = none ∧
    augment (plain "kf") a .san = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 7.2.75 | fiveKiradi | San takes iṭ for kṝ, gṝ, tudādi dṛ and dhṛ, and pracch.
theorem fiveKiradi (a : Sounds) :
    augment (plain "kF") a .san = some (a, "isa".toList) ∧
    augment (plain "gF") a .san = some (a, "isa".toList) ∧
    augment ⟨"df", "tud"⟩ a .san = some (a, "isa".toList) ∧
    augment ⟨"Df", "tud"⟩ a .san = some (a, "isa".toList) ∧
    augment (plain "pracC") a .san = some (a, "isa".toList) ∧
    augment ⟨"Df", "bhu"⟩ a .san = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 7.2.76 | rudadiVal | For the five rudādi roots in direct contact with a modeled sārvadhātuka, iṭ is controlled by the initial sound.
theorem rudadiVal (a w : Sounds) (t : Tense) (r : Root)
    (h : r ∈ [plain "rud", plain "svap", plain "Svas", plain "an", plain "jakz"]) :
    augment r a (.sarva t w) =
      if w.head?.any valSound then some (a, 'i' :: w) else none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp +decide [augment, withSak, itAlone, Affix.body]

theorem rudadiBoundaries (a : Sounds) :
    augment (plain "rud") a (.sarva .present "ti".toList) = some (a, "iti".toList) ∧
    augment (plain "rud") a (.sarva .present "anti".toList) = none ∧
    augment (plain "svap") a (.other "tA".toList) = none ∧
    augment (plain "jAgf") a (.sarva .present "ti".toList) = none :=
  ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 7.2.77 | ishSe | Īś takes iṭ before present se and its imperative counterpart sva, excluding te.
theorem ishSe (a : Sounds) :
    augment (plain "IS") a (.sarva .present "se".toList) = some (a, "ise".toList) ∧
    augment (plain "IS") a (.sarva .imperative "sva".toList) = some (a, "isva".toList) ∧
    augment (plain "IS") a (.sarva .present "te".toList) = none :=
  ⟨rfl, rfl, rfl⟩

-- coverage: 7.2.78 | dhveHistory | Īḍ, jan and īś take iṭ for se and dhve, distinguishing derived loṭ dhvam from laṅ dhvam.
theorem dhveHistory (a : Sounds) (r : Root) (h : r ∈ [plain "Iq", plain "jan", plain "IS"]) :
    augment r a (.sarva .present "se".toList) = some (a, "ise".toList) ∧
    augment r a (.sarva .present "Dve".toList) = some (a, "iDve".toList) ∧
    augment r a (.sarva .imperative "Dvam".toList) = some (a, "iDvam".toList) ∧
    augment r a (.sarva .imperfect "Dvam".toList) = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### 7.2.79–81

The input word here is just the ending with its augments. This protects
the s of a preceding stem. The two liṅ branches distinguish ordinary
optative (sārvadhātuka) and benedictive (ārdhadhātuka). For the initial
ā of the dual endings the caller supplies ṅit status, including the effect
of 1.2.4 where applicable. Stop at iy, before y-loss and guṇa.

Kāśikā, 7.2.79–81, with the yāsuṭ + suṭ + ti sequence from the worked
example of 7.2.80:
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.79.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.80.htm
https://sanskritvidya.com/panini/7/2/80 and https://sanskritvidya.com/panini/7/2/81
-/

inductive Ending where
  | optative
  | benedictive
  | otherSarva (ngit : Bool)

def deleteS (w : Sounds) : Sounds :=
  w.dropLast.filter (· != 's') ++ w.getLast?.toList

def firstPass : Ending → Sounds → Sounds
  | .optative, w => deleteS w
  | _, w => w

-- coverage: 7.2.79 | nonfinalOnly | All nonfinal s sounds in a supplied sārvadhātuka liṅ ending are removed, its final segment is kept, and the benedictive escapes.
theorem nonfinalOnly (u : Sounds) (last : Char) :
    firstPass .optative (u ++ [last]) = u.filter (· != 's') ++ [last] ∧
    firstPass .benedictive (u ++ [last]) = u ++ [last] := by
  simp [firstPass, deleteS]

/-- On any nonempty ending a second pass cannot remove another sound,
even when the last sound is itself an s. -/
theorem deletionStable (u : Sounds) (last : Char) :
    firstPass .optative (firstPass .optative (u ++ [last])) =
      firstPass .optative (u ++ [last]) := by
  rw [(nonfinalOnly u last).1, (nonfinalOnly (u.filter (· != 's')) last).1]
  simp [List.filter_filter]

def replaceInitial (a : Sounds) (kind : Ending) (w : Sounds) : Sounds :=
  if a.getLast? == some 'a' then
    match kind, w with
    | .optative, 'y' :: 'A' :: rest => 'i' :: 'y' :: rest
    | .otherSarva true, 'A' :: rest => 'i' :: 'y' :: rest
    | _, _ => w
  else w

def processEnding (a : Sounds) (kind : Ending) (w : Sounds) : Sounds :=
  replaceInitial a kind (firstPass kind w)

-- coverage: 7.2.80 | yaAfterShortA | After a short a, an optative initial yā becomes iy with its remaining segments preserved.
theorem yaAfterShortA (u tail : Sounds) :
    replaceInitial (u ++ ['a']) .optative ('y' :: 'A' :: tail) = 'i' :: 'y' :: tail ∧
    replaceInitial (u ++ ['A']) .optative ('y' :: 'A' :: tail) = 'y' :: 'A' :: tail := by
  simp [replaceInitial]

/-- The yāsuṭ and suṭ s sounds both disappear before ti, while the
second s survives if final. The ārdhadhātuka branch retains both. -/
theorem optativeSequence :
    processEnding "paWa".toList .optative "yAssti".toList = "iyti".toList ∧
    processEnding "paWa".toList .optative "yAss".toList = "iys".toList ∧
    processEnding "cinu".toList .optative "yAssti".toList = "yAti".toList ∧
    processEnding "paWa".toList .benedictive "yAssti".toList = "yAssti".toList := by
  decide

-- coverage: 7.2.81 | ngitAfterShortA | In the modeled non-liṅ sārvadhātuka endings a short-a stem licenses initial ā to iy only under ṅit status.
theorem ngitAfterShortA (u tail : Sounds) (ngit : Bool) :
    processEnding (u ++ ['a']) (.otherSarva ngit) ('A' :: tail) =
      (if ngit then 'i' :: 'y' :: tail else 'A' :: tail) ∧
    processEnding (u ++ ['A']) (.otherSarva ngit) ('A' :: tail) = 'A' :: tail := by
  cases ngit <;> simp [processEnding, replaceInitial, firstPass]

theorem dualControls :
    processEnding "paca".toList (.otherSarva true) "Ate".toList = "iyte".toList ∧
    processEnding "paca".toList (.otherSarva true) "ATAm".toList = "iyTAm".toList ∧
    processEnding "cinv".toList (.otherSarva true) "Ate".toList = "Ate".toList ∧
    processEnding "paca".toList (.otherSarva true) "anti".toList = "anti".toList := by
  decide

end Panini.Batch.B168
