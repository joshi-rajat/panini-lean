import Std

/-!
# 3.1.22–41 · From a lexical base to a tense construction

Sources are the pinned sūtrapāṭha, entries 31022–31041 of
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
and the Kāśikā on the corresponding rules. In particular see
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.23.htm
and the adjacent pages for 22–36, 40–41, including the Nyāsa on 36.
For 37–39 see Vasu's examples and the Kāśikā at
https://brijs.github.io/ashtadhyayi-explorer/sutra/3.1.37/
https://brijs.github.io/ashtadhyayi-explorer/sutra/3.1.38/
https://avg-sanskrit.org/sutras/3-1-39.html

Strings are normalized, unprefixed stems in SLP1 (see
https://sanskritlibrary.org/help-text.html). Assume valid lexical input in
the senses specified below. One character denotes one sound. Marker letters
of the roots have already been dropped. Outputs preserve the boundary of
each affix and the input stem. They precede sandhi, ordinary grade changes,
ordinary reduplication, accent, pada selection and inflection. In particular,
the model never treats a written string ending in "i" as evidence of ṇic.
The lexicon and tense inventory are samples. An empty result means the
requested construction has no license in this fragment.
-/

namespace Panini.Batch.B033

inductive Base where
  | verb (text : String)
  | noun (text : String)
  deriving DecidableEq, Repr

inductive Meaning where
  | repeated | intense | crooked | blameAction | blameAgent
  | show | tellTruth | praise | trade | inherent | cause
  deriving DecidableEq, Repr

/-- The six sanādi affixes introduced locally in 3.1.22–30. -/
inductive Extension where
  | yaN | Ric | yak | Aya | IyaN | RiN
  deriving DecidableEq, Repr

inductive Suffix where
  | sanadi (a : Extension)
  | sya | tAsi | sip | Am
  deriving DecidableEq, Repr

inductive Stem where
  | bare (b : Base)
  | add (inner : Stem) (suffix : Suffix)
  deriving DecidableEq, Repr

def root (s : String) : Stem := .bare (.verb s)

def vowel (c : Char) : Bool := "aAiIuUfFxXeEoO".toList.contains c
def consonant (c : Char) : Bool :=
  "kKgGNcCjJYwWqQRtTdDnpPbBmyrlvSzsh".toList.contains c

/-- Once a consonant onset is found, count the vowels in the rest of the root. -/
def intensiveShape (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => consonant c && ((cs.filter vowel).length == 1)

/-- Treat kram and dram as the two motion examples of 23. The eight
lexemes of 24 are taken in the readings listed there. Here 23 and 24
restrict the meaning even if the ordinary structural test succeeds.
Outside these samples, assume an ordinary non-motion root. The two
usage restrictions on intensity follow the Kāśikā on 22. No vārttika
extensions of the one-vowel or consonant-initial condition are included. -/
def intensive (s : String) (m : Meaning) : Bool :=
  if s ∈ ["lup", "sad", "car", "jap", "jaB", "dah", "daS", "gF"] then
    m == .blameAction
  else if s ∈ ["kram", "dram"] then
    m == .crooked
  else
    intensiveShape s &&
      (m == .repeated || (m == .intense && !(s ∈ ["SuB", "ruc"])))

-- coverage: 3.1.22 | ordinary_intensive | One-vowel consonant-initial test with repeated and intensive readings and three exclusions.
theorem ordinary_intensive (c : Char) (cs : List Char) :
    (intensiveShape (String.mk (c :: cs)) = true ↔
      consonant c = true ∧ (cs.filter vowel).length = 1) ∧
    intensive "pac" .repeated = true ∧ intensive "jval" .intense = true ∧
    intensive "jAgf" .intense = false ∧ intensive "Ikz" .intense = false ∧
    intensive "ruc" .intense = false ∧ intensive "ruc" .repeated = true := by
  constructor
  · simp [intensiveShape]
  · decide

-- coverage: 3.1.23 | motion_restriction | For kram and dram only the winding-motion reading survives even though their shapes qualify.
theorem motion_restriction (m : Meaning) :
    intensiveShape "kram" = true ∧ intensiveShape "dram" = true ∧
    intensive "kram" m = (m == .crooked) ∧
    intensive "dram" m = (m == .crooked) := by
  exact ⟨by decide, by decide, rfl, rfl⟩

-- coverage: 3.1.24 | action_censure_only | All eight lexical cases require censure of the action, excluding censure of the agent and mere intensity.
theorem action_censure_only (s : String) (m : Meaning)
    (hs : s ∈ ["lup", "sad", "car", "jap", "jaB", "dah", "daS", "gF"]) :
    intensive s m = true ↔ m = .blameAction := by
  simp [intensive, hs]

/-- Root senses for the lexical selections are gup 'protect', dhūp
'heat', vicch 'move', ṛt as in 29 and kam as in 30. The two forms of
paṇ are distinguished by their meaning. For 25 we use just satya and
rūpa plus two curādi verbs. For 27 we use kaṇḍū and mantu as verbs. -/
def select (b : Base) (m : Meaning) : Option Extension :=
  match b with
  | .noun s =>
    if (s = "satya" ∧ m = .tellTruth) ∨ (s = "rUpa" ∧ m = .show)
    then some .Ric else none
  | .verb s =>
    match m with
    | .cause => some .Ric
    | .inherent =>
      if s ∈ ["cur", "cint"] then some .Ric
      else if s ∈ ["kaRqU", "mantu"] then some .yak
      else if s ∈ ["gup", "DUp", "vicC"] then some .Aya
      else if s = "ft" then some .IyaN
      else if s = "kam" then some .RiN
      else none
    | .praise => if s ∈ ["paR", "pan"] then some .Aya else none
    | _ => if intensive s m then some .yaN else none

inductive Following where
  | ardhadhatuka | other
  deriving DecidableEq, Repr

def extended (b : Base) (a : Extension) : Stem := .add (.bare b) (.sanadi a)

/-- Generate the licensed branches for the requested derivation. The
unextended branch in 31 is a genuine choice. No selection gives no
branches, which is distinct from giving that choice. -/
def derive (b : Base) (m : Meaning) (f : Following) : List Stem :=
  match select b m with
  | none => []
  | some a =>
    if f = .ardhadhatuka ∧ a ∈ [.Aya, .IyaN, .RiN] then
      [extended b a, .bare b]
    else [extended b a]

theorem intensive_branches (s : String) (m : Meaning) (f : Following)
    (hm : m ∈ [.repeated, .intense, .crooked, .blameAction, .blameAgent]) :
    derive (.verb s) m f =
      if intensive s m then [extended (.verb s) .yaN] else [] := by
  simp at hm
  cases h : intensive s m <;>
    rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    simp [derive, select, h]

-- coverage: 3.1.25 | lexical_nic | Two nominal sense pairings and two curadi roots receive nic without a causative reading.
theorem lexical_nic :
    derive (.noun "satya") .tellTruth .other = [extended (.noun "satya") .Ric] ∧
    derive (.noun "rUpa") .show .other = [extended (.noun "rUpa") .Ric] ∧
    derive (.noun "rUpa") .tellTruth .other = [] ∧
    derive (.verb "cur") .inherent .other = [extended (.verb "cur") .Ric] ∧
    derive (.verb "cint") .inherent .other = [extended (.verb "cint") .Ric] := by
  decide

-- coverage: 3.1.26 | causative_nic | Causative formation on any input root remains distinct from the two nominal derivations.
theorem causative_nic (s : String) (f : Following) :
    derive (.verb s) .cause f = [extended (.verb s) .Ric] ∧
    derive (.noun s) .cause f = [] := by
  simp [derive, select]

-- coverage: 3.1.27 | verbal_yak | Verbal kandu and mantu receive yak, with the homonymous nominal kandu excluded.
theorem verbal_yak (f : Following) :
    derive (.verb "kaRqU") .inherent f = [extended (.verb "kaRqU") .yak] ∧
    derive (.verb "mantu") .inherent f = [extended (.verb "mantu") .yak] ∧
    derive (.noun "kaRqU") .inherent f = [] := by
  cases f <;> decide

-- coverage: 3.1.28 | aya_senses | Aya on the five specified root readings, distinguishing praise from trade for pan with retroflex n.
theorem aya_senses :
    derive (.verb "gup") .inherent .other = [extended (.verb "gup") .Aya] ∧
    derive (.verb "DUp") .inherent .other = [extended (.verb "DUp") .Aya] ∧
    derive (.verb "vicC") .inherent .other = [extended (.verb "vicC") .Aya] ∧
    derive (.verb "paR") .praise .other = [extended (.verb "paR") .Aya] ∧
    derive (.verb "pan") .praise .other = [extended (.verb "pan") .Aya] ∧
    derive (.verb "paR") .trade .other = [] := by
  decide

-- coverage: 3.1.29 | rt_iyang | The sutra root rt takes iyang, with both retention and omission in the ardhadhatuka context.
theorem rt_iyang :
    derive (.verb "ft") .inherent .other = [extended (.verb "ft") .IyaN] ∧
    derive (.verb "ft") .inherent .ardhadhatuka =
      [extended (.verb "ft") .IyaN, root "ft"] := by
  decide

-- coverage: 3.1.30 | kam_ning | Kam in its own sense receives ning, distinguished from causative nic in the same environment.
theorem kam_ning :
    derive (.verb "kam") .inherent .other = [extended (.verb "kam") .RiN] ∧
    derive (.verb "kam") .inherent .ardhadhatuka =
      [extended (.verb "kam") .RiN, root "kam"] ∧
    derive (.verb "kam") .cause .ardhadhatuka = [extended (.verb "kam") .Ric] := by
  decide

-- coverage: 3.1.31 | omission_iff | A bare branch occurs precisely for the three local aya-family extensions when an ardhadhatuka follows.
theorem omission_iff (b : Base) (m : Meaning) (f : Following) :
    .bare b ∈ derive b m f ↔
      f = .ardhadhatuka ∧ select b m ∈ [some .Aya, some .IyaN, some .RiN] := by
  unfold derive
  cases select b m with
  | none => simp
  | some a => cases a <;> cases f <;> simp [extended]

/-- Test the outermost node only, on a previously licensed construction. -/
def isDhatu : Stem → Bool
  | .bare (.verb _) | .add _ (.sanadi _) => true
  | _ => false

inductive Lakara where
  | laT | lfT | lfN | luT | leT | liT | loT
  deriving DecidableEq, Repr

def future (x : Stem) (l : Lakara) : Option Stem :=
  if isDhatu x then
    match l with
    | .lfT | .lfN => some (.add x .sya)
    | .luT => some (.add x .tAsi)
    | _ => none
  else none

-- coverage: 3.1.32 | selected_is_dhatu | A selected sanadi extension of either base type feeds the future rule, which cannot reapply to the result.
theorem selected_is_dhatu (b : Base) (m : Meaning) (f : Following) (a : Extension)
    (h : select b m = some a) :
    extended b a ∈ derive b m f ∧ isDhatu (extended b a) = true ∧
    future (extended b a) .lfT = some (.add (extended b a) .sya) ∧
    future (.add (extended b a) .sya) .lfT = none := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [derive, h]
  split <;> simp

theorem nominal_to_future :
    future (.bare (.noun "rUpa")) .lfT = none ∧
    (derive (.noun "rUpa") .show .ardhadhatuka).filterMap (fun x => future x .lfT) =
      [.add (extended (.noun "rUpa") .Ric) .sya] := by
  decide

-- coverage: 3.1.33 | futures_iff | For arbitrary stems, sya is paired with lrt and lrng and tasi with lut, subject to dhatu status.
theorem futures_iff (x : Stem) (l : Lakara) :
    (future x l = some (.add x .sya) ↔
      isDhatu x = true ∧ (l = .lfT ∨ l = .lfN)) ∧
    (future x l = some (.add x .tAsi) ↔ isDhatu x = true ∧ l = .luT) := by
  cases h : isDhatu x <;> cases l <;> simp [future, h]

theorem aya_then_tasi :
    (derive (.verb "gup") .inherent .ardhadhatuka).filterMap (fun x => future x .luT) =
      [.add (extended (.verb "gup") .Aya) .tAsi, .add (root "gup") .tAsi] := by
  decide

/-- A Vedic candidate filter only. Bahulam allows evidence for both
presence (joṣiṣat) and absence (patāti). Actual distribution needs
attestation, so we make no claim of free variation for a given root. -/
def sipCandidates (x : Stem) (l : Lakara) : List Stem :=
  if isDhatu x ∧ l = .leT then [.add x .sip, x] else []

-- coverage: 3.1.34 | sip_candidates_iff | Necessary structural filter for Vedic sip and its absence before let, without predicting attestation.
theorem sip_candidates_iff (x y : Stem) (l : Lakara) :
    y ∈ sipCandidates x l ↔
      isDhatu x = true ∧ l = .leT ∧ (y = .add x .sip ∨ y = x) := by
  unfold sipCandidates
  split <;> simp_all [and_assoc]

/-!
### The ām constructions

For 36, restrict the phonological test to one-vowel roots, with tuk
already present where applicable. A heavy initial vowel in this domain
is long or followed by at least two consonants. This uses the weight
conventions of 1.4.11–12. We test the input before any guṇa caused by
the perfect. For 39, compute just the special reduplicant. Thus the
record of bhṛ still contains the original root after the new syllable bi.
-/

def ic (c : Char) : Bool := "iIuUfFxXeEoO".toList.contains c
def longVowel (c : Char) : Bool := "AIUFXeEoO".toList.contains c

def heavyIc (s : String) : Bool :=
  match s.toList with
  | [] => false
  | v :: cs =>
    ic v && cs.all consonant &&
      (longVowel v || decide (2 ≤ cs.length)) && s != "fcC"

/-- For this four-root group bh gives b, and h or hr gives j.
Short u is copied in hu, while the other three have i, including bhṛ. -/
def shluCopy (s : String) : Option String :=
  if s ∈ ["BI", "hrI", "Bf", "hu"] then
    let c := if s.toList.head? = some 'B' then 'b' else 'j'
    let v := if s.toList.getLast? = some 'u' then 'u' else 'i'
    some (String.mk [c, v])
  else none

inductive Token where
  | copy (syllable : String)
  | stem (x : Stem)
  | tense (l : Lakara)
  deriving DecidableEq, Repr

abbrev Form := List Token

def simple (x : Stem) (l : Lakara) : Form := [.stem x, .tense l]

/-- The only tense token follows the auxiliary. -/
def compound (x : Stem) (aux : String) (l : Lakara) : Form :=
  .stem (.add x .Am) :: simple (root aux) l

def amSeries (x : Stem) (copy : Option String) : List Form :=
  ["kf", "BU", "as"].map fun aux =>
    copy.toList.map Token.copy ++ compound x aux .liT

def lexicalPerfect (s : String) : List Form :=
  let x := root s
  if heavyIc s || s ∈ ["kAs", "day", "ay", "As"] then amSeries x none
  else if s ∈ ["uz", "vid", "jAgf"] then simple x .liT :: amSeries x none
  else
    match shluCopy s with
    | some c => simple x .liT :: amSeries x (some c)
    | none => [simple x .liT]

/-- Non-mantra fragment. Suppression of the 35 license in mantras is
explicit. No alternative Vedic perfect analysis is attempted. The
imperative is restricted to vid 'know' and projects out person and number.
For 36–41 no inference about mantra usage is intended. -/
def constructions (x : Stem) (l : Lakara) (mantra : Bool) : List Form :=
  if mantra then []
  else
    match l with
    | .liT =>
      match x with
      | .bare (.verb s) => lexicalPerfect s
      | .add _ (.sanadi _) => amSeries x none
      | _ => []
    | .loT =>
      if x = root "vid" then [simple x .loT, compound x "kf" .loT] else []
    | _ => []

-- coverage: 3.1.35 | derived_perfect | Kas and stems ending in any of the six local sanadi extensions require am in non-mantra lit.
theorem derived_perfect (x : Stem) (a : Extension) :
    constructions (root "kAs") .liT false = amSeries (root "kAs") none ∧
    constructions (.add x (.sanadi a)) .liT false =
      amSeries (.add x (.sanadi a)) none ∧
    constructions (.add x (.sanadi a)) .liT true = [] ∧
    constructions (.add x (.sanadi a)) .laT false = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem optional_suffix_changes_perfect :
    (derive (.verb "kam") .inherent .ardhadhatuka).flatMap
      (fun x => constructions x .liT false) =
       amSeries (extended (.verb "kam") .RiN) none ++ [simple (root "kam") .liT] := by
  decide

-- coverage: 3.1.36 | heavy_ic_perfect | A single initial ic vowel that is long or before a cluster licenses am, except rcch.
theorem heavy_ic_perfect (v : Char) (cs : List Char)
    (hi : ic v = true) (ht : cs.all consonant = true)
    (hw : longVowel v = true ∨ 2 ≤ cs.length)
    (hne : String.mk (v :: cs) ≠ "fcC") :
    constructions (root (String.mk (v :: cs))) .liT false =
      amSeries (root (String.mk (v :: cs))) none := by
  have hg : heavyIc (String.mk (v :: cs)) = true := by
    simp [heavyIc, hi, ht, hw, hne]
  simp [constructions, root, lexicalPerfect, hg]

theorem weight_and_exception :
    heavyIc "Ih" = true ∧ heavyIc "ucC" = true ∧
    heavyIc "iz" = false ∧ heavyIc "takz" = false ∧
    constructions (root "fcC") .liT false = [simple (root "fcC") .liT] := by
  decide

-- coverage: 3.1.37 | named_perfect | Day, ay and as with long a require am even though the ic test fails.
theorem named_perfect (s : String) (h : s ∈ ["day", "ay", "As"]) :
    heavyIc s = false ∧ constructions (root s) .liT false = amSeries (root s) none := by
  simp at h
  rcases h with rfl | rfl | rfl <;> decide

-- coverage: 3.1.38 | optional_perfect | Ush, vid in the sense of knowing and jagr permit both the simple perfect and the am series.
theorem optional_perfect (s : String) (h : s ∈ ["uz", "vid", "jAgf"]) :
    constructions (root s) .liT false =
      simple (root s) .liT :: amSeries (root s) none := by
  simp at h
  rcases h with rfl | rfl | rfl <;> rfl

-- coverage: 3.1.39 | shlu_perfect | All four roots also have a simple route, with the computed shlu reduplicant attached only on the am route.
theorem shlu_perfect :
    constructions (root "BI") .liT false =
      simple (root "BI") .liT :: amSeries (root "BI") (some "bi") ∧
    constructions (root "hrI") .liT false =
      simple (root "hrI") .liT :: amSeries (root "hrI") (some "ji") ∧
    constructions (root "Bf") .liT false =
      simple (root "Bf") .liT :: amSeries (root "Bf") (some "bi") ∧
    constructions (root "hu") .liT false =
      simple (root "hu") .liT :: amSeries (root "hu") (some "ju") := by
  decide

-- coverage: 3.1.40 | perfect_auxiliaries_iff | The post-am auxiliary in the lit series ranges over exactly kr, bhu and as, including the reduplicated series.
theorem perfect_auxiliaries_iff (x : Stem) (copy : Option String) (aux : String) :
    copy.toList.map Token.copy ++ compound x aux .liT ∈ amSeries x copy ↔
      aux = "kf" ∨ aux = "BU" ∨ aux = "as" := by
  cases copy <;> simp [amSeries, compound, simple, root]

-- coverage: 3.1.41 | vid_imperative | Vid retains its root vowel and alternates a simple imperative with am plus kr carrying the sole lot.
theorem vid_imperative :
    constructions (root "vid") .loT false =
      [[.stem (root "vid"), .tense .loT],
       [.stem (.add (root "vid") .Am), .stem (root "kf"), .tense .loT]] ∧
    compound (root "vid") "BU" .loT ∉ constructions (root "vid") .loT false ∧
    compound (root "vid") "BU" .liT ∈ constructions (root "vid") .liT false ∧
    constructions (root "uz") .loT false = [] := by
  decide

end Panini.Batch.B033
