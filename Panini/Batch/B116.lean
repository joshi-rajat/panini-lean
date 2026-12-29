import Std

/-!
# Affix choice in Aṣṭādhyāyī 5.4.21–40

The inputs are analysed bases in IAST. For abundance and purpose the
case is that of the expression in the paraphrase. The svārtha branch
takes a lexical citation form and facts about its use. Lists contain
positive affix alternatives supplied by this fragment only. An empty
list makes no assertion about other rules. Bare paraphrases, accent,
inflection, Vedic supplements, and competing derivations are outside
the model. In particular no claim is made about the obligatoriness
of the two praise affixes (compare the Bālamanoramā on 5.4.40).

References:
* Pāṇini text, pinned entries 2301–2320 at
  https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
* Kāśikāvṛtti ad 5.4.21–40, examples and inherited conditions, at
  https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/चतुर्थः_पादः
* Kāśikā and Nyāsa at https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.22.htm
  and corresponding pages 5.4.23–40, especially .29 and .38 for the
  restricted gaṇa entries, .34 for ṭhak and shortening, .36 for the
  message interpretation, and .37 for the plant vs preparation contrast.
-/

namespace Panini.Batch.B116

/-- Keep the markers distinct even where surface segments coincide.
The constructors represent mayaṭ, ṭhak, ñya, yat, tal, ka, kan, aṇ,
tikan, sa and sna respectively. -/
inductive Affix where
  | mayat | thak | nya | yat | tal | ka | kan | an | tikan | sa | sna
  deriving DecidableEq, Repr

/-- A small spelling calculation for the *examples* below. This is
initial-vowel vṛddhi in the supported monophthong inventory (7.2.117–118).
The inputs used here have no initial diphthong or syllabic liquid to grade. -/
def strengthen : List Char → List Char
  | [] => []
  | 'a' :: xs | 'ā' :: xs => 'ā' :: xs
  | 'i' :: xs | 'ī' :: xs | 'e' :: xs => 'a' :: 'i' :: xs
  | 'u' :: xs | 'ū' :: xs | 'o' :: xs => 'a' :: 'u' :: xs
  | x :: xs => x :: strengthen xs

/-- Limited final-vowel elision before -ya, -ika and -a (cf. 6.4.148). -/
def trimFinal (xs : List Char) : List Char :=
  match xs.reverse with
  | 'a' :: ys | 'ā' :: ys | 'i' :: ys | 'ī' :: ys => ys.reverse
  | _ => xs

/-- The final u in bandhu has guṇa before the vowel of aṇ, giving
av at the boundary (6.4.146 and 6.1.78). -/
def beforeAn (xs : List Char) : List Char :=
  match xs.reverse with
  | 'u' :: ys => ys.reverse ++ ['a', 'v']
  | _ => trimFinal xs

/-- Witness stems, without case endings. ṭhak uses -ika (7.3.50).
The special shortening in upāya, retroflexion in karman and devoicing
in mṛd are local spelling conventions. The tal and clay examples
include the feminine ending. Only the tested input shapes are intended. -/
def spell (w : String) : Affix → String
  | .mayat => w ++ "maya"
  | .thak =>
      let b := if w = "upāya" then "upaya" else w
      String.mk (trimFinal (strengthen b.toList)) ++ "ika"
  | .nya => String.mk (trimFinal (strengthen w.toList)) ++ "ya"
  | .yat => String.mk (trimFinal w.toList) ++ "ya"
  | .tal => w ++ "tā"
  | .ka | .kan => w ++ "ka"
  | .an =>
      let b := if w = "karman" then "karmaṇ" else w
      String.mk (beforeAn (strengthen b.toList)) ++ "a"
  | .tikan => w.dropRight 1 ++ "ttikā"
  | .sa => w.dropRight 1 ++ "tsā"
  | .sna => w.dropRight 1 ++ "tsnā"

inductive Case where
  | nominative | dative | other
  deriving DecidableEq, Repr

/-! ## 5.4.21–22
We use the abundance interpretation. Number counts referents, so the
plural threshold is three (cf. 1.4.21–22). Mere plurality does not
establish abundance. Collective formation is restricted to the two
inanimate examples in the Kāśikā, referred by the Nyāsa to 4.2.47.
-/

def abundance (w : String) (k : Case) (plentiful : Bool) (n : Nat) : List Affix :=
  if k = .nominative ∧ plentiful = true then
    .mayat :: (if 3 ≤ n ∧ w ∈ ["modaka", "śaṣkulī"] then [.thak] else [])
  else []

-- coverage: 5.4.21 | mayat_iff | Nominative abundance licenses mayaṭ regardless of referent count.
theorem mayat_iff (w : String) (k : Case) (p : Bool) (n : Nat) :
    Affix.mayat ∈ abundance w k p n ↔ k = .nominative ∧ p = true := by
  unfold abundance
  split <;> simp_all

-- coverage: 5.4.22 | collective_iff | Plural abundant modaka and śaṣkulī add collective ṭhak alongside mayaṭ.
theorem collective_iff (w : String) (k : Case) (p : Bool) (n : Nat) :
    abundance w k p n = [.mayat, .thak] ↔
      (k = .nominative ∧ p = true) ∧ 3 ≤ n ∧ w ∈ ["modaka", "śaṣkulī"] := by
  unfold abundance
  split
  · split <;> simp_all
  · simp_all

theorem abundance_examples :
    (abundance "anna" .nominative true 1).map (spell "anna") = ["annamaya"] ∧
    (abundance "modaka" .nominative true 3).map (spell "modaka") =
      ["modakamaya", "maudakika"] ∧
    (abundance "śaṣkulī" .nominative true 3).map (spell "śaṣkulī") =
      ["śaṣkulīmaya", "śāṣkulika"] ∧
    abundance "modaka" .nominative true 2 = [.mayat] ∧
    abundance "modaka" .nominative false 100 = [] := by decide

/-! ## 5.4.24–26
The compound is already segmented into preceding members and final
member. Only compounds with a nonempty first part are tested as
devatā-final. Bare devatā in the dative is outside the sample.
The two explicit extensions and atithi refer to uncompounded words.
-/

def purpose (init : List String) (last : String) (k : Case) (intended : Bool) :
    List Affix :=
  if k = .dative ∧ intended = true then
    match init with
    | _ :: _ => if last = "devatā" then [.yat] else []
    | [] =>
        if last ∈ ["pāda", "argha"] then [.yat]
        else if last = "atithi" then [.nya] else []
  else []

-- coverage: 5.4.24 | compound_yat_iff | Segmented compounds require final devatā and dative purpose.
theorem compound_yat_iff (x : String) (xs : List String) (w : String)
    (k : Case) (t : Bool) :
    purpose (x :: xs) w k t = [.yat] ↔
      (k = .dative ∧ t = true) ∧ w = "devatā" := by
  unfold purpose
  split
  · simp_all
  · simp_all

-- coverage: 5.4.25 | simple_yat_iff | Dative purpose yat on simple pāda and argha, excluding Vedic supplements.
theorem simple_yat_iff (w : String) (k : Case) (t : Bool) :
    purpose [] w k t = [.yat] ↔
      (k = .dative ∧ t = true) ∧ (w = "pāda" ∨ w = "argha") := by
  unfold purpose
  split
  · simp only
    split
    · simp_all
    · split <;> simp_all
  · simp_all

-- coverage: 5.4.26 | guest_iff | Simple atithi inherits dative purpose and changes the suffix to ñya.
theorem guest_iff (k : Case) (t : Bool) :
    purpose [] "atithi" k t = [.nya] ↔ k = .dative ∧ t = true := by
  cases k <;> cases t <;> decide

theorem purpose_examples :
    (purpose ["agni"] "devatā" .dative true).map (spell "agnidevatā") = ["agnidevatya"] ∧
    (purpose [] "pāda" .dative true).map (spell "pāda") = ["pādya"] ∧
    (purpose [] "argha" .dative true).map (spell "argha") = ["arghya"] ∧
    (purpose [] "atithi" .dative true).map (spell "atithi") = ["ātithya"] ∧
    purpose ["devatā"] "agni" .dative true = [] ∧
    purpose ["agni"] "devatā" .nominative true = [] ∧
    purpose [] "atithi" .dative false = [] := by decide

/-! ## 5.4.23 and 5.4.27–40, svārtha
A hue is sampled before, during and after the observed event. The
transient pattern is a sufficient test within these three observations.
A dyed surface may retain its colour. For lohita, use as the name of a
gem is an independent possibility.
-/

structure Hue where
  gem : Bool
  before : Bool
  now : Bool
  later : Bool
  dyed : Bool
  deriving Repr

def surfaceColour (h : Hue) : Bool :=
  h.now && (h.dyed || (!h.before && !h.later))

/-- A prior commission is either absent or records a content identifier.
Utterance and completed action are coded in the same space of instructions.
For a task we consider only cases in which the speech was actually heard. -/
structure Speech where
  commission : Option Nat
  utterance : Nat
  deriving Repr

def relayed (s : Speech) : Bool := s.commission == some s.utterance

inductive Reading where
  | plain | tradition | season | animal | vedicCompletion
  | hue (h : Hue)
  | words (s : Speech)
  | task (s : Speech) (heardAt performedAt action : Nat)
  | preparation | plantKind | bodyPart | praise
  deriving Repr

/-- Selected gaṇa members, with restricted senses handled separately.
The word itiha stands for the lexicalized particle pair iti ha. -/
def yavaGroup := ["yāva", "maṇi", "asthi", "caṇḍa", "pīta", "stamba", "jñāta"]
def vinayaGroup := ["vinaya", "samaya", "upāya", "saṅgati", "upacāra", "vyavahāra",
                    "samūha", "viśeṣa", "atyaya"]
def prajnaGroup := ["prajña", "pratyakṣa", "vidyā", "manas", "devatā", "bandhu"]

/-- The first dispatch is lexical. The same factual test on hue or
speech can then influence two distinct lexemes. The output records
only the requested reading. In particular, unqualified clay and
explicit praise of clay are separate requests. -/
def own (w : String) (r : Reading) : List Affix :=
  if w ∈ ["ananta", "āvasatha", "bheṣaja"] then [.nya]
  else if w = "itiha" then
    match r with
    | .tradition => [.nya]
    | _ => []
  else if w = "deva" then [.tal]
  else if w = "avi" then [.ka]
  else if w ∈ yavaGroup then [.kan]
  else if w ∈ vinayaGroup then [.thak]
  else if w ∈ prajnaGroup then [.an]
  else match r with
    | .season => if w ∈ ["uṣṇa", "śīta"] then [.kan] else []
    | .animal => if w ∈ ["lūna", "viyāta"] then [.kan] else []
    | .vedicCompletion => if w = "snāta" then [.kan] else []
    | .hue h =>
        if w = "lohita" then
          if h.gem || surfaceColour h then [.kan] else []
        else if w = "kāla" ∧ surfaceColour h = true then [.kan] else []
    | .words s => if w = "vāc" ∧ relayed s = true then [.thak] else []
    | .task s heard done action =>
        if w = "karman" ∧ relayed s = true ∧ heard < done ∧ action = s.utterance
        then [.an] else []
    | .preparation => if w = "oṣadhi" then [.an] else []
    | .bodyPart => if w = "śrotra" then [.an] else []
    | .plain => if w = "mṛd" then [.tikan] else []
    | .praise => if w = "mṛd" then [.sa, .sna] else []
    | _ => []

def derivatives (w : String) (r : Reading) : List String :=
  (own w r).map (spell w)

-- coverage: 5.4.23 | nya_stems | Vṛddhi and -ya in three lexical bases and the transmitted iti ha expression.
theorem nya_stems :
    derivatives "ananta" .plain = ["ānantya"] ∧
    derivatives "āvasatha" .plain = ["āvasathya"] ∧
    derivatives "itiha" .tradition = ["aitihya"] ∧
    derivatives "bheṣaja" .plain = ["bhaiṣajya"] ∧
    derivatives "itiha" .plain = [] ∧ derivatives "atithi" .plain = [] := by decide

-- coverage: 5.4.27 | deva_to_devata | Svārtha tal yields devatā, eligible as the final member under dative purpose.
theorem deva_to_devata (x : String) (xs : List String) :
    own "deva" .plain = [.tal] ∧ derivatives "deva" .plain = ["devatā"] ∧
    purpose [] "deva" .dative true = [] ∧
    (derivatives "deva" .plain).flatMap
      (fun d => purpose (x :: xs) d .dative true) = [.yat] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 5.4.28 | avi_ka | Svārtha avi and yāva show the same ending with distinct ka and kan analyses.
theorem avi_ka :
    own "avi" .plain = [.ka] ∧ Affix.kan ∉ own "avi" .plain ∧
    derivatives "avi" .plain = ["avika"] ∧
    own "yāva" .plain = [.kan] ∧ derivatives "yāva" .plain = ["yāvaka"] ∧
    (∀ w, spell w .ka = spell w .kan) := by
  exact ⟨rfl, by decide, rfl, rfl, rfl, fun _ => rfl⟩

-- coverage: 5.4.29 | yava_restrictions | Selected yāvādi bases with seasonal, animal and Vedic-completion sense restrictions.
theorem yava_restrictions :
    (∀ w ∈ yavaGroup, own w .plain = [.kan]) ∧
    derivatives "uṣṇa" .season = ["uṣṇaka"] ∧ derivatives "uṣṇa" .plain = [] ∧
    derivatives "śīta" .season = ["śītaka"] ∧ derivatives "śīta" .animal = [] ∧
    derivatives "lūna" .animal = ["lūnaka"] ∧ derivatives "lūna" .season = [] ∧
    derivatives "viyāta" .animal = ["viyātaka"] ∧
    derivatives "snāta" .vedicCompletion = ["snātaka"] ∧
    derivatives "snāta" .plain = [] := by
  constructor
  · intro w h
    simp [yavaGroup] at h
    rcases h with h | h | h | h | h | h | h <;> subst w <;> rfl
  · decide

-- coverage: 5.4.30 | gemstone | The gem use licenses lohita independently of the 5.4.31–32 surface conditions.
theorem gemstone (b n l d : Bool) :
    derivatives "lohita" (.hue ⟨true, b, n, l, d⟩) = ["lohitaka"] ∧
    derivatives "lohita" (.hue ⟨false, b, false, l, d⟩) = [] := by
  exact ⟨rfl, rfl⟩

-- coverage: 5.4.31 | transient_iff | In an undyed non-gem sample, only an isolated occurrence of the hue licenses kan.
theorem transient_iff (b n l : Bool) :
    own "lohita" (.hue ⟨false, b, n, l, false⟩) = [.kan] ↔
      b = false ∧ n = true ∧ l = false := by
  cases b <;> cases n <;> cases l <;> decide

-- coverage: 5.4.32 | dyed_colour | Dye permits lohita even for lasting red, unlike lasting natural red.
theorem dyed_colour (b l : Bool) :
    derivatives "lohita" (.hue ⟨false, b, true, l, true⟩) = ["lohitaka"] ∧
    derivatives "lohita" (.hue ⟨false, true, true, true, false⟩) = [] := by
  exact ⟨rfl, rfl⟩

-- coverage: 5.4.33 | kala_inheritance | Kāla shares the transient and dye conditions of lohita without the gem extension.
theorem kala_inheritance (g b n l d : Bool) :
    own "kāla" (.hue ⟨g, b, n, l, d⟩) =
      own "lohita" (.hue ⟨false, b, n, l, d⟩) ∧
    derivatives "kāla" (.hue ⟨true, true, true, true, false⟩) = [] ∧
    derivatives "kāla" (.hue ⟨false, false, true, false, false⟩) = ["kālaka"] ∧
    derivatives "kāla" (.hue ⟨false, true, true, true, true⟩) = ["kālaka"] := by
  refine ⟨?_, rfl, rfl, rfl⟩
  change (if "kāla" = "kāla" ∧ surfaceColour ⟨g,b,n,l,d⟩ = true then
      [Affix.kan] else []) = _
  simp only [true_and, eq_self]
  rfl

-- coverage: 5.4.34 | vinaya_thak | Nine vinayādi members with ṭhak, including the upāya shortening contrast.
theorem vinaya_thak :
    (∀ w ∈ vinayaGroup, own w .plain = [.thak]) ∧
    derivatives "vinaya" .plain = ["vainayika"] ∧
    derivatives "samaya" .plain = ["sāmayika"] ∧
    derivatives "upāya" .plain = ["aupayika"] ∧
    "aupāyika" ∉ derivatives "upāya" .plain := by
  constructor
  · intro w h
    simp [vinayaGroup] at h
    rcases h with h | h | h | h | h | h | h | h | h <;> subst w <;> rfl
  · decide

-- coverage: 5.4.35 | message_iff | Vāc takes ṭhak for a relay whose content matches a prior commission.
theorem message_iff (s : Speech) :
    own "vāc" (.words s) = [.thak] ↔ s.commission = some s.utterance := by
  change (if "vāc" = "vāc" ∧ relayed s = true then [Affix.thak] else []) = _ ↔ _
  simp [relayed]

-- coverage: 5.4.36 | task_iff | Karman inherits the message test and requires subsequent execution of the same instruction.
theorem task_iff (s : Speech) (heard done action : Nat) :
    own "karman" (.task s heard done action) = [.an] ↔
      own "vāc" (.words s) = [.thak] ∧ heard < done ∧ action = s.utterance := by
  rw [message_iff]
  change (if "karman" = "karman" ∧ relayed s = true ∧ heard < done ∧
      action = s.utterance then [Affix.an] else []) = _ ↔ _
  simp [relayed]

theorem message_examples :
    derivatives "vāc" (.words ⟨some 4, 4⟩) = ["vācika"] ∧
    derivatives "vāc" (.words ⟨none, 4⟩) = [] ∧
    derivatives "karman" (.task ⟨some 4, 4⟩ 1 2 4) = ["kārmaṇa"] ∧
    derivatives "karman" (.task ⟨some 4, 4⟩ 2 1 4) = [] ∧
    derivatives "karman" (.task ⟨some 4, 4⟩ 1 2 5) = [] ∧
    derivatives "karman" (.task ⟨some 3, 4⟩ 1 2 4) = [] := by decide

-- coverage: 5.4.37 | medicine_contrast | The oṣadhi preparation gives auṣadha while a plant kind does not.
theorem medicine_contrast :
    own "oṣadhi" .preparation = [.an] ∧
    derivatives "oṣadhi" .preparation = ["auṣadha"] ∧
    derivatives "oṣadhi" .plantKind = [] ∧
    derivatives "bheṣaja" .preparation = ["bhaiṣajya"] := by decide

-- coverage: 5.4.38 | prajna_an | Six prajñādi members and the śrotra body-part condition, distinguishing prajñā.
theorem prajna_an :
    (∀ w ∈ prajnaGroup, own w .plain = [.an]) ∧
    derivatives "prajña" .plain = ["prājña"] ∧ derivatives "prajñā" .plain = [] ∧
    derivatives "bandhu" .plain = ["bāndhava"] ∧
    derivatives "devatā" .plain = ["daivata"] ∧
    derivatives "śrotra" .bodyPart = ["śrautra"] ∧ derivatives "śrotra" .plain = [] := by
  constructor
  · intro w h
    simp [prajnaGroup] at h
    rcases h with h | h | h | h | h | h <;> subst w <;> rfl
  · decide

-- coverage: 5.4.39 | ordinary_clay | Ordinary mṛd licenses tikan, producing the feminine stem mṛttikā.
theorem ordinary_clay :
    own "mṛd" .plain = [.tikan] ∧ derivatives "mṛd" .plain = ["mṛttikā"] ∧
    Affix.sa ∉ own "mṛd" .plain ∧ Affix.sna ∉ own "mṛd" .plain := by decide

-- coverage: 5.4.40 | praised_clay | Explicit praise of mṛd gives two distinct alternatives sa and sna.
theorem praised_clay :
    own "mṛd" .praise = [.sa, .sna] ∧
    derivatives "mṛd" .praise = ["mṛtsā", "mṛtsnā"] ∧
    (derivatives "mṛd" .praise).Nodup ∧ own "jala" .praise = [] := by decide

/-- Inverting the classifier rules out every other modelled reading
for five restricted bases, including readings carrying arbitrary data. -/
theorem restricted_readings (r : Reading) :
    (own "itiha" r = [.nya] ↔ r = .tradition) ∧
    (own "snāta" r = [.kan] ↔ r = .vedicCompletion) ∧
    (own "oṣadhi" r = [.an] ↔ r = .preparation) ∧
    (own "śrotra" r = [.an] ↔ r = .bodyPart) ∧
    (own "mṛd" r = [.tikan] ↔ r = .plain) := by
  cases r <;> repeat' first
    | apply And.intro
    | exact iff_of_true rfl rfl
    | exact iff_of_false (by first | change ([] : List Affix) ≠ _; simp | decide) (by simp)

private theorem multiple_switch (p : Prop) [Decidable p] (xs ys : List Affix) :
    1 < (if p then xs else ys).length ↔
      (p ∧ 1 < xs.length) ∨ (¬p ∧ 1 < ys.length) := by
  by_cases hp : p <;> simp [hp]

/-- Across the entire svārtha classifier, explicit praise of clay
is the only input generating more than one positive affix choice.
This excludes the separate abundance construction of 5.4.21–22. -/
theorem multiple_iff_praised_clay (w : String) (r : Reading) :
    1 < (own w r).length ↔ w = "mṛd" ∧ r = .praise := by
  constructor
  · intro h
    unfold own at h
    simp only [multiple_switch, List.length_singleton, Nat.lt_irrefl, and_false, false_or] at h
    rcases h with ⟨_, (⟨_, bad⟩ | ⟨_, _, _, _, _, _, h⟩)⟩
    · split at bad <;> simp at bad
    · cases r <;> simp [multiple_switch] at h
      exact ⟨h, rfl⟩
  · rintro ⟨rfl, rfl⟩
    decide

end Panini.Batch.B116
