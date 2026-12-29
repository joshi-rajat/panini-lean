import Std

/-!
# Pāṇini 5.1.116–135, from vati to the bhāva and karman affixes

The operation returns **local proposals**, before competition from other
rules. In particular an overlapping lexical and phonological prescription
can leave two special affixes in the list. The order confers no priority.
An empty list means only that this fragment made no proposal.

Sources
* Text, segmentation, inherited words and paraphrases (s, pc, an, ss)
  https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
* Kāśikāvṛtti 5.1.116–136, for the contrastive examples, gaṇas, scope of
  5.1.120–121, extension to karman in 5.1.124, and the senses in 5.1.134–135
  https://sa.wikisource.org/w/index.php?title=काशिका/पञ्चमोऽध्यायः/प्रथमः_पादः&oldid=90400

The input is analysed. A case describes the paraphrase before derivation.
Spellings are SLP1, one character per sound, without accent, pluta, or
sandhi across the boundary with the proposed suffix. Lexical lists are
samples, with the particular meanings used by the commentary. Compound
analysis and discourse context are supplied separately. The rules for
karman are tested on positive bases. We leave karman on negative compounds
outside the interpretation. The separate brahman prescription at 5.1.136,
alternative divisions of 5.1.125, vārttikas, general it removal, vṛddhi and
inflection are outside this fragment.
-/

namespace Panini.Batch.B101

inductive Case where
  | nom | acc | instr | dat | abl | gen | loc
  deriving DecidableEq, Repr

inductive Affix where
  | vati | tva | tal | imanic | syan | yat | ya | dhak | yak | anj | an | vun | cha
  deriving DecidableEq, Repr

/-- The visible base at the point of attachment and the technical affix.
For example, anj and an are अञ् and अण् respectively. -/
abbrev Proposal := String × Affix

inductive Source where
  | nominal (paraphrase : Case)
  | upasarga
  deriving DecidableEq, Repr

inductive Frame where
  | iva
  | worthy (isAction : Bool)
  | rootMeaning (withParticipant : Bool)
  deriving DecidableEq, Repr

/-- The 5.1.117 arm is limited to actions, following the pinned paraphrase.
5.1.118 concerns a preverb conveying verbal meaning with a participant. -/
def compareVati (stem : String) (src : Source) (f : Frame) (vedic : Bool) :
    Option Proposal :=
  match src, f with
  | .nominal .loc, .iva | .nominal .gen, .iva
  | .nominal .acc, .worthy true => some (stem, .vati)
  | .upasarga, .rootMeaning true => if vedic then some (stem, .vati) else none
  | _, _ => none

-- coverage: 5.1.116 | iva_cases | Local vati in the locative and genitive iva frames
theorem iva_cases (s : String) (c : Case) (vedic : Bool) :
    compareVati s (.nominal c) .iva vedic = some (s, .vati) ↔
      c = .loc ∨ c = .gen := by
  cases c <;> simp [compareVati]

-- coverage: 5.1.117 | worthy_action | Accusative paraphrase for a worthy action in the vati fragment
theorem worthy_action (s : String) (c : Case) (vedic act : Bool) :
    compareVati s (.nominal c) (.worthy act) vedic = some (s, .vati) ↔
      c = .acc ∧ act = true := by
  cases c <;> cases act <;> simp [compareVati]

-- coverage: 5.1.118 | vedic_preverb | Vedic preverb in the root sense with a participant
theorem vedic_preverb (s : String) (src : Source) (vedic participant : Bool) :
    compareVati s src (.rootMeaning participant) vedic = some (s, .vati) ↔
      src = .upasarga ∧ vedic = true ∧ participant = true := by
  cases src with
  | nominal c => cases c <;> cases participant <;> simp [compareVati]
  | upasarga => cases participant <;> cases vedic <;> simp [compareVati]

/-- Mathurā and Devadatta contrast with the accusative in the action frame.
The ordinary-language control keeps the Vedic preverb and sense fixed. -/
theorem vati_examples :
    compareVati "maTurA" (.nominal .loc) .iva false = some ("maTurA", .vati) ∧
    compareVati "devadatta" (.nominal .gen) .iva false = some ("devadatta", .vati) ∧
    compareVati "rAjan" (.nominal .acc) (.worthy true) false = some ("rAjan", .vati) ∧
    compareVati "rAjan" (.nominal .acc) .iva false = none ∧
    compareVati "ni" .upasarga (.rootMeaning true) true = some ("ni", .vati) ∧
    compareVati "ni" .upasarga (.rootMeaning true) false = none := by decide

/-! ## Input to the genitive constructions -/

inductive Formation where
  | single
  | tatpurusa (initialNaY : Bool)
  | bahuvrihi (initialNaY : Bool)
  | dvandva
  deriving DecidableEq, Repr

structure Base where
  word : String
  formation : Formation := .single
  deriving DecidableEq, Repr

inductive Meaning where
  | bhava | karman
  deriving DecidableEq, Repr

/-- The two readings of tadaveta are distinguished. -/
inductive Occasion where
  | ordinary | boast | disparage | attain | understand
  deriving DecidableEq, Repr

/-- For the disputed item we follow the pinned yudha reading. The cited
Wikisource transcription instead has budha. Tests use undisputed entries. -/
def naYExceptions : List String :=
  ["acatura", "asaMgata", "alavaRa", "avawa", "ayuDa", "akata", "arasa", "alasa"]

def barred (b : Base) : Bool :=
  b.formation == .tatpurusa true && !naYExceptions.contains b.word

/-! ## Shape tests for 5.1.131–132

We consider vowel-final stems with simple vowels or ordinary long vowels
and diphthongs. A short vowel followed by fewer than two consonants is
light in this sample. We exclude anusvāra, visarga and optional prosodic
readings. The scan starts just before the last vowel and moves left.
-/

inductive Weight where
  | light | heavy
  deriving DecidableEq, Repr

def shortVowel (c : Char) : Bool := "aiufx".toList.contains c
def vowel (c : Char) : Bool := shortVowel c || "AIUFXeEoO".toList.contains c
def ik (c : Char) : Bool := "iIuUfFxX".toList.contains c

def preceding (gap : Nat) : List Char → Option Weight
  | [] => none
  | c :: cs =>
    if vowel c then
      if shortVowel c && gap < 2 then some .light else some .heavy
    else preceding (gap + 1) cs

def laghuIk (w : String) : Bool :=
  let rev := w.toList.reverse
  rev.head?.any ik && preceding 0 rev.tail == some .light

/-- For upottama the Kāśikā requires at least three syllables. The
y-upadhā test concerns a sound, the heaviness test a syllable. -/
def guruY (w : String) : Bool :=
  let rev := w.toList.reverse
  rev.head?.any vowel && rev[1]? == some 'y' &&
    (rev.filter vowel).length ≥ 3 && preceding 0 rev.tail == some .heavy

theorem light_before_one (c a : Char) (rest : List Char)
    (hc : vowel c = false) (ha : shortVowel a = true) :
    preceding 0 (c :: a :: rest) = some .light := by
  have hv : vowel a = true := by simp [vowel, ha]
  simp [preceding, hc, hv, ha]

theorem cluster_weighs_down (c d a : Char) (rest : List Char)
    (hc : vowel c = false) (hd : vowel d = false) (ha : vowel a = true) :
    preceding 0 (c :: d :: a :: rest) = some .heavy := by
  simp [preceding, hc, hd, ha]

/-- Even a y-upadhā stem that ends in ik cannot pass both weight tests. -/
theorem shape_tests_disjoint (w : String) (h : laghuIk w = true) :
    guruY w = false := by
  simp only [laghuIk, Bool.and_eq_true, beq_iff_eq] at h
  unfold guruY
  simp only [h.2]
  simp

/-! ## Later proposals

Lexical checks use the whole base. The productive -pati and -hāyana tests
assume the ending really is that member of the compound. Descriptions of
living species and ages and the named ritual offices are restricted to the
cited senses. We retain one proposal for an affix with several triggers.
-/

def prthvadi (w : String) : Bool :=
  ["pfTu", "mfdu", "mahat", "pawu", "laGu", "guru"].contains w

def colorOrDrdha (w : String) : Bool :=
  ["Sukla", "kfzRa"].contains w || ["dfQa", "jaqa", "lavaRa"].contains w

def qualityOrBrahmana (w : String) : Bool :=
  ["jaqa", "Sukla", "kfzRa", "dfQa"].contains w ||
  ["brAhmaRa", "mARava", "alasa", "kapi", "rAjan"].contains w

def speciesAgeOrUdgatr (w : String) : Bool :=
  ["aSva", "uzwra"].contains w || ["kumAra", "kiSora"].contains w ||
  ["udgAtf", "unnetf"].contains w

def contextualVun (w : String) (o : Occasion) : Bool :=
  ["gArgya", "kaWa"].contains w && o != .ordinary

def endsIn (w ending : String) : Bool :=
  ending.toList.reverse.isPrefixOf w.toList.reverse

def specialTest (b : Base) (m : Meaning) (o : Occasion) : Affix → Bool
  | .imanic => m == .bhava && (prthvadi b.word || colorOrDrdha b.word)
  | .syan => (m == .bhava && colorOrDrdha b.word) || qualityOrBrahmana b.word
  | .yat => b.word == "stena"
  | .ya => b.word == "saKi"
  | .dhak => b.word == "kapi" || b.word == "jYAti"
  | .yak => endsIn b.word "pati" || ["purohita", "rAjan"].contains b.word
  | .anj => speciesAgeOrUdgatr b.word
  | .an => endsIn b.word "hAyana" || ["yuvan", "sTavira"].contains b.word ||
      laghuIk b.word
  | .vun => guruY b.word || b.formation == .dvandva ||
      ["manojYa", "kalyARa"].contains b.word || contextualVun b.word o
  | .cha => ["acCAvAka", "potf", "pratiprasTAtf"].contains b.word
  | _ => false

def specials : List Affix :=
  [.imanic, .syan, .yat, .ya, .dhak, .yak, .anj, .an, .vun, .cha]

def additions (b : Base) (m : Meaning) (o : Occasion) : List Affix :=
  if barred b then [] else specials.filter (specialTest b m o)

/-- The 5.1.119 pair is retained alongside exceptions under 5.1.120.
For karman we emit the pair only with a positive 5.1.124–135 trigger. -/
def offers (b : Base) (c : Case) (m : Meaning) (o : Occasion := .ordinary) :
    List Affix :=
  if c = .gen then
    (if m = .bhava ∨ additions b m o ≠ [] then [.tva, .tal] else []) ++ additions b m o
  else []

/-- Apply the specific na deletion of 5.1.125 to the selected base.
All other candidates preserve the input at this stage. -/
def propose (b : Base) (c : Case) (m : Meaning) (a : Affix)
    (o : Occasion := .ordinary) : Option Proposal :=
  if a ∈ offers b c m o then
    some ((if a = .yat then String.mk ((b.word.toList.reverse.drop 2).reverse) else b.word), a)
  else none

def simple (w : String) : Base := ⟨w, .single⟩

/-- A special suffix can never enter through the default pair.
This separates the lexical and structural tests from their shared scope. -/
theorem special_iff (b : Base) (c : Case) (m : Meaning) (o : Occasion)
    (a : Affix) (ha : a ∈ specials) :
    a ∈ offers b c m o ↔ c = .gen ∧ barred b = false ∧ specialTest b m o a = true := by
  have ht : a ≠ .tva := by
    intro h
    subst a
    exact (by decide : Affix.tva ∉ specials) ha
  have hl : a ≠ .tal := by
    intro h
    subst a
    exact (by decide : Affix.tal ∉ specials) ha
  have hr : a ∈ additions b m o ↔ barred b = false ∧ specialTest b m o a = true := by
    unfold additions
    cases barred b <;> simp [ha]
  by_cases hc : c = .gen
  · by_cases h : m = .bhava ∨ additions b m o ≠ [] <;>
      simp only [offers, if_pos hc, List.mem_append, hr] <;> simp [h, ht, hl, hc]
  · simp [offers, hc]

-- coverage: 5.1.119 | bhava_pair | Genitive bhava always proposes both tva and tal in the fragment
theorem bhava_pair (b : Base) (c : Case) (o : Occasion) :
    (.tva ∈ offers b c .bhava o ∧ .tal ∈ offers b c .bhava o) ↔ c = .gen := by
  by_cases hc : c = .gen <;> simp [offers, hc]

-- coverage: 5.1.120 | cooccurrence | All nonempty local bhava or karman lists retain the pair through 5.1.135
theorem cooccurrence (b : Base) (c : Case) (m : Meaning) (o : Occasion) :
    offers b c m o ≠ [] ↔
      offers b c m o = [.tva, .tal] ++ additions b m o := by
  by_cases hc : c = .gen
  · by_cases he : additions b m o = []
    · cases m <;> simp [offers, hc, he]
    · simp [offers, hc, he]
  · simp [offers, hc]

-- coverage: 5.1.121 | negative_tatpurusa | Nonexceptional nañ tatpurusa blocks later bhava proposals while retaining both defaults
theorem negative_tatpurusa (w : String) (o : Occasion) (h : w ∉ naYExceptions) :
    offers ⟨w, .tatpurusa true⟩ .gen .bhava o = [.tva, .tal] := by
  simp [offers, additions, barred, h]

/-- Identical surface apaṭu, analysed two ways. Alasa is on the exception
list and in the brāhmaṇādi sample. Apati would otherwise meet -pati. -/
theorem negative_controls :
    offers ⟨"apawu", .tatpurusa true⟩ .gen .bhava = [.tva, .tal] ∧
    offers ⟨"apawu", .bahuvrihi true⟩ .gen .bhava = [.tva, .tal, .an] ∧
    offers ⟨"alasa", .tatpurusa true⟩ .gen .bhava = [.tva, .tal, .syan] ∧
    offers ⟨"apati", .tatpurusa true⟩ .gen .bhava = [.tva, .tal] := by decide

-- coverage: 5.1.122 | prthu_alternatives | Sample prthvadi retains imanic beside an from the light ik rule and both defaults
theorem prthu_alternatives :
    offers (simple "pfTu") .gen .bhava = [.tva, .tal, .imanic, .an] ∧
    offers (simple "mfdu") .gen .bhava = [.tva, .tal, .imanic, .an] ∧
    offers (simple "mahat") .gen .bhava = [.tva, .tal, .imanic] ∧
    .imanic ∉ offers (simple "pfTu") .gen .karman := by decide

-- coverage: 5.1.123 | color_drdha | Bhava of two colors and drdha adds both imanic and syan
theorem color_drdha :
    offers (simple "Sukla") .gen .bhava = [.tva, .tal, .imanic, .syan] ∧
    offers (simple "kfzRa") .gen .bhava = [.tva, .tal, .imanic, .syan] ∧
    offers (simple "dfQa") .gen .bhava = [.tva, .tal, .imanic, .syan] ∧
    offers (simple "lavaRa") .gen .bhava = [.tva, .tal, .imanic, .syan] := by decide

-- coverage: 5.1.124 | quality_and_action | Jada and brahmana allow syan in both readings while imanic stays in bhava
theorem quality_and_action :
    offers (simple "jaqa") .gen .bhava = [.tva, .tal, .imanic, .syan] ∧
    offers (simple "jaqa") .gen .karman = [.tva, .tal, .syan] ∧
    offers (simple "brAhmaRa") .gen .bhava = [.tva, .tal, .syan] ∧
    offers (simple "brAhmaRa") .gen .karman = [.tva, .tal, .syan] ∧
    offers (simple "brAhmaRa") .acc .karman = [] := by decide

-- coverage: 5.1.125 | stena_deletion | Yat specifically deletes final na from stena in both readings
theorem stena_deletion (m : Meaning) :
    propose (simple "stena") .gen m .yat = some ("ste", .yat) ∧
    propose (simple "stena") .gen m .tva = some ("stena", .tva) ∧
    propose (simple "stena") .acc m .yat = none ∧
    propose (simple "saKi") .gen m .yat = none := by
  cases m <;> decide

-- coverage: 5.1.126 | sakhi_ya | Technical ya applies exactly to unblocked genitive sakhi
theorem sakhi_ya (b : Base) (c : Case) (m : Meaning) (o : Occasion) :
    .ya ∈ offers b c m o ↔ c = .gen ∧ barred b = false ∧ b.word = "saKi" := by
  rw [special_iff b c m o .ya (by decide)]
  simp [specialTest]

-- coverage: 5.1.127 | dhak_distribution | Both kapi and jnati allow dhak independently of the bhava or karman choice
theorem dhak_distribution (b : Base) (c : Case) (m : Meaning) (o : Occasion) :
    .dhak ∈ offers b c m o ↔ c = .gen ∧ barred b = false ∧
      (b.word = "kapi" ∨ b.word = "jYAti") := by
  rw [special_iff b c m o .dhak (by decide)]
  simp [specialTest]

-- coverage: 5.1.128 | pati_or_priest | Whole pati ending and the purohita and rajan sample license yak
theorem pati_or_priest (b : Base) (m : Meaning) (o : Occasion) :
    .yak ∈ offers b .gen m o ↔ barred b = false ∧
      (endsIn b.word "pati" = true ∨ b.word = "purohita" ∨ b.word = "rAjan") := by
  rw [special_iff b .gen m o .yak (by decide)]
  simp [specialTest]

theorem pati_controls :
    .yak ∈ offers ⟨"senApati", .tatpurusa false⟩ .gen .karman ∧
    .yak ∈ offers (simple "purohita") .gen .bhava ∧
    .yak ∉ offers (simple "patiSila") .gen .bhava ∧
    .yak ∉ offers ⟨"apati", .tatpurusa true⟩ .gen .bhava := by decide

-- coverage: 5.1.129 | three_sources_of_anj | Species, age and udgatr samples propose anj in both readings
theorem three_sources_of_anj (m : Meaning) :
    .anj ∈ offers (simple "aSva") .gen m ∧
    .anj ∈ offers (simple "uzwra") .gen m ∧
    .anj ∈ offers (simple "kumAra") .gen m ∧
    .anj ∈ offers (simple "kiSora") .gen m ∧
    .anj ∈ offers (simple "udgAtf") .gen m ∧
    .anj ∉ offers (simple "dvihAyana") .gen m := by
  cases m <;> decide

-- coverage: 5.1.130 | hayana_and_yuvan | Hayana endings and yuvan or sthavira add an, distinguished from age examples with anj
theorem hayana_and_yuvan (m : Meaning) :
    .an ∈ offers (simple "dvihAyana") .gen m ∧
    .an ∈ offers (simple "trihAyana") .gen m ∧
    .an ∈ offers (simple "yuvan") .gen m ∧
    .an ∈ offers (simple "sTavira") .gen m ∧
    .an ∉ offers (simple "kumAra") .gen m := by
  cases m <;> decide

-- coverage: 5.1.131 | an_with_light_ik | Derived penultimate weight and ik ending provide another an path in the genitive
theorem an_with_light_ik (b : Base) (m : Meaning) (o : Occasion) :
    .an ∈ offers b .gen m o ↔ barred b = false ∧
       ((endsIn b.word "hAyana" = true ∨ b.word = "yuvan" ∨ b.word = "sTavira") ∨
        laghuIk b.word = true) := by
  rw [special_iff b .gen m o .an (by decide)]
  simp [specialTest]

theorem light_ik_controls :
    .an ∈ offers (simple "Suci") .gen .bhava ∧
    .an ∈ offers (simple "muni") .gen .karman ∧
    .an ∉ offers (simple "Gawa") .gen .bhava ∧
    .an ∉ offers (simple "kaRqU") .gen .bhava ∧
    .an ∉ offers (simple "pARqu") .gen .bhava := by decide

-- coverage: 5.1.132 | heavy_y_controls | Vun requires y and heavy penultimate in the shape branch on stems of three or more syllables
theorem heavy_y_controls :
    .vun ∈ offers (simple "ramaRIya") .gen .bhava ∧
    .vun ∈ offers (simple "vAsanIya") .gen .karman ∧
    .vun ∉ offers (simple "vimAna") .gen .bhava ∧
    .vun ∉ offers (simple "kzatriya") .gen .bhava ∧
    guruY "kAya" = false := by decide

-- coverage: 5.1.133 | dvandva_vun | Coordination licenses vun independently of spelling, alongside the manojna sample
theorem dvandva_vun (w : String) (m : Meaning) (o : Occasion) :
    .vun ∈ offers ⟨w, .dvandva⟩ .gen m o ∧
    .vun ∈ offers (simple "manojYa") .gen m o ∧
    .vun ∈ offers (simple "kalyARa") .gen m o := by
  constructor
  · rw [special_iff _ _ _ _ _ (by decide)]
    simp [barred, specialTest]
  · constructor <;> rw [special_iff _ _ _ _ _ (by decide)] <;>
      simp [simple, barred, specialTest]

-- coverage: 5.1.134 | lineage_school_context | Gargya and Katha require praise, disparagement or either tadaveta context for vun
theorem lineage_school_context (o : Occasion) (m : Meaning) :
    (.vun ∈ offers (simple "gArgya") .gen m o ↔ o ≠ .ordinary) ∧
    (.vun ∈ offers (simple "kaWa") .gen m o ↔ o ≠ .ordinary) := by
  constructor <;> rw [special_iff _ _ _ _ _ (by decide)] <;> cases o <;> cases m <;> decide

-- coverage: 5.1.135 | ritual_cha | Cha from three cited ritual offices in either meaning, excluding brahman
theorem ritual_cha (m : Meaning) :
    .cha ∈ offers (simple "acCAvAka") .gen m ∧
    .cha ∈ offers (simple "potf") .gen m ∧
    .cha ∈ offers (simple "pratiprasTAtf") .gen m ∧
    .cha ∉ offers (simple "brahman") .gen m ∧
    .cha ∉ offers (simple "aSva") .gen m := by
  cases m <;> decide

/-! ## Properties of the combined procedure -/

/-- Multiple paths to ṣyañ, aṇ or vuñ do not duplicate proposals. -/
theorem distinct_offers (b : Base) (c : Case) (m : Meaning) (o : Occasion) :
    (offers b c m o).Nodup := by
  by_cases h : offers b c m o = []
  · simp [h]
  rw [(cooccurrence b c m o).mp h]
  have hs : List.Sublist (additions b m o) specials := by
    unfold additions
    split
    · exact List.nil_sublist _
    · exact List.filter_sublist
  have unique : ([Affix.tva, .tal] ++ specials).Nodup := by decide
  exact unique.sublist (.cons₂ _ (.cons₂ _ hs))

/-- Every karman proposal in this fragment is available also for bhāva.
The converse fails on pṛthu because imanic is confined to bhāva. -/
theorem action_subset_state (b : Base) (c : Case) (o : Occasion) :
    offers b c .karman o ⊆ offers b c .bhava o := by
  have mono : additions b .karman o ⊆ additions b .bhava o := by
    unfold additions
    split
    · exact fun _ h => h
    · intro a ha
      obtain ⟨hmem, htest⟩ := List.mem_filter.mp ha
      refine List.mem_filter.mpr ⟨hmem, ?_⟩
      cases a <;> simp [specialTest] at htest ⊢ <;> simp [htest]
  intro a ha
  by_cases hc : c = .gen
  · by_cases he : additions b .karman o = []
    · simp [offers, hc, he] at ha
    · simp [offers, hc, he] at ha ⊢
      exact ha.imp_right fun h => h.imp_right fun h' => mono h'
  · simp [offers, hc] at ha

/-- Any changed base returned by this operation can be traced back to
the one deletion rule. The input contains no deletion flag. -/
theorem changed_base (b : Base) (c : Case) (m : Meaning) (o : Occasion)
    (a : Affix) (w : String) (hp : propose b c m a o = some (w, a))
    (changed : w ≠ b.word) :
    c = .gen ∧ a = .yat ∧ b.word = "stena" ∧ w = "ste" := by
  unfold propose at hp
  split at hp
  next ha =>
    by_cases hy : a = .yat
    · subst a
      have hx := (special_iff b c m o .yat (by decide)).mp ha
      have hs : b.word = "stena" := by simpa [specialTest] using hx.2.2
      refine ⟨hx.1, rfl, hs, ?_⟩
      rw [if_pos rfl, hs] at hp
      exact (congrArg Prod.fst (Option.some.inj hp)).symm
    · rw [if_neg hy] at hp
      exact (changed (congrArg Prod.fst (Option.some.inj hp)).symm).elim
  next => contradiction

end Panini.Batch.B101
