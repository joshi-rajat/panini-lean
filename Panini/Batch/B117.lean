import Std

/-!
# Taddhita alternatives in 5.4.41–60

Sources: the pinned sūtrapāṭha (rows 2321–2340)
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
and the Kāśikāvṛtti on these rules, including its positive and negative examples
https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/चतुर्थः_पादः

These local operations take analysed IAST stems and supplied syntactic and
semantic readings. An option records availability of the *derived* alternative.
For optional rules the ordinary construction remains available independently.
The spelling is pre-sandhi, with markers and the original case suffix omitted.
The cvi section stops at stem deletion, before subsequent vowel changes.
No parsing, accent, global competition or general phonology is claimed.
-/

namespace Panini.Batch.B117

def offer (ok : Bool) (form : String) : Option String :=
  if ok then some form else none

@[simp] theorem offered (ok : Bool) (form : String) :
    offer ok form = some form ↔ ok = true := by cases ok <;> simp [offer]

/-! ### 5.4.41–43. Praise and quantity

The ordered Vedic pair inherits praise from 5.4.40. For śas we use the
Kāśikā's sample lexicon of extremes, synonyms, numerals and single measures.
We assume a suitable evaluative context for quantity words, leaving the
additional maṅgala discussion aside. A possessor relation contrasts with
an argument of the verb. Only the three illustrated kārakas are modelled.
-/

def vedicPraise (word : String) (vedic praise : Bool) : Option String :=
  if vedic && praise then
    if word = "vṛka" then some (word ++ "ti")
    else if word = "jyeṣṭha" then some (word ++ "tāti")
    else none
  else none

-- coverage: 5.4.41 | orderedPraise | Vedic praise supplies the respective til and tātil derivatives of the two stems
theorem orderedPraise (v p : Bool) :
    (vedicPraise "vṛka" v p = some "vṛkati" ∧
     vedicPraise "jyeṣṭha" v p = some "jyeṣṭhatāti") ↔
    v = true ∧ p = true := by cases v <;> cases p <;> decide

inductive Argument where
  | object | instrument | recipient | possessor
  deriving DecidableEq

def extremes := ["bahu", "bhūri", "alpa", "stoka"]
def numerals := ["dvi", "tri"]
def measures := ["kārṣāpaṇa", "māṣa", "pāda"]

def shas (word : String) (a : Argument) (distribute : Bool) : Option String :=
  offer (decide (a ≠ .possessor) &&
    (decide (word ∈ extremes) ||
      (distribute && decide (word ∈ numerals ∨ word ∈ measures))))
    (word ++ "śas")

-- coverage: 5.4.42 | quantityShas | Outside distribution the three argument roles allow śas for bahu, alpa and two synonyms
theorem quantityShas (w : String) (a : Argument) :
    shas w a false = some (w ++ "śas") ↔
    a ≠ .possessor ∧ (w = "bahu" ∨ w = "bhūri" ∨ w = "alpa" ∨ w = "stoka") := by
  simp [shas, extremes]

-- coverage: 5.4.43 | distributedShas | Distribution and a verbal argument jointly gate śas on two numerals and three unit measures
theorem distributedShas (w : String) (a : Argument) (d : Bool)
    (h : w ∉ extremes) :
    shas w a d = some (w ++ "śas") ↔
    a ≠ .possessor ∧ d = true ∧ (w ∈ numerals ∨ w ∈ measures) := by
  simp [shas, h]

theorem shasContrasts :
    shas "stoka" .instrument false = some "stokaśas" ∧
    shas "dvi" .object true = some "dviśas" ∧
    shas "dvi" .object false = none ∧
    shas "māṣa" .object true = some "māṣaśas" ∧
    shas "māṣa" .possessor true = none ∧
    shas "ghaṭa" .object true = none := by decide

/-! ### 5.4.44–49. One tasi operation across three cases

An ablative governed by the karmapravacanīya prati is distinct from an
apādāna. The source reading is supplied independently. For it we follow
the Kāśikā on the exclusion of hīyate and ruh, represented by being left
behind and descending, with uj-jihīte as a control. The instrumental sample contrasts
agent with respect or grounds. For the genitive, allegiance and treatment
are separate readings. Disease words are limited to the three examples.
The ādi supplement to 5.4.44 is outside the model.
-/

inductive CaseSlot where
  | accusative | instrumental | ablative | genitive | locative | other
  deriving DecidableEq

inductive Relation where
  | prati | source | agent | respect | ofNoun | other
  deriving DecidableEq

inductive Use where
  | substitute | repayment | approach | fear | leftBehind | descend | rise
  | surpass | steadfast | censure | badness | allegiance | treatment
  | aggravation | other
  deriving DecidableEq

def diseases := ["pravāhikā", "kāsa", "chardikā"]

def tasi (word : String) (c : CaseSlot) (r : Relation) (u : Use) : Option String :=
  let ok := match c, r with
    | .ablative, .prati => decide (u = .substitute ∨ u = .repayment)
    | .ablative, .source => decide (u ≠ .leftBehind ∧ u ≠ .descend)
    | .instrumental, .respect =>
      decide (u ∈ [Use.surpass, .steadfast, .censure, .leftBehind, .badness])
    | .genitive, .ofNoun =>
      decide (u = .allegiance ∨ (u = .treatment ∧ word ∈ diseases))
    | _, _ => false
  offer ok (word ++ "tas")

-- coverage: 5.4.44 | pratiTasi | The prati construction licenses ablative tasi for substitution or repayment
theorem pratiTasi (w : String) (u : Use) :
    tasi w .ablative .prati u = some (w ++ "tas") ↔
    u = .substitute ∨ u = .repayment := by simp [tasi]

-- coverage: 5.4.45 | sourceTasi | Given apādāna, tasi excludes the readings of hīyate and avarohati in the model
theorem sourceTasi (w : String) (u : Use) :
    tasi w .ablative .source u = some (w ++ "tas") ↔
    u ≠ .leftBehind ∧ u ≠ .descend := by simp [tasi]

theorem ablativeContrasts :
    tasi "arjuna" .ablative .prati .substitute = some "arjunatas" ∧
    tasi "grāma" .ablative .source .approach = some "grāmatas" ∧
    tasi "cora" .ablative .source .fear = some "coratas" ∧
    tasi "bhūmi" .ablative .source .rise = some "bhūmitas" ∧
    tasi "parvata" .ablative .source .descend = none := by decide

-- coverage: 5.4.46 | respectsTasi | Instrumentals of respect license tasi in three readings and agents are excluded
theorem respectsTasi (w : String) (u : Use)
    (h : u = .surpass ∨ u = .steadfast ∨ u = .censure) :
    tasi w .instrumental .respect u = some (w ++ "tas") ∧
    tasi w .instrumental .agent u = none := by
  rcases h with rfl | rfl | rfl <;> simp [tasi, offer]

-- coverage: 5.4.47 | lossAndBadness | The nonagent instrumental restriction extends to hīyate and descriptive pāpa
theorem lossAndBadness (w : String) (u : Use)
    (h : u = .leftBehind ∨ u = .badness) :
    tasi w .instrumental .respect u = some (w ++ "tas") ∧
    tasi w .instrumental .agent u = none := by
  rcases h with rfl | rfl <;> simp [tasi, offer]

theorem distinctCasesOfLoss :
    tasi "sārtha" .ablative .source .leftBehind = none ∧
    tasi "vṛtta" .instrumental .respect .leftBehind = some "vṛttatas" ∧
    tasi "devadatta" .instrumental .agent .leftBehind = none := by decide

-- coverage: 5.4.48 | genitiveSides | Allegiance allows genitive tasi where ordinary possession does not
theorem genitiveSides (w : String) :
    tasi w .genitive .ofNoun .allegiance = some (w ++ "tas") ∧
    tasi w .genitive .ofNoun .other = none := by simp [tasi, offer]

-- coverage: 5.4.49 | treatmentTasi | The three example illness names license genitive tasi in treatment but not aggravation
theorem treatmentTasi (w : String) :
    (tasi w .genitive .ofNoun .treatment = some (w ++ "tas") ↔
      w = "pravāhikā" ∨ w = "kāsa" ∨ w = "chardikā") ∧
    tasi w .genitive .ofNoun .aggravation = none := by
  constructor
  · simp [tasi, diseases]
  · simp [tasi, offer]

/-! ### 5.4.50–53. Change of state

We track the property denoted by the base on discrete parts, initially
uniformly absent in the transformations admitted here. The intended scope
is either one object or a kind represented by a list of objects. This gives
distinct tests for *all parts of one* and *some part of each*, following
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.4.53.htm

The subject flag concerns the agent of becoming (sampadyakartṛ), including
the thing transformed under causative kṛ. sam-pad is a distinct governor.
-/

inductive Verb where
  | kr | bhu | asRoot | samPad | other
  deriving DecidableEq

def basic (v : Verb) : Bool := decide (v = .kr ∨ v = .bhu ∨ v = .asRoot)

structure Part where
  before : Bool
  after : Bool

inductive Scope where
  | item (parts : List Part)
  | kind (items : List (List Part))

def Scope.objects : Scope → List (List Part)
  | .item ps => [ps]
  | .kind xs => xs

def Scope.novel (s : Scope) : Bool :=
  s.objects.all (fun ps => ps.all (fun p => !p.before)) &&
  s.objects.any (fun ps => ps.any (fun p => p.after))

/-- Only the bare lexical heads are input. A preceding preverb, as in
un-manī, is outside this stem operation. -/
def beforeCvi (w : String) : String :=
  if w ∈ ["arus", "manas", "cakṣus", "cetas", "rahas", "rajas"]
    then w.dropRight 1 else w

def cvi (w : String) (s : Scope) (subject : Bool) (v : Verb) : Option String :=
  offer (subject && s.novel && basic v) (beforeCvi w)

def sati (w : String) (s : Scope) (subject : Bool) (v : Verb) : Option String :=
  let extent := match s with
    | .item ps => basic v && ps.all (fun p => p.after)
    | .kind xs => (basic v || decide (v = .samPad)) &&
                    xs.all (fun ps => ps.any (fun p => p.after))
  offer (subject && s.novel && extent) (w ++ "sāt")

-- coverage: 5.4.50 | cviCriterion | For uniformly unmarked inputs the transformed subject must acquire the property with kṛ, bhū or as
theorem cviCriterion (w : String) (s : Scope) (subj : Bool) (v : Verb) :
    cvi w s subj v = some (beforeCvi w) ↔
    subj = true ∧
    (∀ ps ∈ s.objects, ∀ p ∈ ps, p.before = false) ∧
    (∃ ps ∈ s.objects, ∃ p ∈ ps, p.after = true) ∧
    (v = .kr ∨ v = .bhu ∨ v = .asRoot) := by
  simp [cvi, Scope.novel, basic, and_assoc]

-- coverage: 5.4.51 | sixDeletions | Compute final s deletion for the six bare heads and preservation for payas and śukla
theorem sixDeletions :
    ["arus", "manas", "cakṣus", "cetas", "rahas", "rajas", "payas", "śukla"].map
      (fun w => cvi w (.item [⟨false, true⟩]) true .kr) =
    ["aru", "mana", "cakṣu", "ceta", "raha", "raja", "payas", "śukla"].map some := by
  decide

-- coverage: 5.4.52 | wholeObject | For a single object sāti supplements cvi exactly when every part has the property afterward
theorem wholeObject (w : String) (ps : List Part) (subj : Bool) (v : Verb) :
    sati w (.item ps) subj v = some (w ++ "sāt") ↔
    cvi w (.item ps) subj v = some (beforeCvi w) ∧
      ∀ p ∈ ps, p.after = true := by
  simp [sati, cvi, and_assoc]

-- coverage: 5.4.53 | everyObject | For sam-pad require a change in every represented object for sāti while excluding cvi
theorem everyObject (w : String) (xs : List (List Part)) (subj : Bool) :
    (sati w (.kind xs) subj .samPad = some (w ++ "sāt") ↔
      subj = true ∧ (Scope.kind xs).novel = true ∧
      ∀ ps ∈ xs, ∃ p ∈ ps, p.after = true) ∧
    cvi w (.kind xs) subj .samPad = none := by
  constructor
  · simp [sati, and_assoc]
  · simp [cvi, basic, offer]

/-- Novelty rules out a vacuous universal over the empty kind. Conversely,
one member and the per-member condition supply a witness of change. -/
theorem nonvacuousKind (w : String) (xs : List (List Part)) :
    sati w (.kind xs) true .samPad = some (w ++ "sāt") ↔
    xs ≠ [] ∧ (∀ ps ∈ xs, ∀ p ∈ ps, p.before = false) ∧
      ∀ ps ∈ xs, ∃ p ∈ ps, p.after = true := by
  rw [(everyObject w xs true).1]
  simp [Scope.novel, Scope.objects]
  constructor
  · rintro ⟨⟨hb, ps, hps, _⟩, ha⟩
    refine ⟨?_, hb, ha⟩
    rintro rfl
    cases hps
  · rintro ⟨hne, hb, ha⟩
    refine ⟨⟨hb, ?_⟩, ha⟩
    cases xs with
    | nil => exact (hne rfl).elim
    | cons ps rest => exact ⟨ps, by simp, ha ps (by simp)⟩

def marked : Part := ⟨false, true⟩
def unchanged : Part := ⟨false, false⟩

theorem extentContrasts :
    cvi "śukla" (.item [marked, unchanged]) true .bhu = some "śukla" ∧
    sati "śukla" (.item [marked, unchanged]) true .bhu = none ∧
    sati "udaka" (.item [marked, marked]) true .bhu = some "udakasāt" ∧
    sati "agni" (.kind [[marked, unchanged], [marked]]) true .samPad = some "agnisāt" ∧
    sati "agni" (.kind [[marked, unchanged], [unchanged]]) true .samPad = none ∧
    sati "agni" (.kind []) true .samPad = none ∧
    cvi "śukla" (.item [⟨true, true⟩]) true .asRoot = none ∧
    cvi "manas" (.item [marked]) false .kr = none := by decide

/-! ### 5.4.54–56. Authority, gifts and case-based trā

Authority is a new sense independent of change of state. The name denoted
by the base must identify the controller of the object. An optional name
specifies to whom the object was due. Use a-final holder names already
prepared for suffixation. In 5.4.56 only the core five stems with the
illustrated accusative or locative uses are tested. The wider distribution
allowed by bahulam (for example bahutrā) is outside this license.
-/

def authority (w holder : String) (due : Option String) (v : Verb) : List String :=
  if w = holder ∧ (basic v = true ∨ v = .samPad) then
    (w ++ "sāt") :: (if due = some w then [w ++ "trā"] else [])
  else []

-- coverage: 5.4.54 | controlSati | For ordinary authority the stem naming the holder licenses sāti with the extended verb group
theorem controlSati (w h : String) (v : Verb) :
    authority w h none v = [w ++ "sāt"] ↔
    w = h ∧ (v = .kr ∨ v = .bhu ∨ v = .asRoot ∨ v = .samPad) := by
  cases v <;> by_cases hw : w = h <;> simp [authority, basic, hw]

-- coverage: 5.4.55 | dueToHolder | Delivery to the named holder adds trā alongside sāti only for the intended recipient
theorem dueToHolder (w h : String) (due : Option String) (v : Verb) :
    authority w h due v = [w ++ "sāt", w ++ "trā"] ↔
    w = h ∧ (basic v = true ∨ v = .samPad) ∧ due = some w := by
  rw [← and_assoc, authority]
  split <;> rename_i hgate
  · rw [and_iff_right hgate]
    split <;> simp_all
  · simp [hgate]

def caseTra (w : String) (c : CaseSlot) : Option String :=
  offer (decide (w ∈ ["deva", "manuṣya", "puruṣa", "puru", "martya"]) &&
    decide (c = .accusative ∨ c = .locative)) (w ++ "trā")

-- coverage: 5.4.56 | coreTra | Five core stems in accusative or locative readings can take trā independently of governor
theorem coreTra (w : String) (c : CaseSlot) :
    caseTra w c = some (w ++ "trā") ↔
    (w = "deva" ∨ w = "manuṣya" ∨ w = "puruṣa" ∨ w = "puru" ∨ w = "martya") ∧
    (c = .accusative ∨ c = .locative) := by simp [caseTra]

theorem transferContrasts :
    authority "brāhmaṇa" "brāhmaṇa" (some "brāhmaṇa") .samPad =
      ["brāhmaṇasāt", "brāhmaṇatrā"] ∧
    authority "brāhmaṇa" "brāhmaṇa" (some "rāja") .kr = ["brāhmaṇasāt"] ∧
    caseTra "deva" .locative = some "devatrā" ∧
    caseTra "deva" .instrumental = none := by decide

/-! ### 5.4.57–60. Two environments for ḍāc

For imitations we model paṭat-like units in -at having only short a as
their vowel. Count the vowels in one half, then use the doubled form.
The spelling operation folds the boundary replacement and final ṭi loss
into a single calculation in this restricted pattern. See the Nyāsa and
Laghu-Siddhāntakaumudī at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.4.57.htm

For the following three rules, kṛ alone is retained. The lexical inputs
are already segmented, without reduplication. All accepted stems end in a.
The numeral lexicon is shared with the distributive example group.
-/

def echoForm (w : String) : String := w.dropRight 1 ++ w.dropRight 2 ++ "ā"

def echo (w : String) (indistinct iti : Bool) (v : Verb) : Option String :=
  offer (indistinct && !iti && basic v && decide (w.toList.reverse.take 2 = ['t', 'a']) &&
    decide (2 ≤ w.toList.count 'a')) (echoForm w)

-- coverage: 5.4.57 | echoCriterion | For all-a imitations in -at require at least two vowels per half, an indistinct sound, no iti and a basic verb
theorem echoCriterion (w : String) (sound iti : Bool) (v : Verb) :
    echo w sound iti v = some (echoForm w) ↔
    sound = true ∧ iti = false ∧ (v = .kr ∨ v = .bhu ∨ v = .asRoot) ∧
    w.toList.reverse.take 2 = ['t', 'a'] ∧ 2 ≤ w.toList.count 'a' := by
  simp [echo, basic, and_assoc]

theorem echoContrasts :
    echo "paṭat" true false .kr = some "paṭapaṭā" ∧
    echo "damat" true false .bhu = some "damadamā" ∧
    echo "kharaṭat" true false .asRoot = some "kharaṭakharaṭā" ∧
    echo "śrat" true false .kr = none ∧
    echo "paṭat" true true .kr = none ∧
    echo "paṭat" false false .kr = none ∧
    echo "paṭat" true false .samPad = none := by decide

inductive Activity where
  | plough | postpone | other
  deriving DecidableEq

def dacForm (w : String) : String := w.dropRight 1 ++ "ā"

def lexicalDac (ws : List String) (a : Activity) (v : Verb) : Option String :=
  let ok := match ws with
    | [w] => match a with
      | .plough => decide (w ∈ ["dvitīya", "tṛtīya", "śamba", "bīja"])
      | .postpone => decide (w = "samaya")
      | .other => false
    | [n, last] => decide (a = .plough ∧ n ∈ numerals ∧ last = "guṇa")
    | _ => false
  offer (decide (v = .kr) && ok) (dacForm (String.join ws))

-- coverage: 5.4.58 | ploughingHeads | With kṛ the four single stems take ḍāc in the ploughing sense
theorem ploughingHeads (w : String) (v : Verb) :
    lexicalDac [w] .plough v = some (dacForm w) ↔
    v = .kr ∧ (w = "dvitīya" ∨ w = "tṛtīya" ∨ w = "śamba" ∨ w = "bīja") := by
  simp [lexicalDac, String.join]

-- coverage: 5.4.59 | repeatedPloughing | Two-part bases require dvi or tri and guṇa, retaining both ploughing and kṛ
theorem repeatedPloughing (n tail : String) (a : Activity) (v : Verb) :
    lexicalDac [n, tail] a v = some (dacForm (n ++ tail)) ↔
    v = .kr ∧ a = .plough ∧ (n = "dvi" ∨ n = "tri") ∧ tail = "guṇa" := by
  simp [lexicalDac, String.join, numerals]

-- coverage: 5.4.60 | samayaDelay | The samaya derivative keeps kṛ while replacing the ploughing condition with delay
theorem samayaDelay (a : Activity) (v : Verb) :
    lexicalDac ["samaya"] a v = some "samayā" ↔
    v = .kr ∧ a = .postpone := by cases a <;> cases v <;> decide

theorem ploughingContrasts :
    lexicalDac ["dvitīya"] .plough .kr = some "dvitīyā" ∧
    lexicalDac ["dvitīya"] .other .kr = none ∧
    lexicalDac ["śamba"] .plough .bhu = none ∧
    lexicalDac ["dvi", "guṇa"] .plough .kr = some "dviguṇā" ∧
    lexicalDac ["dvi", "guṇa"] .other .kr = none ∧
    lexicalDac ["tri", "guṇa"] .plough .kr = some "triguṇā" ∧
    lexicalDac ["tri"] .plough .kr = none := by decide

end Panini.Batch.B117
