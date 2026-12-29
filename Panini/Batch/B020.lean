import Std

/-!
# Tatpuruṣa analyses for 2.1.30–49

The numbering follows the project's 3983-entry text, entries 381–400.
Primary reference for conditions, examples and counterexamples throughout is
the Kāśikāvṛtti on 2.1.30–49, Jayāditya and Vāmana:
https://sa.wikisource.org/wiki/काशिकावृत्तिः/द्वितीयोध्यायः
See also https://www.ashtadhyayi.com/kashika/6 .

This is a **licensing** stage. Input is an ordered pair of semantically
connected subantas, with disambiguated IAST lemma keys, source cases and
a supplied analysis of the second member's derivation. In 2.1.46 tatra
has locative value. The head of a tatpuruṣa is the second member.
A successful result records every ground in this fragment that applies.
It does not decide optionality, deletion or retention of case endings,
external inflection, accent, sandhi or the availability of a different
analysis. In particular 2.1.39, 44 and 47 need separate aluk treatment.
An empty list means that the restricted fragment gives no evidence.

Lexical classes are samples, especially for bahulam, alpaśas, śauṇḍādi,
the open pātresamitādi group and naming usages. The semantic frame and
reading are analyses of the underlying expression, not inferred from text.
The frame's argument IDs can be checked against the two members. The
model treats distinct lemma keys as distinct grounds of predication for
the examples of sāmānādhikaraṇya and uses a discrete order of event times.
-/

namespace Panini.Batch.B020

inductive Case where
  | nom | acc | ins | dat | abl | gen | loc
  deriving DecidableEq, Repr

inductive Ending where
  | other | kta | ktavat | yat | nyat | tavya
  deriving DecidableEq, Repr

/-- The event described by the second member may have an agent and a tool.
The two food frames represent the actions understood in the paraphrase.
In a manufacture frame stock precedes product, the reverse of their
order in a dative compound such as yūpa-dāru. -/
inductive Frame where
  | ordinary
  | causes (source quality : Nat)
  | action (agent tool : Option Nat)
  | dresses (additive dish : Nat)
  | mixes (additive dish : Nat)
  | makes (stock product : Nat)
  | uses (tool purpose : Nat)
  deriving DecidableEq, Repr

inductive Reading where
  | literal | highPraise | exaggeratedBlame | disparagement
  | debt | injunction | name
  deriving DecidableEq, Repr

structure Pair where
  first : String
  second : String
  leftCase : Case
  rightCase : Case := .nom
  ending : Ending := .other
  frame : Frame := .ordinary
  reading : Reading := .literal
  leftId : Nat := 0
  rightId : Nat := 1
  leftTime? : Option Nat := none
  rightTime? : Option Nat := none
  deriving Repr

def pair (c : Case) (a b : String) (k : Ending := .other) : Pair :=
  { first := a, second := b, leftCase := c, ending := k }

/-- The case carried forward changes at 36, 37, 40. At 49 both members
are examined for agreement instead. The outer traversal bounds the range. -/
def caseTest (p : Pair) (n : Nat) : Bool :=
  if n < 36 then p.leftCase == .ins
  else if n = 36 then p.leftCase == .dat
  else if n < 40 then p.leftCase == .abl
  else if n < 49 then p.leftCase == .loc
  else p.leftCase == p.rightCase

def participant (p : Pair) : Bool :=
  match p.frame with
  | .action agent tool => agent == some p.leftId || tool == some p.leftId
  | _ => false

def contempt (r : Reading) : Bool :=
  r == .disparagement || r == .exaggeratedBlame

def prior (p : Pair) : Bool :=
  match p.leftTime?, p.rightTime? with
  | some i, some j => decide (i < j)
  | _, _ => false

/-- 31 includes vikala as a sample of ūnārtha. 32 confines the
variable kṛt rule to three participial heads in the Kāśikā. For 33 we
follow its restriction to yat/ṇyat and for 43 to yat. -/
def instrumental (p : Pair) : Nat → Bool
  | 30 =>
      p.second == "artha" ||
      (["khaṇḍa", "kāṇa"].contains p.second && p.frame == .causes p.leftId p.rightId)
  | 31 =>
      ["pūrva", "sadṛśa", "sama", "ūna", "vikala", "kalaha", "nipuṇa",
       "miśra", "ślakṣṇa"].contains p.second
  | 32 =>
      participant p && p.ending == .kta &&
      ["hata", "nirbhinna", "chinna"].contains p.second
  | 33 =>
      participant p && (p.ending == .yat || p.ending == .nyat) &&
      (p.reading == .highPraise || p.reading == .exaggeratedBlame)
  | 34 =>
      ["dadhi", "kṣīra"].contains p.first && p.second == "odana" &&
      p.frame == .dresses p.leftId p.rightId
  | 35 =>
      p.first == "guḍa" && ["dhānā", "pṛthuka"].contains p.second &&
      p.frame == .mixes p.leftId p.rightId
  | _ => false

/-- 36 limits the tadartha branch to material and intended product.
37 uses bhaya itself. 38 admits the five illustrated combinations as
pairs, and 39 includes the nearby and distant synonyms in the commentary. -/
def dativeAblative (p : Pair) : Nat → Bool
  | 36 =>
      p.frame == .makes p.rightId p.leftId ||
      ["artha", "bali", "hita", "sukha", "rakṣita"].contains p.second
  | 37 => p.second == "bhaya"
  | 38 =>
      [("sukha", "apeta"), ("kalpanā", "apoḍha"), ("cakra", "mukta"),
       ("svarga", "patita"), ("taraṅga", "apatrasta")].contains (p.first, p.second)
  | 39 =>
      ["stoka", "antika", "abhyāśa", "dūra", "viprakṛṣṭa", "kṛcchra"].contains p.first &&
      p.ending == .kta
  | _ => false

/-- 42 takes a crow denotation including synonyms. 44 is limited to
three attested names. 48 is a list of entire expressions. In particular
pātra + samita may receive both 47 and 48 in a pejorative context. -/
def locative (p : Pair) : Nat → Bool
  | 40 =>
      ["śauṇḍa", "dhūrta", "kitava", "pravīṇa", "paṭu", "paṇḍita",
       "capala", "nipuṇa"].contains p.second
  | 41 => ["siddha", "śuṣka", "pakva", "bandha"].contains p.second
  | 42 => ["dhvāṅkṣa", "kāka", "vāyasa"].contains p.second && contempt p.reading
  | 43 => p.ending == .yat && (p.reading == .debt || p.reading == .injunction)
  | 44 =>
      p.reading == .name &&
      [("araṇya", "tilaka"), ("araṇya", "māṣa"), ("vana", "kiṃśuka")].contains
        (p.first, p.second)
  | 45 =>
      ["pūrvāhṇa", "aparāhṇa", "pūrvarātra", "apararātra"].contains p.first &&
      p.ending == .kta
  | 46 => p.first == "tatra" && p.ending == .kta
  | 47 => contempt p.reading && p.ending == .kta
  | 48 =>
      contempt p.reading &&
      [("pātra", "samita"), ("pātra", "bahula"), ("kūpa", "maṇḍūka"),
       ("kumbha", "maṇḍūka"), ("geha", "śūra")].contains (p.first, p.second)
  | _ => false

def namedModifiers : List String :=
  ["eka", "sarva", "jarat", "purāṇa", "nava", "kevala"]

def apposition (p : Pair) : Bool :=
  p.leftId == p.rightId && p.first != p.second &&
  (prior p || namedModifiers.contains p.first)

def conditions (p : Pair) (n : Nat) : Bool :=
  if n < 36 then instrumental p n
  else if n < 40 then dativeAblative p n
  else if n < 49 then locative p n
  else apposition p

/-- Return all grounds, using just the final number in pāda 2.1. -/
def grounds (p : Pair) : List Nat :=
  (List.range' 30 20).filter fun n => caseTest p n && conditions p n

structure Tatpurusa where
  modifier : String
  head : String
  originalCase : Case
  evidence : List Nat
  deriving Repr

def analyze (p : Pair) : Option Tatpurusa :=
  if grounds p = [] then none
  else some ⟨p.first, p.second, p.leftCase, grounds p⟩

theorem mem_grounds (p : Pair) (n : Nat) :
    n ∈ grounds p ↔ (30 ≤ n ∧ n < 50) ∧ caseTest p n = true ∧ conditions p n = true := by
  simp [grounds]

theorem grounds_nodup (p : Pair) : (grounds p).Nodup :=
  (List.nodup_range' (s := 30) (n := 20)).filter _

theorem analysis_iff (p : Pair) (a : Tatpurusa) :
    analyze p = some a ↔
      grounds p ≠ [] ∧ a = ⟨p.first, p.second, p.leftCase, grounds p⟩ := by
  by_cases h : grounds p = [] <;> simp [analyze, h, eq_comm]

/-- No success loses one of the grounds, including in overlapping cases. -/
theorem evidence_iff (p : Pair) (n : Nat) :
    (∃ a, analyze p = some a ∧ n ∈ a.evidence) ↔ n ∈ grounds p := by
  constructor
  · rintro ⟨a, ha, hn⟩
    rw [((analysis_iff p a).mp ha).2] at hn
    exact hn
  · intro hn
    have hne : grounds p ≠ [] := by
      intro h
      simp [h] at hn
    exact ⟨_, (analysis_iff p _).mpr ⟨hne, rfl⟩, hn⟩

/-- All four blocks enforce their own inherited case. -/
theorem inherited_case {p : Pair} {n : Nat} (h : n ∈ grounds p) :
    (n < 36 → p.leftCase = .ins) ∧
    (n = 36 → p.leftCase = .dat) ∧
    (37 ≤ n → n < 40 → p.leftCase = .abl) ∧
    (40 ≤ n → n < 49 → p.leftCase = .loc) ∧
    (n = 49 → p.leftCase = p.rightCase) := by
  have hc := ((mem_grounds p n).mp h).2.1
  simp only [caseTest] at hc
  repeat' split at hc
  all_goals
    simp only [beq_iff_eq] at hc
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals intros
    all_goals first | exact hc | omega

/-! ## Instrumental

The unqualified artha branch of 30 and the dative use of artha in 36
are kept distinct by the case test. With kāṇa, compare injury caused
by a kiri with mentioning the eye in which someone is blind.
-/

-- coverage: 2.1.30 | quality_cause | The two ends of a causal relation must match the instrumental and the quality kāṇa.
theorem quality_cause (c : Case) (i j : Nat) :
    30 ∈ grounds { pair c "kiri" "kāṇa" with frame := .causes i j } ↔
      c = .ins ∧ i = 0 ∧ j = 1 := by
  simp [mem_grounds, caseTest, conditions, instrumental, pair]

theorem cause_contrasts :
    grounds { pair .ins "śaṅkulā" "khaṇḍa" with frame := .causes 0 1 } = [30] ∧
    grounds (pair .ins "akṣi" "kāṇa") = [] ∧
    grounds (pair .ins "dhānya" "artha") = [30] ∧
    grounds (pair .dat "brāhmaṇa" "artha") = [36] := by decide

-- coverage: 2.1.31 | nipuna_case | Instrumental nipuṇa and locative nipuṇa select distinct grounds for any connected first member.
theorem nipuna_case (c : Case) (a : String) :
    (31 ∈ grounds (pair c a "nipuṇa") ↔ c = .ins) ∧
    (40 ∈ grounds (pair c a "nipuṇa") ↔ c = .loc) := by
  simp [mem_grounds, caseTest, conditions, instrumental, locative, pair]

theorem head_samples :
    grounds (pair .ins "māsa" "pūrva") = [31] ∧
    grounds (pair .ins "māṣa" "vikala") = [31] ∧
    grounds (pair .loc "akṣa" "śauṇḍa") = [40] ∧
    grounds (pair .loc "akṣa" "kitava") = [40] ∧
    grounds (pair .ins "akṣa" "kitava") = [] := by decide

-- coverage: 2.1.32 | instrumental_action | For hata in the sampled kṛt class the instrumental must be agent or tool.
theorem instrumental_action (agent tool : Option Nat) (id : Nat) (k : Ending) :
    32 ∈ grounds { pair .ins "ahi" "hata" k with
                   frame := .action agent tool, leftId := id } ↔
      (agent = some id ∨ tool = some id) ∧ k = .kta := by
  simp [mem_grounds, caseTest, conditions, instrumental, participant, pair]

/-- The variable kṛt rule does not extend automatically to all participles. -/
theorem agent_tool_contrasts :
    grounds { pair .ins "ahi" "hata" .kta with frame := .action (some 0) none } = [32] ∧
    grounds { pair .ins "nakha" "nirbhinna" .kta with frame := .action none (some 0) } = [32] ∧
    grounds { pair .ins "paraśu" "chinnavat" .ktavat with frame := .action none (some 0) } = [] ∧
    grounds { pair .ins "paraśu" "chinna" .kta with frame := .action (some 2) (some 3) } = [] := by
  decide

-- coverage: 2.1.33 | hyperbole | Yat and ṇyat require an agent or instrument and hyperbolic praise or blame.
theorem hyperbole (a b : String) (agent tool : Option Nat) (k : Ending) (r : Reading) :
    33 ∈ grounds { pair .ins a b k with frame := .action agent tool, reading := r } ↔
      ((agent = some 0 ∨ tool = some 0) ∧ (k = .yat ∨ k = .nyat)) ∧
      (r = .highPraise ∨ r = .exaggeratedBlame) := by
  simp [mem_grounds, caseTest, conditions, instrumental, participant, pair]

theorem crow_drink :
    grounds { pair .ins "kāka" "peya" .yat with
      frame := .action (some 0) none, reading := .highPraise } = [33] ∧
    grounds { pair .ins "kāka" "peya" .yat with frame := .action (some 0) none } = [] ∧
    grounds { pair .ins "kāka" "pātavya" .tavya with
      frame := .action (some 0) none, reading := .highPraise } = [] := by decide

/-- Both loci of the implied preparation action matter. An arbitrary
frame cannot be substituted merely because the food words are present. -/
-- coverage: 2.1.34 | curd_rice | The dressing action must connect dadhi to odana in precisely that direction.
theorem curd_rice (f : Frame) (i j : Nat) (c : Case) :
    34 ∈ grounds { pair c "dadhi" "odana" with frame := f, leftId := i, rightId := j } ↔
      c = .ins ∧ f = .dresses i j := by
  simp [mem_grounds, caseTest, conditions, instrumental, pair]

-- coverage: 2.1.35 | mixed_grain | Guḍa and dhānā require the instrumental additive in a mixing event.
theorem mixed_grain (f : Frame) (i j : Nat) (c : Case) :
    35 ∈ grounds { pair c "guḍa" "dhānā" with frame := f, leftId := i, rightId := j } ↔
      c = .ins ∧ f = .mixes i j := by
  simp [mem_grounds, caseTest, conditions, instrumental, pair]

theorem preparation_contrasts :
    grounds { pair .ins "dadhi" "odana" with frame := .dresses 0 1 } = [34] ∧
    grounds { pair .ins "dadhi" "odana" with frame := .dresses 1 0 } = [] ∧
    grounds { pair .ins "guḍa" "dhānā" with frame := .mixes 0 1 } = [35] ∧
    grounds { pair .ins "guḍa" "dhānā" with frame := .dresses 0 1 } = [] := by decide

/-! ## Dative and ablative

For 36 compare timber destined to become a post with a cooking vessel
used for cooking. For 38, the commentary specifically contrasts a fall
from heaven with a fall from a palace.
-/

-- coverage: 2.1.36 | wood_for_post | For yūpa and dāru the dative denotes the intended product of the second member.
theorem wood_for_post (f : Frame) (i j : Nat) (c : Case) :
    36 ∈ grounds { pair c "yūpa" "dāru" with frame := f, leftId := i, rightId := j } ↔
      c = .dat ∧ f = .makes j i := by
  simp [mem_grounds, caseTest, conditions, dativeAblative, pair]

theorem dative_contrasts :
    grounds { pair .dat "kuṇḍala" "hiraṇya" with frame := .makes 1 0 } = [36] ∧
    grounds { pair .dat "randhana" "sthālī" with frame := .uses 1 0 } = [] ∧
    grounds (pair .dat "kubera" "bali") = [36] ∧
    grounds (pair .dat "go" "hita") = [36] ∧
    grounds (pair .dat "aśva" "sukha") = [36] ∧
    grounds (pair .dat "go" "rakṣita" .kta) = [36] := by decide

-- coverage: 2.1.37 | fear_source | The head must be bhaya itself in this restricted ablative analysis.
theorem fear_source (p : Pair) :
    37 ∈ grounds p ↔ p.leftCase = .abl ∧ p.second = "bhaya" := by
  simp [mem_grounds, caseTest, conditions, dativeAblative]

theorem fear_contrasts :
    grounds (pair .abl "vṛka" "bhaya") = [37] ∧
    grounds (pair .dat "vṛka" "bhaya") = [] ∧
    grounds (pair .abl "caura" "bhaya") = [37] := by decide

-- coverage: 2.1.38 | restricted_fall | The finite alpaśas sample distinguishes the source even with the same head patita.
theorem restricted_fall (c : Case) (a : String) :
    38 ∈ grounds (pair c a "patita" .kta) ↔ c = .abl ∧ a = "svarga" := by
  simp [mem_grounds, caseTest, conditions, dativeAblative, pair]

theorem separation_contrasts :
    grounds (pair .abl "svarga" "patita" .kta) = [38] ∧
    grounds (pair .abl "prāsāda" "patita" .kta) = [] ∧
    grounds (pair .abl "taraṅga" "apatrasta" .kta) = [38] ∧
    grounds (pair .abl "bhojana" "apatrasta" .kta) = [] ∧
    grounds (pair .abl "cakra" "mukta" .kta) = [38] ∧
    grounds (pair .abl "stoka" "mukta" .kta) = [39] := by decide

-- coverage: 2.1.39 | distance_kta | The ablative near and far synonyms in the sample both require a kta head.
theorem distance_kta (c : Case) (b : String) (k : Ending) :
    (39 ∈ grounds (pair c "abhyāśa" b k) ↔ c = .abl ∧ k = .kta) ∧
    (39 ∈ grounds (pair c "viprakṛṣṭa" b k) ↔ c = .abl ∧ k = .kta) := by
  simp [mem_grounds, caseTest, conditions, dativeAblative, pair]

/-! ## Locative

The shared nipuṇa test above already covers the overlap of 40 with 31.
For 43 ṛṇa includes obligation in the commentary, while an ordinary
gift need not discharge an obligation.
-/

theorem locative_floor {p : Pair} (h : p.leftCase = .loc)
    {n : Nat} (hn : n ∈ grounds p) : 40 ≤ n := by
  obtain ⟨a, b, c, _, _⟩ := inherited_case hn
  simp [h] at a b c
  omega

-- coverage: 2.1.40 | dice_heads | The first three śauṇḍādi heads with a locative give 40 as their earliest ground.
theorem dice_heads (p : Pair) (hhead : p.second ∈ ["śauṇḍa", "dhūrta", "kitava"]) :
    (40 ∈ grounds p ∧ ∀ n ∈ grounds p, 40 ≤ n) ↔ p.leftCase = .loc := by
  constructor
  · exact fun h => (inherited_case h.1).2.2.2.1 (by decide) (by decide)
  · intro h
    refine ⟨?_, fun _ hn => locative_floor h hn⟩
    simp at hhead
    rcases hhead with hs | hs | hs <;> simp [mem_grounds, caseTest, conditions, locative, h, hs]

-- coverage: 2.1.41 | locative_four | Each of the four heads licenses a connected locative first member.
theorem locative_four (p : Pair) :
    41 ∈ grounds p ↔ p.leftCase = .loc ∧
      (p.second = "siddha" ∨ p.second = "śuṣka" ∨ p.second = "pakva" ∨ p.second = "bandha") := by
  simp [mem_grounds, caseTest, conditions, locative]

theorem dry_or_cooked :
    grounds (pair .loc "ātapa" "śuṣka" .kta) = [41] ∧
    grounds (pair .loc "sthālī" "pakva" .kta) = [41] ∧
    grounds (pair .loc "cakra" "bandha") = [41] ∧
    grounds (pair .ins "sthālī" "pakva" .kta) = [] := by decide

-- coverage: 2.1.42 | crow_reading | The kāka synonym needs a disparaging interpretation as well as a locative.
theorem crow_reading (c : Case) (r : Reading) :
    42 ∈ grounds { pair c "tīrtha" "kāka" with reading := r } ↔
      c = .loc ∧ (r = .disparagement ∨ r = .exaggeratedBlame) := by
  simp [mem_grounds, caseTest, conditions, locative, pair, contempt]

theorem literal_crow :
    grounds (pair .loc "tīrtha" "dhvāṅkṣa") = [] ∧
    grounds { pair .loc "tīrtha" "vāyasa" with reading := .disparagement } = [42] := by
  decide

-- coverage: 2.1.43 | obligation | The yat analysis must express debt or prescribed duty with a locative.
theorem obligation (p : Pair) :
    43 ∈ grounds p ↔ p.leftCase = .loc ∧ p.ending = .yat ∧
      (p.reading = .debt ∨ p.reading = .injunction) := by
  simp [mem_grounds, caseTest, conditions, locative]

theorem payment_contrasts :
    grounds { pair .loc "māsa" "deya" .yat with reading := .debt } = [43] ∧
    grounds (pair .loc "māsa" "deya" .yat) = [] ∧
    grounds { pair .loc "pūrvāhṇa" "geya" .yat with reading := .injunction } = [43] := by
  decide

-- coverage: 2.1.44 | forest_name | Araṇya plus tilaka must function as a name in this small naming inventory.
theorem forest_name (c : Case) (r : Reading) :
    44 ∈ grounds { pair c "araṇya" "tilaka" with reading := r } ↔
      c = .loc ∧ r = .name := by
  simp [mem_grounds, caseTest, conditions, locative, pair]

theorem name_contrasts :
    grounds { pair .loc "vana" "kiṃśuka" with reading := .name } = [44] ∧
    grounds (pair .loc "vana" "kiṃśuka") = [] ∧
    grounds { pair .loc "araṇya" "māṣa" with reading := .name } = [44] := by decide

/-- Cases 45–47 share the same right-hand condition, but the first
member and the pragmatic context give independent grounds. -/
-- coverage: 2.1.45 | day_part | Four day or night subdivisions require a locative and a kta head.
theorem day_part (p : Pair) :
    45 ∈ grounds p ↔ p.leftCase = .loc ∧
      (p.first = "pūrvāhṇa" ∨ p.first = "aparāhṇa" ∨
       p.first = "pūrvarātra" ∨ p.first = "apararātra") ∧ p.ending = .kta := by
  simp [mem_grounds, caseTest, conditions, locative]

-- coverage: 2.1.46 | there_kta | Tatra with locative value takes a kta head independently of the time-part list.
theorem there_kta (p : Pair) :
    46 ∈ grounds p ↔ p.leftCase = .loc ∧ p.first = "tatra" ∧ p.ending = .kta := by
  simp [mem_grounds, caseTest, conditions, locative]

theorem time_contrasts :
    grounds (pair .loc "pūrvāhṇa" "kṛta" .kta) = [45] ∧
    grounds (pair .loc "apararātra" "kṛta" .kta) = [45] ∧
    grounds (pair .loc "ahan" "bhukta" .kta) = [] ∧
    grounds (pair .loc "rātri" "vṛtta" .kta) = [] ∧
    grounds (pair .loc "tatra" "bhukta" .kta) = [46] ∧
    grounds (pair .loc "tatra" "peya" .yat) = [] := by decide

-- coverage: 2.1.47 | disparaging_kta | A locative in a pejorative reading combines with a kta head in the model.
theorem disparaging_kta (p : Pair) :
    47 ∈ grounds p ↔ p.leftCase = .loc ∧
      (p.reading = .disparagement ∨ p.reading = .exaggeratedBlame) ∧ p.ending = .kta := by
  simp [mem_grounds, caseTest, conditions, locative, contempt]

-- coverage: 2.1.48 | whole_expression | Pātra plus samita has both the lexical and kta analyses under disparagement.
theorem whole_expression (c : Case) (r : Reading) :
    let p := { pair c "pātra" "samita" .kta with reading := r }
    (47 ∈ grounds p ∧ 48 ∈ grounds p) ↔
      c = .loc ∧ (r = .disparagement ∨ r = .exaggeratedBlame) := by
  simp [mem_grounds, caseTest, conditions, locative, contempt, pair]

/-- One listed expression has two grounds. Another needs only the list.
Crossing the first and second members of two expressions gives no
evidence from that list. -/
theorem reproach_contrasts :
    grounds { pair .loc "udaka" "viśīrṇa" .kta with reading := .disparagement } = [47] ∧
    grounds (pair .loc "udaka" "viśīrṇa" .kta) = [] ∧
    grounds { pair .loc "pātra" "samita" .kta with reading := .disparagement } = [47, 48] ∧
    grounds { pair .loc "pātra" "bahula" with reading := .disparagement } = [48] ∧
    grounds (pair .loc "pātra" "bahula") = [] ∧
    grounds { pair .loc "geha" "śūra" with reading := .disparagement } = [48] ∧
    grounds { pair .loc "pātra" "śūra" with reading := .disparagement } = [] := by decide

/-! ## 49, co-reference and precedence

Compare snāta-anulipta, where the same person bathed before applying
ointment, with eka-śāṭī and the separate possessive phrase ekasyāḥ śāṭī.
The latter has distinct referents and unequal case. In the temporal
branch the ordering test remains necessary even when the two subjects
and both cases coincide.
-/

theorem apposition_iff (p : Pair) :
    49 ∈ grounds p ↔ p.leftCase = p.rightCase ∧
      (p.leftId = p.rightId ∧ p.first ≠ p.second) ∧
      (prior p = true ∨ p.first ∈ namedModifiers) := by
  simp [mem_grounds, caseTest, conditions, apposition]

-- coverage: 2.1.49 | no_reverse_precedence | With unlisted predicates two opposite time orders cannot both license apposition.
theorem no_reverse_precedence (p q : Pair)
    (hp : p.first ∉ namedModifiers) (hq : q.first ∉ namedModifiers)
    (h₁ : q.leftTime? = p.rightTime?) (h₂ : q.rightTime? = p.leftTime?)
    (h : 49 ∈ grounds p) : 49 ∉ grounds q := by
  intro h'
  have t := ((apposition_iff p).mp h).2.2.resolve_right hp
  have u := ((apposition_iff q).mp h').2.2.resolve_right hq
  cases h₃ : p.leftTime? <;> cases h₄ : p.rightTime? <;>
    simp [prior, h₁, h₂, h₃, h₄] at t u
  omega

theorem bathed_then_anointed (i j a b : Nat) :
    49 ∈ grounds { pair .nom "snāta" "anulipta" .kta with
      leftId := a, rightId := b, leftTime? := some i, rightTime? := some j } ↔
      a = b ∧ i < j := by
  simp [apposition_iff, prior, namedModifiers, pair]

theorem one_cloth (c : Case) (i j : Nat) :
    49 ∈ grounds { pair c "eka" "śāṭī" with leftId := i, rightId := j } ↔
      c = .nom ∧ i = j := by
  simp [apposition_iff, namedModifiers, pair]

theorem apposition_contrasts :
    grounds { pair .nom "snāta" "anulipta" .kta with
      rightId := 0, leftTime? := some 2, rightTime? := some 5 } = [49] ∧
    grounds { pair .nom "snāta" "anulipta" .kta with
      rightId := 0, leftTime? := some 2, rightTime? := some 2 } = [] ∧
    grounds { pair .nom "nava" "anna" with rightId := 0 } = [49] ∧
    grounds { pair .nom "eka" "śāṭī" with rightId := 0 } = [49] ∧
    grounds (pair .gen "eka" "śāṭī") = [] := by decide

end Panini.Batch.B020
