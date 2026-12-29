import Std

/-!
# Accent of compounds, 6.2.138–157

Readings and test cases follow the Kāśikāvṛtti under the individual headings
at https://ashtadhyayi.com/kashika/23 and the corresponding Sanskrit Documents
edition, e.g. https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.148.htm .
The sūtra numbering follows the pinned ashtadhyayi-com/data text (1ad4bfdf).

Inputs are already analysed compounds. Each member supplies one slot per vowel
before external inflection or coalescence. A high slot represents udātta, a low
one anudātta. We do not derive the lexical accents or subsequent svarita.
Strings are IAST lexical keys, independent of surface sandhi. Case, kāraka,
affix, denotation and type of compound are known from the analysis. We give
separate operations on the respective domains, with no global priority claim.
`none` means that the fragment makes no assignment. Lexical lists are samples,
so the domain excludes unlisted members of special gaṇas.
-/

namespace Panini.Batch.B141

/-- Nonempty vowel sequence. Multiple high slots survive nested compounds. -/
structure Accent where
  initial : Bool
  rest : List Bool
  deriving DecidableEq, Repr

def Accent.slots (a : Accent) := a.initial :: a.rest
def Accent.low (a : Accent) := List.replicate a.slots.length false
def Accent.join (a b : Accent) : Accent := ⟨a.initial, a.rest ++ b.slots⟩

def keepRight (l r : Accent) := l.low ++ r.slots
def keepLeft (l r : Accent) := l.slots ++ r.low

/-- 6.2.138. The alternatives must include every relevant other form of
the second member. A short allomorph alone does not establish nitya. -/
def shiti (bahuvrihi : Bool) (a b : String) (variants : List Accent)
    (l r : Accent) : Option (List Bool) :=
  if bahuvrihi && a == "śiti" && b != "bhasat" &&
     (r :: variants).all (fun w => w.slots.length ≤ 2) then
    some (keepRight l r)
  else none

-- coverage: 6.2.138 | shiti_iff | In a śiti bahuvrīhi require at most two vowels in every supplied form and exclude bhasat.
theorem shiti_iff (bv : Bool) (a b : String) (variants : List Accent) (l r : Accent) :
    shiti bv a b variants l r = some (l.low ++ r.slots) ↔
      bv = true ∧ a = "śiti" ∧ b ≠ "bhasat" ∧
        ∀ v ∈ r :: variants, v.slots.length ≤ 2 := by
  simp [shiti, keepRight, List.all_eq_true, and_assoc]

def initialTwo : Accent := ⟨true, [false]⟩
def finalTwo : Accent := ⟨false, [true]⟩

theorem shiti_contrasts :
    shiti true "śiti" "pāda" [] initialTwo initialTwo = some [false, false, true, false] ∧
    shiti false "śiti" "pāda" [] initialTwo initialTwo = none ∧
    shiti true "śiti" "bhasat" [] initialTwo finalTwo = none ∧
    shiti true "śiti" "kakud" [⟨false, [true, false]⟩] initialTwo finalTwo = none := by
  decide

/-- Members are keyed separately. The listed compounds retain both accents
even independently of the general deity-dvandva test. -/
def vanaspati : List (String × String) :=
  [("vana", "pati"), ("bṛhat", "pati"), ("śacī", "pati"),
   ("tanū", "napāt"), ("nara", "śaṃsa"), ("śaṇḍa", "marka")]

def exemptions := ["pṛthivī", "rudra", "pūṣan", "manthin"]

def simultaneous (a b : String) (dvandva deities : Bool) (l r : Accent) : Option Accent :=
  if (a,b) ∈ vanaspati ∨
      (dvandva = true ∧ deities = true ∧ (r.initial = true ∨ b ∈ exemptions)) then
    some (l.join r)
  else none

-- coverage: 6.2.140 | listed_retention | Both members retain all lexical high slots in six vanaspati-group compounds.
theorem listed_retention (a b : String) (dv gods : Bool) (l r : Accent)
    (h : (a,b) ∈ vanaspati) :
    ∃ w, simultaneous a b dv gods l r = some w ∧
      w.slots = l.slots ++ r.slots ∧
      w.slots.count true = l.slots.count true + r.slots.count true := by
  refine ⟨l.join r, by simp [simultaneous, h], rfl, ?_⟩
  change (l.slots ++ r.slots).count true = _
  exact List.count_append

-- coverage: 6.2.141 | deity_retention | A deity dvandva with a high initial on the right retains both profiles, including multiple accents.
theorem deity_retention (a b : String) (l r : Accent) (h : r.initial = true) :
    (simultaneous a b true true l r).map Accent.slots =
      some (l.slots ++ r.slots) := by
  simp [simultaneous, h, Accent.slots, Accent.join]

-- coverage: 6.2.142 | deity_exclusions | A low right initial blocks joint retention outside the four exceptions and independent gaṇa.
theorem deity_exclusions (a b : String) (l r : Accent)
    (unlisted : (a,b) ∉ vanaspati) (low : r.initial = false) :
    simultaneous a b true true l r = some (l.join r) ↔
      b = "pṛthivī" ∨ b = "rudra" ∨ b = "pūṣan" ∨ b = "manthin" := by
  have h : simultaneous a b true true l r = some (l.join r) ↔ b ∈ exemptions := by
    simp [simultaneous, unlisted, low]
  rw [h]
  simp [exemptions]

/-- Indrābṛhaspatī on the initial-accent reading of bṛhat in the Nyāsa
ad 6.2.141. The second operation consumes the actual first result. -/
theorem three_highs :
    ((simultaneous "bṛhat" "pati" false false initialTwo initialTwo).bind
      (simultaneous "indra" "bṛhaspati" true true initialTwo)).map
        (fun a => a.slots.count true) = some 3 := by decide

theorem deity_boundaries :
    simultaneous "indra" "agni" true true initialTwo finalTwo = none ∧
    simultaneous "soma" "rudra" true true initialTwo finalTwo =
      some ⟨true, [false,false,true]⟩ ∧
    simultaneous "indra" "soma" false true initialTwo initialTwo = none ∧
    simultaneous "plakṣa" "nyagrodha" true false initialTwo ⟨true,[false,false]⟩ = none := by
  decide

/-- 6.2.143 supplies the operation used by the following rules. The
initial vowel of the final member ensures there is a target even if
its remainder is empty. -/
def anta (l r : Accent) : List Bool :=
  List.replicate (l.slots.length + r.rest.length) false ++ [true]

-- coverage: 6.2.143 | anta_spec | The shared final-accent operation preserves the vowel count and places the sole high on the last vowel.
theorem anta_spec (l r : Accent) :
    (anta l r).length = l.slots.length + r.slots.length ∧
    (anta l r).getLast? = some true ∧ (anta l r).count true = 1 := by
  simp [anta, Accent.slots, Nat.add_assoc, List.count_replicate]

/-- In each first-member retention test below the two possible outcomes
differ on the final vowel, regardless of the input accents. -/
theorem keepLeft_ne_anta (l r : Accent) : keepLeft l r ≠ anta l r := by
  intro e
  have h := congrArg List.getLast? e
  rw [(anta_spec l r).2.1] at h
  have endLow : r.low = List.replicate r.rest.length false ++ [false] :=
    List.replicate_succ'
  simp [keepLeft, endLow] at h

inductive SourceCase where
  | instrumental | locative | other
  deriving DecidableEq

/-- Here a gati is adjacent to the derivative. A residual genitive
is separate from a kāraka genitive. -/
inductive Role where
  | gati | karaka (v : SourceCase) | upapada | residual
  deriving DecidableEq

def Role.isKaraka : Role → Bool
  | .karaka _ => true
  | _ => false

inductive Krt where
  | tha | atha | ghan | kta | ac | ap | itra | ka
  | ana | man | ktin | other
  deriving DecidableEq

inductive Denotation where
  | action | object | agent | instrument | other
  deriving DecidableEq

inductive Use where
  | ordinary | name | cowName | blessingName | comparison | agentInState
  deriving DecidableEq

/-- Domain of 6.2.139, 144–151 is binary tatpuruṣas with kṛt final
member. For names the blessing and cow readings are kept separate. -/
structure KrtPair where
  first : String
  second : String
  role : Role
  affix : Krt
  sense : Denotation := .other
  use : Use := .ordinary

def acita (x : KrtPair) : Bool :=
  [("ā", "cita"), ("ā", "svāpita"), ("pari", "gṛhīta"),
    ("prati", "panna"), ("upa", "hata"), ("upa", "sthita")].contains
      (x.first, x.second) ||
    (x.first == "sam" && x.second == "hitā" && x.use != .cowName)

/-- 6.2.146, 148. Follow both restrictions in the Kāśikā, including
the non-benedictive conch called Devadatta. -/
def nameAccent (x : KrtPair) : Bool :=
  let isName := x.use == .name || x.use == .cowName || x.use == .blessingName
  let pair := x.second == "datta" || x.second == "śruta"
  isName && !acita x &&
    (!x.role.isKaraka || (pair == (x.use == .blessingName)))

/-- Small sample of the open pravṛddha group. Kāśikā ad 147 allows
ordinary usage, treating the common contextual examples as illustrative. -/
def pravrddha (x : KrtPair) : Bool :=
  [("pra", "vṛddha"), ("pra", "yukta"), ("ava", "hita"),
   ("khaṭvā", "ārūḍha"), ("kavi", "śasta")].contains (x.first, x.second)

/-- Under 6.2.48–49, an instrumental or adjacent gati would retain
its accent before object-denoting kta. The exceptions in 145–149
and krīta in 151 restore the last vowel as the target. -/
def retainBeforeKta (x : KrtPair) : Bool :=
  let instr := x.role == .karaka .instrumental
  let gati := x.role == .gati
  let suOrComparison := (gati && x.first == "su") || (instr && x.use == .comparison)
  let special := suOrComparison || nameAccent x || pravrddha x ||
    (instr && x.use == .agentInState) || (x.role.isKaraka && x.second == "krīta")
  x.sense == .object && (instr || gati) && !special

def karakaHeads := ["vyākhyāna", "śayana", "āsana", "sthāna", "yājaka", "pūjaka"]

def extraKaraka (x : KrtPair) : Bool :=
  (x.affix == .ana && (x.sense == .object || x.sense == .action)) ||
   x.affix == .man || x.affix == .ktin ||
   karakaHeads.contains x.second

def krtAccent (x : KrtPair) (l r : Accent) : Option (List Bool) :=
  if x.role == .residual then none
  else some (match x.affix with
    | .tha | .atha | .ghan | .ac | .ap | .itra | .ka => anta l r
    | .kta => if retainBeforeKta x then keepLeft l r else anta l r
    | _ => if x.role.isKaraka && extraKaraka x then anta l r else keepRight l r)

-- coverage: 6.2.139 | ordinary_krt | A regular kāraka derivative retains its own accent after gati, kāraka or upapada, excluding the residual genitive.
theorem ordinary_krt (first : String) (role : Role) (l r : Accent) :
    krtAccent ⟨first, "kāraka", role, .other, .agent, .ordinary⟩ l r =
      if role = .residual then none else some (l.low ++ r.slots) := by
  cases role <;> rfl

-- coverage: 6.2.144 | listed_krt | All eight affix classes take final accent after gati for non-object readings.
theorem listed_krt (f : Krt) (first second : String) (l r : Accent)
    (s : Denotation) (hs : s ≠ .object)
    (hf : f ∈ [Krt.tha, .atha, .ghan, .kta, .ac, .ap, .itra, .ka]) :
    krtAccent ⟨first, second, .gati, f, s, .ordinary⟩ l r = some (anta l r) := by
  cases f <;> first | rfl | simp at hf
  cases s <;> first | rfl | exact False.elim (hs rfl)

def patient (a b : String) (role : Role) (u : Use := .ordinary) : KrtPair :=
  ⟨a, b, role, .kta, .object, u⟩

-- coverage: 6.2.145 | su_comparison | Su as gati and an instrumental standard of comparison override ordinary initial-member retention before object kta.
theorem su_comparison (l r : Accent) (a b : String) :
    krtAccent (patient "su" b .gati) l r = some (anta l r) ∧
    krtAccent (patient a b (.karaka .instrumental) .comparison) l r =
      some (anta l r) ∧
    krtAccent (patient "pra" "kṛta" .gati) l r = some (keepLeft l r) ∧
    krtAccent (patient "su" "stuta" .residual) l r = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 6.2.146 | name_exceptions | Kta names after gati contrast with ācita and the restricted exception for saṃhitā.
theorem name_exceptions (l r : Accent) :
    krtAccent (patient "sam" "bhūta" .gati .name) l r = some (anta l r) ∧
    krtAccent (patient "ā" "cita" .gati .name) l r = some (keepLeft l r) ∧
    krtAccent (patient "sam" "hitā" .gati .name) l r = some (keepLeft l r) ∧
    krtAccent (patient "sam" "hitā" .gati .cowName) l r = some (anta l r) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 6.2.147 | ordinary_pravrddha | Listed pra-vṛddha and pra-yukta receive final accent even without naming, in contrast with pra-kṛta.
theorem ordinary_pravrddha (l r : Accent) (s : Denotation) :
    krtAccent ⟨"pra", "vṛddha", .gati, .kta, s, .ordinary⟩ l r = some (anta l r) ∧
    krtAccent ⟨"pra", "yukta", .gati, .kta, s, .ordinary⟩ l r = some (anta l r) ∧
    krtAccent (patient "pra" "kṛta" .gati) l r = some (keepLeft l r) := by
  cases s <;> exact ⟨rfl, rfl, rfl⟩

-- coverage: 6.2.148 | blessing_names | Check both directions of the datta and śruta restriction for instrumental names, with a gati control.
theorem blessing_names (l r : Accent) :
    krtAccent (patient "deva" "datta" (.karaka .instrumental) .blessingName) l r =
      some (anta l r) ∧
    krtAccent (patient "viṣṇu" "śruta" (.karaka .instrumental) .blessingName) l r =
      some (anta l r) ∧
    krtAccent (patient "deva" "datta" (.karaka .instrumental) .name) l r =
      some (keepLeft l r) ∧
    krtAccent (patient "deva" "pālita" (.karaka .instrumental) .blessingName) l r =
      some (keepLeft l r) ∧
    krtAccent (patient "deva" "khāta" (.karaka .instrumental) .name) l r =
      some (anta l r) ∧
    krtAccent (patient "sam" "śruta" .gati .name) l r = some (anta l r) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 6.2.149 | agent_in_state | Instrumental agent in a particular condition overrides first-member accent before object kta.
theorem agent_in_state (l r : Accent) (a b : String) :
    krtAccent (patient a b (.karaka .instrumental) .agentInState) l r =
      some (anta l r) ∧
    krtAccent (patient "vajra" "hata" (.karaka .instrumental)) l r = some (keepLeft l r) := by
  refine ⟨?_, rfl⟩
  simp [krtAccent, patient, retainBeforeKta]

-- coverage: 6.2.150 | ana_denotation | After a kāraka an ana derivative outside the sampled 151 exceptions takes final accent in action and object readings.
theorem ana_denotation (v : SourceCase) (s : Denotation) (l r : Accent)
    (a b : String) (h : b ∉ karakaHeads) :
    krtAccent ⟨a, b, .karaka v, .ana, s, .ordinary⟩ l r =
      some (if s = .action ∨ s = .object then anta l r else keepRight l r) := by
  cases s <;> simp [krtAccent, Role.isKaraka, extraKaraka, h]

-- coverage: 6.2.151 | karaka_specials | Final accent for kāraka compounds with man, ktin, śayana, yājaka and krīta plus a gati contrast.
theorem karaka_specials (l r : Accent) :
    krtAccent ⟨"ratha", "vartman", .karaka .other, .man, .other, .ordinary⟩ l r =
      some (anta l r) ∧
    krtAccent ⟨"pāṇini", "kṛti", .karaka .other, .ktin, .other, .ordinary⟩ l r =
      some (anta l r) ∧
    krtAccent ⟨"rāja", "śayana", .karaka .other, .ana, .other, .ordinary⟩ l r =
      some (anta l r) ∧
    krtAccent ⟨"brāhmaṇa", "yājaka", .karaka .other, .other, .agent, .ordinary⟩ l r =
      some (anta l r) ∧
    krtAccent (patient "aśva" "krīta" (.karaka .instrumental)) l r = some (anta l r) ∧
    krtAccent ⟨"pra", "kṛti", .gati, .ktin, .other, .ordinary⟩ l r =
      some (keepRight l r) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 6.2.152–154. The first case is the case in the expansion of the
compound. Only ūna and vikala are sampled from the deficiency sense.
For miśra we take sandhi in the sense of an alliance, one interpretation
in https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.154.htm . -/
inductive Nominal where
  | punya | una | vikala | kalaha
  | misra (upasarga : Option String) (alliance : Bool)
  | other
  deriving DecidableEq

def caseAccent (v : SourceCase) (head : Nominal) (l r : Accent) : Option (List Bool) :=
  match v, head with
  | .locative, .punya
  | .instrumental, .una
  | .instrumental, .vikala
  | .instrumental, .kalaha
  | .instrumental, .misra none false => some (anta l r)
  | _, _ => none

-- coverage: 6.2.152 | punya_iff | The puṇya prescription requires a locative first member, excluding the instrumental expansion.
theorem punya_iff (v : SourceCase) (l r : Accent) :
    caseAccent v .punya l r = some (anta l r) ↔ v = .locative := by
  cases v <;> simp [caseAccent]

-- coverage: 6.2.153 | deficiency_quarrel | Both sampled deficiency words and kalaha select instrumental first members for final accent.
theorem deficiency_quarrel (v : SourceCase) (l r : Accent) (w : Nominal)
    (hw : w ∈ [Nominal.una, .vikala, .kalaha]) :
    caseAccent v w l r = some (anta l r) ↔ v = .instrumental := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> cases v <;> simp [caseAccent]

-- coverage: 6.2.154 | misra_iff | Miśra requires an instrumental, no preverb and a non-alliance reading.
theorem misra_iff (v : SourceCase) (p : Option String) (alliance : Bool) (l r : Accent) :
    caseAccent v (.misra p alliance) l r = some (anta l r) ↔
      v = .instrumental ∧ p = none ∧ alliance = false := by
  cases v <;> cases p <;> cases alliance <;> simp [caseAccent]

/-- 6.2.155–157. Distinguish denial of a property from mere otherness,
and inability from abstention under a vow. A suffix with a different
marker is distinct even when the audible segment is identical. -/
inductive NegativeReading where
  | quality | otherness | inability | vow
  deriving DecidableEq

inductive Taddhita where
  | ya | yat | dya | other
  deriving DecidableEq

inductive Meaning where
  | sampadi | arha | hita | alam | purpose | other
  deriving DecidableEq

inductive Formation where
  | secondary (affix : Taddhita) (sense : Meaning)
  | primary (affix : Krt)
  deriving DecidableEq

def negativeAccent (particle : String) (reading : NegativeReading) (word : Formation)
    (l r : Accent) : Option (List Bool) :=
  let licensed := match reading, word with
    | .quality, .secondary a s =>
      [Meaning.sampadi, .arha, .hita, .alam].contains s ||
        ((a == .ya || a == .yat) && s != .purpose)
    | .inability, .primary k => k == .ac || k == .ka
    | _, _ => false
  if particle == "nañ" && licensed then some (anta l r) else none

-- coverage: 6.2.155 | taddhita_quality | For a taddhita outside ya and yat, nañ must deny a property in one of the four specified senses.
theorem taddhita_quality (s : Meaning) (u : NegativeReading) (l r : Accent) :
    negativeAccent "nañ" u (.secondary .other s) l r = some (anta l r) ↔
      u = .quality ∧ (s = .sampadi ∨ s = .arha ∨ s = .hita ∨ s = .alam) := by
  cases u <;> cases s <;> simp [negativeAccent]

-- coverage: 6.2.156 | ya_yat | Exact ya and yat extend quality negation to non-purpose meanings while excluding the differently marked suffix.
theorem ya_yat (a : Taddhita) (u : NegativeReading) (l r : Accent) :
    (negativeAccent "nañ" u (.secondary a .other) l r = some (anta l r) ↔
      u = .quality ∧ (a = .ya ∨ a = .yat)) ∧
    negativeAccent "nañ" u (.secondary a .purpose) l r = none := by
  cases a <;> cases u <;> simp [negativeAccent]

-- coverage: 6.2.157 | incapacity_iff | Among sampled kṛt derivatives only ac and ka in the inability sense qualify here, excluding a vow.
theorem incapacity_iff (k : Krt) (u : NegativeReading) (l r : Accent) :
    negativeAccent "nañ" u (.primary k) l r = some (anta l r) ↔
      u = .inability ∧ (k = .ac ∨ k = .ka) := by
  cases u <;> simp [negativeAccent]
  cases k <;> simp

theorem negative_controls (l r : Accent) :
    negativeAccent "vi" .quality (.secondary .other .arha) l r = none ∧
    negativeAccent "nañ" .otherness (.secondary .yat .other) l r = none ∧
    negativeAccent "nañ" .vow (.primary .ac) l r = none ∧
    negativeAccent "nañ" .quality (.primary .other) l r = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Panini.Batch.B141
