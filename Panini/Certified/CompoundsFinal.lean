import Panini.RuleExact

/-!
# Compound-final prescriptions

The local operation inserts the technical affix **inside** the compound,
as explained under 5.4.68. It preserves the construction and every
member, including any material before the final pair. Its result precedes
it-deletion, replacement, accent, inflection and phonetic realization.
In particular a, ac and ṭac have different outputs here.

Each generator gives the contribution on its own ground. An empty list
is silence, a pair of outputs is a genuine option. A basic provision is
tested before separately numbered prohibitions and exceptions. We follow
the Kāśikā on the indicated sūtra without extra vārttikas unless stated.
See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.68.htm .

Inputs are analyses of a given compound node. A member may itself be
complex. The two rightmost constituents have separate fields, sufficient
also for binary compounds with a complex first member. The lexical keys
are citation stems in unaccented SLP1, before internal sandhi, with
distinct senses supplied where needed. In particular rAjan, rAjYI and
saKi are distinct. Only relevant grammatical contrasts are recorded.
The numeral and indeclinable classifications are of the **initial**
member. A dvigu is a subtype of tatpuruṣa. There is no claim to parse,
classify or license the underlying constructions from raw text.
-/

namespace Panini.Certified.CompoundsFinal

inductive Kind where
  | tat | dvigu | bahu | dvandva | avyayi | other
  deriving DecidableEq, Repr

inductive Sense where
  | counted | axle | eye | blessingPraise | locative | foremost | other
  deriving DecidableEq, Repr

inductive Comparison where
  | leftStandard | rightStandard | none
  deriving DecidableEq, Repr

inductive Source where
  | sup | taddhita | other
  deriving DecidableEq, Repr

inductive Treatment where
  | overt | luk | slu | lup
  deriving DecidableEq, Repr

/-- The following affix, when present, is external to the compound.
The two neuter features distinguish the compound from its last member. -/
structure Frame where
  kind : Kind
  left : String
  right : String
  earlier : List String := []
  sense : Sense := .other
  numeral : Bool := false
  indeclinable : Bool := false
  partOfTime : Bool := false
  classTerm : Bool := false
  name : Bool := false
  comparison : Comparison := .none
  animate : Bool := false
  following : Option (Source × Treatment) := none
  brahmin : Bool := false
  territory : Bool := false
  residence : Bool := false
  aggregate : Bool := false
  vedic : Bool := false
  neuter : Bool := false
  rightNeuter : Bool := false
  deriving Repr

inductive Suffix where
  | dac | a | ac | tac | further (name : String)
  deriving DecidableEq, Repr

inductive Piece where
  | member (key : String)
  | suffix (s : Suffix)
  deriving DecidableEq, Repr

@[ext] structure Result where
  kind : Kind
  items : List Piece
  deriving DecidableEq, Repr

structure Query where
  f : Frame
  result : Result

def members (f : Frame) :=
  (f.earlier ++ [f.left, f.right]).map Piece.member

def bare (f : Frame) : Result := ⟨f.kind, members f⟩

def attach (f : Frame) (s : Suffix) : Result :=
  { bare f with items := (bare f).items ++ [.suffix s] }

def generate (f : Frame) (s : Suffix) (optional eligible : Bool) : List Result :=
  if eligible then attach f s :: (if optional then [bare f] else []) else []

def run (s : Suffix) (optional : Bool) (test : Frame → Bool) (q : Query) :=
  (generate q.f s optional (test q.f)).contains q.result

/-- The reference relation checks the result by reading from its right
edge, including the entire remaining sequence in reverse order. -/
def Ends (q : Query) (s : Suffix) : Prop :=
  q.result.kind = q.f.kind ∧
    q.result.items.reverse = .suffix s :: .member q.f.right :: .member q.f.left ::
      (q.f.earlier.reverse.map Piece.member)

def Bare (q : Query) : Prop :=
  q.result.kind = q.f.kind ∧
    q.result.items.reverse = .member q.f.right :: .member q.f.left ::
      (q.f.earlier.reverse.map Piece.member)

private theorem bare_iff (q : Query) : q.result = bare q.f ↔ Bare q := by
  rw [Result.ext_iff, ← List.reverse_inj]
  simp [bare, Bare, members, List.map_reverse]

private theorem attach_iff (q : Query) (s : Suffix) :
    q.result = attach q.f s ↔ Ends q s := by
  rw [Result.ext_iff, ← List.reverse_inj]
  simp [attach, bare, Ends, members, List.map_reverse]

private theorem required (s : Suffix) (test : Frame → Bool) (q : Query) :
    run s false test q = true ↔ test q.f = true ∧ Ends q s := by
  simp [run, generate, attach_iff]

private theorem optional (s : Suffix) (test : Frame → Bool) (q : Query) :
    run s true test q = true ↔ test q.f = true ∧ (Ends q s ∨ Bare q) := by
  simp [run, generate, attach_iff, bare_iff]

private def plus (f : Frame) (s : Suffix) : Query := ⟨f, attach f s⟩
private def minus (f : Frame) : Query := ⟨f, bare f⟩

def tat (f : Frame) := [Kind.tat, .dvigu].contains f.kind

def Tat (f : Frame) := f.kind = .tat ∨ f.kind = .dvigu

private theorem tat_iff (f : Frame) : tat f = true ↔ Tat f := by
  simp [tat, Tat]

/-! ## General compound endings

The counted sense is the saṃkhyeya of 2.2.25. It includes the disjunctive
and multiplicative analyses discussed in the Nyāsa. It describes what
the compound refers to, independently of its final word. -/

def countTest (f : Frame) :=
  f.kind == .bahu && f.sense == .counted && !["bahu", "gaRa"].contains f.right

def countSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.sense = .counted ∧
    q.f.right ≠ "bahu" ∧ q.f.right ≠ "gaRa" ∧ Ends q .dac

-- coverage: 5.4.73 | exactCount | Attach ḍac to a bahuvrīhi denoting the counted things, except after bahu or gaṇa.
-- reading: 5.4.73 | exactCount | Kāśikā and Nyāsa include alternatives and multiples in saṃkhyeya. The supplemental tatpuruṣa extension is separate. | Compound category, counted reference and final lexical identity. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.73.htm
theorem exactCount : RuleExact "5.4.73" (run .dac false countTest) countSpec := by
  constructor
  · intro q
    simp [required, countTest, countSpec, and_assoc]
  · exact ⟨plus {kind := .bahu, left := "upa", right := "daSan", sense := .counted} .dac,
      by decide⟩
  · exact ⟨plus {kind := .bahu, left := "upa", right := "gaRa", sense := .counted} .dac,
      by decide⟩

/-- Both lists are tested independently, so all pairings are available. -/
def pairTest (xs ys : List String) (f : Frame) := xs.contains f.left && ys.contains f.right

def hair (q : Query) :=
  (q.f.left = "prati" ∨ q.f.left = "anu" ∨ q.f.left = "ava") ∧
    (q.f.right = "sAman" ∨ q.f.right = "loman") ∧ Ends q .ac

-- coverage: 5.4.75 | exactHair | Attach ac after any of the six pairings of prati, anu or ava with sāman or loman.
-- reading: 5.4.75 | exactHair | Kāśikā on the undivided sūtra in any compound class, before further examples derived by yogavibhāga. | Lexical analysis of the preceding and final constituents. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.75.htm
theorem exactHair : RuleExact "5.4.75"
    (run .ac false (pairTest ["prati","anu","ava"] ["sAman","loman"])) hair := by
  constructor
  · intro q
    simp [required, pairTest, hair, and_assoc]
  · exact ⟨plus {kind := .tat, left := "anu", right := "loman"} .ac, by decide⟩
  · exact ⟨plus {kind := .tat, left := "pra", right := "loman"} .ac, by decide⟩

def aperture (f : Frame) := f.right == "akzi" && f.sense != .eye

def apertureSpec (q : Query) := q.f.right = "akzi" ∧ q.f.sense ≠ .eye ∧ Ends q .ac

-- coverage: 5.4.76 | exactAperture | Attach ac to compounds ending in akṣi outside the sense of a living being's eye.
-- reading: 5.4.76 | exactAperture | Kāśikā explains darśana as the bodily organ, leaving openings through which one sees within the rule. | Lexeme and current sense of the last member. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.76.htm
theorem exactAperture : RuleExact "5.4.76" (run .ac false aperture) apertureSpec := by
  constructor
  · intro q
    simp [required, aperture, apertureSpec, and_assoc]
  · exact ⟨plus {kind := .tat, left := "go", right := "akzi"} .ac, by decide⟩
  · exact ⟨plus {kind := .tat, left := "brAhmaRa", right := "akzi", sense := .eye} .ac,
      by decide⟩

def splendour (q : Query) :=
  (q.f.left = "brahman" ∨ q.f.left = "hastin") ∧ q.f.right = "varcas" ∧ Ends q .ac

-- coverage: 5.4.78 | exactSplendour | Attach ac to varcas after brahman or hastin.
-- reading: 5.4.78 | exactSplendour | Kāśikā on the two words of the sūtra, before the proposal to add palya and rājan. | Lexical identities at the right boundary of the compound. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.78.htm
theorem exactSplendour : RuleExact "5.4.78"
    (run .ac false (pairTest ["brahman","hastin"] ["varcas"])) splendour := by
  constructor
  · intro q
    simp [required, pairTest, splendour, and_assoc]
  · exact ⟨plus {kind := .tat, left := "hastin", right := "varcas"} .ac, by decide⟩
  · exact ⟨plus {kind := .tat, left := "rAjan", right := "varcas"} .ac, by decide⟩

def dark (q : Query) :=
  (q.f.left = "ava" ∨ q.f.left = "sam" ∨ q.f.left = "anDa") ∧
    q.f.right = "tamas" ∧ Ends q .ac

-- coverage: 5.4.79 | exactDark | Attach ac to tamas after ava, sam or andha.
-- reading: 5.4.79 | exactDark | Kāśikā carries ac across the full three-member list without a tatpuruṣa condition. | Compound members in citation form, before assimilation of sam. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.79.htm
theorem exactDark : RuleExact "5.4.79"
    (run .ac false (pairTest ["ava","sam","anDa"] ["tamas"])) dark := by
  constructor
  · intro q
    simp [required, pairTest, dark, and_assoc]
  · exact ⟨plus {kind := .tat, left := "sam", right := "tamas"} .ac, by decide⟩
  · exact ⟨minus {kind := .tat, left := "anDa", right := "tamas"}, by decide⟩

def blessingTest (f : Frame) :=
  pairTest ["Svas"] ["vasIyas","Sreyas"] f && f.sense == .blessingPraise

def blessingSpec (q : Query) :=
  q.f.left = "Svas" ∧ (q.f.right = "vasIyas" ∨ q.f.right = "Sreyas") ∧
    q.f.sense = .blessingPraise ∧ Ends q .ac

-- coverage: 5.4.80 | exactBlessing | Attach ac to śvas with vasīyas or śreyas in the benedictive construction.
-- reading: 5.4.80 | exactBlessing | Kāśikā takes śvas here as the praise of the second member in a blessing. | The compound and the particular value of śvas, independently of the affix. | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/चतुर्थः_पादः
theorem exactBlessing : RuleExact "5.4.80" (run .ac false blessingTest) blessingSpec := by
  constructor
  · intro q
    simp [required, pairTest, blessingTest, blessingSpec, and_assoc]
  · exact ⟨plus {kind := .tat, left := "Svas", right := "Sreyas", sense := .blessingPraise}
      .ac, by decide⟩
  · exact ⟨plus {kind := .tat, left := "Svas", right := "Sreyas"} .ac, by decide⟩

def secrecy (q : Query) :=
  (q.f.left = "anu" ∨ q.f.left = "ava" ∨ q.f.left = "tapta") ∧
    q.f.right = "rahas" ∧ Ends q .ac

-- coverage: 5.4.81 | exactSecrecy | Attach ac after rahas preceded by anu, ava or tapta.
-- reading: 5.4.81 | exactSecrecy | Kāśikā gives three alternative predecessors with the same ac ending. | Preceding member and final stem of the analysed compound. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.81.htm
theorem exactSecrecy : RuleExact "5.4.81"
    (run .ac false (pairTest ["anu","ava","tapta"] ["rahas"])) secrecy := by
  constructor
  · intro q
    simp [required, pairTest, secrecy, and_assoc]
  · exact ⟨plus {kind := .tat, left := "tapta", right := "rahas"} .ac, by decide⟩
  · exact ⟨plus {kind := .tat, left := "sam", right := "rahas"} .ac, by decide⟩

def chestTest (f : Frame) := pairTest ["prati"] ["uras"] f && f.sense == .locative

def chestSpec (q : Query) :=
  q.f.left = "prati" ∧ q.f.right = "uras" ∧ q.f.sense = .locative ∧ Ends q .ac

-- coverage: 5.4.82 | exactChest | Attach ac to prati with uras only in a locative use of uras.
-- reading: 5.4.82 | exactChest | Kāśikā takes saptamīstha as locative meaning, excluding the analysis pratigatam uraḥ. | Lexical members and case sense of the final constituent before ending loss. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.82.htm
theorem exactChest : RuleExact "5.4.82" (run .ac false chestTest) chestSpec := by
  constructor
  · intro q
    simp [required, pairTest, chestTest, chestSpec, and_assoc]
  · exact ⟨plus {kind := .avyayi, left := "prati", right := "uras", sense := .locative} .ac,
      by decide⟩
  · exact ⟨plus {kind := .tat, left := "prati", right := "uras"} .ac, by decide⟩

/-! ## Tatpuruṣa and the day-night exception

The ekadeśa here and in the replacement below is a part of the relevant
division of time, e.g. its earlier or later portion. It is an open class.
The left lexical keys refer to the constituents immediately preceding
the final stem. The two initial-member classes are tested separately. -/

def initial (f : Frame) := f.numeral || f.indeclinable
def Initial (f : Frame) := f.numeral = true ∨ f.indeclinable = true

private theorem initial_iff (f : Frame) : initial f = true ↔ Initial f := by
  simp [initial, Initial]

def digit (f : Frame) := tat f && initial f && f.right == "aNguli"

def digitSpec (q : Query) :=
  Tat q.f ∧ Initial q.f ∧ q.f.right = "aNguli" ∧ Ends q .ac

-- coverage: 5.4.86 | exactDigit | Attach ac to an aṅguli-final tatpuruṣa beginning with a numeral or an indeclinable.
-- reading: 5.4.86 | exactDigit | Kāśikā begins tatpuruṣa scope here. Matching bahuvrīhis are excluded. | Construction, grammatical class of the initial member and final stem. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.86.htm
theorem exactDigit : RuleExact "5.4.86" (run .ac false digit) digitSpec := by
  constructor
  · intro q
    simp [required, digit, digitSpec, tat_iff, initial_iff, and_assoc]
  · exact ⟨plus {kind := .dvigu, left := "dvi", right := "aNguli", numeral := true} .ac,
      by decide⟩
  · exact ⟨plus {kind := .bahu, left := "paYcan", right := "aNguli", numeral := true} .ac,
      by decide⟩

def timeBase (f : Frame) :=
  initial f || f.partOfTime || ["sarva","saNKyAta","puRya"].contains f.left

def TimeBase (f : Frame) :=
  Initial f ∨ f.partOfTime = true ∨ f.left = "sarva" ∨ f.left = "saNKyAta" ∨ f.left = "puRya"

private theorem time_iff (f : Frame) : timeBase f = true ↔ TimeBase f := by
  simp [timeBase, TimeBase, initial_iff, or_assoc]

def night (f : Frame) :=
  f.right == "rAtri" &&
    ((tat f && timeBase f) || (f.kind == .dvandva && f.left == "ahan"))

def nightSpec (q : Query) :=
  q.f.right = "rAtri" ∧
    ((Tat q.f ∧ TimeBase q.f) ∨ (q.f.kind = .dvandva ∧ q.f.left = "ahan")) ∧ Ends q .ac

-- coverage: 5.4.87 | exactNight | Attach ac to rātri with the inherited two initial classes, specified further tatpuruṣa contexts or the ahan dvandva.
-- reading: 5.4.87 | exactNight | Kāśikā and Nyāsa reserve ahan for the dvandva. Sarva, part, saṃkhyāta and puṇya extend the tatpuruṣa list. | Compound type, members, initial grammatical classes and temporal part relation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.87.htm
theorem exactNight : RuleExact "5.4.87" (run .ac false night) nightSpec := by
  constructor
  · intro q
    simp [required, night, nightSpec, tat_iff, time_iff, and_assoc]
  · exact ⟨plus {kind := .dvandva, left := "ahan", right := "rAtri"} .ac, by decide⟩
  · exact ⟨plus {kind := .dvandva, left := "sarva", right := "rAtri"} .ac, by decide⟩

/-- The ṭac prescription supplies the environment for 5.4.88 below. -/
def royal (f : Frame) := tat f && ["rAjan","ahan","saKi"].contains f.right

def royalSpec (q : Query) :=
  Tat q.f ∧ (q.f.right = "rAjan" ∨ q.f.right = "ahan" ∨ q.f.right = "saKi") ∧
    Ends q .tac

-- coverage: 5.4.91 | exactRoyal | Attach ṭac to a tatpuruṣa ending in rājan, ahan or sakhi.
-- reading: 5.4.91 | exactRoyal | Kāśikā with the tatpuruṣa heading of 5.4.86, before general prohibitions. The distinct stem rājñī is excluded. | Analysed type and unaltered lexical stem at the right boundary. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.91.htm
theorem exactRoyal : RuleExact "5.4.91" (run .tac false royal) royalSpec := by
  constructor
  · intro q
    simp [required, royal, royalSpec, tat_iff, and_assoc]
  · exact ⟨plus {kind := .tat, left := "madra", right := "rAjan"} .tac, by decide⟩
  · exact ⟨plus {kind := .tat, left := "madra", right := "rAjYI"} .tac, by decide⟩

def noLuk (f : Frame) :=
  match f.following with
  | some (.taddhita,.luk) => false
  | _ => true

def NoLuk (f : Frame) := f.following ≠ some (.taddhita,.luk)

private theorem noLuk_iff (f : Frame) : noLuk f = true ↔ NoLuk f := by
  cases h : f.following with
  | none => simp [NoLuk, noLuk, h]
  | some p =>
    rcases p with ⟨a,t⟩
    cases a <;> cases t <;> simp [NoLuk, noLuk, h]

def cattle (f : Frame) := tat f && f.right == "go" && noLuk f

def cattleSpec (q : Query) := Tat q.f ∧ q.f.right = "go" ∧ NoLuk q.f ∧ Ends q .tac

-- coverage: 5.4.92 | exactCattle | Attach ṭac to a go-final tatpuruṣa except where a following taddhita undergoes luk.
-- reading: 5.4.92 | exactCattle | Kāśikā distinguishes sup-luk and an overt taddhita from taddhita-luk. | Compound analysis and following affix with its derivational treatment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.92.htm
theorem exactCattle : RuleExact "5.4.92" (run .tac false cattle) cattleSpec := by
  let f : Frame := {kind := .dvigu, left := "paYcan", right := "go", numeral := true}
  constructor
  · intro q
    simp [required, cattle, cattleSpec, tat_iff, noLuk_iff, and_assoc]
  · exact ⟨plus {f with following := some (.taddhita,.overt)} .tac, by decide +revert⟩
  · exact ⟨plus {f with following := some (.taddhita,.luk)} .tac, by decide +revert⟩

def leading (f : Frame) := tat f && f.right == "uras" && f.sense == .foremost

def leadingSpec (q : Query) :=
  Tat q.f ∧ q.f.right = "uras" ∧ q.f.sense = .foremost ∧ Ends q .tac

-- coverage: 5.4.93 | exactLeading | Attach ṭac to a tatpuruṣa ending in uras when it denotes what is foremost.
-- reading: 5.4.93 | exactLeading | Kāśikā takes agra as pradhāna, excluding literal possession of a chest. | Compound class, final lexical stem and its intended sense. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.93.htm
theorem exactLeading : RuleExact "5.4.93" (run .tac false leading) leadingSpec := by
  constructor
  · intro q
    simp [required, leading, leadingSpec, tat_iff, and_assoc]
  · exact ⟨plus {kind := .tat, left := "aSva", right := "uras", sense := .foremost} .tac,
      by decide⟩
  · exact ⟨plus {kind := .tat, left := "devadatta", right := "uras"} .tac, by decide⟩

def denomination (f : Frame) :=
  tat f && ["anas","aSman","ayas","saras"].contains f.right && (f.classTerm || f.name)

def denominationSpec (q : Query) :=
  Tat q.f ∧
    (q.f.right = "anas" ∨ q.f.right = "aSman" ∨ q.f.right = "ayas" ∨ q.f.right = "saras") ∧
    (q.f.classTerm = true ∨ q.f.name = true) ∧ Ends q .tac

-- coverage: 5.4.94 | exactDenomination | Attach ṭac for anas, aśman, ayas and saras in both class and conventional name uses.
-- reading: 5.4.94 | exactDenomination | Kāśikā gives both readings for each final word and excludes an ordinary descriptive tatpuruṣa. | Tatpuruṣa analysis, final stem and the compound's use as a kind or name. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.94.htm
theorem exactDenomination : RuleExact "5.4.94" (run .tac false denomination)
    denominationSpec := by
  constructor
  · intro q
    simp [required, denomination, denominationSpec, tat_iff, and_assoc]
  · exact ⟨plus {kind := .tat, left := "mahat", right := "anas", name := true} .tac,
      by decide⟩
  · exact ⟨plus {kind := .tat, left := "sat", right := "aSman"} .tac, by decide⟩

def tatPair (xs : List String) (y : String) (f : Frame) := tat f && pairTest xs [y] f

def carpenter (q : Query) :=
  Tat q.f ∧ (q.f.left = "grAma" ∨ q.f.left = "kOwa") ∧ q.f.right = "takzan" ∧ Ends q .tac

-- coverage: 5.4.95 | exactCarpenter | Attach ṭac after takṣan preceded by grāma or kauṭa in a tatpuruṣa.
-- reading: 5.4.95 | exactCarpenter | Kāśikā ends the jāti and saṃjñā requirements of 5.4.94 here. | Type of compound and identities of the adjacent members. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.95.htm
theorem exactCarpenter : RuleExact "5.4.95"
    (run .tac false (tatPair ["grAma","kOwa"] "takzan")) carpenter := by
  constructor
  · intro q
    simp [required, tatPair, pairTest, carpenter, tat_iff, and_assoc]
  · exact ⟨plus {kind := .tat, left := "grAma", right := "takzan"} .tac, by decide⟩
  · exact ⟨plus {kind := .tat, left := "rAjan", right := "takzan"} .tac, by decide⟩

def surpass (q : Query) :=
  Tat q.f ∧ q.f.left = "ati" ∧ q.f.right = "Svan" ∧ Ends q .tac

-- coverage: 5.4.96 | exactSurpass | Attach ṭac in a tatpuruṣa with ati before śvan.
-- reading: 5.4.96 | exactSurpass | Kāśikā includes animate examples, independently of the following comparison prescription. | Construction and adjacent members in their lexical forms. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.96.htm
theorem exactSurpass : RuleExact "5.4.96"
    (run .tac false (tatPair ["ati"] "Svan")) surpass := by
  constructor
  · intro q
    simp [required, tatPair, pairTest, surpass, tat_iff, and_assoc]
  · exact ⟨plus {kind := .tat, left := "ati", right := "Svan", animate := true} .tac,
      by decide⟩
  · exact ⟨plus {kind := .tat, left := "ati", right := "Svan"} .ac, by decide⟩

/-! The location of the standard changes across these two sūtras.
In 97 the dog is the standard. In the Kāśikā's phalakam iva sakthi
at 98 the preceding plank supplies the standard. -/

def likeDog (f : Frame) :=
  tat f && f.right == "Svan" && f.comparison == .rightStandard && !f.animate

def likeDogSpec (q : Query) :=
  Tat q.f ∧ q.f.right = "Svan" ∧ q.f.comparison = .rightStandard ∧
    q.f.animate = false ∧ Ends q .tac

-- coverage: 5.4.97 | exactLikeDog | Attach ṭac to a śvan-final tatpuruṣa comparing an inanimate referent to a dog.
-- reading: 5.4.97 | exactLikeDog | Kāśikā requires śvan itself as the standard and excludes an animate subject such as a monkey. | Type, last stem, orientation of comparison and animacy of the referent. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.97.htm
theorem exactLikeDog : RuleExact "5.4.97" (run .tac false likeDog) likeDogSpec := by
  constructor
  · intro q
    simp [required, likeDog, likeDogSpec, tat_iff, and_assoc]
  · exact ⟨plus {kind := .tat, left := "Palaka", right := "Svan", comparison := .rightStandard}
      .tac, by decide⟩
  · let f : Frame := {kind := .tat, left := "vAnara", right := "Svan", animate := true}
    exact ⟨plus {f with comparison := .rightStandard} .tac, by decide +revert⟩

def thigh (f : Frame) :=
  tat f && f.right == "sakTi" &&
    (["uttara","mfga","pUrva"].contains f.left || f.comparison == .leftStandard)

def thighSpec (q : Query) :=
  Tat q.f ∧ q.f.right = "sakTi" ∧
    ((q.f.left = "uttara" ∨ q.f.left = "mfga" ∨ q.f.left = "pUrva") ∨
      q.f.comparison = .leftStandard) ∧ Ends q .tac

-- coverage: 5.4.98 | exactThigh | Attach ṭac to sakthi after uttara, mṛga, pūrva or a standard of comparison in tatpuruṣa.
-- reading: 5.4.98 | exactThigh | Bālamanoramā reads upamāna as another possible preceding member, with no aprāṇi qualification. | Type, adjacent lexical identities and standard in a comparison. | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.4.98.htm
theorem exactThigh : RuleExact "5.4.98" (run .tac false thigh) thighSpec := by
  constructor
  · intro q
    simp [required, thigh, thighSpec, tat_iff, and_assoc]
  · exact ⟨plus {kind := .tat, left := "Palaka", right := "sakTi", comparison := .leftStandard}
      .tac, by decide⟩
  · exact ⟨plus {kind := .tat, left := "Palaka", right := "sakTi", comparison := .rightStandard}
      .tac, by decide⟩

/-! ## Numerical and half measures

Prācām in 101–102 expresses optionality in the received analysis.
Both ṭac and the unchanged compound are produced. The Tattvabodhinī
at 102 explicitly carries the taddhita-luk exception into 101 as well.
See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.101.htm .
The ardha constructions here use the lexical 'half' of 2.2.2.
-/

def boat (f : Frame) := f.kind == .dvigu && f.right == "nO" && noLuk f

def boatSpec (q : Query) := q.f.kind = .dvigu ∧ q.f.right = "nO" ∧ NoLuk q.f ∧ Ends q .tac

-- coverage: 5.4.99 | exactBoat | Attach ṭac to a nau-final dvigu outside taddhita-luk.
-- reading: 5.4.99 | exactBoat | Kāśikā carries ataddhitaluki and includes all dvigu sources, including a dvigu before another member. | Classification of the current node, final stem and following affix treatment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.99.htm
theorem exactBoat : RuleExact "5.4.99" (run .tac false boat) boatSpec := by
  constructor
  · intro q
    simp [required, boat, boatSpec, noLuk_iff, and_assoc]
  · exact ⟨plus {kind := .dvigu, left := "dvi", right := "nO", numeral := true} .tac,
      by decide⟩
  · exact ⟨plus {kind := .tat, left := "rAjan", right := "nO"} .tac, by decide⟩

def halfBoat (q : Query) :=
  Tat q.f ∧ q.f.left = "arDa" ∧ q.f.right = "nO" ∧ Ends q .tac

-- coverage: 5.4.100 | exactHalfBoat | Attach ṭac to the tatpuruṣa with ardha before nau, independently of dvigu.
-- reading: 5.4.100 | exactHalfBoat | Kāśikā on half a boat, formed by ardhaṃ napuṃsakam. The new precursor extends the previous environment. | Tatpuruṣa analysis and lexical identities including the half measure. | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/चतुर्थः_पादः
theorem exactHalfBoat : RuleExact "5.4.100"
    (run .tac false (tatPair ["arDa"] "nO")) halfBoat := by
  constructor
  · intro q
    simp [required, halfBoat, tatPair, pairTest, tat_iff, and_assoc]
  · exact ⟨plus {kind := .tat, left := "arDa", right := "nO"} .tac, by decide⟩
  · exact ⟨plus {kind := .tat, left := "arDa", right := "go"} .tac, by decide⟩

def measure (f : Frame) :=
  (f.kind == .dvigu || (tat f && f.left == "arDa")) && f.right == "KArI" && noLuk f

def measureSpec (q : Query) :=
  (q.f.kind = .dvigu ∨ (Tat q.f ∧ q.f.left = "arDa")) ∧ q.f.right = "KArI" ∧
    NoLuk q.f ∧ (Ends q .tac ∨ Bare q)

-- coverage: 5.4.101 | exactMeasure | Allow ṭac or its absence with khārī in dvigu or after ardha in tatpuruṣa, excluding taddhita-luk.
-- reading: 5.4.101 | exactMeasure | Kāśikā's two bases and prācām option, with the explicit preceding-rule note of Tattvabodhinī at 5.4.102. | Construction, lexical members and following affix with its treatment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.102.htm
theorem exactMeasure : RuleExact "5.4.101" (run .tac true measure) measureSpec := by
  constructor
  · intro q
    simp [optional, measure, measureSpec, tat_iff, noLuk_iff, and_assoc]
  · exact ⟨minus {kind := .tat, left := "arDa", right := "KArI"}, by decide⟩
  · let f : Frame := {kind := .dvigu, left := "dvi", right := "KArI", numeral := true}
    exact ⟨plus {f with following := some (.taddhita,.luk)} .tac, by decide +revert⟩

def handful (f : Frame) :=
  f.kind == .dvigu && pairTest ["dvi","tri"] ["aYjali"] f && noLuk f

def handfulSpec (q : Query) :=
  q.f.kind = .dvigu ∧ (q.f.left = "dvi" ∨ q.f.left = "tri") ∧
    q.f.right = "aYjali" ∧ NoLuk q.f ∧ (Ends q .tac ∨ Bare q)

-- coverage: 5.4.102 | exactHandful | Permit ṭac or no addition after añjali in a dvi or tri dvigu without taddhita-luk.
-- reading: 5.4.102 | exactHandful | Kāśikā and Bālamanoramā carry dvigu, ataddhitaluki and the prācām option. Ardha drops out. | Lexical pair, compound subtype and following derivation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.102.htm
theorem exactHandful : RuleExact "5.4.102" (run .tac true handful) handfulSpec := by
  constructor
  · intro q
    simp [optional, handful, handfulSpec, pairTest, noLuk_iff, and_assoc]
  · exact ⟨plus {kind := .dvigu, left := "tri", right := "aYjali", numeral := true} .tac,
      by decide⟩
  · exact ⟨plus {kind := .tat, left := "tri", right := "aYjali", numeral := true} .tac,
      by decide⟩

/-! The masculine brahman denotes a brahmin here. The geographic
construction indicates the brahmin's relation to the territory where he
lives. Merely mentioning a territory is insufficient. -/

def localPriest (f : Frame) :=
  tat f && f.right == "brahman" && f.brahmin && f.territory && f.residence

def localPriestSpec (q : Query) :=
  Tat q.f ∧ q.f.right = "brahman" ∧ q.f.brahmin = true ∧ q.f.territory = true ∧
    q.f.residence = true ∧ Ends q .tac

-- coverage: 5.4.104 | exactLocalPriest | Attach ṭac to brahman in a tatpuruṣa designating the brahmin by his region.
-- reading: 5.4.104 | exactLocalPriest | Kāśikā's janapade bhavaḥ, with a territory name as first member and regional attribution conveyed by the compound. | Type, masculine brahman in the brahmin sense, janapada classification and locative relation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.104.htm
theorem exactLocalPriest : RuleExact "5.4.104" (run .tac false localPriest)
    localPriestSpec := by
  constructor
  · intro q
    simp [required, localPriest, localPriestSpec, tat_iff, and_assoc]
  · let f : Frame := {kind := .tat, left := "avanti", right := "brahman", brahmin := true}
    exact ⟨plus {f with territory := true, residence := true} .tac, by decide +revert⟩
  · exact ⟨plus {kind := .tat, left := "deva", right := "brahman", brahmin := true} .tac,
      by decide⟩

def priest (f : Frame) := tatPair ["ku","mahat"] "brahman" f && f.brahmin

def priestSpec (q : Query) :=
  Tat q.f ∧ (q.f.left = "ku" ∨ q.f.left = "mahat") ∧ q.f.right = "brahman" ∧
    q.f.brahmin = true ∧ (Ends q .tac ∨ Bare q)

-- coverage: 5.4.105 | exactPriest | Allow both ṭac and the unchanged tatpuruṣa for ku or mahat before brahman denoting a brahmin.
-- reading: 5.4.105 | exactPriest | Kāśikā explicitly restricts brahman to its brāhmaṇa synonym sense. There is no further geographic requirement. | Construction, lexical pair and denotation of brahman. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.105.htm
theorem exactPriest : RuleExact "5.4.105" (run .tac true priest) priestSpec := by
  constructor
  · intro q
    simp [optional, priest, priestSpec, tatPair, pairTest, tat_iff, and_assoc]
  · exact ⟨minus {kind := .tat, left := "ku", right := "brahman", brahmin := true},
      by decide⟩
  · exact ⟨plus {kind := .tat, left := "ku", right := "brahman"} .tac, by decide⟩

/-! ## Phonological endings and the change of compound scope

One SLP1 character represents one segment, including C and J for the
aspirated palatals. This permits any stem length. Use its pre-sandhi
final sound, as in tvac before the change of c to k in isolation. -/

def anEnd (f : Frame) := ['a','n'].isSuffixOf f.right.toList
def asEnd (f : Frame) := ['a','s'].isSuffixOf f.right.toList
def LastTwo (f : Frame) (c : Char) : Prop := ∃ xs, xs ++ ['a',c] = f.right.toList

private theorem an_iff (f : Frame) : anEnd f = true ↔ LastTwo f 'n' :=
  List.isSuffixOf_iff_suffix

private theorem as_iff (f : Frame) : asEnd f = true ↔ LastTwo f 's' :=
  List.isSuffixOf_iff_suffix

def hymn (f : Frame) := tat f && f.vedic && f.neuter && (anEnd f || asEnd f)

def hymnSpec (q : Query) :=
  Tat q.f ∧ q.f.vedic = true ∧ q.f.neuter = true ∧
    (LastTwo q.f 'n' ∨ LastTwo q.f 's') ∧ (Ends q .tac ∨ Bare q)

-- coverage: 5.4.103 | exactHymn | Allow ṭac and its absence for every Vedic neuter tatpuruṣa ending in an or as.
-- reading: 5.4.103 | exactHymn | Nyāsa carries prācām as the ground for optionality, as in the two readings of devacchandas. | Vedic register, construction, whole-compound gender and final member phonemes. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.103.htm
theorem exactHymn : RuleExact "5.4.103" (run .tac true hymn) hymnSpec := by
  let f : Frame := {kind := .tat, left := "deva", right := "Candas", neuter := true}
  constructor
  · intro q
    simp [optional, hymn, hymnSpec, tat_iff, an_iff, as_iff, and_assoc]
  · exact ⟨minus {f with vedic := true}, by decide +revert⟩
  · exact ⟨plus f .tac, by decide +revert⟩

def collective (f : Frame) :=
  f.kind == .dvandva && f.aggregate &&
    f.right.toList.getLast?.any (['c','C','j','J','Y','d','z','h'].contains ·)

def PalatalOrSpecial (c : Char) :=
  c = 'c' ∨ c = 'C' ∨ c = 'j' ∨ c = 'J' ∨ c = 'Y' ∨ c = 'd' ∨ c = 'z' ∨ c = 'h'

def collectiveSpec (q : Query) :=
  q.f.kind = .dvandva ∧ q.f.aggregate = true ∧
    (∃ c, (∃ xs, q.f.right.toList = xs ++ [c]) ∧ PalatalOrSpecial c) ∧ Ends q .tac

private theorem last_iff (xs : List Char) :
    xs.getLast?.any (['c','C','j','J','Y','d','z','h'].contains ·) = true ↔
    ∃ c, (∃ ys, xs = ys ++ [c]) ∧ PalatalOrSpecial c := by
  simp only [← List.getLast?_eq_some_iff]
  cases h : xs.getLast? <;> simp [PalatalOrSpecial]

-- coverage: 5.4.106 | exactCollective | Attach ṭac to a collective dvandva ending in any member of the c series, d, ṣ or h.
-- reading: 5.4.106 | exactCollective | Kāśikā ends tatpuruṣa scope here and distinguishes samāhāra from distributive coordination. | Compound kind, aggregate denotation and the pre-sandhi phonemes of the last stem. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.106.htm
theorem exactCollective : RuleExact "5.4.106" (run .tac false collective)
    collectiveSpec := by
  constructor
  · intro q
    simp only [required, collective, collectiveSpec, Bool.and_eq_true, beq_iff_eq, last_iff,
      and_assoc]
  · exact ⟨plus {kind := .dvandva, left := "vAc", right := "tvac", aggregate := true}
      .tac, by decide⟩
  · exact ⟨plus {kind := .dvandva, left := "prAvfz", right := "Sarad"} .tac, by decide⟩

def adverb (f : Frame) := f.kind == .avyayi && anEnd f

def adverbSpec (q : Query) :=
  q.f.kind = .avyayi ∧ LastTwo q.f 'n' ∧ Ends q .tac

-- coverage: 5.4.108 | exactAdverb | Supply ṭac to every an-final avyayībhāva at the basic step.
-- reading: 5.4.108 | exactAdverb | Kāśikā, before the following option concerning the gender of the final member. | Compound designation and arbitrary final stem as a sequence of sounds. | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.4.108.htm
theorem exactAdverb : RuleExact "5.4.108" (run .tac false adverb) adverbSpec := by
  constructor
  · intro q
    simp [required, adverb, adverbSpec, an_iff, and_assoc]
  · exact ⟨plus {kind := .avyayi, left := "upa", right := "rAjan"} .tac, by decide⟩
  · exact ⟨minus {kind := .avyayi, left := "upa", right := "rAjan"}, by decide⟩

def neuterAdverb (f : Frame) := adverb f && f.rightNeuter

def neuterAdverbSpec (q : Query) :=
  q.f.kind = .avyayi ∧ LastTwo q.f 'n' ∧ q.f.rightNeuter = true ∧ (Ends q .tac ∨ Bare q)

-- coverage: 5.4.109 | exactNeuterAdverb | Permit both outcomes of ṭac after an avyayībhāva with a neuter an-final last member.
-- reading: 5.4.109 | exactNeuterAdverb | Kāśikā places the neuter restriction on the uttarapada, retaining the sound condition of 5.4.108. | Last member's gender and sound sequence, and type of the compound. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.109.htm
theorem exactNeuterAdverb : RuleExact "5.4.109"
    (run .tac true neuterAdverb) neuterAdverbSpec := by
  constructor
  · intro q
    simp [optional, neuterAdverb, adverb, neuterAdverbSpec, an_iff, and_assoc]
  · exact ⟨minus {kind := .avyayi, left := "upa", right := "carman", rightNeuter := true},
      by decide⟩
  · exact ⟨minus {kind := .avyayi, left := "upa", right := "rAjan", neuter := true},
      by decide⟩

/-- The composed procedure selects the exception when it applies.
The first disjunct survives even if the option is open. -/
def anAdverbResult (q : Query) :=
  if q.f.rightNeuter then run .tac true neuterAdverb q else run .tac false adverb q

theorem anAdverbResult_iff (q : Query) :
    anAdverbResult q = true ↔ adverbSpec q ∨
      (q.f.kind = .avyayi ∧ LastTwo q.f 'n' ∧ q.f.rightNeuter = true ∧ Bare q) := by
  cases e : q.f.rightNeuter <;>
    simp [anAdverbResult, e, exactAdverb.iff_spec, exactNeuterAdverb.iff_spec,
      adverbSpec, neuterAdverbSpec, and_or_left]

/-- Nadī here is a lexical item. We follow the Vṛtti on the optionality
question, for which Tattvabodhinī also records a different reading. -/
def river (f : Frame) :=
  f.kind == .avyayi && ["nadI","pOrRamAsI","AgrahAyaRI"].contains f.right

def riverSpec (q : Query) :=
  q.f.kind = .avyayi ∧
    (q.f.right = "nadI" ∨ q.f.right = "pOrRamAsI" ∨ q.f.right = "AgrahAyaRI") ∧
    (Ends q .tac ∨ Bare q)

-- coverage: 5.4.110 | exactRiver | Offer the two ṭac alternatives for avyayībhāvas ending in nadī, paurṇamāsī or āgrahāyaṇī.
-- reading: 5.4.110 | exactRiver | Kāśikā retains anyatarasyām and Nyāsa takes nadī lexically. The an and neuter restrictions end. | Avyayībhāva designation and exact lexical key of the final member. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.110.htm
theorem exactRiver : RuleExact "5.4.110" (run .tac true river) riverSpec := by
  constructor
  · intro q
    simp [optional, river, riverSpec, and_assoc]
  · exact ⟨minus {kind := .avyayi, left := "upa", right := "nadI"}, by decide⟩
  · exact ⟨plus {kind := .avyayi, left := "upa", right := "kumArI"} .tac, by decide⟩

/-! ## A replacement in the environment actually supplied by 5.4.91

This is the Kāśikā's analysis of ahna as a replacement for the whole
stem before ṭac. The input now includes a proposed intermediate form,
which must itself pass 5.4.91. A prohibition preserves that form in
its entirety. The ordinary later ṭi deletion is a different step.

TimeBase carries the non-dvandva alternatives of 5.4.87, with the
citation key saNKyAta for saṅkhyāta. Ahan itself is never its own
predecessor here. For 5.4.90 we read uttama as the last listed item,
puṇya. The recorded variant extending it to the penultimate item would
also block saṅkhyāta.
-/

structure Change where
  f : Frame
  before : Result
  after : Result

def ready (c : Change) :=
  run .tac false royal ⟨c.f, c.before⟩ && c.f.right == "ahan" &&
    c.f.left != "ahan" && timeBase c.f

def DayFrame (c : Change) :=
  Tat c.f ∧ c.f.right = "ahan" ∧ c.f.left ≠ "ahan" ∧ TimeBase c.f ∧
    Ends ⟨c.f,c.before⟩ .tac

private theorem ready_iff (c : Change) : ready c = true ↔ DayFrame c := by
  by_cases e : c.f.right = "ahan" <;>
    simp [ready, exactRoyal.iff_spec, royalSpec, DayFrame, time_iff, e, and_assoc,
      and_left_comm, and_comm]

def replaceDay (f : Frame) := attach {f with right := "ahna"} .tac

def change (c : Change) := ready c && c.after == replaceDay c.f

def Changed (c : Change) :=
  DayFrame c ∧ c.after.kind = c.f.kind ∧
    c.after.items.reverse = .suffix .tac :: .member "ahna" :: .member c.f.left ::
      (c.f.earlier.reverse.map Piece.member)

private def changeSample (f : Frame) : Change := ⟨f, attach f .tac, replaceDay f⟩
private def staySample (f : Frame) : Change := ⟨f, attach f .tac, attach f .tac⟩

-- coverage: 5.4.88 | exactDay | Replace final ahan by ahna in the inherited tatpuruṣa contexts, keeping ṭac and all preceding material.
-- reading: 5.4.88 | exactDay | Kāśikā requires actual ṭac of 5.4.91. The initial rule includes puṇya before the two following restrictions and excludes ahan as predecessor. | Earlier term classes, part relation and the entire intermediate morphological form. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.88.htm
theorem exactDay : RuleExact "5.4.88" change Changed := by
  constructor
  · intro c
    rw [change, Bool.and_eq_true, ready_iff, beq_iff_eq]
    exact and_congr_right' (attach_iff ⟨{c.f with right := "ahna"},c.after⟩ .tac)
  · exact ⟨changeSample {kind := .tat, left := "sarva", right := "ahan"}, by decide⟩
  · let f : Frame := {kind := .tat, left := "sarva", right := "ahan"}
    exact ⟨{changeSample f with before := attach f .ac}, by decide +revert⟩

def block (test : Frame → Bool) (c : Change) :=
  ready c && test c.f && c.after == c.before

def Preserved (c : Change) := DayFrame c ∧ Ends ⟨c.f,c.after⟩ .tac

private theorem block_iff (test : Frame → Bool) (c : Change) :
    block test c = true ↔ Preserved c ∧ test c.f = true := by
  simp only [block, Bool.and_eq_true, ready_iff, beq_iff_eq, Preserved, and_assoc]
  apply and_congr_right
  intro h
  have e : c.before = attach c.f .tac :=
    (attach_iff ⟨c.f,c.before⟩ .tac).mpr h.2.2.2.2
  rw [and_comm, ← attach_iff]
  change (c.after = c.before ∧ _) ↔ (c.after = attach c.f .tac ∧ _)
  rw [e]

def collectiveDay (f : Frame) := f.numeral && f.aggregate

def collectiveDaySpec (c : Change) :=
  Preserved c ∧ c.f.numeral = true ∧ c.f.aggregate = true

-- coverage: 5.4.89 | exactCollectiveDay | Keep ahan with ṭac in place of the proposed ahna for the numeral-initial collective tatpuruṣa.
-- reading: 5.4.89 | exactCollectiveDay | Kāśikā limits inhibition to samāhāra and contrasts dvigu in a derivative sense. | The 5.4.88 environment, initial numeral classification and aggregate meaning. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.89.htm
theorem exactCollectiveDay : RuleExact "5.4.89" (block collectiveDay) collectiveDaySpec := by
  let f : Frame := {kind := .dvigu, left := "dvi", right := "ahan", numeral := true}
  constructor
  · intro c
    simp [block_iff, collectiveDay, collectiveDaySpec]
  · exact ⟨staySample {f with aggregate := true}, by decide +revert⟩
  · exact ⟨staySample {f with following := some (.taddhita,.luk)}, by decide +revert⟩

def lastOrOne (f : Frame) := ["puRya","eka"].contains f.left

def lastOrOneSpec (c : Change) :=
  Preserved c ∧ (c.f.left = "puRya" ∨ c.f.left = "eka")

-- coverage: 5.4.90 | exactLastOrOne | Preserve ahan before ṭac after puṇya and eka without requiring collective meaning.
-- reading: 5.4.90 | exactLastOrOne | Kāśikā's primary interpretation of uttama as last, referring to puṇya alone and leaving saṅkhyāta unaffected. | The 5.4.88 environment including numeral status of eka and preceding lexical identity. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.90.htm
theorem exactLastOrOne : RuleExact "5.4.90" (block lastOrOne) lastOrOneSpec := by
  constructor
  · intro c
    simp [block_iff, lastOrOne, lastOrOneSpec]
  · exact ⟨staySample {kind := .tat, left := "eka", right := "ahan", numeral := true},
      by decide⟩
  · exact ⟨staySample {kind := .tat, left := "saNKyAta", right := "ahan"}, by decide⟩

def resolveDay (c : Change) :=
  if collectiveDay c.f || lastOrOne c.f then
    block collectiveDay c || block lastOrOne c
  else change c

theorem dayContrast :
    let f : Frame := {kind := .dvigu, left := "dvi", right := "ahan", numeral := true}
    let g := {f with aggregate := true}
    let h := {f with following := some (.taddhita,.luk)}
    resolveDay (staySample g) = true ∧ resolveDay (changeSample g) = false ∧
    resolveDay (staySample h) = false ∧ resolveDay (changeSample h) = true ∧
    resolveDay (staySample {kind := .tat, left := "puRya", right := "ahan"}) = true ∧
    resolveDay (changeSample {kind := .tat, left := "saNKyAta", right := "ahan"}) = true := by
  decide

end Panini.Certified.CompoundsFinal
