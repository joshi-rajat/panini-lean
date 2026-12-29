import Std

/-!
# Local stem edits, Aṣṭādhyāyī 6.4.140–159

One SLP1 character per sound, with quantity distinguished. For example
`viMSati` is viṃśati, `tf` is tṛ and `izWa` is iṣṭha. Inputs are already
segmented, with affix markers and morphological provenance supplied by
the caller. A bha stem is presupposed throughout unless tested explicitly.
These are operations at particular boundaries, not an ordering of every
rule of the grammar. Unchanged output means no edit in this fragment.
Case formation, accent, initial vṛddhi and later exceptions are outside it.

References are the Kāśikāvṛtti under each numbered rule, with the Nyāsa
and Bālamanoramā on the same pages. Sanskrit Documents uses one page per
rule, starting at the following addresses.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.140.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.141.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.142.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.143.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.144.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.145.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.146.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.147.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.149.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.153.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.154.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.159.htm
-/

namespace Panini.Batch.B158

abbrev Form := List Char

abbrev sl (s : String) : Form := s.toList

def vowel (x : Char) : Bool := (sl "aAiIuUfFxXeEoO").contains x

def consonant (x : Char) : Bool :=
  (sl "kKgGNcCjJYwWqQRtTdDnpPbBmyrlvSzsh").contains x

/-- Keep the part strictly before the rightmost matching sound.
The recursion searches the tail first. -/
def beforeLast? (p : Char → Bool) : Form → Option Form
  | [] => none
  | x :: xs =>
    match beforeLast? p xs with
    | some left => some (x :: left)
    | none => if p x then some [] else none

def cut (p : Char → Bool) (s : Form) : Form := (beforeLast? p s).getD s

theorem no_match (p : Char → Bool) (xs : Form)
    (h : ∀ x ∈ xs, p x = false) : beforeLast? p xs = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih (by intro z hz; exact h z (List.mem_cons_of_mem x hz))
    simp [beforeLast?, ht, h x (by simp)]

theorem rightmost_cut (p : Char → Bool) (left : Form) (x : Char) (rest : Form)
    (hx : p x = true) (hr : ∀ z ∈ rest, p z = false) :
    cut p (left ++ x :: rest) = left := by
  have found : beforeLast? p (left ++ x :: rest) = some left := by
    induction left with
    | nil => simp [beforeLast?, no_match p rest hr, hx]
    | cons c cs ih => simp [beforeLast?, ih]
  simp [cut, found]

/-! ## Two independent boundaries, 6.4.140–141 -/

def rootEdit (bha rootFinal : Bool) (s : Form) : Form :=
  if bha && rootFinal && s.getLast? == some 'A' then s.dropLast else s

-- coverage: 6.4.140 | root_final | Final long ā in a root-final bha, with both conditions independently tested.
theorem root_final (left : Form) :
    rootEdit true true (left ++ ['A']) = left ∧
    rootEdit true false (left ++ ['A']) = left ++ ['A'] ∧
    rootEdit false true (left ++ ['A']) = left ++ ['A'] ∧
    rootEdit true true (left ++ ['a']) = left ++ ['a'] := by
  simp [rootEdit]

/-- Āṅ is the instrumental singular. Only the initial loss is targeted.
The additional Vedic locative example in the Kāśikā is outside this test. -/
def mantraEdit (mantra instrSing : Bool) (s : Form) : Form :=
  if mantra && instrSing && s == sl "Atman" then s.tail else s

-- coverage: 6.4.141 | atman_iff | Initial ā of ātman in the mantra instrumental singular.
theorem atman_iff (m i : Bool) :
    mantraEdit m i (sl "Atman") = sl "tman" ↔ m = true ∧ i = true := by
  cases m <;> cases i <;> decide

/-! ## Ṭi and the exceptional syllable ti

The last vowel and any following consonants form ṭi (1.1.64).
The ḍit test covers simple viṃśati and regular stems in the bha domain.
The commentary's extension to non-bha forms is left aside.
-/

def ditEdit (dit : Bool) (s : Form) : Form :=
  if dit then
    if s = sl "viMSati" then s.dropLast.dropLast else cut vowel s
  else s

-- coverage: 6.4.142 | twenty | Before a ḍit suffix viṃśati loses ti, exceeding regular ṭi deletion.
theorem twenty :
    ditEdit true (sl "viMSati") = sl "viMSa" ∧
    cut vowel (sl "viMSati") = sl "viMSat" ∧
    ditEdit false (sl "viMSati") = sl "viMSati" := by decide

-- coverage: 6.4.143 | dit_tail | Regular bha before ḍit loses the last vowel and its entire nonvocalic tail.
theorem dit_tail (left : Form) (v : Char) (rest : Form)
    (hv : vowel v = true) (hr : ∀ z ∈ rest, vowel z = false)
    (regular : left ++ v :: rest ≠ sl "viMSati") :
    ditEdit true (left ++ v :: rest) = left := by
  simp only [ditEdit, if_true, if_neg regular]
  exact rightmost_cut vowel left v rest hv hr

example : ditEdit true (sl "triMSat") = sl "triMS" := by decide

/-- Selected, disjoint taddhita contexts. `longA` denotes ā-initial
material such as āyana, `other` here excludes those ā-initial contexts. -/
inductive Tad where
  | tac | kha | dha | cha | longA | lunarTime | other
  deriving DecidableEq, Repr

inductive Next where
  | tad (t : Tad) | feminineI | kya | cvi | inflection
  deriving DecidableEq, Repr

def Next.isTad : Next → Bool
  | .tad _ => true
  | _ => false

/-- The input is the final member alone. This lets the same ahan test
apply with an external numeral. The check computes only ṭi loss, before
possible loss of a alone and before the exceptions in 6.4.164ff. -/
def nEdit (f : Next) (s : Form) : Form :=
  if f.isTad && s.getLast? == some 'n' then
    if s = sl "ahan" then
      if f == .tad .tac || f == .tad .kha then cut vowel s else s
    else cut vowel s
  else s

-- coverage: 6.4.144 | regular_n | Ṭi loss in regular n-final stems before a taddhita, prior to later exceptions.
theorem regular_n (left : Form) (v : Char) (rest : Form) (f : Tad)
    (hv : vowel v = true) (hr : ∀ z ∈ rest, vowel z = false)
    (ha : (left ++ v :: rest) ++ ['n'] ≠ sl "ahan") :
    nEdit (.tad f) ((left ++ v :: rest) ++ ['n']) = left ∧
    nEdit .inflection ((left ++ v :: rest) ++ ['n']) = (left ++ v :: rest) ++ ['n'] := by
  have hn : ((left ++ v :: rest) ++ ['n']).getLast? = some 'n' := by
    rw [List.getLast?_eq_head?_reverse, List.reverse_append]
    rfl
  have ht : cut vowel ((left ++ v :: rest) ++ ['n']) = left := by
    rw [List.append_assoc, List.cons_append]
    apply rightmost_cut _ _ _ _ hv
    intro z hz
    simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with h | rfl
    · exact hr z h
    · decide
  simp only [nEdit, Next.isTad, hn, if_neg ha, ht]
  simp

example : nEdit (.tad .other) (sl "agniSarman") = sl "agniSarm" ∧
    nEdit .inflection (sl "Sarman") = sl "Sarman" ∧
    nEdit (.tad .other) (sl "satvat") = sl "satvat" := by decide

-- coverage: 6.4.145 | ahan_limit | The ahan member loses ṭi only before ṭac or kha among the represented affixes.
theorem ahan_limit (f : Next) :
    nEdit f (sl "ahan") = sl "ah" ↔ f = .tad .tac ∨ f = .tad .kha := by
  cases f with
  | tad t => cases t <;> decide
  | _ => decide

/-! ## Final vowel operations, 6.4.146–148

The intermediate o of guṇa is shown before its possible replacement by av.
The stem spelling is the lexical one before any independent initial vṛddhi.
-/

def uEdit (f : Next) (s : Form) : Form :=
  if f.isTad && (s.getLast? == some 'u' || s.getLast? == some 'U') then
    if f == .tad .dha && s != sl "kadrU" then s.dropLast else s.dropLast ++ ['o']
  else s

-- coverage: 6.4.146 | u_grade | Both quantities of final u take guṇa in ordinary taddhita contexts.
theorem u_grade (left : Form) (t : Tad) (h : t ≠ .dha) :
    uEdit (.tad t) (left ++ ['u']) = left ++ ['o'] ∧
    uEdit (.tad t) (left ++ ['U']) = left ++ ['o'] ∧
    uEdit .inflection (left ++ ['u']) = left ++ ['u'] := by
  simp [uEdit, Next.isTad, h]

-- coverage: 6.4.147 | dha_over_grade | Ḍha deletion overrides guṇa of final u or ū, with kadrū excepted.
theorem dha_over_grade (left : Form) (v : Char) (hv : v = 'u' ∨ v = 'U')
    (h : left ++ [v] ≠ sl "kadrU") :
    uEdit (.tad .dha) (left ++ [v]) = left ∧
    uEdit (.tad .dha) (sl "kadrU") = sl "kadro" := by
  constructor
  · rcases hv with rfl | rfl <;> simp at h <;> simp [uEdit, Next.isTad, h]
  · decide

example : uEdit (.tad .dha) (sl "kamaRqalu") = sl "kamaRqal" ∧
    uEdit (.tad .dha) (sl "madrabAhU") = sl "madrabAh" ∧
    uEdit (.tad .other) (sl "kamaRqalu") = sl "kamaRqalo" := by decide

def aiEdit (f : Next) (s : Form) : Form :=
  if (f.isTad || f == .feminineI) && s.getLast?.any (sl "aAiI").contains then
    s.dropLast
  else s

-- coverage: 6.4.148 | ai_loss | Final a, ā, i, ī loss before a taddhita or feminine ī in ordinary bha stems.
theorem ai_loss (left : Form) (v : Char) (hv : (sl "aAiI").contains v = true) (t : Tad) :
    aiEdit (.tad t) (left ++ [v]) = left ∧
    aiEdit .feminineI (left ++ [v]) = left ∧
    aiEdit .inflection (left ++ [v]) = left ++ [v] := by
  simp at hv
  simp [aiEdit, Next.isTad, hv]

/-! ## The two distinct targets in -ya, 6.4.149–152

The y test sees the penultimate sound of the original -ya even when the
final a is also being lost. We first compute the y edit and then take
the a edit where appropriate. The lexical branch implements selected
contexts from the Kāśikā's viṣayaparigaṇana on 6.4.149. It does not
extend the rule to all derivatives. Kya and cvi show just the y edit,
before any independent change of a under 7.4.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.150.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.151.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.152.htm
-/

inductive YSource where
  | lexical | otherTad | patronymic
  deriving DecidableEq, Repr

def lexicalY (s : Form) (f : Next) : Bool :=
  match f with
  | .feminineI => s == sl "matsya"
  | .tad .cha => s == sl "sUrya" || s == sl "agastya"
  | .tad .lunarTime => s == sl "tizya"
  | _ => false

def affixY (y : YSource) (f : Next) : Bool :=
  match f with
  | .feminineI => y != .lexical
  | .tad .longA | .inflection => false
  | .tad _ | .kya | .cvi => y == .patronymic

def yEdit (y : YSource) (f : Next) (s : Form) : Form :=
  match s.reverse with
  | 'a' :: 'y' :: c :: cs =>
    if (y == .lexical && lexicalY s f) || (consonant c && affixY y f) then
      (c :: cs).reverse ++ ['a']
    else s
  | _ => s

def yaEdit (y : YSource) (f : Next) (s : Form) : Form :=
  aiEdit f (yEdit y f s)

-- coverage: 6.4.149 | lexical_cases | Penultimate y with feminine ī for matsya, cha for sūrya and agastya, lunar time for tiṣya.
theorem lexical_cases :
    yaEdit .lexical .feminineI (sl "matsya") = sl "mats" ∧
    yaEdit .lexical (.tad .other) (sl "matsya") = sl "matsy" ∧
    yaEdit .lexical (.tad .cha) (sl "sUrya") = sl "sUr" ∧
    yaEdit .lexical (.tad .cha) (sl "agastya") = sl "agast" ∧
    yaEdit .lexical (.tad .lunarTime) (sl "tizya") = sl "tiz" := by decide

/-- A structural result for any postconsonantal taddhita -ya.
The remainder is the base preceding both deleted segments. -/
-- coverage: 6.4.150 | consonant_ya | Postconsonantal taddhita y and final a both disappear before feminine ī.
theorem consonant_ya (left : Form) (c : Char) (hc : consonant c = true)
    (y : YSource) (hy : y ≠ .lexical) :
    yaEdit y .feminineI (left ++ [c,'y','a']) = left ++ [c] := by
  cases y <;> simp [yaEdit, yEdit, aiEdit, affixY, hc] at hy ⊢

example : yaEdit .otherTad .feminineI (sl "sOmya") = sl "sOm" ∧
    yaEdit .patronymic .feminineI (sl "kArikeya") = sl "kArikey" ∧
    yaEdit .lexical .feminineI (sl "vEdya") = sl "vEdy" := by decide

-- coverage: 6.4.151 | patronymic_boundary | Taddhita y loss distinguishes patronymics, preceding consonants and an ā-initial blocker.
theorem patronymic_boundary (left : Form) (c : Char) (t : Tad) :
    yaEdit .patronymic (.tad t) (left ++ [c,'y','a']) =
      (if consonant c = true ∧ t ≠ .longA then left ++ [c] else left ++ [c,'y']) ∧
    yaEdit .otherTad (.tad t) (left ++ [c,'y','a']) = left ++ [c,'y'] := by
  cases t <;> cases h : consonant c <;>
    simp [yaEdit, yEdit, aiEdit, Next.isTad, affixY, h]

example : yaEdit .patronymic (.tad .other) (sl "gArgya") = sl "gArg" ∧
    yaEdit .patronymic (.tad .longA) (sl "gArgya") = sl "gArgy" ∧
    yaEdit .otherTad (.tad .other) (sl "sANkASya") = sl "sANkASy" ∧
    yaEdit .patronymic (.tad .other) (sl "kArikeya") = sl "kArikey" := by decide

-- coverage: 6.4.152 | kya_cvi | Both kya and cvi trigger patronymic postconsonantal y loss before further vowel operations.
theorem kya_cvi (left : Form) (c : Char) (f : Next) (h : f = .kya ∨ f = .cvi) :
    yEdit .patronymic f (left ++ [c,'y','a']) =
      (if consonant c then left ++ [c,'a'] else left ++ [c,'y','a']) ∧
    yEdit .otherTad f (left ++ [c,'y','a']) = left ++ [c,'y','a'] ∧
    yEdit .lexical f (left ++ [c,'y','a']) = left ++ [c,'y','a'] := by
  rcases h with rfl | rfl <;> cases hc : consonant c <;>
    simp [yEdit, affixY, lexicalY, hc]

example (f : Next) (h : f = .kya ∨ f = .cvi) :
    yEdit .patronymic f (sl "vAtsya") = sl "vAtsa" ∧
    yEdit .otherTad f (sl "sANkASya") = sl "sANkASya" ∧
    yEdit .patronymic f (sl "kArikeya") = sl "kArikeya" := by
  rcases h with rfl | rfl <;> decide

/-! ## 6.4.153

An earlier kuk augment is distinct from the following cha. Option.none
records loss of that whole suffix while the k stays on the stem. We
work at the morpheme boundary, before any feminine ending, and use
eight examples in the Kāśikā, omitting the special shortening of kruñcā.
-/

inductive Inner where
  | cha | other (material : Form)
  deriving DecidableEq, Repr

def bilvaGroup : List Form :=
  ["bilva", "veRu", "vetra", "vetasa", "tfRa", "ikzu", "kAzWa", "kapota"].map sl

def chaEdit (s : Form) (kuk : Bool) (inner : Inner) (f : Next) : Form × Option Inner :=
  let base := if kuk then s ++ ['k'] else s
  if kuk && bilvaGroup.contains s && inner == .cha && f.isTad then
    (base, none)
  else (base, some inner)

-- coverage: 6.4.153 | keep_kuk | Whole cha elision retains the k augment for eight bilvakādi bases before a taddhita.
theorem keep_kuk (s : Form) (h : bilvaGroup.contains s = true) (t : Tad) :
    chaEdit s true .cha (.tad t) = (s ++ ['k'], none) ∧
    chaEdit s false .cha (.tad t) = (s, some .cha) ∧
    chaEdit s true .cha .inflection = (s ++ ['k'], some .cha) := by
  simp at h
  simp [chaEdit, h, Next.isTad]

example : chaEdit (sl "bilva") true .cha (.tad .other) = (sl "bilvak", none) ∧
    chaEdit (sl "veRu") true (.other (sl "Iya")) (.tad .other) =
      (sl "veRuk", some (.other (sl "Iya"))) := by decide

/-! ## 6.4.154–159, a shared operation on both sides of a boundary

The suffix is selected upstream. We compute a pair of pieces, then join
them for the uninflected stem. For the Vedic agent examples, the base
preceding tṛ is supplied in its graded spelling. No root guṇa is inferred
from the deletion. We treat the examples of iman in the Kāśikā as a
positive sample only. Further alternatives outside this batch are omitted.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.155.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.156.htm
* https://vedicreader.com/v/s/6.4.157
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.158.htm
-/

inductive Degree where
  | istha | iman | iyas
  deriving DecidableEq, Repr

def Degree.sounds : Degree → Form
  | .istha => sl "izWa"
  | .iman => sl "iman"
  | .iyas => sl "Iyas"

def glideBases : List Form :=
  ["sTUla", "dUra", "yuvan", "hrasva", "kzipra", "kzudra"].map sl

def glide (x : Char) : Bool := (sl "yrlv").contains x

/-- Only vowel grades occurring in the six glide bases. -/
def gradeFirst : Form → Form
  | [] => []
  | 'u' :: xs | 'U' :: xs => 'o' :: xs
  | 'i' :: xs => 'e' :: xs
  | c :: xs => if vowel c then c :: xs else c :: gradeFirst xs

def glideEdit (s : Form) : Form :=
  (gradeFirst (cut glide s).reverse).reverse

/-- Effective substitutes. The pronunciation vowels in the citation
forms baṃhi, varṣi, drāghi and vṛnda are not kept before these suffixes.
See the Bālamanoramā under 6.4.157 and the Kāśikā's actual forms. -/
def replacements : List (Form × Form) :=
  [("priya", "pra"), ("sTira", "sTa"), ("sPira", "sPa"), ("uru", "var"),
   ("bahula", "baMh"), ("guru", "gar"), ("vfdDa", "varz"), ("tfpra", "trap"),
   ("dIrGa", "drAG"), ("vfndAraka", "vfnd")].map fun p => (sl p.1, sl p.2)

/-- Morphophonological edits before external permission checks.
`agent` means tṛ is the agent suffix. The spelling must also match.
For bahu we follow the Kāśikā on 6.4.159, retaining the i of iṣṭha
and inserting only y. This takes precedence over initial vowel loss. -/
def degreePlan (s : Form) (agent : Bool) (d : Degree) : Form × Form :=
  if agent && s.reverse.take 2 == ['f', 't'] then (s.dropLast.dropLast, d.sounds)
  else if s = sl "bahu" then
    (sl "BU", if d = .istha then 'y' :: d.sounds else d.sounds.tail)
  else if s ∈ glideBases then (glideEdit s, d.sounds)
  else ((replacements.lookup s).getD (cut vowel s), d.sounds)

/-- Only two sandhi cases needed by the examples, o → av in 6.1.78
and a + i/ī → e in 6.1.87.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm
-/
def joinPieces (parts : Form × Form) : Form :=
  let (s,t) := parts
  if t.head? == some 'i' || t.head? == some 'I' then
    if s.getLast? == some 'a' then s.dropLast ++ 'e' :: t.tail
    else if s.getLast? == some 'o' then s.dropLast ++ ['a','v'] ++ t
    else s ++ t
  else s ++ t

def imanExamples : List Form :=
  ["pawu", "laGu", "hrasva", "kzipra", "kzudra", "priya",
   "uru", "guru", "bahula", "dIrGa", "bahu"].map sl

/-- For iman, none means outside the illustrated sample. For the other
two suffixes their licensing, including register, is presupposed. -/
def formStem (s : Form) (agent : Bool) (d : Degree) : Option Form :=
  if d = .iman ∧ (agent = true ∨ s ∉ imanExamples) then none
  else some (joinPieces (degreePlan s agent d))

-- coverage: 6.4.154 | whole_agent | Agent tṛ loses both sounds before iṣṭha or īyas, whereas ordinary ṭi loss would retain t.
theorem whole_agent (left : Form) (d : Degree) (h : d ≠ .iman) :
    degreePlan (left ++ ['t','f']) true d = (left, d.sounds) ∧
    cut vowel (left ++ ['t','f']) = left ++ ['t'] ∧
    formStem (left ++ ['t','f']) true d = some (joinPieces (left, d.sounds)) := by
  have ht := rightmost_cut vowel (left ++ ['t']) 'f' [] (by decide) (by simp)
  simp at ht
  simp [formStem, h, degreePlan, ht]

example : formStem (sl "kartf") true .istha = some (sl "karizWa") ∧
    formStem (sl "kartf") true .iman = none := by decide

-- coverage: 6.4.155 | ordinary_degree | Ṭi removal for a regular bha stem before the three already selected suffixes.
theorem ordinary_degree (s : Form) (d : Degree) (left : Form) (v : Char) (rest : Form)
    (hs : s = left ++ v :: rest) (hv : vowel v = true)
    (hr : ∀ z ∈ rest, vowel z = false) (hb : s ≠ sl "bahu")
    (hg : s ∉ glideBases) (hl : replacements.lookup s = none) :
    degreePlan s false d = (left, d.sounds) := by
  have ht : cut vowel s = left := hs.symm ▸ rightmost_cut vowel left v rest hv hr
  simp at hb
  simp [degreePlan, hb, hg, hl, ht]

example : formStem (sl "pawu") false .istha = some (sl "pawizWa") ∧
    formStem (sl "pawu") false .iman = some (sl "pawiman") ∧
    formStem (sl "pawu") false .iyas = some (sl "pawIyas") := by decide

-- coverage: 6.4.156 | glide_forms | Cut from the last glide, grade the preceding vowel and join iṣṭha for all six bases.
theorem glide_forms :
    glideBases.map (fun s => formStem s false .istha) =
      ["sTavizWa", "davizWa", "yavizWa", "hrasizWa", "kzepizWa", "kzodizWa"].map
        (fun s => some (sl s)) ∧
    formStem (sl "kzipra") false .iman = some (sl "kzepiman") ∧
    formStem (sl "yuvan") false .iyas = some (sl "yavIyas") := by decide

-- coverage: 6.4.157 | substituted_forms | Ten ordered stem substitutions override ṭi loss before iṣṭha followed by local sandhi.
theorem substituted_forms :
    ["priya", "sTira", "sPira", "uru", "bahula", "guru", "vfdDa", "tfpra",
     "dIrGa", "vfndAraka"].map (fun s => formStem (sl s) false .istha) =
    ["prezWa", "sTezWa", "sPezWa", "varizWa", "baMhizWa", "garizWa",
     "varzizWa", "trapizWa", "drAGizWa", "vfndizWa"].map (fun s => some (sl s)) ∧
    formStem (sl "priya") false .iman = some (sl "preman") ∧
    formStem (sl "guru") false .iyas = some (sl "garIyas") := by decide

-- coverage: 6.4.158 | bahu_double_edit | Replacement of bahu by bhū with loss of the first segment of iman and īyas.
theorem bahu_double_edit :
    degreePlan (sl "bahu") false .iman = (sl "BU", sl "man") ∧
    degreePlan (sl "bahu") false .iyas = (sl "BU", sl "yas") ∧
    formStem (sl "bahu") false .iman = some (sl "BUman") ∧
    formStem (sl "bahu") false .iyas = some (sl "BUyas") := by decide

-- coverage: 6.4.159 | bahu_augment | Before iṣṭha the bhū substitution persists, with y prefixed to the intact suffix.
theorem bahu_augment :
    degreePlan (sl "bahu") false .istha = (sl "BU", 'y' :: Degree.istha.sounds) ∧
    formStem (sl "bahu") false .istha = some (sl "BUyizWa") ∧
    formStem (sl "bahu") false .istha ≠ some (sl "BUzWa") := by decide

end Panini.Batch.B158

