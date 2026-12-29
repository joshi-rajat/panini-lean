import Panini.Table

/-!
# Aṣṭādhyāyī 7.4.44–63

The primary text follows the pinned ashtadhyayi-com/data sūtra list.
The local readings, examples and contrasts follow the Kāśikāvṛtti and
the Nyāsa at Sanskrit Documents. Each section links to the relevant
entries. The corresponding numbered entries are at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.44.htm
through https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.63.htm .

These are local operations on already analysed input. The caller provides
lexical identity, morphological boundaries, register, affix properties and
the location of a reduplicate. Suffix strings are given after it removal
and any relevant iṭ. No inference of the eligibility of a derivation,
accent, or general sandhi is attempted. Up to 7.4.58 a list of SLP1
characters stores one sound per element (A, I, f, B, D, S, z, Y stand
for ā, ī, ṛ, bh, dh, ś, ṣ, ñ). In the last section the consonants are
Panini.Sound so śar and khay can be read from the shared Śivasūtra table.
-/

namespace Panini.Batch.B179

abbrev Form := List Char

/-! ## Vedic alternatives and exceptions

For the distinction between the two roots hā see also the Kāśikā on
https://sanskritvidya.com/panini/7/4/43 . For 7.4.45 we take the i
substitution analysis of the listed forms from dhā. The alternative
analysis with iṭ and loss of ā is outside this model.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.45.htm
-/

inductive Register | ordinary | vedic
  deriving DecidableEq

inductive HaRoot | jahati | jihite
  deriving DecidableEq

def haKtva (reg : Register) (root : HaRoot) : List Form :=
  let vowels := match root, reg with
    | .jahati, .vedic => ['i', 'A']
    | .jahati, .ordinary => ['i']
    | .jihite, _ => ['A']
  vowels.map fun v => ['h', v, 't', 'v', 'A']

-- coverage: 7.4.44 | haKtvaOptions | Both hitvā and hātvā for Vedic jahāti before ktvā, with a homonym control
theorem haKtvaOptions (reg : Register) (r : HaRoot) :
    (haKtva reg r = ["hitvA".toList, "hAtvA".toList] ↔
      r = .jahati ∧ reg = .vedic) ∧
    ("hitvA".toList ∈ haKtva reg r ↔ r = .jahati) ∧
    ("hAtvA".toList ∈ haKtva reg r ↔ r = .jihite ∨ reg = .vedic) := by
  cases reg <;> cases r <;> decide

inductive DhaEnding | kta | lotMiddle2sg | benedictiveMiddle1sg
  deriving DecidableEq

def DhaEnding.tailForm : DhaEnding → Form
  | .kta => ['t', 'a']
  | .lotMiddle2sg => ['z', 'v', 'a']
  | .benedictiveMiddle1sg => ['z', 'I', 'y', 'a']

/-- Only the exceptional Vedic layer. None leaves the ordinary derivation open. -/
def dhaNipata (reg : Register) (left : String) (aff : DhaEnding) : Option Form :=
  let allowed := match aff with
    | .kta => ["su", "vasu", "nema"].contains left
    | _ => left.isEmpty
  if reg = .vedic ∧ allowed = true then
    some (left.toList ++ ['D', 'i'] ++ aff.tailForm)
  else none

-- coverage: 7.4.45 | dhaKtaScope | Vedic dhā with kta, exact domain of the three exceptional left members and shared dhi
theorem dhaKtaScope (reg : Register) (left : String) :
    dhaNipata reg left .kta = some (left.toList ++ ['D', 'i', 't', 'a']) ↔
      reg = .vedic ∧ (left = "su" ∨ left = "vasu" ∨ left = "nema") := by
  simp [dhaNipata, DhaEnding.tailForm]
  by_cases hs : left = "su" <;> by_cases hv : left = "vasu" <;> simp_all

theorem dhaFiniteExceptions :
    dhaNipata .vedic "" .lotMiddle2sg = some "Dizva".toList ∧
    dhaNipata .vedic "" .benedictiveMiddle1sg = some "DizIya".toList ∧
    dhaNipata .ordinary "" .lotMiddle2sg = none ∧
    dhaNipata .vedic "pra" .kta = none := by decide

/-! ## 7.4.46–47, dā and a t-initial kit affix

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.46.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.47.htm

The output is the substitute alone, using the literal dad of the sūtra
before further consonant rules. The commentaries discuss other analyses
of its final stop. The domain is the regular environment, excluding the
separately listed forms such as pradatta in the sense of ādikarman.
The change of a preceding vowel in forms like nītta is a separate step.
-/

inductive DaLexeme | ghuDa | ghuDha | dap | daip
  deriving DecidableEq

def vowelFinal (left : Form) : Bool :=
  match left.getLast? with
  | none => false
  | some v => "aAiIuUfFxXeEoO".toList.contains v

def daSubst (r : DaLexeme) (left : Form) (upasarga kit : Bool)
    (suff : Form) : Option Form :=
  if r = .ghuDa ∧ kit = true ∧ suff.head? = some 't' then
    if upasarga = true ∧ vowelFinal left = true then some ['t']
    else some ['d', 'a', 'd']
  else none

-- coverage: 7.4.46 | dadExactly | Literal dad for ghu dā before t-initial kit outside the vowel-final preverb case
theorem dadExactly (r : DaLexeme) (left : Form) (upasarga kit : Bool) (suff : Form) :
    daSubst r left upasarga kit suff = some ['d', 'a', 'd'] ↔
      (r = .ghuDa ∧ kit = true ∧ suff.head? = some 't') ∧
      ¬ (upasarga = true ∧ vowelFinal left = true) := by
  unfold daSubst
  split <;> rename_i h
  · split <;> simp_all
  · simp [h]

-- coverage: 7.4.47 | tExactly | Vowel-final upasarga selects t over dad for regular ghu dā in the same suffix environment
theorem tExactly (r : DaLexeme) (left : Form) (upasarga kit : Bool) (suff : Form) :
    daSubst r left upasarga kit suff = some ['t'] ↔
      (r = .ghuDa ∧ kit = true ∧ suff.head? = some 't') ∧
      (upasarga = true ∧ vowelFinal left = true) := by
  unfold daSubst
  split <;> rename_i h
  · split <;> simp_all
  · simp [h]

theorem daContrasts :
    daSubst .ghuDa "pra".toList true true ['t', 'a'] = some ['t'] ∧
    daSubst .ghuDa "nir".toList true true ['t', 'a'] = some ['d', 'a', 'd'] ∧
    daSubst .ghuDa "daDi".toList false true ['t', 'a'] = some ['d', 'a', 'd'] ∧
    daSubst .daip "ava".toList true true ['t', 'a'] = none ∧
    daSubst .dap [] false true ['t', 'a'] = none ∧
    daSubst .ghuDa [] false false ['t', 'a'] = none := by decide

/-! ## 7.4.48–53, a common final-segment operation

The input to these operations is a stem with its lexical identity and a
following affix. A regular stem excludes the special lexical classes.
The output includes the affix, before later voicing (e.g. at + bhis).
The water noun is restricted to ap, excluding Vedic extensions.
For 7.4.51 the Nyāsa questions the availability of r-endings with as.
We compute a conditional rule without asserting that such forms occur.
For 7.4.52 only the single-vowel personal ending e is modelled.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.48.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.49.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.50.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.51.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.52.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.53.htm
-/

def onLast (f : Char → Form) (w : Form) : Form :=
  match w.reverse with
  | [] => []
  | c :: cs => cs.reverse ++ f c

theorem onLast_snoc (f : Char → Form) (w : Form) (c : Char) :
    onLast f (w ++ [c]) = w ++ f c := by simp [onLast]

inductive TasAs | tas (prev : Form) | asFull | asWeak
  deriving DecidableEq

def TasAs.beforeS : TasAs → Form
  | .tas prev => prev ++ ['t', 'A']
  | .asFull => ['a']
  | .asWeak => []

inductive LongI | didhi | vevi
  deriving DecidableEq

def LongI.beforeI : LongI → Form
  | .didhi => ['d', 'I', 'D']
  | .vevi => ['v', 'e', 'v']

inductive Base
  | ordinary (w : Form)
  | water
  | specialS (b : TasAs)
  | specialI (b : LongI)

def Base.spelling : Base → Form
  | .ordinary w => w
  | .water => ['a', 'p']
  | .specialS b => b.beforeS ++ ['s']
  | .specialI b => b.beforeI ++ ['I']

def finalValue (ardha : Bool) (suff : Form) : Base → Char → Form
  | .ordinary _, x =>
      if x = 's' ∧ ardha = true ∧ suff.head? = some 's' then ['t'] else [x]
  | .water, x => if suff.head? = some 'B' then ['t'] else [x]
  | .specialS _, x => match suff with
      | 's' :: _ | 'r' :: _ => []
      | ['e'] => ['h']
      | _ => [x]
  | .specialI _, x => match suff with
      | 'y' :: _ | 'i' :: _ | 'I' :: _ => []
      | _ => [x]

def joinAt (b : Base) (ardha : Bool) (suff : Form) : Form :=
  onLast (finalValue ardha suff b) b.spelling ++ suff

-- coverage: 7.4.48 | waterBeforeBh | Final p of ap becomes t only before bh-initial endings in this noun model
theorem waterBeforeBh (suff : Form) (a : Bool) :
    joinAt .water a suff =
      (if suff.head? = some 'B' then ['a', 't'] else ['a', 'p']) ++ suff := by
  change onLast _ (['a'] ++ ['p']) ++ suff = _
  rw [onLast_snoc]
  simp only [finalValue]
  split <;> rfl

-- coverage: 7.4.49 | regularSFinal | Change final s to t in regular stems before s-initial ārdhadhātuka
theorem regularSFinal (w suff : Form) (x : Char) (a : Bool) :
    joinAt (.ordinary (w ++ [x])) a suff =
      (w ++ (if x = 's' ∧ a = true ∧ suff.head? = some 's' then ['t'] else [x])) ++ suff := by
  simp only [joinAt, Base.spelling, onLast_snoc, finalValue]

-- coverage: 7.4.50 | tasAsBeforeS | Delete the final s of tās or as before s independently of ārdhadhātuka status
theorem tasAsBeforeS (b : TasAs) (a : Bool) (tail : Form) :
    joinAt (.specialS b) a ('s' :: tail) = b.beforeS ++ ('s' :: tail) := by
  simp [joinAt, Base.spelling, onLast_snoc, finalValue]

-- coverage: 7.4.51 | tasAsBeforeR | Conditional extension of the same deletion to an r-initial affix
theorem tasAsBeforeR (b : TasAs) (a : Bool) (tail : Form) :
    joinAt (.specialS b) a ('r' :: tail) = b.beforeS ++ ('r' :: tail) := by
  simp [joinAt, Base.spelling, onLast_snoc, finalValue]

-- coverage: 7.4.52 | tasAsBeforeE | The personal ending e triggers h substitution in place of the final s
theorem tasAsBeforeE (b : TasAs) (a : Bool) :
    joinAt (.specialS b) a ['e'] = b.beforeS ++ ['h', 'e'] := by
  simp [joinAt, Base.spelling, onLast_snoc, finalValue]

-- coverage: 7.4.53 | longILoss | Final ī of dīdhī and vevī drops before an audible initial y, i or ī
theorem longILoss (b : LongI) (a : Bool) (tail : Form) :
    ∀ c ∈ ['y', 'i', 'I'], joinAt (.specialI b) a (c :: tail) =
      b.beforeI ++ (c :: tail) := by
  simp [joinAt, Base.spelling, onLast_snoc, finalValue]

theorem junctionContrasts :
    joinAt .water false "Bis".toList = "atBis".toList ∧
    joinAt .water false "su".toList = "apsu".toList ∧
    joinAt (.ordinary "vas".toList) true "syati".toList = "vatsyati".toList ∧
    joinAt (.ordinary "vas".toList) false "se".toList = "vasse".toList ∧
    joinAt (.specialS .asFull) false "si".toList = "asi".toList ∧
    joinAt (.specialS (.tas "kar".toList)) false "rO".toList = "kartArO".toList ∧
    joinAt (.specialS (.tas "kar".toList)) false ['e'] = "kartAhe".toList ∧
    joinAt (.specialI .didhi) true "ana".toList = "dIDIana".toList ∧
    joinAt (.specialI .vevi) true "itA".toList = "vevitA".toList := by decide

/-! ## 7.4.54–58, changes before san and the fate of the copy

These are the single-nucleus inputs at the point of substitution.
jñap is taken after loss of ṇi, and replacement of ṛ includes the
following r described by the Nyāsa. We leave the rest of the stem
intact, including the nasal in dambh. Further consonant changes, the
iṭ decision and the choice of a pada are outside this operation.
Copy and stem are separate fields, since the position of the copy in a
vowel-initial root need not be word-initial. An unchanged result means
only that this group of rules has performed no substitution.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.54.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.55.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.56.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.57.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.58.htm
-/

inductive SanRoot
  | mi | ma | da | dha | rabh | labh | shak | pat | pad
  | ap | jnap | rdh | dambh | muc | gam
  deriving DecidableEq

structure Nucleus where
  left : Form
  v : Char
  right : Form

/-- The dā and dhā entries here are the two representative ghu roots. -/
def SanRoot.core : SanRoot → Nucleus
  | .mi    => ⟨['m'], 'I', []⟩
  | .ma    => ⟨['m'], 'A', []⟩
  | .da    => ⟨['d'], 'A', []⟩
  | .dha   => ⟨['D'], 'A', []⟩
  | .rabh  => ⟨['r'], 'a', ['B']⟩
  | .labh  => ⟨['l'], 'a', ['B']⟩
  | .shak  => ⟨['S'], 'a', ['k']⟩
  | .pat   => ⟨['p'], 'a', ['t']⟩
  | .pad   => ⟨['p'], 'a', ['d']⟩
  | .ap    => ⟨[], 'A', ['p']⟩
  | .jnap  => ⟨['j', 'Y'], 'a', ['p']⟩
  | .rdh   => ⟨[], 'f', ['D']⟩
  | .dambh => ⟨['d'], 'a', ['m', 'B']⟩
  | .muc   => ⟨['m'], 'u', ['c']⟩
  | .gam   => ⟨['g'], 'a', ['m']⟩

def SanRoot.original (r : SanRoot) : Form :=
  r.core.left ++ [r.core.v] ++ r.core.right

def SanRoot.replace (r : SanRoot) (v : Form) : Form :=
  r.core.left ++ v ++ (if r.core.v = 'f' then ['r'] else []) ++ r.core.right

/-- A missing replacement is a retained branch, so it can coexist with
the guṇa branch for intransitive muc. -/
def replacements (transitive : Bool) : SanRoot → List (Option Form)
  | .mi | .ma | .da | .dha | .rabh | .labh | .shak | .pat | .pad =>
    [some ['i', 's']]
  | .ap | .jnap | .rdh => [some ['I']]
  | .dambh => [some ['i'], some ['I']]
  | .muc => if transitive then [none] else [some ['o'], none]
  | .gam => [none]

structure SanStage where
  copy : Form
  stem : Form
  deriving DecidableEq

def applyReplacement (r : SanRoot) (copy : Form) : Option Form → SanStage
  | none => ⟨copy, r.original⟩
  | some v => ⟨[], r.replace v⟩

def sanStages (r : SanRoot) (transitive actualSan : Bool) (suff copy : Form) :
    List SanStage :=
  let options := if actualSan = true ∧ suff.head? = some 's' then
      replacements transitive r
    else [none]
  options.map (applyReplacement r copy)

theorem sanBlocked (r : SanRoot) (t actual : Bool) (suff copy : Form)
    (h : ¬ (actual = true ∧ suff.head? = some 's')) :
    sanStages r t actual suff copy = [⟨copy, r.original⟩] := by
  simp [sanStages, h, applyReplacement]

-- coverage: 7.4.54 | sanIs | Substitute is at the nucleus of nine representative roots before s-initial san
theorem sanIs (t : Bool) (tail copy : Form) :
    ∀ r ∈ [SanRoot.mi, .ma, .da, .dha, .rabh, .labh, .shak, .pat, .pad],
      sanStages r t true ('s' :: tail) copy =
        [⟨[], r.core.left ++ ['i', 's'] ++ r.core.right⟩] := by
  simp [sanStages, replacements, applyReplacement, SanRoot.replace, SanRoot.core]

/-- An is ending in the changed open syllable of dā then feeds 7.4.49. -/
theorem daSanFeedsS (copy tail : Form) :
    (sanStages .da true true ('s' :: tail) copy).map
      (fun x => joinAt (.ordinary x.stem) true ('s' :: tail)) =
      [['d', 'i', 't', 's'] ++ tail] := by rfl

-- coverage: 7.4.55 | longIBeforeSan | āp, jñap after ṇi loss, and ṛdh with r retained, before bare san
theorem longIBeforeSan (t : Bool) (tail copy : Form) :
    sanStages .ap t true ('s' :: tail) copy = [⟨[], ['I', 'p']⟩] ∧
    sanStages .jnap t true ('s' :: tail) copy = [⟨[], ['j', 'Y', 'I', 'p']⟩] ∧
    sanStages .rdh t true ('s' :: tail) copy = [⟨[], ['I', 'r', 'D']⟩] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 7.4.56 | dambhBoth | Short and long i alternatives in dambh with the original consonantal frame
theorem dambhBoth (t : Bool) (tail copy : Form) :
    sanStages .dambh t true ('s' :: tail) copy =
      [⟨[], ['d', 'i', 'm', 'B']⟩, ⟨[], ['d', 'I', 'm', 'B']⟩] ∧
    sanStages .dambh t true ('i' :: tail) copy =
      [⟨copy, ['d', 'a', 'm', 'B']⟩] := by
  exact ⟨rfl, rfl⟩

-- coverage: 7.4.57 | mucBranches | Only intransitive muc can take guṇa and lose its copy before bare san
theorem mucBranches (tail copy : Form) :
    sanStages .muc false true ('s' :: tail) copy =
      [⟨[], ['m', 'o', 'c']⟩, ⟨copy, ['m', 'u', 'c']⟩] ∧
    sanStages .muc true true ('s' :: tail) copy =
      [⟨copy, ['m', 'u', 'c']⟩] := by
  exact ⟨rfl, rfl⟩

-- coverage: 7.4.58 | wholeCopyExactly | On every modelled branch the whole nonempty copy disappears exactly when the stem changed
theorem wholeCopyExactly (r : SanRoot) (t actual : Bool) (suff copy : Form)
    (hne : copy ≠ []) :
    ∀ st ∈ sanStages r t actual suff copy, st.copy = [] ↔ st.stem ≠ r.original := by
  by_cases h : actual = true ∧ suff.head? = some 's'
  · cases r <;> cases t <;>
      simp [sanStages, h, replacements, applyReplacement, SanRoot.original,
        SanRoot.replace, SanRoot.core, hne]
  · rw [sanBlocked r t actual suff copy h]
    simp [hne]

theorem preserveCopyOutsideSan (r : SanRoot) (t : Bool) (tail copy : Form) :
    sanStages r t false ('s' :: tail) copy = [⟨copy, r.original⟩] ∧
    sanStages r t true ('i' :: tail) copy = [⟨copy, r.original⟩] := by
  exact ⟨rfl, rfl⟩

/-! ## 7.4.59–63, reduplicative syllable

The input is one already isolated abhyāsa with a single vowel.
The onset and coda fields are assumed to contain consonants. We work
in ordinary verbal reduplication, excluding the special ac formations
discussed under 7.4.59 and the vārttika extending śar to khar in
7.4.61. The śar + khay pair, if present, is at the left edge.
This stage precedes further changes such as deaspiration, the guṇa
of the intensive, or other root-specific exceptions after 7.4.63.
In particular, h is represented at the intermediate jh stage.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.48.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.59.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.60.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.61.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.62.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.63.htm
https://avg-sanskrit.org/sutras/8-4-54.html
-/

inductive Vowel | a | aa | i | ii | u | uu | vocalicR | longR | vocalicL | e | ai | o | au
  deriving DecidableEq

def short : Vowel → Vowel
  | .aa => .a
  | .ii | .e | .ai => .i
  | .uu | .o | .au => .u
  | .longR => .vocalicR
  | v => v

structure Copy where
  onset : List Sound
  v : Vowel
  coda : List Sound
  deriving DecidableEq

theorem decodedClasses :
    decode .«ś» 13 = [.«ś», .«ṣ», .s] ∧
    decode .kh 12 = [.kh, .ph, .ch, .«ṭh», .th, .c, .«ṭ», .t, .k, .p] := by decide

def keep : List Sound → List Sound
  | [] => []
  | [x] => [x]
  | first :: second :: _ =>
    if first ∈ decode .«ś» 13 ∧ second ∈ decode .kh 12 then [second] else [first]

def palatal : Sound → Sound
  | .k => .c
  | .kh => .ch
  | .g => .j
  | .gh | .h => .jh
  | .«ṅ» => .«ñ»
  | phoneme => phoneme

inductive KuRoot | kavati | kauti | kuvati | other
  deriving DecidableEq

def onsetChange (r : KuRoot) (yang : Bool) (phoneme : Sound) : Sound :=
  if r = .kavati ∧ yang = true then phoneme else palatal phoneme

def reduceCopy (r : KuRoot) (yang : Bool) (x : Copy) : Copy :=
  ⟨(keep x.onset).map (onsetChange r yang), short x.v, []⟩

-- coverage: 7.4.59 | shortCopy | Reduce a single copy nucleus to a short vowel, including e/ai to i and o/au to u
theorem shortCopy (r : KuRoot) (yang : Bool) (x : Copy) :
    (reduceCopy r yang x).v ∈ [Vowel.a, .i, .u, .vocalicR, .vocalicL] ∧
    ((reduceCopy r yang x).v = x.v ↔ x.v ∈ [Vowel.a, .i, .u, .vocalicR, .vocalicL]) := by
  simp only [reduceCopy]
  cases x.v <;> decide

theorem copyVowelCorrespondences (r : KuRoot) (yang : Bool) (onset coda : List Sound) :
    [Vowel.aa, .ii, .uu, .longR, .e, .ai, .o, .au].map
      (fun v => (reduceCopy r yang ⟨onset, v, coda⟩).v) =
        [.a, .i, .u, .vocalicR, .i, .i, .u, .u] := by rfl

-- coverage: 7.4.60 | regularRetention | Keep only the first onset consonant outside the śar plus khay exception and clear the coda
theorem regularRetention (r : KuRoot) (yang : Bool) (v : Vowel) (x second : Sound)
    (rest coda : List Sound) (h : ¬ (x ∈ decode .«ś» 13 ∧ second ∈ decode .kh 12)) :
    reduceCopy r yang ⟨x :: second :: rest, v, coda⟩ = ⟨[onsetChange r yang x], short v, []⟩ ∧
    reduceCopy r yang ⟨[x], v, coda⟩ = ⟨[onsetChange r yang x], short v, []⟩ ∧
    reduceCopy r yang ⟨[], v, coda⟩ = ⟨[], short v, []⟩ := by
  simp [reduceCopy, keep, h]

-- coverage: 7.4.61 | sibilantRetention | A śar plus khay onset selects the second consonant before palatalization
theorem sibilantRetention (r : KuRoot) (yang : Bool) (v : Vowel) (x second : Sound)
    (rest coda : List Sound) (hx : x ∈ decode .«ś» 13) (hy : second ∈ decode .kh 12) :
    reduceCopy r yang ⟨x :: second :: rest, v, coda⟩ =
      ⟨[onsetChange r yang second], short v, []⟩ := by
  simp [reduceCopy, keep, hx, hy]

-- coverage: 7.4.62 | palatalExactly | Replace exactly the velars and h by corresponding palatals before deaspiration
theorem palatalExactly (x : Sound) :
    (palatal x ≠ x ↔ x ∈ [.k, .kh, .g, .gh, .«ṅ», .h]) ∧
    (x ∈ [Sound.k, .kh, .g, .gh, .«ṅ», .h] →
      palatal x ∈ [.c, .ch, .j, .jh, .«ñ»]) ∧
    palatal (palatal x) = palatal x := by
  cases x <;> decide

theorem palatalCorrespondence :
    [Sound.k, .kh, .g, .gh, .«ṅ», .h].map palatal =
    [.c, .ch, .j, .jh, .«ñ», .jh] := by rfl

-- coverage: 7.4.63 | kavatiOnly | Preserve k in yaṅ for kavati only, separating the kauti and kuvati homonyms
theorem kavatiOnly (r : KuRoot) (yang : Bool) (v : Vowel) (coda : List Sound) :
    ((reduceCopy r yang ⟨[.k], v, coda⟩).onset = [.k] ↔
       r = .kavati ∧ yang = true) ∧
    ((reduceCopy r yang ⟨[.k], v, coda⟩).onset = [.c] ↔
       ¬ (r = .kavati ∧ yang = true)) := by
  simp only [reduceCopy, keep, List.map_cons, List.map_nil]
  cases r <;> cases yang <;> decide

theorem onsetChangeTwice (r : KuRoot) (yang : Bool) (x : Sound) :
    onsetChange r yang (onsetChange r yang x) = onsetChange r yang x := by
  unfold onsetChange
  split
  · rfl
  · exact (palatalExactly x).2.2

/-- In this restricted pipeline a second pass cannot delete another consonant
or change the retained consonant or vowel again. -/
theorem reduceCopyTwice (r : KuRoot) (yang : Bool) (x : Copy) :
    reduceCopy r yang (reduceCopy r yang x) = reduceCopy r yang x := by
  have hs : short (short x.v) = short x.v := by cases x.v <;> rfl
  have hk : ∀ cs, (keep ((keep cs).map (onsetChange r yang))).map (onsetChange r yang) =
      (keep cs).map (onsetChange r yang) := by
    intro cs
    match cs with
    | [] => rfl
    | [first] => simp [keep, onsetChangeTwice]
    | first :: second :: _ =>
      by_cases h : first ∈ decode .«ś» 13 ∧ second ∈ decode .kh 12 <;>
        simp [keep, h, onsetChangeTwice]
  simp only [reduceCopy, hs, hk]

theorem copyContrasts :
    reduceCopy .other false ⟨[.t, .r], .au, [.k]⟩ = ⟨[.t], .u, []⟩ ∧
    reduceCopy .other false ⟨[.«ś», .c, .y], .o, [.t]⟩ = ⟨[.c], .u, []⟩ ∧
    reduceCopy .other false ⟨[.s, .n], .aa, []⟩ = ⟨[.s], .a, []⟩ ∧
    reduceCopy .other false ⟨[.s, .k], .a, [.n, .d]⟩ = ⟨[.c], .a, []⟩ ∧
    reduceCopy .kavati true ⟨[.k], .uu, []⟩ = ⟨[.k], .u, []⟩ ∧
    reduceCopy .kauti true ⟨[.k], .uu, []⟩ = ⟨[.c], .u, []⟩ := by decide

end Panini.Batch.B179
