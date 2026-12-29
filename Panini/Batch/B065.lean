import Std

/-!
# Selected feminine formations in Aṣṭādhyāyī 4.1.31–50

The starting point throughout is a feminine use of an analysed prātipadika
that as a whole is not subordinate. Meanings, register, accent class and
compound boundaries come from the analysis. The calculations are local
to the indicated rule families. A missing output means that this procedure
licenses no form, without ruling out other procedures. Alternatives are
listed at stem level before case endings. We distinguish the two ī affixes
even when they have identical segmental realizations.

Sources used for the distinctions and examples below include the Kāśikā
and Nyāsa under the respective sūtras at Sanskrit Documents, e.g.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.31.htm
and the same path with rule numbers 32–50. Compare Siddhāntakaumudī
489–498 at https://www.premabase.com/siddhanta-kaumudi/p15/textbook/index.html
and the sūtra text in the project's pinned Aṣṭādhyāyī data.

The IAST strings implement small specified boundary changes. There is no
general sandhi or accent engine here. No completeness claim is made for
gaṇas, for supplementary rules or for competition with other affixes.
-/

namespace Panini.Batch.B065

inductive Register where
  | ordinary | vedic
  deriving Repr, DecidableEq

inductive Affix where
  | none | tap | nip | nis
  deriving Repr, DecidableEq

/-- The base is stored after its local alternation, immediately before
the surviving affix. Only a newly prescribed high vowel of a diphthong
substitution in 4.1.37–38 is recorded by the last field. -/
structure Form where
  base : String
  suffix : Affix
  newHigh : Bool := false
  deriving Repr, DecidableEq

def bare (s : String) : Form := ⟨s, .none, false⟩
def tap (s : String) : Form := ⟨s, .tap, false⟩
def nip (s : String) : Form := ⟨s, .nip, false⟩
def nis (s : String) : Form := ⟨s, .nis, false⟩

def spell (f : Form) : String :=
  match f.suffix with
  | .none => f.base
  | .tap => f.base ++ "ā"
  | .nip | .nis => f.base ++ "ī"

def stems (fs : List Form) : List String := fs.map spell

/-! ### 4.1.31–35. Context, augmentation and replacement -/

/-- Only the ṅīp route of 4.1.31 is decided here. The separate ṅīṣ
analysis of rātryaḥ in the Nyāsa does not contradict this restriction. -/
def night (reg : Register) (asName jas : Bool) : List Form :=
  if (reg == .vedic || asName) && !jas then [nip "rātr"] else []

-- coverage: 4.1.31 | night_condition | The rātri route to ṅīp for names or Vedic use excludes nominative plural jas.
theorem night_condition (reg : Register) (name jas : Bool) :
    stems (night reg name jas) = ["rātrī"] ↔
    (reg = .vedic ∨ name = true) ∧ jas = false := by
  cases reg <;> cases name <;> cases jas <;> decide

inductive Possessive where
  | antar | pati
  deriving Repr, DecidableEq

inductive Possession where
  | pregnancy | livingHusband | other
  deriving Repr, DecidableEq

def Possessive.word : Possessive → String
  | .antar => "antarvat"
  | .pati => "pativat"

/-- The two lexicalized -vat bases are supplied. We do not derive matup.
The optional Vedic absence of n follows the Kāśikā on 4.1.32. -/
def vatForms (reg : Register) (x : Possessive) (meaning : Possession) : List Form :=
  match x, meaning with
  | .antar, .pregnancy | .pati, .livingHusband =>
      nip (x.word ++ "n") :: (if reg == .vedic then [nip x.word] else [])
  | _, _ => []

-- coverage: 4.1.32 | nuk_conditions | Insert n after the two sense-matched vat bases with a Vedic alternative.
theorem nuk_conditions (reg : Register) (x : Possessive) (m : Possession) :
    (nip (x.word ++ "n") ∈ vatForms reg x m ↔
      (x = .antar ∧ m = .pregnancy) ∨ (x = .pati ∧ m = .livingHusband)) ∧
    (nip x.word ∈ vatForms reg x m ↔ reg = .vedic ∧ vatForms reg x m ≠ []) := by
  cases reg <;> cases x <;> cases m <;> decide

theorem vat_examples :
    stems (vatForms .ordinary .antar .pregnancy) = ["antarvatnī"] ∧
    stems (vatForms .vedic .pati .livingHusband) = ["pativatnī", "pativatī"] ∧
    vatForms .ordinary .pati .other = [] := by decide

/-- A word in the surrounding sentence is distinguished from the first
member inside the stem, both for pati and below for krīta. -/
inductive Left (α : Type) where
  | absent
  | separate (x : α)
  | member (x : α)
  deriving Repr, DecidableEq

def memberOf {α : Type} : Left α → Option α
  | .member x => some x
  | _ => none

/-- A restricted inventory of first members. The first five follow the
list discussed at https://avg-sanskrit.org/sutras/4-1-35.html .
Vedic dāsa and other special extensions are outside this inventory. -/
inductive PatiFirst where
  | samana | eka | vira | bhratr | putra
  | vrddha | sthula | drdha
  deriving Repr, DecidableEq

def PatiFirst.stem : PatiFirst → String
  | .samana => "samāna"
  | .eka => "eka"
  | .vira => "vīra"
  | .bhratr => "bhrātṛ"
  | .putra => "putra"
  | .vrddha => "vṛddha"
  | .sthula => "sthūla"
  | .drdha => "dṛḍha"

def fixedFirst : List PatiFirst := [.samana, .eka, .vira, .bhratr, .putra]

/-- Final i is replaced with n, then the n stem takes ṅīp. Ritual
participation and sharing the fruit are the two criteria for simplex
pati. For compounds we study nonritual uses only (4.1.34–35). -/
def pati (left : Left PatiFirst) (participates sharesFruit : Bool) : List Form :=
  match memberOf left with
  | none => if participates || sharesFruit then [nip "patn"] else [bare "pati"]
  | some x =>
      let first := if x == .samana then "sa" else x.stem
      let changed := nip (first ++ "patn")
      if x ∈ fixedFirst then [changed] else [changed, bare (x.stem ++ "pati")]

-- coverage: 4.1.33 | ritual_criterion | Simplex pati yields patnī through participation in the sacrifice or sharing its fruit.
theorem ritual_criterion (p s : Bool) :
    stems (pati .absent p s) = ["patnī"] ↔ p = true ∨ s = true := by
  cases p <;> cases s <;> decide

-- coverage: 4.1.34 | compound_only | Nonritual pati offers two forms with an ordinary compound member but excludes a separate word.
theorem compound_only (x : PatiFirst) (h : x ∉ fixedFirst) :
    pati (.member x) false false =
      [nip (x.stem ++ "patn"), bare (x.stem ++ "pati")] ∧
    stems (pati (.separate x) false false) = ["pati"] := by
  cases x <;> first | exact False.elim (h (by decide)) | decide

-- coverage: 4.1.35 | compulsory_pati | For five listed first members the optional unchanged branch disappears and samāna contracts to sa.
theorem compulsory_pati (x : PatiFirst) :
    ((pati (.member x) false false).map Form.suffix = [.nip] ↔ x ∈ fixedFirst) ∧
    stems (pati (.member .samana) false false) = ["sapatnī"] := by
  cases x <;> decide

theorem pati_examples :
    stems (pati (.member .drdha) false false) = ["dṛḍhapatnī", "dṛḍhapati"] ∧
    stems (pati (.member .vira) false false) = ["vīrapatnī"] := by decide

/-! ### 4.1.36–38. Diphthong replacement paired with ṅīp

We follow the wife reading of the vārttika under 4.1.36 and the three
alternatives for Manu in the Kāśikā under 4.1.38. The Bālamanoramā
there assigns the new udātta to ai only. The spelling kusida follows
the pinned text and the Kāśikā examples under 4.1.37.
-/

inductive Name where
  | putakratu | vrsakapi | agni | kusita | kusida | manu
  deriving Repr, DecidableEq

def Name.split : Name → String × String
  | .putakratu => ("pūtakrat", "u")
  | .vrsakapi => ("vṛṣākap", "i")
  | .agni => ("agn", "i")
  | .kusita => ("kusit", "a")
  | .kusida => ("kusid", "a")
  | .manu => ("man", "u")

inductive Replacement where
  | retain | ai | au
  deriving Repr, DecidableEq

def nameForm (n : Name) : Replacement → Form
  | .retain => bare (n.split.1 ++ n.split.2)
  | .ai => ⟨n.split.1 ++ "āy", .nip, n != .putakratu⟩
  | .au => nip (n.split.1 ++ "āv")

def wifeForms (n : Name) (wife : Bool) : List Form :=
  if wife then
    let options : List Replacement := if n == .manu then [.ai, .au, .retain] else [.ai]
    options.map (nameForm n)
  else []

theorem coupled_changes (n : Name) (r : Replacement) :
    (nameForm n r).suffix = .nip ↔ r ≠ .retain := by
  cases r <;> simp [nameForm, nip, bare]

-- coverage: 4.1.36 | putakratu_wife | Final u of Pūtakratu takes ai and then āy before ṅīp in the wife reading only.
theorem putakratu_wife (w : Bool) :
    stems (wifeForms .putakratu w) = ["pūtakratāyī"] ↔ w = true := by
  cases w <;> decide

-- coverage: 4.1.37 | accented_replacements | Four spouse names use a uniquely prescribed accented ai before ṅīp.
theorem accented_replacements (n : Name) :
    (wifeForms n true = [⟨n.split.1 ++ "āy", .nip, true⟩] ↔
      n ∈ [Name.vrsakapi, .agni, .kusita, .kusida]) ∧
    wifeForms n false = [] := by
  cases n <;> decide

-- coverage: 4.1.38 | manu_alternatives | Both glide outputs take ṅīp while the retained manu stem has no added affix.
theorem manu_alternatives :
    stems (wifeForms .manu true) = ["manāyī", "manāvī", "manu"] ∧
    (wifeForms .manu true).map Form.suffix = [.nip, .nip, .none] ∧
    (wifeForms .manu true).map Form.newHigh = [true, false, false] := by decide

/-! ### 4.1.39–43. Colours, marker and lexical conditions

For 39–40 the regular base has the form x + consonant + short a.
The Boolean low refers to the *final* vowel. We exclude asita, palita,
piśaṅga, independent lexical triggers and subsequent retroflexion.
For śoṇa, the Nyāsa on 4.1.43 restricts the otherwise applicable
4.1.40 to eastern teachers.
-/

inductive School where
  | eastern | other
  deriving Repr, DecidableEq

def colourForms (sch : School) (x : String) (c : Char) (colour low : Bool) : List Form :=
  let b := x ++ String.singleton c
  if colour && low then
    if c = 't' then [nip (x ++ "n"), tap b]
    else if x = "śo" ∧ c = 'ṇ' ∧ sch = .other then [tap b]
    else [nis b]
  else [tap b]

-- coverage: 4.1.39 | colour_t_options | A regular low-final colour in ta pairs its optional t to n change with ṅīp and leaves t before ṭāp.
theorem colour_t_options (sch : School) (x : String) (colour low : Bool) :
    (nip (x ++ "n") ∈ colourForms sch x 't' colour low ↔
      colour = true ∧ low = true) ∧
    tap (x ++ "t") ∈ colourForms sch x 't' colour low := by
  have ht : String.singleton 't' = "t" := by decide
  cases colour <;> cases low <;> simp [colourForms, nip, tap, ht]

-- coverage: 4.1.40 | colour_non_t | In regular non-śoṇa stems the non-t branch admits only ṅīṣ if and only if both colour and accent conditions hold.
theorem colour_non_t (sch : School) (x : String) (c : Char)
    (ht : c ≠ 't') (other : ¬(x = "śo" ∧ c = 'ṇ')) (colour low : Bool) :
    (colourForms sch x c colour low).map Form.suffix = [.nis] ↔
      colour = true ∧ low = true := by
  have h : ¬(x = "śo" ∧ c = 'ṇ' ∧ sch = .other) :=
    fun e => other ⟨e.1, e.2.1⟩
  cases colour <;> cases low <;> simp [colourForms, ht, h, tap, nis]

theorem colour_examples :
    stems (colourForms .eastern "e" 't' true true) = ["enī", "etā"] ∧
    stems (colourForms .eastern "śve" 't' true false) = ["śvetā"] ∧
    stems (colourForms .eastern "kalmā" 'ṣ' true true) = ["kalmāṣī"] ∧
    stems (colourForms .eastern "khaṭ" 'v' false true) = ["khaṭvā"] := by decide

/-- Regular a-stems only. The input marker is the it of the deriving
affix, distinct from the sounds of the overt base. The small gaurādi
sample omits stems such as matsya with further boundary operations. -/
def gauraSample : List String := ["gaur", "śṛṅg", "hay", "gavay", "droṇ", "hariṇ"]

def markedOrGaura (base : String) (marker : Option Char) : List Form :=
  if marker = some 'ṣ' ∨ base ∈ gauraSample then [nis base] else []

-- coverage: 4.1.41 | marker_and_list | A ṣ marker licenses ṅīṣ independently of membership in the regular six-stem gaurādi sample.
theorem marker_and_list (x : String) (m : Option Char) :
    markedOrGaura x (some 'ṣ') = [nis x] ∧
    (m ≠ some 'ṣ' → (nis x ∈ markedOrGaura x m ↔ x ∈ gauraSample)) := by
  constructor
  · simp [markedOrGaura]
  · intro hm
    by_cases hg : x ∈ gauraSample <;> simp [markedOrGaura, hm, hg]

theorem marker_examples :
    stems (markedOrGaura "nartak" (some 'ṣ')) = ["nartakī"] ∧
    stems (markedOrGaura "gaur" none) = ["gaurī"] ∧
    markedOrGaura "nartak" none = [] := by decide

/-- The two lists of 4.1.42 are paired in order (yathāsaṅkhyam).
Kāśikā on 4.1.42 restricts nīla here to a plant or living being.
Optional naming use and separate routes for other meanings are omitted.
For kāmuka the bearer of the desire is designated. -/
inductive Sense where
  | livelihood | vessel | receptacle | natural | cooked | bulk | colour
  | plantOrAnimal | ironProduct | sexualDesire | hairStyle
  deriving Repr, DecidableEq

def bases42 : List String :=
  ["jānapad", "kuṇḍ", "goṇ", "sthal", "bhāj", "nāg", "kāl", "nīl",
   "kuś", "kāmuk", "kabar"]

def senses42 : List Sense :=
  [.livelihood, .vessel, .receptacle, .natural, .cooked, .bulk, .colour,
   .plantOrAnimal, .ironProduct, .sexualDesire, .hairStyle]

def pairs42 := bases42.zip senses42

def lexical42 (base : String) (m : Sense) : List Form :=
  if (base, m) ∈ pairs42 then [nis base] else []

private theorem apart {α β : Type} {ps : List (α × β)} {u v : α × β}
    (h : ps.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2))
    (hu : u ∈ ps) (hv : v ∈ ps) :
    u = v ∨ (u.1 ≠ v.1 ∧ u.2 ≠ v.2) := by
  induction ps with
  | nil => simp at hu
  | cons a as ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hu with rfl | huTail
    · rcases List.mem_cons.mp hv with rfl | hvTail
      · exact Or.inl rfl
      · exact Or.inr (h.1 _ hvTail)
    · rcases List.mem_cons.mp hv with rfl | hvTail
      · have e := h.1 _ huTail
        exact Or.inr ⟨Ne.symm e.1, Ne.symm e.2⟩
      · exact ih h.2 huTail hvTail

private theorem valid_pair {x : String} {m : Sense} (h : lexical42 x m ≠ []) :
    (x, m) ∈ pairs42 := by
  by_cases hm : (x, m) ∈ pairs42
  · exact hm
  · exact False.elim (h (by simp [lexical42, hm]))

-- coverage: 4.1.42 | exact_pairing | The eleven aligned ṅīṣ entries have unique senses per stem and unique stems per sense.
theorem exact_pairing {x y : String} {m n : Sense}
    (hx : lexical42 x m ≠ []) (hy : lexical42 y n ≠ []) : x = y ↔ m = n := by
  have h : pairs42.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by decide
  rcases apart h (valid_pair hx) (valid_pair hy) with eq | ⟨ha, hb⟩
  · exact ⟨fun _ => congrArg Prod.snd eq, fun _ => congrArg Prod.fst eq⟩
  · exact ⟨fun e => False.elim (ha e), fun e => False.elim (hb e)⟩

theorem eleven_outputs :
    bases42.length = senses42.length ∧
    stems (pairs42.flatMap (fun p => lexical42 p.1 p.2)) =
      ["jānapadī", "kuṇḍī", "goṇī", "sthalī", "bhājī", "nāgī", "kālī",
       "nīlī", "kuśī", "kāmukī", "kabarī"] ∧
    lexical42 "kuṇḍ" .receptacle = [] ∧ lexical42 "goṇ" .vessel = [] := by decide

-- coverage: 4.1.43 | sona_school | Eastern śoṇī contrasts with śoṇā under the school restriction on 4.1.40.
theorem sona_school (s : School) :
    (stems (colourForms s "śo" 'ṇ' true true) = ["śoṇī"] ↔ s = .eastern) ∧
    (stems (colourForms s "śo" 'ṇ' true true) = ["śoṇā"] ↔ s = .other) := by
  cases s <;> decide

/-! ### 4.1.44–47. Optional forms and their Vedic distribution

The examples are vowel-final. For ī after short u we represent the
glide v, and for the sampled i stems only the long vowel remains.
The exclusion of kharu and a conjunct before u follows the Kāśikā
on 4.1.44. The separate ṅīp prescription for vasu is outside our output.
The vi-, pra-, saṃ- examples and the exclusion of long ū follow the
Nyāsa on 4.1.47.
-/

inductive Vowel where
  | shortU | shortI | longU
  deriving Repr, DecidableEq

structure Vocalic where
  front : String
  last : Vowel
  deriving Repr, DecidableEq

def Vocalic.original (x : Vocalic) : String :=
  x.front ++ match x.last with
    | .shortU => "u"
    | .shortI => "i"
    | .longU => "ū"

def Vocalic.beforeI (x : Vocalic) : String :=
  if x.last = .shortI then x.front else x.front ++ "v"

def bahuSample : List Vocalic :=
  [⟨"bah", .shortU⟩, ⟨"paddhat", .shortI⟩, ⟨"śakaṭ", .shortI⟩,
   ⟨"kap", .shortI⟩, ⟨"mun", .shortI⟩, ⟨"yaṣṭ", .shortI⟩]

def bhuFronts : List String := ["vibh", "prabh", "saṃbh"]

/-- Cluster is a property of the immediately preceding sounds, independent
of the lexical and semantic tests. This is a classifier of the four
local routes, with [] for no route in this fragment. -/
def vocalicForms (reg : Register) (x : Vocalic) (quality cluster : Bool) : List Form :=
  let changed := nis x.beforeI
  if reg = .vedic ∧ (x ∈ bahuSample ∨ (x.last = .shortU ∧ x.front ∈ bhuFronts)) then
    [changed]
  else if x ∈ bahuSample ∨
      (x.last = .shortU ∧ quality = true ∧ cluster = false ∧
       x.front ≠ "khar" ∧ x.front ≠ "vas") then
    [changed, bare x.original]
  else []

-- coverage: 4.1.44 | quality_criterion | Outside the bahvādi sample ordinary optional ṅīṣ requires a short u quality stem subject to the stated exclusions.
theorem quality_criterion (x : Vocalic) (h : x ∉ bahuSample) (q c : Bool) :
    vocalicForms .ordinary x q c = [nis x.beforeI, bare x.original] ↔
      x.last = .shortU ∧ q = true ∧ c = false ∧ x.front ≠ "khar" ∧ x.front ≠ "vas" := by
  by_cases hk : x.last = .shortU ∧ q = true ∧ c = false ∧ x.front ≠ "khar" ∧ x.front ≠ "vas"
  · simp [vocalicForms, h, hk]
  · simp [vocalicForms, h, hk]

theorem quality_examples :
    stems (vocalicForms .ordinary ⟨"paṭ", .shortU⟩ true false) = ["paṭvī", "paṭu"] ∧
    stems (vocalicForms .ordinary ⟨"mṛd", .shortU⟩ true false) = ["mṛdvī", "mṛdu"] ∧
    vocalicForms .ordinary ⟨"śuc", .shortI⟩ true false = [] ∧
    vocalicForms .ordinary ⟨"ākh", .shortU⟩ false false = [] ∧
    vocalicForms .ordinary ⟨"khar", .shortU⟩ true false = [] ∧
    vocalicForms .ordinary ⟨"pāṇḍ", .shortU⟩ true true = [] := by decide

-- coverage: 4.1.45 | bahu_optional | Six vowel-final bahvādi members license both forms in ordinary use independently of quality.
theorem bahu_optional (x : Vocalic) (h : x ∈ bahuSample) (q c : Bool) :
    vocalicForms .ordinary x q c = [nis x.beforeI, bare x.original] := by
  simp [vocalicForms, h]

-- coverage: 4.1.46 | vedic_removes_choice | In the bahvādi sample ṅīṣ is obligatory exactly in the Vedic register.
theorem vedic_removes_choice (x : Vocalic) (h : x ∈ bahuSample) (q c : Bool) (r : Register) :
    (vocalicForms r x q c).map Form.suffix = [.nis] ↔ r = .vedic := by
  cases r <;> simp [vocalicForms, h, nis]

-- coverage: 4.1.47 | vedic_bhu | The three bhu examples outside bahvādi require short u and Vedic use for the non-quality route.
theorem vedic_bhu (x : Vocalic) (h : x ∉ bahuSample) (r : Register) (c : Bool) :
    vocalicForms r x false c = [nis x.beforeI] ↔
      r = .vedic ∧ x.last = .shortU ∧ x.front ∈ bhuFronts := by
  by_cases hk : r = .vedic ∧ x.last = .shortU ∧ x.front ∈ bhuFronts
  · simp [vocalicForms, h, hk]
  · simp [vocalicForms, h, hk]

theorem register_examples :
    stems (vocalicForms .ordinary ⟨"paddhat", .shortI⟩ false false) =
      ["paddhatī", "paddhati"] ∧
    stems (vocalicForms .ordinary ⟨"bah", .shortU⟩ false false) = ["bahvī", "bahu"] ∧
    stems (vocalicForms .vedic ⟨"bah", .shortU⟩ false false) = ["bahvī"] ∧
    stems (bhuFronts.flatMap fun b => vocalicForms .vedic ⟨b, .shortU⟩ false false) =
      ["vibhvī", "prabhvī", "saṃbhvī"] ∧
    vocalicForms .vedic ⟨"svayambh", .longU⟩ false false = [] ∧
    vocalicForms .vedic ⟨"prabh", .longU⟩ false false = [] := by decide

/-! ### 4.1.48–50. The basis of a designation and the compound boundary

Inputs in 48–49 are regular short-a stems with the a stripped. We model
the pālaka exception to the first route, with unrelated supplementary
cases such as Sūrya excluded. For 49 the Kāśikā and Bālamanoramā
distinguish augmentation of a relational form from the four special
meanings where the rule gives both augment and affix. The listed ṇ
outputs are local spelling conventions, not a derivation of ṇatva.
-/

def palakaFinal (b : String) : Bool :=
  b.toList.reverse.take 5 == "pālak".toList.reverse

def byAssociation (b : String) (maleTitle throughMan : Bool) : List Form :=
  if maleTitle && throughMan && !palakaFinal b then [nis b] else []

-- coverage: 4.1.48 | two_conditions | The regular ṅīṣ route tests both prior male designation and relational use with the pālaka exclusion.
theorem two_conditions (b : String) (title relation : Bool) :
    nis b ∈ byAssociation b title relation ↔
    title = true ∧ relation = true ∧ palakaFinal b = false := by
  cases h : palakaFinal b <;> cases title <;> cases relation <;>
    simp [byAssociation, h]

theorem association_examples :
    stems (byAssociation "gaṇak" true true) = ["gaṇakī"] ∧
    byAssociation "devadatt" true false = [] ∧
    byAssociation "prajāt" false true = [] ∧
    byAssociation "gopālak" true true = [] := by decide

inductive Use49 where
  | wife | magnitude | defective | script | other
  deriving Repr, DecidableEq

def obligatory49 : List String :=
  ["indr", "varuṇ", "bhav", "śarv", "rudr", "mṛḍ", "ācāry"]

def augment49 (b : String) : Form :=
  nis (b ++ if b ∈ ["indr", "śarv", "rudr"] then "āṇ" else "ān")

def forms49 (b : String) (maleTitle : Bool) (use : Use49) : List Form :=
  match use with
  | .wife =>
      let previous := byAssociation b maleTitle true
      if previous.isEmpty then []
      else if b ∈ obligatory49 then [augment49 b]
      else if b = "mātul" then augment49 b :: previous
      else previous
  | .magnitude => if b ∈ ["him", "araṇy"] then [augment49 b] else []
  | .defective => if b = "yav" then [augment49 b] else []
  | .script => if b = "yavan" then [augment49 b] else []
  | .other => []

-- coverage: 4.1.49 | relational_augmentation | The seven compulsory wife cases add ānuk to the relational ṅīṣ route and mātula retains both options.
theorem relational_augmentation (b : String) (h : b ∈ obligatory49) :
    forms49 b true .wife = [augment49 b] ∧
    forms49 b false .wife = [] ∧
    forms49 "mātul" true .wife = [augment49 "mātul", nis "mātul"] := by
  simp [obligatory49] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem augmented_examples :
    stems (obligatory49.flatMap (fun b => forms49 b true .wife)) =
      ["indrāṇī", "varuṇānī", "bhavānī", "śarvāṇī", "rudrāṇī", "mṛḍānī", "ācāryānī"] ∧
    stems (forms49 "mātul" true .wife) = ["mātulānī", "mātulī"] ∧
    stems (forms49 "gaṇak" true .wife) = ["gaṇakī"] ∧
    stems (forms49 "him" false .magnitude) = ["himānī"] ∧
    stems (forms49 "araṇy" false .magnitude) = ["araṇyānī"] ∧
    stems (forms49 "yav" false .defective) = ["yavānī"] ∧
    stems (forms49 "yavan" false .script) = ["yavanānī"] ∧
    forms49 "yav" false .script = [] ∧
    forms49 "yavan" false .defective = [] := by decide

/-- For 4.1.50 we use ṅīṣ as in Laghusiddhāntakaumudī 1267 and
https://sanskritvidya.com/panini/4/1/50 . The printed Kāśikā on
Sanskrit Documents reads ṅīp at this point. The restriction to a member
of the stem follows the Nyāsa. Preformed krītā as a compound member
(the dhanakrītā discussion) is excluded. The input gives the spelling
of the first member at the compound boundary. -/
inductive Role where
  | means | agent | manner
  deriving Repr, DecidableEq

structure FirstWord where
  word : String
  role : Role
  deriving Repr, DecidableEq

def bought (left : Left FirstWord) : Form :=
  match memberOf left with
  | none => tap "krīt"
  | some x =>
      let b := x.word ++ "krīt"
      if x.role = .means then nis b else tap b

-- coverage: 4.1.50 | compound_instrument | A regular krīta stem takes ṅīṣ exactly with a compound-internal means of purchase.
theorem compound_instrument (l : Left FirstWord) :
    (bought l).suffix = .nis ↔ ∃ x : FirstWord, l = .member x ∧ x.role = .means := by
  cases l with
  | absent => simp [bought, memberOf, tap]
  | separate x => simp [bought, memberOf, tap]
  | member x =>
    by_cases h : x.role = .means <;> simp [bought, memberOf, h, nis, tap]

theorem purchase_examples :
    spell (bought (.member ⟨"vastra", .means⟩)) = "vastrakrītī" ∧
    spell (bought (.member ⟨"vasana", .means⟩)) = "vasanakrītī" ∧
    spell (bought (.member ⟨"su", .manner⟩)) = "sukrītā" ∧
    spell (bought (.separate ⟨"vastreṇa", .means⟩)) = "krītā" := by decide

end Panini.Batch.B065
