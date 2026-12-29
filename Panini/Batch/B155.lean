import Std

/-!
# Local stem alternations, Aṣṭādhyāyī 6.4.80–99

The source text is the pinned ashtadhyayi-com/data table (rows 3081–3100).
The interpretations, example stems and counterexamples follow the Kāśikāvṛtti
ad loc., with the Nyāsa on 6.4.84 and 6.4.97 and the Laghu-Siddhānta-Kaumudī
on 6.4.96. References by rule number include

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.80.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.89.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.93.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.96.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.97.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.98.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.99.htm

Inputs are analysed forms in SLP1, one character per sound. Affix sounds
are supplied after removal of markers. Lexical and morphological information
such as a boundary, an it designation or a semantic context is supplied
separately. The outputs are aṅgas before suffix joining and subsequent
sandhi. A list of alternatives describes one step. The model assumes no
overriding guṇa, vṛddhi or other external rule, and does not derive affix
choice, reduplication, marker removal or the effect of invisible operations.
-/

namespace Panini.Batch.B155

abbrev Phones := List Char

def vowel (c : Char) : Bool := "aAiIuUfFxXeEoO".toList.contains c

def startsVowel : Phones → Bool
  | [] => false
  | c :: _ => vowel c

def atVowel (ending host : Phones) (variants : List Phones) : List Phones :=
  if startsVowel ending then variants else [host]

theorem consonant_or_absent (ending host : Phones) (variants : List Phones)
    (h : startsVowel ending = false) : atVowel ending host variants = [host] := by
  simp [atVowel, h]

inductive Register where
  | ordinary | vedic
  deriving DecidableEq

/-! ## Final vowels

We include the iyaṅ/uvaṅ fallback of 6.4.77 and the strī case of 6.4.79.
For strī, jas and śas have identical segmental inputs at this stage.
The retained ī alternative still awaits the distinct accusative sandhi.
-/

inductive NominalEnding where
  | am | shas | jas | au | bhis
  deriving DecidableEq

def NominalEnding.body : NominalEnding → Phones
  | .am => ['a','m']
  | .shas | .jas => ['a','s']
  | .au => ['O']
  | .bhis => ['B','i','s']

def stri (s : NominalEnding) : List Phones :=
  let raw := "strI".toList
  let expanded := "striy".toList
  atVowel s.body raw
    (if s = .am ∨ s = .shas then [expanded, raw] else [expanded])

-- coverage: 6.4.80 | stri_both_iff | In five sup cases only am and śas offer both striy and unchanged strī.
theorem stri_both_iff (s : NominalEnding) :
    stri s = ["striy".toList, "strI".toList] ↔ s = .am ∨ s = .shas := by
  cases s <;> decide

theorem homophonous_endings :
    NominalEnding.shas.body = NominalEnding.jas.body ∧
    stri .shas ≠ stri .jas ∧ stri .jas = ["striy".toList] ∧
    stri .bhis = ["strI".toList] := by decide

def inStem (prior ending : Phones) : List Phones :=
  atVowel ending (prior ++ ['i']) [prior ++ ['y']]

-- coverage: 6.4.81 | in_yan_iff | Final i of iṇ changes to y exactly before a vowel in the local competition with iyaṅ.
theorem in_yan_iff (prior ending : Phones) :
    inStem prior ending = [prior ++ ['y']] ↔ startsVowel ending = true := by
  cases h : startsVowel ending <;> simp [inStem, atVowel, h]

inductive High where
  | i | ii | u | uu
  deriving DecidableEq

def High.sound : High → Char
  | .i => 'i'
  | .ii => 'I'
  | .u => 'u'
  | .uu => 'U'

def High.front : High → Bool
  | .i | .ii => true
  | .u | .uu => false

def High.glide (v : High) := if v.front then 'y' else 'v'
def High.expansion (v : High) : Phones := [if v.front then 'i' else 'u', v.glide]

/-- The two sounds immediately before the high vowel, restricted to the
material supplied as the domain of the cluster test. -/
def cluster (xs : Phones) : Bool :=
  match xs.reverse with
  | x :: y :: _ => !vowel x && !vowel y
  | _ => false

inductive Link where
  | verbal | gati | karaka | otherCompound
  deriving DecidableEq

inductive Series where
  | sup | sarvadhatuka | lung | lit | other
  deriving DecidableEq

/-- Ordinary root-final stems in 6.4.82–86 and the vuk augment of 6.4.88.
The final high vowel contributes one syllable. Any vowel to its left in
the aṅga supplies a second, whereas the cluster must lie within the root.
The relation distinguishes verbal material, gati and kāraka from other
first members. We omit extra vārttika exceptions such as punarbhū. -/
def rootStem (reg : Register) (link : Link) (prior onset : Phones)
    (v : High) (series : Series) (ending : Phones) : List Phones :=
  let before := prior ++ onset
  let host := before ++ [v.sound]
  let glide := before ++ [v.glide]
  let expanded := before ++ v.expansion
  let bhu := onset == ['B'] && v == .uu
  let sudhi := prior == ['s','u'] && onset == ['D'] && v == .ii
  let eligible := before.any vowel && !cluster onset && link != .otherCompound &&
    (v.front || series == .sup)
  atVowel ending host <|
    if bhu && (series == .lung || series == .lit) then [host ++ ['v']]
    else if bhu && prior == "varzA".toList && series == .sup then [glide]
    else if !eligible then [expanded]
    else if series == .sup && (bhu || sudhi) then
      if reg = .vedic then [glide, expanded] else [expanded]
    else [glide]

/-- An extra vowel suffices for a ni-type stem with just one root
consonant. Even a preceding consonant in the first member cannot turn
that consonant into a root-internal cluster. -/
-- coverage: 6.4.82 | ni_glide_iff | With a single n before ī and a gati member, y before au depends on a vowel anywhere in that member.
theorem ni_glide_iff (prior : Phones) :
    rootStem .ordinary .gati prior ['n'] .ii .sup ['O'] =
      [prior ++ ['n','y']] ↔ prior.any vowel = true := by
  cases h : prior.any vowel <;>
    simp [rootStem, atVowel, startsVowel, List.any_append, h, cluster,
      High.sound, High.expansion, High.front, High.glide, vowel] <;> decide

theorem ni_cluster_boundary :
    rootStem .ordinary .gati "un".toList ['n'] .ii .sup ['O'] = ["unny".toList] ∧
    rootStem .ordinary .karaka "yava".toList ['k','r'] .ii .sup ['O'] =
      ["yavakriy".toList] ∧
    rootStem .ordinary .otherCompound "parama".toList ['n'] .ii .sup ['O'] =
      ["paramaniy".toList] ∧
    rootStem .ordinary .verbal ['n','i'] ['n'] .ii .lit "atus".toList =
      ["niny".toList] := by decide

-- coverage: 6.4.83 | pu_glide_iff | For a kāraka member and pū, v requires both a vowel in the first member and a vowel-initial sup.
theorem pu_glide_iff (prior ending : Phones) (s : Series) :
    rootStem .ordinary .karaka prior ['p'] .uu s ending = [prior ++ ['p','v']] ↔
      prior.any vowel = true ∧ s = .sup ∧ startsVowel ending = true := by
  cases h : prior.any vowel <;> cases j : startsVowel ending <;>
    simp [rootStem, atVowel, List.any_append, h, j, cluster, High.sound,
      High.expansion, High.front, High.glide, vowel] <;> split <;> simp_all

theorem u_controls :
    rootStem .ordinary .karaka "Kala".toList ['p'] .uu .sup ['O'] = ["Kalapv".toList] ∧
    rootStem .ordinary .verbal ['l','u'] ['l'] .uu .lit "atus".toList =
      ["luluv".toList] ∧
    rootStem .ordinary .karaka "kawa".toList ['p','r'] .u .sup ['O'] =
      ["kawapruv".toList] := by decide

-- coverage: 6.4.84 | varshabhu_overrides | Varṣābhū receives v before any vowel-initial sup despite the ordinary bhū restriction.
theorem varshabhu_overrides (ending : Phones) (h : startsVowel ending = true) :
    rootStem .ordinary .karaka "varzA".toList ['B'] .uu .sup ending =
      ["varzABv".toList] := by
  unfold rootStem atVowel
  simp only [h, if_true]
  rfl

-- coverage: 6.4.85 | blocked_in_prose | In the ordinary register pratibhū and sudhī have uv and iy before vowel-initial sup.
theorem blocked_in_prose (ending : Phones) (h : startsVowel ending = true) :
    rootStem .ordinary .gati "prati".toList ['B'] .uu .sup ending = ["pratiBuv".toList] ∧
    rootStem .ordinary .gati "su".toList ['D'] .ii .sup ending = ["suDiy".toList] := by
  unfold rootStem atVowel
  simp only [h, if_true]
  exact ⟨rfl, rfl⟩

-- coverage: 6.4.86 | vedic_pairs | Vedic vibhū and sudhī supply both semivowel and expanded stems before vowel-initial sup.
theorem vedic_pairs (ending : Phones) (h : startsVowel ending = true) :
    rootStem .vedic .gati "vi".toList ['B'] .uu .sup ending =
      ["viBv".toList, "viBuv".toList] ∧
    rootStem .vedic .gati "su".toList ['D'] .ii .sup ending =
      ["suDy".toList, "suDiy".toList] := by
  unfold rootStem atVowel
  simp only [h, if_true]
  exact ⟨rfl, rfl⟩

inductive UBase where
  | hu | shnu

/-- For śnu the n of nu and the end of the preceding base both enter
the cluster test, as seen in āpnu. For hu, prior includes the reduplicant. -/
def verbalU (kind : UBase) (prior : Phones) (s : Series) (ending : Phones) : List Phones :=
  let before := prior ++ [match kind with | .hu => 'h' | .shnu => 'n']
  atVowel ending (before ++ ['u'])
    (if before.any vowel && !cluster before && s == .sarvadhatuka then
      [before ++ ['v']] else [before ++ ['u','v']])

-- coverage: 6.4.87 | hu_shnu | The hu and śnu models contrast juhv and sunv with clustered āpnuv and perfect juhuv.
theorem hu_shnu (ending : Phones) (h : startsVowel ending = true) :
    verbalU .hu ['j','u'] .sarvadhatuka ending = ["juhv".toList] ∧
    verbalU .shnu ['s','u'] .sarvadhatuka ending = ["sunv".toList] ∧
    verbalU .shnu ['A','p'] .sarvadhatuka ending = ["Apnuv".toList] ∧
    verbalU .hu ['j','u'] .lit ending = ["juhuv".toList] := by
  unfold verbalU atVowel
  simp only [h, if_true]
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 6.4.88 | bhu_augment | At a vowel in luṅ or liṭ the vuk augment preserves the entire bhū base including long ū.
theorem bhu_augment (prior ending : Phones) (s : Series)
    (hs : s = .lung ∨ s = .lit) (h : startsVowel ending = true) :
    rootStem .ordinary .verbal prior ['B'] .uu s ending = [prior ++ ['B','U','v']] := by
  rcases hs with rfl | rfl <;> unfold rootStem atVowel <;>
    simp only [h, if_true, List.append_assoc] <;> rfl

theorem bhu_consonant :
    rootStem .ordinary .verbal ['a'] ['B'] .uu .lung ['t'] = ["aBU".toList] := by decide

/-! ## Upadhā

The same operation edits the next-to-last sound of an aṅga for ū,
shortening, lengthening and deletion. The prefix can have any length.
-/

def editPenult (host : Phones) (new : Option Char) : Phones :=
  match host.reverse with
  | c :: _ :: rest => rest.reverse ++ new.toList ++ [c]
  | _ => host

theorem editPenult_at (prior : Phones) (v c : Char) (new : Option Char) :
    editPenult (prior ++ [v,c]) new = prior ++ new.toList ++ [c] := by
  simp [editPenult]

theorem editPenult_length (prior : Phones) (v c : Char) (new : Option Char) :
    (editPenult (prior ++ [v,c]) new).length =
      prior.length + 1 + new.toList.length := by
  rw [editPenult_at]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

inductive Sense where
  | ordinary | mentalChange
  deriving DecidableEq

inductive AffixKind where
  | ni | other
  deriving DecidableEq

/-- Input goh represents the locus of the o-grade of guh. Input doz
similarly represents the o-grade of duṣ. Unstrengthened guh is excluded.
These spellings index the relevant grade environments without deciding
whether guṇa was executed as a separate earlier operation. -/
def longU (prior root ending : Phones) (affix : AffixKind) (sense : Sense) : List Phones :=
  let host := prior ++ root
  let changed := editPenult host (some 'U')
  atVowel ending host <|
    if root = ['g','o','h'] then [changed]
    else if root = ['d','o','z'] ∧ affix = .ni then
      if sense = .mentalChange then [changed, host] else [changed]
    else [host]

-- coverage: 6.4.89 | goh_grade | In goh before a vowel replace the penultimate o by ū while preserving h and any preceding material.
theorem goh_grade (prior ending : Phones) (a : AffixKind) (m : Sense)
    (h : startsVowel ending = true) :
    longU prior ['g','o','h'] ending a m = [prior ++ ['g','U','h']] := by
  simp only [longU, atVowel, h, if_true]
  rw [show prior ++ ['g','o','h'] = (prior ++ ['g']) ++ ['o','h'] by simp,
    editPenult_at]
  simp

theorem goh_controls :
    longU ['n','i'] "goh".toList ['t','u','m'] .other .ordinary = ["nigoh".toList] ∧
    longU "niju".toList "guh".toList ['a','t','u','s'] .other .ordinary =
      ["nijuguh".toList] := by decide

-- coverage: 6.4.90 | dosha_ni | Ordinary doṣ gives dūṣ under vowel-initial ṇi and keeps o under the control affix.
theorem dosha_ni (ending : Phones) (h : startsVowel ending = true) :
    longU [] "doz".toList ending .ni .ordinary = ["dUz".toList] ∧
    longU [] "doz".toList ending .other .ordinary = ["doz".toList] := by
  unfold longU atVowel
  simp only [h, if_true]
  exact ⟨rfl, rfl⟩

-- coverage: 6.4.91 | dosha_option_iff | In the two-sense model, both dūṣ and doṣ occur together only with ṇi in the mental-change sense.
theorem dosha_option_iff (a : AffixKind) (m : Sense) :
    longU [] "doz".toList ['i'] a m = ["dUz".toList, "doz".toList] ↔
      a = .ni ∧ m = .mentalChange := by
  cases a <;> cases m <;> decide

inductive AfterNi where
  | usual | cin | namul | khac
  deriving DecidableEq

/-- The immediate affix is ṇi, with its continuation recorded separately.
The input is limited to a/ā upadhā, e.g. the śam and tam series.
The m-it status is lexical. We omit exceptional uses with kram.
In 6.4.93 the long alternative is computed from the short one, so a
short input also yields a long variant. -/
def niLengths (prior : Phones) (v c : Char) (mit : Bool) (next : AfterNi) : List Phones :=
  let host := prior ++ [v,c]
  let short := editPenult host (some 'a')
  if v = 'a' ∨ v = 'A' then
    if mit ∧ (next = .cin ∨ next = .namul) then
      [short, editPenult short (some 'A')]
    else if mit ∨ next = .khac then [short]
    else [host]
  else [host]

-- coverage: 6.4.92 | mit_shortening | With ordinary continuation of ṇi and ā upadhā, the short output distinguishes m-it from unmarked bases.
theorem mit_shortening (prior : Phones) (c : Char) (mit : Bool) :
    niLengths prior 'A' c mit .usual = [prior ++ ['a',c]] ↔ mit = true := by
  cases mit <;> simp [niLengths, editPenult_at]

-- coverage: 6.4.93 | mit_optional_long | For m-it before ṇi plus ciṇ or ṇamul, both a and ā result even with short input.
theorem mit_optional_long (prior : Phones) (v c : Char) (next : AfterNi)
    (hv : v = 'a' ∨ v = 'A') (hn : next = .cin ∨ next = .namul) :
    niLengths prior v c true next = [prior ++ ['a',c], prior ++ ['A',c]] := by
  simp [niLengths, hv, hn, editPenult_at]

-- coverage: 6.4.94 | khac_shortening | Ṇi followed by khac shortens ā even without the m-it designation.
theorem khac_shortening (prior : Phones) (c : Char) :
    niLengths prior 'A' c false .khac = [prior ++ ['a',c]] ∧
    niLengths prior 'A' c false .usual = [prior ++ ['A',c]] := by
  simp [niLengths, editPenult_at]

theorem length_examples :
    niLengths ['S'] 'A' 'm' true .usual = ["Sam".toList] ∧
    niLengths ['t'] 'a' 'm' true .namul = ["tam".toList, "tAm".toList] ∧
    niLengths ['t'] 'A' 'p' false .khac = ["tap".toList] ∧
    niLengths ['t'] 'A' 'p' false .cin = ["tAp".toList] := by decide

inductive Derivative where
  | kta | ktavatu | gha | isAffix | man | tran | kvi | other
  deriving DecidableEq

/-- Prefixes are segmented upasargas. Only the root is returned by this
step. For gha the commentary takes dvi to exclude two or more prefixes.
The four affixes in 6.4.97 do not inherit that exclusion. We omit the
additional ktin analysis of 6.4.95. -/
def shortRoot (prefixes : List Phones) (root : Phones) (k : Derivative) : Phones :=
  let trigger := match k with
    | .kta | .ktavatu => root == "hlAd".toList
    | .gha => root == "CAd".toList && prefixes.length < 2
    | .isAffix | .man | .tran | .kvi => root == "CAd".toList
    | .other => false
  if trigger then editPenult root (some 'a') else root

-- coverage: 6.4.95 | hlad_nistha | Of the derivative classes tested, only kta and ktavatu produce hlad from hlād.
theorem hlad_nistha (ps : List Phones) (k : Derivative) :
    shortRoot ps "hlAd".toList k = "hlad".toList ↔ k = .kta ∨ k = .ktavatu := by
  cases k <;> simp [shortRoot, editPenult, String.toList]

-- coverage: 6.4.96 | chad_gha | The gha short form chad from chād occurs exactly with fewer than two segmented upasargas.
theorem chad_gha (ps : List Phones) :
    shortRoot ps "CAd".toList .gha = "Cad".toList ↔ ps.length < 2 := by
  by_cases h : ps.length < 2
  · exact iff_of_true (by simp [shortRoot, h] <;> rfl) h
  · exact iff_of_false (by simp [shortRoot, h] <;> decide) h

-- coverage: 6.4.97 | chad_four | is, man, tran and kvi shorten chād independently of prefix count, unlike gha.
theorem chad_four (ps : List Phones) (k : Derivative)
    (h : k = .isAffix ∨ k = .man ∨ k = .tran ∨ k = .kvi) :
    shortRoot ps "CAd".toList k = "Cad".toList := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem prefix_controls :
    shortRoot ["pra".toList] "CAd".toList .gha = "Cad".toList ∧
    shortRoot ["sam".toList, "upa".toList] "CAd".toList .gha = "CAd".toList ∧
    shortRoot ["sam".toList, "upa".toList, "ati".toList] "CAd".toList .gha =
      "CAd".toList ∧
    shortRoot ["sam".toList, "upa".toList, "ati".toList] "CAd".toList .isAffix =
      "Cad".toList := by decide

/-! ## Penultimate deletion

An aṅ affix is ṅit but is explicitly excluded in 6.4.98. Our Vedic
subdomain for 6.4.99 is restricted to affixes other than aṅ as well.
The gh of ghas is one sound G. Later changes to the resulting consonant
groups, as in jaghnatuḥ or jakṣatuḥ, are outside this operation.
-/

inductive Indicator where
  | kit | ngit | unmarked | ang
  deriving DecidableEq

def Indicator.knit : Indicator → Bool
  | .kit | .ngit | .ang => true
  | .unmarked => false

def five : List Phones :=
  ["gam".toList, "han".toList, "jan".toList, "Kan".toList, "Gas".toList]

def vedicOnly : List Phones := ["tan".toList, "pat".toList]

def lopa (reg : Register) (prior root ending : Phones) (ind : Indicator) : Phones :=
  let host := prior ++ root
  if startsVowel ending ∧ ind.knit ∧ ind ≠ .ang ∧
      (root ∈ five ∨ (reg = .vedic ∧ root ∈ vedicOnly)) then
    editPenult host none
  else host

theorem drop_middle (prior : Phones) (x y : Char) :
    editPenult (prior ++ [x,'a',y]) none = prior ++ [x,y] := by
  rw [show prior ++ [x,'a',y] = (prior ++ [x]) ++ ['a',y] by simp, editPenult_at]
  simp

-- coverage: 6.4.98 | five_lopa_iff | For gam, han, jan, khan and ghas, penultimate loss in ordinary speech requires and suffices for vowel-initial kit or ṅit other than aṅ.
theorem five_lopa_iff (prior ending : Phones) (x y : Char) (ind : Indicator)
    (hr : [x,'a',y] ∈ five) :
    lopa .ordinary prior [x,'a',y] ending ind = prior ++ [x,y] ↔
      startsVowel ending = true ∧ (ind = .kit ∨ ind = .ngit) := by
  have unchanged : prior ++ [x,'a',y] ≠ prior ++ [x,y] := by
    intro h
    have := congrArg List.length h
    simp at this
  cases ind <;> cases hv : startsVowel ending <;>
    simp [lopa, hv, hr, Indicator.knit, drop_middle, unchanged]

-- coverage: 6.4.99 | vedic_lopa | The same local deletion applies to tan and pat only in the Vedic register before a vowel-initial kit or non-aṅ ṅit.
theorem vedic_lopa (reg : Register) (prior ending : Phones) (ind : Indicator)
    (hv : startsVowel ending = true) (hi : ind = .kit ∨ ind = .ngit) :
    lopa reg prior ['t','a','n'] ending ind =
      prior ++ (if reg = .vedic then ['t','n'] else ['t','a','n']) ∧
    lopa reg prior ['p','a','t'] ending ind =
      prior ++ (if reg = .vedic then ['p','t'] else ['p','a','t']) := by
  have ht : ['t','a','n'] ∉ five := by decide
  have hp : ['p','a','t'] ∉ five := by decide
  have kt : ['t','a','n'] ∈ vedicOnly := by decide
  have kp : ['p','a','t'] ∈ vedicOnly := by decide
  rcases hi with rfl | rfl <;> cases reg <;>
    simp [lopa, hv, ht, hp, kt, kp, Indicator.knit, drop_middle]

theorem deletion_examples :
    lopa .ordinary "ja".toList "gam".toList "atus".toList .kit = "jagm".toList ∧
    lopa .ordinary [] "han".toList ['y','a'] .ngit = "han".toList ∧
    lopa .ordinary [] "jan".toList ['a'] .unmarked = "jan".toList ∧
    lopa .ordinary "ca".toList "Kan".toList ['u','s'] .kit = "caKn".toList ∧
    lopa .ordinary ['a'] "Gas".toList ['a'] .ang = "aGas".toList ∧
    lopa .vedic "vita".toList "tan".toList "ire".toList .kit = "vitatn".toList ∧
    lopa .vedic "pa".toList "pat".toList "ima".toList .kit = "papt".toList ∧
    lopa .vedic "pa".toList "pat".toList ['t','a'] .kit = "papat".toList := by decide

end Panini.Batch.B155
