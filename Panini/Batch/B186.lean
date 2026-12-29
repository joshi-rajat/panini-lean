import Panini.Table

/-!
# Local changes in Aṣṭādhyāyī 8.2.11–29

Text and order follow the pinned ashtadhyayi-com data, entries 82011 to
82029. The interpretations and contrasting examples below follow the
Kāśikāvṛtti ad 8.2.9–29, with the Padamañjarī on the placement of nuṭ
and on the scope of sic-lopa.
* https://sa.wikisource.org/wiki/काशिका/अष्टमोऽध्यायः/द्वितीयः_पादः
* https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/अष्टमोऽध्यायः/द्वितीयः_पादः
* https://brijs.github.io/ashtadhyayi-explorer/sutra/8.2.23/

Each function operates once on an already selected, visible morpheme or
pada. The input supplies the morphosyntactic analysis. The functions do
not compute precedence among Tripādī rules, accent, or subsequent sandhi.
The examples spell out *intermediate* forms at the specified stage.
-/

namespace Panini.Batch.B186

/-- Inherit the project's literal sound classes and keep the long
counterparts of the simple vowels distinct. -/
inductive Phone where
  | basic (sound : Sound)
  | «ā» | «ī» | «ū» | «ṝ»
  deriving DecidableEq, Repr

abbrev Form := List Phone

open Phone

/- Local spellings keep lists of phones legible. -/
private abbrev a : Phone := .basic .a
private abbrev i : Phone := .basic .i
private abbrev u : Phone := .basic .u
private abbrev «ṛ» : Phone := .basic .«ṛ»
private abbrev «ḷ» : Phone := .basic .«ḷ»
private abbrev o : Phone := .basic .o
private abbrev au : Phone := .basic .au
private abbrev y : Phone := .basic .y
private abbrev v : Phone := .basic .v
private abbrev r : Phone := .basic .r
private abbrev l : Phone := .basic .l
private abbrev m : Phone := .basic .m
private abbrev n : Phone := .basic .n
private abbrev «ṅ» : Phone := .basic .«ṅ»
private abbrev «ṇ» : Phone := .basic .«ṇ»
private abbrev gh : Phone := .basic .gh
private abbrev dh : Phone := .basic .dh
private abbrev j : Phone := .basic .j
private abbrev g : Phone := .basic .g
private abbrev d : Phone := .basic .d
private abbrev th : Phone := .basic .th
private abbrev «ṭh» : Phone := .basic .«ṭh»
private abbrev c : Phone := .basic .c
private abbrev t : Phone := .basic .t
private abbrev k : Phone := .basic .k
private abbrev p : Phone := .basic .p
private abbrev «ś» : Phone := .basic .«ś»
private abbrev «ṣ» : Phone := .basic .«ṣ»
private abbrev s : Phone := .basic .s

def Phone.base : Phone → Sound
  | .basic x => x
  | .«ā» => .a
  | .«ī» => .i
  | .«ū» => .u
  | .«ṝ» => .«ṛ»

def vowel (x : Phone) : Bool := x.base ∈ decode .a 4
def consonant (x : Phone) : Bool := x.base ∈ decode .h 14
def jhal (x : Phone) : Bool := x.base ∈ decode .jh 14

def short : Phone → Bool
  | .basic x => x ∈ decode .a 2
  | _ => false

/-! ## 8.2.11–17. Matup and the Vedic augments

We consider ordinary eligible stems outside the open exception class
yavādi (8.2.9). The special naming readings in 8.2.12 are the ones
listed by the Kāśikā. For āsandī and rumaṇ we choose the account from
āsana and lavaṇa. For carmaṇ we retain and retroflex the nasal.
The argument after the consonant of matup supplies the remaining suffix
material (e.g. -at or -atī), with no claim about its inflection.
-/

inductive Reading where
  | common | name | udadhi | goodKingship
  deriving DecidableEq, Repr

def asana : Form := [«ā», s, a, n, a]
def asthi : Form := [a, s, th, i]
def cakra : Form := [c, a, k, r, a]
def kaksya : Form := [k, a, k, «ṣ», y, «ā»]
def lavana : Form := [l, a, v, a, «ṇ», a]
def carman : Form := [c, a, r, m, a, n]
def udaka : Form := [u, d, a, k, a]
def rajan : Form := [r, «ā», j, a, n]

/-- Ordinary n-lopa at this nominal boundary. -/
def dropN (xs : Form) : Form :=
  match xs.reverse with
  | .basic .n :: rest => rest.reverse
  | _ => xs

/-- The lexical exceptions affect the base independently of m → v. -/
def matBase (xs : Form) (reading : Reading) : Form :=
  if xs = udaka ∧ (reading = .udadhi ∨ reading = .name) then [u, d, a, n]
  else if xs = rajan ∧ reading = .goodKingship then xs
  else if reading = .name then
    if xs = asana then [«ā», s, a, n, d, «ī»]
    else if xs = asthi then [a, «ṣ», «ṭh», «ī»]
    else if xs = cakra then [c, a, k, r, «ī»]
    else if xs = kaksya then [k, a, k, «ṣ», «ī»]
    else if xs = lavana then [r, u, m, a, «ṇ»]
    else if xs = carman then [c, a, r, m, a, «ṇ»]
    else dropN xs
  else dropN xs

/-- Background triggers in 8.2.9–10, inspected on the source stem. -/
def earlierV (xs : Form) : Bool :=
  match xs.reverse with
  | [] => false
  | last :: rest =>
    (last.base ∈ decode .jh 12) || (last.base ∈ [Sound.m, Sound.a]) ||
    rest.head?.any (fun x => x.base ∈ [Sound.m, Sound.a])

/-- 8.2.15 takes i-varṇa (both lengths) or consonantal r. As in
the Kāśikā we allow retention in Vedic usage. This is a set of local
possibilities, without an account of which readings occur in a verse. -/
def matHeads (xs : Form) (reading : Reading) (vedic : Bool) : List Phone :=
  if reading = .name ∨ earlierV xs then [v]
  else if vedic && xs.getLast?.any (fun x => x.base ∈ [Sound.i, Sound.r])
    then [m, v] else [m]

inductive Attachment where
  | matup | gh
  deriving DecidableEq, Repr

/-- Nuṭ is prefixed to the suffix. Look back at the base *before*
n-lopa. We model the Vedic augmented branch in 8.2.16–17, excluding
special vārttika cases like rathin and bhūridāvan. -/
def augment (xs : Form) (affix : Attachment) (vedic : Bool) : Form :=
  if vedic then
    match xs.reverse, affix with
    | .basic .n :: .basic .a :: _, .matup => [n]
    | .basic .n :: _, .gh => [n]
    | _, _ => []
  else []

/-- The 8.2.16 branch is restricted to ordinary stems. In particular
we do not add another nasal on top of an exceptional form such as
carmaṇ or rājan with its nasal already retained. -/
def matup (xs : Form) (reading : Reading) (vedic : Bool) (tail : Form) :
    List Form :=
  (matHeads xs reading vedic).map fun x =>
    matBase xs reading ++
      (if reading = .common then augment xs .matup vedic else []) ++ (x :: tail)

-- coverage: 8.2.11 | name_v | Non-yavādi names use v in matup irrespective of the earlier phonological triggers.
theorem name_v (xs tail : Form) (vedic : Bool) :
    matup xs .name vedic tail =
      [matBase xs .name ++ (v :: tail)] := by
  simp [matup, matHeads]

/-- Hold the input length fixed to isolate the effect of naming on matup.
Kapī here is the form at this boundary, without a separate derivation of
vowel length under 6.3.120. -/
example :
    matup [k, a, p, «ī»] .name false [a, t, «ī»] = [[k, a, p, «ī», v, a, t, «ī»]] ∧
    matup [k, a, p, «ī»] .common false [a, t, «ī»] = [[k, a, p, «ī», m, a, t, «ī»]] := by
  decide

-- coverage: 8.2.12 | six_names | In six naming readings substitute the base before v, contrasting the ordinary bases.
theorem six_names (tail : Form) :
    matup asana .name false tail = [[«ā», s, a, n, d, «ī», v] ++ tail] ∧
    matup asthi .name false tail = [[a, «ṣ», «ṭh», «ī», v] ++ tail] ∧
    matup cakra .name false tail = [[c, a, k, r, «ī», v] ++ tail] ∧
    matup kaksya .name false tail = [[k, a, k, «ṣ», «ī», v] ++ tail] ∧
    matup lavana .name false tail = [[r, u, m, a, «ṇ», v] ++ tail] ∧
    matup carman .name false tail = [[c, a, r, m, a, «ṇ», v] ++ tail] ∧
    matup asthi .common false tail = [[a, s, th, i, m] ++ tail] ∧
    matup carman .common false tail = [[c, a, r, m, a, v] ++ tail] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 8.2.13 | udaka_reading | Udaka selects udan before matup in the name and udadhi readings, retaining udaka for mere possession.
theorem udaka_reading (tail : Form) :
    matup udaka .name false tail = [[u, d, a, n, v] ++ tail] ∧
    matup udaka .udadhi false tail = [[u, d, a, n, v] ++ tail] ∧
    matup udaka .common false tail = [[u, d, a, k, a, v] ++ tail] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 8.2.14 | rajan_reading | Retain the nasal before v for good kingship and drop it in the ordinary reading.
theorem rajan_reading (tail : Form) :
    matup rajan .goodKingship false tail = [[r, «ā», j, a, n, v] ++ tail] ∧
    matup rajan .common false tail = [[r, «ā», j, a, v] ++ tail] := by
  exact ⟨rfl, rfl⟩

-- coverage: 8.2.15 | vedic_heads | In ordinary non-yavādi stems outside earlier triggers, only Vedic final i, ī or r adds the v option.
theorem vedic_heads (xs : Form) (x : Phone) (vedic : Bool)
    (prior : earlierV (xs ++ [x]) = false) :
    matHeads (xs ++ [x]) .common vedic = [m, v] ↔
      vedic = true ∧ (x.base = .i ∨ x.base = .r) := by
  simp [matHeads, prior]
  intro _
  by_cases h : x.base = .i <;> simp [h]

example :
    matHeads [a, g, n, i] .common true = [m, v] ∧
    matHeads [g, «ī», r] .common true = [m, v] ∧
    matHeads [g, «ī», r] .common false = [m] ∧
    matHeads [g, «ṛ»] .common true = [m] := by decide

/-- The source final n has disappeared before nuṭ is introduced.
The new n joins the suffix and does not obstruct v. -/
-- coverage: 8.2.16 | vedic_an | On ordinary short-an stems, Vedic nuṭ precedes v after n-lopa, contrasting the unaugmented classical suffix.
theorem vedic_an (xs tail : Form) :
    matup (xs ++ [a, n]) .common true tail = [xs ++ [a, n, v] ++ tail] ∧
    matup (xs ++ [a, n]) .common false tail = [xs ++ [a, v] ++ tail] := by
  have e : earlierV (xs ++ [a, n]) = true := by
    simp [earlierV, a, Phone.base]
  simp [matup, matBase, matHeads, e, dropN, augment, List.append_assoc]

inductive Degree where
  | comparative | superlative
  deriving DecidableEq, Repr

def Degree.form : Degree → Form
  | .comparative => [t, a, r, a]
  | .superlative => [t, a, m, a]

def degreeForm (xs : Form) (degree : Degree) (vedic : Bool) : Form :=
  dropN xs ++ augment xs .gh vedic ++ degree.form

-- coverage: 8.2.17 | vedic_gh | Vedic nuṭ before tara or tama follows original n even outside the narrower an environment of matup.
theorem vedic_gh (xs : Form) (degree : Degree) :
    degreeForm (xs ++ [n]) degree true = xs ++ (n :: degree.form) ∧
    degreeForm (xs ++ [n]) degree false = xs ++ degree.form ∧
    augment (xs ++ [i, n]) .matup true = [] := by
  simp [degreeForm, dropN, augment, List.append_assoc]

example :
    degreeForm [s, u, p, a, th, i, n] .comparative true =
      [s, u, p, a, th, i, n, t, a, r, a] ∧
    degreeForm [s, u, p, a, th, i] .comparative true =
      [s, u, p, a, th, i, t, a, r, a] := by decide


/-! ## 8.2.18–22. Replacing r with l

The input to `liquids` is the selected morpheme alone, after any root
gradation. The output is the list of alternatives at this locus. For
8.2.19 and 8.2.22 we use the segmented prefix before vowel sandhi.
We restrict 8.2.19 to the undisputed pra, parā, pari examples. For
8.2.20–21 we use the swallowing root gṝ and overt verbal derivatives,
leaving out the fixed lexical readings gala and gara, silent suffixes
and the disputed extension to the root of gṛṇāti. An unchanged result
means only that this fragment supplies no alteration.
-/

def lateral : Phone → Phone
  | .basic .r => l
  | .basic .«ṛ» => «ḷ»
  | x => x

inductive Locus where
  | krp | swallow | preverb | other
  deriving DecidableEq, Repr

inductive Follower where
  | ay | yang | derivative (ending : Form) | member (word : Form) | other
  deriving DecidableEq, Repr

def pra : Form := [p, r, a]
def paraLong : Form := [p, a, r, «ā»]
def pari : Form := [p, a, r, i]
def gha : Form := [gh, a]
def anka : Form := [a, «ṅ», k, a]

def liquids (locus : Locus) (xs : Form) (following : Follower) : List Form :=
  match locus, following with
  | .krp, _ => [xs.map lateral]
  | .preverb, .ay =>
    if xs ∈ [pra, paraLong, pari] then [xs.map lateral] else [xs]
  | .swallow, .yang => [xs.map lateral]
  | .swallow, .derivative (x :: _) =>
    if vowel x then [xs, xs.map lateral] else [xs]
  | .preverb, .member ys =>
    if xs = pari ∧ ys ∈ [gha, anka] then [xs, xs.map lateral] else [xs]
  | _, _ => [xs]

/-- Even when an alternative is licensed, no other segment is
inserted or removed. -/
theorem liquid_length (locus : Locus) (xs ys : Form) (following : Follower)
    (h : ys ∈ liquids locus xs following) : ys.length = xs.length := by
  unfold liquids at h
  split at h <;> try split at h
  all_goals
    simp at h
    first | subst ys; simp | rcases h with rfl | rfl <;> simp

-- coverage: 8.2.18 | krp_grades | Change vocalic ṛ and consonantal r in two grades of kṛp, excluding a homophonous form of another root.
theorem krp_grades (following : Follower) :
    liquids .krp [k, «ṛ», p] following = [[k, «ḷ», p]] ∧
    liquids .krp [k, a, r, p] following = [[k, a, l, p]] ∧
    liquids .other [k, «ṛ», p] following = [[k, «ṛ», p]] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 8.2.19 | ay_preverbs | Lateralize the r of pra, parā, pari before ay at the segmented preverb stage.
theorem ay_preverbs :
    liquids .preverb pra .ay = [[p, l, a]] ∧
    liquids .preverb paraLong .ay = [[p, a, l, «ā»]] ∧
    liquids .preverb pari .ay = [[p, a, l, i]] ∧
    liquids .preverb pra .other = [pra] ∧
    liquids .other pra .ay = [pra] := by decide

/-- A following y by itself does not identify the intensive affix. -/
-- coverage: 8.2.20 | yang_change | Mandatory l in the gir allomorph of gṝ before yaṅ, contrasting a y-initial non-intensive suffix.
theorem yang_change (ys : Form) :
    liquids .swallow [g, i, r] .yang = [[g, i, l]] ∧
    liquids .swallow [g, «ī», r] (.derivative (y :: ys)) = [[g, «ī», r]] := by
  exact ⟨rfl, rfl⟩

-- coverage: 8.2.21 | derivative_option | Both gir and gil exactly before an overt vowel-initial derivative ending in the variable gṝ cases.
theorem derivative_option (x : Phone) (tail : Form) :
    liquids .swallow [g, i, r] (.derivative (x :: tail)) =
      [[g, i, r], [g, i, l]] ↔ vowel x = true := by
  cases h : vowel x <;> simp [liquids, h, lateral, g, i, r, l]

example :
    liquids .swallow [g, a, r] (.derivative [a, n, a]) =
      [[g, a, r], [g, a, l]] ∧
    liquids .swallow [g, «ā», r] (.derivative [a, k, a]) =
      [[g, «ā», r], [g, «ā», l]] ∧
    liquids .swallow [g, i, r] (.member [a, s]) = [[g, i, r]] := by decide

/-- Here gha denotes the actual expression, unlike the technical
degree-suffix designation in 8.2.17. -/
-- coverage: 8.2.22 | pari_option | Permit pali alongside pari precisely for the following members gha and aṅka in this fragment.
theorem pari_option (ys : Form) :
    [p, a, l, i] ∈ liquids .preverb pari (.member ys) ↔ ys = gha ∨ ys = anka := by
  simp [liquids]
  split <;> simp_all [pari, lateral, p, a, i, l, r]

example :
    liquids .preverb pra (.member gha) = [pra] ∧
    liquids .preverb pari (.member Degree.comparative.form) = [pari] := by decide


/-! ## 8.2.23–24. Right edge of a pada

A single deletion at the visible end. No reapplication after deletion
is built in. In particular, the input excludes glides visible only
through external sandhi. The Kāśikā takes 8.2.24 as a restriction
after r. Elsewhere the final consonant need not be s.
-/

def padaLopa (xs : Form) : Form :=
  match xs.reverse with
  | last :: penult :: rest =>
    if consonant penult ∧ consonant last ∧ (penult = r → last = s)
      then (penult :: rest).reverse else xs
  | _ => xs

-- coverage: 8.2.23 | final_loss_iff | Delete exactly one last phone of a visible final consonant pair subject to the restriction after r.
theorem final_loss_iff (xs : Form) (left last : Phone) :
    padaLopa (xs ++ [left, last]) = xs ++ [left] ↔
      consonant left ∧ consonant last ∧ (left = r → last = s) := by
  simp [padaLopa]

-- coverage: 8.2.24 | after_r | After penultimate r only final s disappears at this step.
theorem after_r (xs : Form) (last : Phone) :
    padaLopa (xs ++ [r, last]) = xs ++ [r] ↔ last = s := by
  rw [final_loss_iff]
  constructor
  · exact fun h => h.2.2 rfl
  · intro h
    subst last
    decide

example :
    padaLopa [g, o, m, «ā», n, t] = [g, o, m, «ā», n] ∧
    padaLopa [g, o, m, a, n, t, au] = [g, o, m, a, n, t, au] ∧
    padaLopa [«ū», r, j] = [«ū», r, j] ∧
    padaLopa [m, «ā», t, u, r, s] = [m, «ā», t, u, r] := by decide

/-! ## 8.2.25–28. The s of sic

We follow the Kāśikā's sic-specific interpretation for these four
operations. The source grammar supplies the boundaries of an aṅga
and a following suffix. In particular, iṭ is outside the aṅga. Ordinary
i and ī do not identify the two augments just by their sound.
The output precedes other operations such as vowel coalescence.
-/

inductive Before where
  | anga (initial : Form) (last : Phone)
  | it (stem : Form)
  deriving DecidableEq, Repr

inductive After where
  | suffix (first : Phone) (rest : Form)
  | iit (ending : Form)
  deriving DecidableEq, Repr

inductive SOrigin where
  | sic | other
  deriving DecidableEq, Repr

def Before.sounds : Before → Form
  | .anga xs x => xs ++ [x]
  | .it xs => xs ++ [i]

def After.sounds : After → Form
  | .suffix x xs => x :: xs
  | .iit xs => «ī» :: xs

def neighbors : Before → After → Bool
  | .it _, .iit _ => true
  | .anga _ _, .iit _ => false
  | .it _, .suffix next _ => next == dh
  | .anga _ last, .suffix next _ =>
    (next == dh) || ((jhal last || short last) && jhal next)

def realizeS (left : Before) (source : SOrigin) (right : After) : Form :=
  left.sounds ++
    (if source = .sic ∧ neighbors left right then right.sounds else s :: right.sounds)

theorem erased_iff (left : Before) (source : SOrigin) (right : After) :
    realizeS left source right = left.sounds ++ right.sounds ↔
      source = .sic ∧ neighbors left right := by
  have ne : s :: right.sounds ≠ right.sounds := by
    intro h
    have hh := congrArg List.length h
    simp at hh
  unfold realizeS
  split <;> simp_all

-- coverage: 8.2.25 | before_dh | Before a dh-initial suffix remove sic irrespective of its left neighbor and preserve unrelated s.
theorem before_dh (left : Before) (source : SOrigin) (ys : Form) :
    realizeS left source (.suffix dh ys) = left.sounds ++ (dh :: ys) ↔
      source = .sic := by
  change realizeS left source (.suffix dh ys) =
    left.sounds ++ (After.suffix dh ys).sounds ↔ _
  rw [erased_iff]
  cases left <;> simp [neighbors]

private theorem jhal_or_short (xs ys : Form) (last next : Phone)
    (h : jhal last ∨ short last) :
    realizeS (.anga xs last) .sic (.suffix next ys) =
      (xs ++ [last]) ++ (next :: ys) ↔ jhal next := by
  change realizeS (.anga xs last) .sic (.suffix next ys) =
    (Before.anga xs last).sounds ++ (After.suffix next ys).sounds ↔ _
  rw [erased_iff]
  have hd : jhal dh = true := by decide
  have h' : (jhal last || short last) = true := by simpa
  by_cases eq : next = dh
  · subst next
    simp [neighbors, hd]
  · simp [neighbors, h', eq]

-- coverage: 8.2.26 | between_jhal | After a jhal-final aṅga the s of sic disappears exactly before a jhal-initial overt suffix.
theorem between_jhal (xs ys : Form) (last next : Phone) (h : jhal last) :
    realizeS (.anga xs last) .sic (.suffix next ys) =
      (xs ++ [last]) ++ (next :: ys) ↔ jhal next :=
  jhal_or_short xs ys last next (.inl h)

-- coverage: 8.2.27 | short_anga | A short vowel at the end of the aṅga also licenses sic loss before jhal, excluding augmented iṭ.
theorem short_anga (xs ys : Form) (last next : Phone) (h : short last) :
    (realizeS (.anga xs last) .sic (.suffix next ys) =
      (xs ++ [last]) ++ (next :: ys) ↔ jhal next) ∧
    (realizeS (.it xs) .sic (.suffix next ys) =
      (xs ++ [i]) ++ (next :: ys) ↔ next = dh) := by
  refine ⟨jhal_or_short xs ys last next (.inr h), ?_⟩
  change realizeS (.it xs) .sic (.suffix next ys) =
    (Before.it xs).sounds ++ (After.suffix next ys).sounds ↔ _
  rw [erased_iff]
  simp [neighbors]

-- coverage: 8.2.28 | between_augments | Remove sic between iṭ and īṭ, preserving it if either vowel lacks its augment analysis.
theorem between_augments (xs ys : Form) :
    realizeS (.it xs) .sic (.iit ys) = (xs ++ [i]) ++ («ī» :: ys) ∧
    realizeS (.anga xs i) .sic (.iit ys) = (xs ++ [i]) ++ (s :: «ī» :: ys) ∧
    realizeS (.it xs) .sic (.suffix «ī» ys) = (xs ++ [i]) ++ (s :: «ī» :: ys) := by
  exact ⟨rfl, rfl, rfl⟩

/-- The same neighboring sounds i and ī can mask distinct analyses.
Even knowing that the middle s belongs to sic, a function using only
the two visible forms cannot realize all the modeled cases. -/
theorem no_surface_sic :
    ¬ ∃ f : Form → Form → Form, ∀ left : Before, ∀ right : After,
      f left.sounds right.sounds = realizeS left .sic right := by
  rintro ⟨f, hf⟩
  have erased := hf (.it [d]) (.iit [t])
  have retained := hf (.anga [d] i) (.iit [t])
  have neq : realizeS (.it [d]) .sic (.iit [t]) ≠
      realizeS (.anga [d] i) .sic (.iit [t]) := by decide
  exact neq (erased.symm.trans retained)

/-- Phonological controls for nasal, short vocalic ṛ, long vowel, and
a vowel-initial suffix, respectively. -/
example :
    realizeS (.anga [a, m, a] n) .sic (.suffix t [a]) = [a, m, a, n, s, t, a] ∧
    realizeS (.anga [a, k] «ṛ») .sic (.suffix t [a]) = [a, k, «ṛ», t, a] ∧
    realizeS (.anga [a, k] «ā») .sic (.suffix t [a]) = [a, k, «ā», s, t, a] ∧
    realizeS (.anga [a, k] «ṛ») .sic (.suffix «ā» [t, «ā», m]) =
      [a, k, «ṛ», s, «ā», t, «ā», m] := by decide

/-! ## 8.2.29. Left edge of a cluster

We consider exactly two consonants at the end of the selected unit,
preceded by a vowel or by nothing. They must end the pada or precede
a jhal-initial suffix in the same derivation. No inter-word or
inter-member application is licensed here. This is a separate local
test from 8.2.23, with no policy for competing rewrites.
-/

inductive Edge where
  | padaEnd | suffix (initial : Phone) | outside (initial : Phone)
  deriving DecidableEq, Repr

def Edge.licenses : Edge → Bool
  | .padaEnd => true
  | .suffix x => jhal x
  | .outside _ => false

def clusterLopa (xs : Form) (edge : Edge) : Form :=
  match xs.reverse with
  | last :: first :: rest =>
    if (rest.head?.map vowel).getD true ∧ (first = s ∨ first = k) ∧
        consonant last ∧ edge.licenses
    then (last :: rest).reverse else xs
  | _ => xs

-- coverage: 8.2.29 | cluster_loss_iff | For a two-consonant cluster after a vowel, drop its initial s or k only at pada end or before a jhal-initial suffix.
theorem cluster_loss_iff (xs : Form) (prev first last : Phone) (edge : Edge) :
    clusterLopa (xs ++ [prev, first, last]) edge = xs ++ [prev, last] ↔
      vowel prev ∧ (first = s ∨ first = k) ∧ consonant last ∧
      (edge = .padaEnd ∨ ∃ x, edge = .suffix x ∧ jhal x) := by
  have edge_iff : edge.licenses ↔
      edge = .padaEnd ∨ ∃ x, edge = .suffix x ∧ jhal x := by
    cases edge <;> simp [Edge.licenses]
  rw [← edge_iff]
  simp [clusterLopa]

example :
    clusterLopa [l, a, s, j] .padaEnd = [l, a, j] ∧
    clusterLopa [t, a, k, «ṣ»] (.suffix t) = [t, a, «ṣ»] ∧
    clusterLopa [t, a, k, «ṣ»] (.suffix a) = [t, a, k, «ṣ»] ∧
    clusterLopa [t, a, k, «ṣ»] (.outside t) = [t, a, k, «ṣ»] ∧
    clusterLopa [«ś», a, k] .padaEnd = [«ś», a, k] ∧
    clusterLopa [a, r, k, «ṣ»] .padaEnd = [a, r, k, «ṣ»] := by decide

end Panini.Batch.B186
