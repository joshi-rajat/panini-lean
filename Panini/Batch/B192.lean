import Std

/-!
# Local saṃhitā operations, Aṣṭādhyāyī 8.3.17–35

The input is a window at the relevant stage in the Tripādī. A previous
rule may already have removed a potential input. In particular, `ru` denotes
a *surviving* r derived from ru, distinct from lexical r. Words are in reading
order. The caller supplies pada boundaries, the identity of the particle uñ,
and the root and suffix for the exceptional derivation with sam. No accent,
pluta, later 8.4 assimilation, or general search for eligible words is modeled.
Each list of alternatives describes one step, including the unchanged
alternative precisely where that step allows it.

Text indexed by the project's pinned sūtrapāṭha
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

The readings below follow the Kāśikāvṛtti ad loc., especially its treatment
of the inherited aś in 8.3.22, the attachment of augments in 8.3.28–32,
and the invisibility of the later v to 8.3.23. Relevant entries include
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.17.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.25.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.28.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.32.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.33.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.35.htm
-/

namespace Panini.Batch.B192

inductive Vowel where
  | a | aa | i | ii | u | uu | vocalicR | longR | vocalicL | e | o | ai | au
  deriving DecidableEq, Repr

inductive Place where
  | velar | palatal | retroflex | dental | labial
  deriving DecidableEq, Repr

inductive Grade where
  | tenuis | tenuisAsp | voiced | voicedAsp
  deriving DecidableEq, Repr

inductive Sibilant where
  | palatal | retroflex | dental
  deriving DecidableEq, Repr

inductive Glide where
  | y | v
  deriving DecidableEq, Repr

inductive Phone where
  | vowel (v : Vowel)
  | stop (p : Place) (g : Grade)
  | nasal (p : Place)
  | sib (s : Sibilant)
  | glide (g : Glide)
  | r | l | h
  | ru | anusvara | visarga
  deriving DecidableEq, Repr

abbrev Sounds := List Phone

def ac : Phone → Bool
  | .vowel _ => true
  | _ => false

def hal : Phone → Bool
  | .stop .. | .nasal _ | .sib _ | .glide _ | .r | .l | .h => true
  | _ => false

def jhal : Phone → Bool
  | .stop .. | .sib _ | .h => true
  | _ => false

def shar : Phone → Bool
  | .sib _ => true
  | _ => false

def khar : Phone → Bool
  | .stop _ .tenuis | .stop _ .tenuisAsp => true
  | x => shar x

def ash (x : Phone) := ac x || (hal x && !khar x)

def mayClass : Phone → Bool
  | .stop .. | .nasal .velar | .nasal .retroflex | .nasal .dental | .nasal .labial => true
  | _ => false

def shortEnd (xs : Sounds) : Bool :=
  match xs.getLast? with
  | some (.vowel .a) | some (.vowel .i) | some (.vowel .u)
  | some (.vowel .vocalicR) | some (.vowel .vocalicL) => true
  | _ => false

def avarna (xs : Sounds) : Bool :=
  match xs.getLast? with
  | some (.vowel .a) | some (.vowel .aa) => true
  | _ => false

theorem jhal_in_hal (x : Phone) (h : jhal x = true) : hal x = true := by
  cases x <;> simp_all [jhal, hal]

theorem ash_excludes_khar (x : Phone) (h : khar x = true) : ash x = false := by
  cases x <;> simp_all [ash, ac, khar, shar]

/-! ## 8.3.17–22. Final glides

We use Ś. C. Vasu's first reading of 8.3.20, retaining Śākaṭāyana's light
y before ordinary vowels and excluding the full y. The other reading, which
also deletes light y there, is outside this model.
https://brijs.github.io/ashtadhyayi-explorer/sutra/8.3.20/
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.18.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.19.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.21.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.22.htm
-/

inductive Following where
  | plain (first : Phone) (rest : Sounds)
  | unj (rest : Sounds)
  deriving DecidableEq, Repr

def Following.onset : Following → Phone
  | .plain x _ => x
  | .unj _ => .vowel .u

def Following.isUnj : Following → Bool
  | .plain .. => false
  | .unj _ => true

def bho : Sounds := [.stop .labial .voicedAsp, .vowel .o]
def bhago : Sounds := [.stop .labial .voicedAsp, .vowel .a, .stop .velar .voiced, .vowel .o]
def agho : Sounds := [.vowel .a, .stop .velar .voicedAsp, .vowel .o]

def yBase (xs : Sounds) := avarna xs || decide (xs ∈ [bho, bhago, agho])

def prepare (xs : Sounds) (x q : Phone) : Phone :=
  if x = .ru ∧ yBase xs ∧ ash q then .glide .y else x

inductive Reading where
  | full (x : Phone)
  | light (g : Glide)
  | deleted
  deriving DecidableEq, Repr

/-- The output concerns only the selected final segment. The order of
alternatives has no phonological significance. Light articulation is
distinguished from both full pronunciation and deletion. -/
def renderGlide (xs : Sounds) (g : Glide) (f : Following) : List Reading :=
  if ash f.onset && yBase xs then
    if (g = .y ∧ hal f.onset) ∨ (avarna xs ∧ f.isUnj) then [.deleted]
    else if avarna xs then [.full (.glide g), .light g, .deleted]
    else if g = .y then [.light .y, .deleted]
    else [.full (.glide g)]
  else [.full (.glide g)]

def readings (xs : Sounds) (x : Phone) (f : Following) : List Reading :=
  match prepare xs x f.onset with
  | .glide g => renderGlide xs g f
  | y => [.full y]

-- coverage: 8.3.17 | ruBecomesY | Exact local condition on surviving final ru and contrast with lexical r.
theorem ruBecomesY (xs : Sounds) (q : Phone) :
    (prepare xs .ru q = .glide .y ↔
      (avarna xs = true ∨ xs = bho ∨ xs = bhago ∨ xs = agho) ∧ ash q = true) ∧
    prepare xs .r q = .r := by
  simp [prepare, yBase]

-- coverage: 8.3.18 | lightBeforeVowel | Before an ordinary vowel the light option exists after a or ā, plus y after the three special o bases.
theorem lightBeforeVowel (xs rest : Sounds) (g : Glide) (v : Vowel) :
    .light g ∈ readings xs (.glide g) (.plain (.vowel v) rest) ↔
      avarna xs = true ∨ (g = .y ∧ xs ∈ [bho, bhago, agho]) := by
  cases g <;> cases h : avarna xs <;>
    simp [readings, prepare, renderGlide, Following.onset, Following.isUnj,
          ash, ac, hal, yBase, h] <;> split <;> simp_all

-- coverage: 8.3.19 | optionalGlideElision | After a or ā before ordinary vowels, Śākalya deletion coexists with full and light readings.
theorem optionalGlideElision (xs rest : Sounds) (g : Glide) (v : Vowel)
    (h : avarna xs = true) :
    readings xs (.glide g) (.plain (.vowel v) rest) =
      [.full (.glide g), .light g, .deleted] := by
  simp [readings, prepare, renderGlide, Following.onset, Following.isUnj,
        ash, ac, hal, yBase, h]

-- coverage: 8.3.20 | gargyaAfterO | At bho, bhago and agho, ru yields deletion or light y before an ordinary vowel, excluding full y.
theorem gargyaAfterO (xs rest : Sounds) (v : Vowel) (h : xs ∈ [bho, bhago, agho]) :
    readings xs .ru (.plain (.vowel v) rest) = [.light .y, .deleted] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

-- coverage: 8.3.21 | particleContrast | A genuine particle uñ forces deletion after a or ā, unlike an ordinary u onset.
theorem particleContrast (xs rest : Sounds) (g : Glide) (h : avarna xs = true) :
    readings xs (.glide g) (.unj rest) = [.deleted] ∧
    .full (.glide g) ∈ readings xs (.glide g) (.plain (.vowel .u) rest) := by
  rw [optionalGlideElision xs rest g .u h]
  simp [readings, prepare, renderGlide, Following.onset, Following.isUnj,
        ash, ac, hal, yBase, h]

-- coverage: 8.3.22 | consonantAgreement | Every y generated from final ru disappears before a consonant in aś, including the light alternative.
theorem consonantAgreement (xs rest : Sounds) (q : Phone)
    (hb : yBase xs = true) (ha : ash q = true) (hc : hal q = true) :
    readings xs .ru (.plain q rest) = [.deleted] := by
  simp [readings, prepare, renderGlide, Following.onset, hb, ha, hc]

example : readings [.vowel .i] .ru (.plain (.vowel .a) []) = [.full .ru] := by decide
example : readings [.vowel .a] (.glide .v) (.plain (.stop .velar .tenuis) []) =
    [.full (.glide .v)] := by decide

/-! ## 8.3.23–27. A nasal and up to two following segments

The left argument contains the sounds before the nasal in its own pada.
The root and suffix describe the right member. An analysis as rāj requires
the onset r for the exception to apply. No derivation of that analysis,
of the ultimate final consonant of samrāṭ, or of the additional vārttika
alternatives before hy, hv and hl is attempted.
https://avg-sanskrit.org/sutras/8-3-23.html
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.24.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.26.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.27.htm
-/

inductive Root where
  | raj | other
  deriving DecidableEq, Repr

inductive Affix where
  | kvip | other
  deriving DecidableEq, Repr

inductive Site where
  | internal
  | boundary (root : Root) (affix : Affix)
  deriving DecidableEq, Repr

def ordinary : Site := .boundary .other .other

def hOptions : Phone → Sounds → List Phone
  | .h, (.nasal .labial) :: _ => [.nasal .labial]
  | .h, (.nasal .dental) :: _ => [.nasal .dental]
  | _, _ => []

/-- Each result is one possible replacement of the nasal. The explicit
sam + rāj + kvip exception preempts the general anusvāra operation. -/
def nasals (site : Site) (xs : Sounds) (p : Place) (q : Phone) (rest : Sounds) :
    List Phone :=
  match site with
  | .internal =>
    if (p = .labial ∨ p = .dental) ∧ jhal q then [.anusvara] else [.nasal p]
  | .boundary root affix =>
    if p = .labial ∧ hal q then
      if xs = [.sib .dental, .vowel .a] ∧ q = .r ∧ root = .raj ∧ affix = .kvip
        then [.nasal .labial]
        else .anusvara :: hOptions q rest
    else [.nasal p]

-- coverage: 8.3.23 | finalMExactlyBeforeHal | Outside the lexical exception, final m admits anusvāra exactly before a consonant.
theorem finalMExactlyBeforeHal (xs rest : Sounds) (q : Phone) :
    .anusvara ∈ nasals ordinary xs .labial q rest ↔ hal q = true := by
  cases h : hal q <;> simp [ordinary, nasals, h]

-- coverage: 8.3.24 | internalNasalIff | Internal m and n have only anusvāra before jhal, and no other internal nasal qualifies.
theorem internalNasalIff (xs rest : Sounds) (p : Place) (q : Phone) :
    nasals .internal xs p q rest = [.anusvara] ↔
      (p = .labial ∨ p = .dental) ∧ jhal q = true := by
  unfold nasals
  split <;> simp_all

-- coverage: 8.3.25 | samException | Before r, only the sam plus rāj and kvip analysis keeps m in this operation.
theorem samException (xs rest : Sounds) (root : Root) (affix : Affix) :
    nasals (.boundary root affix) xs .labial .r rest = [.nasal .labial] ↔
      xs = [.sib .dental, .vowel .a] ∧ root = .raj ∧ affix = .kvip := by
  simp [nasals, hal, hOptions]

-- coverage: 8.3.26 | hmOptions | Across a pada boundary before hm, both anusvāra and m are possible, with no further option here.
theorem hmOptions (xs rest : Sounds) (root : Root) (affix : Affix) :
    nasals (.boundary root affix) xs .labial .h (.nasal .labial :: rest) =
      [.anusvara, .nasal .labial] := by
  simp [nasals, hal, hOptions]

-- coverage: 8.3.27 | hnOptions | Across a pada boundary before hn, final m admits n and anusvāra, unlike the internal case.
theorem hnOptions (xs rest : Sounds) (root : Root) (affix : Affix) :
    nasals (.boundary root affix) xs .labial .h (.nasal .dental :: rest) =
      [.anusvara, .nasal .dental] ∧
    nasals .internal xs .labial .h (.nasal .dental :: rest) = [.anusvara] := by
  simp [nasals, hal, jhal, hOptions]

/-- Internal m in gam-yate contrasted with a word-final m before y. -/
example : nasals .internal [.stop .velar .voiced, .vowel .a] .labial (.glide .y) [] =
    [.nasal .labial] ∧ nasals ordinary [] .labial (.glide .y) [] = [.anusvara] := by decide

/-- The prefix alone does not block anusvāra without kvip. -/
example : nasals (.boundary .raj .other) [.sib .dental, .vowel .a] .labial .r
    [.vowel .aa, .stop .palatal .voiced] = [.anusvara] := by decide

/-! ## 8.3.28–32. Augments at a junction of two nonempty padas

KuK, ṭuK and tuK extend the left member. DhuṬ and the matching nasal
augments begin the right member. The letters here are after removal of
markers and before devoicing or assimilation. In particular dhuṬ is dh.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.29.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.30.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.31.htm
-/

inductive Addition where
  | toLeft (sound : Phone)
  | toRight (sound : Phone)
  deriving DecidableEq, Repr

inductive Plan where
  | unchanged
  | optional (a : Addition)
  | required (a : Addition)
  deriving DecidableEq, Repr

def ngam : Phone → Bool
  | .nasal .velar | .nasal .retroflex | .nasal .dental => true
  | _ => false

def plan (xs : Sounds) (x q : Phone) : Plan :=
  match q with
  | .vowel _ =>
    if shortEnd xs && ngam x then .required (.toRight x) else .unchanged
  | .sib s =>
    match x, s with
    | .nasal .velar, _ => .optional (.toLeft (.stop .velar .tenuis))
    | .nasal .retroflex, _ => .optional (.toLeft (.stop .retroflex .tenuis))
    | .stop .retroflex .voiced, .dental
    | .nasal .dental, .dental => .optional (.toRight (.stop .dental .voicedAsp))
    | .nasal .dental, .palatal => .optional (.toLeft (.stop .dental .tenuis))
    | _, _ => .unchanged
  | _ => .unchanged

def attach (left right : Sounds) : Addition → Sounds × Sounds
  | .toLeft c => (left ++ [c], right)
  | .toRight c => (left, c :: right)

def augment (xs : Sounds) (x q : Phone) (ys : Sounds) : List (Sounds × Sounds) :=
  let l := xs ++ [x]
  let r := q :: ys
  match plan xs x q with
  | .unchanged => [(l, r)]
  | .optional a => [(l, r), attach l r a]
  | .required a => [attach l r a]

/-- Every output preserves both words exactly, with at most a single
attachment at their common boundary. -/
theorem exactShape (xs ys : Sounds) (x q : Phone) (z : Sounds × Sounds)
    (h : z ∈ augment xs x q ys) :
    z = (xs ++ [x], q :: ys) ∨ ∃ a, z = attach (xs ++ [x]) (q :: ys) a := by
  unfold augment at h
  cases hp : plan xs x q with
  | unchanged =>
    simp [hp] at h
    exact Or.inl h
  | optional a =>
    simp [hp] at h
    exact h.imp_right fun ha => ⟨a, ha⟩
  | required a =>
    simp [hp] at h
    exact Or.inr ⟨a, h⟩

theorem lengthBound (xs ys : Sounds) (x q : Phone) (l r : Sounds)
    (h : (l, r) ∈ augment xs x q ys) :
    l.length + r.length = xs.length + ys.length + 2 ∨
    l.length + r.length = xs.length + ys.length + 3 := by
  rcases exactShape xs ys x q (l, r) h with hb | ⟨a, ha⟩
  · simp at hb
    rcases hb with ⟨rfl, rfl⟩
    simp <;> omega
  · cases a <;> simp [attach] at ha <;>
      rcases ha with ⟨rfl, rfl⟩ <;> simp <;> omega

-- coverage: 8.3.28 | homorganicStops | Before any of the three sibilants, final ṅ and ṇ optionally take k and ṭ respectively on the left.
theorem homorganicStops (xs ys : Sounds) (s : Sibilant) :
    augment xs (.nasal .velar) (.sib s) ys =
      [(xs ++ [.nasal .velar], .sib s :: ys),
       (xs ++ [.nasal .velar, .stop .velar .tenuis], .sib s :: ys)] ∧
    augment xs (.nasal .retroflex) (.sib s) ys =
      [(xs ++ [.nasal .retroflex], .sib s :: ys),
       (xs ++ [.nasal .retroflex, .stop .retroflex .tenuis], .sib s :: ys)] := by
  simp [augment, plan, attach]

-- coverage: 8.3.29 | retroflexDhut | Final ḍ optionally gives the next dental s a right-member initial dh.
theorem retroflexDhut (xs ys : Sounds) :
    augment xs (.stop .retroflex .voiced) (.sib .dental) ys =
      [(xs ++ [.stop .retroflex .voiced], .sib .dental :: ys),
       (xs ++ [.stop .retroflex .voiced], .stop .dental .voicedAsp :: .sib .dental :: ys)] ∧
    plan xs (.stop .retroflex .voiced) (.sib .palatal) = .unchanged := by
  constructor <;> rfl

-- coverage: 8.3.30 | nasalDhut | The same right-member dh option belongs to dental n before s and is absent before ṣ.
theorem nasalDhut (xs ys : Sounds) :
    augment xs (.nasal .dental) (.sib .dental) ys =
      [(xs ++ [.nasal .dental], .sib .dental :: ys),
       (xs ++ [.nasal .dental], .stop .dental .voicedAsp :: .sib .dental :: ys)] ∧
    plan xs (.nasal .dental) (.sib .retroflex) = .unchanged := by
  constructor <;> rfl

-- coverage: 8.3.31 | nasalTuk | Before ś, dental n optionally takes a left-member final t, with the right member preserved.
theorem nasalTuk (xs ys : Sounds) :
    augment xs (.nasal .dental) (.sib .palatal) ys =
      [(xs ++ [.nasal .dental], .sib .palatal :: ys),
       (xs ++ [.nasal .dental, .stop .dental .tenuis], .sib .palatal :: ys)] := by
  simp [augment, plan, attach]

-- coverage: 8.3.32 | mandatoryNasal | Before a vowel-initial pada, only ṅ, ṇ and n after a short vowel require the matching initial nasal.
theorem mandatoryNasal (xs ys : Sounds) (x : Phone) (v : Vowel) :
    augment xs x (.vowel v) ys =
      [(xs ++ [x], x :: .vowel v :: ys)] ↔
    shortEnd xs = true ∧ (x = .nasal .velar ∨ x = .nasal .retroflex ∨ x = .nasal .dental) := by
  have hn : ngam x = true ↔
      x = .nasal .velar ∨ x = .nasal .retroflex ∨ x = .nasal .dental := by
    cases x with
    | nasal p => cases p <;> decide
    | _ => simp [ngam]
  have hd : .vowel v :: ys ≠ x :: .vowel v :: ys := by
    intro eq
    have := congrArg List.length eq
    simp at this
  rw [← hn]
  by_cases h : shortEnd xs = true ∧ ngam x = true <;>
    simp [augment, plan, attach, h, hd]

example : augment [.vowel .aa] (.nasal .velar) (.vowel .aa) [] =
    [([.vowel .aa, .nasal .velar], [.vowel .aa])] := by decide
example : augment [.vowel .a] (.nasal .labial) (.vowel .a) [] =
    [([.vowel .a, .nasal .labial], [.vowel .a])] := by decide

/-- Compose 8.3.23–27 and 8.3.28–32 at one site. Only a boundary can
receive these augments. Flatten the words after deciding the attachment. -/
def nasalContact (site : Site) (xs : Sounds) (p : Place) (q : Phone) (ys : Sounds) :
    List Sounds :=
  (nasals site xs p q ys).flatMap fun x =>
    match site with
    | .internal => [xs ++ (x :: q :: ys)]
    | .boundary .. => (augment xs x q ys).map fun pair => pair.1 ++ pair.2

/-- The same n-s window has disjoint internal (8.3.24) and external
(8.3.30) results for arbitrary surrounding sounds. -/
theorem dentalPaths (xs ys : Sounds) :
    nasalContact .internal xs .dental (.sib .dental) ys =
      [xs ++ (.anusvara :: .sib .dental :: ys)] ∧
    nasalContact ordinary xs .dental (.sib .dental) ys =
      [xs ++ (.nasal .dental :: .sib .dental :: ys),
       xs ++ (.nasal .dental :: .stop .dental .voicedAsp :: .sib .dental :: ys)] := by
  simp [nasalContact, ordinary, nasals, jhal, (nasalDhut xs ys).1]

/-! ## 8.3.33. The particle uñ after may

This is the short, unchanged pragṛhya input u, excluding the special
alternatives of u before iti. The following sounds are still available as
lookahead. The two-step example computes the m rule on the original u
before considering v, as in the Kāśikā's kim u āvapanam.
https://avg-sanskrit.org/sutras/8-3-33.html
-/

def uOptions (x : Phone) (f : Following) : List Phone :=
  match f with
  | .unj (q :: _) =>
    if mayClass x && ac q then [.vowel .u, .glide .v] else [.vowel .u]
  | _ => [f.onset]

-- coverage: 8.3.33 | unjVExactly | For short particle uñ, the v alternative requires preceding final may and a following vowel, unlike lexical u.
theorem unjVExactly (x q : Phone) (rest : Sounds) :
    (uOptions x (.unj (q :: rest)) = [.vowel .u, .glide .v] ↔
      mayClass x = true ∧ ac q = true) ∧
    uOptions x (.plain (.vowel .u) (q :: rest)) = [.vowel .u] := by
  cases hm : mayClass x <;> cases ha : ac q <;>
    simp [uOptions, Following.onset, hm, ha]

def mThenUnj (xs : Sounds) (q : Phone) (rest : Sounds) : List Sounds :=
  let f := Following.unj (q :: rest)
  let endings := nasals ordinary xs .labial f.onset (q :: rest)
  endings.flatMap fun last =>
    (uOptions last f).map fun u => xs ++ (last :: u :: q :: rest)

/-- A v produced by 8.3.33 never feeds 8.3.23 in this derivation. A v
already at the boundary would have produced anusvāra. -/
theorem noRetroactiveAnusvara (xs rest : Sounds) (v : Vowel) :
    mThenUnj xs (.vowel v) rest =
      [xs ++ (.nasal .labial :: .vowel .u :: .vowel v :: rest),
       xs ++ (.nasal .labial :: .glide .v :: .vowel v :: rest)] ∧
    nasals ordinary xs .labial (.glide .v) (.vowel v :: rest) = [.anusvara] := by
  simp [mThenUnj, ordinary, nasals, Following.onset, hal, uOptions, mayClass, ac, hOptions]

example : uOptions (.nasal .palatal) (.unj [.vowel .a]) = [.vowel .u] ∧
    uOptions (.stop .dental .voiced) (.unj [.nasal .labial]) = [.vowel .u] ∧
    uOptions (.nasal .labial) (.unj []) = [.vowel .u] := by decide

/-! ## 8.3.34–35. Default s and a two-segment exception

Only the choice at this stage is computed for a given final visarga.
Further constraints from 8.3.36 onward, and later changes to the place of
articulation of s, are outside this pass.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.34.htm
-/

def startsShar : Sounds → Bool
  | [] => false
  | x :: _ => shar x

def visargaStep : Sounds → Phone
  | [] => .visarga
  | q :: rest =>
    if khar q && !startsShar rest then .sib .dental else .visarga

-- coverage: 8.3.34 | sCondition | The local pass substitutes dental s exactly before khar without an immediately following sibilant.
theorem sCondition (q : Phone) (rest : Sounds) :
    visargaStep (q :: rest) = .sib .dental ↔
      khar q = true ∧ startsShar rest = false := by
  cases h : khar q <;> cases hs : startsShar rest <;> simp [visargaStep, h, hs]

-- coverage: 8.3.35 | sharBlocksS | With the same following khar, a second-position sibilant forces visarga where a vowel permits s.
theorem sharBlocksS (q : Phone) (s : Sibilant) (v : Vowel) (rest : Sounds)
    (h : khar q = true) :
    visargaStep (q :: .sib s :: rest) = .visarga ∧
    visargaStep (q :: .vowel v :: rest) = .sib .dental := by
  simp [visargaStep, startsShar, shar, h]

example : visargaStep [] = .visarga ∧
    visargaStep [.stop .velar .tenuis, .sib .retroflex, .vowel .u] = .visarga ∧
    visargaStep [.stop .dental .tenuis, .vowel .a] = .sib .dental ∧
    visargaStep [.stop .dental .voiced, .vowel .a] = .visarga := by decide

end Panini.Batch.B192
