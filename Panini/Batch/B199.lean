import Panini.Table

/-!
# Aṣṭādhyāyī 8.4.31–49, local alternatives in saṃhitā

Text and numbering from the pinned table, rows 3946–3964.
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

All operations act at a single supplied site. Analysed roots, boundaries,
derivational history and speech context come from the caller. Lists of
alternatives give the possible replacements at that site, before any
subsequent sandhi. There is no iteration or claim about possible final
utterances. Vowel quantities are collapsed to the representatives in
Panini.Table. Spellings used as lexical keys denote just the cited lexemes.
-/

namespace Panini.Batch.B199

abbrev Phonemes := List Sound

/-!
## 8.4.31–39, dental n and retroflex ṇ

See Kāśikā on 8.4.31–39, especially the two readings of *halaḥ*, the
restriction for sa-num bases, and the distinction of pūñ from pūṅ.
https://www.ashtadhyayi.com/kashika/33?scroll=kashika-84002
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.31.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.32.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.34.htm

The preverb and same-pada scans use just r, ṣ and an intervening
aṬ, ku or pu. This omits special interveners such as āṄ and independent
anusvāra. For the sa-num examples, a homorganic nasal is already present.
-/

def vowel (x : Sound) : Bool := decide (x ∈ decode .a 4)
def ic (x : Sound) : Bool := decide (x ∈ decode .i 4)

def transparent (x : Sound) : Bool :=
  decide (x ∈ decode .a 5 ∨ x ∈ [.k, .kh, .g, .gh, .«ṅ», .p, .ph, .b, .bh, .m])

/-- Scan left to right, forgetting a trigger across an opaque consonant. -/
def triggered (xs : Phonemes) : Bool :=
  xs.foldl (fun active x =>
    x == .r || x == .«ṣ» || (active && transparent x)) false

def pra : Phonemes := [.p, .r, .a]
def pari : Phonemes := [.p, .a, .r, .i]
def upa : Phonemes := [.u, .p, .a]

/-- One preverb, followed by another pada. A final ṣ does not transmit.
The special analysis of e.g. susarpiṣkeṇa is outside this domain.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.35.htm -/
def preverbTrigger (pre : Phonemes) : Bool :=
  pre.getLast? != some .«ṣ» && triggered pre

/-- The ordinary key [p,u] denotes pūñ. pūṅ has the same projected sounds. -/
inductive Base where
  | ordinary (key : Phonemes)
  | puNg
  deriving DecidableEq, Repr

def Base.segments : Base → Phonemes
  | .ordinary s => s
  | .puNg => [.p, .u]

/-- bhā, bhū, pūñ, kam, gam, pyāy, vep. -/
def excludedBases : List Base :=
  [.ordinary [.bh, .a], .ordinary [.bh, .u], .ordinary [.p, .u],
   .ordinary [.k, .a, .m], .ordinary [.g, .a, .m],
   .ordinary [.p, .y, .a, .y], .ordinary [.v, .e, .p]]

def consonantFirst : Phonemes → Bool
  | [] => false
  | x :: _ => !vowel x

def icPenult (xs : Phonemes) : Bool :=
  match xs.reverse with
  | _ :: penult :: _ => ic penult
  | _ => false

/-- Limited to a final velar or labial stop with its homorganic nasal.
The test uses the form at affixation, before later grade changes. -/
def nasalCluster (xs : Phonemes) : Bool :=
  match xs.reverse with
  | x :: .«ṅ» :: _ => decide (x ∈ [.k, .kh, .g, .gh])
  | x :: .m :: _ => decide (x ∈ [.p, .ph, .b, .bh])
  | _ => false

/-- Input window of 8.4.29. Direct, noncausative bases without additional
blocking segments. The final argument is the actual predecessor of kṛt n.
Only the base's contribution to transparency is inspected here. -/
def krtN (pre : Phonemes) (b : Base) (prior : Sound) : Phonemes :=
  if !preverbTrigger pre || !vowel prior || !b.segments.all transparent then [.n]
  else if b ∈ excludedBases then [.n]
  else if nasalCluster b.segments then
    if b.segments.head?.any ic then [.«ṇ»] else [.n]
  else if consonantFirst b.segments && icPenult b.segments then [.n, .«ṇ»]
  else [.«ṇ»]

-- coverage: 8.4.31 | krtOptional | Characterization of two outputs for direct kṛt n on transparent noncausative bases
theorem krtOptional (pre : Phonemes) (b : Base) (prior : Sound) :
    krtN pre b prior = [.n, .«ṇ»] ↔
    preverbTrigger pre = true ∧ vowel prior = true ∧
    b.segments.all transparent = true ∧ b ∉ excludedBases ∧
    nasalCluster b.segments = false ∧ consonantFirst b.segments = true ∧
    icPenult b.segments = true := by
  unfold krtN
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true]
  split
  · rename_i bad
    rcases bad with (h | h) | h <;> simp [h]
  · split
    · simp_all
    · split
      · split <;> simp_all
      · split <;> simp_all

/-- Contrast kup with vowel-initial īh, a-penult vap and the
consonant before n in paribhugna. -/
theorem krtContrast :
    krtN pra (.ordinary [.k, .u, .p]) .a = [.n, .«ṇ»] ∧
    krtN pra (.ordinary [.i, .h]) .a = [.«ṇ»] ∧
    krtN pari (.ordinary [.v, .a, .p]) .a = [.«ṇ»] ∧
    krtN pari (.ordinary [.bh, .u, .g]) .g = [.n] := by decide

-- coverage: 8.4.32 | nasalRestriction | iC onset determines the sole output in eligible velar or labial nasal clusters
theorem nasalRestriction (pre : Phonemes) (b : Base) (prior : Sound)
    (h : preverbTrigger pre = true) (v : vowel prior = true)
    (t : b.segments.all transparent = true) (ex : b ∉ excludedBases)
    (c : nasalCluster b.segments = true) :
    krtN pre b prior = [if b.segments.head?.any ic then .«ṇ» else .n] := by
  simp [krtN, h, v, t, ex, c]
  split <;> rfl

/-- Preṅkhaṇa, prombhaṇa, but pramaṅgana. Only the affix nasal is output. -/
theorem augmentedExamples :
    krtN pra (.ordinary [.i, .«ṅ», .kh]) .a = [.«ṇ»] ∧
    krtN pra (.ordinary [.u, .m, .bh]) .a = [.«ṇ»] ∧
    krtN pra (.ordinary [.m, .a, .«ṅ», .g]) .a = [.n] := by decide

-- coverage: 8.4.34 | krtExclusions | All seven lexical exclusions override the productive path and distinguish pūñ from pūṅ
theorem krtExclusions (pre : Phonemes) (prior : Sound) :
    (∀ b ∈ excludedBases, krtN pre b prior = [.n]) ∧
    krtN pra (.ordinary [.p, .u]) .a ≠ krtN pra .puNg .a ∧
    krtN pari (.ordinary [.v, .e, .p]) .a = [.n] := by
  refine ⟨?_, by decide⟩
  intro b hb
  simp [krtN, hb]

-- coverage: 8.4.35 | finalSsa | A preverb ending in ṣ blocks kṛt retroflexion even with a transparent base
theorem finalSsa (xs : Phonemes) (b : Base) (prior : Sound) :
    krtN (xs ++ [.«ṣ»]) b prior = [.n] ∧
    krtN [.n, .i, .«ṣ»] (.ordinary [.p, .a]) .a = [.n] ∧
    preverbTrigger [.n, .i, .r] = true := by
  refine ⟨?_, by decide⟩
  simp [krtN, preverbTrigger]

/-!
The next operation targets root-initial n instead of an affix. For the
three lexical options use the Kaumudī's kṛt reading. For naś record all
attested root-final sounds of the derivation, including intermediate ṣ.
The middle list contains complete independent words, excluding taddhita
environments, intervening āṄ and special compounds.
https://ashtadhyayi.com/sutraani/8.4.33
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.36.htm
https://sanskritvidya.com/panini/8/4/38
-/

inductive InitialN where
  | nims | niks | nind | ni
  | nash (finalHistory : Phonemes)
  deriving DecidableEq, Repr

def initialN (pre : Phonemes) (middle : List Phonemes)
    (root : InitialN) (beforeKrt : Bool) : Phonemes :=
  if !middle.isEmpty || !preverbTrigger pre then [.n]
  else match root with
    | .nims | .niks | .nind => if beforeKrt then [.n, .«ṇ»] else [.«ṇ»]
    | .ni => [.«ṇ»]
    | .nash history => if .«ṣ» ∈ history then [.n] else [.«ṇ»]

-- coverage: 8.4.33 | optionalInitial | The root onset can vary precisely for niṃs, nikṣ, nind before kṛt in this five-root domain
theorem optionalInitial (pre : Phonemes) (r : InitialN) (k : Bool)
    (h : preverbTrigger pre = true) :
    initialN pre [] r k = [.n, .«ṇ»] ↔
    (r = .nims ∨ r = .niks ∨ r = .nind) ∧ k = true := by
  cases r <;> cases k <;> simp [initialN, h] <;> split <;> decide

-- coverage: 8.4.36 | nashHistory | Root naś retains dental n also when a former final ṣ is later displaced
theorem nashHistory (past : Phonemes) (current : Sound) (k : Bool) :
    initialN pra [] (.nash (past ++ [current])) k = [.n] ↔
    .«ṣ» ∈ past ∨ current = .«ṣ» := by
  have h : preverbTrigger pra = true := by decide
  by_cases hs : .«ṣ» ∈ past <;> simp [initialN, h, hs, eq_comm]
  by_cases hc : current = .«ṣ» <;> simp [hc]

theorem nashContrasts :
    initialN pari [] (.nash [.«ś», .«ṣ»]) true = [.n] ∧
    initialN pra [] (.nash [.«ś», .«ṣ», .k]) false = [.n] ∧
    initialN pra [] (.nash [.«ś»]) false = [.«ṇ»] := by decide

-- coverage: 8.4.38 | interveningWord | One or more independent intervening padas interrupt the preverb action on the sampled roots
theorem interveningWord (pre w : Phonemes) (ws : List Phonemes) (r : InitialN) (k : Bool) :
    initialN pre (w :: ws) r k = [.n] ∧
    initialN pra [] .ni false = [.«ṇ»] ∧
    initialN pra [[.g, .a, .m]] .ni false = [.n] := by
  exact ⟨by simp [initialN], by decide⟩

/-- Ordinary intra-pada n with one lexical exception, the literal
kṣubhnā- stem. Its right argument is the rest of the same word.
https://sanskritvidya.com/panini/8/4/37
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.4.39.htm
Other members of the gaṇa are outside this operation. -/
def internalN (left right : Phonemes) : Sound :=
  if right.isEmpty || !triggered left then .n
  else if left = [.k, .«ṣ», .u, .bh] ∧ right.head? = some .a then .n
  else .«ṇ»

-- coverage: 8.4.37 | finalTarget | Word-final n stays dental even following a transparent trigger path
theorem finalTarget (left : Phonemes) :
    internalN left [] = .n ∧
    internalN [.r, .a, .m, .a] [.a, .m] = .«ṇ» := by
  exact ⟨by simp [internalN], by decide⟩

-- coverage: 8.4.39 | kshubhna | The literal kṣubhnā stem blocks the scan whereas kṣobhana does not
theorem kshubhna (ending : Phonemes) :
    triggered [.k, .«ṣ», .u, .bh] = true ∧
    internalN [.k, .«ṣ», .u, .bh] (.a :: ending) = .n ∧
    internalN [.k, .«ṣ», .o, .bh, .a] (.a :: ending) = .«ṇ» := by
  exact ⟨by decide, rfl, rfl⟩

/-!
## 8.4.40–45, place assimilation and nasal substitution

Kāśikā ad 8.4.40–45 and Vasu ad 8.4.40.
https://brijs.github.io/ashtadhyayi-explorer/sutra/8.4.40/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.41.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.42.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.43.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.44.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.45.htm

The contact model covers a single ordered pair in the three relevant
series. It does not propagate through longer clusters. Only the explicit
nām exception in 8.4.42 is included, excluding the vārttika additions
navati and nagarī. No voicing or aspiration changes are performed.
-/

inductive Coronal where
  | dental | palatal | retroflex
  deriving DecidableEq, Repr

inductive Place where
  | velar | coronal (c : Coronal) | labial
  deriving DecidableEq, Repr

inductive Rank where
  | first | second | third | fourth | nasal
  deriving DecidableEq, Repr

/-- Articulatory correspondence within the five vargas. -/
def stopAt (place : Place) (rank : Rank) : Sound :=
  match place, rank with
  | .velar, .first => .k
  | .velar, .second => .kh
  | .velar, .third => .g
  | .velar, .fourth => .gh
  | .velar, .nasal => .«ṅ»
  | .coronal .palatal, .first => .c
  | .coronal .palatal, .second => .ch
  | .coronal .palatal, .third => .j
  | .coronal .palatal, .fourth => .jh
  | .coronal .palatal, .nasal => .«ñ»
  | .coronal .retroflex, .first => .«ṭ»
  | .coronal .retroflex, .second => .«ṭh»
  | .coronal .retroflex, .third => .«ḍ»
  | .coronal .retroflex, .fourth => .«ḍh»
  | .coronal .retroflex, .nasal => .«ṇ»
  | .coronal .dental, .first => .t
  | .coronal .dental, .second => .th
  | .coronal .dental, .third => .d
  | .coronal .dental, .fourth => .dh
  | .coronal .dental, .nasal => .n
  | .labial, .first => .p
  | .labial, .second => .ph
  | .labial, .third => .b
  | .labial, .fourth => .bh
  | .labial, .nasal => .m

inductive Member where
  | stop (rank : Rank)
  | sib
  deriving DecidableEq, Repr

def emit : Coronal → Member → Sound
  | c, .stop r => stopAt (.coronal c) r
  | .dental, .sib => .s
  | .palatal, .sib => .«ś»
  | .retroflex, .sib => .«ṣ»

inductive Seam where
  | internal | word | beforeNam
  deriving DecidableEq, Repr

/-- At a word boundary only the nasal starting the analysed suffix nām
counts as the exception. The two directional sibilant vetoes affect only
a varga target. A sibilant can consequently still assimilate here. -/
def contact (j : Seam) (p : Coronal) (x : Member) (q : Coronal) (y : Member) :
    Sound × Sound :=
  let unchanged := (emit p x, emit q y)
  let pal := (emit .palatal x, emit .palatal y)
  let ret := (emit .retroflex x, emit .retroflex y)
  match p, q with
  | .dental, .palatal => pal
  | .palatal, .dental =>
    if x = .sib ∧ y ≠ .sib then unchanged else pal
  | .dental, .retroflex =>
    if x ≠ .sib ∧ y = .sib then unchanged else ret
  | .retroflex, .dental =>
    if x ≠ .sib ∧ j ≠ .internal ∧ ¬(j = .beforeNam ∧ y = .stop .nasal)
    then unchanged else ret
  | _, _ => unchanged

-- coverage: 8.4.40 | palatalAgreement | All six dental members take the corresponding palatal before ś or cu and after cu
theorem palatalAgreement (j : Seam) (x y : Member) (r : Rank) :
    contact j .dental x .palatal y = (emit .palatal x, emit .palatal y) ∧
    contact j .palatal (.stop r) .dental x =
      (stopAt (.coronal .palatal) r, emit .palatal x) := by
  simp [contact, emit]

-- coverage: 8.4.41 | retroflexAgreement | All six dental members assimilate before ṭu and after internal ṣ or ṭu
theorem retroflexAgreement (j : Seam) (x y : Member) (r : Rank) :
    contact j .dental x .retroflex (.stop r) =
      (emit .retroflex x, stopAt (.coronal .retroflex) r) ∧
    contact .internal .retroflex y .dental x =
      (emit .retroflex y, emit .retroflex x) := by
  simp [contact, emit]

-- coverage: 8.4.42 | finalRetroflex | Final ṭu leaves a following dental intact except for the nasal of nām
theorem finalRetroflex (r : Rank) (y : Member) :
    contact .word .retroflex (.stop r) .dental y =
      (stopAt (.coronal .retroflex) r, emit .dental y) ∧
    contact .beforeNam .retroflex (.stop r) .dental (.stop .nasal) =
      (stopAt (.coronal .retroflex) r, .«ṇ») ∧
    contact .word .retroflex .sib .dental y =
      (.«ṣ», emit .retroflex y) := by
  simp [contact, emit, stopAt]

-- coverage: 8.4.43 | beforeSsa | Dental varga retained before ṣ while s still assimilates
theorem beforeSsa (j : Seam) (r : Rank) :
    contact j .dental (.stop r) .retroflex .sib =
      (stopAt (.coronal .dental) r, .«ṣ») ∧
    contact j .dental .sib .retroflex .sib = (.«ṣ», .«ṣ») := by
  simp [contact, emit]

-- coverage: 8.4.44 | afterSha | Dental varga retained after ś while s still assimilates
theorem afterSha (j : Seam) (r : Rank) :
    contact j .palatal .sib .dental (.stop r) =
      (.«ś», stopAt (.coronal .dental) r) ∧
    contact j .palatal .sib .dental .sib = (.«ś», .«ś») := by
  simp [contact, emit]

/-- For a single pair assimilation never changes both sounds. -/
theorem oneSided (j : Seam) (p q : Coronal) (x y : Member) :
    (contact j p x q y).1 = emit p x ∨ (contact j p x q y).2 = emit q y := by
  cases p <;> cases q <;> simp [contact] <;> split <;> simp

theorem directionalExamples :
    contact .internal .palatal .sib .dental (.stop .nasal) = (.«ś», .n) ∧
    contact .internal .dental (.stop .nasal) .palatal .sib = (.«ñ», .«ś») ∧
    contact .word .dental (.stop .first) .retroflex .sib = (.t, .«ṣ») ∧
    contact .internal .retroflex .sib .dental (.stop .first) = (.«ṣ», .«ṭ») ∧
    contact .beforeNam .retroflex (.stop .nasal) .dental (.stop .nasal) =
      (.«ṇ», .«ṇ») := by decide

/-- Ordinary external sandhi with an oral varga stop at the end of
the first word. Excludes suffixal nasals and nasalized semivowels.
The nasal place comes from the target, not the triggering sound. -/
def nasalChoices (wordEnd : Bool) (p : Place) (r : Rank) (next : Sound) : Phonemes :=
  let x := stopAt p r
  if wordEnd = true ∧ r ≠ .nasal ∧ next ∈ decode .«ñ» 7
  then [x, stopAt p .nasal] else [x]

-- coverage: 8.4.45 | nasalAlternation | Exact condition for both stop and homorganic nasal options in ordinary external sandhi
theorem nasalAlternation (wordEnd : Bool) (p : Place) (r : Rank) (next : Sound) :
    nasalChoices wordEnd p r next = [stopAt p r, stopAt p .nasal] ↔
    wordEnd = true ∧ r ≠ .nasal ∧ next ∈ [.«ñ», .m, .«ṅ», .«ṇ», .n] := by
  have eq : decode .«ñ» 7 = [.«ñ», .m, .«ṅ», .«ṇ», .n] := by decide
  unfold nasalChoices
  rw [eq]
  split <;> simp_all

theorem nasalExamples :
    nasalChoices true .velar .third .n = [.g, .«ṅ»] ∧
    nasalChoices true .labial .third .n = [.b, .m] ∧
    nasalChoices false (.coronal .dental) .third .m = [.d] ∧
    nasalChoices true .velar .third .a = [.g] := by decide

/-!
## 8.4.46–49, local doubling and its two prohibitions

Kāśikā ad 8.4.46–49, e.g. arkka, brahmma, putrādinī, karṣati.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.46.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.47.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.48.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.49.htm

Require an explicit right neighbour, excluding pause. Use the ordinary
optional reading for both triggers. Restrict 8.4.48 to the exact word
putrādinī with semantic use supplied separately. No vārttika extensions,
subsequent teacher-specific restrictions or post-copy changes in aspiration.
-/

inductive Speech where
  | literal | invective
  deriving DecidableEq, Repr

/-- The argument begins with the sound immediately before the target. -/
def followsRH : Phonemes → Bool
  | rh :: prev :: _ => decide (rh = .r ∨ rh = .h) && vowel prev
  | _ => false

def gemination (speech : Speech) (left : Phonemes) (x next : Sound)
    (rest : Phonemes) : List Phonemes :=
  if x ∈ decode .y 13 ∧
    (followsRH left.reverse = true ∨
      (left.getLast?.any vowel = true ∧ vowel next = false)) ∧
    ¬(speech = .invective ∧ left = [.p, .u] ∧ x = .t ∧
      next = .r ∧ rest = [.a, .d, .i, .n, .i]) ∧
    ¬(x ∈ decode .«ś» 13 ∧ vowel next = true)
  then [[x], [x, x]]
  else [[x]]

-- coverage: 8.4.46 | afterRh | A vowel followed by r or h licenses both realizations of yaR outside the two vetoes
theorem afterRh (ls rs : Phonemes) (vow rh x next : Sound)
    (hv : vowel vow = true) (hr : rh = .r ∨ rh = .h)
    (hx : x ∈ decode .y 13) (hs : x ∉ decode .«ś» 13 ∨ vowel next = false) :
    gemination .literal (ls ++ [vow, rh]) x next rs = [[x], [x, x]] := by
  rcases hr with rfl | rfl <;> rcases hs with h | h <;>
    simp [gemination, followsRH, hv, hx, h]

-- coverage: 8.4.47 | betweenVowelAndConsonant | Every yaR directly after a vowel and before a consonant admits two lengths in literal speech
theorem betweenVowelAndConsonant (ls rs : Phonemes) (vow x next : Sound)
    (hv : vowel vow = true) (hx : x ∈ decode .y 13) (hc : vowel next = false) :
    gemination .literal (ls ++ [vow]) x next rs = [[x], [x, x]] := by
  simp [gemination, hv, hx, hc]

-- coverage: 8.4.48 | putradini | The t of putrādinī loses just the doubled variant in invective
theorem putradini (speech : Speech) :
    gemination speech [.p, .u] .t .r [.a, .d, .i, .n, .i] =
      (if speech = .invective then [[.t]] else [[.t], [.t, .t]]) ∧
    gemination speech [.p, .u] .t .r [.a] = [[.t], [.t, .t]] := by
  cases speech <;> decide

-- coverage: 8.4.49 | sibilantVeto | All three śaR sibilants resist doubling before a vowel even after vowel plus r or h
theorem sibilantVeto (speech : Speech) (ls rs : Phonemes) (x next : Sound)
    (hx : x ∈ decode .«ś» 13) (hv : vowel next = true) :
    gemination speech ls x next rs = [[x]] := by
  simp [gemination, hx, hv]

/-- The alternatives are spliced into their original environment. -/
def realizations (speech : Speech) (ls : Phonemes) (x next : Sound)
    (rs : Phonemes) : List Phonemes :=
  (gemination speech ls x next rs).map fun middle => ls ++ middle ++ next :: rs

theorem onlyOneCopy (speech : Speech) (ls rs : Phonemes) (x next : Sound)
    (out : Phonemes) (h : out ∈ realizations speech ls x next rs) :
    out = ls ++ [x] ++ next :: rs ∨ out = ls ++ [x, x] ++ next :: rs := by
  unfold realizations gemination at h
  split at h
  · simpa using h
  · left
    simpa using h

theorem doublingExamples :
    realizations .literal [.a, .r] .k .a [] =
      [[.a, .r, .k, .a], [.a, .r, .k, .k, .a]] ∧
    gemination .literal [.b, .r, .a, .h] .m .a [] = [[.m], [.m, .m]] ∧
    gemination .literal [.d, .a] .dh .y [.a, .t, .r, .a] = [[.dh], [.dh, .dh]] ∧
    gemination .literal [.k, .a, .r] .«ṣ» .a [.t, .i] = [[.«ṣ»]] ∧
    gemination .literal [.d, .a, .r] .«ś» .y [.a, .t, .e] =
      [[.«ś»], [.«ś», .«ś»]] ∧
    gemination .literal [.a] .h .m [.a] = [[.h]] ∧
    gemination .literal [.s] .m .i [.t, .a, .m] = [[.m]] := by decide

end Panini.Batch.B199
