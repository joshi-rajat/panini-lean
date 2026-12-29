import Panini.Table

/-!
# Aṣṭādhyāyī 6.1.61–80, local changes at analysed boundaries

The readings, contrasts and illustrative stems below follow the Kāśikāvṛtti
on these sūtras, particularly its ordering at 6.1.66, the distinction
between 6.1.68 and 69, and the restriction to roots at 6.1.80.

* https://sa.wikisource.org/wiki/काशिका/षष्ठोऽध्यायः/प्रथमः_पादः
* https://avg-sanskrit.org/sutras/6-1-61.html
* https://sanskritvidya.com/panini/6/1/63
* https://avg-sanskrit.org/sutras/6-1-68.html
* https://avg-sanskrit.org/sutras/6-1-69.html
* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.71/

Inputs are segmented, with indicatory letters already separated. Results
are local intermediate forms. These functions do not settle conflicts
with rules outside this range, derive markers or infer lexical identity.
Quantity is explicit, accent and pluta are excluded. In particular t from
tuk is retained before ch, before any palatalization.
-/

namespace Panini.Batch.B126

inductive Phone where
  | p (sound : Sound)
  | aa | ii | uu | rr
  deriving DecidableEq, Repr

abbrev Form := List Phone

def Phone.radical : Phone → Sound
  | .p sound => sound
  | .aa => .a
  | .ii => .i
  | .uu => .u
  | .rr => .«ṛ»

def Phone.vowel (x : Phone) : Bool := (decode .a 4).contains x.radical
def Phone.hal (x : Phone) : Bool := (decode .h 14).contains x.radical
def Phone.valConsonant (x : Phone) : Bool := (decode .v 14).contains x.radical

def Phone.short : Phone → Bool
  | .p sound => (decode .a 2).contains sound
  | _ => false

def Phone.long : Phone → Bool
  | .p sound => (decode .e 4).contains sound
  | _ => true

theorem vowel_quantity (x : Phone) :
    x.vowel = (x.short || x.long) ∧ (x.short && x.long) = false := by
  cases x with
  | p sound => cases sound <;> decide
  | _ => decide

inductive Family where
  | taddhita | krt | other
  deriving DecidableEq, Repr

structure Affix where
  family : Family
  markers : List Sound
  body : Form
  deriving DecidableEq, Repr

/-! ## Nominal stems

For 61–62 the caller isolates the final member śiras, with the affix
immediately following. The special alternative for hair discussed in the
vārttika and intervening elided affixes are outside this model.
-/

def shiras : Form := [.p .«ś», .p .i, .p .r, .p .a, .p .s]
def shiirsha : Form := [.p .«ś», .ii, .p .r, .p .«ṣ», .p .a]
def shiirshan : Form := shiirsha ++ [.p .n]

def shirasBefore (aff : Affix) : Form :=
  if aff.family = .taddhita then
    if aff.body.head? = some (.p .y) then shiirshan
    else if aff.body.head?.any Phone.vowel then shiirsha else shiras
  else shiras

-- coverage: 6.1.61 | shiras_y_iff | Immediate y-initial taddhita after ordinary śiras selects śīrṣan.
theorem shiras_y_iff (aff : Affix) :
    shirasBefore aff = shiirshan ↔
      aff.family = .taddhita ∧ aff.body.head? = some (.p .y) := by
  unfold shirasBefore
  split
  · split
    · simp_all
    · split <;> simp_all [shiras, shiirshan, shiirsha]
  · simp_all [shiras, shiirshan, shiirsha]

-- coverage: 6.1.62 | shiras_vowel_iff | A vowel-initial taddhita after śiras selects śīrṣa without final n.
theorem shiras_vowel_iff (aff : Affix) :
    shirasBefore aff = shiirsha ↔
      aff.family = .taddhita ∧ aff.body.head?.any Phone.vowel = true := by
  have hy : Phone.vowel (.p .y) = false := by decide
  unfold shirasBefore
  split
  · split
    · simp_all [shiirshan, shiirsha]
    · split <;> simp_all [shiras, shiirsha]
  · simp_all [shiras, shiirsha]

/-! The lexical keys in 63 are citation stems, in the order of the Kāśikā.
We follow its āsana reading and optional interpretation in the ordinary
śas-through-sup interval. We leave out extended Vedic uses. Case and
number are zero-based in the seven-by-three sup table. -/

def weakStem : String → Option String
  | "pāda" => some "pad"
  | "danta" => some "dat"
  | "nāsikā" => some "nas"
  | "māsa" => some "mās"
  | "hṛdaya" => some "hṛd"
  | "niśā" => some "niś"
  | "asṛj" => some "asan"
  | "yūṣa" => some "yūṣan"
  | "doṣa" => some "doṣan"
  | "yakṛt" => some "yakan"
  | "śakṛt" => some "śakan"
  | "udaka" => some "udan"
  | "āsana" => some "āsan"
  | _ => none

def supStems (stem : String) (k : Fin 7) (n : Fin 3) : List String :=
  stem :: (if 5 ≤ 3 * k.val + n.val then (weakStem stem).toList else [])

-- coverage: 6.1.63 | sup_stems_iff | Optional lexical substitutions at accusative plural and all slots in cases three to seven.
theorem sup_stems_iff (stem candidate : String) (k : Fin 7) (n : Fin 3) :
    candidate ∈ supStems stem k n ↔ candidate = stem ∨
      ((k.val = 1 ∧ n.val = 2) ∨ 2 ≤ k.val) ∧ weakStem stem = some candidate := by
  have h : 5 ≤ 3 * k.val + n.val ↔ (k.val = 1 ∧ n.val = 2) ∨ 2 ≤ k.val := by omega
  by_cases hslot : 5 ≤ 3 * k.val + n.val <;> simp [supStems, ← h, hslot]

theorem sup_boundaries :
    supStems "pāda" 1 1 = ["pāda"] ∧ supStems "pāda" 1 2 = ["pāda", "pad"] ∧
    supStems "hṛdaya" 6 2 = ["hṛdaya", "hṛd"] ∧
    supStems "deva" 6 2 = ["deva"] := by decide

/-! ## Root initials and elisions

64–65 use root spellings in upadeśa after marker removal. Exclude
denominatives and the two specific 64 exceptions in the Kāśikā.
-/

inductive Source where
  | lexicalRoot | denominative | nonRoot
  deriving DecidableEq, Repr

def sthiv : Form := [.p .«ṣ», .p .«ṭh», .p .i, .p .v]
def svask : Form := [.p .«ṣ», .p .v, .p .a, .p .«ṣ», .p .k]

def dentalHead : Form → Form
  | .p .«ṣ» :: xs => .p .s :: xs
  | .p .«ṇ» :: xs => .p .n :: xs
  | xs => xs

def rootStart (source : Source) (xs : Form) : Form :=
  if source = .lexicalRoot ∧ xs ≠ sthiv ∧ xs ≠ svask then dentalHead xs else xs

-- coverage: 6.1.64 | initial_sibilant | Initial ṣ becomes s only for a primary root, with ṣṭhiv and ṣvaṣk excluded.
theorem initial_sibilant (source : Source) (xs : Form) :
    rootStart source (.p .«ṣ» :: xs) = .p .s :: xs ↔
      source = .lexicalRoot ∧ .p .«ṣ» :: xs ≠ sthiv ∧ .p .«ṣ» :: xs ≠ svask := by
  unfold rootStart
  split <;> simp_all [dentalHead] <;> assumption

-- coverage: 6.1.65 | initial_nasal | Initial ṇ becomes n in a primary root, preserving its entire tail.
theorem initial_nasal (source : Source) (xs : Form) :
    rootStart source (.p .«ṇ» :: xs) = .p .n :: xs ↔ source = .lexicalRoot := by
  cases source <;> simp [rootStart, dentalHead, sthiv, svask]

theorem rootStart_idempotent (source : Source) (xs : Form) :
    rootStart source (rootStart source xs) = rootStart source xs := by
  have hd : dentalHead (dentalHead xs) = dentalHead xs := by
    match xs with
    | [] => rfl
    | .p sound :: _ => cases sound <;> rfl
    | .aa :: _ | .ii :: _ | .uu :: _ | .rr :: _ => rfl
  by_cases h : source = .lexicalRoot ∧ xs ≠ sthiv ∧ xs ≠ svask
  · simp only [rootStart, if_pos h]
    split
    · exact hd
    · rfl
  · simp [rootStart, h]

theorem root_exclusions :
    rootStart .lexicalRoot sthiv = sthiv ∧
    rootStart .lexicalRoot svask = svask ∧
    rootStart .lexicalRoot [.p .a, .p .«ṇ»] = [.p .a, .p .«ṇ»] ∧
    rootStart .denominative [.p .«ṣ», .p .a] = [.p .«ṣ», .p .a] := by decide

/-- Final sound of the left stem at an affix boundary. Initial clusters
such as in vraśc are outside this position. -/
def glideResidue (x : Phone) (right : Form) : Form :=
  if (x = .p .v ∨ x = .p .y) ∧ right.head?.any Phone.valConsonant then [] else [x]

-- coverage: 6.1.66 | glide_deletion_iff | Stem-final v or y drops before the decoded vaL interval, including v but excluding y.
theorem glide_deletion_iff (x : Phone) (right : Form) :
    glideResidue x right = [] ↔
      (x = .p .v ∨ x = .p .y) ∧
      ∃ y ys, right = y :: ys ∧ y.radical ∈ decode .v 14 := by
  cases right <;> simp [glideResidue, Phone.valConsonant]

/-- The right input here is the pronounced residue of a vi-family suffix.
The i in vi may be merely for recitation or actually present. -/
def viResidue (right : Form) : Form := if right = [.p .v] then [] else right

def withVi (pre : Form) (x : Phone) (right : Form) : Form :=
  pre ++ (glideResidue x right ++ viResidue right)

-- coverage: 6.1.67 | vi_order | A singleton vi-family v disappears after triggering 66, while overt vi survives.
theorem vi_order (pre : Form) :
    withVi pre (.p .y) [.p .v] = pre ∧
    withVi pre (.p .y) [.p .v, .p .i] = pre ++ [.p .v, .p .i] ∧
    withVi pre (.p .y) [.p .v] ≠ pre ++ glideResidue (.p .y) (viResidue [.p .v]) := by
  have hv : Phone.valConsonant (.p .v) = true := by decide
  simp [withVi, glideResidue, viResidue, hv]

theorem before_y (x : Phone) (xs : Form) : glideResidue x (.p .y :: xs) = [x] := by
  have hy : Phone.valConsonant (.p .y) = false := by decide
  simp [glideResidue, hy]

/-! ## Inflectional elisions

The label of the original ending is kept apart from its remaining sounds.
For a feminine ending, 68 checks both the suffix family and the long
vowel still present. The verbal endings have the consonant-final case
only. The aorist marker sic is separate from the personal ending si.
-/

inductive Feminine where
  | ngi | aap | neither
  deriving DecidableEq, Repr

inductive Ending where
  | su | ti | si | sic | other
  deriving DecidableEq, Repr

def hostForEnding (x : Phone) (family : Feminine) : Ending → Bool
  | .su => x.hal || (family == .ngi && x == .ii) || (family == .aap && x == .aa)
  | .ti | .si => x.hal
  | _ => false

def endingResidue (x : Phone) (f : Feminine) (e : Ending) (body : Form) : Form :=
  if hostForEnding x f e && body.head?.any Phone.hal && body.length == 1 then []
  else body

-- coverage: 6.1.68 | ending_loss_iff | Single consonant of su, ti, si after consonants, plus su after long feminine ṅī or āp.
theorem ending_loss_iff (x : Phone) (f : Feminine) (e : Ending) (c : Phone) (cs : Form) :
    endingResidue x f e (c :: cs) = [] ↔
      ((e = .su ∧ (x.hal = true ∨ (f = .ngi ∧ x = .ii) ∨ (f = .aap ∧ x = .aa))) ∨
       ((e = .ti ∨ e = .si) ∧ x.hal = true)) ∧ c.hal = true ∧ cs = [] := by
  cases e <;> simp [endingResidue, hostForEnding, or_assoc, and_assoc]

theorem ending_contrasts :
    endingResidue .ii .ngi .su [.p .s] = [] ∧
    endingResidue .ii .neither .su [.p .s] = [.p .s] ∧
    endingResidue (.p .i) .ngi .su [.p .s] = [.p .s] ∧
    endingResidue (.p .r) .neither .ti [.p .t] = [] ∧
    endingResidue (.p .r) .neither .ti [.p .t, .p .i] = [.p .t, .p .i] ∧
    endingResidue (.p .r) .neither .sic [.p .s] = [.p .s] := by decide

/-- The consonant adjacent to the stem must belong to the sambuddhi.
There is no extra length-one test here. The tail is copied through. -/
def vocativeResidue (voc : Bool) (x c : Phone) (rest : Form) : Form :=
  if voc && ((decode .e 3).contains x.radical || x.short) && c.hal then rest
  else c :: rest

-- coverage: 6.1.69 | vocative_loss_iff | Delete an adjacent vocative consonant after e, o or a short vowel without testing suffix length.
theorem vocative_loss_iff (voc : Bool) (x c : Phone) (rest : Form) :
    vocativeResidue voc x c rest = rest ↔
      voc = true ∧ (x.radical ∈ decode .e 3 ∨ x.short = true) ∧ c.hal = true := by
  have h : c :: rest ≠ rest := by
    intro he
    have := congrArg List.length he
    simp at this
  simp [vocativeResidue, h, and_assoc]

theorem vocative_contrasts :
    vocativeResidue true (.p .e) (.p .s) [] = [] ∧
    vocativeResidue false (.p .e) (.p .s) [] = [.p .s] ∧
    vocativeResidue true (.p .a) (.p .m) [] = [] ∧
    vocativeResidue true (.p .ai) (.p .s) [] = [.p .s] := by decide

/-! Bahulam is modeled only for the two Kāśikā illustrations kṣetra
and vana. The output is the immediate stem plus the residue of śi
(i after removing its marker). The further lengthening and num of the
attested forms are separate operations. -/

inductive NeuterExample where
  | field | forest
  deriving DecidableEq, Repr

def NeuterExample.stem : NeuterExample → Form
  | .field => [.p .k, .p .«ṣ», .p .e, .p .t, .p .r, .p .a]
  | .forest => [.p .v, .p .a, .p .n, .p .a]

def shiForms (vedic : Bool) (noun : NeuterExample) : List Form :=
  (noun.stem ++ [.p .i]) :: (if vedic then [noun.stem] else [])

-- coverage: 6.1.70 | shi_alternatives | For kṣetra and vana before neuter plural śi, Vedic usage permits both loss and retention.
theorem shi_alternatives (vedic : Bool) (noun : NeuterExample) (out : Form) :
    out ∈ shiForms vedic noun ↔
      out = noun.stem ++ [.p .i] ∨ (vedic = true ∧ out = noun.stem) := by
  cases vedic <;> simp [shiForms]

theorem bare_neuter_iff (vedic : Bool) (noun : NeuterExample) :
    noun.stem ∈ shiForms vedic noun ↔ vedic = true := by
  have h : noun.stem ≠ noun.stem ++ [.p .i] := by
    intro he
    have := congrArg List.length he
    simp at this
  simp [shi_alternatives, h]

/-! ## Affix-conditioned tuk

The left sound is the final sound of a root at this derivational stage.
The augment is attached to that root, distinct from the affix residue.
-/

def beforeKrt (pre : Form) (x : Phone) (aff : Affix) : Form :=
  if x.short && aff.family == .krt && aff.markers.contains .p then
    pre ++ [x, .p .t]
  else pre ++ [x]

-- coverage: 6.1.71 | krt_tuk_iff | Insert t after a short root-final vowel precisely for a kṛt with p among its markers.
theorem krt_tuk_iff (pre : Form) (x : Phone) (aff : Affix) :
    beforeKrt pre x aff = pre ++ [x, .p .t] ↔
      x.short = true ∧ aff.family = .krt ∧ Sound.p ∈ aff.markers := by
  simp [beforeKrt, and_assoc]

/-- Final cit in agnicit. The p of kvip conditions tuk even though the
entire pronounced suffix v is independently lost by 67. -/
theorem cit_with_kvip (pre : Form) :
    let kvip : Affix := ⟨.krt, [.k, .p], [.p .v]⟩
    beforeKrt (pre ++ [.p .c]) (.p .i) kvip ++ viResidue kvip.body =
      pre ++ [.p .c, .p .i, .p .t] := by
  have hi : Phone.short (.p .i) = true := by decide
  simp [beforeKrt, viResidue, hi]

/-! ## One saṃhitā junction

The two sounds at a nonempty junction are explicit, and the rest of
each side is copied. Āṅ and māṅ here are the marked particles with
final ā, including prohibitive māṅ. Unmarked homophones use wordEnd.
An affix occurrence has a numerical identity. For a root the source of
its vowel is recorded independently, so that the very same suffix can
be distinguished from another occurrence of a similar suffix.

The operation considers only 73–80. It gives the candidates before
later rules, including savarṇa lengthening and pūrvarūpa, and assumes
no pragṛhya blocking or special Vedic exception.
-/

inductive Edge where
  | internal | wordEnd | aang | maang
  deriving DecidableEq, Repr

inductive VowelOrigin where
  | nominal
  | root (cause : Option Nat)
  deriving DecidableEq, Repr

structure Contact where
  edge : Edge
  origin : VowelOrigin
  affix : Option Nat
  deriving DecidableEq, Repr

def Edge.optionalTuk (x : Phone) : Edge → Bool
  | .internal => false
  | .wordEnd => true
  | .aang | .maang => x != .aa

def beforeCh (edge : Edge) (x : Phone) : List Form :=
  if x.short then [[x, .p .t]]
  else if x.long then
    if edge.optionalTuk x then [[x], [x, .p .t]] else [[x, .p .t]]
  else [[x]]

/-- The common ec replacements for 78 and 79. The empty list means
this mapping has no entry for the given sound. -/
def ecExpansion : Sound → Form
  | .e => [.p .a, .p .y]
  | .o => [.p .a, .p .v]
  | .ai => [.aa, .p .y]
  | .au => [.aa, .p .v]
  | _ => []

def beforeVowel (x : Phone) : Form :=
  match x.radical with
  | .i => [.p .y]
  | .u => [.p .v]
  | .«ṛ» => [.p .r]
  | .«ḷ» => [.p .l]
  | sound => if (ecExpansion sound).isEmpty then [x] else ecExpansion sound

def Contact.affixMatches (ctx : Contact) : Bool :=
  match ctx.affix, ctx.origin with
  | none, _ => false
  | some _, .nominal => true
  | some idx, .root cause => cause == some idx

def beforeY (ctx : Contact) (x : Phone) : Form :=
  let replacement := ecExpansion x.radical
  if replacement.getLast? = some (.p .v) ∧ ctx.affixMatches then replacement
  else [x]

def junction (samhita : Bool) (ctx : Contact) (pre : Form) (x y : Phone)
    (post : Form) : List Form :=
  let middles :=
    if samhita then
      if y.vowel then [beforeVowel x]
      else if y = .p .ch then beforeCh ctx.edge x
      else if y = .p .y then [beforeY ctx x]
      else [[x]]
    else [[x]]
  middles.map fun mid => pre ++ (mid ++ y :: post)

-- coverage: 6.1.72 | separated_junction | Gate all local operations of 73–80 by saṃhitā and preserve both inputs outside it.
theorem separated_junction (ctx : Contact) (pre post : Form) (x y : Phone) :
    junction false ctx pre x y post = [pre ++ (x :: y :: post)] := rfl

private theorem ch_consonant : Phone.vowel (.p .ch) = false := by decide

private theorem y_consonant : Phone.vowel (.p .y) = false := by decide

private theorem long_not_short {x : Phone} (hx : x.long = true) :
    x.short = false := by
  simpa [hx] using (vowel_quantity x).2

-- coverage: 6.1.73 | short_ch | In saṃhitā insert t before ch after any short vowel, even word-final.
theorem short_ch (ctx : Contact) (pre post : Form) (x : Phone) (hx : x.short = true) :
    junction true ctx pre x (.p .ch) post =
      [pre ++ (x :: .p .t :: .p .ch :: post)] := by
  simp [junction, ch_consonant, beforeCh, hx]

-- coverage: 6.1.74 | marked_particles_ch | Final ā of marked āṅ or prohibitive māṅ requires t before ch despite the word boundary.
theorem marked_particles_ch (origin : VowelOrigin) (affix : Option Nat) (pre post : Form) :
    junction true ⟨.aang, origin, affix⟩ pre .aa (.p .ch) post =
      [pre ++ (.aa :: .p .t :: .p .ch :: post)] ∧
    junction true ⟨.maang, origin, affix⟩ pre .aa (.p .ch) post =
      [pre ++ (.aa :: .p .t :: .p .ch :: post)] := by
  exact ⟨rfl, rfl⟩

-- coverage: 6.1.75 | long_internal_ch | Insert t after a nonfinal long vowel before ch in saṃhitā.
theorem long_internal_ch (origin : VowelOrigin) (affix : Option Nat) (pre post : Form)
    (x : Phone) (hx : x.long = true) :
    junction true ⟨.internal, origin, affix⟩ pre x (.p .ch) post =
      [pre ++ (x :: .p .t :: .p .ch :: post)] := by
  simp [junction, ch_consonant, beforeCh, long_not_short hx, hx, Edge.optionalTuk]

-- coverage: 6.1.76 | long_final_ch | Exactly the unaugmented and t-augmented outcomes at an ordinary long-vowel word end.
theorem long_final_ch (origin : VowelOrigin) (affix : Option Nat) (pre post : Form)
    (x : Phone) (hx : x.long = true) :
    junction true ⟨.wordEnd, origin, affix⟩ pre x (.p .ch) post =
      [pre ++ (x :: .p .ch :: post), pre ++ (x :: .p .t :: .p .ch :: post)] := by
  simp [junction, ch_consonant, beforeCh, long_not_short hx, hx, Edge.optionalTuk]

/-- Across the entire modeled domain, the only branching is the 76
choice. In particular no vowel or y contact introduces a second result. -/
theorem junction_count (samhita : Bool) (ctx : Contact) (pre post : Form) (x y : Phone) :
    (junction samhita ctx pre x y post).length =
      if samhita = true ∧ y = .p .ch ∧ x.long = true ∧ ctx.edge.optionalTuk x = true
      then 2 else 1 := by
  cases samhita with
  | false => simp [junction]
  | true =>
    by_cases hch : y = .p .ch
    · subst y
      by_cases hl : x.long = true
      · cases ho : ctx.edge.optionalTuk x <;>
          simp [junction, ch_consonant, beforeCh, long_not_short hl, hl, ho]
      · cases hs : x.short <;> simp [junction, ch_consonant, beforeCh, hl, hs]
    · cases hv : y.vowel <;> by_cases hy : y = .p .y <;>
        simp [junction, hv, hch, hy, y_consonant]

-- coverage: 6.1.77 | yan_at_vowel | Map decoded iK in order to decoded yaṆ before a vowel, plus long ī, ū and ṝ.
theorem yan_at_vowel (ctx : Contact) (pre post : Form) (y : Phone) (hy : y.vowel = true) :
    ((decode .i 2).map fun sound => junction true ctx pre (.p sound) y post) =
      ((decode .y 6).map fun sound => [pre ++ (.p sound :: y :: post)]) ∧
    junction true ctx pre .ii y post = [pre ++ (.p .y :: y :: post)] ∧
    junction true ctx pre .uu y post = [pre ++ (.p .v :: y :: post)] ∧
    junction true ctx pre .rr y post = [pre ++ (.p .r :: y :: post)] := by
  simp only [junction, hy]
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 6.1.78 | ec_at_vowel | In decoded eC order replace e, o, ai, au by ay, av, āy, āv before vowels.
theorem ec_at_vowel (ctx : Contact) (pre post : Form) (y : Phone) (hy : y.vowel = true) :
    ((decode .e 4).map fun sound => junction true ctx pre (.p sound) y post) =
      [[pre ++ (.p .a :: .p .y :: y :: post)],
       [pre ++ (.p .a :: .p .v :: y :: post)],
       [pre ++ (.aa :: .p .y :: y :: post)],
       [pre ++ (.aa :: .p .v :: y :: post)]] := by
  simp only [junction, hy]
  rfl

-- coverage: 6.1.79 | nominal_vanta_iff | For nominal o and au the v-final expansions apply exactly when the following y starts an affix.
theorem nominal_vanta_iff (edge : Edge) (affix : Option Nat) (pre post : Form) :
    (junction true ⟨edge, .nominal, affix⟩ pre (.p .o) (.p .y) post =
        [pre ++ (.p .a :: .p .v :: .p .y :: post)] ∧
     junction true ⟨edge, .nominal, affix⟩ pre (.p .au) (.p .y) post =
        [pre ++ (.aa :: .p .v :: .p .y :: post)]) ↔ affix.isSome = true := by
  cases affix <;>
    simp [junction, y_consonant, beforeY, Contact.affixMatches, ecExpansion, Phone.radical]

-- coverage: 6.1.80 | root_vanta_iff | For root o and au require a match between the causal affix occurrence and the following y-initial one.
theorem root_vanta_iff (edge : Edge) (cause : Option Nat) (idx : Nat) (pre post : Form) :
    (junction true ⟨edge, .root cause, some idx⟩ pre (.p .o) (.p .y) post =
        [pre ++ (.p .a :: .p .v :: .p .y :: post)] ∧
     junction true ⟨edge, .root cause, some idx⟩ pre (.p .au) (.p .y) post =
        [pre ++ (.aa :: .p .v :: .p .y :: post)]) ↔ cause = some idx := by
  by_cases h : cause = some idx <;>
    simp [junction, y_consonant, beforeY, Contact.affixMatches, ecExpansion, Phone.radical, h]

theorem y_affix_excludes_e_ai (ctx : Contact) (pre post : Form) :
    junction true ctx pre (.p .e) (.p .y) post = [pre ++ (.p .e :: .p .y :: post)] ∧
    junction true ctx pre (.p .ai) (.p .y) post = [pre ++ (.p .ai :: .p .y :: post)] := by
  simp [junction, y_consonant, beforeY, ecExpansion, Phone.radical]

/-- Contrast dadhi atra in two modes, go + yāna with go + a y-suffix,
and a root vowel due to another affix. -/
theorem junction_contrasts :
    let external : Contact := ⟨.wordEnd, .nominal, none⟩
    let dadh : Form := [.p .d, .p .a, .p .dh]
    let tra : Form := [.p .t, .p .r, .p .a]
    junction true external dadh (.p .i) (.p .a) tra =
      [dadh ++ (.p .y :: .p .a :: tra)] ∧
    junction false external dadh (.p .i) (.p .a) tra =
      [dadh ++ (.p .i :: .p .a :: tra)] ∧
    junction true external [.p .g] (.p .o) (.p .y) [.aa, .p .n, .p .a] =
      [[.p .g, .p .o, .p .y, .aa, .p .n, .p .a]] ∧
    junction true ⟨.internal, .nominal, some 1⟩ [.p .g] (.p .o) (.p .y) [.p .a] =
      [[.p .g, .p .a, .p .v, .p .y, .p .a]] ∧
    junction true ⟨.internal, .root (some 2), some 1⟩ [] (.p .o) (.p .y) [] =
      [[.p .o, .p .y]] := by decide

end Panini.Batch.B126
