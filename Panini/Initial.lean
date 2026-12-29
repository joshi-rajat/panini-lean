import Panini.Table

/-!
# Local readings of Aṣṭādhyāyī 1.1.1–10

The rule numbers and Sanskrit headings follow the pinned sūtrapāṭha.
See https://sanskritvidya.com/panini/1/1 for the sequence and glosses.
All inputs are phonological units or already analysed grammatical features.
The proofs relate the algorithms to explicit specifications in these domains.

## Vowel grades

There are thirteen vowel symbols here. Long ā, ī, ū and ṝ are distinguished
from their short counterparts. We omit pluta, accent and nasalization in this
section. The omission of long ḹ follows the Laghu Siddhānta Kaumudī on 1.1.8.
For the length restrictions of āt and at see 1.1.70.
* https://sanskritvidya.com/panini/1/1/1
* https://sanskritvidya.com/panini/1/1/2
* https://sanskritvidya.com/panini/1/1/8
* https://sanskritvidya.com/panini/1/1/70
-/

namespace Panini.Initial

-- coverage: 1.1.1 | vrddhi_iff | Vṛddhi is exactly ā, ai, au in the 13-vowel inventory without pluta.
-- coverage: 1.1.2 | guna_iff | Guṇa is exactly short a, e, o in that inventory.
-- coverage: 1.1.3 | substitute_domain | Named grade with an unspecified locus has ik as its default domain.
-- coverage: 1.1.4 | resolve_iff | The same ārdhadhātuka affix must cause root loss and trigger the grade request. Both facts are supplied.
-- coverage: 1.1.5 | markerBlock_iff | The triggering affix has supplied effective k, g or ṅ marker status for an ik-based request.
-- coverage: 1.1.6 | blocked_origins | Ordinary prohibition for targets in dīdhī, vevī or the iṭ augment, given their identity. Vedic overrides excluded.
-- coverage: 1.1.7 | hasCluster_segment_iff | Scan arbitrary pause-free sound lists for contiguous runs of at least two consonants.
-- coverage: 1.1.8 | anunasika_sound_iff | Mouth and nose together with optional variants of vowels, y, v and l, and five fixed nasals.
-- coverage: 1.1.9 | savarna_iff | Compare oral place and internal effort under a stated phonetic table. The ṛ–ḷ vārttika is separate.
-- coverage: 1.1.10 | no_savarna_mixed | Exclude every aC–haL pair from savarṇa in either order.

inductive Vowel where
  | a | «ā» | i | «ī» | u | «ū» | «ṛ» | «ṝ» | «ḷ» | e | o | ai | au
  deriving DecidableEq, Repr

/-- Projection to representatives in the Śivasūtras. -/
def Vowel.base : Vowel → Sound
  | .a | .«ā» => .a
  | .i | .«ī» => .i
  | .u | .«ū» => .u
  | .«ṛ» | .«ṝ» => .«ṛ»
  | .«ḷ» => .«ḷ»
  | .e => .e
  | .o => .o
  | .ai => .ai
  | .au => .au

theorem base_mem_aC (v : Vowel) : v.base ∈ decode .a 4 := by
  cases v <;> decide

/-- 1.1.1 वृद्धिरादैच्. Long ā plus the aiC interval. -/
def vrddhi (v : Vowel) : Bool := decide (v = .«ā» ∨ v.base ∈ decode .ai 4)

/-- 1.1.2 अदेङ् गुणः. Short a plus the eṄ interval. -/
def guna (v : Vowel) : Bool := decide (v = .a ∨ v.base ∈ decode .e 3)

/-- 1.1.3 इको गुणवृद्धी. The default target class for a grade named in a
prescription whose locus is unspecified. Include represented long variants. -/
def ik (v : Vowel) : Bool := decide (v.base ∈ decode .i 2)

theorem vrddhi_iff (v : Vowel) :
    vrddhi v = true ↔ v = .«ā» ∨ v = .ai ∨ v = .au := by
  cases v <;> decide

theorem guna_iff (v : Vowel) :
    guna v = true ↔ v = .a ∨ v = .e ∨ v = .o := by
  cases v <;> decide

theorem ik_iff (v : Vowel) :
    ik v = true ↔ v = .i ∨ v = .«ī» ∨ v = .u ∨ v = .«ū» ∨
      v = .«ṛ» ∨ v = .«ṝ» ∨ v = .«ḷ» := by
  cases v <;> decide

theorem vowel_partition (v : Vowel) :
    (vrddhi v = true ∧ guna v = false ∧ ik v = false) ∨
    (vrddhi v = false ∧ guna v = true ∧ ik v = false) ∨
    (vrddhi v = false ∧ guna v = false ∧ ik v = true) := by
  cases v <;> decide

theorem a_length_matters :
    Vowel.a.base = Vowel.«ā».base ∧
    vrddhi .a = false ∧ guna .«ā» = false := by decide

/-!
### Grade requests under 1.1.3–6

The caller supplies a named grade, a candidate vowel and the analysis of
the affix responsible for the request. This interface is confined to
ik-based requests in the scope of 1.1.3. Prescriptions that already specify
a locus, such as 6.1.87, are outside this interface. We model the ordinary
prohibitions without Vedic licences or other specific overrides.

* https://sanskritvidya.com/panini/1/1/3
* https://sanskritvidya.com/panini/1/1/4
* https://sanskritvidya.com/panini/1/1/5
* https://sanskritvidya.com/panini/1/1/6
-/

inductive Grade where
  | guna | vrddhi
  deriving DecidableEq, Repr

def Grade.accepts : Grade → Vowel → Bool
  | .guna => Initial.guna
  | .vrddhi => Initial.vrddhi

/-- The morphological identity of the constituent containing the target. -/
inductive Origin where
  | ordinary | didhi | vevi | itAugment
  deriving DecidableEq, Repr

structure Context where
  /-- Is the triggering affix ārdhadhātuka? -/
  ardhadhatuka : Bool := false
  /-- Did that same affix cause loss of part of the root containing the target? -/
  causesRootLoss : Bool := false
  /-- Effective it status of the triggering affix, including attributed markers. -/
  markers : List Sound := []
  origin : Origin := .ordinary
  deriving DecidableEq, Repr

/-- 1.1.4 न धातुलोप आर्धधातुके. -/
def rootLossBlock (c : Context) : Bool := c.ardhadhatuka && c.causesRootLoss

/-- 1.1.5 क्ङिति च. The reading includes git as well as kit and ṅit. -/
def markerBlock (c : Context) : Bool :=
  c.markers.any fun x => decide (x ∈ [Sound.k, .g, .«ṅ»])

/-- 1.1.6 दीधीवेवीटाम्. The roots dīdhī, vevī and the augment iṭ. -/
def originBlock (c : Context) : Bool := decide (c.origin ≠ .ordinary)

theorem markerBlock_iff (c : Context) :
    markerBlock c = true ↔
      Sound.k ∈ c.markers ∨ Sound.g ∈ c.markers ∨ Sound.«ṅ» ∈ c.markers := by
  simp only [markerBlock, List.any_eq_true, decide_eq_true_eq, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨x, hx, rfl | rfl | rfl⟩
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr hx)
  · rintro (h | h | h)
    · exact ⟨.k, h, .inl rfl⟩
    · exact ⟨.g, h, .inr (.inl rfl)⟩
    · exact ⟨.«ṅ», h, .inr (.inr rfl)⟩

theorem originBlock_iff (c : Context) :
    originBlock c = true ↔
      c.origin = .didhi ∨ c.origin = .vevi ∨ c.origin = .itAugment := by
  unfold originBlock
  cases c.origin <;> decide

/-- A grade vowel and the consonants following it in the local substitute. -/
structure Substitute where
  nucleus : Vowel
  trailing : List Sound := []
  deriving DecidableEq, Repr

/-- The conventional correspondence table for ik, conditional on a request.
Selection of a particular substitute and the liquid after a/ā use additional
analysis from 1.1.50–51. Only these particular outcomes are supplied here.
See https://sanskritvidya.com/panini/1/1/50 and
https://sanskritvidya.com/panini/1/1/51. -/
def substitute? (g : Grade) (v : Vowel) : Option Substitute :=
  match v.base with
  | .i => some ⟨if g = .guna then .e else .ai, []⟩
  | .u => some ⟨if g = .guna then .o else .au, []⟩
  | .«ṛ» => some ⟨if g = .guna then .a else .«ā», [.r]⟩
  | .«ḷ» => some ⟨if g = .guna then .a else .«ā», [.l]⟩
  | _ => none

/-- The correspondence table has exactly the default domain from 1.1.3. -/
theorem substitute_domain (g : Grade) (v : Vowel) :
    (substitute? g v).isSome = ik v := by
  cases g <;> cases v <;> decide

theorem substitute_grade (g : Grade) (v : Vowel) {s : Substitute}
    (h : substitute? g v = some s) : g.accepts s.nucleus = true := by
  cases g <;> cases v <;> simp [substitute?, Vowel.base] at h <;> subst s <;> decide

/-- Resolve an otherwise applicable implicit-target request locally. -/
def resolve? (c : Context) (g : Grade) (v : Vowel) : Option Substitute :=
  if rootLossBlock c || markerBlock c || originBlock c then none
  else substitute? g v

theorem resolve_iff (c : Context) (g : Grade) (v : Vowel) :
    (resolve? c g v).isSome = true ↔
      ik v = true ∧ ¬ (c.ardhadhatuka = true ∧ c.causesRootLoss = true) ∧
      Sound.k ∉ c.markers ∧ Sound.g ∉ c.markers ∧ Sound.«ṅ» ∉ c.markers ∧
      c.origin = .ordinary := by
  have test (b : Bool) (x : Option Substitute) :
      (if b then none else x).isSome = true ↔ x.isSome = true ∧ ¬ b = true := by
    cases b <;> simp
  rw [resolve?, test]
  simp [substitute_domain, rootLossBlock, markerBlock_iff, originBlock, not_or, and_assoc]

theorem resolve_grade (c : Context) (g : Grade) (v : Vowel) {s : Substitute}
    (h : resolve? c g v = some s) : g.accepts s.nucleus = true := by
  unfold resolve? at h
  split at h
  · contradiction
  · exact substitute_grade g v h

theorem root_loss_needs_both_conditions (g : Grade) (v : Vowel) :
    resolve? {ardhadhatuka := true, causesRootLoss := true} g v = none ∧
    resolve? {ardhadhatuka := true} g v = substitute? g v ∧
    resolve? {causesRootLoss := true} g v = substitute? g v := by
  exact ⟨rfl, rfl, rfl⟩

theorem blocked_markers (g : Grade) (v : Vowel) :
    resolve? {markers := [.k]} g v = none ∧
    resolve? {markers := [.g]} g v = none ∧
    resolve? {markers := [.«ṅ»]} g v = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem blocked_origins (g : Grade) (v : Vowel) :
    resolve? {origin := .didhi} g v = none ∧
    resolve? {origin := .vevi} g v = none ∧
    resolve? {origin := .itAugment} g v = none := by
  exact ⟨rfl, rfl, rfl⟩

/-- The local steps in mid → med and mṛj → mārj, illustrated on 1.1.3. -/
theorem mid_and_mrj :
    resolve? {markers := [.«ś»]} .guna .i = some ⟨.e, []⟩ ∧
    resolve? {} .vrddhi .«ṛ» = some ⟨.«ā», [.r]⟩ := by decide

theorem grade_edge_cases :
    resolve? {} .guna .«ū» = some ⟨.o, []⟩ ∧
    resolve? {} .guna .«ḷ» = some ⟨.a, [.l]⟩ ∧
    resolve? {} .vrddhi .a = none ∧
    resolve? {} .guna .ai = none := by decide

/-!
### 1.1.7 हलोऽनन्तराः संयोगः

A list denotes a contiguous, pause-free stretch of listed sound
representatives. Split the input at pauses before scanning. This convention
follows https://sanskritvidya.com/panini/1/1/7. Consonants include both
occurrences of h in the decoded list. A single input h counts only once.
-/

def consonant (x : Sound) : Bool := decide (x ∈ decode .h 14)

theorem consonant_iff (x : Sound) :
    consonant x = true ↔ x ∉ decode .a 4 := by cases x <;> decide

/-- Test a whole candidate segment. -/
def cluster (xs : List Sound) : Bool := decide (2 ≤ xs.length) && xs.all consonant

theorem cluster_iff (xs : List Sound) :
    cluster xs = true ↔ 2 ≤ xs.length ∧ ∀ x ∈ xs, x ∈ decode .h 14 := by
  simp [cluster, consonant]

theorem no_vowel_in_cluster {xs : List Sound} (h : cluster xs = true)
    {vowel : Sound} (hv : vowel ∈ decode .a 4) : vowel ∉ xs := by
  intro hmem
  have hc : consonant vowel = true := by
    simpa [consonant] using ((cluster_iff _).mp h).2 vowel hmem
  exact (consonant_iff vowel).mp hc hv

/-- Detect a cluster by scanning adjacent pairs, including overlapping pairs. -/
def hasCluster : List Sound → Bool
  | [] => false
  | x :: xs => cluster ((x :: xs).take 2) || hasCluster xs

private theorem starts_cluster_iff (xs : List Sound) :
    cluster (xs.take 2) = true ↔ ∃ x second rest, xs = x :: second :: rest ∧
      x ∈ decode .h 14 ∧ second ∈ decode .h 14 := by
  cases xs with
  | nil => simp [cluster_iff]
  | cons x xs =>
    cases xs with
    | nil => simp [cluster_iff]
    | cons second ys => simp [cluster, consonant, and_assoc]

theorem hasCluster_iff (xs : List Sound) :
    hasCluster xs = true ↔ ∃ left x second right,
      xs = left ++ x :: second :: right ∧ x ∈ decode .h 14 ∧ second ∈ decode .h 14 := by
  induction xs with
  | nil =>
    constructor
    · intro h
      contradiction
    · rintro ⟨left, x, second, right, h, _⟩
      cases left <;> contradiction
  | cons z zs ih =>
    rw [hasCluster, Bool.or_eq_true, starts_cluster_iff, ih]
    constructor
    · rintro (⟨x, second, right, h, hx, hy⟩ | ⟨left, x, second, right, h, hx, hy⟩)
      · exact ⟨[], x, second, right, h, hx, hy⟩
      · exact ⟨z :: left, x, second, right, congrArg (z :: ·) h, hx, hy⟩
    · rintro ⟨left, x, second, right, h, hx, hy⟩
      cases left with
      | nil => exact .inl ⟨x, second, right, h, hx, hy⟩
      | cons _ left => exact .inr ⟨left, x, second, right, (List.cons.inj h).2, hx, hy⟩

/-- The pair scanner is complete for contiguous clusters of any length. -/
theorem hasCluster_segment_iff (xs : List Sound) :
    hasCluster xs = true ↔
      ∃ left segment right, xs = left ++ segment ++ right ∧ cluster segment = true := by
  rw [hasCluster_iff]
  constructor
  · rintro ⟨left, x, second, right, h, hx, hy⟩
    refine ⟨left, [x, second], right, by simpa using h, ?_⟩
    simp [cluster, consonant, hx, hy]
  · rintro ⟨left, segment, right, h, hs⟩
    rcases (cluster_iff _).mp hs with ⟨hlen, hall⟩
    match segment with
    | [] => simp at hlen
    | [_] => simp at hlen
    | x :: second :: rest =>
      exact ⟨left, x, second, rest ++ right, by simpa using h,
        hall x (by simp), hall second (by simp)⟩

/-- Each sublist is one uninterrupted stretch. A pause separates consecutive
sublists, so no consonant pair can span the boundary. -/
def hasSpokenCluster (runs : List (List Sound)) : Bool := runs.any hasCluster

theorem hasSpokenCluster_iff (runs : List (List Sound)) :
    hasSpokenCluster runs = true ↔ ∃ xs ∈ runs, ∃ left segment right,
      xs = left ++ segment ++ right ∧ cluster segment = true := by
  simp only [hasSpokenCluster, List.any_eq_true, hasCluster_segment_iff]

theorem cluster_examples :
    cluster [.s, .t, .r] = true ∧ cluster [.k, .k] = true ∧
    hasCluster [.a, .k, .t, .i] = true ∧ cluster [.a, .k, .t, .i] = false ∧
    hasCluster [.k, .i, .t] = false ∧ hasCluster [.k] = false ∧
    hasSpokenCluster [[.a, .k], [.t, .i]] = false ∧ hasCluster [.h] = false ∧
    hasCluster [] = false := by decide

/-!
### 1.1.8 मुखनासिकावचनोऽनुनासिकः

Use the traditional three-way account of mouth and nose involvement in
the Kāśikā and explanation at https://sanskritvidya.com/panini/1/1/8.
Anusvāra is the example for nose alone. It has no entry in `Sound`.
-/

inductive Channel where
  | mouthOnly | noseOnly | both
  deriving DecidableEq, Repr

def usesMouth (ch : Channel) : Bool := decide (ch ≠ .noseOnly)
def usesNose (ch : Channel) : Bool := decide (ch ≠ .mouthOnly)
def anunasika (ch : Channel) : Bool := usesMouth ch && usesNose ch

theorem anunasika_iff (ch : Channel) :
    anunasika ch = true ↔ ch = .both := by cases ch <;> decide

/-- The flag selects the nasal variant where both pronunciations exist.
It has no effect on a sound with a fixed pronunciation. -/
def channel (x : Sound) (nasalVariant : Bool) : Channel :=
  if x ∈ decode .«ñ» 7 then .both
  else if nasalVariant ∧ (x ∈ decode .a 4 ∨ x ∈ [Sound.y, .v, .l]) then .both
  else .mouthOnly

theorem anunasika_sound_iff (x : Sound) (nasalVariant : Bool) :
    anunasika (channel x nasalVariant) = true ↔
      x ∈ [Sound.«ñ», .m, .«ṅ», .«ṇ», .n] ∨
        (nasalVariant = true ∧ (x ∈ decode .a 4 ∨ x ∈ [Sound.y, .v, .l])) := by
  cases x <;> cases nasalVariant <;> decide

theorem anunasika_vowel (v : Vowel) (nasalVariant : Bool) :
    anunasika (channel v.base nasalVariant) = nasalVariant := by
  cases v <;> cases nasalVariant <;> decide

theorem anunasika_cases :
    anunasika .noseOnly = false ∧ anunasika (channel .k true) = false ∧
    anunasika (channel .n false) = true ∧ anunasika (channel .y true) = true ∧
    anunasika (channel .y false) = false := by decide

/-!
### 1.1.9 तुल्यास्यप्रयत्नं सवर्णम् and 1.1.10 नाज्झलौ

We use oral place as in the Siddhānta Kaumudī on 1.1.9. The nasal component
of a stop is external to this test. The effort table takes the open
derivational a, and follows Pāṇinīya Śikṣā 21 in treating simple vowels
and spirants as open, with e/o more open and ai/au still more so. This
leaves four mixed pairs for 1.1.10 to exclude. The vārttika merging ṛ and ḷ is
modelled separately. Long variants project to their representatives via
`Vowel.base` and nasality makes no change to the oral features.
* https://sanskritvidya.com/panini/1/1/9
* https://sanskritvidya.com/panini/1/1/10
* https://sanskritdocuments.org/doc_z_misc_major_works/pANinIyashikShA.html
-/

inductive Place where
  | throat | palate | retroflex | dental | lips
  | throatPalate | throatLips | dentalLips
  deriving DecidableEq, Repr

def place : Sound → Place
  | .a | .k | .kh | .g | .gh | .«ṅ» | .h => .throat
  | .i | .c | .ch | .j | .jh | .«ñ» | .y | .«ś» => .palate
  | .«ṛ» | .«ṭ» | .«ṭh» | .«ḍ» | .«ḍh» | .«ṇ» | .r | .«ṣ» => .retroflex
  | .«ḷ» | .t | .th | .d | .dh | .n | .l | .s => .dental
  | .u | .p | .ph | .b | .bh | .m => .lips
  | .e | .ai => .throatPalate
  | .o | .au => .throatLips
  | .v => .dentalLips

inductive Effort where
  | contact | slightContact | openMouth | moreOpen | mostOpen
  deriving DecidableEq, Repr

def effort : Sound → Effort
  | .y | .v | .r | .l => .slightContact
  | .a | .i | .u | .«ṛ» | .«ḷ» | .«ś» | .«ṣ» | .s | .h => .openMouth
  | .e | .o => .moreOpen
  | .ai | .au => .mostOpen
  | _ => .contact

/-- The oral-place and internal-effort condition of 1.1.9 alone. -/
def sameArticulation (x z : Sound) : Bool :=
  decide (place x = place z ∧ effort x = effort z)

/-- Apply 1.1.10 by requiring both sounds to belong to the same side
of the aC/haL partition. -/
def savarna (x z : Sound) : Bool :=
  sameArticulation x z && decide (consonant x = consonant z)

theorem savarna_iff (x z : Sound) :
    savarna x z = true ↔
      place x = place z ∧ effort x = effort z ∧ consonant x = consonant z := by
  simp [savarna, sameArticulation, and_assoc]

theorem savarna_equivalence : Equivalence (fun x z => savarna x z = true) := by
  constructor
  · intro x
    exact (savarna_iff x x).mpr ⟨rfl, rfl, rfl⟩
  · intro x z h
    obtain ⟨hp, he, hc⟩ := (savarna_iff x z).mp h
    exact (savarna_iff z x).mpr ⟨hp.symm, he.symm, hc.symm⟩
  · intro x z w h₁ h₂
    obtain ⟨hp, he, hc⟩ := (savarna_iff x z).mp h₁
    obtain ⟨hp', he', hc'⟩ := (savarna_iff z w).mp h₂
    exact (savarna_iff x w).mpr ⟨hp.trans hp', he.trans he', hc.trans hc'⟩

theorem no_savarna_mixed {x z : Sound} (hx : x ∈ decode .a 4)
    (hz : z ∈ decode .h 14) : savarna x z = false ∧ savarna z x = false := by
  have h₁ : consonant x = false := by simp [← Bool.not_eq_true, consonant_iff, hx]
  have h₂ : consonant z = true := by simp [consonant, hz]
  simp [savarna, h₁, h₂]

/-- All the mixed pairs that would pass 1.1.9 alone under this effort table. -/
theorem mixed_candidates :
    ∀ x ∈ decode .a 4, ∀ z ∈ decode .h 14,
      sameArticulation x z = true ↔
        (x = .a ∧ z = .h) ∨ (x = .i ∧ z = .«ś») ∨
        (x = .«ṛ» ∧ z = .«ṣ») ∨ (x = .«ḷ» ∧ z = .s) := by decide

/-- Enumerate the class of a representative in first-occurrence order. -/
def savarnaClass (x : Sound) : List Sound := sounds.dropLast.filter (savarna x)

theorem mem_savarnaClass (x z : Sound) :
    z ∈ savarnaClass x ↔ savarna x z = true := by
  simp [savarnaClass, mem_sounds_dropLast]

/-- All five stop classes, including nasals, listed in Śivasūtra order. -/
theorem stop_classes :
    savarnaClass .k = [.«ṅ», .gh, .g, .kh, .k] ∧
    savarnaClass .c = [.«ñ», .jh, .j, .ch, .c] ∧
    savarnaClass .«ṭ» = [.«ṇ», .«ḍh», .«ḍ», .«ṭh», .«ṭ»] ∧
    savarnaClass .t = [.n, .dh, .d, .th, .t] ∧
    savarnaClass .p = [.m, .bh, .b, .ph, .p] := by decide

theorem savarna_vowel_iff (v w : Vowel) :
    savarna v.base w.base = true ↔ v.base = w.base := by
  cases v <;> cases w <;> decide

/-- Additional vārttika on 1.1.9. Normalize only vocalic ḷ and ṛ together. -/
def liquidRepresentative : Sound → Sound
  | .«ḷ» => .«ṛ»
  | x => x

def savarnaWithVarttika (x z : Sound) : Bool :=
  savarna (liquidRepresentative x) (liquidRepresentative z)

theorem savarnaWithVarttika_equivalence :
    Equivalence (fun x z => savarnaWithVarttika x z = true) where
  refl x := savarna_equivalence.refl (liquidRepresentative x)
  symm h := savarna_equivalence.symm h
  trans h₁ h₂ := savarna_equivalence.trans h₁ h₂

theorem savarnaWithVarttika_vowel_iff (v w : Vowel) :
    savarnaWithVarttika v.base w.base = true ↔
      v.base = w.base ∨ (v.base = .«ṛ» ∧ w.base = .«ḷ») ∨
      (v.base = .«ḷ» ∧ w.base = .«ṛ») := by
  cases v <;> cases w <;> decide

theorem savarna_examples :
    savarna .k .«ṅ» = true ∧ savarna .k .kh = true ∧ savarna .k .c = false ∧
    savarna .e .ai = false ∧ savarna .o .au = false ∧
    sameArticulation .i .«ś» = true ∧ savarna .i .«ś» = false ∧
    savarna .«ṛ» .«ḷ» = false ∧ savarnaWithVarttika .«ṛ» .«ḷ» = true := by decide

end Panini.Initial
