import Panini.Table

/-!
# Local sound changes at the end of the Aṣṭādhyāyī

Source text: rows 3965–3983 of the pinned sūtrapāṭha
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

The inputs are windows in connected speech at the indicated rule, with boundaries,
lexical identity, abhyāsa and pragṛhya status supplied by earlier analysis. A list
of alternatives enumerates the available readings. We do not infer which input
windows arise from a particular lexicon. All pratyāhāra endpoints below are row
numbers in Panini.Table. Length, accent and nasalization of vowels are separate
from their base sounds. Visarga and recitation variants are outside this model.
-/

namespace Panini.Batch.B200

inductive Quantity where
  | short | long | protracted
  deriving DecidableEq, Repr

/-!
## Restrictions on consonant doubling

Kāśikā on [8.4.50](https://sanskritvidya.com/panini/8/4/50),
[8.4.51](https://sanskritvidya.com/panini/8/4/51) and
[8.4.52](https://sanskritvidya.com/panini/8/4/52).
We vary the school at the same potential [8.4.47](https://ashtadhyayi-lite.github.io/sutra/8.4.47.html)
site. A vowel immediately precedes x and next is present. We consider only the
first position of the cluster, excluding r, separate lexical prohibitions and
the alternative doubling site after r or h. The alternatives retain the tail.
-/

inductive Doubling where
  | unrestricted | sakatayana | sakalya | teachers
  deriving DecidableEq

def blocked (view : Doubling) (q : Quantity) (tail : List Sound) : Bool :=
  match view with
  | .unrestricted => false
  | .sakatayana => tail.head?.any fun z => (decode .h 14).contains z
  | .sakalya => true
  | .teachers => q == .long

def doubleFirst (view : Doubling) (q : Quantity) (x next : Sound)
    (tail : List Sound) : List (List Sound) :=
  let xs := x :: next :: tail
  if blocked view q tail then [xs]
  else if x ∈ decode .y 13 ∧ x ≠ .r ∧ next ∈ decode .h 14 then [xs, x :: xs]
  else [xs]

/-- A school changes the available readings only at an otherwise licensed site.
If the candidate was ineligible, a prohibition has no observable effect. -/
theorem doublingDifference (view : Doubling) (q : Quantity)
    (x next : Sound) (tail : List Sound) :
    doubleFirst view q x next tail ≠ doubleFirst .unrestricted q x next tail ↔
    (x ∈ decode .y 13 ∧ x ≠ .r ∧ next ∈ decode .h 14) ∧
      blocked view q tail = true := by
  have hu : blocked .unrestricted q tail = false := rfl
  by_cases he : x ∈ decode .y 13 ∧ x ≠ .r ∧ next ∈ decode .h 14 <;>
    cases hb : blocked view q tail <;> simp [doubleFirst, hu, hb, he]

-- coverage: 8.4.50 | threeConsonants | At a licensed postvocalic site Śākaṭāyana suppresses doubling exactly when a third consonant follows.
theorem threeConsonants (q : Quantity) (x next z : Sound) (rest : List Sound)
    (he : x ∈ decode .y 13 ∧ x ≠ .r ∧ next ∈ decode .h 14) :
    doubleFirst .sakatayana q x next (z :: rest) ≠
      doubleFirst .unrestricted q x next (z :: rest) ↔ z ∈ decode .h 14 := by
  rw [doublingDifference]
  simp [he, blocked]

-- coverage: 8.4.51 | sakalyaNoDouble | Śākalya blocks all modeled first-position doublings following a vowel.
theorem sakalyaNoDouble (q : Quantity) (x next : Sound) (rest : List Sound) :
    doubleFirst .sakalya q x next rest = [x :: next :: rest] ∧
    (doubleFirst .sakalya q x next rest ≠ doubleFirst .unrestricted q x next rest ↔
      x ∈ decode .y 13 ∧ x ≠ .r ∧ next ∈ decode .h 14) := by
  refine ⟨rfl, ?_⟩
  rw [doublingDifference]
  simp [blocked]

-- coverage: 8.4.52 | longVowelBlocks | The teachers suppress doubling immediately after a long vowel.
theorem longVowelBlocks (q : Quantity) (x next : Sound) (rest : List Sound)
    (he : x ∈ decode .y 13 ∧ x ≠ .r ∧ next ∈ decode .h 14) :
    doubleFirst .teachers q x next rest ≠ doubleFirst .unrestricted q x next rest ↔
      q = .long := by
  rw [doublingDifference]
  simp [he, blocked]

/-- Contrast the ndr of indra, the tr of dātra, and a short-vowel tr site. -/
theorem doublingContrasts :
    doubleFirst .unrestricted .short .n .d [.r, .a] =
      [[.n, .d, .r, .a], [.n, .n, .d, .r, .a]] ∧
    doubleFirst .sakatayana .short .n .d [.r, .a] = [[.n, .d, .r, .a]] ∧
    doubleFirst .sakatayana .short .t .r [.a] =
      [[.t, .r, .a], [.t, .t, .r, .a]] ∧
    doubleFirst .teachers .long .t .r [.a] = [[.t, .r, .a]] ∧
    doubleFirst .teachers .short .t .r [.a] =
      [[.t, .r, .a], [.t, .t, .r, .a]] ∧
    doubleFirst .sakalya .short .t .r [.a] = [[.t, .r, .a]] ∧
    doubleFirst .unrestricted .short .t .a [] = [[.t, .a]] := by decide

/-!
## Oral stops

The stop part of jhal is represented by place, voicing and aspiration.
See Kāśikā and Siddhānta Kaumudī on
[8.4.53](https://sanskritvidya.com/panini/8/4/53),
[8.4.54](https://ashtadhyayi-lite.github.io/sutra/8.4.54.html),
[8.4.55](https://sanskritvidya.com/panini/8/4/55) and
[8.4.56](https://sanskritvidya.com/panini/8/4/56).
The following consonant may also be a sibilant. The target in this section
is an oral stop. We isolate abhyāsa onsets before vowels. At pause we take
the already voiced unaspirated input from the earlier final-stop rule.
-/

inductive Place where
  | velar | palatal | retroflex | dental | labial
  deriving DecidableEq, Repr

def stop (p : Place) (voiced aspirated : Bool) : Sound :=
  match p, voiced, aspirated with
  | .velar, false, false => .k
  | .velar, false, true => .kh
  | .velar, true, false => .g
  | .velar, true, true => .gh
  | .palatal, false, false => .c
  | .palatal, false, true => .ch
  | .palatal, true, false => .j
  | .palatal, true, true => .jh
  | .retroflex, false, false => .«ṭ»
  | .retroflex, false, true => .«ṭh»
  | .retroflex, true, false => .«ḍ»
  | .retroflex, true, true => .«ḍh»
  | .dental, false, false => .t
  | .dental, false, true => .th
  | .dental, true, false => .d
  | .dental, true, true => .dh
  | .labial, false, false => .p
  | .labial, false, true => .ph
  | .labial, true, false => .b
  | .labial, true, true => .bh

def nasal : Place → Sound
  | .velar => .«ṅ»
  | .palatal => .«ñ»
  | .retroflex => .«ṇ»
  | .dental => .n
  | .labial => .m

def varga : Sound → Option Place
  | .k | .kh | .g | .gh | .«ṅ» => some .velar
  | .c | .ch | .j | .jh | .«ñ» => some .palatal
  | .«ṭ» | .«ṭh» | .«ḍ» | .«ḍh» | .«ṇ» => some .retroflex
  | .t | .th | .d | .dh | .n => some .dental
  | .p | .ph | .b | .bh | .m => some .labial
  | _ => none

theorem varga_stop (p : Place) (v h : Bool) : varga (stop p v h) = some p := by
  cases p <;> cases v <;> cases h <;> rfl

theorem varga_nasal (p : Place) : varga (nasal p) = some p := by
  cases p <;> rfl

/-- Check the phonetic encoding against the imported jhay and jhar intervals. -/
theorem stopIntervals (p : Place) (v h : Bool) :
    stop p v h ∈ decode .jh 12 ∧ stop p v h ∈ decode .jh 13 ∧
    stop p v h ∈ decode .jh 14 ∧ stop p v h ∈ decode .y 12 := by
  cases p <;> cases v <;> cases h <;> decide

theorem unaspiratedGrades (p : Place) :
    stop p true false ∈ decode .j 10 ∧ stop p false false ∈ decode .c 13 ∧
    stop p true false ≠ stop p false false := by
  cases p <;> decide

def before (p : Place) (v h : Bool) (next : Sound) : Sound :=
  if next ∈ decode .jh 10 then stop p true false
  else if next ∈ decode .kh 13 then stop p false false
  else stop p v h

-- coverage: 8.4.53 | voiceBeforeJhas | An oral stop before any jhaś becomes the same-place voiced unaspirated stop.
theorem voiceBeforeJhas (p : Place) (v h : Bool) (next : Sound)
    (hn : next ∈ decode .jh 10) :
    before p v h next = stop p true false ∧ before p v h next ∈ decode .j 10 := by
  simp [before, hn, (unaspiratedGrades p).1]

def onset (abhyasa : Bool) (p : Place) (v h : Bool) : Sound :=
  stop p v (h && !abhyasa)

-- coverage: 8.4.54 | abhyasaDeaspirates | Onset stop before the reduplicative vowel loses aspiration and keeps place and voice.
theorem abhyasaDeaspirates (p : Place) (v h : Bool) :
    onset true p v h = stop p v false ∧
    onset true p v h ∈ (if v then decode .j 10 else decode .c 13) ∧
    onset false p v h = stop p v h := by
  cases v <;> simp [onset, (unaspiratedGrades p).1, (unaspiratedGrades p).2.1]

theorem kharNotJhas : ∀ x ∈ decode .kh 13, x ∉ decode .jh 10 := by decide

-- coverage: 8.4.55 | devoiceBeforeKhar | An oral stop before any khar becomes the same-place voiceless unaspirated stop.
theorem devoiceBeforeKhar (p : Place) (v h : Bool) (next : Sound)
    (hn : next ∈ decode .kh 13) :
    before p v h next = stop p false false ∧ before p v h next ∈ decode .c 13 := by
  simp [before, hn, kharNotJhas next hn, (unaspiratedGrades p).2.1]

def finalStop (p : Place) (next : Option Sound) : List Sound :=
  match next with
  | some next => [before p true false next]
  | none => [stop p true false, stop p false false]

-- coverage: 8.4.56 | pauseVariants | At pause a final jaś stop has exactly the two distinct unaspirated alternatives.
theorem pauseVariants (p : Place) (x : Sound) :
    (x ∈ finalStop p none ↔ x = stop p true false ∨ x = stop p false false) ∧
    (finalStop p none).Nodup ∧
    (∀ next, (finalStop p (some next)).length = 1) := by
  simp [finalStop, (unaspiratedGrades p).2.2]

theorem stopContrasts :
    before .labial true true .dh = .b ∧
    before .dental true false .t = .t ∧
    before .dental true false .s = .t ∧
    before .dental true false .m = .d ∧
    onset true .labial true true = .b ∧
    finalStop .velar none = [.g, .k] ∧ finalStop .velar (some .a) = [.g] := by
  decide

/-!
## Vowels at pause and following-place assimilation

The [Kāśikā and Nyāsa on 8.4.57](https://sanskritdictionary.com/panini/8-4-57)
read aṇ with the first Ṇ. We cover ordinary short and long vowels and leave
protracted vowels aside. The pragṛhya classification is an input. As elsewhere
in this file, none as the following sound denotes a pause.
-/

inductive Accent where
  | udatta | anudatta | svarita
  deriving DecidableEq, Repr

/-- The input convention for a nucleus is a vowel base from the ac interval. -/
structure Nucleus where
  base : Sound
  quantity : Quantity
  tone : Accent
  nasalized : Bool
  deriving DecidableEq, Repr

def pauseVowel (x : Nucleus) (pragrhya : Bool) (next : Option Sound) : List Nucleus :=
  if next = none ∧ pragrhya = false ∧ x.base ∈ decode .a 1 ∧
      x.quantity ≠ .protracted ∧ x.nasalized = false then
    [x, {x with nasalized := true}]
  else [x]

-- coverage: 8.4.57 | nasalAtPause | An oral short or long a, i or u has a nasal option exactly at non-pragṛhya pause.
theorem nasalAtPause (x : Nucleus) (pragrhya : Bool) (next : Option Sound)
    (hq : x.quantity ≠ .protracted) (ho : x.nasalized = false) :
    ({x with nasalized := true} ∈ pauseVowel x pragrhya next ↔
      next = none ∧ pragrhya = false ∧ (x.base = .a ∨ x.base = .i ∨ x.base = .u)) := by
  have hdiff : {x with nasalized := true} ≠ x := by
    intro he
    have hh := congrArg Nucleus.nasalized he
    simp [ho] at hh
  have aN : decode .a 1 = [.a, .i, .u] := by decide
  simp only [pauseVowel, aN, List.mem_cons, List.not_mem_nil, or_false, hq, ho,
    and_true]
  split <;> simp_all

/-- Compare the final ī of kumārī and the protected dual ī of agnī.
The vocalic ṛ of kartṛ lies beyond the first Ṇ. -/
theorem nasalPauseBoundaries :
    let ii : Nucleus := ⟨.i, .long, .anudatta, false⟩
    let rr : Nucleus := ⟨.«ṛ», .short, .anudatta, false⟩
    pauseVowel ii false none = [ii, {ii with nasalized := true}] ∧
    pauseVowel ii true none = [ii] ∧
    pauseVowel ii false (some .k) = [ii] ∧
    pauseVowel rr false none = [rr] := by decide

/-!
On [8.4.58](https://sanskritvidya.com/panini/8/4/58) and
[8.4.59](https://sanskritvidya.com/panini/8/4/59) the five stop rows supply
their nasals. The glides y, v and l supply nasalized counterparts.
On [8.4.60](https://sanskritvidya.com/panini/8/4/60) we follow the
Laghu Siddhānta Kaumudī in retaining the nasality of n before l.
-/

inductive Segment where
  | bare (sound : Sound)
  | anusvara
  | nasalGlide (sound : Sound)
  deriving DecidableEq, Repr

def followingNasal (next : Sound) : Option Segment :=
  match varga next with
  | some p => some (.bare (nasal p))
  | none =>
    if next = .y ∨ next = .v ∨ next = .l then some (.nasalGlide next)
    else none

/-- Check the domain against yay. There is no nasal r in this inventory. -/
theorem nasalDomain (next : Sound) :
    followingNasal next ≠ none ↔ next ∈ decode .y 12 ∧ next ≠ .r := by
  cases next <;> decide

def parasavarna (x : Segment) (next : Sound) (padaFinal : Bool) : List Segment :=
  match x with
  | .anusvara =>
    match followingNasal next with
    | some alt => if padaFinal then [x, alt] else [alt]
    | none => [x]
  | .bare src =>
    if varga src = some .dental ∧ next = .l then
      [if src = .n then .nasalGlide .l else .bare .l]
    else [x]
  | .nasalGlide _ => [x]

-- coverage: 8.4.58 | internalAnusvara | Internal anusvāra has only the next stop row's nasal, including before a nasal stop.
theorem internalAnusvara (next : Sound) (p : Place) (hv : varga next = some p) :
    parasavarna .anusvara next false = [.bare (nasal p)] ∧
    varga (nasal p) = varga next := by
  simp [parasavarna, followingNasal, hv, varga_nasal]

-- coverage: 8.4.59 | finalAnusvara | Pada-final anusvāra before a stop row member can stay or take the row nasal.
theorem finalAnusvara (next : Sound) (p : Place) (hv : varga next = some p) :
    parasavarna .anusvara next true = [.anusvara, .bare (nasal p)] ∧
    .anusvara ∉ parasavarna .anusvara next false := by
  simp [parasavarna, followingNasal, hv]

-- coverage: 8.4.60 | dentalBeforeL | All four oral dentals yield l before l, while dental n yields nasalized l.
theorem dentalBeforeL (voice asp atEnd : Bool) :
    parasavarna (.bare (stop .dental voice asp)) .l atEnd = [.bare .l] ∧
    parasavarna (.bare .n) .l atEnd = [.nasalGlide .l] := by
  cases voice <;> cases asp <;> exact ⟨rfl, rfl⟩

theorem assimilationBoundaries :
    parasavarna .anusvara .kh true = [.anusvara, .bare .«ṅ»] ∧
    parasavarna .anusvara .j false = [.bare .«ñ»] ∧
    parasavarna .anusvara .l true = [.anusvara, .nasalGlide .l] ∧
    parasavarna .anusvara .s false = [.anusvara] ∧
    parasavarna (.bare .m) .l false = [.bare .m] ∧
    parasavarna (.bare .d) .r true = [.bare .d] := by decide

/-!
## Aspirates and consonant groups

For [8.4.61](https://ashtadhyayi-lite.github.io/sutra/8.4.61.html) the
Siddhānta Kaumudī selects voiceless aspirated th for the initial s. We
implement the teaching derivation with 8.4.55 before 8.4.61, then optional
8.4.65. The three root inputs identify the second consonant as well. The
comparison root snā is the counterexample in the Kāśikā. The skand additions
are outside this fragment. For [8.4.62](https://ashtadhyayi-lite.github.io/sutra/8.4.62.html)
and [8.4.63](https://ashtadhyayi-lite.github.io/sutra/8.4.63.html) we inspect
one pada boundary before h or ś, using literal aṭ without the extension to am.
-/

inductive SRoot where
  | stha | stambh | sna
  deriving DecidableEq, Repr

def rootSecond : SRoot → Sound
  | .stha => .th
  | .stambh => .t
  | .sna => .n

/-- A lexical guard restricts the substitution of the root-initial s.
The ud input is identified before the devoicing of its final d. -/
def initialAfterUd (root : SRoot) : Sound :=
  let last := before .dental true false .s
  if root = .stha ∨ root = .stambh then
    match varga last with
    | some place => stop place false true
    | none => .s
  else .s

def aspirateChoices (left center right : Sound) : List Sound :=
  if left ∈ decode .jh 12 then
    if center = .h then
      match varga left with
      | some p => [center, stop p true true]
      | none => [center]
    else if center = .«ś» ∧ right ∈ decode .a 5 then [center, .ch]
    else [center]
  else [center]

-- coverage: 8.4.62 | hAfterStop | At a pada boundary after a jhay stop, h may remain or become the preceding row's voiced aspirate.
theorem hAfterStop (p : Place) (voice asp : Bool) (right : Sound) :
    aspirateChoices (stop p voice asp) .h right = [.h, stop p true true] ∧
    varga (stop p true true) = varga (stop p voice asp) := by
  simp [aspirateChoices, (stopIntervals p voice asp).1, varga_stop]

-- coverage: 8.4.63 | chAfterStop | After a pada-final oral stop, ś has a ch alternative exactly before literal aṭ.
theorem chAfterStop (p : Place) (voice asp : Bool) (right : Sound) :
    (.ch ∈ aspirateChoices (stop p voice asp) .«ś» right ↔ right ∈ decode .a 5) ∧
    .«ś» ∈ aspirateChoices (stop p voice asp) .«ś» right := by
  by_cases hr : right ∈ decode .a 5 <;>
    simp [aspirateChoices, (stopIntervals p voice asp).1, hr]

theorem aspirateBoundaries :
    aspirateChoices .g .h .a = [.h, .gh] ∧
    aspirateChoices .n .h .a = [.h] ∧
    aspirateChoices .k .«ś» .e = [.«ś», .ch] ∧
    aspirateChoices .n .«ś» .a = [.«ś»] ∧
    aspirateChoices .k .«ś» .t = [.«ś»] ∧
    aspirateChoices .k .s .a = [.s] := by decide

/-!
At [8.4.64](https://ashtadhyayi-lite.github.io/sutra/8.4.64.html)
we use the identical-yam interpretation of the Siddhānta Kaumudī. At
[8.4.65](https://ashtadhyayi-lite.github.io/sutra/8.4.65.html) we use the
Kāśikā's broader savarṇa test. For jhar we compare oral stop rows or identical
sibilants. We compute a single deletion site, without iterating over a longer
cluster or feeding the result back to earlier rules.
-/

def clusterChoices (left center right : Sound) : List (List Sound) :=
  let full := [left, center, right]
  if left ∈ decode .h 14 ∧
      ((center ∈ decode .y 7 ∧ center = right) ∨
       (center ∈ decode .jh 13 ∧ right ∈ decode .jh 13 ∧
        (center = right ∨ (varga center ≠ none ∧ varga center = varga right)))) then
    [full, [left, right]]
  else [full]

-- coverage: 8.4.64 | identicalYam | After a consonant the first member of a repeated yam is optionally deleted.
theorem identicalYam (left mid : Sound) (hl : left ∈ decode .h 14)
    (hm : mid ∈ decode .y 7) :
    clusterChoices left mid mid = [[left, mid, mid], [left, mid]] := by
  simp [clusterChoices, hl, hm]

-- coverage: 8.4.65 | sameRowJhar | After a consonant two oral stops in one row permit loss of the first regardless of aspiration or voice.
theorem sameRowJhar (left : Sound) (hl : left ∈ decode .h 14)
    (p : Place) (v₁ h₁ v₂ h₂ : Bool) :
    clusterChoices left (stop p v₁ h₁) (stop p v₂ h₂) =
      [[left, stop p v₁ h₁, stop p v₂ h₂], [left, stop p v₂ h₂]] := by
  simp [clusterChoices, hl, (stopIntervals p v₁ h₁).2.1, (stopIntervals p v₂ h₂).2.1,
    varga_stop]

theorem differentRowsBlockLoss (left : Sound) (p q : Place) (hpq : p ≠ q)
    (v₁ h₁ v₂ h₂ : Bool) :
    clusterChoices left (stop p v₁ h₁) (stop q v₂ h₂) =
      [[left, stop p v₁ h₁, stop q v₂ h₂]] := by
  have hne : stop p v₁ h₁ ≠ stop q v₂ h₂ := by
    intro he
    have hv := congrArg varga he
    simp [varga_stop, hpq] at hv
  simp [clusterChoices, hne, varga_stop, hpq]

theorem vowelBlocksLoss (left mid right : Sound) (hl : left ∉ decode .h 14) :
    clusterChoices left mid right = [[left, mid, right]] := by
  simp [clusterChoices, hl]

/-- The examples contrast ādityya, anna, māhātmya, ṇḍḍh and tarptā. -/
theorem lossBoundaries :
    clusterChoices .t .y .y = [[.t, .y, .y], [.t, .y]] ∧
    clusterChoices .a .n .n = [[.a, .n, .n]] ∧
    clusterChoices .t .m .y = [[.t, .m, .y]] ∧
    clusterChoices .«ṇ» .«ḍ» .«ḍh» =
      [[.«ṇ», .«ḍ», .«ḍh»], [.«ṇ», .«ḍh»]] ∧
    clusterChoices .r .p .t = [[.r, .p, .t]] := by decide

/-- Derive through the second consonant of the root and copy its suffix unchanged. -/
def udReadings (root : SRoot) (rest : List Sound) : List (List Sound) :=
  let last := before .dental true false .s
  let groups := clusterChoices last (initialAfterUd root) (rootSecond root)
  groups.map (fun xs => .u :: (xs ++ rest))

-- coverage: 8.4.61 | udDerivations | Initial s becomes th after ud for sthā and stambh, with optional 8.4.65 loss and snā as a negative control.
theorem udDerivations (rest : List Sound) :
    udReadings .stha rest =
      [.u :: .t :: .th :: .th :: rest, .u :: .t :: .th :: rest] ∧
    udReadings .stambh rest =
      [.u :: .t :: .th :: .t :: rest, .u :: .t :: .t :: rest] ∧
    udReadings .sna rest = [.u :: .t :: .s :: .n :: rest] := by
  exact ⟨rfl, rfl, rfl⟩

/-!
## Dependent svarita and the final realization of short a

Following the commentaries on [8.4.66](https://sanskritvidya.com/panini/8/4/66)
and the Kāśikā on [8.4.67](https://sanskritvidya.com/panini/8/4/67), the
input contains only the successive vowel nuclei of one connected utterance.
We skip consonants and inspect the accents of neighboring vowels before
the change. Independent accent assignment and Vedic recitation details
are outside the pass. The three named teachers are alternative readings.
-/

inductive School where
  | common | gargya | kasyapa | galava
  deriving DecidableEq, Repr

def step (school : School) (previous : Option Accent) (curr : Accent)
    (next : Option Accent) : Accent :=
  if previous = some .udatta ∧ curr = .anudatta then
    if school = .common ∧ (next = some .udatta ∨ next = some .svarita) then
      .anudatta
    else .svarita
  else curr

def nextTone (vs : List Nucleus) : Option Accent := vs.head?.map Nucleus.tone

def chant (school : School) (previous : Option Accent) : List Nucleus → List Nucleus
  | [] => []
  | x :: xs =>
    {x with tone := step school previous x.tone (nextTone xs)} ::
      chant school (some x.tone) xs

-- coverage: 8.4.66 | dependentSvarita | A low vowel after udātta becomes svarita before another low vowel or at the end.
theorem dependentSvarita (school : School) (x z : Nucleus) (xs : List Nucleus)
    (hx : x.tone = .udatta) (hz : z.tone = .anudatta)
    (hn : nextTone xs = none ∨ nextTone xs = some .anudatta) :
    chant school none (x :: z :: xs) =
      x :: {z with tone := .svarita} :: chant school (some .anudatta) xs := by
  have hne : Accent.anudatta ≠ x.tone := by rw [hx]; decide
  rcases hn with hn | hn <;> simp [chant, step, hn, hz, ← hx, hne]

-- coverage: 8.4.67 | schoolContrast | Before high or svarita, the common reading blocks dependent svarita and the named three retain it.
theorem schoolContrast (school : School) (x : Nucleus) (xs : List Nucleus)
    (hx : x.tone = .anudatta)
    (hn : nextTone xs = some .udatta ∨ nextTone xs = some .svarita) :
    chant school (some .udatta) (x :: xs) =
      {x with tone := if school = .common then .anudatta else .svarita} ::
        chant school (some .anudatta) xs := by
  simp [chant, step, hx, hn]

theorem stepPreservesUdatta (school : School) (prev next : Option Accent)
    (curr : Accent) :
    step school prev curr next = .udatta ↔ curr = .udatta := by
  unfold step
  split
  · rename_i he
    rw [he.2]
    split <;> simp
  · rfl

/-- A changed following vowel cannot newly block a change at the current
low vowel, since a low vowel cannot license the change of its successor. -/
theorem stepStable (school : School) (prev prev' : Option Accent)
    (curr : Accent) (xs : List Nucleus)
    (hp : prev' = some .udatta ↔ prev = some .udatta) :
    step school prev' (step school prev curr (nextTone xs))
      (nextTone (chant school (some curr) xs)) =
      step school prev curr (nextTone xs) := by
  cases curr with
  | udatta | svarita => simp [step]
  | anudatta =>
    have he : nextTone (chant school (some .anudatta) xs) = nextTone xs := by
      cases xs <;> simp [chant, nextTone, step]
    rw [he]
    by_cases ha : prev = some .udatta
    · have hb := hp.mpr ha
      by_cases hc : school = .common ∧
          (nextTone xs = some .udatta ∨ nextTone xs = some .svarita) <;>
        simp [step, ha, hb, hc]
    · have hb := mt hp.mp ha
      simp [step, ha, hb]

theorem chantStable (school : School) (xs : List Nucleus)
    (prev prev' : Option Accent) (hp : prev' = some .udatta ↔ prev = some .udatta) :
    chant school prev' (chant school prev xs) = chant school prev xs := by
  induction xs generalizing prev prev' with
  | nil => rfl
  | cons x xs ih =>
    simp only [chant]
    rw [stepStable school prev prev' x.tone xs hp]
    rw [ih (some x.tone) (some (step school prev x.tone (nextTone xs)))
      (by simp [stepPreservesUdatta])]

theorem chantIdempotent (school : School) (xs : List Nucleus) :
    chant school none (chant school none xs) = chant school none xs :=
  chantStable school xs none none Iff.rfl

/-- A full accent pass preserves base vowels, length and nasalization. -/
theorem chantPreservesVowels (school : School) (prev : Option Accent) (xs : List Nucleus) :
    (chant school prev xs).map (fun x => (x.base, x.quantity, x.nasalized)) =
    xs.map (fun x => (x.base, x.quantity, x.nasalized)) := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [chant, ih]

/-!
As in the [Kāśikā on 8.4.68](https://sanskritvidya.com/panini/8/4/68),
the a of grammar is treated as vivṛta. The final output annotation records
its aperture in actual speech. Long and protracted a remain open. No
aperture is assigned here for a different base vowel. This annotation
is unavailable as an input to the earlier rules.
-/

inductive Aperture where
  | vivrta | samvrta
  deriving DecidableEq, Repr

def realize (x : Nucleus) : Nucleus × Option Aperture :=
  (x, if x.base = .a then
    some (if x.quantity = .short then .samvrta else .vivrta)
  else none)

-- coverage: 8.4.68 | onlyShortA | Precisely short a is realized as saṃvṛta, retaining its accent and nasalization.
theorem onlyShortA (x : Nucleus) :
    (realize x).1 = x ∧
    ((realize x).2 = some .samvrta ↔ x.base = .a ∧ x.quantity = .short) ∧
    ((realize x).2 = some .vivrta ↔ x.base = .a ∧ x.quantity ≠ .short) := by
  by_cases ha : x.base = .a <;> by_cases hs : x.quantity = .short <;>
    simp [realize, ha, hs]

/-- Interaction of 8.4.57, 8.4.66 and 8.4.68 on a final, unprotected short a. -/
theorem finalAReadings :
    let low : Nucleus := ⟨.a, .short, .anudatta, false⟩
    let rising := {low with tone := Accent.svarita}
    (pauseVowel low false none).map
        (fun v => (chant .common (some .udatta) [v]).map realize) =
      [[(rising, some .samvrta)], [({rising with nasalized := true}, some .samvrta)]] := by
  rfl

end Panini.Batch.B200
