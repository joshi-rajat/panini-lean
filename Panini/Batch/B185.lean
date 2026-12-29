import Panini.Table

/-!
# Accent, visibility, and two stem-edge operations (8.1.66–8.2.10)

Text in the project's pinned Aṣṭādhyāyī inventory. Readings and example
contrasts follow the Kāśikāvṛtti, especially its discussion of 8.1.67–69,
8.1.72–74, the niyama at 8.2.2 and the last reading of *ne* at 8.2.3.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/8.2.2/

For the śobhana contrast, see the Mahābhāṣya on 8.1.67.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/mahA-bhAShyam/sarva-prastutiH/8/01/

Each procedure takes a local configuration with its grammatical analysis
already supplied. Sound lists use the quantity-neutral inventory of
`Panini.Table`. Pitch lists have one entry per vowel. We compute effects
on those lists, without predicting the underlying accents.
-/

namespace Panini.Batch.B185

inductive Pitch where
  | low | high | svarita
  deriving DecidableEq, Repr

abbrev Track := List Pitch

def lower (xs : Track) : Track := xs.map fun _ => .low

theorem lower_spec (xs : Track) :
    (lower xs).length = xs.length ∧ ∀ x ∈ lower xs, x = .low := by
  simp [lower]

/-! ## Gati chains and the finite verb

The gatis here are contiguous preverbs. The target includes the root and
the entire inflection. The input to the chain operation is the pitch of
the verb after any independent decision about its nighāta.
-/

def gatiChain (verb : Track) : List Track → List Track
  | [] => []
  | [g] => [if .high ∈ verb then lower g else g]
  | g :: h :: rest => lower g :: gatiChain verb (h :: rest)

-- coverage: 8.1.70 | gati_chain_last | Every nonfinal gati in a contiguous preverb chain is lowered, even with a low verb.
theorem gati_chain_last (front : List Track) (last verb : Track) :
    gatiChain verb (front ++ [last]) =
      front.map lower ++ [if .high ∈ verb then lower last else last] := by
  induction front with
  | nil => rfl
  | cons g gs ih =>
    cases gs with
    | nil => rfl
    | cons h rest => exact congrArg (List.cons (lower g)) ih

-- coverage: 8.1.71 | gati_before_high | A high vowel anywhere in the finite verb lowers the final preverb too.
theorem gati_before_high (gs : List Track) (root ending : Track)
    (h : .high ∈ root ∨ .high ∈ ending) :
    gatiChain (root ++ ending) gs = gs.map lower := by
  have hv : Pitch.high ∈ root ++ ending := List.mem_append.mpr h
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases gs with
    | nil => simp [gatiChain, hv]
    | cons h rest => exact congrArg (List.cons (lower g)) ih

/-- Sample non-tiṅ words from the left context of one clause. `other`
stands for a neutral intervening word. Other triggers and the special
yāthākāmya construction are outside this fragment. -/
inductive LeftWord where
  | yo | yam | yena | yasmai | yad | other
  deriving DecidableEq, Repr

def relative : LeftWord → Bool
  | .other => false
  | _ => true

inductive Modifier where
  | kastha | daruna | parama | sobhana
  deriving DecidableEq, Repr

inductive Reading where
  | praise | literal
  deriving DecidableEq, Repr

/-- A small slice of kāṣṭhādi. The reading distinguishes intensification
from a literal use. Śobhana is a control outside this group. -/
def praising (m : Modifier) (r : Reading) : Bool :=
  r == .praise && m ∈ [Modifier.kastha, .daruna, .parama]

def secondMember (m : Modifier) (r : Reading) (compound : Bool) (noun : Track) : Track :=
  if compound && praising m r then lower noun else noun

-- coverage: 8.1.67 | praised_compound | In the compound reading, praise by a sampled kāṣṭhādi word lowers the following member.
theorem praised_compound (noun : Track) :
    secondMember .daruna .praise true noun = lower noun ∧
    secondMember .daruna .praise false noun = noun ∧
    secondMember .kastha .literal true noun = noun ∧
    secondMember .sobhana .praise true noun = noun := by
  exact ⟨rfl, rfl, rfl, rfl⟩

inductive Nominal where
  | puti | mithya | sobhanam | gotra | bruva | pravacana
  deriving DecidableEq, Repr

inductive Focus where
  | actionCensure | agentCensure | neutral
  deriving DecidableEq, Repr

inductive Following where
  | pause | nominal (word : Nominal) (use : Focus) | finite (use : Focus)
  deriving DecidableEq, Repr

def censures : Following → Bool
  | .nominal word .actionCensure => word ∉ [Nominal.gotra, .bruva, .pravacana]
  | _ => false

structure VerbalGroup where
  preverbs : List Track
  finite : Track
  deriving DecidableEq, Repr

def allLow (v : VerbalGroup) : VerbalGroup :=
  ⟨v.preverbs.map lower, lower v.finite⟩

/-- In a nonplural clause with no further accent exceptions, take
8.1.28 as the default after a non-tiṅ word. An immediately preceding
modifier, when present, is the adverb of this action. No non-upasarga
gatis (such as śuklī) or other interveners between adverb and group. -/
def verbalAccent (words : List LeftWord) (adv : Option (Modifier × Reading))
    (next : Following) (v : VerbalGroup) : VerbalGroup :=
  if adv.any (fun p => praising p.1 p.2) || censures next then allLow v
  else
    let tones := if words.any relative || (words.isEmpty && adv.isNone)
                 then v.finite else lower v.finite
    ⟨gatiChain tones v.preverbs, tones⟩

-- coverage: 8.1.66 | relative_survives_gap | A sampled yad form protects the finite accent across intervening words in the same clause.
theorem relative_survives_gap (before gap : List LeftWord) (word : LeftWord)
    (h : word ≠ .other) (v : VerbalGroup) :
    verbalAccent (before ++ word :: gap) none .pause v =
      ⟨gatiChain v.finite v.preverbs, v.finite⟩ ∧
    (verbalAccent [.other] none .pause v).finite = lower v.finite := by
  cases word <;> simp_all [verbalAccent, censures, relative]

-- coverage: 8.1.68 | praise_with_preverbs | Praising kāṣṭham lowers both the verb and its optional preverbs even after yat.
theorem praise_with_preverbs (gs : List Track) (tones : Track) :
    verbalAccent [.yad] (some (.kastha, .praise)) .pause ⟨gs, tones⟩ =
      ⟨gs.map lower, lower tones⟩ ∧
    verbalAccent [.yad] (some (.kastha, .literal)) .pause ⟨gs, tones⟩ =
      ⟨gatiChain tones gs, tones⟩ := by
  exact ⟨rfl, rfl⟩

-- coverage: 8.1.69 | censure_contrast | Initial verb with optional preverbs before action-censuring pūti, excluding agent censure, gotra and finite followers.
theorem censure_contrast (v : VerbalGroup) :
    verbalAccent [] none (.nominal .puti .actionCensure) v = allLow v ∧
    verbalAccent [] none (.nominal .puti .agentCensure) v = verbalAccent [] none .pause v ∧
    verbalAccent [] none (.nominal .gotra .actionCensure) v = verbalAccent [] none .pause v ∧
    verbalAccent [] none (.finite .actionCensure) v = verbalAccent [] none .pause v := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example : verbalAccent [.yad, .other] none .pause
    ⟨[[.high], [.high]], [.low, .high]⟩ =
    ⟨[[.low], [.low]], [.low, .high]⟩ := by decide

example : verbalAccent [.other] none .pause
    ⟨[[.high], [.high]], [.low, .high]⟩ =
    ⟨[[.low], [.high]], [.low, .low]⟩ := by decide

/-! ## Two successive addresses

Use preanalysed general and specific terms for matched general–specific
pairs and names for unrelated or synonymous addresses. Reference indices
come from the discourse. The immediately preceding vocative stays in the
utterance. These operations only change the *view* for a later word.
-/

inductive Description where
  | general | specific | name
  deriving DecidableEq, Repr

inductive GrNumber where
  | singular | plural
  deriving DecidableEq, Repr

structure Address where
  referent : Nat
  description : Description
  number : GrNumber
  deriving DecidableEq, Repr

/-- The argument `prior` is the presence of an earlier ordinary word.
The alternatives describe whether a preceding word is visible for this
target. `none` is a nonvocative target. -/
def predecessorViews (prior : Bool) (left : Address) (target : Option Address) :
    List Bool :=
  match target with
  | none => [prior]
  | some right =>
    if left.referent = right.referent ∧ left.description = .general ∧
        right.description = .specific then
      if left.number = .plural then [prior, true] else [true]
    else [prior]

/-- Local application of 8.1.19 to the second vocative. -/
def addressAccent (prior : Bool) (left right : Address) (tones : Track) : List Track :=
  (predecessorViews prior left (some right)).map fun seen =>
    if seen then lower tones else tones

-- coverage: 8.1.72 | different_addressees | A vocative is transparent for a different addressee, preserving a still earlier word's effect.
theorem different_addressees (left right : Address) (tones : Track)
    (h : left.referent ≠ right.referent) :
    addressAccent false left right tones = [tones] ∧
    addressAccent true left right tones = [lower tones] ∧
    predecessorViews false left none = [false] := by
  simp [addressAccent, predecessorViews, h]

-- coverage: 8.1.73 | general_address | A singular generic address counts for the specific vocative with the same referent, unlike a pair of names.
theorem general_address (i : Nat) (tones : Track) :
    addressAccent false ⟨i, .general, .singular⟩ ⟨i, .specific, .singular⟩ tones =
      [lower tones] ∧
    addressAccent false ⟨i, .name, .singular⟩ ⟨i, .name, .singular⟩ tones =
      [tones] := by
  simp [addressAccent, predecessorViews]

-- coverage: 8.1.74 | plural_address | For co-referential plural general and specific vocatives, both accents arise on the second in initial position.
theorem plural_address (i : Nat) (tones result : Track) :
    result ∈ addressAccent false ⟨i, .general, .plural⟩ ⟨i, .specific, .plural⟩ tones ↔
      result = tones ∨ result = lower tones := by
  simp [addressAccent, predecessorViews]

/-! ## Visibility of a single transformation

Rank zero stands for the earlier seven chapters and 8.1. Positive ranks
count rules from 8.2.1 in sequence. Ordinary transformations below exclude
special interactions such as explicit apavādas. The two named sources
use 8.2.2–3. The caller supplies the dependency of the observing rule.
The two nā operations are also sup operations in this fragment.
-/

inductive Source where
  | ordinary (rank : Nat)
  | nLopa
  | mu
  deriving DecidableEq, Repr

def Source.rank : Source → Nat
  | .ordinary i => i
  | .nLopa => 7
  | .mu => 80

inductive Task where
  | sup | accent | designation | tuk (causedByKrt : Bool)
  | makeNa | lengthenBeforeNa | other
  deriving DecidableEq, Repr

def visible (src : Source) (atRank : Nat) (task : Task) : Bool :=
  if src.rank ≤ atRank then true else
    match src, task with
    | .nLopa, .other | .nLopa, .tuk false => true
    | .mu, .makeNa | .mu, .lengthenBeforeNa => true
    | _, _ => false

def view {α : Type} (src : Source) (atRank : Nat) (task : Task)
    (original changed : α) : α :=
  if visible src atRank task then changed else original

-- coverage: 8.2.1 | ordinary_invisible_iff | For a distinct ordinary edit an observer sees the original exactly when earlier in the prescribed order.
theorem ordinary_invisible_iff {α : Type} (x y : α) (neq : y ≠ x)
    (i j : Nat) (task : Task) :
    view (.ordinary i) j task x y = x ↔ j < i := by
  by_cases h : i ≤ j
  · simp [view, visible, Source.rank, h, neq, Nat.not_lt.mpr h]
  · simp [view, visible, Source.rank, h, Nat.lt_of_not_ge h]

/-- The observer evaluates only the ordinary changes available at its
rank. A list may include noncommuting changes to the same state. -/
def replay {α : Type} (j : Nat) (task : Task) (edits : List (Nat × (α → α))) (x : α) : α :=
  edits.foldl (fun a e => view (.ordinary e.1) j task a (e.2 a)) x

theorem replay_earlier {α : Type} (j : Nat) (task : Task)
    (edits : List (Nat × (α → α))) (x : α) :
    replay j task edits x =
      (edits.filter fun e => decide (e.1 ≤ j)).foldl (fun a e => e.2 a) x := by
  induction edits generalizing x with
  | nil => rfl
  | cons e es ih =>
    rw [show replay j task (e :: es) x =
          replay j task es (view (.ordinary e.1) j task x (e.2 x)) from rfl, ih]
    by_cases h : e.1 ≤ j <;> simp [List.filter_cons, view, visible, Source.rank, h]

/-! ## The n-lopa source and its exceptions

We inspect a nonempty candidate at a single edge. The category flags
represent prātipadika and pada status independently. The ending is its
grammatical identity, even after elision. Use ordinary stems outside
*ahan*, nonneuter vocatives and no following compound member. This
excludes the supplementary options discussed under 8.2.7–8.
-/

inductive Ending where
  | ngi | sambuddhi | other
  deriving DecidableEq, Repr

structure Edge where
  body : List Sound
  last : Sound
  deriving DecidableEq, Repr

def Edge.sounds (e : Edge) : List Sound := e.body ++ [e.last]

def nLopa (e : Edge) (nominal pada : Bool) (ending : Ending) : List Sound :=
  if nominal && pada && ending == .other && e.last == .n then e.body else e.sounds

-- coverage: 8.2.7 | loses_one_iff | Exactly one final n is removed at a simultaneous nominal stem and pada edge in the ordinary environment.
theorem loses_one_iff (e : Edge) (nominal pada : Bool) :
    (nLopa e nominal pada .other).length + 1 = e.sounds.length ↔
      nominal = true ∧ pada = true ∧ e.last = .n := by
  cases nominal <;> cases pada <;> by_cases h : e.last = .n <;>
    simp [nLopa, Edge.sounds, h]

-- coverage: 8.2.8 | protected_n | Deleted locative ṅi and nonneuter sambuddhi protect the final n that would otherwise disappear.
theorem protected_n (xs : List Sound) :
    nLopa ⟨xs, .n⟩ true true .ngi = xs ++ [.n] ∧
    nLopa ⟨xs, .n⟩ true true .sambuddhi = xs ++ [.n] ∧
    nLopa ⟨xs, .n⟩ true true .other = xs := by
  exact ⟨rfl, rfl, rfl⟩

def nView (e : Edge) (task : Task) : List Sound :=
  view .nLopa 0 task e.sounds (nLopa e true true .other)

-- coverage: 8.2.2 | exposed_a_iff | For a stem in -an the earlier sup, accent, designation, and kṛt-tuk probes still see n, unlike other probes.
theorem exposed_a_iff (xs : List Sound) (task : Task) :
    (nView ⟨xs ++ [.a], .n⟩ task).getLast? = some .a ↔
      task = .other ∨ task = .tuk false := by
  cases task with
  | tuk k =>
    cases k <;> simp [nView, view, visible, Source.rank, nLopa, Edge.sounds]
  | _ => simp [nView, view, visible, Source.rank, nLopa, Edge.sounds]

/-- In rājan + bhis the visible ending for the sup test is still n,
although the ordinary surface operation yields rāja + bhis. -/
example :
    let rajan : Edge := ⟨[.r, .a, .j, .a], .n⟩
    (nView rajan .sup).getLast? = some .n ∧
    nLopa rajan true true .other ++ [.bh, .i, .s] = [.r, .a, .j, .a, .bh, .i, .s] := by
  decide

/-- Fixed local input in the masculine instrumental singular of adas.
The stem change ada → amu of 8.2.80 is given. In this two-stem contrast
the u-ending qualifies for nā (7.3.120), and an a-ending would prompt
the lengthening test (7.3.102) before nā. -/
def adasView (task : Task) : List Sound :=
  view .mu 0 task [.a, .d, .a] [.a, .m, .u]

def adasInstrumental : List Sound :=
  let ending : List Sound :=
    if (adasView .makeNa).getLast? = some .u then [.n, .a] else [.a]
  [.a, .m, .u] ++ ending

-- coverage: 8.2.3 | amuna | In adas the mu change is visible for nā and the following lengthening test, unlike an unrelated earlier sup test.
theorem amuna :
    adasInstrumental = [.a, .m, .u, .n, .a] ∧
    (adasView .lengthenBeforeNa).getLast? ≠ some .a ∧
    (adasView .sup).getLast? = some .a := by
  decide

/-! ## Accent at vowel junctions

The caller has licensed a yaṇ substitution or a single replacement.
For yaṇ we use the lexical source accent, including an independent
svarita or one obtained through this same operation. The disputed case
of a dependent svarita from 8.4.66 is outside the input domain.
-/

def glide : Sound → Option Sound
  | .i => some .y
  | .u => some .v
  | .«ṛ» => some .r
  | .«ḷ» => some .l
  | _ => none

def yan (src : Sound) (old next : Pitch) : Option (Sound × Pitch) :=
  (glide src).map fun semi =>
    (semi, if old ≠ .low ∧ next = .low then .svarita else next)

-- coverage: 8.2.4 | yan_transfer_iff | With a licensed glide, low changes to svarita exactly after a high or independently svarita source.
theorem yan_transfer_iff (src semi : Sound) (old next : Pitch) (h : glide src = some semi) :
    (yan src old next = some (semi, .svarita) ∧ next ≠ .svarita) ↔
      (old = .high ∨ old = .svarita) ∧ next = .low := by
  cases old <;> cases next <;> simp [yan, h]

theorem yan_preserves (src semi : Sound) (old next : Pitch) (h : glide src = some semi)
    (unchanged : old = .low ∨ next ≠ .low) : yan src old next = some (semi, next) := by
  rcases unchanged with hlow | hnext
  · simp [yan, h, hlow]
  · simp [yan, h, hnext]

/-- A first yaṇ-induced svarita on i can itself supply the next glide. -/
example :
    (yan .u .high .low).bind (fun first => yan .i first.2 .low) =
      some (.y, .svarita) := by decide

/-- Output alternatives authorized here only. An empty list means that
these two rules assign no pitch to this pair. The word-boundary flag
refers to the second vowel. -/
def fusedAccents (wordStart : Bool) : Pitch → Pitch → List Pitch
  | .high, .low => if wordStart then [.high, .svarita] else [.high]
  | .low, .high => [.high]
  | _, _ => []

-- coverage: 8.2.5 | fused_high_iff | A single replacement of one high and one low vowel licenses high in either order.
theorem fused_high_iff (boundary : Bool) (x y : Pitch) :
    .high ∈ fusedAccents boundary x y ↔
      (x = .high ∧ y = .low) ∨ (x = .low ∧ y = .high) := by
  cases boundary <;> cases x <;> cases y <;> decide

-- coverage: 8.2.6 | fused_optional_iff | A second, svarita choice exists exactly for high followed by a word-initial low vowel.
theorem fused_optional_iff (boundary : Bool) (x y : Pitch) :
    fusedAccents boundary x y = [.high, .svarita] ↔
      boundary = true ∧ x = .high ∧ y = .low := by
  cases boundary <;> cases x <;> cases y <;> decide

/-! ## The initial sound of matup

We return the suffix after marker removal, before inflection. The open
yavādi class is an explicit dictionary argument. Its sample below is
only for the listed examples. Inputs are quantity-neutral stem edges at
this stage, outside later special provisions (8.2.11 ff.).
-/

def maEdge (e : Edge) : Bool :=
  e.last == .m || e.last == .a ||
  e.body.getLast? == some .m || e.body.getLast? == some .a

def matup (yavadi : List (List Sound)) (e : Edge) : List Sound :=
  if e.sounds ∉ yavadi ∧ (maEdge e = true ∨ e.last ∈ decode .jh 12) then
    [.v, .a, .t]
  else
    [.m, .a, .t]

-- coverage: 8.2.9 | ma_edges_iff | For a non-jhaY ending with at least two sounds, final or penultimate m or a licenses vat outside yavādi.
theorem ma_edges_iff (yavadi : List (List Sound)) (xs : List Sound)
    (pen last : Sound) (h : last ∉ decode .jh 12) :
    matup yavadi ⟨xs ++ [pen], last⟩ = [.v, .a, .t] ↔
      xs ++ [pen, last] ∉ yavadi ∧
        (last = .m ∨ last = .a ∨ pen = .m ∨ pen = .a) := by
  simp [matup, maEdge, h, Edge.sounds, or_assoc]
  by_cases hm : last = .m <;> by_cases ha : last = .a <;>
    by_cases hp : pen = .m <;> simp [hm, ha, hp]

-- coverage: 8.2.10 | jhay_iff | All decoded jhaY finals license vat independently of the penultimate sound, retaining the yavādi exclusion.
theorem jhay_iff (yavadi : List (List Sound)) (e : Edge)
    (h : e.last ∈ decode .jh 12) :
    matup yavadi e = [.v, .a, .t] ↔ e.sounds ∉ yavadi := by
  simp [matup, h]

theorem yavadi_blocks (yavadi : List (List Sound)) (e : Edge)
    (h : e.sounds ∈ yavadi) : matup yavadi e = [.m, .a, .t] := by
  simp [matup, h]

def sampleYavadi : List (List Sound) :=
  [[.y, .a, .v, .a], [.d, .a, .l, .m, .i], [.u, .r, .m, .i],
   [.h, .a, .r, .i, .t], [.k, .a, .k, .u, .t], [.g, .a, .r, .u, .t]]

/-- kim, śamī, vṛkṣa, payas and vidyut exercise the five triggers.
Agni lacks any trigger. Yava and harit test the dictionary on both
branches of the rule. -/
example :
    let stems : List Edge :=
      [⟨[.k, .i], .m⟩, ⟨[.«ś», .a, .m], .i⟩,
       ⟨[.v, .«ṛ», .k, .«ṣ»], .a⟩, ⟨[.p, .a, .y, .a], .s⟩,
       ⟨[.v, .i, .d, .y, .u], .t⟩, ⟨[.a, .g, .n], .i⟩,
       ⟨[.y, .a, .v], .a⟩, ⟨[.h, .a, .r, .i], .t⟩]
    (stems.map (fun e => (matup sampleYavadi e).head?)) =
      [some .v, some .v, some .v, some .v, some .v, some .m, some .m, some .m] := by
  decide

/-- Kāśikā on 8.2.1, guḍalih. Even though the later ḍh would be jhaY,
the earlier suffix test still sees h. No subsequent nasal assimilation
or inflection is computed. -/
theorem gudalih :
    let early : Edge := ⟨[.g, .u, .«ḍ», .a, .l, .i], .h⟩
    let later := { early with last := Sound.«ḍh» }
    matup sampleYavadi (view (.ordinary 31) 10 .other early later) = [.m, .a, .t] ∧
    matup sampleYavadi later = [.v, .a, .t] := by
  decide

end Panini.Batch.B185
