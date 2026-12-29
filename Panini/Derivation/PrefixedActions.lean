import Panini.Derivation.Nominalizer
import Panini.Derivation.CraftNouns
import Panini.Batch.B004
import Panini.Batch.B192
import Panini.Batch.B193
import Panini.Batch.B196
import Panini.Batch.B200

/-!
# The ghañ exceptions in 3.3.28–39 and the competing a suffixes

One preverb at most. The input chooses a cited lexical analysis, including
the intended meaning and the relevant bhāva or conventional nonagent use
of 3.3.18–19. This includes a locus in the ritual use of sam + stu and
in the metrical names. Grain restricts what is scattered. It is not an
extra compound member. We keep the hand grip separate from a fistful as a
measure. We omit Vedic h/bh variants, other suffix families and accent.
Ordinary comparisons below make no assertion of total coverage (3.3.44).
The separate test for 39 makes this parameter explicit.

The Kāśikā supplies the pairs of examples and the named senses. For the
covering root we use stṝ (long ṝ) when computing ap, following the
Padamañjarī on 32 and the long-vowel reading at 33. B050 normalizes it
to stṛ. Both give the same graded string in our implementation. For 34
we retain vi, excluding the wider reading described by the Padamañjarī.
* https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/तृतीयः_पादः
* https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.33.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.37.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.28.htm
-/

namespace Panini.Derivation.PrefixedActions

open Batch Grammar
open B050 (Preverb Root Sense Metre)
open B051 (Base)

/-! ## Two ordered lists and one inherited pair -/

/-- Both pū roots count once after removal of their distinguishing
markers. The index preserves that information for reverse analysis. -/
inductive Purify where
  | puN | puNy
  deriving DecidableEq, Repr

def paired : List (Preverb × Root) :=
  (B008.assign [Preverb.nir, .abhi] [Root.puu, .luu]).getD []

-- coverage: 3.3.28 | order28 | Only nir + pū and abhi + lū license the early ghañ in this two-by-two contrast, excluding both crossed pairs.
-- connects: Panini.Batch.B008 | Panini.Batch.B050 | order28 | Ordered correspondence of the two preverbs and two normalized roots reproduces the ghañ decisions in any sense.
theorem order28 (p : Preverb) (r : Root) (h : r = .puu ∨ r = .luu) (s : Sense) :
    (p, r) ∈ paired ↔ B050.selectGhan p r s = some .regular := by
  rcases h with rfl | rfl <;> cases p <;> rw [B050.selectGhan] <;> decide

def triples : List ((Preverb × Root) × Sense) :=
  (B008.assign ((B008.assign [Preverb.pari, .ni] [Root.nii, .go]).getD [])
    [Sense.dice, .proper]).getD []

-- coverage: 3.3.37 | order37 | Match the two preverbs, roots and senses in parallel. Pari + i in succession lies outside these two readings.
-- connects: Panini.Batch.B008 | Panini.Batch.B050 | order37 | Twice applying ordered assignment recovers exactly the winning triples in the dice and proper-conduct comparison.
theorem order37 (p : Preverb) (r : Root) (s : Sense)
    (hp : p = .pari ∨ p = .ni) (hr : r = .nii ∨ r = .go)
    (hs : s = .dice ∨ s = .proper) :
    ((p,r),s) ∈ triples ↔ B050.selectGhan p r s = some .regular := by
  rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;>
    rcases hs with rfl | rfl <;> decide

-- coverage: 3.3.29 | common_pair | Both gṝ lexemes accept both members of ud/ni under the Kāśikā's joint reading.
-- coverage: 3.3.30 | common_pair | Scattering kṝ shares the pair only with grain, excluding the homonymous harming root.
theorem common_pair (p : Preverb) (s : Sense) :
    B050.selectGhan p .sound s = B050.selectGhan p .swallow s ∧
    (B050.selectGhan p .sound s = some .regular ↔ p = .ud ∨ p = .ni) ∧
    (B050.selectGhan p .scatter s = some .regular ↔
      B050.selectGhan p .sound s = some .regular ∧ s = .grain) ∧
    B050.selectGhan p .harm s = none := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · cases p <;> rw [B050.selectGhan] <;> decide
  · simp [B050.selectGhan, B050.allow_regular]

inductive Pair where
  | ud | ni
  deriving DecidableEq, Repr

def Pair.pre : Pair → Preverb
  | .ud => .ud | .ni => .ni

inductive Extent where
  | breadth | speech | grass | seat | tree | metre (m : Metre)
  deriving DecidableEq, Repr

def Extent.sense : Extent → Sense
  | .breadth => .extent false
  | .speech => .extent true
  | .metre m => .metre m
  | _ => .ordinary

/-- Restrict the basic grade controls to the attested pairs. For 3.3.29
the input keeps the two lexical readings separate even when spelling
cannot distinguish them. The preverb of lying is upa or vi. -/
inductive Frame where
  | purify (lex : Purify) (prefixed : Bool)
  | cut (prefixed : Bool)
  | utter (p : Option Pair) (swallow : Bool)
  | scatter (p : Pair) (grain : Bool)
  | praise (ritual : Bool)
  | spread (ritual : Bool)
  | extent (meaning : Extent)
  | lift
  | collect (grip : Bool)
  | lead (dice : Bool)
  | go (proper : Bool)
  | cycle (turn : Bool)
  | lie (upa turn : Bool)
  deriving DecidableEq, Repr

def Frame.input : Frame → Preverb × Root × Sense
  | .purify _ b => (if b then .nir else .bare, .puu, .ordinary)
  | .cut b => (if b then .abhi else .bare, .luu, .ordinary)
  | .utter p b => ((p.map Pair.pre).getD .bare, if b then .swallow else .sound, .ordinary)
  | .scatter p b => (p.pre, .scatter, if b then .grain else .ordinary)
  | .praise b => (.sam, .stu, if b then .sacrifice else .ordinary)
  | .spread b => (.pra, .cover, if b then .sacrifice else .ordinary)
  | .extent e => (.vi, .cover, e.sense)
  | .lift => (.ud, .grah, .ordinary)
  | .collect b => (.sam, .grah, if b then .fist else .grain)
  | .lead b => (.pari, .nii, if b then .dice else .ordinary)
  | .go b => (.ni, .go, if b then .proper else .ordinary)
  | .cycle b => (.pari, .go, if b then .turn else .ordinary)
  | .lie upa b => (if upa then .upa else .vi, .lie, if b then .turn else .ordinary)

def Frame.pre (f : Frame) := f.input.1
def Frame.root (f : Frame) := f.input.2.1
def Frame.sense (f : Frame) := f.input.2.2

def Frame.plan (f : Frame) := B050.selectGhan f.pre f.root f.sense

def citation (r : Root) : String :=
  if r = .cover then "stF" else B050.spelling r

/-- The only consonant ending in these frames is grah, with lexical ap.
Other endings outside this lexicon are not passed to the selector. -/
def fallback (r : Root) : Base :=
  match (citation r).toList.getLast? with
  | some 'i' => B051.byEnding .i
  | some 'I' => B051.byEnding .ii
  | some 'u' => B051.byEnding .u
  | some 'U' => B051.byEnding .uu
  | some 'F' => B051.byEnding .longR
  | some 'f' => B051.byEnding .shortR
  | _ => B051.defaultOf .grah .bare

def suffix (f : Frame) : Base :=
  if f.plan.isSome then .ghan else fallback f.root

/-- Independent description of the winning marker, grouping the
sacrifice contrasts in opposite directions. -/
def winner : Frame → Base
  | .purify _ b | .cut b | .scatter _ b | .praise b | .collect b =>
    if b then .ghan else .ap
  | .utter p _ => if p.isSome then .ghan else .ap
  | .spread ritual => if ritual then .ap else .ghan
  | .extent .breadth | .extent (.metre _) | .lift => .ghan
  | .extent _ => .ap
  | .lead b | .go b | .cycle b | .lie _ b => if b then .ghan else .ac

-- coverage: 3.3.31 | selection | In the sacrificial locus use sam + stu displaces ap with ghañ.
-- coverage: 3.3.32 | selection | The ritual use of pra with the covering root instead retains ap.
-- coverage: 3.3.33 | selection | With vi, physical breadth selects ghañ where speech and the grass covering retain ap.
-- coverage: 3.3.35 | selection | Ud + grah takes ghañ over lexical ap in the ordinary non-Vedic example.
-- coverage: 3.3.36 | selection | Sam + grah distinguishes a grip and grain collection.
-- coverage: 3.3.38 | selection | Pari + i takes ghañ for succession, ac in the control for time passing.
-- coverage: 3.3.39 | selection | With vi or upa, śī takes ghañ in the turn reading and ac in the ordinary control.
-- coverage: 3.3.56 | selection | Ac is the fallback for the selected i and ī endings.
-- coverage: 3.3.57 | selection | Ap is the fallback after u, ū or ṝ on these readings outside the ghañ exceptions.
-- connects: Panini.Batch.B050 | Panini.Batch.B051 | selection | Resolve each early ghañ prescription against the later ending-based or lexical default in the same frame.
theorem selection (f : Frame) :
    suffix f = winner f ∧ (suffix f = .ghan ↔ f.plan.isSome = true) := by
  cases f with
  | purify q b => cases q <;> cases b <;> decide
  | utter p b => cases p with
    | none => cases b <;> decide
    | some z => cases z <;> cases b <;> decide
  | scatter p b => cases p <;> cases b <;> decide
  | lie u b => cases u <;> cases b <;> decide
  | extent e => cases e with
    | metre m => cases m <;> decide
    | _ => decide
  | lift => decide
  | cut b | praise b | spread b | collect b | lead b | go b | cycle b =>
    cases b <;> decide

/-! ## Realizing the suffix

Use Nominalizer's taught forms of ghañ and ap. Add the non-taddhita
ac, treating final c as a marker. The same visible a follows either
vṛddhi by the ñ marker or regular guṇa. The only penultimate case here
is the a of grah. CraftNouns.junction applies the ec replacements.
-/

def phones : Base → List B008.Phone
  | .ghan => Nominalizer.Suffix.ghan.phones
  | .ap => Nominalizer.Suffix.ap.phones
  | .ac => [B008.oral .a, .c (.stop .palatal .voiceless)]

def gradeMark (a : Base) : B170.Marker :=
  let lost := (B008.analyse (.affix false false) (phones a)).flatMap B008.Piece.lost
  if B008.Phone.c (.stop .palatal .nasal) ∈ lost then .nyit else .plain

def visible (a : Base) : List Char :=
  (B008.surface (.affix false false) (phones a)).filterMap fun x =>
    if x = B008.oral .a then some 'a' else none

-- connects: Panini.Batch.B008 | Panini.Batch.B170 | markers | All three paths retain only a. The ñ signaling vṛddhi belongs to ghañ alone.
theorem markers (a : Base) :
    B008.surface (.affix false false) (phones a) = [B008.oral .a] ∧
    visible a = ['a'] ∧ (gradeMark a = .nyit ↔ a = .ghan) := by
  cases a <;> decide

def graded (r : Root) (a : Base) : List Char :=
  let xs := (citation r).toList
  if gradeMark a = .nyit then B170.strengthen (.ordinary (gradeMark a)) xs
  else B175.regular xs .simple {kind := .ardha, first := 'a'}

def member (r : Root) (a : Base) : String :=
  String.mk (CraftNouns.junction (graded r a) (visible a))

-- coverage: 7.2.115 | independent_grades | Vowel-final members in the B050 inventory use vṛddhi with ghañ and ordinary guṇa under the ac/ap comparison.
-- coverage: 6.1.78 | independent_grades | Convert e, o, ai and au before surviving a, retaining the quantity difference.
-- connects: Panini.Batch.B050 | Panini.Derivation.CraftNouns | independent_grades | Across B050's inventory the independently graded root plus a gives its unadjusted member under both grades.
-- connects: Panini.Batch.B170 | Panini.Batch.B175 | independent_grades | Compare marked vṛddhi and ordinary guṇa without asserting the existence of every tested affix.
theorem independent_grades (r : Root) (a : Base) :
    member r a = B050.beforeA (a == .ghan) (B050.spelling r) ++ "a" := by
  cases r <;> cases a <;> decide

-- connects: Panini.Batch.B050 | Panini.Batch.B051 | quantity_matters | Long ṝ of stṝ is crucial to the ap default although it is neutralized by both grades.
theorem quantity_matters :
    B050.spelling .cover = "stf" ∧ citation .cover = "stF" ∧
    B051.byEnding .shortR = .ghan ∧ fallback .cover = .ap ∧
    member .cover .ap = "stara" ∧ member .cover .ghan = "stAra" := by decide

def iast (s : String) : String :=
  String.join (s.toList.map fun
    | 'A' => "ā" | 'I' => "ī" | 'B' => "bh" | 'S' => "ś"
    | 'z' => "ṣ" | 'R' => "ṇ" | 'N' => "ṅ" | 'w' => "ṭ"
    | 'f' => "ṛ" | 'M' => "ṃ" | c => String.singleton c)

-- connects: Panini.Batch.B051 | Panini.Batch.B050 | shared_members | On the shared root inventory the three affix histories give the same unprefixed IAST members as B051.
theorem shared_members (a : Base) :
    [(B050.Root.puu, B051.Root.puu), (.grah,.grah), (.nii,.nii),
      (.sound,.gRR), (.swallow,.gRR)].all (fun t =>
        B051.render t.2 a.affix == some (iast (member t.1 a))) = true := by
  cases a <;> decide

/-! ## Boundary operations

The original citation of nī begins with ṇ. Use it only for the
retroflexion test. For nir + p take the prior visarga stage as input.
With sam before g retain both the anusvāra and the homorganic spelling
at the pada boundary. B050 prints the latter. With vi + stara/stāra
we pass the graded form and the independently analyzed sense to B196.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.93.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.94.htm
-/

def sam (next : Sound) (onset : B192.Phone) : List String :=
  (B192.nasals B192.ordinary [] .labial onset []).flatMap fun
    | .anusvara => (B200.parasavarna .anusvara next true).filterMap fun
        | .anusvara => some "saṃ" | .bare .«ṅ» => some "saṅ" | _ => none
    | _ => []

def ud (next : Sound) : String :=
  "u" ++ String.singleton (B175.code (B200.before .dental true false next))

def satva : Extent → B196.Sense
  | .metre _ => .metre | .tree => .tree | .seat => .seat | _ => .ordinary

def metreTail (f : Frame) : String :=
  iast (B050.endMember (f.plan.getD .regular))

def attach (f : Frame) (s : String) : List String :=
  let t := iast s
  match f with
  | .extent e => (B196.compound "vi" t (satva e)).map (· ++ metreTail f)
  | .lead _ => (B198.initialN .pari true "RI" (s.drop 1)).map iast
  | .cycle _ | .go _ =>
    let p := if f.pre = .pari then "pari" else "ni"
    [iast (String.mk (B004.glide p.toList s.toList) ++ s)]
  | .collect _ => (sam .g (.stop .velar .voiced)).map (· ++ t)
  | .praise _ => (sam .s (.sib .dental)).map (· ++ t)
  | .scatter .ud _ => [ud .k ++ t]
  | .utter (some .ud) _ | .lift => [ud .g ++ t]
  | .purify _ true => B193.forms {left := "ni", right := t, origin := .bare}
  | .purify _ false | .cut false | .utter none _ => [t]
  | .cut true => ["abhi" ++ t]
  | .scatter .ni _ | .utter (some .ni) _ => ["ni" ++ t]
  | .spread _ => ["pra" ++ t]
  | .lie upa _ => [(if upa then "upa" else "vi") ++ t]

def forms (f : Frame) := attach f (member f.root (suffix f))

-- coverage: 8.3.41 | paired_boundaries | For nir + pū the nonaffixal i plus visarga before p gives ṣ.
-- coverage: 8.4.55 | paired_boundaries | Ud devoices before k of the scattering root and keeps d before g.
-- connects: Panini.Batch.B050 | Panini.Batch.B193 | paired_boundaries | Supply the computed pāva member at a nonaffixal visarga boundary.
-- connects: Panini.Batch.B050 | Panini.Batch.B200 | paired_boundaries | The same preverb pair and neighboring roots differ in the stop reaching the surface.
theorem paired_boundaries (q : Purify) (b : Bool) :
    forms (.purify q true) = ["niṣpāva"] ∧ forms (.purify q false) = ["pava"] ∧
    forms (.cut true) = ["abhilāva"] ∧ forms (.cut false) = ["lava"] ∧
    forms (.utter (some .ud) b) = ["udgāra"] ∧
    forms (.scatter .ud b) = [if b then "utkāra" else "utkara"] := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- coverage: 8.4.14 | lead_and_go | Pari retroflexes the original ṇ of nī in both dice and ordinary senses.
-- coverage: 6.1.77 | lead_and_go | Ni and pari before the vowel of graded i acquire y under both affixes.
-- connects: Panini.Batch.B050 | Panini.Batch.B198 | lead_and_go | The same preverb and grade still require root identity to predict pariṇāya versus paryāya.
-- connects: Panini.Batch.B004 | Panini.Batch.B051 | lead_and_go | The strong and weak outcomes use the same glide before ā and a.
theorem lead_and_go (b : Bool) :
    forms (.lead b) = [if b then "pariṇāya" else "pariṇaya"] ∧
    forms (.go b) = [if b then "nyāya" else "nyaya"] ∧
    forms (.cycle b) = [if b then "paryāya" else "paryaya"] := by
  cases b <;> exact ⟨rfl,rfl,rfl⟩

-- coverage: 3.3.34 | extent_forms | Use the ghañ derivative as first member of the two named metres.
-- coverage: 8.3.93 | extent_forms | Only the tree and seat controls have retroflexes with short stara in this vi sample.
-- coverage: 8.3.94 | extent_forms | Only a metrical name has retroflexes with long stāra in the same sample.
-- connects: Panini.Batch.B050 | Panini.Batch.B196 | extent_forms | Resolve length before the lexical ṣ condition and then add the rest of the metrical name.
theorem extent_forms (e : Extent) :
    forms (.extent e) = [match e with
      | .breadth => "vistāra" | .speech | .grass => "vistara"
      | .tree | .seat => "viṣṭara"
      | .metre .pankti => "viṣṭārapaṅkti" | .metre .brhati => "viṣṭārabṛhatī"] := by
  cases e with
  | metre m => cases m <;> rfl
  | _ => rfl

-- coverage: 8.4.59 | nasal_contrast | Both anusvāra and its homorganic form survive in sam + grah. Sam + stu has only anusvāra.
-- connects: Panini.Batch.B192 | Panini.Batch.B200 | nasal_contrast | The same nasal edge before g and s leads to different optionality in the two derivative families.
-- connects: Panini.Derivation.Nominalizer | Panini.Batch.B200 | nasal_contrast | The independent grah derivation is exactly the homorganic sublist for both sam readings.
theorem nasal_contrast (b : Bool) :
    forms (.collect b) =
      (if b then ["saṃgrāha","saṅgrāha"] else ["saṃgraha","saṅgraha"]) ∧
    (forms (.collect b)).tail =
      Nominalizer.derive .sam (if b then .grip else .gatherGrain) B053.action ∧
    forms .lift = Nominalizer.derive .ud .ordinary B053.action ∧
    forms (.praise b) = [if b then "saṃstāva" else "saṃstava"] ∧
    forms (.spread b) = [if b then "prastara" else "prastāra"] := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-! ## The special force of paryāye in 39

Follow the Padamañjarī on 3.3.39 (chapter link above). The new
mention of succession renews the prescription of ghañ, which then
withstands the later inuṇ even if abhividhi is expressed. Compare
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.44.htm
We use B051's nonempty finite survey as the meaning of total coverage.
Its stock of roots lacks śī. We prove the survey agrees with its test on
every represented root. This section compares only verbal action readings.
For inuṇ we stop at the suffix, before the further derivation in 5.4.15.
-/

def total (xs : List Bool) : Bool := decide (xs ≠ [] ∧ false ∉ xs)

def beforeException (f : Frame) (xs : List Bool) : B051.Affix :=
  if total xs then .inun else (suffix f).affix

def lying (upa turn : Bool) (xs : List Bool) : B051.Affix :=
  let f := Frame.lie upa turn
  if f.plan = some .regular ∧ f.sense = .turn then .ghan else beforeException f xs

-- coverage: 3.3.44 | survey | The general inuṇ test on a finite action survey agrees for every B051 entry, prior to the special renewal at 39.
theorem survey (f : Frame) (xs : List Bool) (r : B051.Root) (p : B051.Preverb)
    (s : B051.Sense) :
    beforeException f xs = .inun ↔ .inun ∈ B051.select r p s (.action xs) := by
  rw [B051.pervasion_iff, beforeException]
  cases suffix f <;> simp [total, B051.Base.affix]

-- coverage: 3.3.39 | renewal | Under both preverbs the turn reading alone preserves ghañ even on a complete survey.
-- connects: Panini.Batch.B050 | Panini.Batch.B051 | renewal | State precisely when special śī overrides the ordinary pervasion policy on arbitrary finite input.
theorem renewal (upa turn : Bool) (xs : List Bool) :
    lying upa turn xs =
      (if turn then .ghan else if total xs then .inun else .ac) ∧
    (lying upa turn xs ≠ beforeException (.lie upa turn) xs ↔
      turn = true ∧ xs ≠ [] ∧ false ∉ xs) := by
  have he : lying upa turn xs =
      if turn then .ghan else beforeException (.lie upa turn) xs := by
    cases upa <;> cases turn <;> rfl
  rw [he, beforeException, (selection _).1]
  cases turn <;> by_cases h : xs ≠ [] ∧ false ∉ xs <;>
    simp [winner, B051.Base.affix, total, h]

theorem priority (upa turn : Bool) (xs : List Bool) (r : B051.Root)
    (p : B051.Preverb) (s : B051.Sense) :
    lying upa turn xs ≠ beforeException (.lie upa turn) xs ↔
      turn = true ∧ .inun ∈ B051.select r p s (.action xs) := by
  rw [(renewal _ _ _).2, B051.pervasion_iff]

def lyingForms (upa turn : Bool) (xs : List Bool) : List String :=
  let f := Frame.lie upa turn
  if lying upa turn xs = (suffix f).affix then forms f else []

theorem turns (upa turn : Bool) (xs : List Bool) :
    lyingForms upa turn xs =
      if turn then [if upa then "upaśāya" else "viśāya"]
      else if total xs then [] else [if upa then "upaśaya" else "viśaya"] := by
  rw [lyingForms]
  rw [(renewal _ _ _).1]
  cases upa <;> cases turn <;> cases total xs <;> rfl

example : lyingForms true true [true,true] = ["upaśāya"] ∧
    lyingForms true false [true,true] = [] ∧
    lyingForms true false [true,false] = ["upaśaya"] := by decide

/-! ## Surface information

The derivative stems in this vocabulary have no independent long ā.
Consequently ā identifies ghañ in these words. Of those left, precisely
the ac controls end in aya. This is an inverse on our outputs only.
-/

def readAffix (w : String) : Base :=
  if w.toList.contains 'ā' then .ghan else if w.toList.reverse.take 3 = ['a', 'y', 'a'] then .ac else .ap

theorem evidence (f : Frame) :
    (forms f).map readAffix =
      List.replicate (match f with | .collect _ => 2 | _ => 1) (suffix f) := by
  cases f with
  | purify q b => cases q <;> cases b <;> rfl
  | utter p b => cases p with
    | none => cases b <;> rfl
    | some z => cases z <;> cases b <;> rfl
  | scatter p b => cases p <;> cases b <;> rfl
  | lie u b => cases u <;> cases b <;> rfl
  | extent e => cases e with
    | metre m => cases m <;> rfl
    | _ => rfl
  | lift => rfl
  | cut b | praise b | spread b | collect b | lead b | go b | cycle b =>
    cases b <;> rfl

theorem recover_affix {f : Frame} {w : String} (h : w ∈ forms f) :
    readAffix w = suffix f := by
  have he := List.mem_map_of_mem (f := readAffix) h
  rw [evidence, List.mem_replicate] at he
  exact he.2

theorem shared_suffix {f g : Frame} {w : String} (h : w ∈ forms f) (k : w ∈ forms g) :
    suffix f = suffix g := (recover_affix h).symm.trans (recover_affix k)

def frames : List Frame :=
  [.extent .breadth, .extent .speech, .extent .grass, .extent .seat,
   .extent .tree, .extent (.metre .pankti), .extent (.metre .brhati), .lift] ++
  [false, true].flatMap fun b =>
    [.purify .puN b, .purify .puNy b, .cut b, .utter none b,
     .utter (some .ud) b, .utter (some .ni) b, .scatter .ud b, .scatter .ni b,
     .praise b, .spread b, .collect b, .lead b, .go b, .cycle b,
     .lie false b, .lie true b]

theorem exhaustive (f : Frame) : f ∈ frames := by
  cases f with
  | purify q b => cases q <;> cases b <;> decide
  | utter p b => cases p with
    | none => cases b <;> decide
    | some z => cases z <;> cases b <;> decide
  | scatter p b => cases p <;> cases b <;> decide
  | lie u b => cases u <;> cases b <;> decide
  | extent e => cases e with
    | metre m => cases m <;> decide
    | _ => decide
  | lift => decide
  | cut b | praise b | spread b | collect b | lead b | go b | cycle b =>
    cases b <;> decide

def analyze (w : String) : List Frame :=
  frames.filter fun f => readAffix w == suffix f && (forms f).contains w

theorem analyze_iff (w : String) (f : Frame) : f ∈ analyze w ↔ w ∈ forms f := by
  simp only [analyze, List.mem_filter, exhaustive f, true_and, Bool.and_eq_true,
    beq_iff_eq, List.contains_iff_mem]
  exact and_iff_right_of_imp recover_affix

theorem lexical_ambiguity :
    analyze "niṣpāva" = [.purify .puN true, .purify .puNy true] ∧
    analyze "udgāra" = [.utter (some .ud) false, .utter (some .ud) true] ∧
    analyze "vistara" = [.extent .speech, .extent .grass] ∧
    analyze "viṣṭara" = [.extent .seat, .extent .tree] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem semantic_recovery :
    analyze "pariṇāya" = [.lead true] ∧ analyze "pariṇaya" = [.lead false] ∧
    analyze "paryāya" = [.cycle true] ∧ analyze "nyāya" = [.go true] ∧
    analyze "viṣṭāra" = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Use the ordinary masculine a-stem paradigm only outside the two
metrical compounds. They are supplied as complete stems. -/
def inflect (f : Frame) (c : B063.Case) (k : Nat) : List String :=
  if metreTail f ≠ "" then []
  else (forms f).flatMap fun w => (Paradigm.derive? w .masc c k).getD []

-- connects: Panini.Batch.B050 | Panini.Grammar.Paradigm | dice_and_time | The independently generated dice stem feeds instrumental singular. The two orders of time differ even in the nominative.
theorem dice_and_time :
    inflect (.lead true) .instr 1 = ["pariṇāyena"] ∧
    inflect (.lead false) .instr 1 = ["pariṇayena"] ∧
    inflect (.cycle true) .nom 1 = ["paryāyaḥ"] ∧
    inflect (.cycle false) .nom 1 = ["paryayaḥ"] ∧
    inflect (.lie false true) .nom 1 = ["viśāyaḥ"] ∧
    inflect (.extent (.metre .brhati)) .nom 1 = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- connects: Panini.Batch.B050 | Panini.Batch.B196 | strong_agreement | Every B050 ghañ answer belongs to the new spellings, including the two metre compounds and the homorganic sam option.
theorem strong_agreement (f : Frame) (raw : String)
    (h : B050.stem f.pre f.root f.sense = some raw) : iast raw ∈ forms f := by
  have check : frames.all (fun q =>
      (B050.stem q.pre q.root q.sense).toList.all fun x => (forms q).contains (iast x)) =
      true := by rfl
  have all := List.all_eq_true.mp check f (exhaustive f)
  simp [h] at all
  exact all

end Panini.Derivation.PrefixedActions
