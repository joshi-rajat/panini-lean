import Panini.Grammar.Perfect
import Panini.Batch.B003
import Panini.Batch.B029
import Panini.Batch.B030
import Panini.Batch.B124
import Panini.Batch.B125
import Panini.Batch.B127
import Panini.Batch.B128
import Panini.Batch.B154
import Panini.Batch.B161
import Panini.Batch.B170

/-!
# Two perfect paradigms through root replacement

Direct third-person parasmaipada liṭ in ordinary prose, at pause.
The lexical input is unprefixed brū 'speak' or veñ 'weave', with no
intervening morpheme or iṭ in these slots. The output omits accent.
These are the specific vac and vay substitutes and retained veñ.
The analysis of identically spelled independent roots is out of scope.

* Kāśikā on 2.4.53 and 6.1.17 for vac and the two copy scopes
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.53.htm
  https://sanskritdictionary.com/panini/6-1-17
* Vasu and Kāśikā on 2.4.41 for the alternatives of veñ
  https://sanskritvidya.com/panini/2/4/41
* Vowel loss before atus and us, and au in place of ṇal
  https://sanskritvidya.com/panini/6/4/64
  https://sanskritdictionary.com/panini/7-1-34
-/

namespace Panini.Derivation.RootChange

open Batch Grammar
open Batch.B063 (Count)

inductive Source where
  | speak | weave
  deriving Repr, DecidableEq

inductive Route where
  | vac | ve | vay
  deriving Repr, DecidableEq

def Route.raw : Route → String
  | .vac => "vac" | .ve => "ve" | .vay => "vay"

def routes (r : Source) (n : Count) : List Route :=
  if Perfect.classes n = [.ardhadhatuka] then
    match r with
    | .speak =>
      ((B030.rewriteVerb ⟨[], .brU, [.ardha .lit]⟩).getD []).filterMap fun v =>
        if v.root = .vac then some .vac else none
    | .weave =>
      (B029.bases B029.prose .ven .lit).filterMap fun w =>
        if w = "ve" then some .ve else if w = "vay" then some .vay else none
  else []

-- coverage: 2.4.53 | replacements | Ordinary perfect liṭ supplies the ārdhadhātuka context for obligatory brū to vac.
-- coverage: 2.4.41 | replacements | veñ in the same slots allows both retention and vay.
-- connects: Panini.Batch.B030 | Panini.Grammar.Perfect | replacements | Personal liṭ licenses the mandatory vac replacement without losing the following affix.
-- connects: Panini.Batch.B029 | Panini.Grammar.Perfect | replacements | The alternative veñ bases survive translation to the same personal context.
theorem replacements (n : Count) :
    Perfect.classes n = [.ardhadhatuka] ∧
    B030.rewriteVerb ⟨[], .brU, [.ardha .lit]⟩ = some [⟨[], .vac, [.ardha .lit]⟩] ∧
    routes .speak n = [.vac] ∧ routes .weave n = [.ve, .vay] ∧
    (routes .weave n).map Route.raw = B029.bases B029.prose .ven .lit := by
  cases n <;> decide

def kit (r : Route) (n : Count) :=
  B004.asK [.root ⟨r.raw.toList, false⟩] (Perfect.input n)

def slot : Count → B124.PerfectEnding
  | .sg => .nal | .du => .atus | .pl => .us

def citation : B124.PerfectEnding → String
  | .nal => "ṇal" | .thal => "thal" | .atus => "atus" | .us => "us"

-- coverage: 1.2.5 | ending_match | Scanning each selected base with the inherited p gives k for atus and us alone.
-- connects: Panini.Batch.B004 | Panini.Batch.B124 | ending_match | Derive the k feature used by the weaving rules from the selected base and inherited affix marks.
-- connects: Panini.Batch.B124 | Panini.Grammar.Perfect | ending_match | The three local slots preserve both citation and p-sensitive marking.
theorem ending_match (r : Route) (n : Count) :
    citation (slot n) = (Perfect.ending n).citation ∧
    B004.asK [.root ⟨r.raw.toList, false⟩] (Perfect.input n) = (slot n).kit ∧
    kit r n = decide (n ≠ .sg) := by
  cases r <;> cases n <;> decide

theorem losing_p (r : Route) :
    kit r .sg = false ∧
    B004.asK [.root ⟨r.raw.toList, false⟩]
      { Perfect.input .sg with marks := [.retroflexN] } = true := by
  cases r <;> decide

/-- Abstract out the coda. For the two substituted bases the only
onset glide is v. A final y stays in the coda throughout this operation.
This helper expresses a structural law, not a new lexical class. -/
def closed (tail : List B123.C) : B123.Block := ⟨[.v], .a, tail⟩

def paired (tail : List B123.C) (k : Bool) : B123.Copies :=
  if k then B123.double (.one (B123.vocalise (closed tail)))
  else (B123.double (.one (closed tail))).onAbhyaasa B123.vocalise

theorem paired_shape (tail : List B123.C) (k : Bool) :
    (paired tail k).first = ⟨[], .u, tail⟩ ∧
    (paired tail k).second = (if k then ⟨[], .u, tail⟩ else closed tail) := by
  cases k <;> exact ⟨rfl, rfl⟩

-- coverage: 6.1.15 | vac_copy | Before k the vac substitute vocalizes in the root prior to doubling. Merely ṅ-marked does not suffice.
-- coverage: 6.1.17 | vac_copy | With ṇal only the first vac occurrence changes. With atus and us both have u.
-- connects: Panini.Batch.B123 | Panini.Batch.B004 | vac_copy | The marker scan selects the scope of vocalization on vac after brū replacement.
theorem vac_copy (n : Count) :
    B123.perfect (B004.asK [.root ⟨Route.vac.raw.toList, false⟩] (Perfect.input n)) B123.vac =
      paired [.c] (kit .vac n) ∧
    (B123.perfect (kit .vac n) B123.vac).second =
      (if n = .sg then B123.vac else ⟨[], .u, [.c]⟩) ∧
    B123.atMarker .ngit B123.vac = B123.vac := by
  cases n <;> decide

def consonant : B123.C → Sound
  | .k => .k | .kh => .kh | .g => .g | .gh => .gh | .ng => .«ṅ»
  | .c => .c | .ch => .ch | .j => .j | .jh => .jh | .ny => .«ñ»
  | .tt => .«ṭ» | .tth => .«ṭh» | .dd => .«ḍ» | .ddh => .«ḍh» | .nn => .«ṇ»
  | .t => .t | .th => .th | .d => .d | .dh => .dh | .n => .n
  | .p => .p | .ph => .ph | .b => .b | .bh => .bh | .m => .m
  | .y => .y | .r => .r | .l => .l | .v => .v
  | .sh => .«ś» | .ss => .«ṣ» | .s => .s | .h => .h

def encode (tail : List B123.C) := (tail.map consonant).map B175.code

/-- Extract the u of the earlier occurrence by copy reduction. The
later occurrence either contracts with u or retains its v and a. -/
def collapse (d : B123.Copies) : Option (List Char) := do
  guard (d.pre = [] ∧ d.post = [] ∧ d.first.onset = [] ∧ d.first.vowel = .u)
  let c := B179.reduceCopy .other false ⟨[], .u, d.first.coda.map consonant⟩
  guard (c = ⟨[], .u, []⟩)
  let rest := encode d.second.coda
  match d.second.onset, d.second.vowel with
  | [], .u => some (B128.homogeneous [] .u .short .u .short rest)
  | [.v], .a => some ('u' :: 'v' :: 'a' :: rest)
  | _, _ => none

-- coverage: 6.1.108 | contact | The root-internal a after vocalized v disappears, while a later a would survive with arbitrary coda.
-- connects: Panini.Batch.B123 | Panini.Batch.B128 | contact | The vocalized block and the segment-level contact rule agree for arbitrary codas.
theorem contact (tail : List B123.C) :
    let q := B123.vocalise (closed tail)
    q.onset = [] ∧ q.vowel = .u ∧
    B128.samprasarana .v .root 'a' (encode tail) = 'u' :: encode q.coda ∧
    B128.samprasarana .v .later 'a' (encode tail) ≠ 'u' :: encode q.coda := by
  dsimp only
  obtain ⟨a, b⟩ := B128.vocalized_glide_kept .v (encode tail)
  refine ⟨rfl, rfl, a, ?_⟩
  rw [b]
  change 'u' :: 'a' :: encode tail ≠ 'u' :: encode tail
  intro h
  have h' := congrArg List.length h
  simp at h'

-- coverage: 7.4.60 | contracted | Reduction of a vowel-initial copy removes the entire coda, preserving it on the second member.
-- coverage: 6.1.101 | contracted | The two short u nuclei in the k branch contract to ū before the untouched coda.
-- connects: Panini.Batch.B123 | Panini.Batch.B179 | contracted | Reduce only the earlier block of a pair of arbitrary coda length.
-- connects: Panini.Batch.B179 | Panini.Batch.B128 | contracted | Removing the copy coda feeds contraction only when the second occurrence begins with u.
theorem contracted (tail : List B123.C) (k : Bool) :
    B179.reduceCopy .other false ⟨[], .u, (paired tail k).first.coda.map consonant⟩ =
      ⟨[], .u, []⟩ ∧
    (paired tail k).second.coda = tail ∧
    collapse (paired tail k) =
      some (if k then 'U' :: encode tail else 'u' :: 'v' :: 'a' :: encode tail) ∧
    (k = true → collapse (paired tail k) =
      some (B128.homogeneous [] .u .short .u .short (encode tail))) := by
  cases k
  · exact ⟨rfl, rfl, rfl, by intro h; contradiction⟩
  · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

def iast (p : List Char) : String :=
  String.mk (p.map fun c => if c = 'A' then 'ā' else if c = 'U' then 'ū' else c)

/-- The y to v option is confined to the end of the *second* vay in
the k branch. The glide y is never a second vocalization site. -/
def alternate (k : Bool) (p : List Char) : List (List Char) :=
  if k && p.getLast? == some 'y' then [p, p.dropLast ++ ['v']] else [p]

def vayCores (n : Count) : List (List Char) :=
  let copy := B124.permitted .vay .copy (slot n)
  let body := B124.permitted .vay .root (slot n)
  if copy = [.v] then
    let d := paired [.y] (body.contains .v)
    (collapse d).toList.flatMap (alternate (kit .vay n))
  else []

-- coverage: 6.1.38 | vay_agrees | Vocalize v in the licensed members of vay while retaining y as a coda.
-- coverage: 6.1.39 | vay_agrees | Vary final y with v only in the k forms after reduction and merger.
-- connects: Panini.Batch.B123 | Panini.Batch.B124 | vay_agrees | The structured double with coda y realizes exactly the permitted members of vay.
-- connects: Panini.Batch.B124 | Panini.Batch.B128 | vay_agrees | The two k alternatives arise from u plus u contraction and final glide variation.
theorem vay_agrees (n : Count) :
    B124.permitted .vay .copy (slot n) = [.v] ∧
    B124.permitted .vay .root (slot n) = (if kit .vay n then [.v] else []) ∧
    (paired [.y] (kit .vay n)).second =
      (if kit .vay n then B123.vocalise (closed [.y]) else closed [.y]) ∧
    (kit .vay n = true → collapse (paired [.y] true) =
      some (B128.homogeneous [] .u .short .u .short ['y'])) ∧
    (vayCores n).map iast = B124.vayCores (slot n) := by
  cases n <;> decide

def grade (n : Count) : List Char → List Char :=
  let mark := if (Perfect.input n).marks.contains .retroflexN then B170.Marker.nit else .plain
  B170.strengthen (.ordinary mark)

-- coverage: 7.2.116 | final_grade | The ṇ of ṇal lengthens penultimate a with any consonantal coda of length one, unlike atus and us.
-- connects: Panini.Grammar.Perfect | Panini.Batch.B170 | final_grade | Feed the retained substitute marker to the penultimate-a strengthening rule.
-- connects: Panini.Batch.B123 | Panini.Batch.B170 | final_grade | Every transcribed singleton coda passes the consonant test of the grading rule.
theorem final_grade (pre : List Char) (z : B123.C) (n : Count) :
    grade n (pre ++ 'a' :: encode [z]) =
      pre ++ (if n = .sg then 'A' else 'a') :: encode [z] := by
  have hc : B170.vocalic (B175.code (consonant z)) = false := by cases z <;> decide
  cases n
  · exact B170.marked_penultimate _ _ .nit (Or.inr rfl) hc
  · rfl
  · rfl

/-- For any singleton coda and either replacement, the marked vowel
and the coalesced vowel are mutually exclusive. This structural result
precedes the special final glide option and assumes the paired shape. -/
theorem contracted_grade (r : Route) (z : B123.C) (n : Count) :
    (collapse (paired [z] (kit r n))).map (grade n) =
      some (if n = .sg then ['u','v','A'] ++ encode [z] else
        B128.homogeneous [] .u .short .u .short (encode [z])) := by
  rw [(contracted [z] (kit r n)).2.2.1, (ending_match r n).2.2]
  cases n
  · exact congrArg some (final_grade ['u','v'] z .sg)
  · rfl
  · rfl

/-!
## Unreplaced veñ

See the Bālamanoramā on 6.1.40 for the two resolutions of ā
https://akshara.ru/sutraani/6/1/40 . In the deletion branch we compare
two computations. Copying with the earlier vowel visible gives the
same result as deferring its deletion until after copying. The original
e has already been replaced in this comparison.
-/

def retained (n : Count) : List B125.Stem :=
  let intact := fun m => B124.weaveHead .ven m (slot n) = B125.Root.ve.stem.spell
  if intact .copy ∧ intact .root then B125.stems .ve .lit {} else []

-- coverage: 6.1.40 | ve_protected | Unreplaced veñ excludes both potential vocalizations, including the copy in non-k liṭ.
-- coverage: 6.1.45 | ve_protected | The intact final e of veñ gives ā before liṭ.
-- connects: Panini.Batch.B124 | Panini.Batch.B125 | ve_protected | The prohibition preserves the ec input for replacement by ā in all three slots.
theorem ve_protected (n : Count) (m : B124.Member) :
    B124.permitted .ven m (slot n) = [] ∧
    B124.weaveHead .ven m (slot n) = B125.Root.ve.stem.spell ∧
    B124.weaveHead .vay .copy (slot n) ≠ B125.Root.ve.stem.spell ∧
    retained n = [⟨"v","ā",""⟩] := by
  cases n <;> cases m <;> decide

def edited (s : B125.Stem) (n : Count) : String :=
  let e := Perfect.ending n
  match B161.perfectEdit s.spell.toList e.citation with
  | none => e.text
  | some edit => edit.applyTo e.text

def asSegments (w : String) : List Char :=
  if w = "au" then ['O'] else w.toList

def endingA (s : B125.Stem) (n : Count) : B154.Ending :=
  ⟨asSegments (edited s n), if kit .ve n then .kit else .plain,
    decide (Perfect.classes n = [.ardhadhatuka]), false⟩

-- coverage: 7.1.34 | ve_ending | The ā resulting from e licenses replacement of ṇal by au in the singular alone.
-- coverage: 6.4.64 | ve_ending | The ā survives before au and drops before the derived k endings atus and us.
-- connects: Panini.Batch.B125 | Panini.Batch.B161 | ve_ending | Using the unedited e prematurely would miss the whole-ending substitution in the singular.
-- connects: Panini.Batch.B161 | Panini.Batch.B154 | ve_ending | The output of perfect ending substitution enters the vowel and k tests for ā loss.
theorem ve_ending (s : B125.Stem) (n : Count) (h : s ∈ retained n) :
    B161.perfectEdit B125.Root.ve.stem.spell.toList (Perfect.ending n).citation = none ∧
    edited s n = (if n = .sg then "au" else (Perfect.ending n).text) ∧
    (endingA s n).vocalic = true ∧
    B154.beforeVowel s.onset.toList (endingA s n) =
      (if n = .sg then ['v','A'] else ['v']) := by
  rw [(ve_protected n .root).2.2.2, List.mem_singleton] at h
  subst s
  cases n <;> decide

def trigger (w : String) : B003.Trigger :=
  ⟨if w = "au" then ["au"] else w.toList.map String.singleton, true⟩

/-- Record the lost nucleus only when the ā deletion has fired. -/
def history (s : B125.Stem) (n : Count) : B003.LocalEdit :=
  let base := B154.beforeVowel s.onset.toList (endingA s n)
  if base = s.onset.toList then
    B003.lostFinal [s.onset] s.nucleus (trigger (edited s n))
  else ⟨[s.onset], [s.nucleus], [s.nucleus], [], none⟩

-- coverage: 1.1.59 | copy_history | Affected atus and us permit recovery of the deleted ā for copying alone, agreeing with deferred deletion.
-- coverage: 7.4.59 | copy_history | The ā visible to reduplication shortens to a in the copy of the retained route.
-- connects: Panini.Batch.B154 | Panini.Batch.B003 | copy_history | The shortened surface after ā loss cannot supply the copy without access to the original nucleus.
theorem copy_history (s : B125.Stem) (n : Count) (h : s ∈ retained n) :
    let e := history s n
    B003.copyStep B003.copyLongA e = B003.deferEdit B003.copyLongA e ∧
    B003.view e .copy = ["v","ā"] ∧
    B003.copyStep B003.copyLongA e = some (["v","a"] ++ e.surface) ∧
    (B003.copyLongA e.surface = none ↔
      B154.beforeVowel s.onset.toList (endingA s n) = s.onset.toList) ∧
    (B003.copyLongA e.surface = none ↔ kit .ve n = true) := by
  rw [(ve_protected n .root).2.2.2, List.mem_singleton] at h
  subst s
  cases n <;> decide

/-- A narrow junction handler. The copied base must end either in ā
before au or in the retained consonant after deletion. -/
def joinA (left : List String) (right : String) : List String :=
  if left.getLast? = some "ā" ∧ right = "au" then
    B127.realize (String.join left.dropLast) (.internal .long) (.plain .au) ""
  else if left.getLast? = some "v" then [String.join left ++ right]
  else []

def openWords (n : Count) : List String :=
  (retained n).flatMap fun s =>
    (B003.copyStep B003.copyLongA (history s n)).toList.flatMap fun left =>
      joinA left (edited s n)

-- coverage: 6.1.88 | ve_junction | Internal ā plus substituted au gives a single au. The other slots instead retain all ending sounds.
-- connects: Panini.Batch.B161 | Panini.Batch.B127 | ve_junction | Substitution of au supplies the ec vowel for vṛddhi at the internal junction.
theorem ve_junction (n : Count) :
    openWords n = (if n = .sg then
      (B161.perfectEdit "vā".toList (Perfect.ending n).citation).toList.flatMap fun e =>
        if e.applyTo (Perfect.ending n).text = "au" then
          B127.realize "vav" (.internal .long) (.plain .au) ""
        else []
      else ["vav" ++ (Perfect.ending n).text]) ∧
    (openWords n = ["vavau"] ↔ n = .sg) := by
  cases n <;> decide

/-!
## Preserve the branch, then resolve the ending and final s

A replacement carries an ungraded SLP1 core. Retention carries the
ā-edit and its triggering ending because the surface alone would omit
the copy input. The slot gives access to both the original tiṅ ending
and the substitute citation independently of their audible segments.
-/

inductive Track where
  | replacement (core : List Char)
  | retention (e : B003.LocalEdit) (suffix : String)
  deriving Repr, DecidableEq

def tracks (r : Route) (n : Count) : List Track :=
  match r with
  | .vac => (collapse (B123.perfect (kit r n) B123.vac)).toList.map .replacement
  | .vay => (vayCores n).map .replacement
  | .ve => (retained n).map fun s => .retention (history s n) (edited s n)

def Track.attach (n : Count) : Track → List String
  | .replacement p => [iast (grade n p) ++ (Perfect.ending n).text]
  | .retention e suffix =>
    (B003.copyStep B003.copyLongA e).toList.flatMap fun left => joinA left suffix

-- connects: Panini.Batch.B123 | Panini.Batch.B170 | vac_grade | Only the uncontracted vac core receives the lengthened penultimate a before ṇal.
theorem vac_grade (n : Count) :
    (tracks .vac n).flatMap (Track.attach n) =
      (collapse (B123.perfect (kit .vac n) B123.vac)).toList.map
        (fun p => iast (B170.strengthen (.ordinary (if n = .sg then .nit else .plain)) p)
          ++ (Perfect.ending n).text) ∧
    (tracks .vac n).flatMap (Track.attach n) =
      [(if n = .sg then "uvāc" else "ūc") ++ (Perfect.ending n).text] := by
  cases n <;> decide

theorem ve_attach (n : Count) :
    (tracks .ve n).flatMap (Track.attach n) = openWords n := by
  cases n <;> decide

structure Trace where
  source : Source
  number : Count
  route : Route
  stage : Track
  joined : String
  surface : String
  deriving Repr, DecidableEq

def Trace.original (t : Trace) := Perfect.original t.number
def Trace.ending (t : Trace) := Perfect.ending t.number
def Trace.marked (t : Trace) := kit t.route t.number

def derive (r : Source) (n : Count) : List Trace :=
  (routes r n).flatMap fun path =>
    (tracks path n).flatMap fun stage =>
      (stage.attach n).filterMap fun joined =>
        (Perfect.atPause joined.toList).map fun form =>
          ⟨r, n, path, stage, joined, form⟩

/-- Both directions hold for arbitrary candidate records. Changing a
single field cannot produce a valid trace unless that new combination
is itself supported by all the upstream steps. -/
theorem derive_iff (r : Source) (n : Count) (t : Trace) :
    t ∈ derive r n ↔ t.source = r ∧ t.number = n ∧ t.route ∈ routes r n ∧
      t.stage ∈ tracks t.route n ∧ t.joined ∈ t.stage.attach n ∧
      Perfect.atPause t.joined.toList = some t.surface := by
  rcases t with ⟨s, m, path, phase, joined, word⟩
  simp [derive, List.mem_flatMap, List.mem_filterMap, and_assoc]
  constructor
  · rintro ⟨p, hp, q, hq, j, hj, w, hw, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, hp, hq, hj, hw⟩
  · rintro ⟨rfl, rfl, hp, hq, hj, hw⟩
    exact ⟨path, hp, phase, hq, joined, hj, word, hw, rfl, rfl, rfl, rfl, rfl, rfl⟩

def forms (r : Source) (n : Count) := (derive r n).map Trace.surface
def paradigm (r : Source) := [Count.sg, .du, .pl].map (forms r)

theorem paradigms :
    paradigm .speak = [["uvāca"], ["ūcatuḥ"], ["ūcuḥ"]] ∧
    paradigm .weave = [["vavau", "uvāya"], ["vavatuḥ", "ūyatuḥ", "ūvatuḥ"],
      ["vavuḥ", "ūyuḥ", "ūvuḥ"]] := by
  decide

theorem branch_counts (n : Count) :
    (derive .speak n).map Trace.route = [.vac] ∧
    (derive .weave n).map Trace.route =
      (if n = .sg then [.ve, .vay] else [.ve, .vay, .vay]) := by
  cases n <;> decide

def entries : List Trace :=
  [Source.speak, .weave].flatMap fun r => [Count.sg, .du, .pl].flatMap (derive r)

def analyse (word : String) : List Trace :=
  entries.filter fun t => decide (t.surface = word)

theorem entries_exact (t : Trace) :
    t ∈ entries ↔ t ∈ derive t.source t.number := by
  unfold entries
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨r, _, n, _, h⟩
    obtain ⟨e, f, _⟩ := (derive_iff r n t).mp h
    rw [e, f]
    exact h
  · intro h
    exact ⟨t.source, by cases t.source <;> decide,
      t.number, by cases t.number <;> decide, h⟩

theorem analyse_iff (word : String) (t : Trace) :
    t ∈ analyse word ↔ t ∈ derive t.source t.number ∧ t.surface = word := by
  simp [analyse, entries_exact]

theorem eleven_distinct :
    (entries.map Trace.surface).length = 11 ∧ (entries.map Trace.surface).Nodup := by
  change ((paradigm .speak ++ paradigm .weave).flatten).length = 11 ∧
    ((paradigm .speak ++ paradigm .weave).flatten).Nodup
  rw [paradigms.1, paradigms.2]
  decide

private theorem only_match (ts : List Trace) (t : Trace)
    (hn : (ts.map Trace.surface).Nodup) (ht : t ∈ ts) :
    (ts.filter fun x => decide (x.surface = t.surface)) = [t] := by
  induction ts with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ht with eq | h
    · subst x
      rw [List.filter_cons_of_pos (by simp)]
      have empty : (xs.filter fun y => decide (y.surface = t.surface)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy he
        exact hn.1 (List.mem_map.mpr ⟨y, hy, of_decide_eq_true he⟩)
      rw [empty]
    · have ne : x.surface ≠ t.surface := by
        intro he
        exact hn.1 (List.mem_map.mpr ⟨t, h, he.symm⟩)
      rw [List.filter_cons_of_neg (by simpa using ne)]
      exact ih hn.2 h

/-- Within these six cells the spelling recovers the entire derivation,
including the retained vowel history and the optional glide choice. -/
theorem round_trip (r : Source) (n : Count) (t : Trace) (ht : t ∈ derive r n) :
    analyse t.surface = [t] := by
  obtain ⟨e, f, _⟩ := (derive_iff r n t).mp ht
  apply only_match entries t eleven_distinct.2
  rw [entries_exact, e, f]
  exact ht

theorem absent (word : String) :
    analyse word = [] ↔ word ∉ (paradigm .speak ++ paradigm .weave).flatten := by
  change analyse word = [] ↔ word ∉ entries.map Trace.surface
  simp [analyse, List.filter_eq_nil_iff, List.mem_map]

/-- Invert only the scope of saṃprasāraṇa, leaving the true ending,
grading and final consonant rules in force. -/
def wrongScope (n : Count) : Option String := do
  let core ← collapse (B123.perfect (!kit .vac n) B123.vac)
  Perfect.atPause (iast (grade n core) ++ (Perfect.ending n).text).toList

theorem wrong_scope_rejected (n : Count) :
    wrongScope n = some (match n with
      | .sg => "ūca" | .du => "uvacatuḥ" | .pl => "uvacuḥ") ∧
    (wrongScope n).toList.flatMap analyse = [] := by
  cases n <;> decide

theorem reject_shortcuts :
    analyse "uvāva" = [] ∧ analyse "vavāa" = [] := by
  rw [absent, absent, paradigms.1, paradigms.2]
  decide

end Panini.Derivation.RootChange
