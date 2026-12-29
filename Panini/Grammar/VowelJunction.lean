import Panini.GradeAgreement
import Panini.Integration.FirstVowel
import Panini.Integration.Protection

/-!
# An ordinary vowel junction

One unaccented contact in continuous speech, with the two vowels already
segmented. The result is the replacement at that contact, in unspaced IAST.
Each result keeps its operation, so a preserved pair such as i + u remains
distinguishable from a diphthong or from another analysis. Prefixes and tails
are opaque. No tokenizer, lexical analysis or global derivation order is inferred.

* `word` means separate words outside compounds. The common primary sandhi
  and Śākalya's shortened hiatus are included. We exclude exceptional lexical
  cases such as go, om and eti, preverb-specific operations, Vedic readings,
  pluta and subsequent optional deletion of y/v.
* `internal` means an ordinary non-pada-final contact with no more specific
  affix or stem rule in force. It includes 6.1.97. In particular the am
  comparison in FirstVowel should be used for that *specific* nominal context.
* The comparison takes the ṛ–ḷ vārttika of 1.1.9. The simple-vowel merger
  for the entire ṛ, ṝ, ḷ family is ṝ. We omit the further vārttika alternatives
  with doubled liquids. B128 itself only models a, i, u and ṛ series.
* The protection flag records an already licensed pragṛhya reading. An
  internal contact with this flag is rejected. For supplied analyses use
  `analysed` below. The reading carries any nasalization separately.

Sources for the choices, in addition to the rule notes in the batch modules:
* https://www.learnsanskrit.org/static/pdf/vyakarana.pdf#page=56
* https://www.arshavidyacenter.org/wp-content/uploads/Sanskrit/SanskritGrammar2Sandhi.pdf#page=51
* https://sanskritvidya.com/panini/6/1/97
* https://avg-sanskrit.org/sutras/6-1-109.html
* https://avg-sanskrit.org/sutras/6-1-125.html
* https://sanskritvidya.com/hi/panini/6/1/127
* https://sanskritvidya.com/hi/panini/6/1/128
-/

namespace Panini.Grammar.VowelJunction

open Batch
open B127 (V)
open GradeAgreement (toInitial)
open Integration

inductive Scope where
  | word | internal
  deriving DecidableEq, Repr

inductive Operation where
  | lengthen | guna | vrddhi | yan | expand | keepFirst | keepSecond
  | hiatus | preserve
  deriving DecidableEq, Repr

structure Result where
  operation : Operation
  text : String
  deriving DecidableEq, Repr

/-- The surface over arbitrary fixed surrounding text. -/
def Result.surface (out : Result) (before after : String) : String :=
  before ++ out.text ++ after

private def base (x : V) : Sound := (toInitial x).base
private def isAk (x : V) : Bool := decide (base x ∈ decode .a 2)
private def isIk (x : V) : Bool := Initial.ik (toInitial x)
private def akin (x y : V) : Bool := Initial.savarnaWithVarttika (base x) (base y)

/-- Translate a real vowel to B126's phone type, retaining its duration. -/
def phone : V → B126.Phone
  | .aa => .aa
  | .ii => .ii
  | .uu => .uu
  | .rr => .rr
  | v => .p (base v)

theorem phone_correct (v : V) :
    (phone v).vowel = true ∧ (phone v).radical = (toInitial v).base := by
  cases v <;> decide

/-- Only the characters needed for yaṇ and the four ec expansions. -/
private def expansionChar : B126.Phone → Option Char
  | .p .a => some 'a'
  | .aa => some 'ā'
  | .p .y => some 'y'
  | .p .v => some 'v'
  | .p .r => some 'r'
  | .p .l => some 'l'
  | _ => none

private def expandLeft (op : Operation) (x y : V) : List Result :=
  let letters := (B126.beforeVowel (phone x)).mapM expansionChar
  letters.toList.map fun xs => ⟨op, String.mk xs ++ y.text⟩

/-- For the homogeneous merger alone the short ḷ member uses the same
long representative as ṛ. The original right vowel survives everywhere
else, and ḷ yields l before a dissimilar vowel. -/
private def forLength : V → Option (B128.Series × B128.Qty)
  | .a => some (.a, .short)
  | .aa => some (.a, .long)
  | .i => some (.i, .short)
  | .ii => some (.i, .long)
  | .u => some (.u, .short)
  | .uu => some (.u, .long)
  | .r | .l => some (.r, .short)
  | .rr => some (.r, .long)
  | _ => none

private def merge (x y : V) : List Result :=
  match forLength x, forLength y with
  | some (s, q), some (t, n) =>
      [⟨.lengthen, FirstVowel.render (B128.homogeneous [] s q t n [])⟩]
  | _, _ => []

private def grade (scope : Scope) (x y : V) : List Result :=
  let quantity : B127.Quantity := if x = .a then .short else .long
  let left := match scope with
    | .word => B127.Left.pada quantity
    | .internal => B127.Left.internal quantity
  let op : Operation :=
    if scope = .internal ∧ x = .a ∧ y.isGuna then .keepSecond
    else if isIk y then .guna else .vrddhi
  (B127.alternatives left (.plain y)).map fun s => ⟨op, s⟩

/-- One primary branch. Internal short a before guṇa takes priority over
the otherwise overlapping merger and vṛddhi tests. Homogeneous simple
vowels take priority over yaṇ. Word-final e/o + short a precedes expansion. -/
def primary (scope : Scope) (x y : V) : List Result :=
  if scope = .internal ∧ x = .a ∧ Initial.guna (toInitial y) then grade scope x y
  else if isAk x && akin x y then merge x y
  else if base x = .a then grade scope x y
  else if isIk x then expandLeft .yan x y
  else if scope = .word ∧ base x ∈ decode .e 3 ∧ y = .a then
    let v : B128.Eng := if x = .e then .e else .o
    [⟨.keepFirst, String.mk (B128.engStep [] v .word .ordinary .low ['a'])⟩]
  else expandLeft .expand x y

/-! ## Independent target table for the primary operation

The following specification uses the individual vowel names and literal
replacement spellings. It does not call the batch algorithms, the
Śivasūtra decoder, the savarṇa decision or the dispatch procedure.
-/

private def afterA : V → Result
  | .a | .aa => ⟨.lengthen, "ā"⟩
  | .i | .ii => ⟨.guna, "e"⟩
  | .u | .uu => ⟨.guna, "o"⟩
  | .r | .rr => ⟨.guna, "ar"⟩
  | .l => ⟨.guna, "al"⟩
  | .e | .ai => ⟨.vrddhi, "ai"⟩
  | .o | .au => ⟨.vrddhi, "au"⟩

def target (scope : Scope) (x y : V) : Result :=
  match x with
  | .a =>
      if scope = .internal ∧ y ∈ [V.a, .e, .o] then ⟨.keepSecond, y.text⟩
      else afterA y
  | .aa => afterA y
  | .i | .ii => if y = .i ∨ y = .ii then ⟨.lengthen, "ī"⟩ else ⟨.yan, "y" ++ y.text⟩
  | .u | .uu => if y = .u ∨ y = .uu then ⟨.lengthen, "ū"⟩ else ⟨.yan, "v" ++ y.text⟩
  | .r | .rr | .l =>
      if y ∈ [V.r, .rr, .l] then ⟨.lengthen, "ṝ"⟩
      else ⟨.yan, (if x = .l then "l" else "r") ++ y.text⟩
  | .e | .o =>
      if scope = .word ∧ y = .a then ⟨.keepFirst, x.text⟩
      else ⟨.expand, (if x = .e then "ay" else "av") ++ y.text⟩
  | .ai => ⟨.expand, "āy" ++ y.text⟩
  | .au => ⟨.expand, "āv" ++ y.text⟩

-- coverage: 6.1.77 | primary_eq | Dissimilar ik gets y, v, r or l after exclusion of the homogeneous pairs, with ḷ distinguished from ṛ.
-- coverage: 6.1.78 | primary_eq | The four ec expansions preserve the right vowel outside the word-final e or o plus short a exception.
-- coverage: 6.1.87 | primary_eq | a and ā before seven ik onsets give e, o, ar or al at the ordinary contacts.
-- coverage: 6.1.88 | primary_eq | a and ā before ec give ai or au outside the internal short-a exception.
-- coverage: 6.1.97 | primary_eq | Non-final short a takes the second vowel before a, e or o in the plain internal domain.
-- coverage: 6.1.101 | primary_eq | Like simple vowels lengthen except internal short a plus short a, with the stated ṛ and ḷ convention.
-- coverage: 6.1.109 | primary_eq | Plain word-final e and o absorb short a where an internal junction would expand them.
-- connects: Panini.Batch.B126 | Panini.Initial | primary_eq | The savarṇa and ik tests select precisely the table's glide and expansion outputs for all thirteen vowels.
-- connects: Panini.Batch.B127 | Panini.Batch.B128 | primary_eq | Resolve grades, homogeneous contraction and word-final pūrvarūpa against an independent two-scope table.
-- connects: Panini.GradeAgreement | Panini.Integration.FirstVowel | primary_eq | Combine the quantity-preserving vowel translation and SLP1 rendering at every merger.
theorem primary_eq (scope : Scope) (x y : V) :
    primary scope x y = [target scope x y] := by
  cases scope <;> cases x <;> cases y <;> decide

/-! ## Optional shortened hiatus

On the exact B129 domain, retain its optional tail after verifying below
that its first candidate is our primary one. For additional vowels use
the decoded classes and the short liquid condition. A shared outcome
from both 6.1.127 and 6.1.128 is emitted once.
-/

def analysisPhone : V → Pragrhya.Phone
  | .aa => .longA
  | .ii => .longI
  | .uu => .longU
  | .rr => .longR
  | v => .listed (base v)

private def shortOnset : V → Option B129.Quality
  | .a => some .a
  | .i => some .i
  | .u => some .u
  | .r => some .vocalicR
  | _ => none

private def shortened : V → V
  | .aa => .a
  | .ii => .i
  | .uu => .u
  | .rr => .r
  | v => v

def hiatus (x y : V) : Result := ⟨.hiatus, (shortened x).text ++ y.text⟩

def optional (x y : V) : List Result :=
  match Protection.simple (analysisPhone x), shortOnset y with
  | some (q, d), some r =>
      ((B129.boundary q d false (.ordinary r)).drop 1).map fun xs => ⟨.hiatus, String.mk xs⟩
  | _, _ =>
      if (isIk x && !akin x y) || (isAk x && decide (y = .r ∨ y = .l)) then
        [hiatus x y]
      else []

/-- Eligibility by vowel names, independent of the executable classifier.
For a liquid on the left, only long ṝ on the right is both homogeneous
and outside the short-liquid condition. -/
def MayShorten (x y : V) : Prop :=
  match x with
  | .a | .aa => y = .r ∨ y = .l
  | .i | .ii => y ≠ .i ∧ y ≠ .ii
  | .u | .uu => y ≠ .u ∧ y ≠ .uu
  | .r | .rr | .l => y ≠ .rr
  | .e | .o | .ai | .au => False

instance (x y : V) : Decidable (MayShorten x y) := by
  unfold MayShorten
  split <;> infer_instance

-- coverage: 6.1.127 | shortening_grounds | A noncompound word-final ik before a dissimilar vowel licenses shortened hiatus.
-- coverage: 6.1.128 | shortening_grounds | The extra ground covers every simple vowel before short ṛ or ḷ, including homogeneous pairs.
theorem shortening_grounds (x y : V) :
    MayShorten x y ↔
      (Initial.ik (toInitial x) = true ∧
        Initial.savarnaWithVarttika (toInitial x).base (toInitial y).base = false) ∨
      ((toInitial x).base ∈ decode .a 2 ∧ (y = .r ∨ y = .l)) := by
  cases x <;> cases y <;> decide

theorem shared_grounds_iff (x y : V) :
    ((Initial.ik (toInitial x) = true ∧
        Initial.savarnaWithVarttika (toInitial x).base (toInitial y).base = false) ∧
      ((toInitial x).base ∈ decode .a 2 ∧ (y = .r ∨ y = .l))) ↔
      (x ∈ [V.i, .ii, .u, .uu] ∧ y ∈ [V.r, .l]) := by
  cases x <;> cases y <;> decide

theorem optional_eq (x y : V) :
    optional x y = if MayShorten x y then [hiatus x y] else [] := by
  cases x <;> cases y <;> decide

/-- The low-level API. A protection claim is meaningful only at a word end.
An empty result signals incompatible inputs. -/
def enumerate (scope : Scope) (pragrhya : Bool) (x y : V) : List Result :=
  if pragrhya then
    if scope = .word then [⟨.preserve, x.text ++ y.text⟩] else []
  else primary scope x y ++ (if scope = .word then optional x y else [])

/-- Candidate relation in terms of the independent target and hiatus tables. -/
def Licensed (scope : Scope) (pragrhya : Bool) (x y : V) (out : Result) : Prop :=
  (pragrhya = true ∧ scope = .word ∧ out = ⟨.preserve, x.text ++ y.text⟩) ∨
  (pragrhya = false ∧
    (out = target scope x y ∨ (scope = .word ∧ MayShorten x y ∧ out = hiatus x y)))

/-- Soundness and completeness, with each spelling paired with its operation. -/
theorem mem_enumerate_iff {scope : Scope} {pragrhya : Bool} {x y : V} {out : Result} :
    out ∈ enumerate scope pragrhya x y ↔ Licensed scope pragrhya x y out := by
  cases scope <;> cases pragrhya <;> by_cases h : MayShorten x y <;>
    simp [enumerate, primary_eq, optional_eq, Licensed, h]

-- coverage: 6.1.125 | protected_word | A supplied pragṛhya analysis suppresses ordinary and shortened alternatives for every word-final vowel pair.
theorem protected_word (x y : V) :
    enumerate .word true x y = [⟨.preserve, x.text ++ y.text⟩] := by rfl

theorem rejected_iff (scope : Scope) (pragrhya : Bool) (x y : V) :
    enumerate scope pragrhya x y = [] ↔ scope = .internal ∧ pragrhya = true := by
  cases scope <;> cases pragrhya <;> simp [enumerate, primary_eq]

theorem two_iff (scope : Scope) (pragrhya : Bool) (x y : V) :
    (enumerate scope pragrhya x y).length = 2 ↔
      scope = .word ∧ pragrhya = false ∧ MayShorten x y := by
  cases scope <;> cases pragrhya <;> by_cases h : MayShorten x y <;>
    simp [enumerate, primary_eq, optional_eq, h]

theorem distinct_texts (scope : Scope) (pragrhya : Bool) (x y : V) :
    ((enumerate scope pragrhya x y).map Result.text).Nodup := by
  have hd : (target .word x y).text ≠ (hiatus x y).text := by
    cases x <;> cases y <;> decide
  cases scope <;> cases pragrhya <;> by_cases h : MayShorten x y <;>
    simp [enumerate, primary_eq, optional_eq, h, hd]

/-- All differences between the two *primary* unprotected tables. The
additional external hiatus paths are characterized separately by two_iff. -/
theorem scope_difference_iff (x y : V) :
    primary .word x y ≠ primary .internal x y ↔
      (x = .a ∧ y ∈ [V.a, .e, .o]) ∨ (x ∈ [V.e, .o] ∧ y = .a) := by
  rw [primary_eq, primary_eq]
  cases x <;> cases y <;> decide

/-- Insert each candidate between the supplied flanks. This is a printing
operation, not a second pass of lexical or phonological analysis. -/
def surfaces (before : String) (scope : Scope) (pragrhya : Bool) (x y : V)
    (after : String) : List String :=
  (enumerate scope pragrhya x y).map fun out => out.surface before after

theorem mem_surfaces_iff {before after word : String} {scope : Scope} {pragrhya : Bool}
    {x y : V} :
    word ∈ surfaces before scope pragrhya x y after ↔
      ∃ out, Licensed scope pragrhya x y out ∧ before ++ out.text ++ after = word := by
  simp only [surfaces, List.mem_map, mem_enumerate_iff, Result.surface]

theorem surface_examples :
    surfaces "nar" .word false .a .i "ndra" = ["narendra"] ∧
    surfaces "dev" .word false .a .r "ṣi" = ["devarṣi", "devaṛṣi"] ∧
    surfaces "dadh" .word false .i .a "tra" = ["dadhyatra", "dadhiatra"] ∧
    surfaces "phal" .word true .e .a "tra" = ["phaleatra"] := by decide

/-! ## Grid audit

The pair inventory is explicit and exhaustive. Counts below follow from
the independent table, with `primary_eq` and `two_iff` identifying the
actual results represented in each count.
-/

def vowels : List V := [.a, .aa, .i, .ii, .u, .uu, .r, .rr, .l, .e, .ai, .o, .au]

def grid : List (V × V) := vowels.flatMap fun x => vowels.map (x, ·)

theorem grid_complete (x y : V) : (x, y) ∈ grid := by
  have all (v : V) : v ∈ vowels := by cases v <;> decide
  exact List.mem_flatMap.mpr ⟨x, all x, List.mem_map.mpr ⟨y, all y, rfl⟩⟩

section Counts
-- Kernel reduction traverses the 169-element list when comparing the tallies.
set_option maxRecDepth 4096

theorem grid_size : grid.length = 169 ∧ grid.Nodup := by
  have distinct : vowels.Pairwise (· ≠ ·) := by decide
  refine ⟨by decide, List.pairwise_flatMap.mpr ⟨?_, ?_⟩⟩
  · intro x _
    exact distinct.map (x, ·) fun _ _ h eq => h (Prod.mk.inj eq).2
  · apply distinct.imp
    intro x y hxy a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact fun eq => hxy (Prod.mk.inj eq).1

def profile (scope : Scope) : List (Operation × Nat) :=
  [Operation.lengthen, .guna, .vrddhi, .yan, .expand, .keepFirst, .keepSecond].map
    fun op => (op, grid.countP fun p => decide ((target scope p.1 p.2).operation = op))

theorem word_counts :
    profile .word = [(.lengthen, 21), (.guna, 14), (.vrddhi, 8), (.yan, 74),
      (.expand, 50), (.keepFirst, 2), (.keepSecond, 0)] := by decide

theorem internal_counts :
    profile .internal = [(.lengthen, 20), (.guna, 14), (.vrddhi, 6), (.yan, 74),
      (.expand, 52), (.keepFirst, 0), (.keepSecond, 3)] := by decide

theorem optional_count :
    grid.countP (fun p => decide (MayShorten p.1 p.2)) = 84 := by decide

end Counts

/-! ## Independent check against B129's ordinary two-word subdomain -/

def asV (q : B129.Quality) (d : B128.Qty) : V :=
  FirstVowel.asVowel (match q with
    | .a => .a | .i => .i | .u => .u | .vocalicR => .r) d

def duration : B128.Qty → B129.Duration
  | .short => .short
  | .long => .long

-- connects: Panini.Batch.B129 | Panini.Integration.FirstVowel | b129_exact | Both lengths in all four simple series before the four short onsets agree in spelling and order, with and without protection.
theorem b129_exact (q : B129.Quality) (d : B128.Qty) (next : B129.Following) (p : Bool) :
    (enumerate .word p (asV q d) (asV next.onset .short)).map (fun o => o.text.toList) =
      B129.boundary q (duration d) p next := by
  cases next with
  | ordinary r => cases q <;> cases d <;> cases r <;> cases p <;> decide
  | upasthita => cases q <;> cases d <;> cases p <;> decide

/-! ## A supplied morphological analysis

This layer uses the actual designation engine. The flag `iti` identifies
non-Vedic iti, which must start with short i. For all other words the
preceding word is classified in the ordinary following context. A consonant
on the left, or an incompatible iti onset, licenses no vowel-junction path.
Each returned path retains its source reading, including nasalization.
-/

def vowelOf? : Pragrhya.Phone → Option V
  | .longA => some .aa
  | .longI => some .ii
  | .longU => some .uu
  | .longR => some .rr
  | .listed .a => some .a
  | .listed .i => some .i
  | .listed .u => some .u
  | .listed .«ṛ» => some .r
  | .listed .«ḷ» => some .l
  | .listed .e => some .e
  | .listed .o => some .o
  | .listed .ai => some .ai
  | .listed .au => some .au
  | .listed _ => none

theorem vowelOf_roundtrip (v : V) : vowelOf? (analysisPhone v) = some v := by
  -- Emit the shared equation lemmas here so clients use one implementation.
  cases v <;> simp only [analysisPhone] <;> rfl

theorem vowelOf_domain (x : Pragrhya.Phone) :
    (vowelOf? x).isSome = true ↔ Pragrhya.Vowel x := by
  unfold Pragrhya.Vowel
  cases x with
  | listed letter => cases letter <;> decide
  | _ => decide

def fromReading (r : Pragrhya.Reading) (y : V) : List Result :=
  (vowelOf? r.last).toList.flatMap fun x => enumerate .word r.pragrhya x y

def analysed (w : Pragrhya.Form) (y : V) (iti : Bool := false) :
    List (Pragrhya.Reading × Result) :=
  if iti = true ∧ y ≠ .i then []
  else
    let c := if iti then Pragrhya.Following.nonVedicIti else .other
    (Pragrhya.readings w c).flatMap fun r => (fromReading r y).map (r, ·)

-- connects: Panini.Pragrhya | Panini.Batch.B127 | mem_analysed_iff | A returned path requires a licensed designation reading, a compatible onset and a permitted output in the full thirteen-vowel relation.
theorem mem_analysed_iff {w : Pragrhya.Form} {y : V} {iti : Bool}
    {r : Pragrhya.Reading} {out : Result} :
    (r, out) ∈ analysed w y iti ↔
      (iti = true → y = .i) ∧
      r ∈ Pragrhya.readings w (if iti then .nonVedicIti else .other) ∧
      ∃ x, vowelOf? r.last = some x ∧ Licensed .word r.pragrhya x y out := by
  unfold analysed
  split
  · rename_i h
    simp [h.1, h.2]
  · rename_i h
    have ok : iti = true → y = .i := by
      intro he
      exact Decidable.byContradiction fun hn => h ⟨he, hn⟩
    rw [and_iff_right ok]
    simp [fromReading, List.mem_flatMap, mem_enumerate_iff]

-- connects: Panini.Integration.Protection | Panini.Batch.B129 | protection_candidates | On Protection's simple-vowel subdomain, projection to unmarked characters preserves every outcome and its order.
theorem protection_candidates (r : Pragrhya.Reading) (q : B129.Quality)
    (d : B128.Qty) (h : r.last = analysisPhone (asV q d)) (next : B129.Following) :
    (fromReading r (asV next.onset .short)).map (fun out => out.text.toList) =
      Protection.candidates r next := by
  have simple : Protection.simple (analysisPhone (asV q d)) = some (q, duration d) := by
    cases q <;> cases d <;> rfl
  simp [fromReading, h, vowelOf_roundtrip, Protection.candidates, simple]
  exact b129_exact q d next r.pragrhya

private theorem reading_vowel_iff {w : Pragrhya.Form} {c : Pragrhya.Following}
    {r : Pragrhya.Reading} (h : r ∈ Pragrhya.readings w c) :
    Pragrhya.Vowel r.last ↔ Pragrhya.Vowel w.last := by
  rcases (Pragrhya.reading_invariants h).2.2 with ⟨_, he⟩ | ⟨rfl, rfl, rfl⟩
  · rw [he]
  · unfold Pragrhya.Vowel
    decide

/-- Exact domain of the analysis interface. Within this domain neither
a marker nor the selection of a hiatus can remove all candidates. -/
theorem analysed_nonempty_iff (w : Pragrhya.Form) (y : V) (iti : Bool) :
    analysed w y iti ≠ [] ↔ (iti = true → y = .i) ∧ Pragrhya.Vowel w.last := by
  constructor
  · intro hn
    obtain ⟨⟨r, out⟩, hr⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨hok, h, x, hx, _⟩ := mem_analysed_iff.mp hr
    exact ⟨hok, (reading_vowel_iff h).mp
      ((vowelOf_domain r.last).mp (Option.isSome_iff_exists.mpr ⟨x, hx⟩))⟩
  · rintro ⟨hok, hw⟩
    let c := if iti then Pragrhya.Following.nonVedicIti else .other
    have bound : 0 < (Pragrhya.readings w c).length := by
      rw [Pragrhya.readings, List.length_map]
      exact (Pragrhya.outcomes_bound w c).1
    obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos bound
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
      ((vowelOf_domain r.last).mpr ((reading_vowel_iff hr).mpr hw))
    have hne : enumerate .word r.pragrhya x y ≠ [] := by simp [rejected_iff]
    obtain ⟨out, hout⟩ := List.exists_mem_of_ne_nil _ hne
    exact List.ne_nil_of_mem (a := (r, out))
      (mem_analysed_iff.mpr ⟨hok, hr, x, hx, mem_enumerate_iff.mp hout⟩)

-- coverage: 1.1.11 | dual_protected | For a supplied ordinary nominal dual ending in ī, ū or e all thirteen onsets give the protected pair only.
-- connects: Panini.Pragrhya | Panini.Batch.B127 | dual_protected | Actual dual designations suppress even the dissimilar and short-liquid hiatus options.
theorem dual_protected (pre : List Pragrhya.Phone) (x y : V)
    (h : x = .ii ∨ x = .uu ∨ x = .e) :
    (analysed (.word pre (analysisPhone x) {ending := .nominalDual}) y).map Prod.snd =
      [⟨.preserve, x.text ++ y.text⟩] := by
  rcases h with rfl | rfl | rfl <;> rfl

-- connects: Panini.Integration.Protection | Panini.Batch.B126 | final_e_agreement | Project the unmarked and the dual-e branches to the earlier Protection API on all thirteen right vowels.
theorem final_e_agreement (pre : List Pragrhya.Phone) (y : V) :
    (analysed (.word pre (.listed .e) {}) y).map (fun p => p.2.text) =
      Protection.eJunction pre {} y ∧
    (analysed (.word pre (.listed .e) {ending := .nominalDual}) y).map (fun p => p.2.text) =
      Protection.eJunction pre {ending := .nominalDual} y := by
  rw [(Protection.e_contrast pre y).2.1, (Protection.e_contrast pre y).1]
  have plain : Pragrhya.readings (.word pre (.listed .e) {}) .other =
      [⟨pre, .listed .e, false, false⟩] := by rfl
  have dual : Pragrhya.readings (.word pre (.listed .e) {ending := .nominalDual}) .other =
      [⟨pre, .listed .e, false, true⟩] := by rfl
  simp [analysed, plain, dual, fromReading, vowelOf?, enumerate, primary_eq,
    optional_eq, MayShorten, target, B127.V.text]
  split <;> rfl

/-- The two oral ui outputs have different causes. Do not erase either
analysis when projecting results to strings. -/
-- coverage: 1.1.17 | un_choices | Before non-Vedic iti unmarked uñ admits yaṇ and short hiatus alongside its protected reading.
-- coverage: 1.1.18 | un_choices | The additional nasal long ū remains protected and carries its nasal flag separately from IAST.
theorem un_choices :
    analysed .un .i true =
      [(⟨[], .listed .u, false, false⟩, ⟨.yan, "vi"⟩),
       (⟨[], .listed .u, false, false⟩, ⟨.hiatus, "ui"⟩),
       (⟨[], .listed .u, false, true⟩, ⟨.preserve, "ui"⟩),
       (⟨[], .longU, true, true⟩, ⟨.preserve, "ūi"⟩)] ∧
    analysed .un .i false = [(⟨[], .listed .u, false, true⟩, ⟨.preserve, "ui"⟩)] := by
  decide

theorem junction_examples :
    enumerate .word false .aa .r = [⟨.guna, "ar"⟩, ⟨.hiatus, "aṛ"⟩] ∧
    enumerate .word false .aa .rr = [⟨.guna, "ar"⟩] ∧
    enumerate .word false .l .r = [⟨.lengthen, "ṝ"⟩, ⟨.hiatus, "ḷṛ"⟩] ∧
    enumerate .word false .ii .aa = [⟨.yan, "yā"⟩, ⟨.hiatus, "iā"⟩] ∧
    enumerate .word false .e .a = [⟨.keepFirst, "e"⟩] ∧
    enumerate .internal false .e .a = [⟨.expand, "aya"⟩] ∧
    enumerate .word false .a .e = [⟨.vrddhi, "ai"⟩] ∧
    enumerate .internal false .a .e = [⟨.keepSecond, "e"⟩] ∧
    enumerate .internal true .ii .a = [] ∧
    analysed .un .ii true = [] ∧
    analysed (.word [] (.listed .k) {}) .u = [] := by decide

end Panini.Grammar.VowelJunction
