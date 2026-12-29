import Panini.Batch.B127
import Panini.Batch.B128
import Panini.Batch.B175
import Panini.Batch.B188
import Panini.Batch.B189
import Panini.Batch.B191
import Panini.Batch.B192
import Panini.Batch.B193
import Panini.Batch.B199
import Panini.Batch.B200

/-!
# Ordinary nominal s at a word boundary

The input is analysed, unaccented, non-Vedic and non-pluta. We start
after the case affix has left final s. The visible body is in IAST.
We treat a pause or a single contact in continuous speech between
independent words. No intervening operations, compound, affix, gati,
particle or special lexical reading is assumed. Inflection and lexical
eligibility are external. No optional doubling or subsequent cluster
deletion is performed.

The Kāśikāvṛtti's worked examples and restrictions are given at
https://avg-sanskrit.org/sutras/8-2-66.html
https://avg-sanskrit.org/sutras/8-2-72.html
https://avg-sanskrit.org/sutras/8-3-15.html
https://avg-sanskrit.org/sutras/8-3-34.html
https://avg-sanskrit.org/sutras/8-3-35.html
https://avg-sanskrit.org/sutras/8-3-36.html
https://avg-sanskrit.org/sutras/8-3-37.html
https://avg-sanskrit.org/sutras/8-4-40.html
https://avg-sanskrit.org/sutras/8-4-41.html

In particular, 8.3.35 also blocks the special velar and labial
pronunciations. Like B193 we omit the vārttika on loss before a sibilant
followed by khar. Exclude a word beginning with two successive sibilants.
-/

namespace Panini.Grammar.Visarga

open Batch

/-! ## Source of r

The citation left of s is immaterial to B189's non-Vedic next-word
test at s. This allows the IAST body to be kept intact without guessing
its segmentation. The same edge test is used for s at pause. We expose
the d exceptions as rejected candidates for this ru procedure.
-/

theorem left_irrelevant (o : B189.Origin) (xs : B189.WordForm) :
    B189.finalChoices o .nextWord false xs .s =
      B189.finalChoices o .nextWord false [] .s := by
  cases o <;> rfl

inductive Source where
  | finalS (origin : B189.Origin)
  | lexicalR
  deriving DecidableEq, Repr

def nominal : Source := .finalS .ordinary

/-- Only the s and lexical r inputs are offered. The marker is kept
until the following context has been examined. -/
def seed (body : String) (edge : Bool) : Source → Option B191.Phone
  | .lexicalR => if edge then some .r else none
  | .finalS origin =>
    match B188.ruAt edge body.toList 's' with
    | .ru => if .ru ∈ B189.finalChoices origin .nextWord false [] .s then some .ru else none
    | .plain _ => none

-- coverage: 8.2.66 | seed_iff | The general s rule at a word edge is filtered by the non-Vedic origin-sensitive choice.
-- connects: Panini.Batch.B188 | Panini.Batch.B189 | seed_iff | Require B188's ru and B189's acceptance for any left-hand analysis.
theorem seed_iff (body : String) (edge : Bool) (o : B189.Origin) (xs : B189.WordForm) :
    seed body edge (.finalS o) = some .ru ↔
      edge = true ∧ .ru ∈ B189.finalChoices o .nextWord false xs .s := by
  rw [left_irrelevant]
  cases edge <;> simp [seed, B188.ruAt]

-- coverage: 8.2.72 | origin_blocks | Vasu and the two named kvip overrides cannot feed visarga from final s in this domain.
theorem origin_blocks (body : String) (root : String) :
    seed body true nominal = some .ru ∧
    seed body false nominal = none ∧
    seed body true (.finalS .vasu) = none ∧
    (seed body true (.finalS (.kvip root)) = none ↔ root = "sraṃs" ∨ root = "dhvaṃs") := by
  simp only [nominal, seed, (B188.ruBoundary body.toList).1,
    (B188.ruBoundary body.toList).2.2.1]
  by_cases h : root = "sraṃs" ∨ root = "dhvaṃs" <;> simp [B189.finalChoices, h]

def atSite (body : String) (edge : Bool) (src : Source) (site : B191.Site) : B191.Sounds :=
  match seed body edge src with
  | none => []
  | some x => B191.replaceLast x site

private theorem seed_isR {body : String} {edge : Bool} {src : Source} {x : B191.Phone}
    (h : seed body edge src = some x) : x.isR = true := by
  cases src with
  | lexicalR => cases edge <;> simp [seed] at h; subst x; rfl
  | finalS o =>
    simp only [seed] at h
    split at h
    · split at h
      · cases h; rfl
      · contradiction
    · contradiction

-- coverage: 8.3.15 | production_iff | At pause or across a word boundary, including rejected and internal s inputs, characterize production of ḥ.
-- connects: Panini.Batch.B188 | Panini.Batch.B191 | production_iff | A licensed ru or lexical r feeds the B191 pause and khar tests.
theorem production_iff (body : String) (edge : Bool) (src : Source) (q : B191.Phone) :
    (atSite body edge src .pause = [.visarga] ↔ (seed body edge src).isSome = true) ∧
    (atSite body edge src (.across q) = [.visarga] ↔
      (seed body edge src).isSome = true ∧ q.khar = true) := by
  cases h : seed body edge src with
  | none => simp [atSite, h]
  | some x =>
    obtain ⟨hp, hj⟩ := B191.visargaAtBoundary x q (seed_isR h)
    simp [atSite, h, hp, hj]

/-! ## All thirteen khar onsets

Aspiration is on the initial stop. The supplied tail therefore starts
at the second sound even in kh, ph, ch, ṭh and th.
-/

inductive Hard where
  | stop (place : B200.Place) (aspirated : Bool)
  | sib (place : B199.Coronal)
  deriving DecidableEq, Repr

def Hard.sound : Hard → Sound
  | .stop p asp => B200.stop p false asp
  | .sib p => B199.emit p .sib

private def place191 : B200.Place → B191.Place
  | .velar => .velar | .palatal => .palatal | .retroflex => .retroflex
  | .dental => .dental | .labial => .labial

private def place192 : B200.Place → B192.Place
  | .velar => .velar | .palatal => .palatal | .retroflex => .retroflex
  | .dental => .dental | .labial => .labial

def Hard.first : Hard → B191.Phone
  | .stop p aspirated => .unvoiced (place191 p) aspirated
  | .sib .dental => .s | .sib .palatal => .sh | .sib .retroflex => .ss

def Hard.secondPass : Hard → B192.Phone
  | .stop p asp => .stop (place192 p) (if asp then .tenuisAsp else .tenuis)
  | .sib .dental => .sib .dental
  | .sib .palatal => .sib .palatal
  | .sib .retroflex => .sib .retroflex

-- connects: Panini.Batch.B191 | Panini.Batch.B192 | khar_agreement | Both phonological tests accept every constructed onset in the decoded khar interval.
theorem khar_agreement (x : Hard) :
    x.sound ∈ decode .kh 13 ∧ x.first.khar = true ∧ B192.khar x.secondPass = true := by
  cases x with
  | stop p a => cases p <;> cases a <;> decide
  | sib p => cases p <;> decide

def khar : List Hard :=
  [.stop .velar true, .stop .labial true, .stop .palatal true,
   .stop .retroflex true, .stop .dental true, .stop .palatal false,
   .stop .retroflex false, .stop .dental false, .stop .velar false,
   .stop .labial false, .sib .palatal, .sib .retroflex, .sib .dental]

-- connects: Panini.Batch.B199 | Panini.Batch.B200 | khar_exact | The two constructors generate precisely the Śivasūtra interval in its original order.
theorem khar_exact : khar.map Hard.sound = decode .kh 13 ∧
    (khar.map Hard.sound).Nodup ∧ ∀ x : Hard, x ∈ khar := by
  refine ⟨by decide, by decide, ?_⟩
  intro x
  cases x with
  | stop p a => cases p <;> cases a <;> decide
  | sib p => cases p <;> decide

/-! ## The second-position test and the optional substitutions -/

/-- Sufficient lookahead for 8.3.35. Empty means no initial sibilant. -/
private def look (tail : List Char) : B192.Sounds :=
  match tail.head? with
  | some 'ś' => [.sib .palatal]
  | some 'ṣ' => [.sib .retroflex]
  | some 's' => [.sib .dental]
  | _ => []

def blocked (tail : List Char) : Bool :=
  decide (tail.head? ∈ [some 'ś', some 'ṣ', some 's'])

private theorem look_correct (tail : List Char) :
    B192.startsShar (look tail) = blocked tail := by
  unfold look blocked
  split <;> simp_all [B192.startsShar, B192.shar]

-- coverage: 8.3.34 | default_s_iff | The provisional dental s from ḥ is obtained before khar exactly without a following sibilant.
theorem default_s_iff (x : Hard) (tail : List Char) :
    B192.visargaStep (x.secondPass :: look tail) = .sib .dental ↔ blocked tail = false := by
  simp [B192.sCondition, look_correct, (khar_agreement x).2.2]

/-- Apply the cluster veto first, then resolve the sibilant and k/p
exceptions. Only the three coronal stop series need the default s. -/
def marks (x : Hard) (tail : List Char) : List B193.Mark :=
  if B192.visargaStep (x.secondPass :: look tail) = .visarga then [.keep]
  else match B193.resolve x.sound tail none with
    | [] => [.dental]
    | ms => ms

def openMarks : Hard → List B193.Mark
  | .sib _ => [.keep, .dental]
  | .stop .velar _ => [.keep, .jihvamuliya]
  | .stop .labial _ => [.keep, .upadhmaniya]
  | .stop _ _ => [.dental]

-- coverage: 8.3.35 | marks_eq | Second-position ś, ṣ or s blocks even the two special pronunciations.
-- coverage: 8.3.36 | marks_eq | Before a simple sibilant retain ḥ or use intermediate s.
-- coverage: 8.3.37 | marks_eq | Unblocked k, kh, p and ph allow ḥ or the corresponding allophone.
-- connects: Panini.Batch.B192 | Panini.Batch.B193 | marks_eq | The two-position veto and optional branches reduce to one table on the entire hard-onset domain.
theorem marks_eq (x : Hard) (tail : List Char) :
    marks x tail = if blocked tail then [.keep] else openMarks x := by
  simp only [marks, B192.visargaStep, (khar_agreement x).2.2, look_correct, Bool.true_and]
  by_cases h : tail.head? ∈ [some 'ś', some 'ṣ', some 's']
  · simp [blocked, h]
  · simp only [blocked, decide_eq_false h, Bool.not_false, if_true,
      Bool.false_eq_true, if_false, reduceCtorEq]
    have unblocked (sound : Sound) (hs : sound ∈ B193.stops) :
        B193.resolve sound tail none = B193.beforeStop sound := by
      have disjoint : ∀ z ∈ B193.stops, z ∉ B193.shar := by decide
      simp [B193.resolve, hs, disjoint sound hs, h]
    cases x with
    | sib p =>
      rw [B193.sharChoice _ _ _ (by cases p <;> decide)]
      rfl
    | stop p asp =>
      cases p <;> cases asp <;>
        first | rfl | rw [unblocked _ (by decide)]; rfl

/-- IAST for the representatives of the shared Śivasūtra table. -/
def iast : Sound → String
  | .a => "a" | .i => "i" | .u => "u" | .«ṛ» => "ṛ" | .«ḷ» => "ḷ"
  | .e => "e" | .o => "o" | .ai => "ai" | .au => "au"
  | .h => "h" | .y => "y" | .v => "v" | .r => "r" | .l => "l"
  | .«ñ» => "ñ" | .m => "m" | .«ṅ» => "ṅ" | .«ṇ» => "ṇ" | .n => "n"
  | .jh => "jh" | .bh => "bh" | .gh => "gh" | .«ḍh» => "ḍh" | .dh => "dh"
  | .j => "j" | .b => "b" | .g => "g" | .«ḍ» => "ḍ" | .d => "d"
  | .kh => "kh" | .ph => "ph" | .ch => "ch" | .«ṭh» => "ṭh" | .th => "th"
  | .c => "c" | .«ṭ» => "ṭ" | .t => "t" | .k => "k" | .p => "p"
  | .«ś» => "ś" | .«ṣ» => "ṣ" | .s => "s"

private def coronal : B200.Place → Option B199.Coronal
  | .palatal => some .palatal | .retroflex => some .retroflex
  | .dental => some .dental | _ => none

/-- An intermediate s can undergo one contact assimilation.
The second component checks that the onset remains unchanged. -/
def assimilate : Hard → Sound × Sound
  | .sib p => B199.contact .word .dental .sib p .sib
  | .stop p asp =>
    match coronal p with
    | some q => B199.contact .word .dental .sib q (.stop (if asp then .second else .first))
    | none => (.s, B200.stop p false asp)

-- connects: Panini.Batch.B199 | Panini.Batch.B200 | right_fixed | Assimilation preserves each stop's place and aspiration on the right.
theorem right_fixed (x : Hard) : (assimilate x).2 = x.sound := by
  cases x with
  | sib p => cases p <;> rfl
  | stop p a => cases p <;> cases a <;> rfl

def pronounced (x : Hard) (m : B193.Mark) : String :=
  if m = .dental then iast (assimilate x).1 else m.spelling

/-- An independent list of the possible surface segments at open sites.
The two extra glyphs follow B193's convention. -/
def openText : Hard → List String
  | .sib .palatal => ["ḥ", "ś"]
  | .sib .retroflex => ["ḥ", "ṣ"]
  | .sib .dental => ["ḥ", "s"]
  | .stop .palatal _ => ["ś"]
  | .stop .retroflex _ => ["ṣ"]
  | .stop .dental _ => ["s"]
  | .stop .velar _ => ["ḥ", "ẖ"]
  | .stop .labial _ => ["ḥ", "ḫ"]

-- coverage: 8.4.40 | text_eq | An intermediate s before c, ch or ś is palatalized. A retained visarga is unaffected.
-- coverage: 8.4.41 | text_eq | An intermediate s before ṭ, ṭh or ṣ is retroflexed. A retained visarga is unaffected.
-- connects: Panini.Batch.B193 | Panini.Batch.B199 | text_eq | Every intermediate alternative is rendered through the coronal contact operation.
theorem text_eq (x : Hard) (tail : List Char) :
    (marks x tail).map (pronounced x) = if blocked tail then ["ḥ"] else openText x := by
  rw [marks_eq]
  split
  · rfl
  · cases x with
    | sib p => cases p <;> rfl
    | stop p a => cases p <;> cases a <;> rfl

def hardForms (body : String) (edge : Bool) (src : Source) (x : Hard) (tail : String) :
    List String :=
  if atSite body edge src (.across x.first) = [.visarga] then
    (marks x tail.toList).map fun m => body ++ pronounced x m ++ iast x.sound ++ tail
  else []

-- connects: Panini.Batch.B191 | Panini.Batch.B193 | hard_forms_eq | Condition all word-level visarga alternatives on an actually produced visarga.
theorem hard_forms_eq (body : String) (edge : Bool) (src : Source) (x : Hard) (tail : String) :
    hardForms body edge src x tail =
      if (seed body edge src).isSome then
        (if blocked tail.toList then ["ḥ"] else openText x).map
          (fun m => body ++ m ++ iast x.sound ++ tail)
      else [] := by
  rw [← text_eq, List.map_map]
  simp only [hardForms, (production_iff body edge src x.first).2,
    (khar_agreement x).2.1, and_true, Function.comp_def]

-- connects: Panini.Batch.B188 | Panini.Batch.B191 | hard_confluence | Distinct lexical and ru sources yield identical alternatives at hard onsets.
theorem hard_confluence (body : String) (x : Hard) (tail : String) :
    seed body true nominal ≠ seed body true .lexicalR ∧
    hardForms body true nominal x tail = hardForms body true .lexicalR x tail := by
  rw [hard_forms_eq, hard_forms_eq, (origin_blocks body "").1]
  exact ⟨by simp [seed], rfl⟩

def Hard.optional : Hard → Bool
  | .sib _ | .stop .velar _ | .stop .labial _ => true
  | _ => false

theorem hard_count (body : String) (x : Hard) (tail : String) :
    (hardForms body true nominal x tail).length =
      if x.optional && !blocked tail.toList then 2 else 1 := by
  rw [hard_forms_eq, (origin_blocks body "").1]
  simp only [Option.isSome_some, if_true, List.length_map]
  cases blocked tail.toList <;> cases x with
  | sib p => cases p <;> rfl
  | stop p asp => cases p <;> rfl

private theorem flank_injective {pre post left right : String}
    (h : pre ++ left ++ post = pre ++ right ++ post) : left = right := by
  have he := congrArg String.data h
  simp only [String.data_append, List.append_left_inj, List.append_right_inj] at he
  exact congrArg String.mk he

theorem hard_nodup (body : String) (x : Hard) (tail : String) :
    (hardForms body true nominal x tail).Nodup := by
  rw [hard_forms_eq, (origin_blocks body "").1]
  simp only [Option.isSome_some, if_true]
  have distinct (a b : String) (h : a ≠ b) :
      body ++ a ++ iast x.sound ++ tail ≠ body ++ b ++ iast x.sound ++ tail := by
    intro he
    rw [String.append_assoc (body ++ a), String.append_assoc (body ++ b)] at he
    exact h (flank_injective he)
  split
  · simp
  · have hs : "ḥ" ≠ "s" := by decide
    have hp : "ḥ" ≠ "ś" := by decide
    have hr : "ḥ" ≠ "ṣ" := by decide
    have hv : "ḥ" ≠ "ẖ" := by decide
    have hl : "ḥ" ≠ "ḫ" := by decide
    cases x with
    | sib p | stop p _ =>
      cases p <;> simp [openText, distinct _ _ hs, distinct _ _ hp,
        distinct _ _ hr, distinct _ _ hv, distinct _ _ hl]

theorem hard_controls :
    hardForms "vṛkṣa" true nominal (.sib .palatal) "ete" =
      ["vṛkṣaḥśete", "vṛkṣaśśete"] ∧
    hardForms "vṛkṣa" true nominal (.stop .velar true) "anati" =
      ["vṛkṣaḥkhanati", "vṛkṣaẖkhanati"] ∧
    hardForms "vṛkṣa" true nominal (.stop .labial true) "alati" =
      ["vṛkṣaḥphalati", "vṛkṣaḫphalati"] ∧
    hardForms "vāsa" true nominal (.stop .velar false) "ṣaumam" = ["vāsaḥkṣaumam"] ∧
    hardForms "vṛkṣa" true nominal (.stop .palatal false) "inoti" = ["vṛkṣaścinoti"] ∧
    hardForms "vṛkṣa" true nominal (.stop .retroflex false) "īkate" = ["vṛkṣaṣṭīkate"] ∧
    hardForms "agni" false nominal (.stop .dental false) "arati" = [] ∧
    hardForms "vidva" true (.finalS .vasu) (.stop .velar false) "aroti" = [] := by decide

/-! ## Ordinary short a + s before a vowel or a voiced consonant

The special u substitution precedes the treatment of surviving ru.
The syllable o comes from guṇa. For initial short a, B128 also performs
pūrvarūpa, printed here without avagraha. For other vowels we use B192's
three readings at y. The display convention y̆ records light articulation
separately from y. A space distinguishes hiatus after late deletion
from a single diphthong. No new coalescence is run after that deletion.
The following u is ordinary, excluding the special particle uñ.

https://avg-sanskrit.org/sutras/6-1-113.html
https://avg-sanskrit.org/sutras/6-1-114.html
https://avg-sanskrit.org/sutras/6-1-87.html
https://avg-sanskrit.org/sutras/8-3-17.html
https://ashtadhyayi.com/sutraani/8/3/18
https://avg-sanskrit.org/sutras/8-3-19.html
-/

private def vowelCode : B127.V → Char
  | .a => 'a' | .aa => 'A' | .i => 'i' | .ii => 'I' | .u => 'u' | .uu => 'U'
  | .r => 'f' | .rr => 'F' | .l => 'x' | .e => 'e' | .o => 'o' | .ai => 'E' | .au => 'O'

private def vowel192 : B127.V → B192.Vowel
  | .a => .a | .aa => .aa | .i => .i | .ii => .ii | .u => .u | .uu => .uu
  | .r => .vocalicR | .rr => .longR | .l => .vocalicL
  | .e => .e | .o => .o | .ai => .ai | .au => .au

private def glideText : B192.Reading → Option String
  | .full (.glide .y) => some "ay"
  | .light .y => some "ay̆"
  | .deleted => some "a "
  | .full .r => some "ar"
  | _ => none

/-- Feed the surviving r with its source tag into the glide operation.
B128 is only given one SLP1 character on the right. In the u branch
both the input a and the resulting o have identical IAST spelling. -/
def vowelPieces (src : B128.RSource) (v : B127.V) : List String :=
  let q := vowelCode v
  if B128.ruLetter 'a' false src q false = 'u' then
    [String.mk (B128.ruJoin [] src q [] .ordinary .low)]
  else
    let x : B192.Phone := if src = .ru then .ru else .r
    let rs := B192.readings [.vowel .a] x (.plain (.vowel (vowel192 v)) [])
    (rs.filterMap glideText).map (· ++ v.text)

-- coverage: 6.1.113 | vowel_pieces_eq | Short a on both sides selects u only for ru, producing o and consuming the next a.
-- coverage: 6.1.109 | vowel_pieces_eq | The resulting o absorbs ordinary initial short a.
-- coverage: 8.3.17 | vowel_pieces_eq | Before twelve other oral vowels surviving ru after a feeds y while lexical r remains.
-- coverage: 8.3.18 | vowel_pieces_eq | Light y is a separate option at a surviving a-ru vowel contact.
-- coverage: 8.3.19 | vowel_pieces_eq | Deletion coexists with the two y pronunciations in this ordinary-vowel domain.
-- connects: Panini.Batch.B128 | Panini.Batch.B192 | vowel_pieces_eq | Exclude y where u has already applied and preserve the provenance distinction in the remaining branches.
theorem vowel_pieces_eq (v : B127.V) :
    vowelPieces .ru v =
      (if v = .a then ["o"] else ["ay" ++ v.text, "ay̆" ++ v.text, "a " ++ v.text]) ∧
    vowelPieces .lexical v = ["ar" ++ v.text] := by
  cases v <;> exact ⟨rfl, rfl⟩

def beforeVowel (front : String) (src : Source) (v : B127.V) (tail : String) :
    List String :=
  let pieces := match seed (front ++ "a") true src with
    | some .ru => vowelPieces .ru v
    | some .r => vowelPieces .lexical v
    | _ => []
  pieces.map fun s => front ++ s ++ tail

/-- Equality before khar does not justify forgetting the source globally. -/
-- connects: Panini.Batch.B188 | Panini.Batch.B128 | source_matters | Reusing the same apparent r at a different boundary would change the output before a.
theorem source_matters (front tail : String) (x : Hard) :
    let body := front ++ "a"
    hardForms body true nominal x tail = hardForms body true .lexicalR x tail ∧
    beforeVowel front nominal .a tail = [front ++ "o" ++ tail] ∧
    beforeVowel front .lexicalR .a tail = [front ++ "ara" ++ tail] ∧
    beforeVowel front nominal .a tail ≠ beforeVowel front .lexicalR .a tail := by
  refine ⟨(hard_confluence (front ++ "a") x tail).2, rfl, rfl, ?_⟩
  intro he
  have same : "o" = "ara" := flank_injective (List.cons.inj he).1
  exact (by decide : "o" ≠ "ara") same

-- connects: Panini.Batch.B175 | Panini.Batch.B128 | hash_iff | The haś test on SLP1 letters agrees with the decoded sound interval in both directions.
theorem hash_iff (x : Sound) : B175.code x ∈ B128.hashLetters ↔ x ∈ decode .h 10 := by
  cases x <;> decide

/-- Select the haś rule with B128. Run B127 on the resulting a + u.
Any input outside haś is rejected by this particular entry point. -/
def beforeHash (front : String) (x : Sound) (tail : String) : List String :=
  let c := B175.code x
  if seed (front ++ "a") true nominal = some .ru ∧ c ∈ B128.hashLetters ∧
      B128.ruLetter 'a' false .ru c false = 'u' then
    (B127.alternatives (.internal .short) (.plain .u)).map
      fun v => front ++ v ++ iast x ++ tail
  else []

-- coverage: 6.1.114 | before_hash_eq | Every and only haś onset takes short a plus ru to o in this branch.
-- coverage: 6.1.87 | before_hash_eq | The u substitute merges with short a to produce o before haś.
-- connects: Panini.Batch.B127 | Panini.Batch.B128 | before_hash_eq | Compose the marked-r substitution with internal guṇa and retain the voiced onset.
theorem before_hash_eq (front tail : String) (x : Sound) :
    beforeHash front x tail =
      if x ∈ decode .h 10 then [front ++ "o" ++ iast x ++ tail] else [] := by
  by_cases h : x ∈ decode .h 10
  · have hc := (hash_iff x).mpr h
    have hu := (B128.before_hash [] [] _ hc .ordinary .low).1
    simp only [beforeHash, (origin_blocks (front ++ "a") "").1, hc, hu, h, and_self,
      true_and, if_true]
    rfl
  · have hc := mt (hash_iff x).mp h
    simp [beforeHash, hc, h]

inductive Right where
  | pause
  | vowel (first : B127.V) (tail : String)
  | hard (first : Hard) (tail : String)
  | voiced (first : Sound) (tail : String)
  deriving DecidableEq

/-- `front` omits the final as, so `asForms "rām" (.vowel .a "sti")`
returns the unspaced IAST rāmosti. Supply the right onset separately
from the tail. The voiced entry checks membership in haś. -/
def asForms (front : String) : Right → List String
  | .pause =>
    let body := front ++ "a"
    if atSite body true nominal .pause = [.visarga] then [body ++ "ḥ"] else []
  | .hard x tail => hardForms (front ++ "a") true nominal x tail
  | .vowel v tail => beforeVowel front nominal v tail
  | .voiced x tail => beforeHash front x tail

theorem pause_eq (front : String) : asForms front .pause = [front ++ "a" ++ "ḥ"] := rfl

/-- Specification by possible spellings, independent of the choice of
intermediate ru, ḥ, s, y or u. -/
def Licensed (front out : String) : Right → Prop
  | .pause => out = front ++ "a" ++ "ḥ"
  | .hard x tail =>
    ∃ m, (if blocked tail.toList then m = "ḥ" else m ∈ openText x) ∧
      out = front ++ "a" ++ m ++ iast x.sound ++ tail
  | .voiced x tail => x ∈ decode .h 10 ∧ out = front ++ "o" ++ iast x ++ tail
  | .vowel v tail =>
    if v = .a then out = front ++ "o" ++ tail
    else ∃ m ∈ ["ay", "ay̆", "a "], out = front ++ (m ++ v.text) ++ tail

/-- Soundness and completeness for every supplied onset and arbitrary
flanking strings in this fragment. -/
theorem mem_asForms_iff {front out : String} {r : Right} :
    out ∈ asForms front r ↔ Licensed front out r := by
  cases r with
  | pause => simp [pause_eq, Licensed]
  | voiced x tail =>
    by_cases h : x ∈ decode .h 10 <;> simp [asForms, Licensed, before_hash_eq, h]
  | hard x tail =>
    rw [asForms, hard_forms_eq, (origin_blocks (front ++ "a") "").1, Licensed]
    cases blocked tail.toList <;> simp [List.mem_map, eq_comm]
  | vowel v tail =>
    simp only [asForms, beforeVowel, (origin_blocks (front ++ "a") "").1,
      (vowel_pieces_eq v).1, Licensed]
    split <;> simp

theorem rejected_iff (front : String) (r : Right) :
    asForms front r = [] ↔ ∃ x tail, r = .voiced x tail ∧ x ∉ decode .h 10 := by
  cases r with
  | pause => simp [pause_eq]
  | hard x tail =>
    have hc := hard_count (front ++ "a") x tail
    simp only [asForms, reduceCtorEq, false_and, exists_false, iff_false]
    intro h
    rw [h] at hc
    split at hc <;> contradiction
  | vowel v tail =>
    simp only [asForms, beforeVowel, (origin_blocks (front ++ "a") "").1,
      (vowel_pieces_eq v).1]
    split <;> simp
  | voiced x tail =>
    by_cases h : x ∈ decode .h 10 <;> simp [asForms, before_hash_eq, h]

theorem as_examples :
    asForms "rām" .pause = ["rāmaḥ"] ∧
    asForms "rām" (.vowel .a "sti") = ["rāmosti"] ∧
    asForms "rām" (.voiced .g "acchati") = ["rāmogacchati"] ∧
    asForms "puruṣ" (.voiced .h "asati") = ["puruṣohasati"] ∧
    asForms "vṛkṣ" (.vowel .i "ha") = ["vṛkṣayiha", "vṛkṣay̆iha", "vṛkṣa iha"] ∧
    asForms "vṛkṣ" (.hard (.stop .dental false) "arati") = ["vṛkṣastarati"] ∧
    asForms "rām" (.voiced .k "aroti") = [] ∧
    beforeVowel "prāt" .lexicalR .a "tra" = ["prātaratra"] := by decide

/-! ## Paired-word interface

Pass the underlying -as word, not an already devoiced or pausal spelling.
Empty right denotes a pause. The parser checks the ending and reads one
IAST onset, with aspirates and ai/au tried before their prefixes. It does
not check the remaining text or decide that the left word is a nominal.
-/

def front? (word : String) : Option String :=
  match word.toList.reverse with
  | 's' :: 'a' :: c :: rest => some (String.mk (c :: rest).reverse)
  | _ => none

theorem front_exact {word front : String} (h : front? word = some front) :
    word = front ++ "as" ∧ front ≠ "" := by
  unfold front? at h
  split at h
  · rename_i c rest he
    cases h
    have eq := congrArg List.reverse he
    simp only [List.reverse_reverse, List.reverse_cons] at eq
    constructor
    · apply String.ext
      simpa [String.data_append, List.append_assoc] using eq
    · intro hn
      have hlen := congrArg (fun s : String => s.data.length) hn
      simp at hlen
  · contradiction

private inductive Head where
  | vowel (v : B127.V)
  | hard (x : Hard)
  | voiced (x : Sound)

private def Head.text : Head → String
  | .vowel v => v.text
  | .hard x => iast x.sound
  | .voiced x => iast x

private def Head.append (tail : String) : Head → Right
  | .vowel v => .vowel v tail
  | .hard x => .hard x tail
  | .voiced x => .voiced x tail

private def heads : List Head :=
  ([B127.V.ai, .au, .a, .aa, .i, .ii, .u, .uu, .r, .rr, .l, .e, .o].map Head.vowel) ++
    khar.map Head.hard ++ (decode .h 10).map Head.voiced

def right? (word : String) : Option Right :=
  if word = "" then some .pause
  else do
    let x ← heads.find? (fun z => z.text.toList.isPrefixOf word.toList)
    return x.append (String.mk (word.toList.drop x.text.toList.length))

def Right.text : Right → String
  | .pause => ""
  | .hard x tail => iast x.sound ++ tail
  | .vowel v tail => v.text ++ tail
  | .voiced x tail => iast x ++ tail

theorem right_exact {word : String} {r : Right} (h : right? word = some r) :
    r.text = word := by
  unfold right? at h
  split at h
  · cases h
    exact Eq.symm (by assumption)
  · cases hx : heads.find? (fun z => z.text.toList.isPrefixOf word.toList) with
    | none => rw [hx] at h; contradiction
    | some x =>
      rw [hx] at h
      cases h
      have test := List.find?_some hx
      have hp := List.isPrefixOf_iff_prefix.mp test
      have he := List.prefix_iff_eq_append.mp hp
      apply String.ext
      cases x <;> simp only [Head.append, Right.text, String.data_append] <;> exact he

/-- `pair "rāmas" "asti"` returns ["rāmosti"]. Empty result means that
the visible input fails the restricted ending or onset test. -/
def pair (left right : String) : List String :=
  match front? left, right? right with
  | some f, some r => asForms f r
  | _, _ => []

theorem pair_iff {left right out : String} :
    out ∈ pair left right ↔
      ∃ f r, front? left = some f ∧ right? right = some r ∧
        left = f ++ "as" ∧ right = r.text ∧ Licensed f out r := by
  constructor
  · intro h
    unfold pair at h
    split at h
    · rename_i f r hf hr
      exact ⟨f, r, hf, hr, (front_exact hf).1, (right_exact hr).symm, mem_asForms_iff.mp h⟩
    · contradiction
  · rintro ⟨f, r, hf, hr, _, _, ok⟩
    simp only [pair, hf, hr]
    exact mem_asForms_iff.mpr ok

private theorem parsed_voice {word tail : String} {x : Sound}
    (h : right? word = some (.voiced x tail)) : x ∈ decode .h 10 := by
  unfold right? at h
  split at h
  · cases h
  · cases hx : heads.find? (fun z => z.text.toList.isPrefixOf word.toList) with
    | none => rw [hx] at h; contradiction
    | some onset =>
      rw [hx] at h
      have hm := List.mem_of_find?_eq_some hx
      cases onset with
      | voiced sound =>
        cases h
        simpa [heads, List.mem_map] using hm
      | _ => cases h

theorem pair_empty_iff (left right : String) :
    pair left right = [] ↔ front? left = none ∨ right? right = none := by
  cases hf : front? left with
  | none => simp [pair, hf]
  | some f =>
    cases hr : right? right with
    | none => simp [pair, hf, hr]
    | some r =>
      simp only [pair, hf, hr, rejected_iff, reduceCtorEq, or_self, iff_false]
      rintro ⟨x, tail, rfl, hx⟩
      exact hx (parsed_voice hr)

theorem pair_examples :
    pair "rāmas" "" = ["rāmaḥ"] ∧
    pair "rāmas" "asti" = ["rāmosti"] ∧
    pair "rāmas" "bhavati" = ["rāmobhavati"] ∧
    pair "vṛkṣas" "śete" = ["vṛkṣaḥśete", "vṛkṣaśśete"] ∧
    pair "vṛkṣas" "khanati" = ["vṛkṣaḥkhanati", "vṛkṣaẖkhanati"] ∧
    pair "vāsas" "kṣaumam" = ["vāsaḥkṣaumam"] ∧
    pair "rāmas" "aindram" = ["rāmayaindram", "rāmay̆aindram", "rāma aindram"] ∧
    pair "rāmaḥ" "asti" = [] ∧ pair "rāmas" "?" = [] ∧ pair "agnis" "atra" = [] := by
  decide

end Panini.Grammar.Visarga
