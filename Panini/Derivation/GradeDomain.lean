import Panini.GradeAgreement
import Panini.Grammar.Phonemes
import Panini.Batch.B170
import Panini.Batch.B175

/-!
# From a marked affix occurrence to the phones at a grade site

Supplied data include the trigger number, any losses and effective markings
in its derivation, and the morphological identity of the vowel. An event
concerns the root being inspected. Different occurrences need different
numbers, even for two copies of the same suffix. The ordinary rules below
exclude overrides such as jāgṛ, abhyasta restrictions and special Vedic
licences. We compute a local aṅga before later sandhi or consonant changes.
Neither the input lexeme nor the prescription of an affix is inferred.

Sources are the Kāśikā and Nyāsa on the implicit locus and its prohibitions,
including the restriction to the same cause of root loss and grade, the
reading with git and the contrast with explicit penultimate a.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.3.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.4.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.5.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.6.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.7.htm

See also the Kāśikā on 1.2.4, 1.2.26, 7.2.115–116 and 7.3.84–86.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/02/
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.115.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
-/

namespace Panini.Derivation.GradeDomain

open Batch Integration Grammar GradeAgreement
open B163 (Phone Stem)
open Phonemes (ofVowel widen)

def origin : B001.Source → Initial.Origin
  | .regular => .ordinary
  | .didhi => .didhi
  | .vevi => .vevi
  | .itAugment => .itAugment

def mark? (i : Nat) (e : Nat × B001.Change) : Option Sound :=
  if e.1 = i then
    match e.2 with
    | .kit => some .k
    | .git => some .g
    | .ngit => some .«ṅ»
    | .shIt => some .«ś»
    | _ => none
  else none

def context (r : B001.Request) (h : B001.History) : Initial.Context :=
  { ardhadhatuka := r.ardha
    causesRootLoss := decide ((r.trigger, .rootLoss) ∈ h)
    markers := h.filterMap (mark? r.trigger)
    origin := origin r.source }

-- connects: Panini.Batch.B001 | Panini.Initial | history_blocks | The cause-sensitive event test factors through the two corresponding blocks on the extracted context.
theorem history_blocks (r : B001.Request) (h : B001.History) :
    h.any (B001.interferes r) =
      (Initial.rootLossBlock (context r h) || Initial.markerBlock (context r h)) := by
  induction h with
  | nil => simp [context, Initial.rootLossBlock, Initial.markerBlock]
  | cons e h ih =>
    rcases e with ⟨i, ch⟩
    rw [List.any_cons, ih]
    by_cases hi : i = r.trigger
    · subst i
      cases ch <;> simp [B001.interferes, context, Initial.rootLossBlock,
        Initial.markerBlock, mark?, List.filterMap_cons]
      cases r.ardha <;> simp
    · simp [B001.interferes, hi, Ne.symm hi, context, Initial.rootLossBlock,
        Initial.markerBlock, mark?, List.filterMap_cons]

def render (s : Initial.Substitute) : Stem :=
  ofVowel (toSandhi s.nucleus) :: s.trailing.map Phone.listed

def change? (r : B001.Request) (h : B001.History) (g : Initial.Grade)
    (v : B127.V) : Option Stem :=
  (Initial.resolve? (context r h) g (toInitial v)).map render

theorem change_eq (r : B001.Request) (h : B001.History) (g : Initial.Grade)
    (v : B127.V) :
    change? r h g v = if r.source = .regular ∧ h.any (B001.interferes r) = false
      then (Initial.substitute? g (toInitial v)).map render else none := by
  unfold change? Initial.resolve?
  rw [← history_blocks]
  cases hs : r.source <;> cases h.any (B001.interferes r) <;>
    simp [Initial.originBlock, context, origin, *]

def grade : Initial.Grade → B001.Grade
  | .guna => .guna
  | .vrddhi => .vrddhi

-- connects: Panini.Batch.B001 | Panini.Grammar.Phonemes | ten_vowels | Full equality of typed replacements, including failure, after widening the reduced inventory.
-- coverage: 1.1.3 | ten_vowels | Both implicit grades agree on every request and history in the ten-vowel model, without admitting a as an implicit target.
theorem ten_vowels (r : B001.Request) (h : B001.History) (g : Initial.Grade)
    (v : B001.V) :
    change? r h g (widen v) =
      (B001.attempt r h v (.implicitIk (grade g))).map (fun w => [ofVowel (widen w)]) := by
  rw [change_eq, B001.attempt]
  split
  · cases g <;> cases v <;> rfl
  · rfl

-- connects: Panini.GradeAgreement | Panini.Integration.Nasal | exact_spelling | The ordinary correspondence string is recovered exactly when permitted, with both liquid tails retained.
theorem exact_spelling (r : B001.Request) (h : B001.History) (g : Initial.Grade)
    (v : B127.V) :
    (change? r h g v).toList.map Nasal.spell =
      if r.source = .regular ∧ h.any (B001.interferes r) = false then gradeSpans g v
      else [] := by
  rw [change_eq]
  split
  · cases g <;> cases v <;> rfl
  · rfl

/-- Recover B001's grade name from an actual phone. The three unrepresented
vowels and all the consonants receive no name. -/
def gradeOfPhone (p : Phone) : Option B001.Grade :=
  (Phonemes.asVowel? p).bind fun v =>
    match v with
    | .a => B001.gradeOf .a
    | .aa => B001.gradeOf .aa
    | .i => B001.gradeOf .i
    | .ii => B001.gradeOf .ii
    | .u => B001.gradeOf .u
    | .uu => B001.gradeOf .uu
    | .e => B001.gradeOf .e
    | .o => B001.gradeOf .o
    | .ai => B001.gradeOf .ai
    | .au => B001.gradeOf .au
    | .r | .rr | .l => none

-- coverage: 1.1.1 | grade_of_phone | Precisely ā, ai and au have the vṛddhi name over all shared phones.
-- coverage: 1.1.2 | grade_of_phone | Precisely a, e and o have the guṇa name over all shared phones.
theorem grade_of_phone (p : Phone) :
    (gradeOfPhone p = some .vrddhi ↔
      p = .aa ∨ p = .listed .ai ∨ p = .listed .au) ∧
    (gradeOfPhone p = some .guna ↔
      p = .listed .a ∨ p = .listed .e ∨ p = .listed .o) := by
  cases p with
  | listed x => cases x <;> decide
  | _ => decide

theorem grade_recovered {r : B001.Request} {h : B001.History} {v : B127.V}
    {g : Initial.Grade} {ps : Stem} (made : change? r h g v = some ps) :
    ps.head?.bind gradeOfPhone = some (grade g) := by
  unfold change? at made
  cases hs : Initial.resolve? (context r h) g (toInitial v) with
  | none => simp [hs] at made
  | some s =>
    simp [hs] at made
    subst ps
    have ok := Initial.resolve_grade _ _ _ hs
    change gradeOfPhone (ofVowel (toSandhi s.nucleus)) = _
    cases g <;> cases hv : s.nucleus <;>
      rw [hv] at ok <;> first | rfl | contradiction

/-! The visible affix has its own marker and may acquire ṅit status.
The log adds, for example, root losses or independent attributed markers.
Take effective markings after any cancellation. -/

structure Analysis where
  suffix : B175.Affix
  id : Nat := 0
  source : B001.Source := .regular
  log : B001.History := []
  deriving DecidableEq, Repr

def Analysis.request (a : Analysis) : B001.Request :=
  ⟨a.id, decide (a.suffix.kind = .ardha), a.source⟩

def Analysis.attributed (a : Analysis) : B001.History :=
  (match a.suffix.mark with
   | .kit => [(a.id, .kit)]
   | .git => [(a.id, .git)]
   | .ngit => [(a.id, .ngit)]
   | .free => []) ++
  (if a.suffix.sarva && !a.suffix.pit then [(a.id, .ngit)] else [])

-- coverage: 1.2.4 | effective_affix | For regular sārvadhātuka affixes without a special exception, non-pit contributes a blocking ṅit event.
-- connects: Panini.Batch.B175 | Panini.Batch.B001 | effective_affix | The verbal-affix gate equals the absence of interference from the recorded and attributed markers.
theorem effective_affix (a : Analysis) :
    (a.suffix.verbal && !a.attributed.any (B001.interferes a.request)) =
      a.suffix.openGrade := by
  unfold Analysis.attributed B175.Affix.openGrade B175.Affix.ngit
  cases a.suffix.mark <;> cases a.suffix.sarva <;> cases a.suffix.pit <;>
    simp [B001.interferes, Analysis.request]

/-- An implicit grade request in a verbal affix context. The separate
positional check for ordinary guṇa is given below. -/
def implicit? (a : Analysis) (g : Initial.Grade) (v : B127.V) : Option Stem :=
  if a.suffix.verbal then change? a.request (a.attributed ++ a.log) g v else none

def Analysis.clear (a : Analysis) : Bool :=
  a.suffix.openGrade && decide (a.source = .regular) &&
    !a.log.any (B001.interferes a.request)

theorem implicit_eq (a : Analysis) (g : Initial.Grade) (v : B127.V) :
    implicit? a g v = if a.clear then
      (Initial.substitute? g (toInitial v)).map render else none := by
  rw [implicit?, change_eq, Analysis.clear, ← effective_affix, List.any_append]
  simp only [show a.request.source = a.source from rfl]
  cases a.suffix.verbal <;> cases a.attributed.any (B001.interferes a.request) <;>
    cases a.log.any (B001.interferes a.request) <;> simp

theorem log_free (a : Analysis) :
    a.log.any (B001.interferes a.request) = false ↔
      (a.suffix.kind = .ardha → (a.id, .rootLoss) ∉ a.log) ∧
      (a.id, .kit) ∉ a.log ∧ (a.id, .git) ∉ a.log ∧ (a.id, .ngit) ∉ a.log := by
  rw [← Bool.not_eq_true, List.any_eq_true]
  constructor
  · intro h
    refine ⟨fun ha he => h ⟨_, he, ?_⟩, fun he => h ⟨_, he, ?_⟩,
      fun he => h ⟨_, he, ?_⟩, fun he => h ⟨_, he, ?_⟩⟩ <;>
      simp [B001.interferes, Analysis.request, *]
  · rintro ⟨hl, hk, hg, hn⟩ ⟨⟨i, ch⟩, he, hi⟩
    cases ch <;> simp [B001.interferes, Analysis.request] at hi
    · rcases hi with ⟨rfl, ha⟩
      exact hl ha he
    all_goals subst i <;> contradiction

/-- Both grade names can be recovered from a successful replacement, even
when the span includes a second phone. A blocked request has no witness. -/
theorem named_result_iff (a : Analysis) (g : Initial.Grade) (v : B127.V) :
    (∃ ps, implicit? a g v = some ps ∧ ps.head?.bind gradeOfPhone = some (grade g)) ↔
      a.suffix.openGrade = true ∧ a.source = .regular ∧
      (a.suffix.kind = .ardha → (a.id, .rootLoss) ∉ a.log) ∧
      (a.id, .kit) ∉ a.log ∧ (a.id, .git) ∉ a.log ∧ (a.id, .ngit) ∉ a.log ∧
      Initial.ik (toInitial v) = true := by
  have eq : (implicit? a g v).isSome = true ↔
      a.clear = true ∧ Initial.ik (toInitial v) = true := by
    rw [implicit_eq]
    cases a.clear <;> simp [Initial.substitute_domain]
  simp only [Analysis.clear, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    log_free, and_assoc] at eq
  rw [← eq]
  constructor
  · rintro ⟨ps, hp, _⟩
    simp [hp]
  · intro ok
    cases hp : implicit? a g v with
    | none => simp [hp] at ok
    | some ps =>
      refine ⟨ps, rfl, ?_⟩
      unfold implicit? at hp
      split at hp
      · exact grade_recovered hp
      · contradiction

/-- Select a vowel and an unbroken candidate coda in the stem itself.
An embedded vowel invalidates the coda. The following suffix never counts
towards its length. -/
structure Site where
  front : Stem
  vowel : B127.V
  coda : List Sound
  deriving DecidableEq

def Site.fill (s : Site) (span : Stem) : Stem :=
  s.front ++ span ++ s.coda.map Phone.listed

def Site.stem (s : Site) : Stem := s.fill [ofVowel s.vowel]

def shortIk (v : B127.V) : Bool := decide (v ∈ [B127.V.i, .u, .r, .l])

def Site.position (s : Site) : Bool :=
  s.coda.all Initial.consonant && !Initial.cluster s.coda &&
    (s.coda.isEmpty || shortIk s.vowel)

/-- Local guṇa on a simple stem. Failure of this attempt leaves the stem
as it was. It says nothing about any other locus or competing prescription. -/
def guna? (a : Analysis) (s : Site) : Option Stem :=
  if s.position then (implicit? a .guna s.vowel).map s.fill else none

def realize (a : Analysis) (s : Site) : Stem := (guna? a s).getD s.stem

theorem position_iff (s : Site) :
    s.position = true ↔
      s.coda = [] ∨ ∃ last, s.coda = [last] ∧ Initial.consonant last = true ∧
        shortIk s.vowel = true := by
  obtain ⟨xs, v, _ | ⟨last, _ | ⟨next, ds⟩⟩⟩ := s
  · simp [Site.position, Initial.cluster]
  · simp [Site.position, Initial.cluster]
  · have hc : Initial.cluster (last :: next :: ds) =
        (last :: next :: ds).all Initial.consonant := by simp [Initial.cluster]
    cases all : (last :: next :: ds).all Initial.consonant <;>
      rw [all] at hc <;> simp only [Site.position, hc, all] <;> simp

-- coverage: 1.1.7 | cluster_excludes | Every unbroken consonant coda of length at least two excludes this vowel from both ordinary guṇa positions.
theorem cluster_excludes (a : Analysis) (s : Site) (hc : Initial.cluster s.coda = true) :
    guna? a s = none ∧ realize a s = s.stem := by
  simp [realize, guna?, Site.position, hc]

theorem realizes_iff (a : Analysis) (s : Site) :
    realize a s ≠ s.stem ↔ s.position = true ∧ a.clear = true ∧
      Initial.ik (toInitial s.vowel) = true := by
  unfold realize guna?
  rw [implicit_eq]
  cases s.position <;> cases a.clear <;> simp [Site.stem, Site.fill]
  cases s.vowel <;> simp [Initial.substitute?, toInitial, Initial.Vowel.base,
    Site.fill, render, toSandhi, ofVowel] <;> decide

-- coverage: 1.1.3 | changes_iff | The actual stem changes exactly at eligible ik sites, after checking affix, position and prohibitions.
-- coverage: 1.1.4 | changes_iff | Root-part loss excludes actual replacement for an ārdhadhātuka of the same identity, ignoring loss of its marker or an affix.
-- coverage: 1.1.5 | changes_iff | Check effective k, g or ṅ markings on the suffix and in the event history before replacing the vowel.
-- coverage: 1.1.6 | changes_iff | The supplied identities dīdhī, vevī and iṭ exclude ordinary guṇa at otherwise eligible sites.
theorem changes_iff (a : Analysis) (s : Site) :
    realize a s ≠ s.stem ↔
      (s.coda = [] ∨ ∃ last, s.coda = [last] ∧ Initial.consonant last = true ∧
        shortIk s.vowel = true) ∧
      a.suffix.openGrade = true ∧ a.source = .regular ∧
      (a.suffix.kind = .ardha → (a.id, .rootLoss) ∉ a.log) ∧
      (a.id, .kit) ∉ a.log ∧ (a.id, .git) ∉ a.log ∧ (a.id, .ngit) ∉ a.log ∧
      Initial.ik (toInitial s.vowel) = true := by
  rw [realizes_iff, position_iff]
  simp only [Analysis.clear, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    log_free, and_assoc]

def code (xs : Stem) : List Char := xs.map Strong.slp

theorem guna_code (v : B127.V) :
    code (((Initial.substitute? .guna (toInitial v)).map render).getD [ofVowel v]) =
      B175.guna (Strong.slp (ofVowel v)) := by
  cases v <;> rfl

theorem realize_code (a : Analysis) (s : Site)
    (pos : s.position = true) (clear : a.clear = true) :
    code (realize a s) =
      code s.front ++ B175.guna (Strong.slp (ofVowel s.vowel)) ++
        code (s.coda.map Phone.listed) := by
  rw [← guna_code, realize, guna?, pos, if_pos rfl, implicit_eq, clear, if_pos rfl]
  cases Initial.substitute? .guna (toInitial s.vowel) <;>
    simp [code, Site.fill, Site.stem]

-- coverage: 7.3.84 | simple_agreement | For a clear verbal suffix the final-vowel stem agrees with ordinary B175 guṇa for all thirteen vowels.
-- coverage: 7.3.86 | simple_agreement | At short ik before a single consonant the clear stem agrees with B175's light-penultimate rule, retaining liquid tails.
-- connects: Panini.Batch.B175 | Panini.Grammar.Phonemes | simple_agreement | Encode the actual reconstructed aṅga with the same vowel quantity and consonants as the independent SLP1 operation.
theorem simple_agreement (a : Analysis) (s : Site)
    (pos : s.position = true) (clear : a.clear = true) :
    code (realize a s) = B175.regular (code s.stem) .simple a.suffix := by
  have allowed := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp clear).1).1
  rw [realize_code a s pos clear]
  rcases (position_iff s).mp pos with empty | ⟨last, one, hc, hv⟩
  · have hv : B175.consonants.contains (Strong.slp (ofVowel s.vowel)) = false := by
      cases s.vowel <;> decide
    simpa [Site.stem, Site.fill, empty, code] using
      (B175.regularFinal (code s.front) _ .simple a.suffix allowed hv).symm
  · have hc' : B175.consonants.contains (Strong.slp (.listed last)) = true := by
      cases last <;> revert hc <;> decide
    have hv' : B175.shortIk.contains (Strong.slp (ofVowel s.vowel)) = true := by
      revert hv
      cases s.vowel <;> decide
    simpa [Site.stem, Site.fill, one, code] using
      (B175.lightAndPuk (code s.front) _ _ a.suffix allowed hv' hc').1.symm

/-! ## Optional k-it and visible -itvā

Only the branch of 1.2.26 with ktvā and actual iṭ is enumerated. The
projected B006 inputs no longer distinguish i/ī or u/ū, so retain the
short-vowel test before projection. An empty result means that this
particular optional route supplied no forms. Any subsequent spelling
changes would require independent licences. -/

def choices (s : Site) (it : Bool) : List Bool :=
  if shortIk s.vowel && s.coda.length == 1 then
    B006.kitChoices (s.stem.map Phone.base) .ktva it
  else []

def ktva (kit : Bool) : Analysis :=
  { suffix := { kind := .ardha, first := 'i', rest := ['t', 'v', 'A'],
                mark := if kit then .kit else .free } }

def itva : Stem := [.listed .i, .listed .t, .listed .v, .aa]

def forms (s : Site) (it : Bool) : List Stem :=
  (choices s it).map (fun kit => realize (ktva kit) s ++ itva)

theorem affix_surface (kit : Bool) : code itva = (ktva kit).suffix.text := by rfl

theorem choices_eq (first : Phone) (rest : Stem) (v : B127.V)
    (last : Sound) (it : Bool) :
    choices ⟨first :: rest, v, [last]⟩ it =
      if first.base ∈ decode .h 14 ∧ last ∈ decode .r 14 ∧
        (v = .i ∨ v = .u) ∧ it = true then [true, false] else [] := by
  have hv : (shortIk v = true ∧ (ofVowel v).base ∈ [Sound.i, .u]) ↔
      v = .i ∨ v = .u := by cases v <;> decide
  simp only [choices, Site.stem, Site.fill, List.map_append, List.map_cons,
    List.map_nil, B006.kitChoices, List.head?_cons, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.length_singleton, beq_self_eq_true, Bool.and_true]
  by_cases h : shortIk v = true
  · simp [h] at hv
    simp [h, hv]
    rfl
  · simp [h] at hv
    simp [h, hv]

-- coverage: 1.2.26 | optional_forms | For actual iṭ plus ktvā, exactly two distinct raw forms at a consonant-initial stem with short i or u before one ral.
-- connects: Panini.Batch.B006 | Panini.Batch.B175 | optional_forms | Apply both effective marker choices to the same simple aṅga and prove that precisely the unmarked branch changes it.
theorem optional_forms (first : Phone) (rest : Stem) (v : B127.V)
    (last : Sound) (it : Bool) :
    let site : Site := ⟨first :: rest, v, [last]⟩
    let original := site.stem ++ itva
    let graded := realize (ktva false) site ++ itva
    (if first.base ∈ decode .h 14 ∧ last ∈ decode .r 14 ∧
        (v = .i ∨ v = .u) ∧ it = true then
      forms site it = [original, graded] ∧ original ≠ graded
    else forms site it = []) := by
  dsimp only
  rw [forms, choices_eq]
  split
  · rename_i ok
    rcases ok with ⟨_, hl, hv, _⟩
    have hal : Initial.consonant last = true := by cases last <;> revert hl <;> decide
    let site : Site := ⟨first :: rest, v, [last]⟩
    have keep : realize (ktva true) site = site.stem := by
      have hc : (ktva true).clear = false := rfl
      simp [realize, guna?, implicit_eq, hc]
    have diff : realize (ktva false) site ≠ site.stem := by
      rw [realizes_iff, position_iff]
      refine ⟨.inr ⟨last, rfl, hal, ?_⟩, by rfl, ?_⟩ <;>
        rcases hv with rfl | rfl <;> rfl
    refine ⟨?_, fun eq => diff (List.append_cancel_right eq.symm)⟩
    change [realize (ktva true) site ++ itva, _] = _
    rw [keep]
  · rfl

def likh : Site := ⟨[.listed .l], .i, [.kh]⟩
def twoConsonants : Site := ⟨[.listed .l], .i, [.k, .h]⟩

-- connects: Panini.Grammar.Phonemes | Panini.Batch.B006 | attested_forms | Resolve the two parses of likh at the optional grade locus, and reject missing iṭ and a length-erased false positive.
theorem attested_forms :
    Phonemes.readIAST "likh" = [likh.stem, twoConsonants.stem] ∧
    (forms likh true).map Nasal.spell = ["likhitvā", "lekhitvā"] ∧
    (forms ⟨[.listed .d, .listed .y], .u, [.t]⟩ true).map Nasal.spell =
      ["dyutitvā", "dyotitvā"] ∧
    forms likh false = [] ∧ forms twoConsonants true = [] ∧
    B006.kitChoices (({likh with vowel := .ii} : Site).stem.map Phone.base)
      .ktva true = [true, false] ∧
    forms {likh with vowel := .ii} true = [] := by decide

/-! ## Affix-driven vṛddhi and an explicit locus

Read ñit or ṇit as additional evidence for 7.2.115–116. These are
distinct from k, g and ṅ in the prohibition. The common final-vowel
domain below is ik excluding ḷ, which B170 does not encode. The caller
supplies a matching ordinary attachment in both representations.
7.2.115 itself specifies ac. Equality here compares results on shared
inputs and does not impose the implicit ik restriction on that rule. -/

-- coverage: 7.2.115 | final_vrddhi | On common final ik a clear implicit vṛddhi agrees with ordinary ñit or ṇit strengthening, including ār for vocalic ṛ and ṝ.
-- connects: Panini.Batch.B170 | Panini.Initial | final_vrddhi | The constrained vṛddhi substitution produces the same final span as the separate marker-driven operation on its shared domain.
theorem final_vrddhi (a : Analysis) (xs : Stem) (v : B127.V) (m : B170.Marker)
    (hm : m = .nyit ∨ m = .nit) (clear : a.clear = true)
    (target : Initial.ik (toInitial v) = true) (shared : v ≠ .l) :
    (implicit? a .vrddhi v).map (fun ps => code (xs ++ ps)) =
      some (B170.strengthen (.ordinary m) (code (xs ++ [ofVowel v]))) := by
  have hv : B170.vocalic (Strong.slp (ofVowel v)) = true := by
    revert target shared
    cases v <;> decide
  have mask : code (xs ++ [ofVowel v]) = code xs ++ [Strong.slp (ofVowel v)] := by
    simp [code]
  rw [implicit_eq, clear, if_pos rfl, mask, B170.marked_final _ _ _ hm hv]
  cases v <;> first | contradiction | simp only [code, List.map_append] <;> rfl

theorem final_ec_contrast (a : Analysis) :
    implicit? a .vrddhi .e = none ∧
    B170.strengthen (.ordinary .nit) ['n', 'e'] = ['n', 'E'] := by
  rw [implicit_eq]
  split <;> exact ⟨rfl, rfl⟩

/-- The explicit locus has no implicit-target veto. Its separately
identified a is penultimate because the last phone is a consonant. -/
def explicitA (r : B001.Request) (h : B001.History) (xs : Stem)
    (last : Sound) : Option Stem :=
  if Initial.consonant last then
    (B001.attempt r h .a .penultimateA).map fun w =>
      xs ++ [ofVowel (widen w), .listed last]
  else none

-- coverage: 7.2.116 | explicit_a | Every ordinary ñit or ṇit penultimate-a result agrees with explicit targeting even with loss events, while implicit vṛddhi cannot target a.
-- connects: Panini.Batch.B001 | Panini.Batch.B170 | explicit_a | Compare actual replacements for the two locus specifications under arbitrary recorded events.
theorem explicit_a (r : B001.Request) (h : B001.History) (xs : Stem)
    (last : Sound) (hc : Initial.consonant last = true) (m : B170.Marker)
    (hm : m = .nyit ∨ m = .nit) :
    change? r h .vrddhi .a = none ∧
    (explicitA r h xs last).map code =
      some (B170.strengthen (.ordinary m) (code (xs ++ [.listed .a, .listed last]))) := by
  have hv : B170.vocalic (Strong.slp (.listed last)) = false := by
    revert hc
    cases last <;> decide
  have mask : code (xs ++ [.listed .a, .listed last]) =
      code xs ++ ['a', Strong.slp (.listed last)] := by
    simp [code]
    rfl
  constructor
  · rw [change_eq]
    split <;> rfl
  · rw [explicitA, hc, if_pos rfl, mask, B170.marked_penultimate _ _ _ hm hv]
    change some (code (xs ++ [.aa, .listed last])) = _
    simp [code]
    rfl

/-! ## Diagnostics on the same locus with different analyses

These are intermediate stems. In particular lolū after yaṅ-luk is
examined before the glide in loluvaḥ. Varying event numbers or origins
gives local controls, without licensing the counterfactual words. -/

def ac : B175.Affix := { kind := .ardha, first := 'a' }
def lolu : Site := ⟨[.listed .l, .listed .o, .listed .l], .uu, []⟩

theorem cause_controls :
    Nasal.spell (realize {suffix := ac, log := [(0, .rootLoss)]} lolu) = "lolū" ∧
    Nasal.spell (realize {suffix := ac, log := [(1, .rootLoss)]} lolu) = "lolo" ∧
    Nasal.spell (realize {suffix := ac, log := [(0, .affixLoss)]} lolu) = "lolo" ∧
    Nasal.spell (realize {suffix := B175.trc, log := [(0, .markerLoss)]}
      ⟨[.listed .l], .uu, []⟩) = "lo" ∧
    Nasal.spell (realize {suffix := B175.ti, log := [(0, .rootLoss)]} lolu) =
      "lolo" := by decide

def didhi : Site := ⟨[.listed .d, .ii, .listed .dh], .ii, []⟩
def vevi : Site := ⟨[.listed .v, .listed .e, .listed .v], .ii, []⟩

/-- B175.regular alone sees neither the trigger's root-loss history nor
the target's lexical origin. Its output here exhibits the missing gates. -/
theorem origin_controls :
    Nasal.spell (realize {suffix := ac, source := .didhi} didhi) = "dīdhī" ∧
    Nasal.spell (realize {suffix := ac, source := .vevi} vevi) = "vevī" ∧
    Nasal.spell (realize {suffix := B175.trc, source := .itAugment}
      ⟨[], .i, []⟩) = "i" ∧
    Nasal.spell (realize {suffix := B175.trc} ⟨[], .i, []⟩) = "e" ∧
    B175.regular (code didhi.stem) .simple ac = "dIDe".toList ∧
    B175.regular (code lolu.stem) .simple ac = "lolo".toList := by decide

theorem marker_controls :
    Nasal.spell (realize {suffix := B175.ti} ⟨[.listed .k], .r, []⟩) = "kar" ∧
    Nasal.spell (realize {suffix := B175.tas} ⟨[.listed .k], .r, []⟩) = "kṛ" ∧
    implicit? {suffix := {ac with mark := .git}} .vrddhi .r = none ∧
    implicit? {suffix := {ac with mark := .ngit}} .vrddhi .r = none ∧
    implicit? {suffix := {ac with mark := .kit}} .vrddhi .r = none ∧
    implicit? {suffix := ac, log := [(1, .kit), (0, .shIt)]} .vrddhi .r =
      some [.aa, .listed .r] := by decide

end Panini.Derivation.GradeDomain
