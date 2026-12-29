import Panini.Initial
import Panini.Batch.B013
import Panini.Batch.B063
import Panini.Batch.B065
import Panini.Batch.B066
import Panini.Batch.B067
import Panini.Batch.B176
import Panini.Grammar.Phonemes
import Panini.Grammar.VowelJunction
import Panini.Grammar.Visarga

/-!
# Feminine short-u bases through the singular cases

The input is a segmented B163 stem *without* its final short u. We assume
a principal feminine use, a coherent sense and a regular declension. The
choice of suffix is local to three analyses. For qualities we include the
ordinary unchanged alternatives of kharu and cluster-final fronts as in
the Kāśikā. The special vasu prescription, other vārttikas, unrestricted
gaṇas, and competing affixes are excluded. An empty result means no
proposal here. The lexical class cases do not infer the sense from spelling.

The Vedic comparison stops at stem formation. The case engine uses ordinary
non-vocative singulars at pause, excluding forms subject to iyaṅ or uvaṅ,
accent, and irregular case paradigms. Text uses precomposed IAST. The
phoneme inventory excludes anusvāra, so the saṃbhu example of B065 cannot
enter through the segmented interface.

For paṭvī and paṭuḥ, pāṇḍuḥ, kurūḥ, paṅgūḥ, kadrūḥ and kadruḥ compare
the Kāśikā on 4.1.44–47, 66, 68 and 71–72:
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
For the short and long paradigms and the optional nadī analysis:
https://www.learnsanskrit.org/guide/nominals/i-and-u-stems/
https://www.learnsanskrit.org/guide/nominals/aa-ii-and-uu-stems/
https://arshabodha.org/wp-content/uploads/abc/teachings/sanskrit/Declensions-1.pdf#page=5
https://sanskritvidya.com/hi/panini/1/4
https://sanskritvidya.com/panini/7/3
-/

namespace Panini.Derivation.FeminineStems

open Batch Grammar Integration
open B163 (Stem)
open B063 (Case)
open B065 (Register)

inductive Use where
  | descriptive (quality : Bool)
  | classTerm (human : Bool)
  | kadruGroup (name : Bool)
  deriving DecidableEq, Repr

inductive Route where
  | ngis | bare | ung
  deriving DecidableEq, Repr

def original (xs : Stem) := Nasal.spell xs ++ "u"

/-- Two adjacent consonants immediately before u, counting a single
aspirated stop as one even if it takes two Latin letters. -/
def clustered (xs : Stem) : Bool :=
  Initial.cluster ((xs.reverse.take 2).map B163.Phone.base)

-- connects: Panini.Initial | Panini.Batch.B163 | cluster_pair | The cluster input is computed on the final two actual phones, independent of all earlier sounds.
theorem cluster_pair (xs : Stem) (x y : B163.Phone) :
    clustered (xs ++ [x, y]) = true ↔
      x.base ∈ decode .h 14 ∧ y.base ∈ decode .h 14 := by
  simp [clustered, Initial.cluster_iff, and_comm]

def vocalic (xs : Stem) : B065.Vocalic := ⟨Nasal.spell xs, .shortU⟩

def from65 (f : B065.Form) : Option Route :=
  match f.suffix with
  | .nis => some .ngis
  | .none => some .bare
  | _ => none

/-- The special paṅgu prescription applies despite the cluster. For the
other excluded quality stems the commentary gives the unchanged form.
No general fallback for a negative lexical or semantic test is inferred. -/
def descriptive (xs : Stem) (r : Register) (q : Bool) : List Route :=
  if B066.additionalU false false (.simple (original xs)) = some .ung then [.ung]
  else
    let fs := B065.vocalicForms r (vocalic xs) q (clustered xs)
    if fs.isEmpty && q && Nasal.spell xs != "vas" &&
        (clustered xs || Nasal.spell xs == "khar") then [.bare]
    else fs.filterMap from65

def named (xs : Stem) (r : Register) (name : Bool) : List Route :=
  let s := original xs
  if s ∉ ["kadru", "kamaṇḍalu"] then []
  else match B067.uStem s (r == .vedic) name with
    | some f => if f.source.suffix = .uNg then [.ung] else []
    | none => [.bare]

def routes (xs : Stem) (r : Register) : Use → List Route
  | .descriptive q => descriptive xs r q
  | .classTerm human =>
    let kind := if human then B066.Denotation.humanClass else .otherClass
    if B066.classAffix (.simple (original xs)) kind false = some .ung then [.ung] else []
  | .kadruGroup name => named xs r name

-- coverage: 4.1.66 | class_iff | On the regular u-final class branch, ūṅ requires the human reading and no preceding y.
theorem class_iff (xs : Stem) (r : Register) (human : Bool) :
    routes xs r (.classTerm human) =
      if human = true ∧ (Nasal.spell xs).data.getLast? ≠ some 'y' then [.ung] else [] := by
  have last : (B066.Base.simple (original xs)).finalSound = some 'u' := by
    simp [B066.Base.finalSound, B066.Base.lastWord, original, String.toList,
      String.data_append, List.getLast?_append]
  have penult : (B066.Base.simple (original xs)).penult = (Nasal.spell xs).data.getLast? := by
    simp [B066.Base.penult, B066.Base.lastWord, original, String.toList, String.data_append]
  cases human <;> simp [routes, B066.human_u_iff _ _ _ last, penult]

-- coverage: 4.1.71 | named_eq | The Vedic ūṅ rule applies to kadru and kamaṇḍalu regardless of naming.
-- coverage: 4.1.72 | named_eq | Ordinary use of those same two bases distinguishes names from their unextended counterparts.
theorem named_eq (xs : Stem) (r : Register) (name : Bool) :
    routes xs r (.kadruGroup name) =
      if original xs ∈ ["kadru", "kamaṇḍalu"] then
        if r = .vedic ∨ name then [.ung] else [.bare]
      else [] := by
  by_cases h : original xs ∈ ["kadru", "kamaṇḍalu"] <;> cases r <;> cases name <;>
    simp only [routes, named, B067.uStem, h] <;> rfl

-- coverage: 4.1.44 | descriptive_eq | Optional ṅīṣ for short-u quality stems excludes kharu, clusters and the separate vasu prescription.
-- coverage: 4.1.45 | descriptive_eq | The only sampled u-final bahvādi member, bahu, licenses the pair without the quality test.
-- coverage: 4.1.46 | descriptive_eq | In Vedic usage bahu loses its unextended option.
-- coverage: 4.1.47 | descriptive_eq | The represented short-u bhu forms take mandatory ṅīṣ in Vedic usage.
-- coverage: 4.1.68 | descriptive_eq | Paṅgu takes ūṅ independently of the quality test and the pre-u cluster.
-- connects: Panini.Batch.B065 | Panini.Batch.B066 | descriptive_eq | The paṅgu prescription, cluster block and ordinary quality alternation share one stem and one ordered result.
theorem descriptive_eq (xs : Stem) (r : Register) (q : Bool) :
    let b := Nasal.spell xs
    routes xs r (.descriptive q) =
      if original xs = "paṅgu" then [.ung]
      else if r = .vedic ∧ (b = "bah" ∨ b ∈ B065.bhuFronts) then [.ngis]
      else if b = "bah" ∨ (q = true ∧ clustered xs = false ∧ b ≠ "khar" ∧ b ≠ "vas") then
        [.ngis, .bare]
      else if q = true ∧ b ≠ "vas" ∧ (clustered xs = true ∨ b = "khar") then [.bare]
      else [] := by
  have sample : vocalic xs ∈ B065.bahuSample ↔ Nasal.spell xs = "bah" := by
    simp [vocalic, B065.bahuSample]
  simp only [routes, descriptive, B066.pangu_iff, B065.vocalicForms, sample]
  change (if original xs = "paṅgu" then _ else _) = _
  simp only [vocalic, true_and]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · simp [Bool.and_eq_true, and_assoc]

/-- A total internal junction on single vowel inputs. -/
def contact (x y : B127.V) : String :=
  ((VowelJunction.primary .internal x y).head
    (by rw [VowelJunction.primary_eq]; simp)).text

def stem (front : String) : Route → String
  | .ngis => front ++ contact .u .ii
  | .bare => front ++ "u"
  | .ung => front ++ contact .u .uu

def stems (xs : Stem) (r : Register) (u : Use) : List String :=
  (routes xs r u).map (stem (Nasal.spell xs))

-- coverage: 6.1.77 | glide_agreement | For every computed ṅīṣ option, including the Vedic one, u plus ī gives vī while a bare option preserves u.
-- connects: Panini.Batch.B065 | Panini.Grammar.VowelJunction | glide_agreement | Internal phonological realization agrees with every spelling of the short-u classifier, retaining alternatives.
theorem glide_agreement (xs : Stem) (r : Register) (q : Bool) :
    let fs := B065.vocalicForms r (vocalic xs) q (clustered xs)
    (fs.filterMap from65).map (stem (Nasal.spell xs)) = B065.stems fs := by
  simp only [B065.vocalicForms]
  split
  · simp [B065.stems, B065.nis, B065.bare, B065.Vocalic.original, B065.spell, B065.Vocalic.beforeI, vocalic,
      from65, stem, String.append_assoc, show contact .u .ii = "vī" by rfl]
    <;> rfl
  split
  · simp [B065.stems, B065.nis, B065.bare, B065.Vocalic.original, B065.spell, B065.Vocalic.beforeI, vocalic,
      from65, stem, String.append_assoc, show contact .u .ii = "vī" by rfl]
    <;> rfl
  · rfl

-- coverage: 6.1.101 | length_agreement | The shared homogeneous merger realizes short u plus ūṅ as one long ū.
-- connects: Panini.Batch.B066 | Panini.Grammar.VowelJunction | length_agreement | The local last-vowel replacement agrees with the actual u plus ū merger on every short-u input.
theorem length_agreement (front : String) :
    stem front .ung = B066.vocalicForm (front ++ "u") .ung := by
  simp [stem, B066.vocalicForm, String.toList, String.data_append]
  rfl

-- connects: Panini.Batch.B067 | Panini.Batch.B066 | named_agreement | Every successful named or Vedic ūṅ derivative agrees with the common ūṅ realization and the exact earlier output.
theorem named_agreement (xs : Stem) (r : Register) (name : Bool) (f : B067.Feminine)
    (h : B067.uStem (original xs) (r == .vedic) name = some f) :
    stems xs r (.kadruGroup name) = [f.stem] ∧
      f.stem = B066.vocalicForm (original xs) .ung := by
  unfold B067.uStem at h
  split at h
  · rename_i hm
    have hr : r = .vedic ∨ name := by
      cases r <;> cases name <;> simp_all
    rw [stems, named_eq, if_pos hm, if_pos hr, List.map_singleton, length_agreement]
    change B066.vocalicForm (original xs) .ung :: [] = _ ∧ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with he | he <;> rw [he] at h ⊢ <;>
      split at h <;> first | cases h; exact ⟨rfl, rfl⟩ | skip
    all_goals split at h <;> cases h <;> exact ⟨rfl, rfl⟩
  · contradiction

/-! ## The new stem controls the singular endings

We group endings by their actual segments after B176. For ṅit cells
the form with āṭ is the nadī branch. Its added ā meets the ending first.
Final s is handled after the stem junction. -/

def slot : Case → B176.Slot
  | .nom => .nom
  | .acc => .acc
  | .instr => .instr
  | .dat => .ngit .dat
  | .abl => .ngit .abl
  | .gen => .ngit .gen
  | .loc => .ngit .loc

def noun (b : String) (r : Route) : B176.Noun :=
  let body := String.mk (stem b r).data.dropLast
  match r with
  | .bare => .short body .u .fem
  | .ung => .nadi body .u
  | .ngis => .nadi body .i

theorem noun_eq (b : String) (r : Route) :
    noun b r = match r with
    | .bare => B176.Noun.short b .u .fem
    | .ung => .nadi b .u
    | .ngis => .nadi (b ++ "v") .i := by
  have hi : stem b .ngis = (b ++ "v") ++ "ī" := by rw [String.append_assoc]; rfl
  cases r <;> simp [noun, hi, show stem b .bare = b ++ "u" by rfl,
    show stem b .ung = b ++ "ū" by rfl, String.data_append] <;> rfl

def pause (v : String) : List String :=
  if Visarga.atSite v true Visarga.nominal .pause = [.visarga] then [v ++ "ḥ"] else []

def su (v : B127.V) (f : B126.Feminine) : List String :=
  match B126.endingResidue (VowelJunction.phone v) f .su [.p .s] with
  | [] => [v.text]
  | [.p .s] => pause v.text
  | _ => []

def augmented (v y : B127.V) : List String :=
  (B127.alternatives .augmentAat (.plain y)).flatMap fun
    | "ai" => [contact v .ai]
    | "ā" => [contact v .aa]
    | _ => []

def regular (v : B127.V) (series : B128.Series) (q : B128.Qty) (f : B126.Feminine) :
    String → String → List String
  | "", "s" => su v f
  | "", "am" => FirstVowel.amForms "" series q .fem
  | "", "ā" => [contact v .aa]
  | "ā", "e" => augmented v .e
  | "ā", "as" => (augmented v .a).flatMap pause
  | "ā", "ām" => (augmented v .aa).map (· ++ "m")
  | _, _ => []

def junction (c : Case) (f : B176.Form) : List String :=
  match f.last, f.aug, f.ending with
  | "u", a, e => regular .u .u .short .neither a e
  | "ū", a, e => regular .uu .u .long .neither a e
  | "ī", a, e => regular .ii .i .long .ngi a e
  | "a", "", "au" => [contact .a .au]
  | "o", "", "e" => [contact .o .e]
  | "o", "", "as" =>
    let e : B128.Sup := if c = .abl then .ngasi else .ngas
    if B128.oblique [] (.eng .o) e = ['o', 's'] then pause "o" else []
  | _, _, _ => []

def inflect (b : String) (r : Route) (c : Case) : List String :=
  (B176.decline (noun b r) (slot c)).flatMap fun f =>
    (junction c f).map (f.base ++ ·)

def forms (xs : Stem) (u : Use) (c : Case) : List String :=
  (routes xs .ordinary u).flatMap fun r => inflect (Nasal.spell xs) r c

/-- Independent spellings relative to the material before the original u. -/
def tails : Route → Case → List String
  | .bare, .nom => ["uḥ"]
  | .bare, .acc => ["um"]
  | .bare, .instr => ["vā"]
  | .bare, .dat => ["ave", "vai"]
  | .bare, .abl | .bare, .gen => ["oḥ", "vāḥ"]
  | .bare, .loc => ["au", "vām"]
  | .ung, .nom => ["ūḥ"]
  | .ung, .acc => ["ūm"]
  | .ung, .instr => ["vā"]
  | .ung, .dat => ["vai"]
  | .ung, .abl | .ung, .gen => ["vāḥ"]
  | .ung, .loc => ["vām"]
  | .ngis, .nom => ["vī"]
  | .ngis, .acc => ["vīm"]
  | .ngis, .instr => ["vyā"]
  | .ngis, .dat => ["vyai"]
  | .ngis, .abl | .ngis, .gen => ["vyāḥ"]
  | .ngis, .loc => ["vyām"]

private theorem decline_prefix (b : String) (r : Route) (c : Case) :
    B176.decline (noun b r) (slot c) =
      (B176.decline (noun "" r) (slot c)).map (fun f => {f with base := b ++ f.base}) := by
  rw [noun_eq, noun_eq]
  have he : b = b ++ "" := by simp
  cases r with
  | bare =>
    refine (congrArg (fun z => B176.decline (.short z .u .fem) (slot c)) he).trans ?_
    cases c <;> rfl
  | ung =>
    refine (congrArg (fun z => B176.decline (.nadi z .u) (slot c)) he).trans ?_
    cases c <;> rfl
  | ngis => cases c <;> rfl

-- coverage: 6.1.68 | paradigm | Su loses its sole s after ṅīṣ but keeps it after ūṅ and bare short u.
-- coverage: 6.1.90 | paradigm | The nadī augment gives ai before e and ā before the a-series endings, feeding internal yaṇ.
-- coverage: 6.1.110 | paradigm | Ghi o absorbs a of ṅasi and ṅas and leaves final s for pause.
-- coverage: 7.3.111 | paradigm | The ghi branch of short feminine u has o before dative, ablative and genitive operations.
-- coverage: 7.3.116 | paradigm | The long nadī locative uses augmented ām and yields vām or vyām relative to the original front.
-- coverage: 7.3.117 | paradigm | Short u has both locative outcomes, au and vām, in the feminine.
-- connects: Panini.Batch.B176 | Panini.Batch.B127 | paradigm | The actual āṭ and vowel of the inflected form determine the subsequent grade.
-- connects: Panini.Batch.B176 | Panini.Batch.B128 | paradigm | Preserve quantity before am and apply the o-specific oblique contraction only after the ghi edit.
-- connects: Panini.Batch.B126 | Panini.Grammar.Visarga | paradigm | The loss test passes only surviving s to the pause operation in the nominative.
theorem paradigm (b : String) (r : Route) (c : Case) :
    inflect b r c = (tails r c).map (b ++ ·) := by
  have h : inflect "" r c = tails r c := by cases r <;> cases c <;> decide
  rw [← h]
  unfold inflect
  rw [decline_prefix]
  simp [List.flatMap_map, Function.comp_def, List.map_flatMap, List.map_map, String.append_assoc]
  rfl

def ngitSup : B176.Ngit → B013.Sup
  | .dat => .datSg
  | .abl => .ablSg
  | .gen => .genSg
  | .loc => .locSg

def nominal (b : String) (r : Route) : B013.Nominal :=
  { head := stem b r, gender := if r = .bare then .contextualFem else .fixedFem }

/-- The earlier classifier lists nadī first, while the later editing
function emits the unaugmented ghi form first. -/
-- coverage: 1.4.3 | branch_agreement | Both derived long feminines have only nadī in the four ṅit singulars.
-- coverage: 1.4.6 | branch_agreement | Each unextended short-u stem has both nadī and ghi, matching the actual alternatives after affix edits.
-- coverage: 7.3.112 | branch_agreement | In each ṅit cell exactly the nadī readings have āṭ.
-- connects: Panini.Batch.B013 | Panini.Batch.B176 | branch_agreement | Designations agree with the later visible augment decisions in reverse enumeration order.
theorem branch_agreement (b : String) (r : Route) (k : B176.Ngit) :
    B013.alternatives (nominal b r) (ngitSup k) {} =
      (B176.decline (noun b r) (.ngit k)).reverse.map fun f =>
        if f.aug = "ā" then B013.Declension.nadi else .ghi := by
  have hu : (stem b .bare).data.getLast? = some 'u' := by
    simp [stem, String.data_append, List.getLast?_append]
  have neq (w : String) (h : w.data.getLast? = some 'i') : stem b .bare ≠ w := by
    intro he
    rw [he, h] at hu
    contradiction
  have hn : (ngitSup k).ngit = true := by cases k <;> rfl
  rw [noun_eq]
  cases r with
  | bare =>
    have short : B013.iuFinal (stem b .bare) = .short := by
      unfold B013.iuFinal
      rw [String.toList, hu]
      rfl
    have hs := neq "sakhi" rfl
    have hp := neq "pati" rfl
    simp only [B013.alternatives, B013.nadi, B013.residualGhi, nominal,
      short, hn, hs, hp, B013.branch]
    cases k <;> rfl
  | ung =>
    have long : B013.iuFinal (nominal b .ung).head = .long := by
      simp [nominal, stem, B013.iuFinal, String.toList, String.data_append,
        List.getLast?_append, show contact .u .uu = "ū" from rfl]
    rw [B013.ordinary_long _ _ _ long rfl]
    cases k <;> rfl
  | ngis =>
    have long : B013.iuFinal (nominal b .ngis).head = .long := by
      simp [nominal, stem, B013.iuFinal, String.toList, String.data_append,
        List.getLast?_append, show contact .u .ii = "vī" from rfl]
    rw [B013.ordinary_long _ _ _ long rfl]
    cases k <;> rfl

/-! ## Recovering all compatible analyses with a known lexical front -/

def rows : List Case := [.nom, .acc, .instr, .dat, .abl, .gen, .loc]

def analyze (xs : Stem) (u : Use) (word : String) : List (Route × Case) :=
  (routes xs .ordinary u).flatMap fun r =>
    (rows.filter fun c => decide (word ∈ inflect (Nasal.spell xs) r c)).map (r, ·)

theorem analyze_iff (xs : Stem) (u : Use) (word : String) (r : Route) (c : Case) :
    (r, c) ∈ analyze xs u word ↔
      r ∈ routes xs .ordinary u ∧ word ∈ inflect (Nasal.spell xs) r c := by
  have hr : c ∈ rows := by cases c <;> decide
  simp [analyze, List.mem_flatMap, hr]

theorem round_trip (xs : Stem) (u : Use) (word : String) (c : Case) :
    word ∈ forms xs u c ↔ ∃ r, (r, c) ∈ analyze xs u word := by
  simp only [forms, List.mem_flatMap, analyze_iff]

private theorem cancel (b x y : String) (h : b ++ x = b ++ y) : x = y := by
  have he := congrArg String.data h
  rw [String.data_append, String.data_append] at he
  exact congrArg String.mk (List.append_cancel_left he)

/-- For any two underlying choices sharing an original front, all case
ambiguity is confined to ablative and genitive. Across routes only short
and long u share forms, exactly in the five oblique cases. -/
theorem overlap (b : String) (r s : Route) (c d : Case) :
    (∃ w ∈ inflect b r c, w ∈ inflect b s d) ↔
      (c = d ∨ (c = .abl ∧ d = .gen) ∨ (c = .gen ∧ d = .abl)) ∧
      (r = s ∨ (r ≠ .ngis ∧ s ≠ .ngis ∧ c ≠ .nom ∧ c ≠ .acc)) := by
  have remove : (∃ w ∈ inflect b r c, w ∈ inflect b s d) ↔
      ∃ x ∈ tails r c, x ∈ tails s d := by
    rw [paradigm, paradigm]
    constructor
    · rintro ⟨w, hw, hw'⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hw'
      have hyx := cancel _ _ _ he
      exact ⟨x, hx, hyx ▸ hy⟩
    · rintro ⟨x, hx, hy⟩
      exact ⟨_, List.mem_map_of_mem hx, List.mem_map_of_mem hy⟩
  rw [remove]
  cases r <;> cases s <;> cases c <;> cases d <;> decide

-- connects: Panini.Batch.B065 | Panini.Batch.B176 | option_count | The two stem alternatives produce three distinct spellings in each ṅit cell, two elsewhere.
theorem option_count (xs : Stem) (u : Use) (c : Case)
    (h : routes xs .ordinary u = [.ngis, .bare]) :
    (forms xs u c).Nodup ∧
      (forms xs u c).length = if c ∈ [Case.dat, .abl, .gen, .loc] then 3 else 2 := by
  have eq : forms xs u c =
      (tails .ngis c ++ tails .bare c).map (Nasal.spell xs ++ ·) := by
    simp [forms, h, paradigm]
  have hn : (tails .ngis c ++ tails .bare c).Nodup := by cases c <;> decide
  rw [eq, List.length_map]
  refine ⟨List.Pairwise.map _ (fun x y hne he => hne (cancel _ x y he)) hn, ?_⟩
  cases c <;> decide

-- connects: Panini.Batch.B067 | Panini.Batch.B176 | name_contrast | For kadru and kamaṇḍalu, changing ordinary name status separates the direct forms but leaves a shared option in every oblique singular.
theorem name_contrast (xs : Stem) (h : original xs ∈ ["kadru", "kamaṇḍalu"]) (c : Case) :
    (∃ w ∈ forms xs (.kadruGroup false) c, w ∈ forms xs (.kadruGroup true) c) ↔
      c ≠ .nom ∧ c ≠ .acc := by
  simp only [forms, named_eq, if_pos h]
  change (∃ w ∈ inflect (Nasal.spell xs) .bare c ++ [],
    w ∈ inflect (Nasal.spell xs) .ung c ++ []) ↔ _
  rw [List.append_nil, List.append_nil, overlap]
  simp

/-! ## Checks on actual segmented words -/

def pat : Stem := [.listed .p, .listed .a, .listed .«ṭ»]
def kadr : Stem := [.listed .k, .listed .a, .listed .d, .listed .r]

theorem patu_cases :
    forms pat (.descriptive true) .nom = ["paṭvī", "paṭuḥ"] ∧
    forms pat (.descriptive true) .dat = ["paṭvyai", "paṭave", "paṭvai"] ∧
    forms pat (.descriptive true) .gen = ["paṭvyāḥ", "paṭoḥ", "paṭvāḥ"] ∧
    forms pat (.descriptive true) .loc = ["paṭvyām", "paṭau", "paṭvām"] ∧
    analyze pat (.descriptive true) "paṭvāḥ" = [(.bare, .abl), (.bare, .gen)] ∧
    analyze pat (.descriptive true) "paṭūḥ" = [] ∧
    forms pat (.descriptive false) .nom = [] := by decide

theorem lexical_examples :
    forms kadr (.kadruGroup true) .nom = ["kadrūḥ"] ∧
    forms kadr (.kadruGroup false) .nom = ["kadruḥ"] ∧
    forms kadr (.kadruGroup false) .loc = ["kadrau", "kadrvām"] ∧
    forms kadr (.kadruGroup true) .loc = ["kadrvām"] ∧
    stems kadr .vedic (.kadruGroup false) = ["kadrū"] ∧
    forms pat (.kadruGroup true) .nom = [] := by decide

theorem phonological_controls :
    let pangu : Stem := [.listed .p, .listed .a, .listed .«ṅ», .listed .g]
    let pandu : Stem := [.listed .p, .aa, .listed .«ṇ», .listed .«ḍ»]
    let kur : Stem := [.listed .k, .listed .u, .listed .r]
    let adhvary : Stem := [.listed .a, .listed .dh, .listed .v, .listed .a, .listed .r, .listed .y]
    clustered pangu = true ∧ clustered pandu = true ∧ clustered [.listed .«ḍh»] = false ∧
    forms pangu (.descriptive true) .nom = ["paṅgūḥ"] ∧
    forms pandu (.descriptive true) .nom = ["pāṇḍuḥ"] ∧
    forms kur (.classTerm true) .nom = ["kurūḥ"] ∧
    forms kur (.classTerm false) .nom = [] ∧
    forms adhvary (.classTerm true) .nom = [] := by decide

theorem register_examples :
    let bah : Stem := [.listed .b, .listed .a, .listed .h]
    let vibh : Stem := [.listed .v, .listed .i, .listed .bh]
    stems bah .ordinary (.descriptive false) = ["bahvī", "bahu"] ∧
    stems bah .vedic (.descriptive false) = ["bahvī"] ∧
    stems vibh .vedic (.descriptive false) = ["vibhvī"] ∧
    stems vibh .ordinary (.descriptive false) = [] := by decide

end Panini.Derivation.FeminineStems
