import Panini.RuleExact
import Panini.Derivation.Particles

/-!
# Local particle designations

The Sanskrit Documents site puts two Kāśikā paragraphs (prādayaḥ,
upasargāḥ kriyāyoge) on its 1.4.58 page. From gatiś ca onward the
page number is therefore one less than the sūtra number in this project.
The reading lines cite the page displaying the relevant text. For the
shared nipāta heading and coexistence of names see Kāśikā on 1.4.56
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.56.htm .

We decide a single application to one analysed occurrence. The output
is the exact list of names contributed by the step with its inherited
context. The canonical order is nipāta, upasarga, gati, omitting absent
names. An empty list as one possible output means withholding this
optional application. An inapplicable rule has no outputs at all. Neither
case revokes labels acquired independently. Other prescriptions, including
separate vārttika additions and later karmapravacanīya competition, are
outside the individual steps.

The keys below are lexical keys in pre-sandhi IAST, distinguishing
genuine items from lookalikes. In particular the normalized keys "ā"
and "ud" represent āṅ and ut. An imitation has its own extent and
does not refer to the imitated word's lexical entry. The caller supplies
the analysis, including sense, homonym resolution, established avyaya
status where tested, and the list of action occurrences with which this
expression is in construction. This last list includes semantic links
inside derivatives. Physical adjacency is neither necessary nor sufficient.
-/

namespace Panini.Certified.Particles

open Batch

inductive Occurrence where
  | lexeme (key : String)
  | imitation (sound : String)
  deriving DecidableEq

inductive Root where
  | krn | bhu | as | vad | other (id : String)
  deriving DecidableEq

/-- The root names denote the actual grammatical entries, including
kṛñ 'do', bhū 'become', as 'be' and vad 'speak'. A different entry
can have any identifier. Motion is the sense here, independently of
which root expresses it. -/
structure Action where
  node : Nat
  root : Root
  motion : Bool := false

inductive Cause where
  | binding | other
  deriving DecidableEq

inductive Meaning where
  | honour | contempt | indifference | adornment | possession | satiety
  | addressingAnother | concealment | strengthenWeak | contact | marriage
  | favourable (cause : Cause)
  | analogy | other
  deriving DecidableEq

inductive Reference where
  | substance | nonSubstantial
  deriving DecidableEq

/-- Gaṇapāṭha references are to readings in their intended senses.
A token may have multiple entries, and other classes remain possible.
The number is a local database identifier, independent of list order. -/
inductive ClassRef where
  | cadi (index : Nat) | uryadi (index : Nat) | other (name : String) (index : Nat)
  deriving DecidableEq

structure Query where
  item : Occurrence
  action : Action
  related : List Nat
  meaning : Meaning := .other
  reference : Reference := .nonSubstantial
  morph : B016.Morph := .indeclinable
  following : List String := []
  classes : List ClassRef := []
  affixes : List B016.Affix := []
  result : List B015.Tag

/-- A proposed assignment can be checked even if unrelated material
occurs before and after the relevant link. -/
def attached (q : Query) : Prop :=
  ∃ before after : List Nat, q.related = before ++ q.action.node :: after

def linked (q : Query) : Bool := q.related.any (· == q.action.node)

theorem linked_iff (q : Query) : linked q = true ↔ attached q := by
  simp only [linked, List.any_eq_true, beq_iff_eq, exists_eq_right, attached]
  exact List.mem_iff_append

def lexical (words : List String) (q : Query) : Bool :=
  match q.item with
  | .lexeme w => words.contains w
  | .imitation _ => false

theorem lexical_iff (words : List String) (q : Query) :
    lexical words q = true ↔ ∃ w ∈ words, q.item = .lexeme w := by
  cases h : q.item <;> simp [lexical, h]

inductive Force where
  | obligatory | optional
  deriving DecidableEq

/-- The projection of the positive gati branch, with the coexisting
nipāta of the heading. The optional branch can also leave the current
analysis unchanged. -/
def outputs (f : Force) : List (List B015.Tag) :=
  match f with
  | .obligatory => [[.nipata,.gati]]
  | .optional => [[.nipata,.gati],[]]

def gati (test : Query → Bool) (f : Force) (q : Query) : Bool :=
  let proposals := if linked q && test q then outputs f else []
  proposals.contains q.result

def marked (q : Query) : Prop := q.result = [.nipata,.gati]

def alternatives (q : Query) : Prop := marked q ∨ q.result = []

theorem mandatory (test : Query → Bool) (q : Query) :
    gati test .obligatory q = true ↔ attached q ∧ test q = true ∧ marked q := by
  unfold gati
  split <;> simp_all [outputs, marked, linked_iff]

theorem optional (test : Query → Bool) (q : Query) :
    gati test .optional q = true ↔ attached q ∧ test q = true ∧ alternatives q := by
  unfold gati
  split <;> simp_all [outputs, alternatives, marked, linked_iff]

/-- Reusable positive context for witnesses. -/
def sample (key : String) (sense : Meaning := .other) : Query :=
  { item := .lexeme key, action := ⟨4,.krn,false⟩, related := [2,4,9],
    meaning := sense, result := [.nipata,.gati] }

/-!
## The prādi list and its action-linked use

We take the twenty-two items (including separate nis, nir, dus and
dur) in the order shown in the Prathamāvṛtti examples. The Kāśikā's
two separate paragraphs are decisive for the distinction between the
unlinked and linked uses. A substantial use such as the adjective parā
in the army example does not denote an action-related prefix.
-/

def praUse (q : Query) : B015.Use :=
  if q.reference = .substance then .substance
  else if linked q then .withAction else .separate

def pradi (q : Query) : Prop :=
  (∃ w ∈ B015.pradi, q.item = .lexeme w) ∧ q.reference = .nonSubstantial

def give (tags : List B015.Tag) (pass : Bool) (q : Query) : Bool :=
  (if pass then [tags] else []).contains q.result

private theorem give_iff (tags : List B015.Tag) (b : Bool) (q : Query) :
    give tags b q = true ↔ b = true ∧ q.result = tags := by
  cases b <;> simp [give]

def hasPradi (q : Query) : Bool :=
  match q.item with
  | .lexeme w =>
    (Derivation.Particles.lexicon.lookup w).isSome && praUse q != .substance
  | .imitation _ => false

def classifyPradi (q : Query) : Bool := give [.nipata] (hasPradi q) q

def pradiSpec (q : Query) : Prop := pradi q ∧ q.result = [.nipata]

-- coverage: 1.4.58 | exactPradi | The twenty-two prādi items receive nipāta in every non-substantial use, independently of action linkage.
-- reading: 1.4.58 | exactPradi | Kāśikā prādayaḥ with asattve from 57 and the nipāta heading, before the distinct upasarga step | Normalized lexical key and substantive versus non-substantive denotation | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.58.htm
-- connects: Panini.Batch.B015 | Panini.Derivation.Particles | exactPradi | Lookup in the aligned typed lexicon recognizes exactly the complete normalized prādi list on the specified uses.
theorem exactPradi : RuleExact "1.4.58" classifyPradi pradiSpec := by
  refine ⟨?_, ⟨{sample "ā" with related := [], result := [.nipata]}, by decide⟩,
    ⟨{sample "parā" with reference := .substance, result := [.nipata]}, by decide⟩⟩
  intro q
  rw [classifyPradi, give_iff]
  cases he : q.item <;> cases hd : q.reference <;> cases hl : linked q <;>
    simp [hasPradi, pradiSpec, pradi, he, hd, hl, praUse, ← Derivation.Particles.keyDomain]

def prefixUse (q : Query) : Bool :=
  match q.item with
  | .lexeme w => (B015.tags w (praUse q)).contains .upasarga
  | .imitation _ => false

def upasarga (q : Query) : Bool := give [.nipata,.upasarga] (prefixUse q) q

def upasargaSpec (q : Query) : Prop :=
  pradi q ∧ attached q ∧ q.result = [.nipata,.upasarga]

private theorem prefix_iff (q : Query) :
    prefixUse q = true ↔ pradi q ∧ attached q := by
  rw [← linked_iff]
  cases he : q.item <;> cases hd : q.reference <;> cases hl : linked q <;>
    simp [prefixUse, he, pradi, hd, praUse, hl, B015.upasarga_iff]

-- coverage: 1.4.59 | exactUpasarga | Only a non-substantial prādi related to this action receives upasarga alongside nipāta.
-- reading: 1.4.59 | exactUpasarga | Kāśikā upasargāḥ kriyāyoge as the second paragraph on the combined page, apart from supplementary vārttikas | Prādi lexical keys, denotation, action occurrence identifiers and semantic dependencies | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.58.htm
theorem exactUpasarga : RuleExact "1.4.59" upasarga upasargaSpec := by
  refine ⟨?_, ⟨{sample "pra" with result := [.nipata,.upasarga]}, by decide⟩,
    ⟨{sample "pra" with related := [2,9], result := [.nipata,.upasarga]}, by decide⟩⟩
  intro q
  rw [upasarga, give_iff, prefix_iff, and_assoc, upasargaSpec]

/-- The existing prādi classifier ignores *which* linked verb it is.
The witness verb used here is eliminated by its uniform equivalence
theorem. No restriction to kṛ is made. -/
def combined (q : Query) : Bool :=
  match q.item with
  | .lexeme w =>
    give (Derivation.Particles.names w (praUse q) .kr)
      (Derivation.Particles.linked w (praUse q) .kr) q
  | .imitation _ => false

def combinedSpec (q : Query) : Prop :=
  pradi q ∧ attached q ∧ q.result = [.nipata,.upasarga,.gati]

-- coverage: 1.4.60 | exactCombined | The gati step for linked prādi preserves both nipāta and upasarga, with no loss of a name permitted.
-- reading: 1.4.60 | exactCombined | Kāśikā gatiś ca with ca authorizing simultaneous names, excluding independent vārttika additions | Same analysed denotation and action dependencies as the preceding upasarga rule | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.59.htm
-- connects: Panini.Batch.B015 | Panini.Derivation.Particles | exactCombined | The typed gati and normalized upasarga analyses together yield the exact three-name output for any input key.
theorem exactCombined : RuleExact "1.4.60" combined combinedSpec := by
  let p := sample "ud"
  refine ⟨?_, ⟨{p with result := [.nipata,.upasarga,.gati]}, by decide⟩,
    ⟨{p with result := [.nipata,.gati]}, by decide⟩⟩
  intro q
  rw [combinedSpec, ← and_assoc, ← prefix_iff]
  cases he : q.item with
  | imitation _ => simp [combined, prefixUse, he]
  | lexeme w =>
    simp only [combined, he, give_iff, Derivation.Particles.linked_iff,
      prefixUse, List.contains_iff_mem, B015.upasarga_iff]
    apply and_congr_right
    intro h
    rw [(Derivation.Particles.three_names w (praUse q) .kr).1.mpr h]

/-!
## Lexical classes and imitations

For cādi (an open class in this tradition) and ūryādi the lexical
authority supplies gaṇa references, including their lexical senses.
These are membership in the external lists, never an instruction to
apply a grammatical label. No enumeration of either gaṇa is claimed.
A lexeme can also be the result of a prior derivation. The affixes in
that analysis are ordered inner to outer and remain identified after
marker deletion. An imitation used as a quoted sound is a distinct
analysis from a derivative formed on that imitation.
-/

def cadiEntries (q : Query) : Bool :=
  q.classes.any fun
    | .cadi _ => true
    | _ => false

def cadi (q : Query) : Bool :=
  match q.item with
  | .lexeme _ => give [.nipata] (cadiEntries q && q.reference != .substance) q
  | _ => false

def cadiSpec (q : Query) : Prop :=
  (∃ key, q.item = .lexeme key) ∧ (∃ i, ClassRef.cadi i ∈ q.classes) ∧
    q.reference = .nonSubstantial ∧ q.result = [.nipata]

private theorem cadi_mem (q : Query) :
    cadiEntries q = true ↔ ∃ i, ClassRef.cadi i ∈ q.classes := by
  rw [cadiEntries, List.any_eq_true]
  constructor
  · rintro ⟨r,h,hr⟩
    cases r <;> first | contradiction | exact ⟨_,h⟩
  · rintro ⟨i,h⟩
    exact ⟨.cadi i,h,rfl⟩

-- coverage: 1.4.57 | exactCadi | On the full supplied lexical classification, a cādi occurrence contributes nipāta except in a substantial use.
-- reading: 1.4.57 | exactCadi | Kāśikā reads sattva as dravya and asattve as an exclusion, with no action-link condition | Lexical identity, external cādi entries including open-class uses, and denotation, with gaṇa assignment itself upstream | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.57.htm
theorem exactCadi : RuleExact "1.4.57" cadi cadiSpec := by
  refine ⟨?_, ⟨{sample "ca" with classes := [.cadi 1], related := [], result := [.nipata]}, by decide⟩,
    ⟨{sample "paśu" with classes := [.cadi 2], reference := .substance, result := [.nipata]}, by decide⟩⟩
  intro q
  cases h : q.item <;> cases d : q.reference <;>
    simp [cadi, cadiSpec, h, d, give_iff, cadi_mem, and_assoc]

def uryadiEntries (q : Query) : Bool :=
  q.classes.any fun
    | .uryadi _ => true
    | _ => false

def becoming (q : Query) : Bool :=
  match q.item with
  | .imitation _ => false
  | .lexeme _ =>
    [Root.krn,.bhu,.as].contains q.action.root &&
      (uryadiEntries q || [some B016.Affix.cvi, some .dac].contains q.affixes.getLast?)

def becomingSpec (q : Query) : Prop :=
  attached q ∧ (∃ key, q.item = .lexeme key) ∧
  (q.action.root = .krn ∨ q.action.root = .bhu ∨ q.action.root = .as) ∧
  ((∃ i, ClassRef.uryadi i ∈ q.classes) ∨
    (∃ inner, q.affixes = inner ++ [.cvi]) ∨ (∃ inner, q.affixes = inner ++ [.dac])) ∧
  marked q

private theorem uryadi_mem (q : Query) :
    uryadiEntries q = true ↔ ∃ i, ClassRef.uryadi i ∈ q.classes := by
  rw [uryadiEntries, List.any_eq_true]
  constructor
  · rintro ⟨r,h,hr⟩
    cases r <;> first | contradiction | exact ⟨_,h⟩
  · rintro ⟨i,h⟩
    exact ⟨.uryadi i,h,rfl⟩

-- coverage: 1.4.61 | exactBecoming | The ūryādi, cvi-final and ḍāc-final routes all require an action link to kṛ, bhū or as and yield gati with nipāta.
-- reading: 1.4.61 | exactBecoming | Kāśikā extends the three-root restriction to the lexical class by association with the two affixes | External ūryādi entry in the specified sense, ordered derivational affixes, linked action and root identity | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.60.htm
theorem exactBecoming : RuleExact "1.4.61" (gati becoming .obligatory) becomingSpec := by
  refine ⟨?_, ⟨{sample "śuklī" with affixes := [.cvi]}, by decide⟩,
    ⟨{sample "ūrī" with classes := [.uryadi 1], action := ⟨4,.vad,false⟩}, by decide⟩⟩
  intro q
  rw [mandatory]
  cases h : q.item <;>
    simp [becoming, becomingSpec, h, uryadi_mem, and_assoc, List.getLast?_eq_some_iff]

def echo (q : Query) : Bool :=
  match q.item with
  | .imitation _ => q.following.head? != some "iti"
  | _ => false

def echoSpec (q : Query) : Prop :=
  attached q ∧ (∃ sound, q.item = .imitation sound) ∧
    (∀ rest, q.following ≠ "iti" :: rest) ∧ marked q

-- coverage: 1.4.62 | exactEcho | A linked imitation of any extent gets gati and nipāta exactly when the immediately following token is not iti.
-- reading: 1.4.62 | exactEcho | Kāśikā and Nyāsa take anitiparam as excluding iti after the imitation, regardless of earlier or later iti | Identified imitation and extent, following tokens before sandhi, semantic dependencies | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.61.htm
theorem exactEcho : RuleExact "1.4.62" (gati echo .obligatory) echoSpec := by
  let q := {sample "khāṭ" with item := .imitation "khāṭ"}
  refine ⟨?_, ⟨{q with following := ["kṛtya","iti"]}, by decide⟩,
    ⟨{q with following := ["iti","kṛtvā"]}, by decide⟩⟩
  intro x
  rw [mandatory]
  cases h : x.item <;> cases f : x.following <;> simp [echo, echoSpec, h, f]

/-!
## Paired meanings, exclusions and homonyms

The meaning field is a projection of the reading onto the distinctions
at issue. Honour includes the affectionate attentiveness of ādara.
For anādara we follow the Nyāsa's alternative treating contempt and
indifference as two possibilities. Satiety means cessation of the
strong desire in the Kāśikā's drinking example. Contact is physical
application, not association in general. The unmarked case outside
these distinctions is other. For the negative conditions, all meanings
except the named exclusion are retained on the specified lexeme.
-/

def respect (q : Query) : Bool :=
  match q.meaning with
  | .honour => lexical ["sat"] q
  | .contempt | .indifference => lexical ["asat"] q
  | _ => false

def respectSpec (q : Query) : Prop :=
  attached q ∧
    ((q.item = .lexeme "sat" ∧ q.meaning = .honour) ∨
     (q.item = .lexeme "asat" ∧ (q.meaning = .contempt ∨ q.meaning = .indifference))) ∧
    marked q

-- coverage: 1.4.63 | exactRespect | The respective pairs are sat with honour and asat with contempt or indifference, each requiring an action link.
-- reading: 1.4.63 | exactRespect | Kāśikā yathākramam and the Nyāsa's disjunctive gloss of anādara, with no special root restriction | Lexical identity, kind of regard and linked action | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.62.htm
theorem exactRespect : RuleExact "1.4.63" (gati respect .obligatory) respectSpec := by
  refine ⟨?_, ⟨sample "asat" .indifference, by decide⟩,
    ⟨sample "sat" .indifference, by decide⟩⟩
  intro q
  rw [mandatory]
  cases h : q.meaning <;> simp [respect, respectSpec, h, lexical_iff]

def atSense (words : List String) (sense : Meaning) (q : Query) : Bool :=
  if q.meaning == sense then lexical words q else false

def outsideSense (words : List String) (sense : Meaning) (q : Query) : Bool :=
  if q.meaning == sense then false else lexical words q

private theorem atSense_iff (words : List String) (s : Meaning) (q : Query) :
    atSense words s q = true ↔
    (∃ w ∈ words, q.item = .lexeme w) ∧ q.meaning = s := by
  by_cases h : q.meaning = s <;> simp [atSense, h, lexical_iff]

private theorem outsideSense_iff (words : List String) (s : Meaning) (q : Query) :
    outsideSense words s q = true ↔
    (∃ w ∈ words, q.item = .lexeme w) ∧ q.meaning ≠ s := by
  by_cases h : q.meaning = s <;> simp [outsideSense, h, lexical_iff]

def alamSpec (q : Query) : Prop :=
  attached q ∧ q.item = .lexeme "alam" ∧ q.meaning = .adornment ∧ marked q

-- coverage: 1.4.64 | exactAlam | Alam contributes gati and nipāta only for adornment in action construction.
-- reading: 1.4.64 | exactAlam | Kāśikā bhūṣaṇe, excluding prohibition, capacity and sufficiency without narrowing to kṛ | The alam lexeme, sense of the occurrence and action dependencies | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.63.htm
theorem exactAlam : RuleExact "1.4.64" (gati (atSense ["alam"] .adornment) .obligatory) alamSpec := by
  refine ⟨?_, ⟨sample "alam" .adornment, by decide⟩, ⟨sample "alam", by decide⟩⟩
  intro q
  simp [mandatory, atSense_iff, alamSpec, and_assoc]

def antarSpec (q : Query) : Prop :=
  attached q ∧ q.item = .lexeme "antar" ∧ q.meaning ≠ .possession ∧ marked q

-- coverage: 1.4.65 | exactAntar | Antar linked to an action receives gati and nipāta outside taking possession.
-- reading: 1.4.65 | exactAntar | Kāśikā glosses parigraha as appropriating, and the separate upasarga vārttika is outside this gati prescription | Antar lexeme, sense of appropriation versus other use, and action dependencies | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.64.htm
theorem exactAntar : RuleExact "1.4.65" (gati (outsideSense ["antar"] .possession) .obligatory) antarSpec := by
  refine ⟨?_, ⟨sample "antar", by decide⟩, ⟨sample "antar" .possession, by decide⟩⟩
  intro q
  simp [mandatory, outsideSense_iff, antarSpec, and_assoc]

def desireSpec (q : Query) : Prop :=
  attached q ∧ (q.item = .lexeme "kaṇe" ∨ q.item = .lexeme "manas") ∧
    q.meaning = .satiety ∧ marked q

-- coverage: 1.4.66 | exactDesire | Kaṇe or manas, distinguished from manasi, gets gati and nipāta when the action satisfies an intense desire.
-- reading: 1.4.66 | exactDesire | Kāśikā and Nyāsa take śraddhāpratīghāta as cessation of strong desire | Pre-sandhi lexeme, semantic interpretation of desire and action dependencies | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.65.htm
theorem exactDesire : RuleExact "1.4.66" (gati (atSense ["kaṇe","manas"] .satiety) .obligatory) desireSpec := by
  refine ⟨?_, ⟨{sample "manas" .satiety with action := ⟨4,.other "han",false⟩}, by decide⟩,
    ⟨sample "manasi" .satiety, by decide⟩⟩
  intro q
  simp [mandatory, atSense_iff, desireSpec, and_assoc, or_and_right, exists_or]

def invariant (key : String) (q : Query) : Bool :=
  match q.morph with
  | .indeclinable => lexical [key] q
  | .inflected => false

private theorem invariant_iff (key : String) (q : Query) :
    invariant key q = true ↔ q.item = .lexeme key ∧ q.morph = .indeclinable := by
  cases h : q.morph <;> simp [invariant, h, lexical_iff]

def purasSpec (q : Query) : Prop :=
  attached q ∧ q.item = .lexeme "puras" ∧ q.morph = .indeclinable ∧ marked q

-- coverage: 1.4.67 | exactPuras | Indeclinable puras linked to the action receives gati with nipāta and the declined homonym fails.
-- reading: 1.4.67 | exactPuras | Kāśikā and Nyāsa distinguish the asi derivative from forms of the nominal pur | Lexical form and independently established avyaya status, action dependencies | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.66.htm
theorem exactPuras : RuleExact "1.4.67" (gati (invariant "puras") .obligatory) purasSpec := by
  refine ⟨?_, ⟨sample "puras", by decide⟩, ⟨{sample "puras" with morph := .inflected}, by decide⟩⟩
  intro q
  simp [mandatory, invariant_iff, purasSpec, and_assoc]

def astamSpec (q : Query) : Prop :=
  attached q ∧ q.item = .lexeme "astam" ∧ q.morph = .indeclinable ∧ marked q

-- coverage: 1.4.68 | exactAstam | Astam receives gati and nipāta in linked indeclinable use, excluding declined astam.
-- reading: 1.4.68 | exactAstam | Kāśikā and Nyāsa carry avyayam via ca, distinguishing the disappearance particle from the inflected participle | Lexeme with final m, independently established avyaya status and action dependencies | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.67.htm
theorem exactAstam : RuleExact "1.4.68" (gati (invariant "astam") .obligatory) astamSpec := by
  let a := {sample "astam" with action := ⟨4,.other "gam",true⟩}
  refine ⟨?_, ⟨a, by decide⟩, ⟨{a with morph := .inflected}, by decide⟩⟩
  intro q
  simp [mandatory, invariant_iff, astamSpec, and_assoc]

/-!
For accha the independent verb classes are open. We project the
given root onto B016's representatives for vad, motion and neither.
The last case deliberately uses vac, another speech root. The word
key accha in the avyaya analysis means 'toward', contrasted with a
declinable adjective. Likewise adas denotes the tyadādi demonstrative.
-/

def acchaVerb (a : Action) : B016.Verb :=
  if a.root = .vad then .vad else if a.motion then .gam else .vac

def accha (q : Query) : Bool :=
  lexical ["accha"] q &&
    B016.obligatoryBase (acchaVerb q.action) (.lexical .accha q.morph .ordinary)

def acchaSpec (q : Query) : Prop :=
  attached q ∧ q.item = .lexeme "accha" ∧ q.morph = .indeclinable ∧
    (q.action.motion = true ∨ q.action.root = .vad) ∧ marked q

-- coverage: 1.4.69 | exactAccha | Indeclinable accha gets gati and nipāta with any linked motion predicate or the specific root vad.
-- reading: 1.4.69 | exactAccha | Kāśikā reads accha as directional and retains avyayam, with vad distinct from the class of speech verbs | Lexical and morphological identity, root identity separate from motion sense, action links | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.68.htm
theorem exactAccha : RuleExact "1.4.69" (gati accha .obligatory) acchaSpec := by
  let q := sample "accha"
  refine ⟨?_, ⟨{q with action := ⟨4,.vad,false⟩}, by decide⟩,
    ⟨{q with action := ⟨4,.other "vac",false⟩}, by decide⟩⟩
  intro x
  rw [mandatory]
  by_cases h : x.action.root = .vad <;> cases m : x.action.motion <;>
    simp [accha, acchaVerb, h, m, B016.obligatoryBase, B016.motionVerbs,
      lexical_iff, acchaSpec, and_assoc]

def adasSpec (q : Query) : Prop :=
  attached q ∧ q.item = .lexeme "adas" ∧ q.meaning ≠ .addressingAnother ∧ marked q

-- coverage: 1.4.70 | exactAdas | Linked adas gets gati with nipāta outside an utterance conveying the matter to another.
-- reading: 1.4.70 | exactAdas | Kāśikā adas of tyadādi with upadeśa understood as communication to another, including private reflection on the positive side | Demonstrative identity, audience-directed use and action dependencies, without inherited avyayam | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.69.htm
theorem exactAdas : RuleExact "1.4.70" (gati (outsideSense ["adas"] .addressingAnother) .obligatory) adasSpec := by
  refine ⟨?_, ⟨{sample "adas" with morph := .inflected}, by decide⟩,
    ⟨{sample "adas" .addressingAnother with morph := .inflected}, by decide⟩⟩
  intro q
  simp [mandatory, outsideSense_iff, adasSpec, and_assoc]

/-!
The two tiras steps are sequential. The first establishes the default
even in the environment where it will be relaxed. The second licenses
either decision on that prior domain specifically with kṛñ. The query
never supplies the prior decision. The effective selector below replaces
the default there, preserving the concealment condition in both paths.
-/

def tirasBase := gati (atSense ["tiras"] .concealment) .obligatory

def tirasSpec (q : Query) : Prop :=
  attached q ∧ q.item = .lexeme "tiras" ∧ q.meaning = .concealment ∧ marked q

-- coverage: 1.4.71 | exactTiras | Before the next rule, linked tiras in the sense of concealment receives gati with nipāta for every root.
-- reading: 1.4.71 | exactTiras | Kāśikā antardhi as interposition obscuring something, contrasted with being to one side, before 72 | Lexical identity, concealment versus other readings and action links | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.70.htm
theorem exactTiras : RuleExact "1.4.71" tirasBase tirasSpec := by
  refine ⟨?_, ⟨{sample "tiras" .concealment with action := ⟨4,.bhu,false⟩}, by decide⟩,
    ⟨sample "tiras", by decide⟩⟩
  intro q
  simp [tirasBase, mandatory, atSense_iff, tirasSpec, and_assoc]

def tirasKr (q : Query) : Bool :=
  if q.action.root = .krn then
    if tirasBase {q with result := [.nipata,.gati]} then
      (outputs .optional).contains q.result
    else false
  else false

def tirasKrSpec (q : Query) : Prop :=
  attached q ∧ q.item = .lexeme "tiras" ∧ q.meaning = .concealment ∧
    q.action.root = .krn ∧ alternatives q

-- coverage: 1.4.72 | exactTirasKr | Precisely in the kṛñ part of 71's domain, gati with nipāta and withholding the step are both licensed.
-- reading: 1.4.72 | exactTirasKr | Kāśikā prāptavibhāṣā on tiras retaining antardhau, no optional event elsewhere | The default eligibility is recomputed from the lexeme, reading, action identity and root | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.71.htm
theorem exactTirasKr : RuleExact "1.4.72" tirasKr tirasKrSpec := by
  let t := sample "tiras" .concealment
  refine ⟨?_, ⟨{t with result := []}, by decide⟩,
    ⟨{t with action := ⟨4,.bhu,false⟩, result := []}, by decide⟩⟩
  intro q
  by_cases hr : q.action.root = .krn
  · simp [tirasKr, exactTiras.iff_spec, tirasSpec, tirasKrSpec, attached, outputs, alternatives, marked,
      hr, and_assoc]
  · simp [tirasKr, hr, tirasKrSpec]

def resolvedTiras (q : Query) :=
  if q.action.root = .krn then tirasKr q else tirasBase q

theorem tiras_effect (q : Query) :
    resolvedTiras q = true ↔ attached q ∧ q.item = .lexeme "tiras" ∧
      q.meaning = .concealment ∧ (marked q ∨ q.action.root = .krn ∧ q.result = []) := by
  by_cases hr : q.action.root = .krn <;>
    simp [resolvedTiras, hr, exactTirasKr.iff_spec, tirasKrSpec, alternatives,
      exactTiras.iff_spec, tirasSpec]

/-!
## Optionality with kṛñ, then the return to obligatory gati

Here the string keys preserve the forms specified in the text.
In particular nivacane is the expression for restraint of speech.
The associated locative-like endings are part of the keys, not
pending sup deletion. The inverse specifications below are on the
original strings. The algorithms dispatch into the typed optional or
obligatory branch of B016 only after matching a complete lexical key.
We do not route 1.4.74 through B016's sample of sākṣātprabhṛti.
-/

abbrev Entries := List (String × B016.Word)

def bSense : Meaning → B016.Sense
  | .strengthenWeak => .strengthening
  | .contact => .placement
  | .marriage => .marriage
  | .favourable .binding => .favour true
  | .favourable .other => .favour false
  | .analogy => .comparison
  | _ => .ordinary

def enabled (f : Force) (q : Query) (w : B016.Word) : Bool :=
  let x := B016.Expression.lexical w q.morph (bSense q.meaning)
  match f with
  | .optional => B016.optionalWithKr x
  | .obligatory => B016.obligatoryBase .kr x

def krTest (entries : Entries) (f : Force) (q : Query) : Bool :=
  if q.action.root = .krn then
    entries.any fun p => q.item == .lexeme p.1 && enabled f q p.2
  else false

def krRule (entries : Entries) (f : Force) := gati (krTest entries f) f

private theorem krTest_iff (entries : Entries) (f : Force) (q : Query) :
    krTest entries f q = true ↔
      q.action.root = .krn ∧ ∃ p ∈ entries, q.item = .lexeme p.1 ∧ enabled f q p.2 = true := by
  by_cases h : q.action.root = .krn <;> simp [krTest, h, List.any_eq_true]

def strengthWords : Entries := [("upāje",.upaje),("anvāje",.anvaje)]

def strengthSpec (q : Query) : Prop :=
  attached q ∧ q.action.root = .krn ∧
    (q.item = .lexeme "upāje" ∨ q.item = .lexeme "anvāje") ∧
    q.morph = .indeclinable ∧ q.meaning = .strengthenWeak ∧ alternatives q

private theorem strengthening (q : Query) :
    enabled .optional q .upaje = true ↔
      q.morph = .indeclinable ∧ q.meaning = .strengthenWeak := by
  have c : bSense q.meaning = .strengthening ↔ q.meaning = .strengthenWeak := by
    cases q.meaning with
    | favourable x => cases x <;> decide
    | _ => decide
  cases h : q.morph <;> simp [enabled, B016.optionalWithKr, h, c]

-- coverage: 1.4.73 | exactStrength | Upāje and anvāje as particles of strengthening the weak offer both gati and withholding with kṛñ.
-- reading: 1.4.73 | exactStrength | Kāśikā takes these forms as case-like particles, carrying both vibhāṣā and kṛñ | Lexical form, indeclinability, strength-giving interpretation and action analysis | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.72.htm
theorem exactStrength : RuleExact "1.4.73" (krRule strengthWords .optional) strengthSpec := by
  refine ⟨?_, ⟨{sample "upāje" .strengthenWeak with result := []}, by decide⟩,
    ⟨{sample "anvāje" .strengthenWeak with morph := .inflected}, by decide⟩⟩
  intro q
  have h : enabled .optional q .anvaje = enabled .optional q .upaje := by
    cases m : q.morph <;> simp [enabled, B016.optionalWithKr, m]
  simp [krRule, optional, krTest_iff, strengthWords, h, strengthening, strengthSpec,
    ← or_and_right, and_assoc]

def innerWords : Entries := [("urasi",.urasi),("manasi",.manasi)]
def placeWords : Entries := [("madhye",.madhye),("pade",.pade),("nivacane",.nivacane)]

def innerSpec (q : Query) : Prop :=
  attached q ∧ q.action.root = .krn ∧
    (q.item = .lexeme "urasi" ∨ q.item = .lexeme "manasi") ∧
    q.meaning ≠ .contact ∧ alternatives q

def placeSpec (q : Query) : Prop :=
  attached q ∧ q.action.root = .krn ∧
    (q.item = .lexeme "madhye" ∨ q.item = .lexeme "pade" ∨ q.item = .lexeme "nivacane") ∧
    q.meaning ≠ .contact ∧ alternatives q

private theorem contact_iff (m : Meaning) : bSense m = .placement ↔ m = .contact := by
  cases m with
  | favourable c => cases c <;> decide
  | _ => decide

-- coverage: 1.4.75 | exactInner | Urasi and manasi licensed with linked kṛñ allow either choice outside literal physical application.
-- reading: 1.4.75 | exactInner | Kāśikā interprets atyādhāna as contact and inherits both vibhāṣā and kṛñ | Keys preserving the specified forms, placement interpretation, action dependencies and root | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.74.htm
theorem exactInner : RuleExact "1.4.75" (krRule innerWords .optional) innerSpec := by
  refine ⟨?_, ⟨sample "manasi", by decide⟩, ⟨sample "urasi" .contact, by decide⟩⟩
  intro q
  simp [krRule, optional, krTest_iff, innerWords, enabled, B016.optionalWithKr,
    contact_iff, innerSpec, ← or_and_right, and_assoc]

-- coverage: 1.4.76 | exactPlacement | Madhye, pade and nivacane share optional gati with linked kṛñ and the physical-contact exclusion.
-- reading: 1.4.76 | exactPlacement | Kāśikā takes ca to continue anatyādhāne and nivacane as restraint of speech | Specified lexical readings and forms, contact interpretation, action dependencies and root | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.75.htm
theorem exactPlacement : RuleExact "1.4.76" (krRule placeWords .optional) placeSpec := by
  refine ⟨?_, ⟨{sample "nivacane" with result := []}, by decide⟩,
    ⟨sample "pade" .contact, by decide⟩⟩
  intro q
  simp [krRule, optional, krTest_iff, placeWords, enabled, B016.optionalWithKr,
    contact_iff, placeSpec, ← or_and_right, and_assoc]

def hands : Entries := [("haste",.haste),("pāṇau",.panau)]
def bindingWords : Entries := [("prādhvam",.pradhvam)]
def analogies : Entries := [("jīvikā",.jivika),("upaniṣad",.upanisad)]

def marriageSpec (q : Query) : Prop :=
  attached q ∧ q.action.root = .krn ∧
    (q.item = .lexeme "haste" ∨ q.item = .lexeme "pāṇau") ∧
    q.meaning = .marriage ∧ marked q

def bindingSpec (q : Query) : Prop :=
  attached q ∧ q.action.root = .krn ∧ q.item = .lexeme "prādhvam" ∧
    q.morph = .indeclinable ∧ q.meaning = .favourable .binding ∧ marked q

def analogySpec (q : Query) : Prop :=
  attached q ∧ q.action.root = .krn ∧
    (q.item = .lexeme "jīvikā" ∨ q.item = .lexeme "upaniṣad") ∧
    q.meaning = .analogy ∧ marked q

private theorem final_senses (m : Meaning) :
    (bSense m = .marriage ↔ m = .marriage) ∧
    (bSense m = .favour true ↔ m = .favourable .binding) ∧
    (bSense m = .comparison ↔ m = .analogy) := by
  cases m with
  | favourable c => cases c <;> decide
  | _ => decide

-- coverage: 1.4.77 | exactMarriage | Haste and pāṇau in the marriage sense require gati with nipāta when related to kṛñ, without the earlier alternative.
-- reading: 1.4.77 | exactMarriage | Kāśikā takes upayamana as the act of marrying and nityam as ending optionality while kṛñ continues | Specified word forms, marriage reading and action dependencies including root identity | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.76.htm
theorem exactMarriage : RuleExact "1.4.77" (krRule hands .obligatory) marriageSpec := by
  refine ⟨?_, ⟨sample "haste" .marriage, by decide⟩,
    ⟨{sample "pāṇau" .marriage with result := []}, by decide⟩⟩
  intro q
  simp [krRule, mandatory, krTest_iff, hands, enabled, B016.obligatoryBase,
    (final_senses q.meaning).1, marriageSpec, ← or_and_right, and_assoc]

/-- We take the Kāśikā's indeclinable prādhvam in ānukūlya. The
Nyāsa's discussion of a derived compound meaning 'facing the road'
is a distinct extension. The cause belongs to the favourable
arrangement, so unrelated binding in the sentence does not count. -/
def bindingRule := krRule bindingWords .obligatory

-- coverage: 1.4.78 | exactBinding | Indeclinable prādhvam in the sense of a favourable arrangement caused by binding requires gati with linked kṛñ.
-- reading: 1.4.78 | exactBinding | Kāśikā on the indeclinable in ānukūlya with binding as its cause, without the Nyāsa's further compound extension | Lexical and morphological analysis, cause of the favourable arrangement, linked action and root | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.77.htm
theorem exactBinding : RuleExact "1.4.78" bindingRule bindingSpec := by
  refine ⟨?_, ⟨sample "prādhvam" (.favourable .binding), by decide⟩,
    ⟨sample "prādhvam" (.favourable .other), by decide⟩⟩
  intro q
  cases hm : q.morph <;>
    simp [bindingRule, krRule, mandatory, krTest_iff, bindingWords, enabled,
      B016.obligatoryBase, hm, (final_senses q.meaning).2.1, bindingSpec, and_assoc]

-- coverage: 1.4.79 | exactAnalogy | Jīvikā and upaniṣad as standards of comparison require gati and nipāta with linked kṛñ.
-- reading: 1.4.79 | exactAnalogy | Kāśikā with the Nyāsa's comparison reading, retaining kṛñ and obligatory designation, excluding the literal objects | Lexical identity, role as the standard of comparison and linked root | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.78.htm
theorem exactAnalogy : RuleExact "1.4.79" (krRule analogies .obligatory) analogySpec := by
  refine ⟨?_, ⟨sample "upaniṣad" .analogy, by decide⟩,
    ⟨sample "jīvikā", by decide⟩⟩
  intro q
  simp [krRule, mandatory, krTest_iff, analogies, enabled, B016.obligatoryBase,
    (final_senses q.meaning).2.2, analogySpec, ← or_and_right, and_assoc]

end Panini.Certified.Particles
