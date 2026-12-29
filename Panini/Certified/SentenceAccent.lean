import Panini.RuleExact
import Panini.Batch.B183

/-!
# Accent of words in the sentence

Local readings from Vāmana's Kāśikā, Puṣpā text,
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/ .
The preceding word requirement of 8.1.17 ends before 8.1.69. The
conditions in 8.1.18 include the initial positions of both ṛc and śloka
quarters. As under 8.1.19, preceding words must belong to the same
sentence. A semantic relation to that **preceding** word is unnecessary.

A frame places a word between two unbounded lists of effective padas
in the same sentence. Both lists run outwards from that word. Earlier
vocatives have the visibility selected under 8.1.72–74. An upasarga is
itself a pada. Morphology, lexical identity, dependence, intended sense,
metrical boundaries and intrinsic vowel pitches are upstream facts.
A link identifies a syntactic relation to the target independently of
linear distance. Keys use unaccented IAST in the cited sense before
sandhi. They distinguish homonyms and include markers when necessary.

Each test asks whether the **named ground** licenses a particular
result at its own step. Silence on that ground is represented by an
empty list. General operations precede separately stated exceptions.
For instance 8.1.28 supplies a candidate before 8.1.29–66 modify it,
and the two-sided linking tests precede the Vedic restriction in
8.1.56. The rules need no assumption that the target has just one
syntactic relation. Competition between independent grounds is a
separate question. The outcomes of accent rules are whole contours,
before phonetic sandhi, pluta and recitation rules. Two derivations
may give the same contour on an already low input.
-/

namespace Panini.Certified.SentenceAccent

open Batch.B183 (Tone Contour Treatment nighata realize)

inductive Opening where
  | internal | rc | sloka
  deriving DecidableEq

inductive Kind where
  | tin | sup | nipata | upasarga | other
  deriving DecidableEq

inductive Case where
  | nominative | accusative | instrumental | dative | ablative | genitive | locative
  deriving DecidableEq

inductive Number where
  | singular | dual | plural
  deriving DecidableEq

inductive Link where
  | direct | mediated | none
  deriving DecidableEq

inductive Lakara where
  | lut | lrt | lot | other
  deriving DecidableEq

inductive Person where
  | speaker | addressee | third
  deriving DecidableEq

inductive Sense where
  | censure | frequency | renewal | question | favorable | praise
  | haste | seekPermission | actionQuestion | participantQuestion
  | ridicule | transgression | allocation | contrast | emphasis
  | perception | cognition | other
  deriving DecidableEq

/-- Participants directly expressed by a verbal ending. The list can
have several members in a dual or plural. -/
inductive Participant where
  | agent (who : Nat) | object (what : Nat)
  deriving DecidableEq

inductive KimSource where
  | inflectedKim | datara | datama | other
  deriving DecidableEq

inductive Distance where
  | near | intermediate | far
  deriving DecidableEq

structure Word where
  key : String
  kind : Kind := .other
  link : Link := .none
  sense : Sense := .other
  vocative : Bool := false
  vibhakti : Case := .nominative
  number : Number := .singular
  audible : Bool := true
  lakara : Lakara := .other
  person : Person := .third
  preverbs : List String := []
  negated : Bool := false
  expressed : List Participant := []
  motion : Bool := false
  kimSource : KimSource := .other
  yadMember : Bool := false
  gati : Bool := false
  deriving DecidableEq

structure Frame where
  head : Word
  left : List Word := []
  right : List Word := []
  opening : Opening := .internal
  vedic : Bool := false
  anaphoric : Bool := false
  omitted : List Word := []
  earlierVerbs : List Nat := []
  laterVerbs : List Nat := []
  distance : Distance := .near

/-- A proposed accent of the head alone. -/
structure Query where
  f : Frame
  input : Contour
  result : Contour

def run (test : Frame → Bool) (mode : Treatment) (q : Query) :=
  (if test q.f then realize mode q.input else []).contains q.result

def Low (q : Query) : Prop :=
  q.result.length = q.input.length ∧ ∀ t ∈ q.result, t = .anudatta

def Keeps (q : Query) : Prop := q.result = q.input

def Choice (q : Query) : Prop := Keeps q ∨ Low q

def Effect (q : Query) : Treatment → Prop
  | .lower => Low q
  | .retain => Keeps q
  | .either => Choice q

private theorem run_iff (test : Frame → Bool) (mode : Treatment) (q : Query) :
    run test mode q = true ↔ test q.f = true ∧ Effect q mode := by
  unfold run
  rw [List.contains_iff_mem]
  cases h : test q.f <;> cases mode <;>
    simp [Effect, Choice, Low, Keeps, realize, nighata, List.eq_replicate_iff]

/-- Eligibility for the postpositive rules in 8.1.17–68. -/
def interior (f : Frame) := !f.left.isEmpty && f.opening == .internal

def Interior (f : Frame) : Prop :=
  f.opening = .internal ∧ ∃ p ps, f.left = p :: ps

private theorem interior_iff (f : Frame) : interior f = true ↔ Interior f := by
  unfold interior Interior
  cases f.left <;> simp

def address (f : Frame) := interior f && f.head.vocative

def Vocative (q : Query) : Prop := Interior q.f ∧ q.f.head.vocative ∧ Low q

private def sample (f : Frame) (keep : Bool) : Query :=
  ⟨f,[.udatta,.anudatta],if keep then [.udatta,.anudatta] else [.anudatta,.anudatta]⟩

private def tin (w : String) (l : Lakara := .other) : Word :=
  {key := w, kind := .tin, lakara := l}

private def noun (w : String) : Word := {key := w, kind := .sup}

private def call : Frame :=
  {head := {noun "devadatta" with vocative := true}, left := [tin "pacasi"]}

-- coverage: 8.1.19 | exactCall | Lower the entire noninitial vocative after an effective word.
-- reading: 8.1.19 | exactCall | Kāśikā including samānavākya and both pāda exclusions under 8.1.18. | Same-sentence context after vocative visibility, metrical position, address designation and pitches. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactCall : RuleExact "8.1.19" (run address .lower) Vocative := by
  constructor
  · intro q
    simp only [run_iff, address, Bool.and_eq_true, interior_iff, Effect, Vocative, and_assoc]
  · exact ⟨sample call false, by decide⟩
  · exact ⟨sample {call with opening := .rc} false, by decide⟩

/-- Scope of an actual proposal for tiṅ lowering. -/
def candidate (f : Frame) :=
  f.head.kind == .tin && f.opening == .internal && f.left.head?.any fun p => p.kind != .tin

def Candidate (f : Frame) : Prop :=
  f.opening = .internal ∧ f.head.kind = .tin ∧
    ∃ p ps, f.left = p :: ps ∧ p.kind ≠ .tin

private theorem candidate_iff (f : Frame) : candidate f = true ↔ Candidate f := by
  unfold candidate Candidate
  cases f.left <;> simp [and_assoc,and_left_comm,and_comm]

private def cook : Frame := {head := tin "pacati", left := [noun "devadatta"]}

def DefaultAccent (q : Query) := Candidate q.f ∧ Low q

-- coverage: 8.1.28 | exactFinite | Lower an entire finite form after a nonfinite pada in the same sentence outside a pāda opening.
-- reading: 8.1.28 | exactFinite | Kāśikā default nighāta before the separate prohibitions. | Effective preceding padas, metrical position, tiṅ status of both words and intrinsic pitches. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactFinite : RuleExact "8.1.28" (run candidate .lower) DefaultAccent := by
  constructor
  · intro q
    simp only [run_iff, candidate_iff, DefaultAccent, Effect]
  · exact ⟨sample cook false, by decide⟩
  · exact ⟨sample {cook with left := [tin "bhavati"]} false, by decide⟩

def onTin (test : Frame → Bool) (mode : Treatment) :=
  run (fun f => candidate f && test f) mode

private theorem tin_iff (test : Frame → Bool) (mode : Treatment) (q : Query) :
    onTin test mode q = true ↔ Candidate q.f ∧ test q.f ∧ Effect q mode := by
  rw [onTin,run_iff]
  simp only [Bool.and_eq_true,candidate_iff,and_assoc]

def periphrastic (f : Frame) := f.head.lakara == .lut

def Future (q : Query) := Candidate q.f ∧ q.f.head.lakara = .lut ∧ Keeps q

-- coverage: 8.1.29 | exactFuture | Preserve the intrinsic contour of a luṭ form against default tiṅ lowering.
-- reading: 8.1.29 | exactFuture | Kāśikā prohibits the 8.1.28 operation on the periphrastic future. | Same-sentence word classes, opening, lakāra underlying the form and pitches. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactFuture : RuleExact "8.1.29" (onTin periphrastic .retain) Future := by
  constructor
  · intro q
    simp only [tin_iff,periphrastic,beq_iff_eq,Future,Effect]
  · exact ⟨sample {cook with head := tin "kartā" .lut} true, by decide⟩
  · exact ⟨sample {cook with head := tin "kariṣyati" .lrt} true, by decide⟩

/-- The input spelling is the whole inflected expression. A short
substitute has one vowel, even in nau. Vas and nas are before sandhi.
The audible ending condition follows the Kāśikā on stha in 8.1.20. -/
structure Pronoun where
  f : Frame
  full : String × Contour
  result : String × Contour

def persons := ["yuṣmad","asmad"]
def indirectCases := [Case.genitive, .dative]
def threeCases := indirectCases ++ [.accusative]

def slot (f : Frame) :=
  interior f && f.head.kind == .sup && f.head.audible && persons.contains f.head.key

def Slot (f : Frame) : Prop :=
  Interior f ∧ f.head.kind = .sup ∧ f.head.audible ∧
    (f.head.key = "yuṣmad" ∨ f.head.key = "asmad")

def proper (f : Frame) := slot f && threeCases.contains f.head.vibhakti

def Proper (f : Frame) : Prop :=
  Slot f ∧ (f.head.vibhakti = .genitive ∨ f.head.vibhakti = .dative ∨
    f.head.vibhakti = .accusative)

private theorem slot_iff (f : Frame) : slot f ↔ Slot f := by
  simp [slot, Slot, interior_iff, persons, and_assoc]

private theorem proper_iff (f : Frame) : proper f ↔ Proper f := by
  simp [proper, Proper, slot_iff, threeCases, indirectCases]

def enclitic (f : Frame) (you us : String) : String × Contour :=
  (if f.head.key == "yuṣmad" then you else us, [.anudatta])

def replace (n : Number) (cs : List Case) (you us : String) (q : Pronoun) :=
  slot q.f && q.f.head.number == n && cs.contains q.f.head.vibhakti &&
    q.result == enclitic q.f you us

def Substituted (q : Pronoun) (you us : String) : Prop :=
  (q.f.head.key = "yuṣmad" ∧ q.result = (you,[.anudatta])) ∨
  (q.f.head.key = "asmad" ∧ q.result = (us,[.anudatta]))

private theorem pair_iff (q : Pronoun) (you us : String) (h : Slot q.f) :
    q.result = enclitic q.f you us ↔ Substituted q you us := by
  rcases h.2.2.2 with a|a <;>
    simp [enclitic, Substituted, a, show "yuṣmad" ≠ "asmad" by decide,
      show "asmad" ≠ "yuṣmad" by decide]

private theorem replace_iff (n : Number) (cs : List Case) (y a : String) (q : Pronoun) :
    replace n cs y a q ↔ Slot q.f ∧ q.f.head.number = n ∧
      q.f.head.vibhakti ∈ cs ∧ Substituted q y a := by
  simp only [replace, Bool.and_eq_true, slot_iff, beq_iff_eq, List.contains_iff_mem, and_assoc]
  exact and_congr_right fun h => and_congr_right' (and_congr_right' (pair_iff q y a h))

private def pFrame (s : String) (c : Case) (n : Number) : Frame :=
  {head := {noun s with vibhakti := c, number := n}, left := [noun "grāma"]}

private def dual : Pronoun :=
  ⟨pFrame "yuṣmad" .genitive .dual, ("yuvayoḥ",[.anudatta,.udatta,.anudatta]),
    ("vām",[.anudatta])⟩

def Two (q : Pronoun) : Prop :=
  Slot q.f ∧ q.f.head.number = .dual ∧
    (q.f.head.vibhakti = .genitive ∨ q.f.head.vibhakti = .dative ∨
      q.f.head.vibhakti = .accusative) ∧ Substituted q "vām" "nau"

-- coverage: 8.1.20 | exactDual | Replace a whole eligible dual yuṣmad or asmad by low vām or nau in the three cases.
-- reading: 8.1.20 | exactDual | Kāśikā including the audible sup requirement and dual by exclusion of 8.1.21–23, before 8.1.24–26. | Lexical identity, number, actual case ending, effective position in the sentence and verse. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactDual : RuleExact "8.1.20" (replace .dual threeCases "vām" "nau") Two := by
  constructor
  · intro q
    simp [replace_iff, Two, threeCases, indirectCases]
  · exact ⟨dual, by decide⟩
  · exact ⟨{dual with result := ("nau",[.anudatta])}, by decide⟩

def Many (q : Pronoun) : Prop :=
  Slot q.f ∧ q.f.head.number = .plural ∧
    (q.f.head.vibhakti = .genitive ∨ q.f.head.vibhakti = .dative ∨
      q.f.head.vibhakti = .accusative) ∧ Substituted q "vas" "nas"

private def plural : Pronoun :=
  ⟨pFrame "asmad" .accusative .plural, ("asmān",[.anudatta,.udatta]), ("nas",[.anudatta])⟩

-- coverage: 8.1.21 | exactPlural | Replace the entire plural form by low vas or nas with genitive, dative or accusative sup.
-- reading: 8.1.21 | exactPlural | Kāśikā continuing the cases, order and audible ending in 8.1.20 before subsequent restrictions. | Lexical identity, number, case, ending realization, sentence and verse position. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactPlural : RuleExact "8.1.21" (replace .plural threeCases "vas" "nas") Many := by
  constructor
  · intro q
    simp [replace_iff, Many, threeCases, indirectCases]
  · exact ⟨plural, by decide⟩
  · exact ⟨{plural with result := ("nas",[.udatta])}, by decide⟩

def Singular (q : Pronoun) : Prop :=
  Slot q.f ∧ q.f.head.number = .singular ∧
    (q.f.head.vibhakti = .genitive ∨ q.f.head.vibhakti = .dative) ∧ Substituted q "te" "me"

private def singular : Pronoun :=
  ⟨pFrame "yuṣmad" .genitive .singular, ("tava",[.anudatta,.udatta]), ("te",[.anudatta])⟩

-- coverage: 8.1.22 | exactSingular | Give low te and me for the singular genitive and dative of the two pronouns.
-- reading: 8.1.22 | exactSingular | Kāśikā with the accusative reserved to 8.1.23, before 8.1.24–26. | Lexical identity, number, case, ending realization and sentence and verse position. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactSingular : RuleExact "8.1.22" (replace .singular indirectCases "te" "me") Singular := by
  constructor
  · intro q
    simp [replace_iff, Singular, indirectCases]
  · exact ⟨singular, by decide⟩
  · exact ⟨{singular with f := pFrame "yuṣmad" .accusative .singular}, by decide⟩

def ObjectForm (q : Pronoun) : Prop :=
  Slot q.f ∧ q.f.head.number = .singular ∧ q.f.head.vibhakti = .accusative ∧
    Substituted q "tvā" "mā"

private def objectForm : Pronoun :=
  ⟨pFrame "asmad" .accusative .singular, ("mām",[.udatta]), ("mā",[.anudatta])⟩

-- coverage: 8.1.23 | exactAccusative | Substitute low tvā and mā for the entire accusative singular of yuṣmad and asmad.
-- reading: 8.1.23 | exactAccusative | Kāśikā retaining singular and the two pronoun identities before the separate prohibitions. | Lexical identity, number, case, ending realization and sentence and verse position. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactAccusative : RuleExact "8.1.23" (replace .singular [.accusative] "tvā" "mā") ObjectForm := by
  constructor
  · intro q
    simp [replace_iff, ObjectForm]
  · exact ⟨objectForm, by decide⟩
  · exact ⟨{objectForm with result := ("me",[.anudatta])}, by decide⟩

/-- Every occurrence in the context is considered. The link is to
the word in focus, so a ca modifying a different word cannot by itself
block the short form. A mediated link represents yukta-yukta. -/
def surrounding (f : Frame) := f.left ++ f.right

def Nearby (f : Frame) (test : Word → Prop) : Prop :=
  ∃ w, (w ∈ f.left ∨ w ∈ f.right) ∧ test w

def caGroup := ["ca","vā","ha","aha","eva"]

def sideParticle (w : Word) := w.kind == .nipata && caGroup.contains w.key

def SideParticle (w : Word) : Prop :=
  w.kind = .nipata ∧ (w.key = "ca" ∨ w.key = "vā" ∨ w.key = "ha" ∨
    w.key = "aha" ∨ w.key = "eva")

private theorem side_iff (w : Word) : sideParticle w ↔ SideParticle w := by
  simp [sideParticle, SideParticle, caGroup]

def joined (f : Frame) :=
  (surrounding f).any fun w => w.link == .direct && sideParticle w

def Joined (f : Frame) := Nearby f fun w => w.link = .direct ∧ SideParticle w

private theorem joined_iff (f : Frame) : joined f ↔ Joined f := by
  simp only [joined, Joined, Nearby, List.any_eq_true, surrounding, List.mem_append,
    Bool.and_eq_true, beq_iff_eq, side_iff]

def knows (f : Frame) :=
  (surrounding f).any fun w => w.sense == .cognition && w.link != .none

def Knows (f : Frame) :=
  Nearby f fun w => w.sense = .cognition ∧ (w.link = .direct ∨ w.link = .mediated)

private theorem knows_iff (f : Frame) : knows f ↔ Knows f := by
  have fact (l : Link) : l ≠ .none ↔ l = .direct ∨ l = .mediated := by cases l <;> decide
  simp only [knows, Knows, Nearby, List.any_eq_true, surrounding, List.mem_append,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne, fact]

def keepFull (condition : Frame → Bool) (q : Pronoun) :=
  proper q.f && condition q.f && q.result == q.full

private theorem keepFull_iff (condition : Frame → Bool) (q : Pronoun) :
    keepFull condition q ↔ Proper q.f ∧ condition q.f ∧ q.result = q.full := by
  simp [keepFull, proper_iff, and_assoc]

private def particle (w : String) (s : Sense := .other) : Word :=
  {key := w, kind := .nipata, sense := s, link := .direct}

private def blocked (w : Word) : Pronoun :=
  {singular with f := {singular.f with right := [w]}, result := singular.full}

def ParticleBlock (q : Pronoun) := Proper q.f ∧ Joined q.f ∧ q.result = q.full

-- coverage: 8.1.24 | exactParticleBlock | Keep the full form when the pronoun is directly linked to ca, vā, ha, aha or eva.
-- reading: 8.1.24 | exactParticleBlock | Kāśikā excludes a mediated link. The prohibition applies across all eight pronoun substitutes. | Both word positions, direct versus mediated linkage, overt case, full form and pitches. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactParticleBlock : RuleExact "8.1.24" (keepFull joined) ParticleBlock := by
  constructor
  · intro q
    simp only [keepFull_iff, joined_iff, ParticleBlock]
  · exact ⟨blocked (particle "ca"), by decide⟩
  · exact ⟨blocked {particle "ca" with link := .mediated}, by decide⟩

/-- Cognition means a paśyartha used for nonvisual knowing. Optical
perception and predicates outside the paśyartha class are separate. -/
def KnowledgeBlock (q : Pronoun) := Proper q.f ∧ Knows q.f ∧ q.result = q.full

-- coverage: 8.1.25 | exactKnowledge | Retain the full form even with a mediated link to a paśyartha of nonvisual cognition.
-- reading: 8.1.25 | exactKnowledge | Kāśikā distinguishes cognition from eyesight and admits yukta-yukta as well as direct linkage. | Lexical sense of the connected predicate, link type, full form, case and effective position. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactKnowledge : RuleExact "8.1.25" (keepFull knows) KnowledgeBlock := by
  constructor
  · intro q
    simp only [keepFull_iff, knows_iff, KnowledgeBlock]
  · exact ⟨blocked {key := "samīkṣya", link := .mediated, sense := .cognition}, by decide⟩
  · exact ⟨blocked {key := "paśyati", link := .direct, sense := .perception}, by decide⟩

/-- Follow the first supplement under 8.1.26. On this reading the
extra option is unavailable in anaphoric repetition. The alternative
proposal making all nonanaphoric uses optional is separate. -/
def afterNom (f : Frame) : Bool :=
  match f.left with
  | w :: _ :: _ => w.kind == .sup && w.vibhakti == .nominative
  | _ => false

def AfterNom (f : Frame) :=
  ∃ w x xs, f.left = w :: x :: xs ∧ w.kind = .sup ∧ w.vibhakti = .nominative

private theorem afterNom_iff (f : Frame) : afterNom f ↔ AfterNom f := by
  unfold afterNom AfterNom
  match f.left with
  | [] | [_] | _ :: _ :: _ => simp

def anyShort (q : Pronoun) :=
  replace .dual threeCases "vām" "nau" q || replace .plural threeCases "vas" "nas" q ||
  replace .singular indirectCases "te" "me" q ||
  replace .singular [.accusative] "tvā" "mā" q

def optionalFull (q : Pronoun) :=
  proper q.f && afterNom q.f && !q.f.anaphoric && !joined q.f && !knows q.f &&
    (q.result == q.full || anyShort q)

def MayKeep (q : Pronoun) :=
  Proper q.f ∧ AfterNom q.f ∧ q.f.anaphoric = false ∧ ¬ Joined q.f ∧ ¬ Knows q.f ∧
    (q.result = q.full ∨ Two q ∨ Many q ∨ Singular q ∨ ObjectForm q)

private def later : Pronoun :=
  {singular with f := {singular.f with left := [noun "kambala",
    {noun "grāma" with vibhakti := .locative}]}, result := singular.full}

-- coverage: 8.1.26 | exactAfterNom | Allow the full form alongside the applicable short substitute after a noninitial nominative.
-- reading: 8.1.26 | exactAfterNom | Kāśikā with the first ananvādeśa supplement and the prior prohibitions in force. | The two preceding effective words, anaphoric use, full form, overt case and syntactic links. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactAfterNom : RuleExact "8.1.26" optionalFull MayKeep := by
  constructor
  · intro q
    have nj : (!joined q.f) = true ↔ ¬ Joined q.f := by
      rw [← joined_iff]
      cases joined q.f <;> decide
    have nk : (!knows q.f) = true ↔ ¬ Knows q.f := by
      rw [← knows_iff]
      cases knows q.f <;> decide
    simp only [optionalFull, MayKeep, Bool.and_eq_true, Bool.or_eq_true, nj, nk,
      proper_iff, afterNom_iff, beq_iff_eq, Bool.not_eq_true', anyShort,
      exactDual.iff_spec, exactPlural.iff_spec, exactSingular.iff_spec,
      exactAccusative.iff_spec, and_assoc, or_assoc]
  · exact ⟨later, by decide⟩
  · exact ⟨{later with f := {later.f with anaphoric := true}}, by decide⟩

theorem grantAndBlock :
    optionalFull {later with result := singular.result} = true ∧
    optionalFull {later with f := {later.f with right := [particle "ca"]}} = false ∧
    optionalFull {later with result := ("me",[.anudatta])} = false := by decide

/-- The semantic condition belongs to the gaṇa itself, so it can
also be reused where the gaṇa supplies a following context. -/
def regularGotra := ["gotra","bruva","pravacana","prahasana","prakathana","pratyayana",
  "pracakṣaṇa","prāya","vicakṣaṇa","avacakṣaṇa","svādhyāya","bhūyiṣṭha"]

def gotra (w : Word) :=
  (regularGotra.contains w.key || w.key == "nāma") &&
  (w.sense == .censure || w.sense == .frequency)

def Gotra (w : Word) :=
  (w.sense = .censure ∨ w.sense = .frequency) ∧
    (w.key ∈ regularGotra ∨ w.key = "nāma")

private theorem gotra_iff (w : Word) : gotra w ↔ Gotra w := by
  simp only [gotra, Gotra, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem, and_comm]

def afterTin (f : Frame) :=
  interior f && gotra f.head && f.left.head?.any fun w => w.kind == .tin

def AfterTin (f : Frame) :=
  f.opening = .internal ∧ Gotra f.head ∧ ∃ w ws, f.left = w :: ws ∧ w.kind = .tin

private theorem afterTin_iff (f : Frame) : afterTin f ↔ AfterTin f := by
  unfold afterTin AfterTin
  cases e : f.left <;> simp [interior, e, gotra_iff, and_assoc]

def nominal (q : Query) :=
  run afterTin (if q.f.head.key == "nāma" then .either else .lower) q

def Nominal (q : Query) :=
  AfterTin q.f ∧ (Low q ∨ (q.f.head.key = "nāma" ∧ Keeps q))

private def nameWord : Frame :=
  {head := {key := "nāma", sense := .censure}, left := [tin "pacati"]}

-- coverage: 8.1.27 | exactGotra | After tiṅ lower the gotrādi word of censure or frequency, optionally for nāma.
-- reading: 8.1.27 | exactGotra | Kāśikā Puṣpā list with the separate vā nāma gaṇasūtra. The sense condition belongs to membership. | Preceding effective form, gaṇa citation, contextual meaning and metrical position. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactGotra : RuleExact "8.1.27" nominal Nominal := by
  constructor
  · intro q
    unfold nominal
    rw [run_iff, afterTin_iff]
    by_cases h : q.f.head.key = "nāma" <;> simp [h, Nominal, Effect, Choice, or_comm]
  · exact ⟨sample nameWord true, by decide⟩
  · exact ⟨sample {nameWord with head := {noun "gotra" with sense := .censure}} true, by decide⟩

/-- Direct yoga includes a word separated by intervening padas.
In particular a link through another predicate is insufficient.
Tests for a position at one edge are made separately. -/
def linked (test : Word → Bool) (f : Frame) :=
  (surrounding f).any fun w => w.link == .direct && test w

def Linked (f : Frame) (test : Word → Prop) :=
  Nearby f fun w => w.link = .direct ∧ test w

private theorem linked_iff (f : Frame) (test : Word → Bool) :
    linked test f ↔ Linked f (fun w => test w = true) := by
  simp only [linked, surrounding, Linked, Nearby, List.any_eq_true, List.mem_append,
    Bool.and_eq_true, beq_iff_eq]

private def marked (w : Word) : Frame := {cook with left := [noun "devadatta",w]}

def nine (w : Word) := w.kind == .nipata &&
  ["yat","yadi","hanta","kuvit","net","cet","caṇ","kaccit","yatra"].contains w.key

def Nine (w : Word) := w.kind = .nipata ∧
  (w.key = "yat" ∨ w.key = "yadi" ∨ w.key = "hanta" ∨ w.key = "kuvit" ∨
   w.key = "net" ∨ w.key = "cet" ∨ w.key = "caṇ" ∨ w.key = "kaccit" ∨ w.key = "yatra")

def ParticleAccent (q : Query) := Candidate q.f ∧ Linked q.f Nine ∧ Keeps q

/-- The citation caṇ here marks conditional ca. An ordinary conjunction
has its own key ca, and a participial yat lacks nipāta status. -/
-- coverage: 8.1.30 | exactNine | Protect a finite word against nighāta with any of the nine directly linked particles.
-- reading: 8.1.30 | exactNine | Kāśikā with Nyāsa on direct yoga, conditional caṇ and links on either side, before 8.1.54 and 56. | Tiṅ candidate, effective context, lexical key, particle status, syntactic links and pitches. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactNine : RuleExact "8.1.30" (onTin (linked nine) .retain) ParticleAccent := by
  constructor
  · intro q
    simp only [tin_iff, linked_iff, ParticleAccent, Effect]
    simp [Linked, Nearby, nine, Nine]
  · exact ⟨sample (marked (particle "caṇ")) true, by decide⟩
  · exact ⟨sample (marked (particle "ca")) true, by decide⟩

theorem particleDistinctions :
    onTin (linked nine) .retain (sample (marked {particle "yat" with kind := .sup}) true) = false ∧
    onTin (linked nine) .retain (sample (marked {particle "yatra" with link := .mediated}) true)
      = false ∧
    onTin (linked nine) .retain (sample {cook with right := [particle "yatra"]} true) = true :=
  by decide

def withSense (key : String) (s : Sense) :=
  linked (fun w => w.key == key && w.sense == s)

def Expresses (f : Frame) (key : String) (s : Sense) :=
  Linked f fun w => w.key = key ∧ w.sense = s

private theorem sense_iff (f : Frame) (key : String) (s : Sense) :
    withSense key s f ↔ Expresses f key s := by
  simp only [withSense, linked_iff, Expresses, Bool.and_eq_true, beq_iff_eq]

/-- Renewal here is a negative resumption reproaching the person
who has disregarded an injunction. -/
def Retort (q : Query) := Candidate q.f ∧ Expresses q.f "naha" .renewal ∧ Keeps q

-- coverage: 8.1.31 | exactRetort | Preserve the contour with directly linked naha in a reproachful renewed injunction.
-- reading: 8.1.31 | exactRetort | Kāśikā pratyārambha after noncompliance. A plain negative is insufficient. | Default tiṅ context, lexical expression, its discourse use and link, pitches. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactRetort : RuleExact "8.1.31" (onTin (withSense "naha" .renewal) .retain) Retort := by
  constructor
  · intro q
    simp only [tin_iff,sense_iff,Retort,Effect]
  · exact ⟨sample (marked (particle "naha" .renewal)) true, by decide⟩
  · exact ⟨sample (marked (particle "naha")) true, by decide⟩

def asking (w : Word) :=
  w.key == "satyam" && [Sense.question,.actionQuestion,.participantQuestion].contains w.sense

def Asks (q : Query) :=
  Candidate q.f ∧ (Linked q.f fun w => w.key = "satyam" ∧
    (w.sense = .question ∨ w.sense = .actionQuestion ∨ w.sense = .participantQuestion)) ∧ Keeps q

-- coverage: 8.1.32 | exactQuestion | Protect the finite form in a question with linked satyam.
-- reading: 8.1.32 | exactQuestion | Kāśikā distinguishes questioning from asserting truth, without a restriction on what is being asked. | Default tiṅ context, direct link, sense of satyam and intrinsic accent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactQuestion : RuleExact "8.1.32" (onTin (linked asking) .retain) Asks := by
  constructor
  · intro q
    simp only [tin_iff, linked_iff, Asks, Effect]
    simp [Linked, Nearby, asking]
  · exact ⟨sample (marked (particle "satyam" .question)) true, by decide⟩
  · exact ⟨sample (marked (particle "satyam")) true, by decide⟩

/-- Aprātilomya is the favorable or compliant use as explicated by
Nyāsa, excluding an ironic injunction to do what is unwelcome. -/
def Assent (q : Query) :=
  Candidate q.f ∧ Expresses q.f "aṅga" .favorable ∧ Keeps q

-- coverage: 8.1.33 | exactAssent | Keep the finite accent under a favorable aṅga link.
-- reading: 8.1.33 | exactAssent | Kāśikā and Nyāsa on aprātilomya as doing what is desired. | Default tiṅ context, link to aṅga, intended attitude and pitches. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactAssent : RuleExact "8.1.33" (onTin (withSense "aṅga" .favorable) .retain) Assent := by
  constructor
  · intro q
    simp only [tin_iff, sense_iff, Assent, Effect]
  · exact ⟨sample (marked (particle "aṅga" .favorable)) true, by decide⟩
  · exact ⟨sample (marked (particle "aṅga" .ridicule)) true, by decide⟩

def WithHi (q : Query) :=
  Candidate q.f ∧ Expresses q.f "hi" .favorable ∧ Keeps q

-- coverage: 8.1.34 | exactHi | Carry aprātilomya over to a direct hi link and preserve the verb's contour.
-- reading: 8.1.34 | exactHi | Kāśikā and Nyāsa before the separate Vedic provision about several interdependent verbs. | Default tiṅ context, direct relation of hi to this verb, attitude and pitches. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactHi : RuleExact "8.1.34" (onTin (withSense "hi" .favorable) .retain) WithHi := by
  constructor
  · intro q
    simp only [tin_iff, sense_iff, WithHi, Effect]
  · exact ⟨sample (marked (particle "hi" .favorable)) true, by decide⟩
  · exact ⟨sample (marked (particle "hi" .ridicule)) true, by decide⟩

/-- Yāvat includes the measure term based on vatup according to Nyāsa
at 8.1.30. No restriction to the technical nipāta class is imposed. -/
def degree (w : Word) := ["yāvat","yathā"].contains w.key

def Degree (w : Word) : Prop := w.key = "yāvat" ∨ w.key = "yathā"

private theorem degree_iff (w : Word) : degree w ↔ Degree w := by simp [degree, Degree]

def Measure (q : Query) := Candidate q.f ∧ Linked q.f Degree ∧ Keeps q

-- coverage: 8.1.36 | exactMeasure | Protect a tiṅ form linked to yāvat or yathā on either side.
-- reading: 8.1.36 | exactMeasure | Kāśikā including subsequent position, before the praise exceptions. Nyāsa includes measure yāvat. | Default tiṅ frame, lexical identities, direct links and pitches. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactMeasure : RuleExact "8.1.36" (onTin (linked degree) .retain) Measure := by
  constructor
  · intro q
    simp only [tin_iff, linked_iff, Measure, Effect, degree_iff]
  · exact ⟨sample {cook with right := [particle "yathā"]} true, by decide⟩
  · exact ⟨sample (marked {particle "yāvat" with link := .none}) true, by decide⟩

/-- In a praising context the word of comparison can praise the action
or its participant. The double prohibition restores the lowering.
Anantara is read here with the verb immediately following the cue. -/
def praiseDegree (w : Word) := w.link == .direct && degree w && w.sense == .praise

def Praises (w : Word) := w.link = .direct ∧ Degree w ∧ w.sense = .praise

private theorem praise_iff (w : Word) : praiseDegree w ↔ Praises w := by
  simp only [praiseDegree, Praises, Bool.and_eq_true, beq_iff_eq, degree_iff, and_assoc]

def touching (f : Frame) := f.left.head?.any praiseDegree
def Contact (q : Query) :=
  Candidate q.f ∧ (∃ w ws, q.f.left = w :: ws ∧ Praises w) ∧ Low q

-- coverage: 8.1.37 | exactContact | Restore whole-word lowering immediately after praising yāvat or yathā.
-- reading: 8.1.37 | exactContact | Kāśikā double prohibition for an immediately following finite word in praise. | Default tiṅ frame, effective left sequence, direct link, praise and intrinsic accent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactContact : RuleExact "8.1.37" (onTin touching .lower) Contact := by
  constructor
  · intro q
    rw [tin_iff]
    unfold touching Contact
    cases q.f.left <;> simp [praise_iff, Effect]
  · exact ⟨sample {cook with left := [particle "yathā" .praise]} false, by decide⟩
  · exact ⟨sample (marked (particle "yathā" .praise)) false, by decide⟩

/-- A run of verbal prefixes is the only permitted interruption.
The first non-prefix must be the directly connected praising word. -/
def beyondPrefixes : List Word → Bool
  | [] => false
  | w :: ws => if w.kind == .upasarga then beyondPrefixes ws else praiseDegree w

private theorem beyond_iff (xs : List Word) :
    beyondPrefixes xs ↔ ∃ pre w rest, xs = pre ++ w :: rest ∧
      (∀ p ∈ pre, p.kind = .upasarga) ∧ w.kind ≠ .upasarga ∧ Praises w := by
  induction xs with
  | nil =>
    constructor
    · intro h
      contradiction
    · rintro ⟨_|⟨p,ps⟩,w,r,e,_⟩ <;> contradiction
  | cons p ps ih =>
    rw [beyondPrefixes]
    constructor
    · intro h
      split at h
      · rename_i k
        obtain ⟨pre,w,r,e,u,v,b⟩ := ih.mp h
        exact ⟨p::pre,w,r,by simp [e],by simp_all,v,b⟩
      · rename_i k
        exact ⟨[],p,ps,rfl,by simp,by simpa using k,(praise_iff p).mp h⟩
    · rintro ⟨pre,w,r,e,u,v,b⟩
      cases pre with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at e
        rw [e.1]
        simp [v,praise_iff,b]
      | cons a more =>
        simp only [List.cons_append,List.cons.injEq] at e
        have k := u a (by simp)
        rw [e.1]
        simp only [k,beq_self_eq_true,if_true]
        exact ih.mpr ⟨more,w,r,e.2,fun z hz => u z (by simp [hz]),v,b⟩

def throughPrefixes (f : Frame) :=
  match f.left with
  | [] => false
  | p :: ps => p.kind == Kind.upasarga && beyondPrefixes ps

def WithPrefixes (q : Query) :=
  Candidate q.f ∧ (∃ p ps, q.f.left = p :: ps ∧ p.kind = .upasarga ∧
    ∃ pre w rest, ps = pre ++ w :: rest ∧ (∀ z ∈ pre, z.kind = .upasarga) ∧
      w.kind ≠ .upasarga ∧ Praises w) ∧ Low q

private def pro : Word := {key := "pra", kind := .upasarga, gati := true}

-- coverage: 8.1.38 | exactPrefixGap | Restore lowering through an interruption consisting entirely of upasargas.
-- reading: 8.1.38 | exactPrefixGap | Kāśikā with Nyāsa, reading anantara as excluding any other intervening word in praise. | Default tiṅ frame, sequence of effective words and prefix classes, praise, link and pitches. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactPrefixGap : RuleExact "8.1.38" (onTin throughPrefixes .lower) WithPrefixes := by
  constructor
  · intro q
    rw [tin_iff]
    unfold throughPrefixes WithPrefixes
    cases q.f.left <;> simp [beyond_iff, Effect, and_assoc]
  · exact ⟨sample {cook with left := [pro,particle "yāvat" .praise]} false, by decide⟩
  · exact ⟨sample {cook with left := [pro,noun "devadatta",particle "yāvat" .praise]}
             false, by decide⟩

/-- The named cues include two imperatives. They need not stand next
to the target. Praise here again protects the original contour. -/
def prompt (w : Word) :=
  w.sense == .praise && ["tu","paśya","paśyata","aha"].contains w.key

def Commend (q : Query) :=
  Candidate q.f ∧
    (Linked q.f fun w => w.sense = .praise ∧ (w.key = "tu" ∨ w.key = "paśya" ∨
      w.key = "paśyata" ∨ w.key = "aha")) ∧ Keeps q

-- coverage: 8.1.39 | exactCommend | Protect a tiṅ in praise linked to tu, paśya, paśyata or aha.
-- reading: 8.1.39 | exactCommend | Kāśikā resuming the prohibition of nighāta, including separated cues. | Default tiṅ frame, lexical identity of the expression, direct link, praise and pitches. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactCommend : RuleExact "8.1.39" (onTin (linked prompt) .retain) Commend := by
  constructor
  · intro q
    simp only [tin_iff, linked_iff, Commend, Effect]
    simp [Linked, Nearby, prompt]
  · exact ⟨sample (marked {tin "paśya" .lot with link := .direct, sense := .praise}) true,
           by decide⟩
  · exact ⟨sample (marked {tin "paśya" .lot with link := .direct}) true, by decide⟩

def Exclaim (q : Query) := Candidate q.f ∧ Expresses q.f "aho" .praise ∧ Keeps q

-- coverage: 8.1.40 | exactExclamation | Keep intrinsic accent with short-initial aho in praise.
-- reading: 8.1.40 | exactExclamation | Kāśikā retaining praise and the directly linked finite target, before the complementary option. | Default tiṅ frame, identity of aho, link, sense and pitches. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactExclamation : RuleExact "8.1.40" (onTin (withSense "aho" .praise) .retain) Exclaim := by
  constructor
  · intro q
    simp only [tin_iff, sense_iff, Exclaim, Effect]
  · exact ⟨sample (marked (particle "aho" .praise)) true, by decide⟩
  · exact ⟨sample (marked (particle "aho" .praise)) false, by decide⟩

def rest (w : Word) := w.key == "aho" && w.sense != .praise

def Remainder (q : Query) :=
  Candidate q.f ∧ (Linked q.f fun w => w.key = "aho" ∧ w.sense ≠ .praise) ∧ Choice q

-- coverage: 8.1.41 | exactRemainder | Allow retention or complete lowering with aho in all other senses.
-- reading: 8.1.41 | exactRemainder | Kāśikā takes śeṣa as the complement of praise with aho alone. | Default tiṅ frame, discourse sense, lexical key, link and pitches. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactRemainder : RuleExact "8.1.41" (onTin (linked rest) .either) Remainder := by
  constructor
  · intro q
    simp only [tin_iff,linked_iff,Remainder,Effect,rest,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  · exact ⟨sample (marked (particle "aho" .censure)) false, by decide⟩
  · exact ⟨sample (marked (particle "aho" .praise)) false, by decide⟩

/-- Haste concerns the imminence of the future event expressed with
purā. Its past-time sense does not express that urgency. -/
def Imminent (q : Query) := Candidate q.f ∧ Expresses q.f "purā" .haste ∧ Choice q

-- coverage: 8.1.42 | exactHaste | Allow original or lowered pitch with purā expressing urgency.
-- reading: 8.1.42 | exactHaste | Kāśikā parīpsā as haste before an impending event, with optionality continued. | Default tiṅ frame, discourse use of purā, direct linkage and pitches. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactHaste : RuleExact "8.1.42" (onTin (withSense "purā" .haste) .either) Imminent := by
  constructor
  · intro q
    simp only [tin_iff,sense_iff,Imminent,Effect]
  · exact ⟨sample (marked (particle "purā" .haste)) false, by decide⟩
  · exact ⟨sample (marked (particle "purā")) true, by decide⟩

def Request (q : Query) :=
  Candidate q.f ∧ Expresses q.f "nanu" .seekPermission ∧ Keeps q

-- coverage: 8.1.43 | exactPermission | Keep the contour with nanu soliciting permission.
-- reading: 8.1.43 | exactPermission | Kāśikā ends optionality and distinguishes an actual request from an answer. | Default tiṅ frame, intended discourse use of nanu, link and pitches. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactPermission : RuleExact "8.1.43" (onTin (withSense "nanu" .seekPermission) .retain) Request := by
  constructor
  · intro q
    simp only [tin_iff,sense_iff,Request,Effect]
  · exact ⟨sample (marked (particle "nanu" .seekPermission)) true, by decide⟩
  · exact ⟨sample (marked (particle "nanu")) true, by decide⟩

/-- Nyāsa on 8.1.44 allows scope over all the actions under doubt.
Thus a direct semantic link need not single out the nearest verb.
The preverbs and negation are those of this particular verb.
Omitted words record independently understood, unexpressed items.
They never count as preceding padas. -/
def plain (v : Word) := v.preverbs.isEmpty && !v.negated
def Plain (v : Word) := v.preverbs = [] ∧ v.negated = false

private theorem plain_iff (v : Word) : plain v ↔ Plain v := by
  simp [plain, Plain, List.isEmpty_iff]

def interrogative (f : Frame) := plain f.head && withSense "kim" .actionQuestion f

def VerbQuestion (q : Query) :=
  Candidate q.f ∧ Plain q.f.head ∧ Expresses q.f "kim" .actionQuestion ∧ Keeps q

private def askingAction : Frame := marked (particle "kim" .actionQuestion)

-- coverage: 8.1.44 | exactOvertKim | Keep the accent of an unprefixed, unnegated finite action questioned by overt kim.
-- reading: 8.1.44 | exactOvertKim | Kāśikā second analysis with Nyāsa, applied to each action within the question's scope. | Default tiṅ frame, interrogative scope, target of inquiry, verbal prefixes, negation and pitches. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactOvertKim : RuleExact "8.1.44" (onTin interrogative .retain) VerbQuestion := by
  constructor
  · intro q
    simp only [tin_iff,interrogative,VerbQuestion,Effect,Bool.and_eq_true,plain_iff,sense_iff,
      and_assoc]
  · exact ⟨sample askingAction true, by decide⟩
  · exact ⟨sample {askingAction with head := {cook.head with negated := true}} true, by decide⟩

def unspoken (f : Frame) :=
  plain f.head && !withSense "kim" .actionQuestion f &&
    f.omitted.any fun w => w.key == "kim" && w.sense == .actionQuestion && w.link == .direct

def Ellipsis (q : Query) :=
  Candidate q.f ∧ Plain q.f.head ∧ ¬ Expresses q.f "kim" .actionQuestion ∧
    (∃ w ∈ q.f.omitted, w.key = "kim" ∧ w.sense = .actionQuestion ∧ w.link = .direct) ∧ Choice q

private def elliptic : Frame := {cook with omitted := [particle "kim" .actionQuestion]}

-- coverage: 8.1.45 | exactSilentKim | Allow both contours where the action question is understood with kim unexpressed.
-- reading: 8.1.45 | exactSilentKim | Kāśikā and Nyāsa on lopa as absence of expression. Unprefixed and unnegated continue from 8.1.44. | Default tiṅ frame, spoken and supplied links in the same analysis, inquiry target, prefixation and negation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactSilentKim : RuleExact "8.1.45" (onTin unspoken .either) Ellipsis := by
  constructor
  · intro q
    have no : (!withSense "kim" .actionQuestion q.f) = true ↔
        ¬ Expresses q.f "kim" .actionQuestion := by
      rw [← sense_iff]
      cases withSense "kim" .actionQuestion q.f <;> decide
    simp only [tin_iff, unspoken, Ellipsis, Effect, Bool.and_eq_true, plain_iff, no,
      List.any_eq_true, beq_iff_eq, and_assoc]
  · exact ⟨sample elliptic false, by decide⟩
  · exact ⟨sample {elliptic with head := {cook.head with preverbs := ["pra"]}} true, by decide⟩

theorem questionContrast :
    onTin interrogative .retain (sample askingAction true) = true ∧
    onTin interrogative .retain (sample askingAction false) = false ∧
    onTin unspoken .either (sample elliptic true) = true ∧
    onTin unspoken .either (sample elliptic false) = true ∧
    onTin unspoken .either (sample {elliptic with left := askingAction.left} false) = false ∧
    onTin interrogative .retain (sample (marked (particle "kim" .participantQuestion)) true)
      = false := by decide

/-- The earliest effective pada is the one tested for apūrva.
The verb can stand later. Reversing the left context makes the
initial words available to the generator. -/
def firstJatu (f : Frame) :=
  f.left.reverse.head?.any fun w => w.key == "jātu" && w.link == .direct

def BeginsJatu (q : Query) :=
  Candidate q.f ∧ (∃ rest w, q.f.left = rest ++ [w] ∧ w.key = "jātu" ∧ w.link = .direct) ∧ Keeps q

private theorem first_iff (xs : List Word) (t : Word → Bool) :
    xs.reverse.head?.any t ↔ ∃ rest w, xs = rest ++ [w] ∧ t w := by
  constructor
  · intro h
    cases e : xs.reverse with
    | nil => simp [e] at h
    | cons w ws =>
      exact ⟨ws.reverse,w,by simpa using congrArg List.reverse e,by simpa [e] using h⟩
  · rintro ⟨r,w,e,h⟩
    simp [e,h]

-- coverage: 8.1.47 | exactJatu | Preserve accent with jātu as the first effective word, allowing an intervening expression.
-- reading: 8.1.47 | exactJatu | Kāśikā and Nyāsa take apūrva to qualify jātu itself. | Default tiṅ frame, complete effective left context, lexical key and syntactic link. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactJatu : RuleExact "8.1.47" (onTin firstJatu .retain) BeginsJatu := by
  constructor
  · intro q
    simp only [tin_iff, firstJatu, first_iff, BeginsJatu, Effect, Bool.and_eq_true, beq_iff_eq]
  · exact ⟨sample (marked (particle "jātu")) true, by decide⟩
  · exact ⟨sample {cook with left := [particle "jātu",noun "kaṭa"]} true, by decide⟩

/-- In this construction kimvṛtta is limited to inflected kim and
the two specified formations with ḍatarac or ḍatamac. The first
word's link is that of the expression with cit. -/
def firstKim (f : Frame) : Bool :=
  match f.left.reverse with
  | w :: c :: _ => w.link == .direct && w.kimSource != .other &&
    c.key == "cit" && c.kind == .nipata
  | _ => false

def InitialKim (q : Query) :=
  Candidate q.f ∧ (∃ w c rest, q.f.left = rest ++ [c,w] ∧ w.link = .direct ∧
    (w.kimSource = .inflectedKim ∨ w.kimSource = .datara ∨ w.kimSource = .datama) ∧
    c.key = "cit" ∧ c.kind = .nipata) ∧ Keeps q

private def which : Word := {noun "katara" with kimSource := .datara, link := .direct}

-- coverage: 8.1.48 | exactKimCit | Keep a finite verb's accent with initial kimvṛtta followed by cit.
-- reading: 8.1.48 | exactKimCit | Kāśikā includes inflected kim, katara and katama and continues apūrva from 8.1.47. | Default tiṅ frame, effective word sequence, morphological source, particle status and link. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactKimCit : RuleExact "8.1.48" (onTin firstKim .retain) InitialKim := by
  constructor
  · intro q
    rw [tin_iff]
    unfold InitialKim firstKim
    apply and_congr_right'
    apply and_congr_left'
    have src (k : KimSource) :
        k ≠ .other ↔ k = .inflectedKim ∨ k = .datara ∨ k = .datama := by cases k <;> decide
    constructor
    · intro h
      split at h
      · rename_i w c rest e
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, src, and_assoc] at h
        exact ⟨w,c,rest.reverse,by simpa using congrArg List.reverse e,h⟩
      · contradiction
    · rintro ⟨w,c,rest,e,h⟩
      simp only [e, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, src, and_assoc]
      exact h
  · exact ⟨sample {cook with left := [particle "cit", which]} true, by decide⟩
  · exact ⟨sample {cook with left := [particle "cit", which, noun "devadatta"]} true, by decide⟩

def longAho (w : Word) := w.link == .direct && ["āho","utāho"].contains w.key
def LongAho (w : Word) := w.link = .direct ∧ (w.key = "āho" ∨ w.key = "utāho")

private theorem long_iff (w : Word) : longAho w ↔ LongAho w := by simp [longAho,LongAho]

def immediate (f : Frame) :=
  match f.left with
  | [w] => longAho w
  | _ => false

def Abutting (q : Query) :=
  Candidate q.f ∧ (∃ w, q.f.left = [w] ∧ LongAho w) ∧ Keeps q

-- coverage: 8.1.49 | exactAho | Protect the finite verb immediately following initial āho or utāho.
-- reading: 8.1.49 | exactAho | Kāśikā continues apūrva on the cue and imposes adjacency on the tiṅ. | Default tiṅ frame, effective same-sentence order, direct link and lexical key. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactAho : RuleExact "8.1.49" (onTin immediate .retain) Abutting := by
  constructor
  · intro q
    rw [tin_iff]
    unfold immediate Abutting
    match q.f.left with
    | [] | [_] | _ :: _ :: _ => simp [long_iff, Effect]
  · exact ⟨sample {cook with left := [particle "āho"]} true, by decide⟩
  · exact ⟨sample (marked (particle "āho")) true, by decide⟩

def distantAho (f : Frame) := f.left.reverse.head?.any longAho && decide (1 < f.left.length)

def Separated (q : Query) :=
  Candidate q.f ∧ (∃ rest w, q.f.left = rest ++ [w] ∧ LongAho w ∧ rest ≠ []) ∧ Choice q

-- coverage: 8.1.50 | exactAhoGap | With initial āho or utāho and at least one intervening word allow both contours.
-- reading: 8.1.50 | exactAhoGap | Kāśikā and Nyāsa make śeṣa the complement of adjacency alone, retaining initial position. | Default tiṅ frame, complete effective left sequence, lexical key and link. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactAhoGap : RuleExact "8.1.50" (onTin distantAho .either) Separated := by
  constructor
  · intro q
    rw [tin_iff]
    unfold distantAho Separated
    simp only [Bool.and_eq_true, first_iff, long_iff, decide_eq_true_eq, Effect]
    apply and_congr_right'
    apply and_congr_left'
    constructor
    · rintro ⟨⟨r,w,e,k⟩,h⟩
      exact ⟨r,w,e,k,fun a => by simp [e,a] at h⟩
    · rintro ⟨r,w,e,k,n⟩
      exact ⟨⟨r,w,e,k⟩,by simp [e,List.length_pos_iff,n]⟩
  · exact ⟨sample (marked (particle "utāho")) false, by decide⟩
  · exact ⟨sample {cook with left := [noun "rājan",particle "utāho",noun "devadatta"]}
             false, by decide⟩

/-- The direct link of a motion imperative is the motivating command
and its consequence, in the sense of Nyāsa at 8.1.51. Word.expressed
lists only kārakas expressed by the two endings. Hence a shared agent
expressed separately in an instrumental cannot rescue disjoint
passive objects. The intersection can be a proper subset. -/
def motivation (target : Word) (w : Word) :=
  w.motion && w.kind == .tin && w.lakara == .lot &&
    w.expressed.any target.expressed.contains

def Motivation (target : Word) (w : Word) :=
  w.kind = .tin ∧ w.lakara = .lot ∧ w.motion ∧
    ∃ x ∈ target.expressed, x ∈ w.expressed

private theorem motive_iff (t w : Word) : motivation t w ↔ Motivation t w := by
  simp only [motivation,Motivation,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,
    List.contains_iff_mem,and_comm,and_left_comm,and_assoc]

def pair (l : Lakara) (f : Frame) :=
  f.head.lakara == l && linked (motivation f.head) f

def Pair (f : Frame) (l : Lakara) :=
  f.head.lakara = l ∧ Linked f (Motivation f.head)

private theorem pairMotion_iff (f : Frame) (l : Lakara) : pair l f ↔ Pair f l := by
  simp only [pair,Pair,Bool.and_eq_true,beq_iff_eq,linked_iff,motive_iff]

private def come : Word :=
  {tin "āgaccha" .lot with
    motion := true, expressed := [.agent 1], person := .addressee, link := .direct}

private def see : Frame :=
  {head := {tin "drakṣyāvaḥ" .lrt with person := .speaker, expressed := [.agent 1,.agent 2]},
   left := [noun "grāma", come]}

def Consequence (q : Query) := Candidate q.f ∧ Pair q.f .lrt ∧ Keeps q

-- coverage: 8.1.51 | exactConsequence | Protect lṛṭ linked with a motion loṭ when the endings express at least one shared kāraka.
-- reading: 8.1.51 | exactConsequence | Kāśikā and Nyāsa on partial overlap of agents or objects. General ground before independent restrictions on particular constructions. | Default tiṅ frame, linked command, meanings, lakāras and role-indexed participants of the two endings. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactConsequence : RuleExact "8.1.51" (onTin (pair .lrt) .retain) Consequence := by
  constructor
  · intro q
    simp only [tin_iff,pairMotion_iff,Consequence,Effect]
  · exact ⟨sample see true, by decide⟩
  · exact ⟨sample {see with head := {see.head with expressed := [.agent 2]}} true,
           by decide⟩

private def look : Frame :=
  {see with head := {tin "paśya" .lot with person := .addressee, expressed := [.agent 1]}}

def Command (q : Query) := Candidate q.f ∧ Pair q.f .lot ∧ Keeps q

-- coverage: 8.1.52 | exactCommand | Extend protection with shared expressed participants to a target loṭ.
-- reading: 8.1.52 | exactCommand | Kāśikā retaining the motion imperative as cause and allowing partial intersection, before the 8.1.53 option. | Default tiṅ frame, linked imperative, motion sense and agents or objects expressed by the two endings. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactCommand : RuleExact "8.1.52" (onTin (pair .lot) .retain) Command := by
  constructor
  · intro q
    simp only [tin_iff,pairMotion_iff,Command,Effect]
  · exact ⟨sample look true, by decide⟩
  · exact ⟨sample {look with left := [noun "odana",{come with motion := false}]} true,
           by decide⟩

def prefixed (v : Word) := !v.preverbs.isEmpty && v.person != .speaker

def Prefixed (v : Word) := (∃ p ps, v.preverbs = p :: ps) ∧
  (v.person = .third ∨ v.person = .addressee)

private theorem prefixed_iff (v : Word) : prefixed v ↔ Prefixed v := by
  unfold prefixed Prefixed
  cases v.preverbs <;> cases v.person <;> simp

def enterOption (f : Frame) := pair .lot f && prefixed f.head

def QualifiedCommand (q : Query) :=
  Candidate q.f ∧ Pair q.f .lot ∧ Prefixed q.f.head ∧ Choice q

private def enter : Frame :=
  {look with head := {look.head with key := "viśa", preverbs := ["pra"]}, left := pro :: look.left}

-- coverage: 8.1.53 | exactQualified | On prefixed non-uttama loṭ make the protection under 8.1.52 optional.
-- reading: 8.1.53 | exactQualified | Kāśikā prāptavibhāṣā with the entire motion and participant condition continued. | Default tiṅ frame, linked command, shared participant analysis, target person, preverbs and lakāra. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactQualified : RuleExact "8.1.53" (onTin enterOption .either) QualifiedCommand := by
  constructor
  · intro q
    simp only [tin_iff,enterOption,QualifiedCommand,Effect,Bool.and_eq_true,pairMotion_iff,
      prefixed_iff,and_assoc]
  · exact ⟨sample enter false, by decide⟩
  · exact ⟨sample {enter with head := {enter.head with person := .speaker}} false,
           by decide⟩

def hantaOption (f : Frame) :=
  prefixed f.head && f.head.lakara == .lot &&
    linked (fun w => w.kind == .nipata && w.key == "hanta") f

def Exhortation (q : Query) :=
  Candidate q.f ∧ Prefixed q.f.head ∧ q.f.head.lakara = .lot ∧
    (Linked q.f fun w => w.kind = .nipata ∧ w.key = "hanta") ∧ Choice q

private def exhort : Frame := {enter with left := [pro,particle "hanta"]}

-- coverage: 8.1.54 | exactExhortation | Allow both accents on prefixed non-uttama loṭ with hanta.
-- reading: 8.1.54 | exactExhortation | Kāśikā drops the motion-verb condition. This changes the otherwise mandatory protection under 8.1.30. | Default tiṅ frame, linked particle, verbal prefixes, target person and imperative morphology. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactExhortation : RuleExact "8.1.54" (onTin hantaOption .either) Exhortation := by
  constructor
  · intro q
    simp only [tin_iff,hantaOption,Exhortation,Effect,Bool.and_eq_true,linked_iff,
      prefixed_iff,beq_iff_eq,and_assoc]
  · exact ⟨sample exhort false, by decide⟩
  · exact ⟨sample {exhort with head := look.head} false, by decide⟩

theorem motionControls :
    onTin (pair .lrt) .retain (sample {see with head := {see.head with expressed := [.object 1]}}
      true) = false ∧
    onTin enterOption .either (sample enter true) = true ∧
    onTin enterOption .either (sample enter false) = true ∧
    onTin enterOption .either (sample exhort false) = false ∧
    onTin (linked nine) .retain (sample exhort true) = true ∧
    onTin hantaOption .either (sample exhort false) = true := by decide

/-- The second interpretation of anantike under 8.1.55 concerns
intermediate distance. This avoids the separate call from afar.
Counting uses effective words, including an address made visible
by 8.1.73 and counting each upasarga as a word. -/
def intermediate (f : Frame) :=
  address f && f.distance == .intermediate &&
    f.left[1]?.any fun w => w.key == "ām" && w.kind == .nipata

def OneApart (q : Query) :=
  Interior q.f ∧ q.f.head.vocative ∧ q.f.distance = .intermediate ∧
    (∃ p w rest, q.f.left = p :: w :: rest ∧ w.key = "ām" ∧ w.kind = .nipata) ∧ Keeps q

private def answer : Frame :=
  {call with left := [tin "pacasi",particle "ām"], distance := .intermediate}

-- coverage: 8.1.55 | exactOneApart | Block vocative lowering one intervening word after ām at intermediate distance.
-- reading: 8.1.55 | exactOneApart | Kāśikā second interpretation of anantike, excluding both near and far calls. | Effective preceding words, metrical position, address status and spatial distance. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
theorem exactOneApart : RuleExact "8.1.55" (run intermediate .retain) OneApart := by
  constructor
  · intro q
    simp only [run_iff, intermediate, OneApart, address, Bool.and_eq_true, interior_iff,
      beq_iff_eq, Effect, and_assoc]
    match q.f.left with
    | [] | [_] | _ :: _ :: _ => simp [and_assoc]
  · exact ⟨sample answer true, by decide⟩
  · exact ⟨sample {answer with left := pro :: answer.left} true, by decide⟩

end Panini.Certified.SentenceAccent
