import Panini.RuleExact
import Panini.Batch.B013
import Panini.Batch.B014
import Panini.Batch.B018

/-!
# Local designations on bases, syllables, words and their dependents

We certify the contribution of a named step with its inherited conditions.
A prohibition or optional event is recorded separately from absence of
a proposal. Success does not itself assert that an earlier proposal will
survive every later qualification.

For 1.4.3–9 the given stem is the operand under consideration. Its last
member is a complete pre-inflection lexical key in normalized IAST. A
nonempty left list records preceding compound members. The supplied
gender is that of the operand. For a long vowel we require a lexical
feminine, excluding a masculine noun merely used of a woman. On the
short side of 1.4.6 we take feminine use (Laghu-Siddhāntakaumudī
223). In particular no gender is inferred from an internal member.
The glide field lists the actual alternation licensed in the paradigm
after any blocking by a more specific substitution (Nyāsa on 1.4.4).
It does not say whether nadī applies or whether a glide surfaces here.
The exception for strī uses the identified lexical member. We evaluate
each proposed local analysis prior to operations triggered by these names.
-/

namespace Panini.Certified.Bases

open Batch

inductive Alternant where
  | iy | uv | other
  deriving DecidableEq

inductive Next where
  | sup (i : B018.Sup)
  | other (markers : List Sound)
  | none
  deriving DecidableEq

/-- Genitive plural ām has its own occurrence in the full suP table.
The other constructor covers any additional affix or replacement, with
markers supplied separately. Homophony with ām supplies no identity. -/
def genitivePlural : Next := .sup (B018.selectSup 5 .bahu)

def ngit : Next → Bool
  | .sup i => (B018.supNames.get i).toList.head? == some 'ṅ'
  | .other marks => marks.contains .«ṅ»
  | .none => false

def ngitSpec : Next → Prop
  | .sup i => i = 9 ∨ i = 12 ∨ i = 15 ∨ i = 18
  | .other marks => .«ṅ» ∈ marks
  | .none => False

theorem ngit_iff (s : Next) : ngit s = true ↔ ngitSpec s := by
  cases s with
  | sup i => simp only [ngitSpec]; revert i; decide
  | other m => simp [ngit, ngitSpec]
  | none => simp [ngit, ngitSpec]

inductive Step where
  | grantNadi | barNadi | leaveNadi | grantGhi | barGhi | leaveGhi
  deriving DecidableEq

structure Stem where
  key : String
  prior : List String := []
  gender : B013.Gender := .other
  alternant : Alternant := .other
  next : Next := .none
  takeOptional : Bool := false
  vedic : Bool := false
  dependents : List B018.Sup := []
  propose : Step

def longEnd (x : String) := ∃ pre, x.toList = pre ++ ['ī'] ∨ x.toList = pre ++ ['ū']
def shortLetter (x : String) := ∃ pre, x.toList = pre ++ ['i'] ∨ x.toList = pre ++ ['u']

private theorem rawEndings (x : String) :
    (B013.iuFinal x = .long ↔ longEnd x) ∧
    (B013.iuFinal x = .short ↔ shortLetter x) := by
  simp only [longEnd, shortLetter, exists_or, ← List.getLast?_eq_some_iff, B013.iuFinal]
  split <;> simp_all

/-- In a normalized key, ai and au are single diphthongs. Hiatus,
if represented, requires an explicit boundary. The raw character
test in B013 cannot by itself distinguish nau from guru. -/
def lastIU (x : String) : B013.IU :=
  if B013.iuFinal x == .short && x.toList.dropLast.getLast? == some 'a'
    then .other else B013.iuFinal x

def shortEnd (x : String) :=
  ∃ pre, pre.getLast? ≠ some 'a' ∧ (x.toList = pre ++ ['i'] ∨ x.toList = pre ++ ['u'])

theorem endings (x : String) :
    (lastIU x = .long ↔ longEnd x) ∧ (lastIU x = .short ↔ shortEnd x) := by
  have key : shortEnd x ↔ shortLetter x ∧ x.toList.dropLast.getLast? ≠ some 'a' := by
    constructor
    · rintro ⟨pre,h,hs⟩
      refine ⟨⟨pre,hs⟩,?_⟩
      rcases hs with he|he <;> rw [he, List.dropLast_concat] <;> exact h
    · rintro ⟨⟨pre,hs⟩,h⟩
      refine ⟨pre,?_,hs⟩
      rcases hs with he|he <;> rw [he, List.dropLast_concat] at h <;> exact h
  rw [key, ← (rawEndings x).1, ← (rawEndings x).2]
  cases h : B013.iuFinal x <;> simp [lastIU,h]
  split <;> simp

def initialNadi (s : Stem) : Bool :=
  lastIU s.key == .long && s.gender == .fixedFem

def initialSpec (s : Stem) : Prop :=
  longEnd s.key ∧ s.gender = .fixedFem

theorem initial_iff (s : Stem) : initialNadi s = true ↔ initialSpec s := by
  simp [initialNadi, (endings s.key).1, initialSpec]

def submit (test : Stem → Bool) (choices : List Step) (s : Stem) : Bool :=
  (if test s then choices else []).contains s.propose

theorem submit_iff (t : Stem → Bool) (xs : List Step) (s : Stem) :
    submit t xs s = true ↔ t s = true ∧ s.propose ∈ xs := by
  cases h : t s <;> simp [submit,h]

def firstSpec (s : Stem) := initialSpec s ∧ s.propose = .grantNadi

-- coverage: 1.4.3 | exactNadi | At the initial proposal stage a lexically feminine operand ending in ī or ū receives nadī.
-- reading: 1.4.3 | exactNadi | Kāśikā interprets stryākhyau as feminine in the word itself, before the exclusion in 4 | Final member in IAST and grammatical gender of the designated word | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.3.htm
theorem exactNadi : RuleExact "1.4.3" (submit initialNadi [.grantNadi]) firstSpec := by
  refine ⟨?_, ⟨{key := "kumārī", gender := .fixedFem, propose := .grantNadi}, by decide⟩,
    ⟨{key := "grāmaṇī", gender := .contextualFem, propose := .grantNadi}, by decide⟩⟩
  intro s
  simp [submit_iff, initial_iff, firstSpec]

def glides (s : Stem) : Bool :=
  match s.alternant with
  | .iy => s.key.toList.getLast? == some 'ī'
  | .uv => s.key.toList.getLast? == some 'ū'
  | .other => false

def barred (s : Stem) : Bool := initialNadi s && glides s && s.key != "strī"

def classFour (s : Stem) : Prop :=
  s.gender = .fixedFem ∧
    ((s.alternant = .iy ∧ ∃ p, s.key.toList = p ++ ['ī']) ∨
     (s.alternant = .uv ∧ ∃ p, s.key.toList = p ++ ['ū'])) ∧ s.key ≠ "strī"

theorem barred_iff (s : Stem) : barred s = true ↔ classFour s := by
  simp only [barred, Bool.and_eq_true, initial_iff, initialSpec, longEnd,
    exists_or, classFour, ← List.getLast?_eq_some_iff]
  cases h : s.alternant <;> simp [glides,h]
  all_goals
    constructor
    · rintro ⟨⟨⟨_,g⟩,l⟩,e⟩
      exact ⟨g,l,e⟩
    · rintro ⟨g,l,e⟩
      exact ⟨⟨⟨by first | exact .inl l | exact .inr l,g⟩,l⟩,e⟩

def prohibitionSpec (s : Stem) := classFour s ∧ s.propose = .barNadi

def sri : Stem := {key := "śrī", gender := .fixedFem, alternant := .iy, propose := .barNadi}

-- coverage: 1.4.4 | exactBan | The nadī prohibition covers the ī and ū sites of iyaṅ and uvaṅ respectively, with the explicit exception of strī.
-- reading: 1.4.4 | exactBan | Kāśikā and Nyāsa, actual substitution sites before the optional qualifications of 5 and 6 | Lexical key, intrinsic gender and the applicable glide alternation after competing substitutions | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.4.htm
theorem exactBan : RuleExact "1.4.4" (submit barred [.barNadi]) prohibitionSpec := by
  refine ⟨?_, ⟨sri, by decide⟩, ⟨{sri with key := "strī"}, by decide⟩⟩
  intro s
  simp [submit_iff, barred_iff, prohibitionSpec]

def optionalNadi (test : Stem → Bool) := submit test [.grantNadi,.leaveNadi]
def eitherNadi (s : Stem) := s.propose = .grantNadi ∨ s.propose = .leaveNadi

def atAm (s : Stem) := s.next == genitivePlural && barred s
def amSpec (s : Stem) := s.next = .sup 17 ∧ classFour s ∧ eitherNadi s

-- coverage: 1.4.5 | exactAm | Genitive plural ām reopens precisely the prohibited nadī sites, allowing both designation and its absence.
-- reading: 1.4.5 | exactAm | Kāśikā with Nyāsa on genitive plural ām, excluding accusative am, locative substitution and strī | The inflected operand, its lexical gender and alternant, and identity of the following suffix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.5.htm
theorem exactAm : RuleExact "1.4.5" (optionalNadi atAm) amSpec := by
  refine ⟨?_, ⟨{sri with next := .sup 17, propose := .grantNadi}, by decide⟩,
    ⟨{sri with next := .sup 3, propose := .grantNadi}, by decide⟩⟩
  intro s
  have he : genitivePlural = .sup 17 := by decide
  simp [optionalNadi, submit_iff, atAm, he, barred_iff, amSpec, eitherNadi, and_assoc]

def atNg (s : Stem) :=
  ngit s.next && (barred s || (lastIU s.key == .short && s.gender != .other))

def shortFeminine (s : Stem) :=
  shortEnd s.key ∧ (s.gender = .fixedFem ∨ s.gender = .contextualFem)

def ngSpec (s : Stem) :=
  ngitSpec s.next ∧ (classFour s ∨ shortFeminine s) ∧ eitherNadi s

theorem ng_iff (s : Stem) :
    atNg s = true ↔ ngitSpec s.next ∧ (classFour s ∨ shortFeminine s) := by
  cases h : s.gender <;> simp [atNg, ngit_iff, barred_iff, (endings s.key).2, shortFeminine,h]

def mati : Stem := {key := "mati", gender := .fixedFem, next := .sup 9, propose := .leaveNadi}

-- coverage: 1.4.6 | exactNgit | Before a ṅit suffix both nadī decisions are possible on the exceptional long and feminine short i or u classes.
-- reading: 1.4.6 | exactNgit | Kāśikā on the two classes and Laghu 223 on feminine use for the short class, carrying the exception for strī | Normalized IAST with ai and au as single diphthongs, whole operand's gender, glide analysis, all suP identities or independently supplied markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.6.htm
-- connects: Panini.Batch.B013 | Panini.Batch.B018 | exactNgit | A full suP marker scan feeds the short and long i or u designation tests.
theorem exactNgit : RuleExact "1.4.6" (optionalNadi atNg) ngSpec := by
  refine ⟨?_, ⟨mati, by decide⟩, ⟨{mati with gender := .other}, by decide⟩⟩
  intro s
  simp [optionalNadi, submit_iff, ng_iff, ngSpec, eitherNadi, and_assoc]

/-!
The branch preference only takes effect when an optional nadī
proposal was actually made. A short stem has no other route to nadī.
Sakhi is tested as the entire word. The Nyāsa on 7 specifically keeps
the compound susakhi eligible on its own account. Only the analysis
of pati as final member incurs the subsequent restriction.
-/

def residue (s : Stem) :=
  lastIU s.key == .short && !(s.key == "sakhi" && s.prior.isEmpty) &&
    !(atNg s && s.takeOptional)

def residual (s : Stem) :=
  shortEnd s.key ∧ (s.key ≠ "sakhi" ∨ s.prior ≠ []) ∧
  (s.takeOptional = true → ngitSpec s.next → s.gender = .other)

theorem residue_iff (s : Stem) : residue s = true ↔ residual s := by
  by_cases h : lastIU s.key = .short
  · have miss : barred s = false := by simp [barred, initialNadi, h]
    cases g : s.gender <;> cases b : s.takeOptional <;> cases n : ngit s.next <;>
      simp [residue, residual, ← (endings s.key).2, atNg, h, miss, g, b, n,
        ← ngit_iff]
  · simp [residue, residual, ← (endings s.key).2, h]

theorem diphthongs :
    optionalNadi atNg {mati with key := "nau", propose := .grantNadi} = false ∧
    submit residue [.grantGhi] {mati with key := "rai", propose := .grantGhi} = false ∧
    submit residue [.grantGhi] {mati with key := "nau", propose := .grantGhi} = false ∧
    submit residue [.grantGhi] {mati with key := "guru", propose := .grantGhi} = true := by
  decide

def ghiSpec (s : Stem) := residual s ∧ s.propose = .grantGhi

def sakhi : Stem := {key := "sakhi", propose := .grantGhi}

-- coverage: 1.4.7 | exactResidue | Ghi is proposed for the short i or u residue after nadī, excluding standalone sakhi, before the pati restriction.
-- reading: 1.4.7 | exactResidue | Kāśikā and Nyāsa distinguish simple sakhi from the whole susakhi compound and preserve the untaken short nadī branch | Normalized IAST with single diphthongs ai and au, compound boundaries, gender, markers and preference when an optional nadī is available | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.7.htm
theorem exactResidue : RuleExact "1.4.7" (submit residue [.grantGhi]) ghiSpec := by
  refine ⟨?_, ⟨{sakhi with prior := ["su"]}, by decide⟩, ⟨sakhi, by decide⟩⟩
  intro s
  simp [submit_iff, residue_iff, ghiSpec]

def patiRestriction (s : Stem) : Bool :=
  if residue s && s.key == "pati" then
    (if s.prior.isEmpty then Step.barGhi else .grantGhi) == s.propose
  else false

def patiSpec (s : Stem) :=
  residual s ∧ s.key = "pati" ∧
    ((s.prior = [] ∧ s.propose = .barGhi) ∨ (s.prior ≠ [] ∧ s.propose = .grantGhi))

def pati : Stem := {key := "pati", propose := .grantGhi}

-- coverage: 1.4.8 | exactPati | On the residual pati class the compound branch keeps ghi and the simple branch blocks it, before the Vedic option.
-- reading: 1.4.8 | exactPati | Kāśikā niyama restricts pati specifically, retaining other residual stems under 7 | Final lexical key and explicit preceding compound members, with nadī branch recomputed | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.8.htm
theorem exactPati : RuleExact "1.4.8" patiRestriction patiSpec := by
  refine ⟨?_, ⟨{pati with prior := ["prajā"]}, by decide⟩, ⟨pati, by decide⟩⟩
  intro s
  cases p : s.prior <;>
    simp [patiRestriction, patiSpec, p, residue_iff, and_assoc, eq_comm (a := s.propose)]

def vedicPati (s : Stem) :=
  patiRestriction {s with propose := .barGhi} && s.vedic &&
    s.dependents.any (fun i => B018.caseAt i == 5)

def vedicSpec (s : Stem) :=
  residual s ∧ s.key = "pati" ∧ s.prior = [] ∧ s.vedic = true ∧
    (∃ n, B018.selectSup 5 n ∈ s.dependents) ∧
    (s.propose = .grantGhi ∨ s.propose = .leaveGhi)

theorem genitive_iff (ids : List B018.Sup) :
    ids.any (fun i => B018.caseAt i == 5) = true ↔ ∃ n, B018.selectSup 5 n ∈ ids := by
  have row (i : B018.Sup) : B018.caseAt i = 5 ↔
      i = B018.selectSup 5 .eka ∨ i = B018.selectSup 5 .dvi ∨ i = B018.selectSup 5 .bahu := by
    revert i; decide
  simp only [List.any_eq_true, beq_iff_eq, row]
  constructor
  · rintro ⟨i,hi,h⟩
    rcases h with rfl|rfl|rfl <;> exact ⟨_,hi⟩
  · rintro ⟨n,hn⟩
    exact ⟨_,hn,by cases n <;> simp⟩

-- coverage: 1.4.9 | exactVedicPati | The blocked simple pati has both ghi decisions in Vedic usage when another connected word is genitive.
-- reading: 1.4.9 | exactVedicPati | Kāśikā and Nyāsa take ṣaṣṭhīyukta as linked to a genitive, irrespective of pati's own case | Compound and nadī analysis, register and all syntactically connected nominal case slots | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.9.htm
theorem exactVedicPati : RuleExact "1.4.9" (submit vedicPati [.grantGhi,.leaveGhi]) vedicSpec := by
  refine ⟨?_, ⟨{pati with vedic := true, dependents := [17], next := .sup 9}, by decide⟩,
    ⟨{pati with vedic := true, dependents := [6], next := .sup 15}, by decide⟩⟩
  intro s
  rw [submit_iff, vedicPati, Bool.and_eq_true, genitive_iff]
  simp [exactPati.iff_spec, patiSpec, residual, vedicSpec, and_assoc]

/-! ## Vowel weights

Use the grammatical vowel quantities supplied by 1.2.27, independent
of pitch and nasalization. Each following entry is one segment projected
to its Śivasūtra representative in continuous pronunciation up to a break.
The haL test concerns grammatical conjunction, not additional rules of
verse scansion. A stop with aspiration is a single segment. The two-mātrā
rule is independent of the context and does not include pluta. -/

structure Syllable where
  base : Sound
  duration : Nat
  tail : List Sound
  proposed : B013.Weight

def vowel (x : Sound) : Bool := (decode .a 4).contains x

theorem vowel_iff (x : Sound) : vowel x = true ↔ x ∉ decode .h 14 := by
  cases x <;> decide

def effective (s : Syllable) : List B013.Weight :=
  if vowel s.base then
    match s.duration with
    | 1 => B013.weights .short s.tail
    | 2 => B013.weights .long s.tail
    | _ => []
  else []

def cluster (xs : List Sound) :=
  ∃ x z rest, xs = x :: z :: rest ∧ x ∈ decode .h 14 ∧ z ∈ decode .h 14

def short (s : Syllable) := s.base ∉ decode .h 14 ∧ s.duration = 1

theorem cluster_iff (xs : List Sound) : B013.startsCluster xs = true ↔ cluster xs := by
  match xs with
  | [] | [_] | _ :: _ :: _ => simp [B013.startsCluster, cluster, and_assoc]

def lighter (s : Syllable) : Bool :=
  s.proposed == .laghu && (effective s).contains s.proposed

def lightSpec (s : Syllable) :=
  short s ∧ ¬cluster s.tail ∧ s.proposed = .laghu

-- coverage: 1.4.10 | exactLight | After the explicit exception, laghu survives exactly for a short vowel without an immediately following cluster.
-- reading: 1.4.10 | exactLight | Kāśikā's short-vowel rule after the mutually exclusive guru of 11 | Sound representative, duration in mātrās and the following continuous sound sequence | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.10.htm
theorem exactLight : RuleExact "1.4.10" lighter lightSpec := by
  refine ⟨?_, ⟨⟨.i,1,[.k,.a],.laghu⟩,by decide⟩, ⟨⟨.i,1,[.k,.t],.laghu⟩,by decide⟩⟩
  intro s
  obtain ⟨x,t,xs,g⟩ := s
  match t with
  | 0 | 1 | 2 | _+3 =>
    cases g <;> cases h : vowel x <;>
      simp [lighter, lightSpec, effective, short, ← vowel_iff, h, B013.light_iff,
        ← cluster_iff]

def heavyAtCluster (s : Syllable) : Bool :=
  s.duration == 1 && s.proposed == .guru && (effective s).contains .guru

def clusterSpec (s : Syllable) :=
  short s ∧ cluster s.tail ∧ s.proposed = .guru

-- coverage: 1.4.11 | exactHeavyCluster | A short vowel gets guru in place of laghu if followed immediately by at least two consonants.
-- reading: 1.4.11 | exactHeavyCluster | Kāśikā retains hrasva and treats the following saṃyoga as the exception to 10 | Vowel representative and duration, continuous right context up to any pause | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.11.htm
theorem exactHeavyCluster : RuleExact "1.4.11" heavyAtCluster clusterSpec := by
  refine ⟨?_, ⟨⟨.u,1,[.k,.t],.guru⟩,by decide⟩, ⟨⟨.u,1,[.kh,.a],.guru⟩,by decide⟩⟩
  intro s
  by_cases h : s.duration = 1
  · cases hv : vowel s.base <;> cases hc : B013.startsCluster s.tail <;>
      simp [heavyAtCluster, clusterSpec, short, ← vowel_iff, h, effective, hv,
        B013.weights, B013.proposedWeights, ← cluster_iff, hc]
  · simp [heavyAtCluster,clusterSpec,short,h]

def heavyLong (s : Syllable) : Bool :=
  s.duration == 2 && (effective s).contains s.proposed

def longSpec (s : Syllable) :=
  s.base ∉ decode .h 14 ∧ s.duration = 2 ∧ s.proposed = .guru

-- coverage: 1.4.12 | exactHeavyLong | Long vowels receive guru regardless of following segments and only the two-mātrā class is taken here.
-- reading: 1.4.12 | exactHeavyLong | Kāśikā explicitly discontinues saṃyoge and retains guru | Grammatical sound and duration independently of subsequent material | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.12.htm
theorem exactHeavyLong : RuleExact "1.4.12" heavyLong longSpec := by
  refine ⟨?_, ⟨⟨.e,2,[],.guru⟩,by decide⟩, ⟨⟨.e,3,[],.guru⟩,by decide⟩⟩
  intro s
  by_cases h : s.duration = 2
  · cases hv : vowel s.base <;>
      simp [heavyLong, longSpec, ← vowel_iff, h, effective, hv, B013.long_always_heavy]
  · simp [heavyLong,longSpec,h]

/-!
## The affix-relative aṅga and the word

The index in a prescription is the start of the actual licensing
operand in the left sequence of morphological pieces. Its spelling
may already have changed. In the Kāśikā's reading of the repeated
pratyaya, mere adjacency and an elided target are both insufficient.
In contrast the whole-word test uses morphological identities,
including those preserved by pratyayalakṣaṇa. The word is supplied
as a single grouped expression. We test 14 before the niyama of 15.
-/

inductive Kind where
  | sup (i : B018.Sup)
  | ting (i : B018.Ting)
  | other (key : String)
  deriving DecidableEq

inductive Part where
  | material (key : String)
  | affix (name : Kind)
  deriving DecidableEq

inductive Right where
  | prescription (suffix : Kind) (start : Nat) (elided : Bool)
  | neighbour (piece : Part)
  deriving DecidableEq

structure Span where
  left : List Part
  right : Right
  proposed : List Part

def anga (qs : List Part) : Right → Option (List Part)
  | .prescription _ i false =>
    match qs.drop i with
    | [] => none
    | h :: rest => some (h :: rest)
  | _ => none

def namesAnga (q : Span) := anga q.left q.right == some q.proposed

def angaSpec (q : Span) : Prop :=
  q.proposed ≠ [] ∧ ∃ pre aff, q.left = pre ++ q.proposed ∧
    q.right = .prescription aff pre.length false

theorem span_iff (xs : List Part) (i : Nat) (k : Kind) (ys : List Part) :
    anga xs (.prescription k i false) = some ys ↔
    ys ≠ [] ∧ ∃ pre, xs = pre ++ ys ∧ i = pre.length := by
  constructor
  · intro h
    have hn : xs.drop i ≠ [] := by
      intro he
      simp [anga, he] at h
    have he : xs.drop i = ys := by
      cases hd : xs.drop i <;> simp_all [anga]
    have bound : i ≤ xs.length := by
      have lt : i < xs.length := by simpa using hn
      exact Nat.le_of_lt lt
    subst ys
    exact ⟨hn, xs.take i, (List.take_append_drop i xs).symm, by simp [Nat.min_eq_left bound]⟩
  · rintro ⟨hn,pre,rfl,rfl⟩
    cases ys <;> simp_all [anga, List.drop_left]

def future : Span :=
  let base : List Part := [.material "kṛ",.material "iṭ",.affix (.other "sya")]
  ⟨.material "pra" :: base, .prescription (.ting 7) 1 false, base⟩

-- coverage: 1.4.13 | exactAnga | Aṅga for an overt prescribed affix extends from the start of its licensing operand through all intervening pieces.
-- reading: 1.4.13 | exactAnga | Kāśikā tadādi including intervening suffixes and augments, excluding mere adjacency and lopped target affixes | Ordered morphological pieces, occurrence of the prescription, its licensing start and elision history | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.13.htm
theorem exactAnga : RuleExact "1.4.13" namesAnga angaSpec := by
  refine ⟨?_, ⟨future, by decide⟩,
    ⟨{future with proposed := [.material "kṛ"]},by decide⟩⟩
  rintro ⟨xs,r,ys⟩
  cases r with
  | neighbour p => simp [namesAnga, angaSpec, anga]
  | prescription k i v =>
    cases v
    · simp [namesAnga, angaSpec, span_iff]
    · simp [namesAnga, angaSpec, anga]

def word (parts : List Part) : Bool :=
  match parts.getLast? with
    | some (.affix (.sup _)) | some (.affix (.ting _)) => true
    | _ => false

def wordSpec (parts : List Part) :=
  (∃ pre i, parts = pre ++ [.affix (.sup i)]) ∨
  (∃ pre i, parts = pre ++ [.affix (.ting i)])

-- coverage: 1.4.14 | exactWord | A grouped expression receives pada by this step exactly when it ends in one of the twenty-one suP or eighteen tiṅ occurrences.
-- reading: 1.4.14 | exactWord | Kāśikā reads both pratyāhāras as specifying the final constituent, prior to 15 | Whole grouped sequence and effective morphological suffix identities after applicable retention rules | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.14.htm
theorem exactWord : RuleExact "1.4.14" word wordSpec := by
  refine ⟨?_, ⟨[.material "paṭha",.affix (.ting 2)],by decide⟩,
    ⟨[.affix (.sup 1),.material "tara"],by decide⟩⟩
  intro xs
  have ex (f : B018.Sup → Part) :
      (∃ pre i, xs = pre ++ [f i]) ↔ ∃ i, xs.getLast? = some (f i) := by
    rw [exists_comm]; simp [List.getLast?_eq_some_iff]
  have et (f : B018.Ting → Part) :
      (∃ pre i, xs = pre ++ [f i]) ↔ ∃ i, xs.getLast? = some (f i) := by
    rw [exists_comm]; simp [List.getLast?_eq_some_iff]
  rw [wordSpec, ex (fun i => .affix (.sup i)), et (fun i => .affix (.ting i))]
  unfold word
  cases xs.getLast? with
  | none => simp
  | some p =>
    cases p with
    | material _ => simp
    | affix k => cases k <;> simp

/-!
## Boundaries before suffixes

The input separates the last segment of the host, the first operative
sound of the suffix, and all its it markers. A śit affix need not be
sit. The supplied morphological class of the occurrence is exhaustive
at the granularity relevant to the rules. For 15, the kya analysis
includes the underlying nominal ending of the base. For 17–19, svādi
runs from the first su through kap inclusive. Sarvanāmasthāna is a
previous designation, not a spelling test. We compute the 17 proposal
before 18, honour the anticipatory exception in 16 at 18, and isolate
19's own contribution for the possessive sense. Supplementary
vārttikas on 18 and the Vedic exceptions of 20 are separate steps.
-/

inductive Family where
  | kyac | kyang | kyash
  | sup (index : B018.Sup)
  | afterSupThroughKap (identifier : String)
  | outside (identifier : String)
  deriving DecidableEq

inductive Use where
  | has | locatedIn | other
  deriving DecidableEq

/-- The two positive values distinguish tad asya asti and tad asmin
asti in the matup domain, independently of the suffix spelling.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.94.htm -/
structure Suffix where
  family : Family
  onset : Sound
  markers : List Sound := []
  sarvanamasthana : Bool := false
  sense : Use := .other

inductive Title where
  | pada | noPada | bha
  deriving DecidableEq

structure Edge where
  left : List Sound
  after : Option Suffix
  requested : Title

/-- An absent suffix is distinct from one with no markers. -/
def classify (test : List Sound → Suffix → Option Title) (e : Edge) : Bool :=
  (e.after.bind (test e.left)) == some e.requested

private theorem classified (test : List Sound → Suffix → Option Title) (e : Edge) :
    classify test e = true ↔ ∃ a, e.after = some a ∧ test e.left a = some e.requested := by
  cases h : e.after <;> simp [classify,h]

def kya (xs : List Sound) (a : Suffix) : Option Title :=
  match a.family with
  | .kyac | .kyang | .kyash =>
    some (if xs.getLast? == some .n then .pada else .noPada)
  | _ => none

def kyaSpec (e : Edge) :=
  ∃ a, e.after = some a ∧
    (a.family = .kyac ∨ a.family = .kyang ∨ a.family = .kyash) ∧
    ((e.requested = .pada ∧ ∃ pre, e.left = pre ++ [.n]) ∨
     (e.requested = .noPada ∧ ∀ pre, e.left ≠ pre ++ [.n]))

-- coverage: 1.4.15 | exactKya | Before kyac, kyaṅ and kyaṣ the base retains pada exactly with final n. Otherwise this restriction bars it.
-- reading: 1.4.15 | exactKya | Kāśikā and Nyāsa take this as a restriction on the suP-derived pada prior to the kya suffixes | Base sounds before n deletion, and a following affix analysed with its required nominal base | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.15.htm
theorem exactKya : RuleExact "1.4.15" (classify kya) kyaSpec := by
  refine ⟨?_, ⟨⟨[.r,.a,.j,.a,.n],some {family := .kyac, onset := .y},.pada⟩,by decide⟩,
    ⟨⟨[.v,.a,.c],some {family := .kyac, onset := .y},.pada⟩,by decide⟩⟩
  intro e
  rw [classified, kyaSpec]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  cases h : a.family <;> simp [kya,h]
  all_goals
    by_cases m : e.left.getLast? = some .n
    · have ex := List.getLast?_eq_some_iff.mp m
      simp [m,ex,← not_exists,eq_comm]
    · have ex := mt List.getLast?_eq_some_iff.mpr m
      simp [m,ex,← not_exists,eq_comm]

def sit (_ : List Sound) (a : Suffix) : Option Title :=
  if a.markers.contains .s then some .pada else none

def sitSpec (e : Edge) :=
  ∃ a, e.after = some a ∧ .s ∈ a.markers ∧ e.requested = .pada

def yus : Edge :=
  ⟨[.u,.r,.«ṇ»,.a], some {family := .afterSupThroughKap "yus", onset := .y, markers := [.s], sense := .has}, .pada⟩

-- coverage: 1.4.16 | exactSit | A dental s marker on the following suffix gives pada to the preceding expression even at a y or vowel boundary.
-- reading: 1.4.16 | exactSit | Kāśikā purastādapavāda to 18, using the marker independently of overt initial | Actual affix and its it markers, distinct from the surviving sounds | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.16.htm
theorem exactSit : RuleExact "1.4.16" (classify sit) sitSpec := by
  refine ⟨?_, ⟨yus, by decide⟩, ⟨{yus with requested := .bha},by decide⟩⟩
  intro e
  rw [classified, sitSpec]
  apply exists_congr
  intro a
  by_cases h : Sound.s ∈ a.markers <;> simp [sit,h,eq_comm]

def svadi (_ : List Sound) (a : Suffix) : Option Title :=
  if a.sarvanamasthana then none
  else match a.family with
    | .sup _ | .afterSupThroughKap _ => some .pada
    | _ => none

def normal (a : Suffix) :=
  ((∃ i, a.family = .sup i) ∨ (∃ key, a.family = .afterSupThroughKap key)) ∧
    a.sarvanamasthana = false

private theorem svadi_eq (xs : List Sound) (a : Suffix) :
    (svadi xs a = some .pada ↔ normal a) ∧
    (svadi xs a = none ↔ ¬normal a) := by
  cases h : a.family <;> cases g : a.sarvanamasthana <;> simp [svadi,normal,h,g]

def svadiSpec (e : Edge) :=
  ∃ a, e.after = some a ∧ normal a ∧ e.requested = .pada

-- coverage: 1.4.17 | exactSvadi | Before the bha exception, all suffixes from su through kap other than sarvanāmasthāna propose pada on the preceding expression.
-- reading: 1.4.17 | exactSvadi | Nyāsa and Laghu 164 take the opening su as nominative singular and the endpoint as kap, with local exclusion only | Full suffix-family origin and the prior sarvanāmasthāna designation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.17.htm
theorem exactSvadi : RuleExact "1.4.17" (classify svadi) svadiSpec := by
  refine ⟨?_, ⟨⟨[.n],some {family := .sup 7,onset := .bh},.pada⟩,by decide⟩,
    ⟨⟨[.n],some {family := .sup 1,onset := .au,sarvanamasthana := true},.pada⟩,by decide⟩⟩
  intro e
  rw [classified, svadiSpec]
  apply exists_congr
  intro a
  by_cases h : normal a
  · simp [h,(svadi_eq e.left a).1.mpr h,eq_comm]
  · simp [h,(svadi_eq e.left a).2.mpr h]

def bha (xs : List Sound) (a : Suffix) : Option Title :=
  match sit xs a, svadi xs a with
  | none, some .pada =>
    if a.onset == .y || vowel a.onset then some .bha else none
  | _, _ => none

def bhaSpec (e : Edge) :=
  ∃ a, e.after = some a ∧ normal a ∧ .s ∉ a.markers ∧
    (a.onset = .y ∨ a.onset ∉ decode .h 14) ∧ e.requested = .bha

-- coverage: 1.4.18 | exactBha | The y or vowel onset replaces the ordinary svādi proposal by bha while respecting the sit exception.
-- reading: 1.4.18 | exactBha | Kāśikā yaci with svādi and asarvanāmasthāna retained and the earlier sit exception, before separate vārttikas | Operative onset after marker removal, marker list, svādi origin and sarvanāmasthāna status | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.18.htm
theorem exactBha : RuleExact "1.4.18" (classify bha) bhaSpec := by
  refine ⟨?_, ⟨⟨[.g,.a],some {family := .afterSupThroughKap "yañ",onset := .y},.bha⟩,by decide⟩,
    ⟨{yus with requested := .bha},by decide⟩⟩
  intro e
  rw [classified, bhaSpec]
  apply exists_congr
  intro a
  by_cases h : normal a
  · by_cases hs : Sound.s ∈ a.markers <;>
      simp [h,hs,bha,sit,(svadi_eq e.left a).1.mpr h,vowel_iff,eq_comm (a := Title.bha)]
  · by_cases hs : Sound.s ∈ a.markers <;>
      simp [h,hs,bha,sit,(svadi_eq e.left a).2.mpr h]

def mat (xs : List Sound) (a : Suffix) : Option Title :=
  if a.sense == .other then none
  else if [some Sound.t,some .s].contains xs.getLast? then some .bha else none

def matSpec (e : Edge) :=
  ∃ a, e.after = some a ∧ (a.sense = .has ∨ a.sense = .locatedIn) ∧
    ((∃ p, e.left = p ++ [.t]) ∨ (∃ p, e.left = p ++ [.s])) ∧ e.requested = .bha

-- coverage: 1.4.19 | exactMat | A base ending in dental t or s receives a bha proposal before a suffix used in the matup sense.
-- reading: 1.4.19 | exactMat | Kāśikā supplies bha before any matvartha affix, including the non-y and consonant-initial examples | Final sounds of the operand and independently interpreted sense of the following affix | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.19.htm
theorem exactMat : RuleExact "1.4.19" (classify mat) matSpec := by
  let a : Suffix := {family := .afterSupThroughKap "matup", onset := .m, sense := .has}
  refine ⟨?_, ⟨⟨[.v,.i,.d,.y,.u,.t],some a,.bha⟩,by decide⟩,
    ⟨⟨[.t,.a,.k,.«ṣ»,.a,.n],some a,.bha⟩,by decide⟩⟩
  intro e
  rw [classified, matSpec]
  apply exists_congr
  intro a
  cases m : a.sense <;>
    simp [mat,m,← List.getLast?_eq_some_iff,eq_comm (a := Title.bha)]

/-!
## Number meaning for all nominal and verbal triplets

Number is the quantity *to be expressed by this ending*, before any
distinct usage rule prescribes a different number. The column does
not count the other participants in a sentence. A missing count
covers a numberless analysis, for which these two rules give no
proposal and make no prohibition against the general endings.
-/

inductive Row where
  | nominal (caseIndex : Fin 7)
  | verbal (voice : B018.Pada) (person : B018.Person)
  deriving DecidableEq

def cell : Row → B018.Vacana → Kind
  | .nominal c, n => .sup (B018.selectSup c n)
  | .verbal p h, n => .ting (B018.selectTing p h n)

structure Counting where
  row : Row
  count : Option Nat
  offered : Kind

def chooseCell (r : Row) (k : Nat) : Option Kind :=
  B014.select (cell r .eka, cell r .dvi, cell r .bahu) k

def many (q : Counting) : Bool :=
  let hit := q.count.bind (chooseCell q.row)
  hit == some q.offered && q.offered == cell q.row .bahu

def few (q : Counting) : Bool :=
  let hit := q.count.bind (chooseCell q.row)
  hit == some q.offered && q.offered != cell q.row .bahu

def manySpec (q : Counting) : Prop :=
  (∃ k, q.count = some k ∧ 3 ≤ k) ∧ q.offered = cell q.row .bahu

def fewSpec (q : Counting) : Prop :=
  (q.count = some 2 ∧ q.offered = cell q.row .dvi) ∨
  (q.count = some 1 ∧ q.offered = cell q.row .eka)

theorem distinct_cells (r : Row) :
    cell r .eka ≠ cell r .bahu ∧ cell r .dvi ≠ cell r .bahu := by
  cases r with
  | nominal i => revert i; decide
  | verbal p h => cases p <;> cases h <;> decide

theorem selected (r : Row) (n : Nat) (a : Kind) :
    chooseCell r n = some a ↔
    (n = 1 ∧ cell r .eka = a) ∨ (n = 2 ∧ cell r .dvi = a) ∨
    (3 ≤ n ∧ cell r .bahu = a) := by
  unfold chooseCell B014.select
  rw [← B014.pluralColumn, ← (B014.smallerColumns n).1, ← (B014.smallerColumns n).2]
  cases B014.column n with
  | none => simp
  | some c => cases c <;> simp

-- coverage: 1.4.21 | exactMany | A count of at least three licenses exactly the plural occurrence in every supplied nominal or verbal row.
-- reading: 1.4.21 | exactMany | Kāśikā restricts the number instruction to a count-bearing meaning, prior to special uses | Intended count if present and one of the seven suP or six tiṅ triplets | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.21.htm
-- connects: Panini.Batch.B014 | Panini.Batch.B018 | exactMany | The cardinal selector and the underlying grammatical slot index agree on the entire plural column.
theorem exactMany : RuleExact "1.4.21" many manySpec := by
  refine ⟨?_, ⟨⟨.nominal 0,some 3,.sup 2⟩,by decide⟩,
    ⟨⟨.nominal 0,none,.sup 2⟩,by decide⟩⟩
  intro q
  cases h : q.count with
  | none => simp [many, manySpec, h]
  | some k =>
    by_cases he : q.offered = cell q.row .bahu
    · simp [many, manySpec,h,he,selected,(distinct_cells q.row).1,(distinct_cells q.row).2]
    · simp [many, manySpec,h,he]

-- coverage: 1.4.22 | exactFew | In every suP or tiṅ triplet two licenses only the dual occurrence and one only the singular.
-- reading: 1.4.22 | exactFew | Kāśikā pairs the numbers and the number meanings respectively as a shared assignment | Intended count and selected triplet, with homophonous endings distinguished by position | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.22.htm
-- connects: Panini.Batch.B014 | Panini.Batch.B018 | exactFew | The count selector recovers both indexed nonplural cells in all nominal and verbal rows.
theorem exactFew : RuleExact "1.4.22" few fewSpec := by
  refine ⟨?_, ⟨⟨.verbal .parasmai .prathama,some 2,.ting 1⟩,by decide⟩,
    ⟨⟨.verbal .parasmai .prathama,some 1,.ting 1⟩,by decide⟩⟩
  intro q
  cases h : q.count with
  | none => simp [few, fewSpec, h]
  | some k =>
    by_cases he : q.offered = cell q.row .bahu
    · simp [few, fewSpec,h,he,Ne.symm (distinct_cells q.row).1,Ne.symm (distinct_cells q.row).2]
    · simp [few, fewSpec,h,selected,he,Ne.symm he,eq_comm (a := q.offered),or_comm]

/-!
## Three readings of apādāna

We use the typed relations of B014 on arbitrary participant identifiers.
A fact has a predicate (or a nominal governor) and two directed endpoints.
The pivot is the frightened or protected party, the experiencer for ji,
or the hider. The interpretations of verbs and of the semantic relations
are supplied, but the particular participant to be designated, if any,
is computed. Actual sight is kept separate from the hider's desire.
The 25 and 28 verb classes are by meaning, whereas 26 needs the particular
root ji with parā. The numbered steps do not assign case endings.
-/

structure RoleQuery where
  event : B014.Event Nat
  facts : List (B014.Fact Nat)
  proposed : Nat × B014.Role

def designate (test : B014.Verb → Bool) (q : RoleQuery) :=
  test q.event.verb && (B014.resolve q.event q.facts).contains q.proposed

def danger : B014.Verb → Bool
  | .hazard _ => true
  | _ => false

def endurance : B014.Verb → Bool
  | .ji _ => true
  | _ => false

def concealing (v : B014.Verb) := v == .conceal

def fearSpec (q : RoleQuery) :=
  (q.event.verb = .hazard .fear ∨ q.event.verb = .hazard .protect) ∧
    q.proposed.2 = .apadana ∧
    B014.Fact.mk (.action q.event.token) q.proposed.1 .threatens q.event.pivot ∈ q.facts

def burdenSpec (q : RoleQuery) :=
  q.event.verb = .ji true ∧ q.proposed.2 = .apadana ∧
    B014.Fact.mk (.action q.event.token) q.event.pivot (.experiences false) q.proposed.1 ∈ q.facts

def unseenSpec (q : RoleQuery) :=
  q.event.verb = .conceal ∧ q.proposed.2 = .apadana ∧
    ∃ seen, B014.Fact.mk (.action q.event.token) q.proposed.1
      (.observes true seen) q.event.pivot ∈ q.facts

private theorem dangerFact (i p a : Nat) (v : B014.HazardVerb)
    (r : B014.Role) (f : B014.Fact Nat) :
    B014.assign ⟨i,.hazard v,p⟩ f = some (a,r) ↔
    r = .apadana ∧ f = ⟨.action i,a,.threatens,p⟩ := by
  obtain ⟨h,x,rel,z⟩ := f
  cases rel <;> simp [B014.assign_iff,B014.orientation,B014.designation,
    eq_comm (a := B014.Role.apadana), and_comm, and_assoc, and_left_comm]

private theorem jiFact (i p a : Nat) (para : Bool)
    (r : B014.Role) (f : B014.Fact Nat) :
    B014.assign ⟨i,.ji para,p⟩ f = some (a,r) ↔
    para = true ∧ r = .apadana ∧ f = ⟨.action i,p,.experiences false,a⟩ := by
  obtain ⟨h,x,rel,z⟩ := f
  cases para <;> cases rel with
  | experiences b =>
    cases b <;> simp [B014.assign_iff,B014.orientation,B014.designation,
      eq_comm (a := B014.Role.apadana), and_comm, and_assoc, and_left_comm]
  | _ => simp [B014.assign_iff,B014.orientation]

private theorem hiddenFact (i p a : Nat) (r : B014.Role) (f : B014.Fact Nat) :
    B014.assign ⟨i,.conceal,p⟩ f = some (a,r) ↔ r = .apadana ∧
    ∃ b, f = ⟨.action i,a,.observes true b,p⟩ := by
  obtain ⟨h,x,rel,z⟩ := f
  cases rel with
  | observes avoid seen =>
    cases avoid <;> simp [B014.assign_iff,B014.orientation,B014.designation,
      eq_comm (a := B014.Role.apadana), and_comm, and_assoc, and_left_comm, exists_and_left]
  | _ => simp [B014.assign_iff,B014.orientation]

-- coverage: 1.4.25 | exactDanger | The cause of fear receives apādāna in either the fearing or protecting construction. A mere location fails.
-- reading: 1.4.25 | exactDanger | Kāśikā on the two semantic verb classes with a cause of danger related to the same action | Directed semantic facts and pivot identifying the frightened or protected participant | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.25.htm
theorem exactDanger : RuleExact "1.4.25" (designate danger) fearSpec := by
  let q : RoleQuery := ⟨⟨1,.hazard .protect,2⟩,[⟨.action 1,3,.threatens,2⟩],(3,.apadana)⟩
  refine ⟨?_,⟨q,by decide⟩,⟨{q with facts := [⟨.action 1,3,.locatedAt,2⟩]},by decide⟩⟩
  rintro ⟨⟨i,v,p⟩,fs,a,r⟩
  cases v with
  | hazard b =>
    cases b <;> simp [designate,danger,fearSpec,B014.resolve,dangerFact,and_comm,and_assoc,and_left_comm]
  | _ => simp [designate,danger,fearSpec]

-- coverage: 1.4.26 | exactBurden | With parā and ji the experience that cannot be endured receives apādāna, excluding the defeated opponent.
-- reading: 1.4.26 | exactBurden | Kāśikā distinguishes the named prefixed root from general defeat and requires inability to endure | Segmented root with prefix, experiencer and event-indexed relations | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.26.htm
theorem exactBurden : RuleExact "1.4.26" (designate endurance) burdenSpec := by
  let q : RoleQuery := ⟨⟨1,.ji true,2⟩,[⟨.action 1,2,.experiences false,3⟩],(3,.apadana)⟩
  refine ⟨?_,⟨q,by decide⟩,⟨{q with facts := [⟨.action 1,2,.defeats,3⟩]},by decide⟩⟩
  rintro ⟨⟨i,v,p⟩,fs,a,r⟩
  cases v with
  | ji b =>
    cases b <;> simp [designate,endurance,burdenSpec,B014.resolve,jiFact,and_comm,and_assoc,and_left_comm]
  | _ => simp [designate,endurance,burdenSpec]

-- coverage: 1.4.28 | exactHidden | Concealment selects the intended avoided observer as apādāna whether or not the hiding succeeds.
-- reading: 1.4.28 | exactHidden | Kāśikā on the hider's wish to go unseen by a particular observer, preserving the actual sight distinction | Concealment predicate, hider and directed perception facts linked to the event | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.28.htm
theorem exactHidden : RuleExact "1.4.28" (designate concealing) unseenSpec := by
  let q : RoleQuery := ⟨⟨1,.conceal,2⟩,[⟨.action 1,3,.observes true true,2⟩],(3,.apadana)⟩
  refine ⟨?_,⟨q,by decide⟩,⟨{q with facts := [⟨.action 1,3,.observes false false,2⟩]},by decide⟩⟩
  rintro ⟨⟨i,v,p⟩,fs,a,r⟩
  by_cases hv : v = .conceal
  · subst v
    simp [designate,concealing,unseenSpec,B014.resolve,hiddenFact,and_assoc,
      and_or_left,exists_or,and_comm,and_left_comm,or_and_right]
  · simp [designate,concealing,unseenSpec,hv]

end Panini.Certified.Bases
