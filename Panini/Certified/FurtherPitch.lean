import Panini.RuleExact
import Panini.Certified.CompoundPitch
import Panini.Certified.CompoundScope

/-!
# Further compound accent decisions

The Sanskrit readings and examples refer to the individual rules in
Vāmana's Kāśikā (Puṣpā)
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/ .

The local operation is on an analysed compound, before the junction
of vowels and recitational changes. Member identity is a canonical
lexical key in IAST. Independent morphology and meaning, including
compound licensing, are inputs. The imported accent operations use
one slot per vowel. They compare a proposed entire primary contour
with a generated one, retaining pitch quality where required. All
other slots are low. Each decision gives the named rule's own
contribution before priority against other rules unless specified.
-/

namespace Panini.Certified.FurtherPitch

open CompoundPitch

/-! ## Two headings with different scopes

64 has *two* lifetimes. Its initial position stops before 92 but
udātta continues into the next two sections. At 92 the instruction
anta comes in for the remaining first-member rules, before 111
changes the target. This is the inherited instruction delivered
to a position in the text, including before any local exception or
reinterpretation there, e.g. the penultimate specification at 83.
The inherited member, the pitch and its position can be supplied
by separate rules.
-/

inductive Direction where
  | initial | final | udatta | other (key : String)
  deriving DecidableEq

structure Transfer where
  chapter : Nat := 6
  quarter : Nat := 2
  toRule : Nat
  given : List Direction := []
  result : List Direction

def send (instructions : Nat → List Direction) (t : Transfer) :=
  let additions := instructions t.toRule
  t.chapter == 6 && t.quarter == 2 && !additions.isEmpty &&
    t.result == t.given ++ additions

def initialHigh (j : Nat) : List Direction :=
  if (List.range' 65 27).contains j then [.initial,.udatta]
  else if (List.range' 92 45).contains j then [.udatta]
  else []

def InitialHigh (t : Transfer) := t.chapter = 6 ∧ t.quarter = 2 ∧
  ((64 < t.toRule ∧ t.toRule < 92 ∧
    t.result.reverse = .udatta :: .initial :: t.given.reverse) ∨
   (92 ≤ t.toRule ∧ t.toRule < 137 ∧ t.result.reverse = .udatta :: t.given.reverse))

theorem reverse_test (xs ys : List Direction) :
    xs.reverse = ys.reverse ↔ xs = ys := by
  constructor
  · intro h
    simpa using congrArg List.reverse h
  · rintro rfl
    rfl

-- coverage: 6.2.64 | exactInitialHigh | Transmit initial position through 91 and udātta through 136, preserving prior instructions.
-- reading: 6.2.64 | exactInitialHigh | Kāśikā explicitly distinguishes the two scopes ending before 92 and 137, prior to local refinements. | Full recipient address, prior instructions and proposed augmented instructions. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactInitialHigh : RuleExact "6.2.64" (send initialHigh) InitialHigh := by
  refine ⟨?_, ⟨{toRule := 92, result := [.udatta]}, by decide⟩,
    ⟨{toRule := 92, result := [.initial,.udatta]}, by decide⟩⟩
  intro t
  have rev (ext : List Direction) :
      t.result.reverse = ext.reverse ++ t.given.reverse ↔ t.result = t.given ++ ext := by
    rw [← List.reverse_append,reverse_test]
  have rs := rev [.initial,.udatta]
  have rt := rev [.udatta]
  simp at rs rt
  have h₁ : t.toRule ∈ List.range' 65 27 ↔ 64 < t.toRule ∧ t.toRule < 92 := by
    rw [List.mem_range'_1]
    omega
  have h₂ : t.toRule ∈ List.range' 92 45 ↔ 92 ≤ t.toRule ∧ t.toRule < 137 := by
    rw [List.mem_range'_1]
  by_cases a : 64 < t.toRule ∧ t.toRule < 92
  · have b : ¬92 ≤ t.toRule := by omega
    simp [send,initialHigh,InitialHigh,h₁,h₂,a,b,rs,and_assoc]
  · by_cases b : 92 ≤ t.toRule ∧ t.toRule < 137 <;>
      simp [send,initialHigh,InitialHigh,h₁,h₂,a,b,rs,rt,and_assoc,← and_assoc]

def lastMemberVowel (j : Nat) : List Direction :=
  if (List.range' 93 18).contains j then [.final] else []

def LastMemberVowel (t : Transfer) :=
  t.chapter = 6 ∧ t.quarter = 2 ∧ 92 < t.toRule ∧ t.toRule < 111 ∧
    t.result.reverse = .final :: t.given.reverse

-- coverage: 6.2.92 | exactLastMemberVowel | Transmit the final position for the accented first member through 110.
-- reading: 6.2.92 | exactLastMemberVowel | Kāśikā takes anta as the new heading under the still active udātta and first-member headings. | Full recipient address, prior instructions and augmented result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactLastMemberVowel : RuleExact "6.2.92" (send lastMemberVowel) LastMemberVowel := by
  refine ⟨?_, ⟨{toRule := 110, given := [.udatta], result := [.udatta,.final]}, by decide⟩,
    ⟨{toRule := 111, given := [.udatta], result := [.udatta,.final]}, by decide⟩⟩
  intro t
  have rev : t.result.reverse = .final :: t.given.reverse ↔ t.result = t.given ++ [.final] := by
    simp
  have h : t.toRule ∈ List.range' 93 18 ↔ 92 < t.toRule ∧ t.toRule < 111 := by
    rw [List.mem_range'_1]
    omega
  by_cases a : 92 < t.toRule ∧ t.toRule < 111 <;>
    simp [send,lastMemberVowel,LastMemberVowel,h,a,rev,← and_assoc]

/-! ## Accent of the first member

The extension to CompoundPitch distinguishes a word for a direction
(also used for time) from an accidental homophone. The grade history
records **actual vṛddhi operations on the second member**, each with
its source address. Other operations are irrelevant here. A lexical
long vowel or vṛddhi from a different section cannot supply 105.
In 109 the input designations are those of the first member's final
segment, including nadī where assigned by the rules of 1.4.
-/

inductive DirectionUse where
  | spatial | temporal | other
  deriving DecidableEq

structure Source where
  chapter : Nat
  quarter : Nat
  rule : Nat

inductive Ending where
  | a | i | u | vocalicR | vocalicL | e | o | ai | au | consonant
  deriving DecidableEq

structure Info where
  b : Boundary
  direction : DirectionUse := .other
  teacherSubordinate : Bool := false
  grades : List Source := []
  lastLabels : List String := []
  lastPhone : Ending := .a
  qualityMeaning : Bool := false
  tatpurusa : Bool := false

structure Claim where
  i : Info
  tones : List Pitch

def propose (g : Info → Bool) (a : Accent) (q : Claim) :=
  applyPitch a false (fun _ => g q.i) ⟨q.i.b,q.tones⟩

def Effect (a : Accent) (q : Claim) := Realizes a q.i.b q.tones

theorem propose_iff (g : Info → Bool) (a : Accent) (q : Claim) :
    propose g a q = true ↔ g q.i = true ∧ Effect a q := by
  simp [propose,applyPitch,options,Effect,realizes_iff]

/-- Witness notation. Widths count vowels **after** the first one
in each lexical member. The primary background here is the ordinary
compound-final accent. -/
private def dim : Beat := ⟨.low,.low⟩
private def member (key : String) (m : Nat) : Member :=
  ⟨key,⟨.high,.low⟩,List.replicate m dim⟩
private def finalWord (key : String) (m : Nat) : Member :=
  match m with
  | 0 => ⟨key,⟨.low,.high⟩,[]⟩
  | n+1 => ⟨key,dim,List.replicate n dim ++ [⟨.low,.high⟩]⟩
private def pair (x : String) (m : Nat) (y : String) (n : Nat) : Boundary :=
  { x := member x m, y := finalWord y n }
private def finalAt (i : Info) : Claim := ⟨i,score i.b .final⟩
private def initialAt (i : Info) : Claim := ⟨i,score i.b .initial⟩

def directional (i : Info) := i.direction != .other
def Directional (i : Info) := i.direction = .spatial ∨ i.direction = .temporal

theorem directional_iff (i : Info) : directional i = true ↔ Directional i := by
  cases h : i.direction <;> simp [directional,Directional,h]

private def east : Info :=
  { b := {pair "pūrva" 1 "pañcāla" 2 with secondSense := .territory}, direction := .spatial }

private def early : Info :=
  { b := {pair "pūrva" 1 "yāyāta" 2 with secondSense := .narrative}, direction := .temporal }

def directionHead (i : Info) :=
  directional i && ([Denotes.village,.territory,.narrative].contains i.b.secondSense ||
    i.b.y.key == "cānarāṭa")

def DirectionHead (q : Claim) :=
  Directional q.i ∧ (q.i.b.secondSense = .village ∨ q.i.b.secondSense = .territory ∨
    q.i.b.secondSense = .narrative ∨ q.i.b.y.key = "cānarāṭa") ∧ Effect .final q

-- coverage: 6.2.103 | exactDirectionHead | Give a directional first word final udātta before a village, territory, narrative or cānarāṭa.
-- reading: 6.2.103 | exactDirectionHead | Kāśikā includes a direction word used of time. The first three heads are semantic classes. | Member keys, vowel slots, candidate contour, directional word use and referent of the second member. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactDirectionHead : RuleExact "6.2.103" (propose directionHead .final) DirectionHead := by
  refine ⟨?_, ⟨finalAt early, by decide⟩, ⟨finalAt {east with direction := .other}, by decide⟩⟩
  intro q
  simp [propose_iff,directionHead,DirectionHead,directional_iff,and_assoc,or_assoc]


private def school : Info :=
  { b := {pair "apara" 2 "pāṇinīya" 3 with secondSense := .student}
    direction := .spatial, teacherSubordinate := true }

def schools (i : Info) :=
  directional i && i.b.secondSense == .student && i.teacherSubordinate

def Schools (q : Claim) :=
  Directional q.i ∧ q.i.b.secondSense = .student ∧ q.i.teacherSubordinate = true ∧ Effect .final q

-- coverage: 6.2.104 | exactSchools | Give a directional first word final udātta before students designated through a teacher.
-- reading: 6.2.104 | exactSchools | Kāśikā excludes generic students and a text bearing the teacher's name. | Member keys, vowel slots, candidate contour, directional use, student sense and subordinate teacher reference. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactSchools : RuleExact "6.2.104" (propose schools .final) Schools := by
  refine ⟨?_, ⟨finalAt school, by decide⟩, ⟨finalAt {school with teacherSubordinate := false}, by decide⟩⟩
  intro q
  simp [propose_iff,schools,Schools,directional_iff,and_assoc,or_assoc]


/-- Puṣpā on 7.3.10 gives the end of the uttarapada heading as
immediately before 7.3.32.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/ -/
def underUttarapada (s : Source) :=
  s.chapter == 7 && s.quarter == 3 && (List.range' 11 21).contains s.rule

theorem underUttarapada_iff (s : Source) : underUttarapada s = true ↔
    s.chapter = 7 ∧ s.quarter = 3 ∧ 10 < s.rule ∧ s.rule < 32 := by
  simp [underUttarapada,List.mem_range'_1,and_assoc]
  omega

private def graded : Info :=
  { b := pair "sarva" 1 "pāñcālaka" 3, grades := [⟨7,3,12⟩] }

def grade (i : Info) :=
  (i.b.x.key == "sarva" || directional i) && i.grades.any underUttarapada

def Grade (q : Claim) :=
  (q.i.b.x.key = "sarva" ∨ Directional q.i) ∧
    (∃ s ∈ q.i.grades, s.chapter = 7 ∧ s.quarter = 3 ∧ 10 < s.rule ∧ s.rule < 32) ∧ Effect .final q

-- coverage: 6.2.105 | exactGrade | Give sarva or a direction word final udātta when second-member vṛddhi comes from the heading of 7.3.10.
-- reading: 6.2.105 | exactGrade | Kāśikā requires actual provenance of the grade and rejects incidental vṛddhi. | Member keys, vowel slots, candidate contour, directional use and source history of vṛddhi on the right. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactGrade : RuleExact "6.2.105" (propose grade .final) Grade := by
  refine ⟨?_, ⟨finalAt graded, by decide⟩, ⟨finalAt {graded with grades := [⟨7,2,117⟩]}, by decide⟩⟩
  intro q
  simp [propose_iff,grade,Grade,directional_iff,underUttarapada_iff,and_assoc,or_assoc]


/-! The heading bahuvrīhi starts in 106. Puṣpā repeats the naming
condition in its gloss on 108. We follow the Bhāṣya's separate use
of the three second members with censure in 108, as in kuṇḍodara
and ghaṭodara. The same passage expressly states the later priority
of 172 for nañ and su. The decision here precedes that arbitration,
as 106 also precedes the later mitra and ajina treatment.
-/

private def nameV : Info :=
  { b := {pair "viśva" 1 "deva" 1 with form := .bahuvrihi, named := true} }

def universal (i : Info) :=
  i.b.form == .bahuvrihi && i.b.x.key == "viśva" && i.b.named

def Universal (q : Claim) :=
  q.i.b.form = .bahuvrihi ∧ q.i.b.x.key = "viśva" ∧ q.i.b.named = true ∧ Effect .final q

-- coverage: 6.2.106 | exactUniversal | Give viśva final udātta as the first member of a bahuvrīhi name.
-- reading: 6.2.106 | exactUniversal | Kāśikā requires both naming and bahuvrīhi. The separate mitra and ajina priority decision follows later. | Member keys, vowel slots, candidate contour, compound type and naming. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactUniversal : RuleExact "6.2.106" (propose universal .final) Universal := by
  refine ⟨?_, ⟨finalAt nameV, by decide⟩, ⟨finalAt {b := {nameV.b with named := false}}, by decide⟩⟩
  intro q
  simp [propose_iff,universal,Universal,and_assoc,or_assoc]


def threeHeads (i : Info) :=
  i.b.form == .bahuvrihi && ["udara","aśva","iṣu"].contains i.b.y.key

def ThreeHeads (i : Info) :=
  i.b.form = .bahuvrihi ∧ (i.b.y.key = "udara" ∨ i.b.y.key = "aśva" ∨ i.b.y.key = "iṣu")

theorem threeHeads_iff (i : Info) : threeHeads i = true ↔ ThreeHeads i := by
  simp [threeHeads,ThreeHeads]

private def belly : Info :=
  { b := {pair "vṛka" 1 "udara" 2 with form := .bahuvrihi, named := true} }

private def insult : Info :=
  { b := {pair "kuṇḍa" 1 "udara" 2 with form := .bahuvrihi, intent := .disparagement} }

def threeNames (i : Info) :=
  threeHeads i && i.b.named

def ThreeNames (q : Claim) :=
  ThreeHeads q.i ∧ q.i.b.named = true ∧ Effect .final q

-- coverage: 6.2.107 | exactThreeNames | Give any first member final udātta in a bahuvrīhi name with udara, aśva or iṣu.
-- reading: 6.2.107 | exactThreeNames | Kāśikā replaces the viśva restriction with the three listed final members while retaining name use. | Member keys, vowel slots, candidate contour, compound type and naming. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactThreeNames : RuleExact "6.2.107" (propose threeNames .final) ThreeNames := by
  refine ⟨?_, ⟨finalAt belly, by decide⟩, ⟨finalAt insult, by decide⟩⟩
  intro q
  simp [propose_iff,threeNames,ThreeNames,threeHeads_iff,and_assoc,or_assoc]

def contempt (i : Info) :=
  threeHeads i && i.b.intent == .disparagement

def Contempt (q : Claim) :=
  ThreeHeads q.i ∧ q.i.b.intent = .disparagement ∧ Effect .final q

-- coverage: 6.2.108 | exactContempt | Give the first member final udātta before udara, aśva or iṣu in a disparaging bahuvrīhi.
-- reading: 6.2.108 | exactContempt | Mahābhāṣya on udarāśveṣuṣu kṣepe as a distinct environment, before the nañ and su override. | Member keys, vowel slots, candidate contour, compound type and speaker's disparaging intent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/mahA-bhAShyam/sarva-prastutiH/6/02/
theorem exactContempt : RuleExact "6.2.108" (propose contempt .final) Contempt := by
  refine ⟨?_, ⟨finalAt insult, by decide⟩, ⟨finalAt belly, by decide⟩⟩
  intro q
  simp [propose_iff,contempt,Contempt,threeHeads_iff,and_assoc,or_assoc]


private def relation : Info :=
  { b := {pair "gārgī" 1 "bandhu" 1 with form := .bahuvrihi}, lastLabels := ["nadī"] }

def kinsman (i : Info) :=
  i.b.form == .bahuvrihi && i.b.y.key == "bandhu" && i.lastLabels.contains "nadī"

def Kinsman (q : Claim) :=
  q.i.b.form = .bahuvrihi ∧ q.i.b.y.key = "bandhu" ∧ "nadī" ∈ q.i.lastLabels ∧ Effect .final q

-- coverage: 6.2.109 | exactKinsman | Give a nadī-final first member final udātta before bandhu in bahuvrīhi.
-- reading: 6.2.109 | exactKinsman | Kāśikā takes nadī as the designation of the ending and retains bahuvrīhi alone. | Member keys, vowel slots, candidate contour, compound type and designations of the first member's final segment. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactKinsman : RuleExact "6.2.109" (propose kinsman .final) Kinsman := by
  refine ⟨?_, ⟨finalAt relation, by decide⟩, ⟨finalAt {b := {pair "brahman" 1 "bandhu" 1 with form := .bahuvrihi}}, by decide⟩⟩
  intro q
  simp [propose_iff,kinsman,Kinsman,and_assoc,or_assoc]

/-! ## Ghoṣādi and arma

For the ghoṣādi inventory use the seventeen numbered entries in
S. C. Vasu, taking the main reading of each variant and identifying
the nominative śilpī by its stem śilpin. His list includes mālā.
The school dropping anivasantaḥ is explicit in both this source
and the Kāśikā. There is no restriction to residence names.
-/

def ghosaHeads :=
  ["ghoṣa","kaṭa","vallabha","hrada","badarī","piṅgala","piśaṅga","mālā",
   "rakṣā","śālā","kūṭa","śālmalī","aśvattha","tṛṇa","śilpin","muni","prekṣā"]

private def habitation : Info :=
  {b := {pair "dākṣi" 1 "ghoṣa" 1 with link := .residence}}

def hamlet (i : Info) :=
  ghosaHeads.contains i.b.y.key

def Hamlet (q : Claim) :=
  (q.i.b.y.key = "ghoṣa" ∨ q.i.b.y.key = "kaṭa" ∨ q.i.b.y.key = "vallabha" ∨
    q.i.b.y.key = "hrada" ∨ q.i.b.y.key = "badarī" ∨ q.i.b.y.key = "piṅgala" ∨
    q.i.b.y.key = "piśaṅga" ∨ q.i.b.y.key = "mālā" ∨ q.i.b.y.key = "rakṣā" ∨
    q.i.b.y.key = "śālā" ∨ q.i.b.y.key = "kūṭa" ∨ q.i.b.y.key = "śālmalī" ∨
    q.i.b.y.key = "aśvattha" ∨ q.i.b.y.key = "tṛṇa" ∨ q.i.b.y.key = "śilpin" ∨
    q.i.b.y.key = "muni" ∨ q.i.b.y.key = "prekṣā") ∧ Effect .initial q

-- coverage: 6.2.85 | exactHamlet | Accent the first vowel before a ghoṣādi second member, including a resident first member.
-- reading: 6.2.85 | exactHamlet | Vasu main numbered inventory, reading vallabha, badarī, rakṣā, śālā and prekṣā, with the school dropping anivasantaḥ. | Member keys, vowel slots, candidate contour, normalized lexical analysis at the boundary. | https://ashtadhyayi.com/sutraani/6/2/85
theorem exactHamlet : RuleExact "6.2.85" (propose hamlet .initial) Hamlet := by
  refine ⟨?_, ⟨initialAt habitation, by decide⟩, ⟨initialAt {b := pair "dākṣi" 1 "grāma" 1}, by decide⟩⟩
  intro q
  simp [propose_iff,hamlet,Hamlet,ghosaHeads,and_assoc,or_assoc]


/-- The input for this accent decision uses the actual original
ending visible to the rule, with the final n still present in
pañcan, even where n-lopa operates in the later text. The .a family
includes a and ā. Mahat and nava denote lexical identities even
when the stem has already been reshaped, as in mahā-.
See the Padamañjarī at
https://sanskritvidya.com/panini/6/2/90 . -/
def arma (i : Info) :=
  i.b.y.key == "arma" && i.lastPhone == .a &&
    [1,2].contains i.b.x.tail.length && !["mahat","nava"].contains i.b.x.key

def Arma (i : Info) :=
  i.b.y.key = "arma" ∧ i.lastPhone = .a ∧
    (i.b.x.all.length = 2 ∨ i.b.x.all.length = 3) ∧ i.b.x.key ≠ "mahat" ∧ i.b.x.key ≠ "nava"

theorem arma_iff (i : Info) : arma i = true ↔ Arma i := by
  simp [arma,Arma,Member.all,and_assoc]

def ArmaAccent (q : Claim) := Arma q.i ∧ Effect .initial q

-- coverage: 6.2.90 | exactArma | Before arma place udātta initially on a two- or three-vowel member ending in a or ā, excluding mahat and nava.
-- reading: 6.2.90 | exactArma | Kāśikā retains the two lexical exclusions of 89 without its geographic restriction. This is prior to 91. | Lexical members, last phoneme before sandhi, original vowel slots and proposed contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactArma : RuleExact "6.2.90" (propose arma .initial) ArmaAccent := by
  refine ⟨?_, ⟨initialAt {b := pair "kukkuṭa" 2 "arma" 1}, by decide⟩,
    ⟨initialAt {b := pair "pañcan" 1 "arma" 1, lastPhone := .consonant}, by decide⟩⟩
  intro q
  simp [propose_iff,arma_iff,ArmaAccent]

/-- Puṣpā explicitly gives the separate madra, aśman and the
conjoined madrāśma (after compound-final formation). This direct
prohibition is keyed by lexical identity, even if for bare aśman
the n independently prevents the previous prescription. There is
no attempt to infer an a-ending for aśman from this prohibition.
The divodāsa Vedic supplement is separate. -/
def excludedArma (i : Info) :=
  i.b.y.key == "arma" &&
    ["bhūta","adhika","saṃjīva","madra","aśman","madrāśma","kajjala"].contains i.b.x.key

def ordinary (b : Boundary) :=
  silence (b.x.all ++ b.y.tail) ++ [.high]

def Ordinary (q : Claim) :=
  ∃ xs, Muted (q.i.b.x.all.length + q.i.b.y.tail.length) xs ∧ q.tones = xs ++ [.high]

theorem ordinary_iff (q : Claim) : Ordinary q ↔ q.tones = ordinary q.i.b := by
  have aux (xs : List Beat) : silence xs = List.replicate xs.length .low := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [silence,List.replicate_succ] at ih ⊢
      exact ih
  unfold Ordinary ordinary
  rw [aux,List.length_append]
  simp [Muted,← List.eq_replicate_iff]

def restore (q : Claim) := excludedArma q.i && q.tones == ordinary q.i.b

def Restore (q : Claim) :=
  q.i.b.y.key = "arma" ∧
    (q.i.b.x.key = "bhūta" ∨ q.i.b.x.key = "adhika" ∨ q.i.b.x.key = "saṃjīva" ∨
     q.i.b.x.key = "madra" ∨ q.i.b.x.key = "aśman" ∨ q.i.b.x.key = "madrāśma" ∨
     q.i.b.x.key = "kajjala") ∧ Ordinary q

private def joinedRock : Info := {b := pair "madrāśma" 2 "arma" 1}

-- coverage: 6.2.91 | exactRestore | Restore compound-final udātta for the seven lexical exclusions before arma.
-- reading: 6.2.91 | exactRestore | Kāśikā takes madrāśma both separately and together, retaining the explicit bare aśman item. | Member keys at the relevant morphological stage, vowel slots and proposed contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactRestore : RuleExact "6.2.91" restore Restore := by
  refine ⟨?_, ⟨⟨joinedRock,[.low,.low,.low,.low,.high]⟩, by decide⟩,
    ⟨initialAt joinedRock, by decide⟩⟩
  intro q
  simp [restore,Restore,excludedArma,ordinary_iff,and_assoc]

/-! ## Gatis and derivative stems

We take a focus in an arbitrarily long chain. The members to its left
are separate. All intervening material on the right belongs to the
accent span of the derivative. A gati link identifies its own verbal
governor. Compare *sam-ud-ā-hṛta*: the chain before ā is harmless,
whereas ud has ā intervening and does not qualify under 49.
A subsequent outer kāraka compound, e.g. dūrād-āgata, is a new step.

A kṛt analysis is supplied only for an actual primary suffix. Its
core is the segmental upadeśa with markers separated, before iṭ,
other augmentations or changes. Thus ktin has ti with markers k
and n, tumun has tum with n, and kvin has v. The technical kṛt key
distinguishes homophones. The spelling of a derivative alone does
not decide any of these features.

See Nyāsa on adjacency, the original t and the simultaneous accents.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.52.htm
-/

structure Krt where
  key : String
  core : String
  markers : List Char

structure Derivation where
  prior : List Member := []
  focus : Member
  ending : Ending := .a
  gatiOf : Option Nat := none
  verbId : Nat := 0
  intervening : List String := []
  root : String
  affix : Option Krt
  meaning : Role := .other
  derivative : Member
  tones : List Pitch

def accompanying (q : Derivation) :=
  q.gatiOf == some q.verbId && q.intervening.isEmpty

def Accompanying (q : Derivation) :=
  q.gatiOf = some q.verbId ∧ q.intervening = []

theorem accompanying_iff (q : Derivation) :
    accompanying q = true ↔ Accompanying q := by
  simp [accompanying,Accompanying]

def entered (q : Derivation) (k : String) :=
  q.affix.any fun a => a.key == k

def Entered (q : Derivation) (k : String) := ∃ a, q.affix = some a ∧ a.key = k

theorem entered_iff (q : Derivation) (k : String) :
    entered q k = true ↔ Entered q k := by
  cases h : q.affix <;> simp [entered,Entered,h]

def voices (q : Derivation) (dual : Bool) :=
  let start := silence (q.prior.flatMap Member.all) ++ q.focus.all.map Beat.lexical
  if dual then start ++ silence q.derivative.tail ++ [.high]
  else start ++ silence q.derivative.all

def Voice (q : Derivation) (dual : Bool) :=
  ∃ l f r, Muted (q.prior.flatMap Member.all).length l ∧
    Copies Beat.lexical q.focus.all f ∧
    (if dual then Muted q.derivative.tail.length r ∧ q.tones = l ++ f ++ r ++ [.high]
     else Muted q.derivative.all.length r ∧ q.tones = l ++ f ++ r)

private theorem copy_eq (xs : List Beat) (ys : List Pitch) :
    Copies Beat.lexical xs ys ↔ ys = xs.map Beat.lexical := by
  induction xs generalizing ys <;> simp_all [Copies]

private theorem low_eq (xs : List Beat) (ys : List Pitch) :
    Muted xs.length ys ↔ ys = silence xs := by
  have h : silence xs = List.replicate xs.length .low := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [silence,List.replicate_succ] at ih ⊢
      exact ih
  rw [h,List.eq_replicate_iff]
  rfl

theorem voice_iff (q : Derivation) (dual : Bool) :
    Voice q dual ↔ q.tones = voices q dual := by
  cases dual <;> simp only [Voice,voices,low_eq,copy_eq] <;> simp

def applyGati (test : Derivation → Bool) (dual : Bool) (q : Derivation) :=
  test q && q.tones == voices q dual

theorem applyGati_iff (test : Derivation → Bool) (dual : Bool) (q : Derivation) :
    applyGati test dual q = true ↔ test q = true ∧ Voice q dual := by
  simp [applyGati,voice_iff]

private def passive : Derivation :=
  { prior := [member "sam" 0,member "ud" 0]
    focus := member "ā" 0
    gatiOf := some 0
    root := "hṛ"
    affix := some ⟨"kta","ta",['k']⟩
    meaning := .object
    derivative := finalWord "hṛta" 1
    tones := [.low,.low,.high,.low,.low] }

def passiveGati (q : Derivation) :=
  accompanying q && entered q "kta" && q.meaning == .object

def PassiveGati (q : Derivation) :=
  Accompanying q ∧ Entered q "kta" ∧ q.meaning = .object ∧ Voice q false

-- coverage: 6.2.49 | exactPassiveGati | Retain the immediately preceding gati before object-denoting kta, silencing earlier members.
-- reading: 6.2.49 | exactPassiveGati | Kāśikā restricts anantara to the actual adjacency, prior to any outer kāraka compound's accent. | Ordered chain and derivative slots, gati relation, gap, affix, participle role and candidate contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactPassiveGati : RuleExact "6.2.49" (applyGati passiveGati false) PassiveGati := by
  refine ⟨?_, ⟨passive,by decide⟩, ⟨{passive with meaning := .agent},by decide⟩⟩
  intro q
  simp [applyGati_iff,passiveGati,PassiveGati,accompanying_iff,entered_iff,and_assoc]

example : applyGati passiveGati false
    {passive with prior := [member "sam" 0], focus := member "ud" 0, intervening := ["ā"],
                  derivative := finalWord "āhṛta" 2, tones := [.low,.high,.low,.low,.low]} =
    false := by decide

def markedT (q : Derivation) :=
  accompanying q && q.affix.any fun a =>
    a.core.toList.head? == some 't' && a.markers.contains 'n' && a.core != "tu"

def MarkedT (q : Derivation) :=
  Accompanying q ∧
    (∃ a t, q.affix = some a ∧ a.core.toList = 't' :: t ∧ 'n' ∈ a.markers ∧
      a.core ≠ "tu") ∧ Voice q false

private def speak : Derivation :=
  { focus := member "pra" 0, gatiOf := some 0, root := "lap"
    affix := some ⟨"tumun","tum",['n']⟩
    derivative := finalWord "lapitum" 2, tones := [.high,.low,.low,.low] }

-- coverage: 6.2.50 | exactMarkedT | Retain adjacent gati before a nit kṛt with original t-initial core, excluding tu.
-- reading: 6.2.50 | exactMarkedT | Kāśikā and Nyāsa take t at instruction before iṭ. This includes tumun and ktin while excluding tun and tṛc. | Chain, gati relation, gap, primary suffix core and markers, full vowel slots and proposed contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactMarkedT : RuleExact "6.2.50" (applyGati markedT false) MarkedT := by
  refine ⟨?_, ⟨speak,by decide⟩,
    ⟨{speak with focus := member "ā" 0, root := "gam", affix := some ⟨"tun","tu",['n']⟩,
                 derivative := finalWord "gantu" 1, tones := [.high,.low,.low]},by decide⟩⟩
  intro q
  cases h : q.affix with
  | none => simp [MarkedT,markedT,applyGati_iff,h]
  | some a =>
    cases e : a.core.data <;>
      simp [MarkedT,markedT,applyGati_iff,accompanying_iff,h,e,and_assoc]

def twoPeaks (q : Derivation) := accompanying q && entered q "tavai"

def TwoPeaks (q : Derivation) := Accompanying q ∧ Entered q "tavai" ∧ Voice q true

private def spread : Derivation :=
  { focus := member "pari" 1, ending := .i, gatiOf := some 0, root := "stṛ"
    affix := some ⟨"tavai","tavai",[]⟩, derivative := finalWord "staritavai" 3
    tones := [.high,.low,.low,.low,.low,.high] }

-- coverage: 6.2.51 | exactTwoPeaks | With tavai retain the adjacent gati and assign final udātta to the derivative simultaneously.
-- reading: 6.2.51 | exactTwoPeaks | Kāśikā and Nyāsa take yugapat to require both accents on one reading. Vedic suffix licensing is upstream. | Gati relation, chain, gap, suffix identity, constituent slots through tavai and proposed contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactTwoPeaks : RuleExact "6.2.51" (applyGati twoPeaks true) TwoPeaks := by
  refine ⟨?_, ⟨spread,by decide⟩, ⟨{spread with tones := voices spread false},by decide⟩⟩
  intro q
  simp [applyGati_iff,twoPeaks,TwoPeaks,accompanying_iff,entered_iff,and_assoc]

/-- For 52 and 53 the environment is añc with the v suffix. A v
which has already undergone deletion still counts. The distinction
of ik concerns the original last sound of the gati in all quantities.
No separate adjacency requirement is inherited in these two rules. -/
def turn (q : Derivation) :=
  q.gatiOf == some q.verbId && q.root == "añc" && q.affix.any (fun k => k.core == "v")

def Turn (q : Derivation) :=
  q.gatiOf = some q.verbId ∧ q.root = "añc" ∧ ∃ a, q.affix = some a ∧ a.core = "v"

theorem turn_iff (q : Derivation) : turn q = true ↔ Turn q := by
  cases h : q.affix <;> simp [turn,Turn,h,and_assoc]

def turnOther (q : Derivation) :=
  turn q && ![Ending.i,.u,.vocalicR,.vocalicL].contains q.ending

def TurnOther (q : Derivation) :=
  Turn q ∧ q.ending ≠ .i ∧ q.ending ≠ .u ∧ q.ending ≠ .vocalicR ∧
    q.ending ≠ .vocalicL ∧ Voice q false

private def bent : Derivation :=
  { focus := member "parā" 1, gatiOf := some 0, root := "añc"
    affix := some ⟨"kvin","v",['k','i','n']⟩
    derivative := finalWord "añc" 0, tones := [.high,.low,.low] }

private def opposite : Derivation := {bent with focus := member "prati" 1, ending := .i}

-- coverage: 6.2.52 | exactTurnOther | Retain a non-ik-final gati with añc bearing the v suffix.
-- reading: 6.2.52 | exactTurnOther | Kāśikā and Nyāsa identify the v of kvin. The retention precedes vowel merger and later pitch changes. | Linked gati, original ending family, root and kṛt core, full vowel slots and proposed contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactTurnOther : RuleExact "6.2.52" (applyGati turnOther false) TurnOther := by
  refine ⟨?_, ⟨bent,by decide⟩, ⟨opposite,by decide⟩⟩
  intro q
  simp [applyGati_iff,turnOther,TurnOther,turn_iff,and_assoc]

def turnAlso (q : Derivation) := turn q && ["ni","adhi"].contains q.focus.key

def TurnAlso (q : Derivation) :=
  Turn q ∧ (q.focus.key = "ni" ∨ q.focus.key = "adhi") ∧ Voice q false

-- coverage: 6.2.53 | exactTurnAlso | Add ni and adhi to the gati retention before añc with the v suffix.
-- reading: 6.2.53 | exactTurnAlso | Kāśikā adds these two ik-final preverbs. Svarita resulting from later gliding is a separate operation. | Linked gati and lexical identity, root, affix, slots before gliding and proposed contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactTurnAlso : RuleExact "6.2.53" (applyGati turnAlso false) TurnAlso := by
  refine ⟨?_, ⟨{opposite with focus := member "adhi" 1},by decide⟩, ⟨opposite,by decide⟩⟩
  intro q
  simp [applyGati_iff,turnAlso,TurnAlso,turn_iff,and_assoc]

/-! ## The optional treatment of īṣad

Nyāsa discusses 54 at the end of the page for 53. It gives ordinary
compound-final udātta on declining retention and distinguishes
īṣad-bheda and īṣat-kara with the prevailing kṛt accent.
We make the 2.2.7 environment explicit. The secondAffix field here
records any terminal kṛt suffix, with .none for underived adjectives
such as pīta on the Nyāsa reading. A sound-alike verbal derivative
has a separate analysis.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.53.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.7.htm
-/

def slight (q : Claim) :=
  let d := q.i.b
  q.i.tatpurusa && d.x.key == "īṣad" && q.i.qualityMeaning && d.secondAffix == .none &&
    [score d .lexical,ordinary d].contains q.tones

def Slight (q : Claim) :=
  q.i.tatpurusa = true ∧ q.i.b.x.key = "īṣad" ∧ q.i.qualityMeaning = true ∧
    q.i.b.secondAffix = .none ∧ (Effect .lexical q ∨ Ordinary q)

private def degree : Info :=
  { b := {pair "īṣad" 1 "kaḍāra" 2 with x := ⟨"īṣad",dim,[⟨.high,.low⟩]⟩}
    tatpurusa := true, qualityMeaning := true }

-- coverage: 6.2.54 | exactSlight | Allow the first pitch or the final compound pitch for īṣad with a non-kṛt quality adjective.
-- reading: 6.2.54 | exactSlight | Kāśikā and Nyāsa take the 2.2.7 construction, after distinguishing derivatives with prevailing kṛt accent. | Tatpuruṣa, lexical members, adjective meaning, terminal kṛt history if any, slot pitches and proposed contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactSlight : RuleExact "6.2.54" slight Slight := by
  refine ⟨?_, ⟨⟨degree,[.low,.high,.low,.low,.low]⟩,by decide⟩,
    ⟨⟨{degree with b := {degree.b with secondAffix := .kta}},
      [.low,.high,.low,.low,.low]⟩,by decide⟩⟩
  intro q
  simp [slight,Slight,Effect,realizes_iff,ordinary_iff,and_assoc]

example : slight ⟨degree,[.low,.low,.low,.low,.high]⟩ = true ∧
    slight ⟨degree,[.low,.low,.high,.low,.low]⟩ = false := by decide

/-! ## Yuktārohi and the pātresamita cross-reference

The sixteen explicitly cited entries have the conventional citation
labels of the Puṣpā reading (including grāmagodhuk and ekaśitipāt).
A label identifies a whole lexical compound across later inflection.
The first six illustrate the ṇini operation of 79 on this reading,
without excluding other applications of that rule.

Gaṇasūtra 174 expressly includes the pātresamita group of 2.1.48.
Here we re-run the lexical formation test at the same whole key,
using its normalized stem convention for that group and the same
interpretation of kṣepa. The open class admits further independently
attested lexical entries. Its published inventory and the restriction
on further compounding are part of CompoundScope.bowl.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
-/

structure Citation where
  whole : String
  moreReproaches : List String := []
  claim : Claim

def earlierFormation (c : Citation) : CompoundScope.Lexical :=
  { token := 0, key := c.whole, focus := .other
    disparaging := c.claim.i.b.intent == .disparagement, additional := c.moreReproaches
    proposed := ⟨0,c.whole,.tatpurusa,false⟩ }

def reproachEntry (c : Citation) :=
  c.claim.i.tatpurusa && CompoundScope.bowl (earlierFormation c)

def ReproachEntry (c : Citation) :=
  c.claim.i.tatpurusa = true ∧ c.claim.i.b.intent = .disparagement ∧
    (c.whole ∈ CompoundScope.reproaches ∨ c.whole ∈ c.moreReproaches)

theorem reproachEntry_iff (c : Citation) : reproachEntry c = true ↔ ReproachEntry c := by
  unfold reproachEntry
  rw [Bool.and_eq_true,CompoundScope.exactBowl.iff_spec]
  simp only [ReproachEntry,CompoundScope.bowlSpec,CompoundScope.fixedAs,earlierFormation,
    beq_iff_eq,and_true]

def yuktarohi := ["yuktārohī","āgatarohī","āgatayodhī","āgatavañcī","āgatanardī",
  "āgataprahārī","āgatamatsyā","kṣīrahotā","bhaginībhartā","grāmagodhuk",
  "aśvatrirātraḥ","gargatrirātraḥ","vyuṣṭatrirātraḥ","śaṇapādaḥ","samapādaḥ","ekaśitipāt"]

def rider (c : Citation) :=
  propose (fun _ => yuktarohi.contains c.whole || reproachEntry c) .initial c.claim

def Rider (c : Citation) :=
  (c.whole = "yuktārohī" ∨ c.whole = "āgatarohī" ∨ c.whole = "āgatayodhī" ∨
    c.whole = "āgatavañcī" ∨ c.whole = "āgatanardī" ∨ c.whole = "āgataprahārī" ∨
    c.whole = "āgatamatsyā" ∨ c.whole = "kṣīrahotā" ∨ c.whole = "bhaginībhartā" ∨
    c.whole = "grāmagodhuk" ∨ c.whole = "aśvatrirātraḥ" ∨ c.whole = "gargatrirātraḥ" ∨
    c.whole = "vyuṣṭatrirātraḥ" ∨ c.whole = "śaṇapādaḥ" ∨ c.whole = "samapādaḥ" ∨
    c.whole = "ekaśitipāt" ∨ ReproachEntry c) ∧ Effect .initial c.claim

private def atDish (k : Intent) : Citation :=
  { whole := "pātresamita"
    claim := initialAt {b := {pair "pātre" 1 "samita" 2 with intent := k}, tatpurusa := true} }

-- coverage: 6.2.81 | exactRider | Assign initial udātta to yuktārohi compounds and the independently recognized pātresamita compounds.
-- reading: 6.2.81 | exactRider | Puṣpā Kāśikā taking the first six as illustrations of 79 and including the 2.1.48 open class by gaṇasūtra 174. | Whole lexical label, compound status and intent, independent additions to 2.1.48, vowel slots and candidate contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactRider : RuleExact "6.2.81" rider Rider := by
  refine ⟨?_, ⟨atDish .disparagement,by decide⟩, ⟨atDish .neutral,by decide⟩⟩
  intro c
  simp [rider,Rider,propose_iff,yuktarohi,reproachEntry_iff,or_assoc]

example : rider {
    whole := "ekaśitipāt",
    claim := initialAt {b := {pair "ekaśiti" 3 "pād" 0 with form := .bahuvrihi}}} = true := by
  decide

/-! ## The kārtakaujapa inventory

Use the Puṣpā text under 37, including śākala-śunaka in the principal
reading (śākala-śaṇaka is separately reported). The keys identify
lexical members **before** inter-member joining and inflection.
Thus we use avanti before aśmaka, ārcābhin before maudgala and
yājyā before anuvākyā. The number of the resulting dvandva matters
even though its grammatical case does not. Of the plural citations
only two expressly allow a dual. The repeated entry mauda-paippalāda
adds the ordinary compound-final reading to retention.
-/

inductive Number where | sg | du | pl
  deriving DecidableEq

abbrev Pair := String × String

def keys (q : Claim) : Pair := (q.i.b.x.key,q.i.b.y.key)

def collectives : List Pair := [("strī","kumāra"),("vatsa","jarat")]

def duals : List Pair :=
  [("kārta","kaujapa"),("sāvarṇi","māṇḍūkeya"),("jarā","mṛtyu"),("yājyā","anuvākyā")]

def flexible : List Pair :=
  [("paila","śyāparṇeya"),("śaitikākṣa","pāñcāleya")]

def plurals : List Pair :=
  [("avanti","aśmaka"), ("kapi","śyāparṇeya"), ("kaṭuka","vārcaleya"),
   ("śākala","śunaka"), ("śunaka","dhātreya"), ("śaṇaka","bābhrava"),
   ("ārcābhin","maudgala"), ("kunti","surāṣṭra"), ("cinti","surāṣṭra"),
   ("taṇḍa","vataṇḍa"), ("garga","vatsa"), ("avimatta","kāmaviddha"),
   ("bābhrava","śālaṅkāyana"), ("bābhrava","dānacyuta"), ("kaṭha","kālāpa"),
   ("kaṭha","kauthuma"), ("kauthuma","laukākṣa"), ("sauśruta","pārthava")]

def repeated : Pair := ("mauda","paippalāda")

def listedPairs : Number → List Pair
  | .sg => collectives
  | .du => duals ++ flexible
  | .pl => plurals ++ flexible ++ [repeated]

example : ((collectives ++ duals ++ flexible ++ plurals ++ [repeated]).length = 27) ∧
    (listedPairs .sg).length = 2 ∧ (listedPairs .du).length = 6 ∧
    (listedPairs .pl).length = 21 := by decide

structure Coordination where
  claim : Claim
  dvandva : Bool
  number : Number

def variants (c : Coordination) :=
  let q := c.claim
  if c.dvandva && (listedPairs c.number).contains (keys q) then
    score q.i.b .lexical :: (if keys q == repeated then [ordinary q.i.b] else [])
  else []

def coordinate (c : Coordination) := (variants c).contains c.claim.tones

def Numbered (n : Number) (p : Pair) :=
  (p ∈ collectives ∧ n = .sg) ∨ (p ∈ duals ∧ n = .du) ∨
  (p ∈ flexible ∧ n ≠ .sg) ∨ ((p ∈ plurals ∨ p = repeated) ∧ n = .pl)

def Coordinate (c : Coordination) :=
  c.dvandva = true ∧ Numbered c.number (keys c.claim) ∧
    (Effect .lexical c.claim ∨ (keys c.claim = repeated ∧ Ordinary c.claim))

theorem listedPairs_iff (n : Number) (p : Pair) :
    p ∈ listedPairs n ↔ Numbered n p := by
  cases n <;> simp [listedPairs,Numbered,or_assoc,or_left_comm,or_comm]

private def mauda : Coordination :=
  { claim := ⟨{b := {pair "mauda" 1 "paippalāda" 3 with
                      x := ⟨"mauda",dim,[⟨.high,.low⟩]⟩}},
              [.low,.low,.low,.low,.low,.high]⟩
    dvandva := true, number := .pl }

-- coverage: 6.2.37 | exactCoordinate | Preserve the first pitch of kārtakaujapādi dvandvas at their stated numbers and allow final udātta for mauda-paippalāda.
-- reading: 6.2.37 | exactCoordinate | Puṣpā Kāśikā with two flexible duals, śākala-śunaka and the double reading for the repeated plural entry. | Lexical constituent identities, dvandva status, number, pre-junction vowel slots and proposed contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactCoordinate : RuleExact "6.2.37" coordinate Coordinate := by
  refine ⟨?_, ⟨mauda,by decide⟩, ⟨{mauda with number := .du},by decide⟩⟩
  intro c
  simp [coordinate,Coordinate,variants,List.mem_ite_nil_right,listedPairs_iff,
    Effect,realizes_iff,ordinary_iff,and_assoc]

example : variants mauda =
    [[.low,.high,.low,.low,.low,.low],[.low,.low,.low,.low,.low,.high]] ∧
    ("paila","śyāparṇeya") ∈ listedPairs .du ∧
    ("kapi","śyāparṇeya") ∉ listedPairs .du := by decide

/-! ## The named compounds and dāsībhārādi

We take the lemmata in Puṣpā's Kāśikā, including the vṛji
supplement taken by Nyāsa from ca. The lexical key is the whole
uninflected headword. In particular oṣadhi and candramas have
the two-member analyses given there, oṣa + dhi and candra + mas.
For pārevaḍavā the exceptional comparison and locative retention
are inputs from compound formation.

Nyāsa makes the open nature of dāsībhārādi explicit:
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.42.htm .
Further entries must be supplied as independent lexicon records
for this gaṇa, keyed by lexical compound and its constituents,
never inferred from a candidate's contour. They concern tatpuruṣas
beyond the printed inventory. They cannot override the conditions
on that inventory, in particular the name restriction on paṇyakambala.
This models the local accent operation, leaving discovery of further
traditional gaṇa entries to lexicography.
-/

structure Entry where
  lemma : String
  constituents : Pair
  witness : String

structure Traditional where
  whole : String
  claim : Claim
  simile : Bool := false
  retainedLocative : Bool := false
  additional : List Entry := []

def possessives := ["kurugārhapata","vṛjigārhapata","taitilakadrū","dāsībhāra"]
def appositions := ["riktaguru","asūtajaratī","aślīladṛḍharūpā"]
def others := ["devahūti","devajūti","devasūti","devanīti","vasunīti","oṣadhi","candramas"]
def printed := possessives ++ appositions ++ ["pārevaḍavā","paṇyakambala"] ++ others

def listed (t : Traditional) :=
  let b := t.claim.i.b
  (possessives.contains t.whole && b.form == .genitive) ||
  (appositions.contains t.whole && b.form == .karmadharaya) ||
  (t.whole == "pārevaḍavā" && t.simile && t.retainedLocative) ||
  (t.whole == "paṇyakambala" && b.named) ||
  others.contains t.whole ||
  (t.claim.i.tatpurusa && !printed.contains t.whole &&
    t.additional.any fun e => e.lemma == t.whole && e.constituents == keys t.claim)

def households (t : Traditional) := propose (fun _ => listed t) .lexical t.claim

def Households (t : Traditional) :=
  (((t.whole = "kurugārhapata" ∨ t.whole = "vṛjigārhapata" ∨
     t.whole = "taitilakadrū" ∨ t.whole = "dāsībhāra") ∧ t.claim.i.b.form = .genitive) ∨
   ((t.whole = "riktaguru" ∨ t.whole = "asūtajaratī" ∨ t.whole = "aślīladṛḍharūpā") ∧
     t.claim.i.b.form = .karmadharaya) ∨
   (t.whole = "pārevaḍavā" ∧ t.simile = true ∧ t.retainedLocative = true) ∨
   (t.whole = "paṇyakambala" ∧ t.claim.i.b.named = true) ∨
   t.whole = "devahūti" ∨ t.whole = "devajūti" ∨ t.whole = "devasūti" ∨
   t.whole = "devanīti" ∨ t.whole = "vasunīti" ∨ t.whole = "oṣadhi" ∨
   t.whole = "candramas" ∨
   (t.claim.i.tatpurusa = true ∧ t.whole ∉ printed ∧
    ∃ e ∈ t.additional, e.lemma = t.whole ∧ e.constituents = keys t.claim)) ∧
  Effect .lexical t.claim

private def blanket (name : Bool) : Traditional :=
  { whole := "paṇyakambala"
    claim := ⟨{b := {pair "paṇya" 1 "kambala" 2 with form := .karmadharaya, named := name},
                tatpurusa := true}, [.high,.low,.low,.low,.low]⟩ }

-- coverage: 6.2.42 | exactHouseholds | Retain the first pitch for the specified compounds and dāsībhārādi, restricting paṇyakambala to names.
-- reading: 6.2.42 | exactHouseholds | Puṣpā Kāśikā with Nyāsa on vṛji, the three appositions, the exceptional simile and the open gaṇa. | Analysed whole lemma, construction, sense and retention, independent further gaṇa records, vowel slots and proposed contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactHouseholds : RuleExact "6.2.42" households Households := by
  refine ⟨?_, ⟨blanket true,by decide⟩, ⟨blanket false,by decide⟩⟩
  intro t
  simp [households,Households,propose_iff,listed,possessives,appositions,others,
    and_assoc,or_assoc]

example : households {
    whole := "dāsībhāra"
    claim := ⟨{b := {pair "dāsī" 1 "bhāra" 1 with
                      form := .genitive, x := ⟨"dāsī",dim,[⟨.high,.low⟩]⟩},
                tatpurusa := true}, [.low,.high,.low,.low]⟩} = true := by decide

end Panini.Certified.FurtherPitch
