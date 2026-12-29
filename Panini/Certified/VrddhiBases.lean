import Panini.RuleExact
import Panini.Batch.B171
import Panini.Batch.B172

/-!
# Placement of vṛddhi and changes before marked affixes

The references follow the pinned text. Compare the running Kāśikā
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
Each operation changes the base before the affix undergoes marker
loss, the two members fuse or the derivative is inflected. Ordinary
grants are local, so e.g. the proposal at 21 is evaluated separately
from the more specific prohibitions at 22 and 23. Input is a licensed
morphological analysis. Lexical identities, semantic classes and the
choice of affix with its actual markers come from earlier analysis.

SLP1 uses a single character per segment. In particular Y, R, N stand
for ñ, ṇ, ṅ, capital vowels are long, f and F represent ṛ and ṝ and
E and O represent ai and au.
-/
namespace Panini.Certified.VrddhiBases

open Batch
abbrev Text := List Char

inductive Kind where
  | taddhita | krt | cin | nal | nic | otherVerbal | other
  deriving DecidableEq

structure Affix where
  kind : Kind
  marks : Text
  key : String := ""

def ny (a : Affix) : Bool := a.marks.any (fun m => m == 'Y' || m == 'R')

def Ny (a : Affix) : Prop := 'Y' ∈ a.marks ∨ 'R' ∈ a.marks

theorem ny_iff (a : Affix) : ny a = true ↔ Ny a := by
  simp [ny, Ny, List.any_eq_true, and_or_left, exists_or]

def marked (a : Affix) : Bool :=
  a.kind == .taddhita && (ny a || a.marks.contains 'k')

def Marked (a : Affix) : Prop :=
  a.kind = .taddhita ∧ (Ny a ∨ 'k' ∈ a.marks)

theorem marked_iff (a : Affix) : marked a = true ↔ Marked a := by
  simp [marked, Marked, ny_iff]

/-! ## Two members before junction

A member is segmented at its first vowel. The arbitrary consonantal
onset and remaining sounds are carried through exactly. The operation
uses the project's grading table extended to vocalic l. The relational
test instead classifies the grade by vowel family, including the
accompanying liquid. An unchanged long vowel may still receive grade,
so the answer records which member was targeted as well as the sounds.
-/
inductive Nucleus where
  | a | aa | i | ii | u | uu | r | rr | l | e | ai | o | au
  deriving DecidableEq

def sound : Nucleus → Char
  | .a => 'a' | .aa => 'A' | .i => 'i' | .ii => 'I'
  | .u => 'u' | .uu => 'U' | .r => 'f' | .rr => 'F'
  | .l => 'x' | .e => 'e' | .ai => 'E' | .o => 'o' | .au => 'O'

structure Member where
  onset : Text
  vowel : Nucleus
  rest : Text

def Word (m : Member) := m.onset ++ sound m.vowel :: m.rest
def name (m : Member) := String.mk (Word m)

def raiseVowel (v : Nucleus) : Text :=
  (B171.gradeVowel (sound v)).getD ['A','l']

def Grade (v : Nucleus) (replacement : Text) : Prop :=
  (v ∈ [.a, .aa] ∧ replacement = ['A']) ∨
  (v ∈ [.i, .ii, .e, .ai] ∧ replacement = ['E']) ∨
  (v ∈ [.u, .uu, .o, .au] ∧ replacement = ['O']) ∨
  (v ∈ [.r, .rr] ∧ replacement = ['A','r']) ∨
  (v = .l ∧ replacement = ['A','l'])

theorem grade_iff (v : Nucleus) (t : Text) : t = raiseVowel v ↔ Grade v t := by
  cases v <;> simp [raiseVowel, B171.gradeVowel, sound, Grade]

def render (graded : Bool) (w : Member) : Text :=
  if graded then w.onset ++ raiseVowel w.vowel ++ w.rest else Word w

def Reads (grade : Bool) (w : Member) (out : Text) : Prop :=
  (grade = false ∧ out = Word w) ∨
    (grade = true ∧ ∃ v, Grade w.vowel v ∧ out = w.onset ++ v ++ w.rest)

theorem render_iff (b : Bool) (w : Member) (out : Text) :
    out = render b w ↔ Reads b w out := by
  cases b <;> simp [Reads, render, ← grade_iff]

inductive Fact where
  | part | season | country | direction | eastern | villageName | city
  | numeralLeft | numeralRight | measure | fixedName
  | birth | prosthapada | futureSuffix | futureEvent
  | deityDvandva | hymn | offering | negative | innerDhak
  deriving DecidableEq

structure Answer where
  first : Bool
  second : Bool
  left : Text
  right : Text
  deriving DecidableEq

structure Query where
  l : Member
  r : Member
  affix : Affix
  facts : List Fact
  proposed : Answer

def form (q : Query) (p : Bool × Bool) : Answer :=
  ⟨p.1, p.2, render p.1 q.l, render p.2 q.r⟩

def run (q : Query) (test : Bool) (plans : List (Bool × Bool)) : Bool :=
  marked q.affix && test && (plans.map (form q)).contains q.proposed

def Target (q : Query) (a b : Bool) :=
  q.proposed.first = a ∧ q.proposed.second = b ∧
  Reads a q.l q.proposed.left ∧ Reads b q.r q.proposed.right

theorem form_iff (q : Query) (a b : Bool) :
    q.proposed = form q (a,b) ↔ Target q a b := by
  rcases q with ⟨_,_,_,_,⟨_,_,_,_⟩⟩
  simp [form,Target,render_iff,and_assoc]

theorem run_iff (q : Query) (e : Bool) (plans : List (Bool × Bool)) :
    run q e plans = true ↔ Marked q.affix ∧ e = true ∧
    ∃ p ∈ plans, Target q p.1 p.2 := by
  simp only [run, Bool.and_eq_true, List.contains_iff_mem, List.mem_map,
    marked_iff, and_assoc, ← form_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => eq_comm

private def wordAt (onset : String) (v : Nucleus) (rest : String) : Member :=
  ⟨onset.toList, v, rest.toList⟩

private def sample (l r : Member) (a : Affix) (fs : List Fact)
    (p : Bool × Bool) (x y : String) : Query :=
  ⟨l, r, a, fs, ⟨p.1, p.2, x.toList, y.toList⟩⟩

private def an : Affix := ⟨.taddhita, ['R'], "aR"⟩
private def vun : Affix := ⟨.taddhita, ['Y'], "vuY"⟩
private def thak : Affix := ⟨.taddhita, ['k'], "Wak"⟩


/-! ## Second member alone

Following 7.3.10, operations on an uttarapada affect its own first
vowel. The left and right members may themselves have internal
structure. The tags part, direction and numeralLeft concern the left
member. Season, country, city, numeralRight and measure classify the
right one. VillageName and fixedName describe the whole formation.
-/

def seasonRun (q : Query) : Bool :=
  run q (q.facts.contains .part && q.facts.contains .season) [(false, true)]

def Season (q : Query) : Prop :=
  Marked q.affix ∧ .part ∈ q.facts ∧ .season ∈ q.facts ∧ Target q false true

-- coverage: 7.3.11 | exactSeason | Grade just the season member following a word denoting a part.
-- reading: 7.3.11 | exactSeason | Kāśikā requires the part relation to that season and admits ñit, ṇit and kit taddhitas. | Segmented members, part and season senses, affix analysis | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.11.htm
theorem exactSeason : RuleExact "7.3.11" seasonRun Season := by
  refine ⟨?_, ⟨sample (wordAt "p" .uu "rva") (wordAt "v" .a "rzA") thak
      [.part, .season] (false, true) "pUrva" "vArzA", by decide⟩,
    ⟨sample (wordAt "p" .uu "rva") (wordAt "v" .a "rzA") thak
      [.season] (false, true) "pUrva" "vArzA", by decide⟩⟩
  intro q
  simp [seasonRun, Season, run_iff, and_assoc, or_and_right, exists_or]

def countryRun (q : Query) : Bool :=
  run q (["su","sarva","arDa"].contains (name q.l) && q.facts.contains .country) [(false, true)]

def Country (q : Query) : Prop :=
  Marked q.affix ∧ (name q.l = "su" ∨ name q.l = "sarva" ∨ name q.l = "arDa") ∧ .country ∈ q.facts ∧ Target q false true

-- coverage: 7.3.12 | exactCountry | Grade the country member alone following su, sarva or ardha.
-- reading: 7.3.12 | exactCountry | Kāśikā takes the country sense together with one of the three specified first members. | Segmented members, janapada analysis of the second, taddhita and markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.12.htm
theorem exactCountry : RuleExact "7.3.12" countryRun Country := by
  refine ⟨?_, ⟨sample (wordAt "s" .u "") (wordAt "p" .a "YcAla") vun
      [.country] (false, true) "su" "pAYcAla", by decide⟩,
    ⟨sample (wordAt "s" .u "") (wordAt "p" .a "YcAla") vun
      [.country] (true, false) "sO" "paYcAla", by decide⟩⟩
  intro q
  simp [countryRun, Country, run_iff, and_assoc, or_and_right, exists_or]

def directionRun (q : Query) : Bool :=
  run q (q.facts.contains .direction && q.facts.contains .country && name q.r != "madra") [(false, true)]

def Direction (q : Query) : Prop :=
  Marked q.affix ∧ .direction ∈ q.facts ∧ .country ∈ q.facts ∧ name q.r ≠ "madra" ∧ Target q false true

-- coverage: 7.3.13 | exactDirection | After a direction word grade the country member, excluding Madra.
-- reading: 7.3.13 | exactDirection | Kāśikā distinguishes the directional meaning of pūrva from the part reading and carries forward janapada. | Members with country and direction semantics, including the singular stem madra for the plural country name, and affix analysis | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.13.htm
theorem exactDirection : RuleExact "7.3.13" directionRun Direction := by
  refine ⟨?_, ⟨sample (wordAt "p" .uu "rva") (wordAt "p" .a "YcAla") vun
      [.direction, .country] (false, true) "pUrva" "pAYcAla", by decide⟩,
    ⟨sample (wordAt "p" .uu "rva") (wordAt "m" .a "dra") an
      [.direction, .country] (false, true) "pUrva" "mAdra", by decide⟩⟩
  intro q
  simp [directionRun, Direction, run_iff, and_assoc, or_and_right, exists_or]


def easternRun (q : Query) : Bool :=
  run q (q.facts.contains .direction && q.facts.contains .eastern &&
    (q.facts.contains .villageName || q.facts.contains .city)) [(false, true)]

def Eastern (q : Query) : Prop :=
  Marked q.affix ∧ .direction ∈ q.facts ∧ .eastern ∈ q.facts ∧
    (.villageName ∈ q.facts ∨ .city ∈ q.facts) ∧ Target q false true

-- coverage: 7.3.14 | exactEastern | After a direction grade the latter member of an eastern village name or a city name used as the latter member.
-- reading: 7.3.14 | exactEastern | Kāśikā distinguishes a whole compound naming a village from its second constituent naming a city. Both are evaluated before coalescence. | Member segmentation, geographical location, directional and place-name analyses, affix with markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.14.htm
theorem exactEastern : RuleExact "7.3.14" easternRun Eastern := by
  refine ⟨?_, ⟨sample (wordAt "p" .uu "rva") (wordAt "k" .r "zRamfttikA") an
      [.direction, .eastern, .villageName] (false, true) "pUrva" "kArzRamfttikA", by decide⟩,
    ⟨sample (wordAt "p" .uu "rva") (wordAt "k" .r "zRamfttikA") an
      [.direction, .villageName] (false, true) "pUrva" "kArzRamfttikA", by decide⟩⟩
  intro q
  simp [easternRun, Eastern, run_iff, and_assoc, or_and_right, exists_or]

private def than : Affix := ⟨.taddhita, ['Y'], "WaY"⟩

/- The suffix sense of futurity and the time of the event described
are distinct. Parimāṇa is the technical class of measures, excluding
time units as explained at 15. The proper-name condition at 17 belongs
to the resulting derivative. -/

def numeralsRun (q : Query) : Bool :=
  run q (q.facts.contains .numeralLeft &&
    (name q.r == "saMvatsara" || q.facts.contains .numeralRight)) [(false, true)]

def Numerals (q : Query) : Prop :=
  Marked q.affix ∧ .numeralLeft ∈ q.facts ∧
    (name q.r = "saMvatsara" ∨ .numeralRight ∈ q.facts) ∧ Target q false true

-- coverage: 7.3.15 | exactNumerals | After a numeral grade only the following saṃvatsara or numeral.
-- reading: 7.3.15 | exactNumerals | Kāśikā includes the numeral compound and saṃvatsara independently of the future restriction at 16. | Members, numeral semantics on each side and taddhita with actual markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.15.htm
theorem exactNumerals : RuleExact "7.3.15" numeralsRun Numerals := by
  refine ⟨?_, ⟨sample (wordAt "dv" .i "") (wordAt "s" .a "Mvatsara") than
      [.numeralLeft, .futureSuffix] (false, true) "dvi" "sAMvatsara", by decide⟩,
    ⟨sample (wordAt "dv" .i "") (wordAt "s" .a "mA") than
      [.numeralLeft] (false, true) "dvi" "sAmA", by decide⟩⟩
  intro q
  simp [numeralsRun, Numerals, run_iff, and_assoc, or_and_right, exists_or]

def yearsRun (q : Query) : Bool :=
  run q (q.facts.contains .numeralLeft && name q.r == "varza" &&
    !q.facts.contains .futureSuffix) [(false, true)]

def Years (q : Query) : Prop :=
  Marked q.affix ∧ .numeralLeft ∈ q.facts ∧ name q.r = "varza" ∧
    .futureSuffix ∉ q.facts ∧ Target q false true

-- coverage: 7.3.16 | exactYears | Grade varṣa alone after a numeral unless the taddhita itself expresses futurity.
-- reading: 7.3.16 | exactYears | Kāśikā allows an engagement for future work when the affix means engaged. Only a future meaning of the affix blocks the shift. | Member segmentation, numeral status and semantic contribution of the suffix distinct from event time | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.16.htm
theorem exactYears : RuleExact "7.3.16" yearsRun Years := by
  refine ⟨?_, ⟨sample (wordAt "tr" .i "") (wordAt "v" .a "rza") than
      [.numeralLeft, .futureEvent] (false, true) "tri" "vArza", by decide⟩,
    ⟨sample (wordAt "tr" .i "") (wordAt "v" .a "rza") than
      [.numeralLeft, .futureEvent, .futureSuffix] (false, true) "tri" "vArza", by decide⟩⟩
  intro q
  simp [yearsRun, Years, run_iff, and_assoc, or_and_right, exists_or]

def measureRun (q : Query) : Bool :=
  run q (q.facts.contains .numeralLeft && q.facts.contains .measure &&
    !q.facts.contains .fixedName && name q.r != "SARa") [(false, true)]

def Measure (q : Query) : Prop :=
  Marked q.affix ∧ .numeralLeft ∈ q.facts ∧ .measure ∈ q.facts ∧
    .fixedName ∉ q.facts ∧ name q.r ≠ "SARa" ∧ Target q false true

-- coverage: 7.3.17 | exactMeasure | After a numeral shift vṛddhi to the measure, except for a fixed designation or śāṇa.
-- reading: 7.3.17 | exactMeasure | Kāśikā follows the pinned wording with two exclusions, omitting the alternative recension adding kulija. | Members, numeral and parimāṇa analysis, naming use of the derivative and affix classification | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.17.htm
theorem exactMeasure : RuleExact "7.3.17" measureRun Measure := by
  refine ⟨?_, ⟨sample (wordAt "dv" .i "") (wordAt "k" .u "qava") than
      [.numeralLeft, .measure] (false, true) "dvi" "kOqava", by decide⟩,
    ⟨sample (wordAt "dv" .i "") (wordAt "S" .aa "Ra") an
      [.numeralLeft, .measure] (false, true) "dvi" "SARa", by decide⟩⟩
  intro q
  simp [measureRun, Measure, run_iff, and_assoc, or_and_right, exists_or]

def birthRun (q : Query) : Bool :=
  run q (q.facts.contains .birth && q.facts.contains .prosthapada) [(false, true)]

def Birth (q : Query) : Prop :=
  Marked q.affix ∧ .birth ∈ q.facts ∧ .prosthapada ∈ q.facts ∧ Target q false true

-- coverage: 7.3.18 | exactBirth | Grade the second member in derivatives expressing birth under Proṣṭhapadā, including its synonyms.
-- reading: 7.3.18 | exactBirth | Kāśikā interprets ja as the birth sense, drops the numeral restriction and explicitly admits Bhadrapadā by synonymy. | Segmented compound naming the lunar mansion by referent, affix and its birth or other sense | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.18.htm
theorem exactBirth : RuleExact "7.3.18" birthRun Birth := by
  refine ⟨?_, ⟨sample (wordAt "B" .a "dra") (wordAt "p" .a "da") an
      [.birth, .prosthapada] (false, true) "Badra" "pAda", by decide⟩,
    ⟨sample (wordAt "pr" .o "zWa") (wordAt "p" .a "da") an
      [.prosthapada] (false, true) "prozWa" "pAda", by decide⟩⟩
  intro q
  simp [birthRun, Birth, run_iff, and_assoc, or_and_right, exists_or]


/-! ## Dvandva, the two exceptions and the optional targets

The ritual domain in 21–23 includes coordination of deities in relation
to a hymn or offering. Mere coordination of divine names is insufficient.
Check the actual final of the first member after any earlier change of
its quantity, but before junction with the second member.
-/

def ritual (q : Query) : Bool :=
  q.facts.contains .deityDvandva && (q.facts.contains .hymn || q.facts.contains .offering)

def Ritual (q : Query) : Prop :=
  .deityDvandva ∈ q.facts ∧ (.hymn ∈ q.facts ∨ .offering ∈ q.facts)

theorem ritual_iff (q : Query) : ritual q = true ↔ Ritual q := by
  simp [ritual, Ritual]

def doubleRun (q : Query) : Bool :=
  run q (ritual q) [(true, true)]

def Double (q : Query) : Prop :=
  Marked q.affix ∧ Ritual q ∧ Target q true true

-- coverage: 7.3.21 | exactDouble | Grade both members of a ritual deity dvandva before a marked taddhita.
-- reading: 7.3.21 | exactDouble | Kāśikā limits this double operation to compounds associated with hymns or offerings. This is the general proposal before 22 and 23. | Member segmentation, deity coordination, relation to a hymn or offering and affix analysis | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.21.htm
theorem exactDouble : RuleExact "7.3.21" doubleRun Double := by
  refine ⟨?_, ⟨sample (wordAt "" .a "gni") (wordAt "m" .a "rut") an
      [.deityDvandva, .offering] (true, true) "Agni" "mArut", by decide⟩,
    ⟨sample (wordAt "sk" .a "nda") (wordAt "v" .i "SAKa") an
      [.deityDvandva] (true, true) "skAnda" "viSAKa", by decide⟩⟩
  intro q
  simp [doubleRun, Double, run_iff, ritual_iff, and_assoc, or_and_right, exists_or]

def indraRun (q : Query) : Bool :=
  run q (ritual q && name q.r == "indra") [(true, false)]

def Indra (q : Query) : Prop :=
  Marked q.affix ∧ Ritual q ∧ name q.r = "indra" ∧ Target q true false

-- coverage: 7.3.22 | exactIndra | Preserve second Indra while grading the first member in the ritual construction.
-- reading: 7.3.22 | exactIndra | Kāśikā blocks only the later Indra and applies the member operations before the single vowel produced by junction. | Two members before coalescence, ritual deity coordination and marked affix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.22.htm
theorem exactIndra : RuleExact "7.3.22" indraRun Indra := by
  refine ⟨?_, ⟨sample (wordAt "s" .o "ma") (wordAt "" .i "ndra") an
      [.deityDvandva, .offering] (true, false) "sOma" "indra", by decide⟩,
    ⟨sample (wordAt "" .i "ndra") (wordAt "" .a "gni") an
      [.deityDvandva, .offering] (true, false) "Endra" "agni", by decide⟩⟩
  intro q
  simp [indraRun, Indra, run_iff, ritual_iff, and_assoc, or_and_right, exists_or]

def afterLong (m : Member) : Bool :=
  (Word m).getLast?.any ("AIUFeEoO".toList.contains ·)

def AfterLong (m : Member) : Prop :=
  ∃ v, (∃ u, Word m = u ++ [v]) ∧ v ∈ "AIUFeEoO".toList

theorem afterLong_iff (m : Member) : afterLong m = true ↔ AfterLong m := by
  unfold AfterLong
  simp only [← List.getLast?_eq_some_iff]
  cases h : (Word m).getLast? <;> simp [afterLong,h]

def varunaRun (q : Query) : Bool :=
  run q (ritual q && name q.r == "varuRa" && afterLong q.l) [(true, false)]

def Varuna (q : Query) : Prop :=
  Marked q.affix ∧ Ritual q ∧ name q.r = "varuRa" ∧ AfterLong q.l ∧ Target q true false

-- coverage: 7.3.23 | exactVaruna | Preserve second Varuṇa after a long vowel and retain initial-member vṛddhi.
-- reading: 7.3.23 | exactVaruna | Kāśikā extends the preceding prohibition subject to length. Short i in Agni does not qualify. | Actual final length before junction, Varuṇa as second member, ritual coordination and affix analysis | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.23.htm
theorem exactVaruna : RuleExact "7.3.23" varunaRun Varuna := by
  refine ⟨?_, ⟨sample (wordAt "" .i "ndrA") (wordAt "v" .a "ruRa") an
      [.deityDvandva, .offering] (true, false) "EndrA" "varuRa", by decide⟩,
    ⟨sample (wordAt "" .a "gni") (wordAt "v" .a "ruRa") an
      [.deityDvandva, .offering] (true, false) "Agni" "varuRa", by decide⟩⟩
  intro q
  simp [varunaRun, Varuna, run_iff, ritual_iff, afterLong_iff, and_assoc, or_and_right, exists_or]

def nagaraRun (q : Query) : Bool :=
  run q (q.facts.contains .eastern && name q.r == "nagara") [(true, true)]

def Nagara (q : Query) : Prop :=
  Marked q.affix ∧ .eastern ∈ q.facts ∧ name q.r = "nagara" ∧ Target q true true

-- coverage: 7.3.24 | exactNagara | Grade both members for an eastern place ending in nagara.
-- reading: 7.3.24 | exactNagara | Kāśikā takes prācām geographically and distinguishes northern Madranagara. | Member strings, eastern location and affix analysis | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.24.htm
theorem exactNagara : RuleExact "7.3.24" nagaraRun Nagara := by
  refine ⟨?_, ⟨sample (wordAt "s" .u "hma") (wordAt "n" .a "gara") an
      [.eastern] (true, true) "sOhma" "nAgara", by decide⟩,
    ⟨sample (wordAt "m" .a "dra") (wordAt "n" .a "gara") an
      [] (true, true) "mAdra" "nAgara", by decide⟩⟩
  intro q
  simp [nagaraRun, Nagara, run_iff, and_assoc, or_and_right, exists_or]

def optionalSecondRun (q : Query) : Bool :=
  run q (["jaNgala","Denu","valaja"].contains (name q.r)) [(true, false), (true, true)]

def OptionalSecond (q : Query) : Prop :=
  Marked q.affix ∧ (name q.r = "jaNgala" ∨ name q.r = "Denu" ∨ name q.r = "valaja") ∧ (Target q true false ∨ Target q true true)

-- coverage: 7.3.25 | exactOptionalSecond | Require first-member vṛddhi with optional second-member vṛddhi for jaṅgala, dhenu and valaja finals.
-- reading: 7.3.25 | exactOptionalSecond | Kāśikā makes only the latter target optional and no longer requires an eastern location. | Member strings before phonological junction and affix with markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.25.htm
theorem exactOptionalSecond : RuleExact "7.3.25" optionalSecondRun OptionalSecond := by
  refine ⟨?_, ⟨sample (wordAt "k" .u "ru") (wordAt "j" .a "Ngala") an
      [] (true, false) "kOru" "jaNgala", by decide⟩,
    ⟨sample (wordAt "k" .u "ru") (wordAt "j" .a "Ngala") an
      [] (false, true) "kuru" "jANgala", by decide⟩⟩
  intro q
  simp [optionalSecondRun, OptionalSecond, run_iff, and_assoc, or_and_right, exists_or]

def halfRun (q : Query) : Bool :=
  run q (name q.l == "arDa" && q.facts.contains .measure) [(false, true), (true, true)]

def Half (q : Query) : Prop :=
  Marked q.affix ∧ name q.l = "arDa" ∧ .measure ∈ q.facts ∧ (Target q false true ∨ Target q true true)

-- coverage: 7.3.26 | exactHalf | After ardha grade the measure and optionally grade ardha itself.
-- reading: 7.3.26 | exactHalf | Kāśikā reverses which member is optional. The short-a prohibition of 27 is a subsequent specialization. | Members, technical parimāṇa analysis of the second and affix with markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.26.htm
theorem exactHalf : RuleExact "7.3.26" halfRun Half := by
  refine ⟨?_, ⟨sample (wordAt "" .a "rDa") (wordAt "dr" .o "Ra") than
      [.measure] (false, true) "arDa" "drORa", by decide⟩,
    ⟨sample (wordAt "" .a "rDa") (wordAt "dr" .o "Ra") than
      [.measure] (true, false) "ArDa" "droRa", by decide⟩⟩
  intro q
  simp [halfRun, Half, run_iff, and_assoc, or_and_right, exists_or]

def halfShortRun (q : Query) : Bool :=
  run q (name q.l == "arDa" && q.facts.contains .measure && q.r.vowel == .a) [(false, false), (true, false)]

def HalfShort (q : Query) : Prop :=
  Marked q.affix ∧ name q.l = "arDa" ∧ .measure ∈ q.facts ∧ q.r.vowel = .a ∧ (Target q false false ∨ Target q true false)

-- coverage: 7.3.27 | exactHalfShort | For the first vowel of the measure short a blocks the second grade while ardha still grades optionally.
-- reading: 7.3.27 | exactHalfShort | Kāśikā uses the short vowel test only. Grade targeting still matters for long ā even if the sound is identical. | Both first nuclei and residual segments, parimāṇa classification and affix with markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.27.htm
theorem exactHalfShort : RuleExact "7.3.27" halfShortRun HalfShort := by
  refine ⟨?_, ⟨sample (wordAt "" .a "rDa") (wordAt "pr" .a "sTa") than
      [.measure] (false, false) "arDa" "prasTa", by decide⟩,
    ⟨sample (wordAt "" .a "rDa") (wordAt "K" .aa "rI") than
      [.measure] (false, false) "arDa" "KArI", by decide⟩⟩
  intro q
  simp [halfShortRun, HalfShort, run_iff, and_assoc, or_and_right, exists_or]


/- In 28 Qak represents ḍhak. Its allomorph in 29 is already part
of the base. The tag innerDhak is a morphological analysis of this
inner suffix, while the queried affix is the new, outer taddhita.
A new optional vṛddhi of pra leaves existing prā long on either
branch. In 30 and 31 the left member is the analyzed negative
particle, with its a or an allomorph already supplied. -/
private def dhak : Affix := ⟨.taddhita, ['k'], "Qak"⟩
private def inj : Affix := ⟨.taddhita, ['Y'], "iY"⟩
private def syanj : Affix := ⟨.taddhita, ['Y'], "zyaY"⟩

def pravahanaRun (q : Query) : Bool :=
  run q (name q.l == "pra" && name q.r == "vAhaRa" && q.affix.key == "Qak") [(false, true), (true, true)]

def Pravahana (q : Query) : Prop :=
  Marked q.affix ∧ name q.l = "pra" ∧ name q.r = "vAhaRa" ∧ q.affix.key = "Qak" ∧ (Target q false true ∨ Target q true true)

-- coverage: 7.3.28 | exactPravahana | Before ḍhak on Pravāhaṇa grade vāhaṇa and optionally pra.
-- reading: 7.3.28 | exactPravahana | Kāśikā and Nyāsa preserve a target on the already long ā of vāhaṇa. The two outcomes differ on pra. | Segmented Pravāhaṇa and affix identity before its regular replacement | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.28.htm
theorem exactPravahana : RuleExact "7.3.28" pravahanaRun Pravahana := by
  refine ⟨?_, ⟨sample (wordAt "pr" .a "") (wordAt "v" .aa "haRa") dhak
      [] (true, true) "prA" "vAhaRa", by decide⟩,
    ⟨sample (wordAt "pr" .a "") (wordAt "v" .aa "haRa") dhak
      [] (true, false) "prA" "vAhaRa", by decide⟩⟩
  intro q
  simp [pravahanaRun, Pravahana, run_iff, and_assoc, or_and_right, exists_or]

def outerRun (q : Query) : Bool :=
  run q (q.facts.contains .innerDhak && ["pra","prA"].contains (name q.l) &&
    name q.r == "vAhaReya") [(false, true), (true, true)]

def Outer (q : Query) : Prop :=
  Marked q.affix ∧ .innerDhak ∈ q.facts ∧ (name q.l = "pra" ∨ name q.l = "prA") ∧
    name q.r = "vAhaReya" ∧ (Target q false true ∨ Target q true true)

-- coverage: 7.3.29 | exactOuter | Renew obligatory second and optional first vṛddhi for a further marked taddhita on the ḍhak derivative of Pravāhaṇa.
-- reading: 7.3.29 | exactOuter | Kāśikā treats the new suffix as its own trigger and allows both earlier grades to feed this step. | Inner ḍhak analysis with the intervening eya realization, member spellings and new suffix markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.29.htm
theorem exactOuter : RuleExact "7.3.29" outerRun Outer := by
  refine ⟨?_, ⟨sample (wordAt "pr" .a "") (wordAt "v" .aa "haReya") inj
      [.innerDhak] (true, true) "prA" "vAhaReya", by decide⟩,
    ⟨sample (wordAt "pr" .a "") (wordAt "v" .aa "haReya") inj
      [] (true, true) "prA" "vAhaReya", by decide⟩⟩
  intro q
  simp [outerRun, Outer, run_iff, and_assoc, or_and_right, exists_or]

def negativeRun (q : Query) : Bool :=
  run q (q.facts.contains .negative &&
    ["Suci","ISvara","kzetrajYa","kuSala","nipuRa"].contains (name q.r)) [(false, true), (true, true)]

def Negative (q : Query) : Prop :=
  Marked q.affix ∧ .negative ∈ q.facts ∧
    (name q.r = "Suci" ∨ name q.r = "ISvara" ∨ name q.r = "kzetrajYa" ∨
     name q.r = "kuSala" ∨ name q.r = "nipuRa") ∧ (Target q false true ∨ Target q true true)

-- coverage: 7.3.30 | exactNegative | Following nañ grade śuci, īśvara, kṣetrajña, kuśala or nipuṇa, and optionally grade the negative.
-- reading: 7.3.30 | exactNegative | Kāśikā takes the second grade as fixed throughout this list. The license for the taddhita itself is external. | Identification of nañ in the first member, visible members and affix analysis | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.30.htm
theorem exactNegative : RuleExact "7.3.30" negativeRun Negative := by
  refine ⟨?_, ⟨sample (wordAt "" .a "n") (wordAt "" .ii "Svara") syanj
      [.negative] (false, true) "an" "ESvara", by decide⟩,
    ⟨sample (wordAt "" .a "n") (wordAt "" .ii "Svara") syanj
      [.negative] (true, false) "An" "ISvara", by decide⟩⟩
  intro q
  simp [negativeRun, Negative, run_iff, and_assoc, or_and_right, exists_or]

def alternateRun (q : Query) : Bool :=
  run q (q.facts.contains .negative && ["yaTAtaTa","yaTApura"].contains (name q.r)) [(true, false), (false, true)]

def Alternate (q : Query) : Prop :=
  Marked q.affix ∧ .negative ∈ q.facts ∧ (name q.r = "yaTAtaTa" ∨ name q.r = "yaTApura") ∧ (Target q true false ∨ Target q false true)

-- coverage: 7.3.31 | exactAlternate | For yathātatha or yathāpura after nañ grade exactly one member, with both placements allowed.
-- reading: 7.3.31 | exactAlternate | Kāśikā reads paryāyeṇa as alternation. Simultaneous and absent grades are both excluded. | Negative particle, two members at the grading boundary and affix with markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.31.htm
theorem exactAlternate : RuleExact "7.3.31" alternateRun Alternate := by
  refine ⟨?_, ⟨sample (wordAt "" .a "") (wordAt "y" .a "TAtaTa") syanj
      [.negative] (true, false) "A" "yaTAtaTa", by decide⟩,
    ⟨sample (wordAt "" .a "") (wordAt "y" .a "TAtaTa") syanj
      [.negative] (true, true) "A" "yATAtaTa", by decide⟩⟩
  intro q
  simp [alternateRun, Alternate, run_iff, and_assoc, or_and_right, exists_or]

theorem renewedChoice :
    pravahanaRun (sample (wordAt "pr" .a "") (wordAt "v" .aa "haRa") dhak []
      (false, true) "pra" "vAhaRa") = true ∧
    outerRun (sample (wordAt "pr" .a "") (wordAt "v" .aa "haReya") inj [.innerDhak]
      (true, true) "prA" "vAhaReya") = true ∧
    outerRun (sample (wordAt "pr" .aa "") (wordAt "v" .aa "haReya") inj [.innerDhak]
      (false, true) "pra" "vAhaReya") = false := by decide


/-! ## Verbal aṅga

The verbal analysis now supplies the final segment separately. The
lexical key identifies the immediate root even if a previous rule
has changed its vowel. In the form field stem is all the material
before final. We retain it verbatim. The following affix has just
one of the indicated grammatical kinds, with otherVerbal covering
all remaining affixes prescribed after a dhātu. Verbal and nominal
contexts are kept distinct. In particular a kit marker on its own
no longer suffices. All operations here are before independent
grade changes unless the particular grade is itself prohibited.
-/
inductive Teaching where
  | high | low | svarita | other
  deriving DecidableEq

inductive Use where
  | shaking | meltFat | motion | other
  deriving DecidableEq

structure Verb where
  key : String
  stem : Text
  final : Char
  affix : Affix
  out : Text
  preverbs : List String := []
  accent : Teaching := .other
  sense : Use := .other
  causer : Nat := 0
  sourceOfFear : Nat := 1

def edit (q : Verb) (test : Bool) (es : List B172.Edit) :=
  test && (es.map (B172.perform (q.stem ++ [q.final]))).contains q.out

def Effect (q : Verb) : B172.Edit → Prop
  | .keep => q.out = q.stem ++ [q.final]
  | .augment v => q.out = q.stem ++ [q.final,v]
  | .substitute v => q.out = q.stem ++ [v]

theorem edit_iff (q : Verb) (b : Bool) (es : List B172.Edit) :
    edit q b es = true ↔ b = true ∧ ∃ e ∈ es, Effect q e := by
  simp only [edit, Bool.and_eq_true, List.contains_iff_mem, List.mem_map]
  apply and_congr_right
  intro _
  apply exists_congr
  intro e
  apply and_congr_right
  intro _
  cases e <;> simp [B172.perform, Effect, eq_comm]

private def cin : Affix := ⟨.cin, ['R'], "ciR"⟩
private def nal : Affix := ⟨.nal, ['R','l'], "Ral"⟩
private def nic : Affix := ⟨.nic, ['R','c'], "Ric"⟩
private def nvul : Affix := ⟨.krt, ['R','l'], "Rvul"⟩

def hanRun (q : Verb) : Bool :=
  edit q (q.key == "han" && q.final == 'n' && ny q.affix &&
    [Kind.krt, .nic, .otherVerbal].contains q.affix.kind) [.substitute 't']

def Han (q : Verb) : Prop :=
  q.key = "han" ∧ q.final = 'n' ∧ Ny q.affix ∧
    (q.affix.kind = .krt ∨ q.affix.kind = .nic ∨ q.affix.kind = .otherVerbal) ∧ Effect q (.substitute 't')

-- coverage: 7.3.32 | exactHan | Replace final n of han by t with any ñit or ṇit verbal affix other than ciṇ and ṇal.
-- reading: 7.3.32 | exactHan | Kāśikā ends the taddhita and kit conditions and requires an affix prescribed after the root. The separate initial h change is later. | Root key, current segments, affix kind and markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.32.htm
theorem exactHan : RuleExact "7.3.32" hanRun Han := by
  refine ⟨?_, ⟨{ key := "han", stem := "hA".toList, final := 'n', affix := nvul, out := "hAt".toList }, by decide⟩,
    ⟨{ key := "han", stem := "hA".toList, final := 'n', affix := cin, out := "hAt".toList }, by decide⟩⟩
  intro q
  simp [hanRun, Han, edit_iff, ny_iff, and_assoc, or_and_right, exists_or]

def cinKrt (a : Affix) := a.kind == .cin || (a.kind == .krt && ny a)

def CinKrt (a : Affix) := a.kind = .cin ∨ (a.kind = .krt ∧ Ny a)

theorem cinKrt_iff (a : Affix) : cinKrt a = true ↔ CinKrt a := by
  simp [cinKrt, CinKrt, ny_iff]

def longARun (q : Verb) : Bool :=
  edit q (cinKrt q.affix && q.final == 'A') [.augment 'y']

def LongA (q : Verb) : Prop :=
  CinKrt q.affix ∧ q.final = 'A' ∧ Effect q (.augment 'y')

-- coverage: 7.3.33 | exactLongA | Append y to any ā-final base before ciṇ or a ñit or ṇit kṛt.
-- reading: 7.3.33 | exactLongA | Kāśikā takes yuk as belonging to the base with ciṇ or a marked kṛt. A ṇal or taddhita cannot substitute for these. | Segmented final of the verbal base and affix identity with markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.33.htm
theorem exactLongA : RuleExact "7.3.33" longARun LongA := by
  refine ⟨?_, ⟨{ key := "dA", stem := "d".toList, final := 'A', affix := nvul, out := "dAy".toList }, by decide⟩,
    ⟨{ key := "dA", stem := "d".toList, final := 'A', affix := nal, out := "dAy".toList }, by decide⟩⟩
  intro q
  simp [longARun, LongA, edit_iff, cinKrt_iff, and_assoc, or_and_right, exists_or]

/- At 34–35 the proposal being vetoed is a → ā under 7.2.116.
This is a test of the actual penultimate short a. We take the
pinned text of 34, without appending the kam and vam vārttika.
For 35 vaD identifies the independent consonant-final lexical root,
distinct from the a-final substitute of han. -/
def shortSite (q : Verb) := cinKrt q.affix && q.stem.getLast? == some 'a'

def ShortSite (q : Verb) := CinKrt q.affix ∧ ∃ u, q.stem = u ++ ['a']

theorem shortSite_iff (q : Verb) : shortSite q = true ↔ ShortSite q := by
  simp [shortSite, ShortSite, cinKrt_iff, List.getLast?_eq_some_iff]

def highMRun (q : Verb) : Bool :=
  edit q (shortSite q && q.accent == .high && q.final == 'm' &&
    !(q.key == "cam" && q.preverbs.getLast? == some "A")) [.keep]

def HighM (q : Verb) : Prop :=
  ShortSite q ∧ q.accent = .high ∧ q.final = 'm' ∧
    ¬(q.key = "cam" ∧ (∃ u, q.preverbs = u ++ ["A"])) ∧ Effect q .keep

-- coverage: 7.3.34 | exactHighM | With ciṇ or marked kṛt retain penultimate short a in an udātta-upadeśa m-final base except ā-cam.
-- reading: 7.3.34 | exactHighM | Kāśikā identifies the inhibition of upadhā vṛddhi, taking accent at original instruction and excluding ācam. | Original accent, lexical root, preverb sequence, current sounds and affix classification | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.34.htm
theorem exactHighM : RuleExact "7.3.34" highMRun HighM := by
  refine ⟨?_, ⟨{ key := "Sam", stem := "Sa".toList, final := 'm', affix := nvul, out := "Sam".toList, accent := .high }, by decide⟩,
    ⟨{ key := "cam", stem := "ca".toList, final := 'm', affix := nvul, out := "cam".toList, accent := .high, preverbs := ["A"] }, by decide⟩⟩
  intro q
  by_cases h : q.key = "cam" <;> simp [h, highMRun, HighM, edit_iff, shortSite_iff, List.getLast?_eq_some_iff, and_assoc, or_and_right, exists_or]

def janVadhRun (q : Verb) : Bool :=
  edit q (shortSite q && ["jan","vaD"].contains q.key) [.keep]

def JanVadh (q : Verb) : Prop :=
  ShortSite q ∧ (q.key = "jan" ∨ q.key = "vaD") ∧ Effect q .keep

-- coverage: 7.3.35 | exactJanVadh | With ciṇ or marked kṛt retain the penultimate short a of jan and independent vadh.
-- reading: 7.3.35 | exactJanVadh | Kāśikā carries the prohibition of upadhā vṛddhi forward, identifying the consonant-final vadh independently of the substitute ending in a. | Lexical identity, current stem and affix including its markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.35.htm
theorem exactJanVadh : RuleExact "7.3.35" janVadhRun JanVadh := by
  refine ⟨?_, ⟨{ key := "jan", stem := "ja".toList, final := 'n', affix := cin, out := "jan".toList }, by decide⟩,
    ⟨{ key := "vaD", stem := "va".toList, final := 'D', affix := nvul, out := "vAD".toList }, by decide⟩⟩
  intro q
  simp [janVadhRun, JanVadh, edit_iff, shortSite_iff, and_assoc, or_and_right, exists_or]


/-! ## Before ṇi

The citation keys below identify the lexical roots. In particular f
includes both ṛ entries, and rI includes rī and rīṅ. The final of
knūy and kṣmāy is still y at the augmentation step. Loss of this y
by 6.1.66 and any subsequent guṇa are separate. The general puk
rule applies also to ā obtained by allomorphy. Its special competitors
are evaluated on the same pre-augmentation input.
-/

def pukRun (q : Verb) : Bool :=
  edit q (q.affix.kind == .nic &&
    (q.final == 'A' || ["f","hrI","vlI","rI","knUy","kzmAy"].contains q.key)) [.augment 'p']

def Puk (q : Verb) : Prop :=
  q.affix.kind = .nic ∧
    (q.final = 'A' ∨ q.key = "f" ∨ q.key = "hrI" ∨ q.key = "vlI" ∨
      q.key = "rI" ∨ q.key = "knUy" ∨ q.key = "kzmAy") ∧ Effect q (.augment 'p')

-- coverage: 7.3.36 | exactPuk | Append p before ṇi on ṛ, hrī, vlī, rī, knūy, kṣmāy and every ā-final base.
-- reading: 7.3.36 | exactPuk | Kāśikā includes both lexical entries for ṛ and for rī. Puk belongs to the preceding base before later phonology and special exceptions. | Root family, visible form of the base and identity of the ṇi affix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.36.htm
theorem exactPuk : RuleExact "7.3.36" pukRun Puk := by
  refine ⟨?_, ⟨{ key := "knUy", stem := "knU".toList, final := 'y', affix := nic, out := "knUyp".toList }, by decide⟩,
    ⟨{ key := "kf", stem := "k".toList, final := 'f', affix := nic, out := "kfp".toList }, by decide⟩⟩
  intro q
  simp [pukRun, Puk, edit_iff, and_assoc, or_and_right, exists_or]

/- These keys designate śo, cho, ṣo, hveñ, vyeñ, veñ, drinking
pā and the pai of drying included by the Kāśikā. They all present
an ā final at this stage. The separate proposals about protective
pā and about dhūñ and prīñ are not added to this list. -/

def yukRun (q : Verb) : Bool :=
  edit q (q.affix.kind == .nic && q.final == 'A' &&
    ["So","Co","so","hve","vye","ve","pA.drink","pE.dry"].contains q.key) [.augment 'y']

def Yuk (q : Verb) : Prop :=
  q.affix.kind = .nic ∧ q.final = 'A' ∧
    (q.key = "So" ∨ q.key = "Co" ∨ q.key = "so" ∨ q.key = "hve" ∨
      q.key = "vye" ∨ q.key = "ve" ∨ q.key = "pA.drink" ∨ q.key = "pE.dry") ∧ Effect q (.augment 'y')

-- coverage: 7.3.37 | exactYuk | Replace the general puk proposal by appending y for the listed ā allomorphs before ṇi.
-- reading: 7.3.37 | exactYuk | Kāśikā and Nyāsa identify the roots behind the seven citations, including pai in pā and excluding protective pā. | Original lexical identity, actual base after ā substitution and ṇi analysis | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.37.htm
theorem exactYuk : RuleExact "7.3.37" yukRun Yuk := by
  refine ⟨?_, ⟨{ key := "ve", stem := "v".toList, final := 'A', affix := nic, out := "vAy".toList }, by decide⟩,
    ⟨{ key := "pA.protect", stem := "p".toList, final := 'A', affix := nic, out := "pAy".toList }, by decide⟩⟩
  intro q
  simp [yukRun, Yuk, edit_iff, and_assoc, or_and_right, exists_or]

def jukRun (q : Verb) : Bool :=
  edit q (q.affix.kind == .nic && q.key == "vE.dry" && q.final == 'A' &&
    q.sense == .shaking) [.augment 'j']

def Juk (q : Verb) : Prop :=
  q.affix.kind = .nic ∧ q.key = "vE.dry" ∧ q.final = 'A' ∧
    q.sense = .shaking ∧ Effect q (.augment 'j')

-- coverage: 7.3.38 | exactJuk | Append j before ṇi to vā in the shaking sense, taking the ā allomorph of ovai.
-- reading: 7.3.38 | exactJuk | Kāśikā on the shaking sense, with Tattvabodhinī selecting ovai alone. This separates it from the vā of motion and scent used in a different interpretation. | Lexical identity of ovai, actual ā allomorph, meaning and following ṇi | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.38.htm
theorem exactJuk : RuleExact "7.3.38" jukRun Juk := by
  refine ⟨?_, ⟨{ key := "vE.dry", stem := "v".toList, final := 'A', affix := nic, out := "vAj".toList, sense := .shaking }, by decide⟩,
    ⟨{ key := "vE.dry", stem := "v".toList, final := 'A', affix := nic, out := "vAj".toList }, by decide⟩⟩
  intro q
  simp [jukRun, Juk, edit_iff, and_assoc, or_and_right, exists_or]

/-- The unaugmented ī branch is still subject to later strengthening.
The ā branch, including an earlier ā substitution for lī, falls
back on puk when its optional l is declined. -/
def meltRun (q : Verb) : Bool :=
  let choices := if q.key == "lI" && q.final == 'I' then
      [.augment 'n', .keep]
    else if ["lI","lA"].contains q.key && q.final == 'A' then
      [.augment 'l', .augment 'p']
    else ([] : List B172.Edit)
  edit q (q.affix.kind == .nic && q.sense == .meltFat) choices

def Melt (q : Verb) : Prop :=
  q.affix.kind = .nic ∧ q.sense = .meltFat ∧
    ((q.key = "lI" ∧ q.final = 'I' ∧ (Effect q (.augment 'n') ∨ Effect q .keep)) ∨
     ((q.key = "lI" ∨ q.key = "lA") ∧ q.final = 'A' ∧
       (Effect q (.augment 'l') ∨ Effect q (.augment 'p'))))

-- coverage: 7.3.39 | exactMelt | In melting fat, offer n or no addition for lī and l or the usual p for lā before ṇi.
-- reading: 7.3.39 | exactMelt | Kāśikā includes lī and līṅ, distinguishing their ī and ā allomorphs, with the latter grouped with original lā. | Lexical family, current final after any ā substitution, sense and following ṇi | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.39.htm
theorem exactMelt : RuleExact "7.3.39" meltRun Melt := by
  refine ⟨?_, ⟨{ key := "lI", stem := ['l'], final := 'A', affix := nic,
                    out := "lAl".toList, sense := .meltFat }, by decide⟩,
    ⟨{ key := "lI", stem := ['l'], final := 'A', affix := nic,
       out := "lAn".toList, sense := .meltFat }, by decide⟩⟩
  intro q
  by_cases hi : q.final = 'I'
  · have ha : q.final ≠ 'A' := by simp [hi]
    by_cases hk : q.key = "lI" <;>
      simp [meltRun, Melt, hk, hi, ha, edit_iff, or_and_right, exists_or, and_assoc]
  · by_cases ha : q.final = 'A' <;>
      by_cases hk : q.key = "lI" ∨ q.key = "lA" <;>
      simp [meltRun, Melt, hk, hi, ha, edit_iff, or_and_right, exists_or, and_assoc]

def fearRun (q : Verb) : Bool :=
  edit q (q.affix.kind == .nic && q.key == "BI" && q.final == 'I' &&
    q.causer == q.sourceOfFear) [.augment 'z']

def Fear (q : Verb) : Prop :=
  q.affix.kind = .nic ∧ q.key = "BI" ∧ q.final = 'I' ∧
    q.causer = q.sourceOfFear ∧ Effect q (.augment 'z')

-- coverage: 7.3.40 | exactFear | Append ṣ to bhī before ṇi only when the causative agent is the source of fear and ī survives.
-- reading: 7.3.40 | exactFear | Kāśikā distinguishes direct fear from fear of an instrument and excludes the prior ā allomorph. | Root and current final, following ṇi and discourse identities of causer and actual fear source | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.40.htm
theorem exactFear : RuleExact "7.3.40" fearRun Fear := by
  refine ⟨?_, ⟨{ key := "BI", stem := "B".toList, final := 'I', affix := nic, out := "BIz".toList, causer := 4, sourceOfFear := 4 }, by decide⟩,
    ⟨{ key := "BI", stem := "B".toList, final := 'I', affix := nic, out := "BIz".toList, causer := 4, sourceOfFear := 5 }, by decide⟩⟩
  intro q
  simp [fearRun, Fear, edit_iff, and_assoc, or_and_right, exists_or]


def sphayRun (q : Verb) : Bool :=
  edit q (q.affix.kind == .nic && q.key == "sPAy" && q.final == 'y') [.substitute 'v']

def Sphay (q : Verb) : Prop :=
  q.affix.kind = .nic ∧ q.key = "sPAy" ∧ q.final = 'y' ∧ Effect q (.substitute 'v')

-- coverage: 7.3.41 | exactSphay | Replace final y of sphāy by v before ṇi.
-- reading: 7.3.41 | exactSphay | Kāśikā makes v a substitute for the final segment, with no distinct augment. | Lexical identity, base through its final y and affix classification | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactSphay : RuleExact "7.3.41" sphayRun Sphay := by
  refine ⟨?_, ⟨{ key := "sPAy", stem := "sPA".toList, final := 'y', affix := nic, out := "sPAv".toList }, by decide⟩,
    ⟨{ key := "sPAy", stem := "sPA".toList, final := 'y', affix := nic, out := "sPAyv".toList }, by decide⟩⟩
  intro q
  simp [sphayRun, Sphay, edit_iff, and_assoc, or_and_right, exists_or]

def sadRun (q : Verb) : Bool :=
  edit q (q.affix.kind == .nic && q.key == "Sad" && q.final == 'd' &&
    q.sense != .motion) [.substitute 't']

def Sad (q : Verb) : Prop :=
  q.affix.kind = .nic ∧ q.key = "Sad" ∧ q.final = 'd' ∧
    q.sense ≠ .motion ∧ Effect q (.substitute 't')

-- coverage: 7.3.42 | exactSad | Replace final d of śad by t before ṇi outside the motion sense.
-- reading: 7.3.42 | exactSad | Kāśikā contrasts the non-motion use with driving cattle. Separate lengthening of the penultimate vowel is external. | Lexical key and sense of śad, current base and affix classification | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactSad : RuleExact "7.3.42" sadRun Sad := by
  refine ⟨?_, ⟨{ key := "Sad", stem := "Sa".toList, final := 'd', affix := nic, out := "Sat".toList }, by decide⟩,
    ⟨{ key := "Sad", stem := "Sa".toList, final := 'd', affix := nic, out := "Sat".toList, sense := .motion }, by decide⟩⟩
  intro q
  simp [sadRun, Sad, edit_iff, and_assoc, or_and_right, exists_or]

def ruhRun (q : Verb) : Bool :=
  edit q (q.affix.kind == .nic && q.key == "ruh" && q.final == 'h') [.substitute 'p', .keep]

def Ruh (q : Verb) : Prop :=
  q.affix.kind = .nic ∧ q.key = "ruh" ∧ q.final = 'h' ∧ (Effect q (.substitute 'p') ∨ Effect q .keep)

-- coverage: 7.3.43 | exactRuh | Before ṇi optionally replace the final h of ruh by p.
-- reading: 7.3.43 | exactRuh | Kāśikā admits both retention and substitution before guṇa. No p is added after h. | Lexical identity of ruh, current stem and following suffix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.43.htm
theorem exactRuh : RuleExact "7.3.43" ruhRun Ruh := by
  refine ⟨?_, ⟨{ key := "ruh", stem := "ru".toList, final := 'h', affix := nic, out := "rup".toList }, by decide⟩,
    ⟨{ key := "ruh", stem := "ru".toList, final := 'h', affix := nic, out := "ruhp".toList }, by decide⟩⟩
  intro q
  simp [ruhRun, Ruh, edit_iff, and_assoc, or_and_right, exists_or]


/-! ## Short a before k and feminine āp

The analysis isolates the candidate vowel, its immediate successor
and any sounds still intervening between this successor and the
following āp. Where a + ā has coalesced into ā, the gap is empty.
A surviving audible gap blocks the rule. A sup directly before
this āp, even if no longer audible, blocks it too. An earlier sup
somewhere inside the compound does not. The reference word below
retains āp and all remaining segments supplied by the analysis.

Keep separate the *earlier* feminine suffix āp, which can have
been shortened to give the candidate vowel. At 48–49 ask about
masculine use of the base that received this earlier suffix. For
example a newly inflected possessive compound need not inherit
the value for the noun at the end of it.
-/
inductive Position where
  | affix | radical | other
  deriving DecidableEq

inductive Origin where
  | feminineAp | lexicalLong | simple | akac
  deriving DecidableEq

inductive Before where
  | rootEnd | tyak | tyap | other
  deriving DecidableEq

inductive Following where
  | ap | afterSupAp | other
  deriving DecidableEq

structure Feminine where
  left : Text
  vowel : Char
  next : Char
  position : Position
  following : Following
  out : Text
  gap : Text := []
  tail : Text := []
  source : Origin := .simple
  before : Before := .other
  lemma : String := ""
  masculine : Bool := true

def contact (q : Feminine) : Bool :=
  q.vowel == 'a' && q.next == 'k' && q.position == .affix &&
    q.gap.isEmpty && q.following == .ap

def Contact (q : Feminine) : Prop :=
  q.vowel = 'a' ∧ q.next = 'k' ∧ q.position = .affix ∧ q.gap = [] ∧ q.following = .ap

def replaceA (q : Feminine) (extra : Bool) (choices : Text) :=
  contact q && extra &&
    (choices.map fun v => q.left ++ [v,q.next] ++ q.gap ++ 'A' :: q.tail).contains q.out

def Spells (q : Feminine) (v : Char) := q.out = q.left ++ v :: 'k' :: 'A' :: q.tail

theorem replaceA_iff (q : Feminine) (b : Bool) (cs : Text) :
    replaceA q b cs = true ↔ Contact q ∧ b = true ∧ ∃ c ∈ cs, Spells q c := by
  by_cases h : Contact q
  · obtain ⟨ha,hk,hp,hg,hf⟩ := h
    simp [replaceA,contact,ha,hk,hp,hg,hf,Contact,Spells]
    exact fun _ => exists_congr fun _ => and_congr_right fun _ => eq_comm
  · have h' : contact q = false := Bool.eq_false_iff.mpr fun ht => h (by
      simpa [contact, Contact, and_assoc] using ht)
    simp [replaceA,h,h']

private def apCase (l answer : String) (src := Origin.simple) (lemma := "")
    (masc := true) (before := Before.other) : Feminine :=
  { left := l.toList, vowel := 'a', next := 'k', position := .affix, following := .ap,
    out := answer.toList, source := src, lemma := lemma, masculine := masc, before := before }

def apRun (q : Feminine) := replaceA q true ['i']

def Ap (q : Feminine) := Contact q ∧ Spells q 'i'

-- coverage: 7.3.44 | exactAp | Change short a immediately preceding an affixal k to i before āp unless āp follows sup.
-- reading: 7.3.44 | exactAp | Kāśikā allows adjacency after coalescence but rejects an audible gap or direct dependence of āp on a case-ended base. Separate supplements for non-affixal k are excluded. | Segmented site, origin of k, surviving gap, relation of the following āp to sup and remaining material | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.44.htm
theorem exactAp : RuleExact "7.3.44" apRun Ap := by
  refine ⟨?_, ⟨apCase "kAr" "kArikA", by decide⟩,
    ⟨{ apCase "bahuparivrAj" "bahuparivrAjikA" with following := .afterSupAp }, by decide⟩⟩
  intro q
  simp [apRun, Ap, replaceA_iff]


def pronounsRun (q : Feminine) :=
  replaceA q (["yad","tad"].contains q.lemma) ['a']

def Pronouns (q : Feminine) : Prop :=
  Contact q ∧ (q.lemma = "yad" ∨ q.lemma = "tad") ∧ Spells q 'a'

-- coverage: 7.3.45 | exactPronouns | Preserve a at the affixal k site with the pronouns yad and tad.
-- reading: 7.3.45 | exactPronouns | Kāśikā takes yā and sā as identifying the pronouns across their allomorphs. The supplementary lexical prohibitions are separate. | Underlying pronoun identity and the analyzed āp contact of 44 | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.45.htm
theorem exactPronouns : RuleExact "7.3.45" pronounsRun Pronouns := by
  refine ⟨?_, ⟨apCase "t" "takA" .simple "tad", by decide⟩,
    ⟨apCase "s" "sikA" .simple "tad", by decide⟩⟩
  intro q
  simp [pronounsRun, Pronouns, replaceA_iff, and_assoc, or_and_right, exists_or]

/- Include the reported dhātvanta restriction and the supplement on
tyak and tyap discussed at 44. Merely having an earlier lexical ā
instead of feminine āp is insufficient. For 46–48 we combine the
northern prohibition and ordinary change as a two-way choice.
-/
def precedingYK (q : Feminine) :=
  [some 'y', some 'k'].contains q.left.getLast? && q.before == .other

def PrecedingYK (q : Feminine) : Prop :=
  ((∃ u, q.left = u ++ ['y']) ∨ (∃ u, q.left = u ++ ['k'])) ∧
    q.before ≠ .rootEnd ∧ q.before ≠ .tyak ∧ q.before ≠ .tyap

theorem precedingYK_iff (q : Feminine) : precedingYK q = true ↔ PrecedingYK q := by
  cases h : q.before <;> simp [precedingYK,PrecedingYK,h,List.getLast?_eq_some_iff]

def earlierApRun (q : Feminine) :=
  replaceA q (q.source == .feminineAp && precedingYK q) ['i', 'a']

def EarlierAp (q : Feminine) : Prop :=
  Contact q ∧ q.source = .feminineAp ∧ PrecedingYK q ∧ (Spells q 'i' ∨ Spells q 'a')

-- coverage: 7.3.46 | exactEarlierAp | Offer i and a before affixal k for a shortened feminine ā after y or k, with the specified exclusions.
-- reading: 7.3.46 | exactEarlierAp | Kāśikā combines the northern and ordinary readings, applying the root-final exception and the tyak and tyap qualification discussed at 44. | Analyzed contact, feminine provenance of the earlier ā and morphological source of the preceding y or k | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.46.htm
theorem exactEarlierAp : RuleExact "7.3.46" earlierApRun EarlierAp := by
  refine ⟨?_, ⟨apCase "iBy" "iByakA" .feminineAp, by decide⟩,
    ⟨apCase "sunay" "sunayakA" .feminineAp "" true .rootEnd, by decide⟩⟩
  intro q
  simp [earlierApRun, EarlierAp, replaceA_iff, precedingYK_iff, and_assoc, or_and_right, exists_or]

/- For 47 lemma identifies the original feminine constituent, with
eṣā denoting the ṣ-bearing allomorph, not generic etad. Kāśikā
includes bare and prefixed examples. The sup condition excludes
an-eṣā and a-dvā, whose following āp is after internal sup.

Bālamanoramā on 47 distinguishes the sources of the short a.
For eṣā and dvā it is the vowel of akac, whereas for bhastrā,
ajā and jñā the ordinary ka construction necessarily shortens
āp. With svā the latter origin is contrastive. It admits the name
and subordinate uses of svā but excludes pronominal sva with
akac, which retains ordinary 44. Require the actual ṣ in eṣā,
since e.g. etike does not exhibit the option. Outputs still
show the following āp, before dual contraction in dvake, dvike.
-/

def bhastraSite (q : Feminine) :=
  match q.source with
  | .akac => (q.lemma == "ezA" && q.left.getLast? == some 'z') || q.lemma == "dvA"
  | .feminineAp => ["BastrA","ajA","jYA","svA"].contains q.lemma
  | _ => false

def bhastraRun (q : Feminine) := replaceA q (bhastraSite q) ['i', 'a']

def Bhastra (q : Feminine) : Prop :=
  Contact q ∧
    (((q.lemma = "BastrA" ∨ q.lemma = "ajA" ∨ q.lemma = "jYA" ∨ q.lemma = "svA") ∧
       q.source = .feminineAp) ∨
     (((q.lemma = "ezA" ∧ ∃ l, q.left = l ++ ['z']) ∨ q.lemma = "dvA") ∧
       q.source = .akac)) ∧ (Spells q 'i' ∨ Spells q 'a')

-- coverage: 7.3.47 | exactBhastra | Offer a or i for bhastrā, ajā, jñā and svā with shortened āp and for ṣ-bearing eṣā and dvā with akac, subject to contact.
-- reading: 7.3.47 | exactBhastra | Kāśikā and Bālamanoramā include compounds, distinguish akac from shortened āp, and require actual ṣ in eṣā. | Original feminine constituent, site of a before k, akac or other derivational history and immediate sup relation of the following āp | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.47.htm
theorem exactBhastra : RuleExact "7.3.47" bhastraRun Bhastra := by
  refine ⟨?_, ⟨apCase "ez" "ezakA" .akac "ezA", by decide⟩,
    ⟨{ apCase "anez" "anezikA" .akac "ezA" with following := .afterSupAp }, by decide⟩⟩
  intro q
  cases h : q.source <;> simp [bhastraRun, Bhastra, replaceA_iff, bhastraSite, h,
    List.getLast?_eq_some_iff, and_assoc, or_and_right, exists_or]

theorem akacChoices :
    bhastraRun (apCase "ez" "ezakA" .akac "ezA") = true ∧
    bhastraRun (apCase "ez" "ezikA" .akac "ezA") = true ∧
    bhastraRun (apCase "dv" "dvakA" .akac "dvA") = true ∧
    bhastraRun (apCase "dv" "dvikA" .akac "dvA") = true ∧
    bhastraRun (apCase "anaj" "anajakA" .feminineAp "ajA") = true ∧
    bhastraRun (apCase "niHsv" "niHsvikA" .feminineAp "svA") = true := by decide

theorem akacLimits :
    bhastraRun (apCase "et" "etakA" .akac "ezA") = false ∧
    bhastraRun (apCase "sv" "svakA" .akac "svA") = false ∧
    apRun (apCase "sv" "svikA" .akac "svA") = true ∧
    bhastraRun (apCase "dv" "dvakA" .simple "dvA") = false ∧
    bhastraRun { apCase "adv" "advikA" .akac "dvA" with following := .afterSupAp } = false ∧
    bhastraRun { apCase "ez" "ezikA" .akac "ezA" with following := .other } = false ∧
    bhastraRun { apCase "ez" "ezikaA" .akac "ezA" with gap := ['a'] } = false := by decide

def noMasculineRun (q : Feminine) :=
  replaceA q (q.source == .feminineAp && !q.masculine) ['i', 'a']

def NoMasculine (q : Feminine) : Prop :=
  Contact q ∧ q.source = .feminineAp ∧ q.masculine = false ∧ (Spells q 'i' ∨ Spells q 'a')

-- coverage: 7.3.48 | exactNoMasculine | Offer the i and a readings for a shortened feminine ā introduced on a base lacking masculine use.
-- reading: 7.3.48 | exactNoMasculine | Kāśikā evaluates the original host of the feminine suffix. A new suffix introduced after compound formation can have a different host. | Direct āp contact, history of the shortened vowel and masculine use of the host at its original attachment | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.48.htm
theorem exactNoMasculine : RuleExact "7.3.48" noMasculineRun NoMasculine := by
  refine ⟨?_, ⟨apCase "Kawv" "KawvakA" .feminineAp "KawvA" false, by decide⟩,
    ⟨apCase "aKawv" "aKawvakA" .feminineAp "KawvA" true, by decide⟩⟩
  intro q
  simp [noMasculineRun, NoMasculine, replaceA_iff, and_assoc, or_and_right, exists_or]

def teachersRun (q : Feminine) :=
  replaceA q (q.source == .feminineAp && !q.masculine) ['A']

def Teachers (q : Feminine) : Prop :=
  Contact q ∧ q.source = .feminineAp ∧ q.masculine = false ∧ Spells q 'A'

-- coverage: 7.3.49 | exactTeachers | Restore long ā in the environment of 48 in the separate ācārya reading.
-- reading: 7.3.49 | exactTeachers | Kāśikā with Nyāsa takes ā here as obligatory in this reading, displacing both the shortening and i substitution. | Contact, original feminine ā and masculine use of the host as analyzed in 48 | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.49.htm
theorem exactTeachers : RuleExact "7.3.49" teachersRun Teachers := by
  refine ⟨?_, ⟨apCase "Kawv" "KawvAkA" .feminineAp "KawvA" false, by decide⟩,
    ⟨apCase "Kawv" "KawvakA" .feminineAp "KawvA" false, by decide⟩⟩
  intro q
  simp [teachersRun, Teachers, replaceA_iff, and_assoc, or_and_right, exists_or]


/-! ## The ṭh of an affix

Take the sound analysis of the Kāśikā. In e.g. ṭhaka, ṭh is
the substituted segment, while all accompanying suffix material
remains. Markers are already separated. This is the general
proposal, before 51 and before actually applying the irregular
uṇādi prescriptions that account for kaṇṭha and the like.
-/
structure Tha where
  position : Position
  sounds : Text
  answer : Text

def thaRun (q : Tha) :=
  q.position == .affix && q.sounds.head? == some 'W' &&
    q.answer == ['i','k'] ++ q.sounds.drop 1

def ThaReplacement (q : Tha) : Prop :=
  q.position = .affix ∧ ∃ rest, q.sounds = 'W' :: rest ∧ q.answer = 'i' :: 'k' :: rest

-- coverage: 7.3.50 | exactTha | Substitute ik for the ṭh heading an affix after a base, preserving the whole remaining suffix.
-- reading: 7.3.50 | exactTha | Kāśikā on the segmental substitution, evaluated before the following k exception and separate uṇādi overrides. | Position relative to aṅga, affix or other segment sequence and proposed replacement | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
theorem exactTha : RuleExact "7.3.50" thaRun ThaReplacement := by
  refine ⟨?_, ⟨⟨.affix, ['W','a'], ['i','k','a']⟩, rfl⟩,
    ⟨⟨.radical, ['W','a'], ['i','k','a']⟩, rfl⟩⟩
  rintro ⟨p, w, result⟩
  cases w <;> simp [thaRun, ThaReplacement, and_assoc]


/-! ## Overrides of ordinary initial vṛddhi

The placement rules above decide *where* to grade. For 1 and 3
the input isolates that ordinary target, which may be the initial
member or a second member chosen by another rule. The preceding and
following material of the compound is retained. This makes it
possible to test both Devikākūla and eastern Pūrva-devikā without
substituting in every occurrence of the name. In su-devikā with the
ordinary first target su, the lexical test thus fails. At 1 we use
the citation dityavāṭ before its independent weak alternation.
-/

structure Focus where
  target : Member
  affix : Affix
  out : Text
  earlier : Text := []
  later : Text := []
  padaBreak : Bool := false

def frame (q : Focus) (t : Text) := q.earlier ++ t ++ q.later

def devikaRun (q : Focus) :=
  marked q.affix &&
  ["devikA","SiMSapA","dityavAw","dIrGasatra","Sreyas"].contains (name q.target) &&
  q.out == frame q (q.target.onset ++ ['A'] ++ q.target.rest)

def Devika (q : Focus) : Prop :=
  Marked q.affix ∧
    (name q.target = "devikA" ∨ name q.target = "SiMSapA" ∨ name q.target = "dityavAw" ∨
      name q.target = "dIrGasatra" ∨ name q.target = "Sreyas") ∧
    q.out = q.earlier ++ q.target.onset ++ 'A' :: (q.target.rest ++ q.later)

-- coverage: 7.3.1 | exactDevika | Substitute ā for the targeted first vowel of Devikā, śiṃśapā, dityavāṭ, dīrghasatra or śreyas, including inside compounds.
-- reading: 7.3.1 | exactDevika | Kāśikā with Nyāsa's vowel-based interpretation includes a name at the beginning of a compound and as a separately targeted latter member. The vahīnara supplement is separate. | Ordinary grading location from the applicable placement rule, segmented lexical constituent, surroundings and affix markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.1.htm
theorem exactDevika : RuleExact "7.3.1" devikaRun Devika := by
  refine ⟨?_, ⟨{ target := wordAt "d" .e "vikA", affix := an,
                   earlier := "pUrva".toList, out := "pUrvadAvikA".toList }, by decide⟩,
    ⟨{ target := wordAt "s" .u "", affix := an,
       later := "devikA".toList, out := "sudAvikA".toList }, by decide⟩⟩
  intro q
  simp [devikaRun, Devika, marked_iff, frame, and_assoc]

/- At 2 the distinct operations affect the initial vowel and the
entire final ya or yu. Use mitrayu as spelled in the commentary
for the item mittrayu in the pinned text. The a following y in
the replacement's citation is for pronunciation on Bālamanoramā's
analysis, so the working substitute is iy. The new a + i junction
has not yet been contracted. -/
structure Iya where
  affix : Affix
  base : String
  out : Text

def iyaRun (q : Iya) :=
  marked q.affix && ["kekaya","mitrayu","pralaya"].contains q.base &&
  q.out == B171.gradeFirst (q.base.toList.dropLast.dropLast ++ ['i','y'])

def IyaReading (q : Iya) :=
  Marked q.affix ∧
    ((q.base = "kekaya" ∧ q.out = "kEkaiy".toList) ∨
     (q.base = "mitrayu" ∧ q.out = "mEtraiy".toList) ∨
     (q.base = "pralaya" ∧ q.out = "prAlaiy".toList))

-- coverage: 7.3.2 | exactIya | Replace final ya or yu by iy in the three cited bases under a marked taddhita, retaining independent first-vowel vṛddhi.
-- reading: 7.3.2 | exactIya | Nyāsa on the extent of the y-initial portion, Bālamanoramā on the pronunciation vowel and Tattvabodhinī on the survival of initial vṛddhi. | Canonical lexical base, following affix and markers, output before vowel junction | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.2.htm
theorem exactIya : RuleExact "7.3.2" iyaRun IyaReading := by
  refine ⟨?_, ⟨⟨vun, "mitrayu", "mEtraiy".toList⟩, by decide⟩,
    ⟨⟨an, "pralaya", "prAlaya".toList⟩, by decide⟩⟩
  intro q
  simp only [iyaRun, Bool.and_eq_true, List.contains_iff_mem, List.mem_cons,
    List.not_mem_nil, or_false, beq_iff_eq, marked_iff, IyaReading, and_assoc]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨(h|h|h), he⟩ <;> rw [h] at he
    · exact .inl ⟨h, he⟩
    · exact .inr (.inl ⟨h, he⟩)
    · exact .inr (.inr ⟨h, he⟩)
  · rintro (⟨h,he⟩|⟨h,he⟩|⟨h,he⟩) <;> rw [h,he] <;> decide


/- At 3 the actual pada edge lies immediately before the selected
vowel. An earlier y or v which is in another constituent is not
part of this member's onset. In particular a glide from the first
member does not qualify when only the second member is targeted.
-/

def aic (m : Member) : Option Text :=
  let insertion := fun v g => m.onset.dropLast ++ [v,g,sound m.vowel] ++ m.rest
  match m.onset.getLast? with
  | some 'y' => some (insertion 'E' 'y')
  | some 'v' => some (insertion 'O' 'v')
  | _ => none

def AtGlide (m : Member) (out : Text) :=
  ∃ u, (m.onset = u ++ ['y'] ∧ out = u ++ 'E' :: 'y' :: sound m.vowel :: m.rest) ∨
       (m.onset = u ++ ['v'] ∧ out = u ++ 'O' :: 'v' :: sound m.vowel :: m.rest)

theorem aic_iff (m : Member) (t : Text) : aic m = some t ↔ AtGlide m t := by
  constructor
  · unfold aic
    split
    · rename_i h
      obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp h
      intro he
      exact ⟨u, .inl ⟨hu, by simpa [hu] using (Option.some.inj he).symm⟩⟩
    · rename_i h
      obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp h
      intro he
      exact ⟨u, .inr ⟨hu, by simpa [hu] using (Option.some.inj he).symm⟩⟩
    · simp
  · rintro ⟨u, (⟨h,rfl⟩ | ⟨h,rfl⟩)⟩ <;> simp [aic,h]

def glideRun (q : Focus) :=
  marked q.affix && q.padaBreak && (aic q.target).map (frame q) == some q.out

def Glide (q : Focus) : Prop :=
  Marked q.affix ∧ q.padaBreak = true ∧
    ∃ t, AtGlide q.target t ∧ q.out = q.earlier ++ t ++ q.later

-- coverage: 7.3.3 | exactGlide | Preserve the targeted first vowel and insert ai before a preceding pada-final y or au before a preceding pada-final v.
-- reading: 7.3.3 | exactGlide | Kāśikā requires the actual prospect of grade in this constituent. The onset test includes member-internal glides and excludes a glide belonging to another member. | Ordinary grading target with onset, pada boundary immediately before its first vowel, surrounding material and affix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.3.htm
theorem exactGlide : RuleExact "7.3.3" glideRun Glide := by
  refine ⟨?_, ⟨{ target := wordAt "vy" .aa "karaRa", padaBreak := true, affix := an,
                   out := "vEyAkaraRa".toList }, by decide⟩,
    ⟨{ target := wordAt "" .a "SIti", earlier := "dvy".toList, padaBreak := true,
       affix := than, out := "dvEyaSIti".toList }, by decide⟩⟩
  intro q
  cases h : aic q.target <;>
    simp [glideRun, Glide, marked_iff, ← aic_iff, h, frame, and_assoc]
  exact fun _ _ => eq_comm

/-- Use the non-derived analysis expressly given at 5. There the
exception itself licenses insertion without needing a prior pada
edge. Only the independent lexical base qualifies. -/
def figRun (q : Focus) :=
  marked q.affix && q.earlier.isEmpty && q.later.isEmpty &&
    name q.target == "nyagroDa" && (aic q.target == some q.out)

def Fig (q : Focus) :=
  Marked q.affix ∧ q.earlier = [] ∧ q.later = [] ∧
    name q.target = "nyagroDa" ∧ AtGlide q.target q.out

-- coverage: 7.3.5 | exactFig | Insert ai before y in independent nyagrodha under the marked taddhita condition, retaining the first vowel.
-- reading: 7.3.5 | exactFig | Kāśikā and Nyāsa on the underived lexical analysis, where this is a positive prescription limited to the simple base. | Segmented lexical item, other compound material and affix with markers | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.5.htm
theorem exactFig : RuleExact "7.3.5" figRun Fig := by
  refine ⟨?_, ⟨{ target := wordAt "ny" .a "groDa", affix := an,
                   out := "nEyagroDa".toList }, by decide⟩,
    ⟨{ target := wordAt "ny" .a "groDa", affix := an, later := "mUla".toList,
       out := "nEyagroDamUla".toList }, by decide⟩⟩
  intro q
  simp [figRun, Fig, marked_iff, aic_iff, and_assoc]

theorem eastDevika :
    easternRun (sample (wordAt "p" .uu "rva") (wordAt "d" .e "vikA") an
      [.direction, .eastern, .villageName] (false, true) "pUrva" "dEvikA") = true ∧
    devikaRun { target := wordAt "d" .e "vikA", affix := an, earlier := "pUrva".toList, out := "pUrvadAvikA".toList } = true ∧
    devikaRun { target := wordAt "d" .e "vikA", affix := an, earlier := "pUrva".toList, out := "pUrvadEvikA".toList } = false := by decide

end Panini.Certified.VrddhiBases
