import Panini.Grammar.HiddenAffix
import Panini.Grammar.Perfect
import Panini.Integration.Nasal
import Panini.Integration.Strong
import Panini.Batch.B002
import Panini.Batch.B004
import Panini.Batch.B007
import Panini.Batch.B152
import Panini.Batch.B155
import Panini.Batch.B156
import Panini.Batch.B160
import Panini.Batch.B161
import Panini.Batch.B166
import Panini.Batch.B173
import Panini.Batch.B179
import Panini.Batch.B185
import Panini.Batch.B199
import Panini.Batch.B200

/-!
# Which history may a later operation consult?

We compare the IAST token calculation of B003, the sound calculation of
Elision and the deletion records of B004. An edit has an identified
source. We never infer the identity of a vanished token from its spelling.
The external inputs are the segmented material, the grammatical dependency
of the edit and the particular operation to be performed. The one-sound
comparison restricts the cause to an independent change or a following
nonempty trigger, excluding varac. Long vowels remain distinct.

The examples and interpretation of the temporary copy input follow the
Kāśikā and Nyāsa. We test individual consequences in the indicated
environments, with unrelated restrictions and accent outside the model.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.56.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.57.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.58.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.59.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.60.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.61.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.62.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.63.htm
-/

namespace Panini.Derivation.Transfer

open Panini.Batch Panini.Grammar Panini.Integration
open B126 (Phone Form)

def phone : Phone → B163.Phone
  | .p x => .listed x
  | .aa => .aa | .ii => .ii | .uu => .uu | .rr => .rr

def token (x : Phone) : String := Nasal.iast (phone x)

def slp (x : Phone) : Char := Strong.slp (phone x)

def say (xs : Form) : String := String.join (xs.map token)

-- connects: Panini.Batch.B003 | Panini.Batch.B126 | vowel_test | The same vowel decision on all supported quantities in the token and interval calculations.
-- connects: Panini.Batch.B004 | Panini.Batch.B126 | vowel_test | Equality also holds for the SLP1 spelling of each phone.
theorem vowel_test (x : Phone) :
    B003.vowel (token x) = x.vowel ∧ B004.vowel (slp x) = x.vowel := by
  cases x with
  | p x => cases x <;> decide
  | _ => decide

inductive Trigger where
  | independent
  | following (head : Phone) (rest : Form) (doubles : Bool)
  deriving DecidableEq, Repr

def Trigger.elision : Trigger → Elision.Cause
  | .independent => .independent
  | .following _ _ false => .following
  | .following h r true => .reduplicating ⟨h.radical, r.map Phone.radical⟩

def Trigger.letters : Trigger → Option B003.Trigger
  | .independent => none
  | .following h r d => some ⟨(h :: r).map token, d⟩

structure Edit where
  old : Phone
  now : Form
  why : Trigger
  deriving DecidableEq, Repr

def Edit.elision (e : Edit) : Elision.Substitution Phone :=
  ⟨⟨e.old, ⟨e.old.radical, []⟩⟩, e.now.map Phone.radical, e.why.elision⟩

def Edit.letters (e : Edit) (pre post : Form) : B003.LocalEdit :=
  ⟨pre.map token, [token e.old], e.now.map token, post.map token, e.why.letters⟩

def Edit.read (e : Edit) (op : Elision.Alvidhi) : Form :=
  if e.old.vowel && e.why.elision.permits op then [e.old] else e.now

def purpose : B003.Purpose → Elision.Alvidhi
  | .preceding => .preceding
  | .padaEnd => .special .padaEnd
  | .copy => .copy

-- connects: Panini.Elision | Panini.Batch.B126 | sound_view | Forgetting quantity after selection agrees with the sound-level view, including every named special operation.
theorem sound_view (e : Edit) (op : Elision.Alvidhi) :
    (e.read op).map Phone.radical = e.elision.view op := by
  simp [Edit.read, Edit.elision, Elision.Substitution.view, Elision.Form.singleVowel,
    Elision.Form.startsWithVowel, Phone.vowel]
  split <;> rfl

private theorem starts (x : Phone) (xs : Form) :
    Elision.Form.startsWithVowel ⟨x.radical, xs.map Phone.radical⟩ = x.vowel := by
  simp [Elision.Form.startsWithVowel, Phone.vowel]

-- connects: Panini.Elision | Panini.Batch.B003 | token_view | The selected input spelling agrees in arbitrary left and right contexts for the three overlapping operations.
theorem token_view (e : Edit) (op : B003.Purpose) (pre post : Form) :
    B003.view (e.letters pre post) op = (pre ++ e.read (purpose op) ++ post).map token := by
  obtain ⟨old, now, why⟩ := e
  cases why with
  | independent => cases op <;> simp [Edit.letters, Edit.read, B003.view, B003.LocalEdit.surface,
      Trigger.letters, Trigger.elision, Elision.Cause.permits, purpose]
  | following h r d =>
    cases d <;> cases op <;>
      simp [Edit.letters, Edit.read, B003.view, B003.LocalEdit.surface, B003.LocalEdit.original,
        Trigger.letters, Trigger.elision, Elision.Cause.permits, purpose, starts,
        (vowel_test h).1, (vowel_test old).1, Bool.and_comm]
    all_goals split <;> simp_all

-- coverage: 1.1.60 | disappearance | Lopa of this one occupied position is exactly an empty replacement, independent of the surviving context.
-- connects: Panini.Batch.B003 | Panini.Elision | disappearance | Token and sound histories detect the same local loss before any restoration for another operation.
theorem disappearance (e : Edit) (pre post : Form) :
    (B003.lopa (e.letters pre post).old (e.letters pre post).now = true ↔ e.now = []) ∧
    (Elision.isLopa (some e.elision.source.form) e.elision.result = true ↔ e.now = []) := by
  simp [B003.lopa, Edit.letters, Edit.elision, Elision.isLopa]

/-! ## Two opposite consequences of 1.1.57

In the paṭu example, ṭi deletion before ṇic is supplied. We test only
the candidate change of the preceding a by 7.2.116. In particular the
vowel restored for the upadhā test is not a new target of final grade.
The second case is nasal loss before lyap. The four lexical examples
below are from the Kāśikā, with ā as a preverb already supplied for
the two examples outside B161's inventory of first members.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.37.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.38.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.71.htm
-/

def gradeAt (xs : List Char) (c : Char) (e : Edit) (op : Elision.Alvidhi) :=
  let remnant := xs ++ ['a', c]
  if B004.penult (remnant ++ (e.read op).map slp) = some 'a' then
    B170.strengthen (.ordinary .nit) remnant
  else remnant

def nicDeletion (v : Phone) : Edit := ⟨v, [], .following (.p .i) [] false⟩

-- connects: Panini.Batch.B004 | Panini.Batch.B170 | upadha | Original penult versus exposed penult changes the result of ṇ-conditioned strengthening.
-- coverage: 1.1.57 | upadha | A deleted final vowel before ṇic still prevents treating a in aC as the original penult.
theorem upadha (xs : List Char) (c : Char) (hc : B170.vocalic c = false)
    (hne : c ≠ 'a') (v : Phone) :
    gradeAt xs c (nicDeletion v) .preceding =
      xs ++ [if v.vowel then 'a' else 'A', c] ∧
    gradeAt xs c (nicDeletion v) .elsewhere = xs ++ ['A', c] := by
  have he := B170.marked_penultimate xs c .nit (.inr rfl) hc
  cases hv : v.vowel <;>
    simp [gradeAt, nicDeletion, Edit.read, Trigger.elision, Elision.Cause.permits,
      B004.penult, hv, hne, he]

theorem patu :
    gradeAt ['p'] 'w' (nicDeletion (.p .u)) .preceding = "paw".toList ∧
    gradeAt ['p'] 'w' (nicDeletion (.p .u)) .elsewhere = "pAw".toList := by decide

/-- B003.lyap supplies its markers and audible onset y only. Supply the
remaining a explicitly for the complete exponent ya. The underlying
identity is ktvā. In this pair the inherited kṛt and avyaya properties
have separate consequences, while the onset test sees ya. -/
def lyap : Elision.Substitution B003.Script :=
  ⟨⟨B003.ktva, ⟨.t, [.v, .a]⟩⟩, [.y, .a], .independent⟩

def isKrt (x : Elision.Substitution B003.Script) : Bool :=
  x.answers (.grammatical (· == B003.ktva))

def supAfter (x : Elision.Substitution B003.Script) : List B031.Action :=
  let avyaya := x.answers (.grammatical fun s =>
    s == B003.ktva && B002.krtIndeclinable .ktva)
  B031.external (if avyaya then .simpleAvyaya else .ordinary) (.sup .nom .sg)

def lyapAffix (x : Elision.Substitution B003.Script) : B126.Affix :=
  ⟨if isKrt x then .krt else .other,
   if B003.lyap.contains (.it "p") then [.p] else [], (x.view .elsewhere).map Phone.p⟩

def itDefault (x : Elision.Substitution B003.Script) : B166.Augment :=
  B166.usualIt .ardha ((x.view .elsewhere).map fun x => token (.p x))

/-- The computation at 7.2.35 is only a default onset test, before
lexical restrictions. In the control we remove inherited status while
leaving the new sounds and actual p marker intact. -/
def unlinked := {lyap with source := {lyap.source with label := B003.lyap}}

-- connects: Panini.Elision | Panini.Batch.B126 | inheritance | The inherited kṛt designation interacts with the new suffix's own p marker in tuk.
-- connects: Panini.Batch.B002 | Panini.Batch.B031 | inheritance | The inherited indeclinable status makes the external su disappear by luk.
-- connects: Panini.Batch.B003 | Panini.Batch.B166 | inheritance | Both onset tests see y in lyap, regardless of the source t.
-- coverage: 1.1.56 | inheritance | Kṛt and avyaya functions survive ktvā to lyap but the former t onset cannot license iṭ.
-- coverage: 6.1.71 | inheritance | Short final vowels acquire t through inherited kṛt status and direct p marking.
-- coverage: 2.4.82 | inheritance | The external nominative singular ending is suppressed on the inherited indeclinable.
theorem inheritance (pre : Form) (x : Phone) :
    (B126.beforeKrt pre x (lyapAffix lyap) = pre ++ [x, .p .t] ↔ x.short = true) ∧
    B126.beforeKrt pre x (lyapAffix unlinked) = pre ++ [x] ∧
    supAfter lyap = [.luk] ∧ supAfter unlinked = [.keep] ∧
    B003.gerundStep lyap.source.label B003.lyap = (true, some ["y"]) ∧
    itDefault lyap = .zero ∧ itDefault unlinked = .zero ∧
    B166.usualIt .ardha (B003.audible lyap.source.label) = .i := by
  refine ⟨?_, ?_, by decide⟩
  · rw [B126.krt_tuk_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl, by decide⟩⟩
  · cases hs : x.short <;> simp only [B126.beforeKrt, hs] <;> rfl

inductive NasalRoot where
  | gam | han | yam | ram
  deriving DecidableEq, Repr

def NasalRoot.initial : NasalRoot → Sound
  | .gam => .g | .han => .h | .yam => .y | .ram => .r

def NasalRoot.final (r : NasalRoot) : Sound := if r = .han then .n else .m
def NasalRoot.prefix (r : NasalRoot) := if r = .gam ∨ r = .han then "ā" else "pra"
def NasalRoot.openPart (r : NasalRoot) : Form := [.p r.initial, .p .a]
def NasalRoot.root (r : NasalRoot) := say (r.openPart ++ [.p r.final])

def NasalRoot.choices (r : NasalRoot) : List String :=
  if r.prefix = "pra" then B161.absolutiveChoices .ordinary (some .pra) "ktvā"
  else ["lyap"]

def NasalRoot.edit (r : NasalRoot) : Edit :=
  ⟨.p r.final, [], .following (.p .y) [.p .a] false⟩

def attach (b : Form) (x : Elision.Substitution B003.Script) : String :=
  let a := lyapAffix x
  let left := match b.reverse with
    | [] => []
    | c :: cs => B126.beforeKrt cs.reverse c a
  say (left ++ a.body)

def gerunds (r : NasalRoot) : List String :=
  if "lyap" ∉ r.choices ∨ supAfter lyap ≠ [.luk] ∨ itDefault lyap ≠ .zero then []
  else (B152.finalNasal r.root .lyap).filterMap fun w =>
    let b := if w = r.root then r.openPart ++ [.p r.final]
             else r.openPart ++ r.edit.read .preceding
    if say b = w then some (r.prefix ++ attach b lyap) else none

-- connects: Panini.Batch.B152 | Panini.Batch.B126 | gerund_paths | Only the shortened m-final branch and the obligatory n loss expose a short vowel for tuk.
-- connects: Panini.Batch.B161 | Panini.Batch.B152 | gerund_paths | In the two pra examples the actual substitution selects the lyap deletion regime.
-- coverage: 1.1.57 | gerund_paths | Loss of a consonant fails the vowel condition, so the lost nasal cannot prevent tuk in āgatya.
-- coverage: 6.4.38 | gerund_paths | M-final roots preserve both variants but han gives āhatya only.
theorem gerund_paths (r : NasalRoot) :
    r.edit.read .preceding = [] ∧
    gerunds r = (r.prefix ++ say r.openPart ++ "tya") ::
      (if r = .han then [] else [r.prefix ++ r.root ++ "ya"]) := by
  cases r <;> decide

theorem nasal_contrasts :
    gerunds .gam = ["āgatya", "āgamya"] ∧ gerunds .han = ["āhatya"] ∧
    gerunds .yam = ["prayatya", "prayamya"] ∧ gerunds .ram = ["praratya", "praramya"] ∧
    "āgaya" ∉ gerunds .gam ∧ "āhanya" ∉ gerunds .han := by decide

/-! ## Word end and phonetic doubling

Two different prohibitions of 1.1.58. We contrast the actual trigger
with the input that the unrestricted preceding test would have seen.
The changed sounds stay in the word. In dadhi and madhu we take the
ordinary optional doubling branch of 8.4.47, including assimilation
of the first dh. No special school restrictions are applied.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.111.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.4.47.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.4.53.htm
-/

def asEdit : Edit :=
  ⟨.p .a, if B156.stems (.root "" "as") B156.tas false = ["s"] then [] else [.p .a],
    .following (.p .t) [.p .a, .p .s] false⟩

def leftOfStas (pre : Form) (op : Elision.Alvidhi) : Form :=
  let right := asEdit.read op ++ [.p .s, .p .t, .p .a, .p .s]
  let boundary := if right.head?.any Phone.vowel then B126.beforeVowel (.p .au)
                  else [.p .au]
  pre ++ boundary

-- connects: Panini.Batch.B156 | Panini.Batch.B126 | word_edge | Deleting a in as before tas prevents the final au of the preceding word from expanding.
-- coverage: 1.1.58 | word_edge | Word-end test before staḥ, with kau and yau as instances of the arbitrary left context.
-- coverage: 6.4.111 | word_edge | The weak tas stem loses a while the strong ti stem preserves it.
theorem word_edge (pre : Form) :
    B156.derive (.root "" "as") B156.tas = ["stas"] ∧
    B156.derive (.root "" "as") B156.ti = ["asti"] ∧
    leftOfStas pre (.special .padaEnd) = pre ++ [.p .au] ∧
    leftOfStas pre .preceding = pre ++ [.aa, .p .v] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

inductive BeforeAtra where
  | dadhi | madhu
  deriving DecidableEq, Repr

def BeforeAtra.initial : BeforeAtra → Sound
  | .dadhi => .d | .madhu => .m

def BeforeAtra.last : BeforeAtra → Sound
  | .dadhi => .i | .madhu => .u

def BeforeAtra.edit (w : BeforeAtra) : Edit :=
  ⟨.p w.last, B126.beforeVowel (.p w.last), .following (.p .a) [.p .t, .p .r, .p .a] false⟩

def geminate (w : BeforeAtra) (op : Elision.Alvidhi) : List String :=
  let afterDh := (w.edit.read op).map Phone.radical
  let tail := w.edit.now ++ [.p .a, .p .t, .p .r, .p .a]
  match afterDh with
  | [x] =>
    (B199.gemination .literal [w.initial, .a] .dh x [.a, .t, .r, .a]).map fun ds =>
      let surface := match ds with
        | [.dh, .dh] => [B200.before .dental true true .dh, Sound.dh]
        | _ => ds
      say (([w.initial, .a] ++ surface).map Phone.p ++ tail)
  | _ => []

-- connects: Panini.Batch.B004 | Panini.Batch.B126 | glide_doubling | The short-vowel SLP1 glide agrees with the sound retained for doubling.
-- connects: Panini.Batch.B199 | Panini.Batch.B200 | glide_doubling | Doubling is followed by jaś assimilation of the first dh before dh.
-- coverage: 1.1.58 | glide_doubling | Using the displaced vowel would incorrectly remove the doubled option before atra.
-- coverage: 8.4.47 | glide_doubling | Ordinary dh may double before y and v created by vowel contact.
theorem glide_doubling (w : BeforeAtra) :
    (w.edit.read (.special .doubling)).map slp =
      B004.glide [slp (.p w.last)] "atra".toList ∧
    geminate w (.special .doubling) =
      (if w = .dadhi then ["dadhyatra", "daddhyatra"] else ["madhvatra", "maddhvatra"]) ∧
    geminate w .preceding = (geminate w (.special .doubling)).take 1 := by
  cases w <;> decide

/-! ## Reduplication versus phonetic doubling

Ordinary third-person active perfect, direct contact, gam and han.
The singular is a control on the k test only. In the dual and plural
the same underlying transfer of p status used by Perfect determines
medial deletion. The surviving cluster cannot itself be parsed as
a copyable block. At this point we query 1.1.59 for the copy alone.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.5.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.98.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.54.htm
-/

inductive WeakRoot where
  | gam | han
  deriving DecidableEq, Repr

def WeakRoot.name : WeakRoot → String
  | .gam => "gam" | .han => "han"

def kit (r : WeakRoot) (n : B063.Count) :=
  B004.asK [.root ⟨r.name.toList, false⟩] (Perfect.input n)

def stem (r : WeakRoot) (n : B063.Count) :=
  B155.lopa .ordinary [] r.name.toList (Perfect.ending n).text.toList
    (if kit r n then .kit else .unmarked)

-- connects: Panini.Grammar.Perfect | Panini.Batch.B155 | deletion | Keeping p from tip prevents ṇal from causing the same medial loss as atus and us.
-- connects: Panini.Batch.B004 | Panini.Batch.B155 | deletion | The computed liṭ k status selects the immediate root cluster.
-- coverage: 6.4.98 | deletion | Gam and han before atus and us lose their short medial vowel, contrasted with third singular.
theorem deletion (r : WeakRoot) (n : B063.Count) :
    (kit r n = true ↔ n ≠ .sg) ∧
    stem r n = (if n = .sg then r.name.toList
                else if r = .gam then "gm".toList else "hn".toList) := by
  cases r <;> cases n <;> decide

def nucleus (r : WeakRoot) (n : B063.Count) : Edit :=
  let new := if stem r n = r.name.toList then [Phone.p .a] else []
  let why := match (Perfect.ending n).text.toList with
    | ['a','t','u','s'] => Trigger.following (.p .a) [.p .t, .p .u, .p .s] true
    | ['u','s'] => .following (.p .u) [.p .s] true
    | _ => .following (.p .a) [] true
  ⟨.p .a, new, why⟩

def copyPart (r : WeakRoot) (n : B063.Count) (op : Elision.Alvidhi) : Option String := do
  guard (n ≠ .sg)
  let raw := stem r n
  let w := raw.take 1 ++ ((nucleus r n).read op).map slp ++ (raw.drop 1)
  let b : B179.Copy ← match w with
    | ['g','a','m'] => some ⟨[.g], .a, [.m]⟩
    | ['h','a','n'] => some ⟨[.h], .a, [.n]⟩
    | _ => none
  let reduced := B179.reduceCopy .other false b
  guard (reduced.v = .a ∧ reduced.coda = [])
  let [first] := reduced.onset | none
  let initial := if first = .jh then B200.onset true .palatal true true else first
  return say [.p initial, .p .a]

def perfect (r : WeakRoot) (n : B063.Count) (op : Elision.Alvidhi) : Option String := do
  guard (n ≠ .sg)
  let copied ← copyPart r n op
  let tail := String.mk (stem r n).tail
  let [first] := B173.initials r.name tail [] (some .lit) | none
  let initial := if first = 'G' then "gh" else String.singleton first
  Perfect.atPause (copied ++ initial ++ tail ++ (Perfect.ending n).text).toList

-- connects: Panini.Elision | Panini.Batch.B179 | temporary | The restored vowel licenses the copy and its subsequent reduction only.
-- connects: Panini.Batch.B155 | Panini.Batch.B173 | temporary | The second occurrence shows gm or ghn, keeping the effect of the deletion.
-- connects: Panini.Batch.B179 | Panini.Batch.B200 | temporary | The h onset passes through jh then j in the copy but gh in the surviving cluster.
-- coverage: 1.1.59 | temporary | Vowel-initial reduplicating atus and us restore the missing a for copying alone on these two roots.
theorem temporary (r : WeakRoot) (n : B063.Count) (hn : n ≠ .sg) :
    (nucleus r n).read .copy = [.p .a] ∧
    (nucleus r n).now = [] ∧
    perfect r n (.special .doubling) = none ∧
    perfect r n .copy = some ((if r = .gam then "jagm" else "jaghn") ++
      (if n = .du then "atuḥ" else "uḥ")) := by
  cases r <;> cases n <;> first | contradiction | decide

theorem temporary_iff (r : WeakRoot) (n : B063.Count) (h : Phone) (t : Form)
    (d : Bool) (hn : n ≠ .sg) :
    ({nucleus r n with why := .following h t d} : Edit).read .copy = [.p .a] ↔
      d = true ∧ h.vowel = true := by
  have hz := (temporary r n hn).2.1
  have ho : (nucleus r n).old = .p .a := rfl
  cases d <;> simp [Edit.read, Trigger.elision, Elision.Cause.permits, starts, hz, ho,
    show Phone.vowel (.p .a) = true by decide]

/-! ## From deletion of a block to recognition of a missing suffix

In this part a vacant result means no whole-affix witness was recovered
by this method. In particular, the remaining sounds of a partial deletion
are still available to other operations. The two maps below make their
decisions independently from the same segmented input.
-/

def prescription : B004.Lumat → Elision.Lumat
  | .luk => .luk | .shlu => .shlu | .lup => .lup

def loss : Option B004.Lumat → Elision.Loss
  | none => .plain
  | some m => .named (prescription m)

structure Gap where
  label : Option B004.Lost
  before : Form
  first : Phone
  more : Form
  after : Form
  manner : Option B004.Lumat
  deriving DecidableEq, Repr

def Gap.detail (d : Gap) : B004.Deletion :=
  ⟨d.label, d.before.map slp, slp d.first, d.more.map slp, d.after.map slp, d.manner⟩

def Gap.recover (d : Gap) : Elision.Slot B004.Lost :=
  match d.label, d.before, d.after with
  | some x, [], [] =>
    .elided (loss d.manner) ⟨x, ⟨d.first.radical, d.more.map Phone.radical⟩⟩
  | _, _, _ => .vacant

-- connects: Panini.Batch.B004 | Panini.Elision | recognition | Segmental deletion and the whole-slot model agree on all inherited suffix licences and the particular named loss.
-- coverage: 1.1.61 | recognition | All three names require loss of the entire suffix and come from the prescription.
-- coverage: 1.1.62 | recognition | A remaining fragment defeats recovery through the deleted suffix as a whole.
-- coverage: 1.1.63 | recognition | Exactly the unnamed whole-affix loss also passes the original label to aṅga tests.
theorem recognition (d : Gap) :
    d.recover.condition .other = d.detail.whole ∧
    d.recover.condition .anga = d.detail.anga ∧
    d.recover.lumat = d.detail.name.map prescription ∧
    (d.recover ≠ .vacant ↔ d.before = [] ∧ d.after = [] ∧ d.label.isSome) := by
  obtain ⟨label, pre, h, t, post, m⟩ := d
  cases label <;> cases pre <;> cases post <;> cases m <;>
    simp [Gap.recover, Gap.detail, B004.Deletion.whole, B004.Deletion.anga,
      B004.Deletion.name, B004.Deletion.surface, Elision.Slot.condition, Elision.Slot.original,
      Elision.Slot.lumat, loss]

/-- For a nominative or accusative numeral with plural subject matter,
restrict to pañcan and saptan. For an ordinary independent -an stem
use singular su. Earlier lexical processing is supplied. The only
sound operation after the length stage is the loss of final n.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.22.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm
-/
inductive Frame where
  | free
  | five (d : B160.Direct)
  | seven (d : B160.Direct)
  deriving DecidableEq, Repr

def Frame.ending : Frame → HiddenAffix.Sup
  | .free => .su
  | .five .nom | .seven .nom => .jas
  | _ => .shas

def Frame.prefix : Frame → B003.Form
  | .free => ["r", "ā", "j"]
  | .five _ => ["p", "a", "ñ", "c"]
  | .seven _ => ["s", "a", "p", "t"]

def Frame.slot (f : Frame) : Elision.Slot B003.Script :=
  match f with
  | .free => HiddenAffix.nominal .independent .su
  | .five d | .seven d =>
    let w := (String.join (f.prefix ++ ["a","n"])).toList
    if B160.rewriteSup .ordinary ⟨w, .numeral w, false⟩ (.direct d .pl) = [.luk]
    then .elided (.named .luk) f.ending.term else .overt f.ending.term

def citation : HiddenAffix.Sup → B004.Citation
  | .su => B004.su | .jas => B004.jas | .shas => B004.shas

def nominalGap (k : HiddenAffix.Sup) (m : Option B004.Lumat) : Gap :=
  let x := k.term.form
  ⟨some (.sup (citation k)), [], .p x.first, x.rest.map Phone.p, [], m⟩

def Frame.gap (f : Frame) :=
  nominalGap f.ending (if f = .free then none else some .luk)

-- connects: Panini.Batch.B160 | Panini.Grammar.HiddenAffix | nominal_recovery | Numeral luk and ordinary disappearance of su both leave a silent boundary with a recoverable suffix.
-- connects: Panini.Batch.B004 | Panini.Grammar.HiddenAffix | nominal_recovery | The recovered whole suffix supplies a pada trigger even where a base operation is blocked.
-- coverage: 7.1.22 | nominal_recovery | Both masculine direct plurals on pañcan and saptan lose their endings by luk.
theorem nominal_recovery (f : Frame) :
    f.slot.surface = [] ∧ f.gap.detail.padaBySup = true ∧
    f.gap.detail.original = B004.pronounced (citation f.ending) ∧
    f.slot.lumat = f.gap.recover.lumat ∧
    f.slot.condition .other = some f.ending.term.label ∧
    ((f.slot.condition .anga).isSome = true ↔ f = .free) := by
  cases f with
  | free => decide
  | five d | seven d => cases d <;> decide

def finishN (pre : B003.Form) (slot : Elision.Slot B003.Script) (pada : Bool) :=
  let stage := HiddenAffix.lengthStage pre slot
  if stage.getLast? = some "n" ∧ B185.nLopa ⟨[], .n⟩ true pada .other = []
  then stage.dropLast else stage

def nominal (f : Frame) : String :=
  String.join (finishN f.prefix f.slot f.gap.detail.padaBySup)

-- connects: Panini.Grammar.HiddenAffix | Panini.Batch.B185 | two_effects | Lengthening and final loss of n test distinct properties of one silent ending.
-- connects: Panini.Batch.B004 | Panini.Batch.B185 | two_effects | The recovered pada condition makes the difference between retaining and deleting n.
-- coverage: 1.1.62 | two_effects | The independent strong su still lengthens and all represented silent endings trigger pada effects.
-- coverage: 1.1.63 | two_effects | Numeral jas under luk cannot lengthen the penult, despite retaining the word-level effect.
-- coverage: 8.2.7 | two_effects | The final n of the represented ordinary and numeral nominal stems disappears at the recovered pada boundary.
theorem two_effects (pre : B003.Form) (f : Frame) :
    finishN pre f.slot f.gap.detail.padaBySup = pre ++ [if f = .free then "ā" else "a"] ∧
    finishN pre f.slot false = pre ++ [if f = .free then "ā" else "a", "n"] := by
  have length : HiddenAffix.lengthStage pre f.slot =
      pre ++ [if f = .free then "ā" else "a", "n"] := by
    cases f with
    | free => rfl
    | five d | seven d => cases d <;> rfl
  have pad := (nominal_recovery f).2.1
  simp [finishN, length, pad, B185.nLopa, B185.Edge.sounds]

theorem numeral_controls (d : B160.Direct) :
    nominal .free = "rājā" ∧ nominal (.five d) = "pañca" ∧ nominal (.seven d) = "sapta" ∧
    finishN Frame.free.prefix Frame.free.slot false = ["r","ā","j","ā","n"] ∧
    finishN (Frame.five .nom).prefix (.elided .plain HiddenAffix.Sup.jas.term) true =
      ["p","a","ñ","c","ā"] := by cases d <;> decide

/-! ## Distinguishing luk, ślu and lup

HiddenAffix shows that its operations can merge luk and lup into a
single class. A later agreement query can distinguish them. The claim
about necessary information is for a common storage scheme supporting
different kinds of clients. The verbal client copies after ślu, the
place-name client uses nonhuman taddhita lup. No Sanskrit derivation
is asserted to apply both operations to the very same suffix. In the
place-name test, changing the loss name is a counterfactual control.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.51.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.10.htm
-/

def shapGap (c : B004.Conjugation) : Gap :=
  ⟨some .shap, [], .p .a, [], [], (B004.loseShap c).prescription⟩

-- connects: Panini.Batch.B004 | Panini.Grammar.HiddenAffix | copying_size | The two presentations of lost śap agree on the number of extra nuclei for every eligible root host.
-- coverage: 1.1.61 | copying_size | The name ślu survives independently of the silent śap exponent and blocked aṅga licence.
theorem copying_size (c : B004.Conjugation) (h : B123.Host) :
    let g := shapGap c
    g.detail = B004.loseShap c ∧ g.recover.condition .anga = none ∧
    (B123.nuclei (HiddenAffix.copying g.recover (.root 0 h)).text).length =
      (B123.nuclei h.text).length + if g.detail.shluCopy then 1 else 0 := by
  dsimp only
  rw [HiddenAffix.nucleus_count]
  cases c <;> exact ⟨rfl, rfl, rfl⟩

def districtForm (how : Elision.Loss) : String :=
  let tag := match how with
    | .named .lup => B007.Loss.taddhitaLup
    | .named .luk => .taddhitaLuk
    | _ => .none
  let f := B007.agree tag B007.men B007.district
  B007.masculineNom "pañcāl" f.number

-- coverage: 1.2.51 | pancala | Lup transfers the residents' plural number to the nonhuman place name Pañcālāḥ.
theorem pancala (how : Elision.Loss) :
    districtForm how = (if how = .named .lup then "pañcālāḥ" else "pañcālaḥ") := by
  cases how with
  | plain => decide
  | named j => cases j <;> decide

variable {α : Type}

-- connects: Panini.Grammar.HiddenAffix | Panini.Batch.B007 | information_exact | Adding a regular agreement test separates luk and lup, making the original name necessary alongside the label.
theorem information_exact [DecidableEq α] (a b : Elision.Term α) (p q : Elision.Loss) :
    (((∀ (γ : Type) (rs : List (Elision.Effect α γ)) (state : γ),
        Elision.process (.elided p a) rs state = Elision.process (.elided q b) rs state) ∧
      (∀ s, (HiddenAffix.copying (.elided p a) s).text =
        (HiddenAffix.copying (.elided q b) s).text)) ∧
      districtForm p = districtForm q) ↔ a.label = b.label ∧ p = q := by
  rw [HiddenAffix.memory_exact, pancala, pancala]
  cases p with
  | plain =>
    cases q with
    | plain => simp
    | named k => cases k <;> simp [HiddenAffix.mode]
  | named j =>
    cases q with
    | plain => cases j <;> simp [HiddenAffix.mode]
    | named k => cases j <;> cases k <;> simp [HiddenAffix.mode]

end Panini.Derivation.Transfer
