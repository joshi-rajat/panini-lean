import Panini.Batch.B023
import Panini.Batch.B036
import Panini.Batch.B039
import Panini.Batch.B040
import Panini.Batch.B064
import Panini.Batch.B154
import Panini.Batch.B158
import Panini.Batch.B170
import Panini.Batch.B172
import Panini.Batch.B175
import Panini.Grammar.VowelJunction

/-!
# Object-conditioned agent stems and the locative exception

We follow the Kāśikā ad 3.2.1–12 and the feminine contrasts discussed
in the Bālamanoramā, especially ad 3.2.8 and 3.2.12.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.6.htm
* https://akshara.ru/sutraani/3/2/7
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.12.htm

Inputs describe one connected agent paraphrase. The caller supplies a
conventional sense and an uninflected dependent, including any required
first-member changes. B039 rejects three known counterexamples even when
passed in. Assume ordinary non-Vedic usage outside later special rules
(in particular the later hṛ conditions), no special feminine formation,
and no accent. gā is singing, pā drinking and khyā the already substituted
root in the counting example. For 3.2.4 we model just the locative
agent pattern of samastha, not the broader discussion of sup contexts,
action nouns or the proposed division of the rule. Results are stems, prior to case endings.
-/

namespace Panini.Derivation.ObjectRoots
open Panini.Batch Panini.Grammar Panini.Integration

inductive Root where
  | act (v : B039.Verb) | stand | arh
  deriving DecidableEq, Repr

/-- Both role references are locatives in the grammar. Only sthā takes
the location as its dependent here. The word in B036 is an opaque key. -/
def role : B039.Nominal → B036.Role
  | .object .. => .patient | .place _ => .location | .instrument _ => .tool

def word : B039.Nominal → String
  | .object s _ | .place s | .instrument s => s

def rule : Root → Nat × B036.Role
  | .act _ => (32001, .patient) | .stand => (32004, .location) | .arh => (32012, .patient)

def candidate (r : Root) (n : B039.Nominal) (c : B036.CaseForm) : Bool :=
  let a : B036.Argument := ⟨(word n).toList, role n, c⟩
  decide (a ∈ B036.upapadas (rule r).1 .locative (rule r).2 [a])

def choose (r : Root) (n : B039.Nominal) (ps : List B039.Preverb)
    (m : B039.Meaning) : Option B039.Krt :=
  match r with
  | .act v => B039.compound (.transitive v) ps (some n) m
  | .stand => B039.compound .stand ps (some n) m
  | .arh =>
    let p : B040.Role := match role n with
      | .patient => .object | .tool => .adjunct | .location => .locus
    if ps = [] ∧ B040.select .arh (word n) {role := p} = some .ac then some .ac else none

def license (r : Root) (n : B039.Nominal) (ps : List B039.Preverb) (m : B039.Meaning)
    (c : B036.CaseForm) (finite : Bool) : Option B039.Krt :=
  let head := if finite then B023.Head.finite else .declinableKrt
  if candidate r n c ∧ B023.analyze (.upapada head) = some (.tatpurusa, .required)
    then choose r n ps m else none

-- connects: Panini.Batch.B036 | Panini.Batch.B023 | licensing | A participant selected through a locative reference licenses a compound only with the nonfinite head.
theorem licensing (r : Root) (n : B039.Nominal) (ps : List B039.Preverb)
    (m : B039.Meaning) (c : B036.CaseForm) (f : Bool) :
    license r n ps m c f =
      if role n = (rule r).2 ∧ f = false then choose r n ps m else none := by
  have scope : B036.underDhato (rule r).1 = true := by cases r <;> rfl
  cases f <;>
    simp [license, candidate, B036.upapada_iff, scope,
      B023.upapada_boundary.1, B023.upapada_boundary.2]

-- coverage: 3.2.1 | object_iff | Within the verbal inventory the right role and conventionality check are necessary even in the three default aṇ cases.
-- connects: Panini.Batch.B036 | Panini.Batch.B039 | object_iff | All three object kinds pass the participant test regardless of the case supplied in the paraphrase.
theorem object_iff (v : B039.Verb) (n : B039.Nominal) (ps : List B039.Preverb)
    (m : B039.Meaning) (c : B036.CaseForm) (f : Bool) (k : B039.Krt) :
    license (.act v) n ps m c f = some k ↔
      f = false ∧ (∃ w t, n = .object w t) ∧ B039.blocked v ps (word n) = false ∧
      B039.objectChoice v ps (word n) m = k := by
  rw [licensing]
  cases n <;> cases f <;> simp [role, rule, choose, B039.compound, word]

-- coverage: 3.2.4 | location_iff | In the samastha pattern, test the location role and absence of prefixes independently of surface case.
theorem location_iff (n : B039.Nominal) (ps : List B039.Preverb)
    (m : B039.Meaning) (c : B036.CaseForm) (f : Bool) :
    license .stand n ps m c f = some .ka ↔
      f = false ∧ ps = [] ∧ ∃ w, n = .place w := by
  rw [licensing]
  cases n <;> cases f <;> simp [role, rule, choose, B039.compound]

-- coverage: 3.2.12 | arh_iff | For simple arh, the ac choice survives participant and head checks exactly with an object and nonfinite head.
-- connects: Panini.Batch.B036 | Panini.Batch.B040 | arh_iff | The patient designation passes through the simple arh exception.
theorem arh_iff (n : B039.Nominal) (ps : List B039.Preverb)
    (m : B039.Meaning) (c : B036.CaseForm) (f : Bool) :
    license .arh n ps m c f = some .ac ↔
      f = false ∧ ps = [] ∧ ∃ w t, n = .object w t := by
  rw [licensing]
  cases n <;> cases f <;> simp [role, rule, choose, B040.arh_object]


/-!
The two columns are the a-stem and the corresponding feminine stem.
We represent the productive feminine route only. See
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
For long ā the marker determines loss under 6.4.64. The verbal aṇ
environment of 7.3.33 is supplied separately, using only the actual
augment operation from B172.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.33.htm
-/

structure Forms where
  stem : String
  fem : String
  deriving DecidableEq, Repr

def route (k : B039.Krt) : B064.Route :=
  let name := match k with
    | .an => "aṇ" | .ka => "ka" | .tak => "ṭak" | .ac => "ac" | _ => ""
  B064.fromSuffix name (decide (k = .tak))

def feminine (b : String) (s : B064.Route) : String :=
  if s = .ngip then String.mk (B158.aiEdit .feminineI (b.data ++ ['a'])) ++ "ī"
  else b ++ FirstVowel.render (B128.homogeneous [] .a .short .a .long [])

def exhibit (b : String) (k : B039.Krt) : Forms := ⟨b ++ "a", feminine b (route k)⟩

-- connects: Panini.Batch.B064 | Panini.Batch.B158 | feminine_routes | Both aṇ and ṭak trigger a-loss before ī while ka and ac take the ordinary ā route.
theorem feminine_routes (b : String) :
    exhibit b .an = ⟨b ++ "a", b ++ "ī"⟩ ∧
    exhibit b .tak = ⟨b ++ "a", b ++ "ī"⟩ ∧
    exhibit b .ka = ⟨b ++ "a", b ++ "ā"⟩ ∧
    exhibit b .ac = ⟨b ++ "a", b ++ "ā"⟩ := by
  have h : feminine b .ngip = b ++ "ī" := by
    unfold feminine
    rw [(B158.ai_loss b.data 'a' (by decide) .other).2.1]
    rfl
  change Forms.mk _ (feminine b .ngip) = _ ∧ Forms.mk _ (feminine b .ngip) = _ ∧ _
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl⟩

def longTail (k : B039.Krt) : String :=
  let mark := if k = .ka ∨ k = .tak then B154.Marker.kit else .plain
  let v := B154.beforeVowel [] ⟨['a'], mark, true, false⟩
  FirstVowel.render (B172.perform v (if k = .an then .augment 'y' else .keep))

def longForms (front : String) (r : B039.LongA) (k : B039.Krt) : Forms :=
  exhibit (front ++ B039.onset r ++ longTail k) k

/-- On this inventory, the feminine in ā distinguishes ka, and the
presence of āy before the last a distinguishes aṇ from ṭak. This is a
partial inverse on the image, not validation of arbitrary spellings. -/
def recover (z : Forms) : B039.Krt :=
  if z.fem.data.getLast? = some 'ā' then .ka else
  if z.stem.data.reverse.take 3 = ['a', 'y', 'ā'] then .an else .tak

theorem tails :
    longTail .an = "āy" ∧ longTail .ka = "" ∧ longTail .tak = "" :=
  ⟨rfl, rfl, rfl⟩

theorem inverse (front : String) (r : B039.LongA) (k : B039.Krt)
    (valid : k = .an ∨ k = .ka ∨ k = .tak) :
    recover (longForms front r k) = k := by
  rcases valid with rfl | rfl | rfl
  · rw [longForms, (feminine_routes _).1, tails.1]
    simp [recover]
  · rw [longForms, (feminine_routes _).2.2.1, tails.2.1]
    simp [recover]
  · rw [longForms, (feminine_routes _).2.1, tails.2.2]
    cases r <;> simp [recover, B039.onset]


/-- Pass a declinable head to the ordering model, then set aside its
final a for the feminine choice. Every head ends in a, so the
danta-rājan exception is impossible even for arbitrary dependents. -/
def order (w b : String) : String × String :=
  let p := B023.dependentOrder (b ++ "a") w .right
  (p.1, String.mk p.2.data.dropLast)

theorem ordered (w b : String) : order w b = (w, b) := by
  have h : (w, b ++ "a") ≠ ("danta", "rājan") := by
    intro eq
    have bad := congrArg (fun p : String × String => p.2.data.getLast?) eq
    simp at bad
  unfold order
  rw [(B023.subordinate_first _ _ h).2]
  simp

/-- p is the supplied realization of the preverbs after their own
junctions. The nominal and the head meet at a consonant here. -/
def buildLong (w p : String) (r : B039.LongA) (k : B039.Krt) : Forms :=
  let b := p ++ B039.onset r ++ longTail k
  let pair := order w b
  exhibit (pair.1 ++ pair.2) k

def assemble (r : B039.LongA) (ps : List B039.Preverb) (w p : String)
    (t : B039.ObjectKind) (m : B039.Meaning) (c : B036.CaseForm) : Option Forms :=
  (license (.act (.long r)) (.object w t) ps m c false).map (buildLong w p r)

theorem assemble_eq (r : B039.LongA) (ps : List B039.Preverb) (w p : String)
    (t : B039.ObjectKind) (m : B039.Meaning) (c : B036.CaseForm) :
    assemble r ps w p t m c = some (longForms (w ++ p) r (B039.longChoice r ps w)) := by
  simp [assemble, licensing, role, rule, choose, B039.compound, B039.blocked,
    B039.objectChoice, buildLong, ordered, longForms, String.append_assoc]

theorem domain (r : B039.LongA) (ps : List B039.Preverb) (w : String) :
    let k := B039.longChoice r ps w
    k = .an ∨ k = .ka ∨ k = .tak := by
  simp only [B039.longChoice]
  repeat' first | split | simp

-- connects: Panini.Batch.B039 | Panini.Batch.B154 | stem_agreement | Agreement of independently computed ā loss and augmentation with the root portion on all normalized long-ā choices.
-- connects: Panini.Batch.B039 | Panini.Batch.B172 | stem_agreement | Aṇ alone takes the y augment in the long-ā branch.
theorem stem_agreement (r : B039.LongA) (ps : List B039.Preverb) (w p : String)
    (t : B039.ObjectKind) (m : B039.Meaning) (c : B036.CaseForm) :
    (assemble r ps w p t m c).map Forms.stem =
      (B039.rootPortion r ps w t m).map (fun s => w ++ p ++ s) := by
  rw [assemble_eq]
  have h := domain r ps w
  simp only [B039.rootPortion, B039.withObject, B039.compound, B039.blocked, B039.objectChoice]
  rcases h with h | h | h <;>
    simp [h, longForms, exhibit, tails, String.append_assoc]

-- connects: Panini.Batch.B039 | Panini.Batch.B064 | recover_choice | The feminine route restores the distinction obscured by the masculine root portion.
theorem recover_choice (r : B039.LongA) (ps : List B039.Preverb) (w p : String)
    (t : B039.ObjectKind) (m : B039.Meaning) (c : B036.CaseForm) :
    (assemble r ps w p t m c).map recover = B039.withObject (.long r) ps w t m := by
  rw [assemble_eq]
  exact congrArg some (inverse (w ++ p) r _ (domain r ps w))


-- coverage: 3.2.2 | bare_classes | The ending pair of a bare hvā, vā or mā identifies retained aṇ for every supplied object kind.
-- coverage: 3.2.3 | bare_classes | Recover ka exactly off the two exceptional bare-root domains.
theorem bare_classes (r : B039.LongA) (w : String) (t : B039.ObjectKind)
    (m : B039.Meaning) (c : B036.CaseForm) :
    let k := (assemble r [] w "" t m c).map recover
    (k = some .an ↔ r = .hva ∨ r = .va ∨ r = .ma) ∧
    (k = some .ka ↔ r ∉ [.hva, .va, .ma, .ga] ∧
      (r = .pa → w ≠ "surā" ∧ w ≠ "śīdhu")) := by
  rw [recover_choice]
  exact ⟨B039.retainedAn .., B039.bareLongKa ..⟩

-- coverage: 3.2.6 | extensions | For dā and jñā the forms identify ka only with bare or singleton pra histories.
-- coverage: 3.2.7 | extensions | In the supplied khyā reading bare and singleton sam give the recoverable ka branch.
theorem extensions (ps : List B039.Preverb) (w p : String) (t : B039.ObjectKind)
    (m : B039.Meaning) (c : B036.CaseForm) :
    ((assemble .da ps w p t m c).map recover = some .ka ↔ ps = [] ∨ ps = [.pra]) ∧
    ((assemble .jna ps w p t m c).map recover = some .ka ↔ ps = [] ∨ ps = [.pra]) ∧
    ((assemble .khya ps w p t m c).map recover = some .ka ↔ ps = [] ∨ ps = [.sam]) := by
  simp only [recover_choice]
  exact ⟨(B039.praExtension ps w t m).1, (B039.praExtension ps w t m).2,
    B039.samExtension ps w t m⟩

-- coverage: 3.2.8 | drinking_and_singing | Recover ṭak from both stems exactly in the bare gā and restricted drinking environments.
theorem drinking_and_singing (r : B039.LongA) (ps : List B039.Preverb) (w p : String)
    (t : B039.ObjectKind) (m : B039.Meaning) (c : B036.CaseForm) :
    (assemble r ps w p t m c).map recover = some .tak ↔
      ps = [] ∧ (r = .ga ∨ (r = .pa ∧ (w = "surā" ∨ w = "śīdhu"))) := by
  rw [recover_choice, B039.takDomain]

theorem masculine_insufficient (w : String) (r : B039.LongA) :
    (buildLong w "" r .tak).stem = (buildLong w "" r .ka).stem ∧
    (buildLong w "" r .tak).fem ≠ (buildLong w "" r .ka).fem := by
  simp only [buildLong, ordered, tails, (feminine_routes _).2.1, (feminine_routes _).2.2.1]
  refine ⟨trivial, ?_⟩
  intro h
  have bad := congrArg (fun s : String => s.data.getLast?) h
  simp at bad


/-!
## Compound realization

The following entry point computes the preverb text on the sample
histories. It rejects histories outside this spelling domain even when
the earlier licensing stage can classify them. Assume no sound change
across a consonantal join. At a vowel join both sides must have a or ā.
The homorganic spellings saṅ- and san- are supplied allomorphs.
-/

def preverbs (r : B039.LongA) : List B039.Preverb → Option String
  | [] => some ""
  | [.pra] => some "pra"
  | [.sam] => if r ∈ [.khya, .ga] then some "saṅ" else if r = .da then some "san" else none
  | [.sam, .pra] => some "sampra"
  | _ => none

def plain (w b : String) (k : B039.Krt) : Forms :=
  let pair := order w b
  exhibit (pair.1 ++ pair.2) k

def mergeA (w : String) (q : B128.Qty) : Option String := do
  let first ← match w.data.getLast? with
    | some 'a' => some B128.Qty.short
    | some 'ā' => some B128.Qty.long
    | _ => none
  return String.mk w.data.dropLast ++
    FirstVowel.render (B128.homogeneous [] .a first .a q [])

def vocalic (w : String) (q : B128.Qty) (b : String) (k : B039.Krt) : Option Forms := do
  let pair := order w (FirstVowel.render [B128.vocalic .a q] ++ b)
  let left ← mergeA pair.1 q
  return exhibit (left ++ String.mk pair.2.data.tail) k

theorem vocalic_eq (w : String) (q : B128.Qty) (b : String) (k : B039.Krt) :
    vocalic w q b k = (mergeA w q).map (fun s => exhibit (s ++ b) k) := by
  simp [vocalic, ordered]
  cases mergeA w q <;> rfl

/-- The regular grade in hṛ before ac contrasts with the ṇ-conditioned
vṛddhi before aṇ. In mṛj we take the Kāśikā's mṛj/mārj contrast,
with the alternative treatment before ka handled by variantWipe.
B170 supplies only the vowel edit for mṛj, not this interpretation. -/
def strong (s : String) := B170.strengthen (.ordinary .nit) s.toList

def grade (s : String) (k : B039.Krt) :=
  B175.regular s.toList .simple
    {kind := .ardha, first := 'a', mark := if k = .ka then .kit else .free}

def carry (k : B039.Krt) : String :=
  FirstVowel.render (if k = .an then strong "hf" else grade "hf" k)

def strongMrj := B170.atLeft false B170.grade "mfj".toList

def wipe (k : B039.Krt) : String :=
  FirstVowel.render (if k = .an then strongMrj
    else grade "mfj" k)

def push (k : B039.Krt) : String := FirstVowel.render (grade "nud" k)

/-- Expand vṛddhi ai/au before the remaining a of aṇ, then reserve
the final a for the gender step. -/
def expansion (s : String) : Option String := do
  let v ← match (strong s).getLast? with
    | some 'E' => some B127.V.ai
    | some 'O' => some B127.V.au
    | _ => none
  let x ← (VowelJunction.primary .internal v .a).head?
  return FirstVowel.render (strong s).dropLast ++ String.mk x.text.data.dropLast

/-- adhi + i after grading and expansion, before joining to the noun.
We consume the first ā of āy in the yaṇ step. -/
def study : Option String := do
  let b ← expansion "i"
  if b.data.head? ≠ some 'ā' then none else
    let x ← (VowelJunction.primary .internal .i .aa).head?
    return "dh" ++ x.text ++ String.mk b.data.tail

-- connects: Panini.Batch.B170 | Panini.Grammar.VowelJunction | grades | In lū and adhi-i, ordinary aṇ grading feeds the au and ai expansions and the prefix junction.
-- connects: Panini.Batch.B175 | Panini.Batch.B170 | grades | Regular and strengthened grades of hṛ, mṛj and nud with the kṛt alternatives.
theorem grades :
    expansion "lU" = some "lāv" ∧ study = some "dhyāy" ∧
    carry .ac = "har" ∧ carry .an = "hār" ∧
    wipe .ka = "mṛj" ∧ wipe .an = "mārj" ∧
    push .ka = "nud" ∧ push .an = "nod" := by decide

def spell (r : Root) (ps : List B039.Preverb) (w : String) (k : B039.Krt) : Option Forms :=
  match r, ps with
  | .act (.long a), bs => (preverbs a bs).map (fun p => buildLong w p a k)
  | .act .kr, [] => some (plain w (FirstVowel.render (strong "kf")) k)
  | .act .lu, [] => (expansion "lU").map (fun b => plain w b k)
  | .act .i, [.adhi] => study.bind (fun b => vocalic w .short b k)
  | .stand, [] => some (plain w ("sth" ++ longTail k) k)
  | .act .mrj, [.pari] => some (plain w ("pari" ++ wipe k) k)
  | .act .nud, [.apa] => vocalic w .short ("pa" ++ push k) k
  | .act .hr, [] => some (plain w (carry k) k)
  | .act .hr, [.aa] => vocalic w .long (carry k) k
  | .arh, [] => vocalic w .short "rh" k
  | _, _ => none

def derive (r : Root) (n : B039.Nominal) (ps : List B039.Preverb := [])
    (m : B039.Meaning := {}) (c : B036.CaseForm := .accusative)
    (finite : Bool := false) : Option Forms :=
  (license r n ps m c finite).bind (spell r ps (word n))

theorem derive_recovers (r : B039.LongA) (ps : List B039.Preverb) (w p : String)
    (t : B039.ObjectKind) (m : B039.Meaning) (c : B036.CaseForm)
    (h : preverbs r ps = some p) :
    (derive (.act (.long r)) (.object w t) ps m c).map recover =
      B039.withObject (.long r) ps w t m := by
  rw [← recover_choice r ps w p t m c]
  unfold derive assemble
  cases license (.act (.long r)) (.object w t) ps m c false <;> simp [spell, word, h]


/-!
## What can be inferred from the forms?

In these specific two-way competitions the feminine ā is diagnostic.
Here the grammatical facts recovered are conditions on the agent's
meaning, and they change with the prefix.
-/

def endsAA (x : Option Forms) : Bool :=
  x.any (fun z => z.fem.data.getLast? == some 'ā')

theorem endings (b : String) :
    endsAA (some (exhibit b .an)) = false ∧
    endsAA (some (exhibit b .ka)) = true ∧
    endsAA (some (exhibit b .ac)) = true := by
  simp [endsAA, feminine_routes]

theorem act_eq (v : B039.Verb) (ps : List B039.Preverb) (w : String)
    (t : B039.ObjectKind) (m : B039.Meaning) (c : B036.CaseForm)
    (ok : B039.blocked v ps w = false) :
    derive (.act v) (.object w t) ps m c =
    spell (.act v) ps w (B039.objectChoice v ps w m) := by
  simp [derive, licensing, role, rule, choose, word, B039.compound, ok]

-- coverage: 3.2.5 | matched_senses | With the correct single prefix the feminine ā identifies both the required object and the relevant agent sense.
-- connects: Panini.Batch.B039 | Panini.Batch.B064 | matched_senses | The ka versus aṇ distinction in the two sense restrictions is observable in the feminine stem.
theorem matched_senses (w u : String) (t : B039.ObjectKind)
    (m : B039.Meaning) (c : B036.CaseForm) (h : mergeA w .short = some u) :
    (endsAA (derive (.act .mrj) (.object w t) [.pari] m c) = true ↔
      w = "tunda" ∧ m.idle = true) ∧
    (endsAA (derive (.act .nud) (.object w t) [.apa] m c) = true ↔
      w = "śoka" ∧ m.bringsJoy = true) := by
  rw [act_eq _ _ _ _ _ _ rfl, act_eq _ _ _ _ _ _ rfl]
  constructor
  · simp [B039.objectChoice, spell, plain, ordered]
    split <;> simp_all [endings]
  · simp [B039.objectChoice, spell, vocalic_eq, h]
    split <;> simp_all [endings]

-- coverage: 3.2.9 | taking | Unprefixed hṛ has the feminine in ā for nonlifting and also for age-indicating lifting.
-- coverage: 3.2.10 | taking | Lifting is insufficient to infer hāra when the act marks a stage of life.
-- connects: Panini.Batch.B039 | Panini.Batch.B175 | taking | The nonlifting and age readings select ac and feed the regular grade instead of the aṇ grade.
theorem taking (w : String) (t : B039.ObjectKind) (m : B039.Meaning) (c : B036.CaseForm) :
    derive (.act .hr) (.object w t) [] m c =
      (if m.lifting && !m.indicatesAge then some ⟨w ++ "hāra", w ++ "hārī"⟩
       else some ⟨w ++ "hara", w ++ "harā"⟩) ∧
    (endsAA (derive (.act .hr) (.object w t) [] m c) = true ↔
      m.lifting = false ∨ m.indicatesAge = true) := by
  rw [act_eq _ _ _ _ _ _ rfl]
  cases l : m.lifting <;> cases a : m.indicatesAge <;>
    simp [B039.objectChoice, l, a, spell, plain, ordered, grades, feminine_routes,
      String.append_assoc, endsAA]

-- coverage: 3.2.11 | bringing | With āṅ and successful vowel merger, habitual action alone distinguishes āhara from āhāra.
-- connects: Panini.Batch.B039 | Panini.Batch.B128 | bringing | With an a or ā final object and āṅ the shared long vowel leaves the hṛ contrast recoverable.
theorem bringing (w u : String) (t : B039.ObjectKind) (m : B039.Meaning)
    (c : B036.CaseForm) (h : mergeA w .long = some u) :
    derive (.act .hr) (.object w t) [.aa] m c =
      (if m.habitual then some ⟨u ++ "hara", u ++ "harā"⟩
       else some ⟨u ++ "hāra", u ++ "hārī"⟩) ∧
    (endsAA (derive (.act .hr) (.object w t) [.aa] m c) = true ↔
      m.habitual = true) := by
  rw [act_eq _ _ _ _ _ _ rfl]
  cases j : m.habitual <;>
    simp [B039.objectChoice, j, spell, vocalic_eq, h, grades, feminine_routes,
      String.append_assoc, endsAA]

/-- Counterfactual spelling with aṇ is deliberately run *after* the
license check. Both would give the same a-stem but different feminines. -/
-- connects: Panini.Batch.B040 | Panini.Batch.B064 | deserving | The ac exception for arh is observable through feminine ā versus the hypothetical ī of aṇ.
theorem deserving (w u : String) (t : B039.ObjectKind) (m : B039.Meaning)
    (c : B036.CaseForm) (h : mergeA w .short = some u) :
    derive .arh (.object w t) [] m c = some ⟨u ++ "rha", u ++ "rhā"⟩ ∧
    spell .arh [] w .an = some ⟨u ++ "rha", u ++ "rhī"⟩ ∧
    derive .arh (.object w t) [] m c ≠ spell .arh [] w .an := by
  have sel := (arh_iff (.object w t) [] m c false).mpr ⟨rfl, rfl, w, t, rfl⟩
  simp [derive, sel, word, spell, vocalic_eq, h, feminine_routes, String.append_assoc]

  intro eq
  have bad := congrArg (fun s : String => s.data.getLast?) eq
  simp at bad

theorem default_agents (w u : String) (t : B039.ObjectKind) (m : B039.Meaning)
    (c : B036.CaseForm) (h : mergeA w .short = some u) :
    derive (.act .kr) (.object w t) [] m c = some ⟨w ++ "kāra", w ++ "kārī"⟩ ∧
    derive (.act .lu) (.object w t) [] m c = some ⟨w ++ "lāva", w ++ "lāvī"⟩ ∧
    derive (.act .i) (.object w t) [.adhi] m c = some ⟨u ++ "dhyāya", u ++ "dhyāyī"⟩ := by
  have kr : FirstVowel.render (strong "kf") = "kār" := rfl
  rw [act_eq _ _ _ _ _ _ rfl, act_eq _ _ _ _ _ _ rfl, act_eq _ _ _ _ _ _ rfl]
  simp [B039.objectChoice, spell, plain, ordered, vocalic_eq, h, kr, grades,
    feminine_routes, String.append_assoc]

/-! ## End-to-end witnesses and controls -/

theorem three_relations :
    derive (.act .kr) (.object "kumbha" .created) = some ⟨"kumbhakāra", "kumbhakārī"⟩ ∧
    derive (.act .lu) (.object "kāṇḍa" .modified) = some ⟨"kāṇḍalāva", "kāṇḍalāvī"⟩ ∧
    derive (.act .i) (.object "veda" .reached) [.adhi] = some ⟨"vedādhyāya", "vedādhyāyī"⟩ ∧
    derive .stand (.place "sama") [] {} .locative = some ⟨"samastha", "samasthā"⟩ ∧
    derive .arh (.object "pūjā" .reached) = some ⟨"pūjārha", "pūjārhā"⟩ ∧
    spell .arh [] "pūjā" .an = some ⟨"pūjārha", "pūjārhī"⟩ := by decide

def agent (r : B039.LongA) (w : String) (ps : List B039.Preverb := [])
    (t : B039.ObjectKind := .reached) : Option Forms :=
  derive (.act (.long r)) (.object w t) ps

theorem prefix_tests :
    agent .hva "svarga" = some ⟨"svargahvāya", "svargahvāyī"⟩ ∧
    agent .va "tantu" [] .modified = some ⟨"tantuvāya", "tantuvāyī"⟩ ∧
    agent .ma "dhānya" = some ⟨"dhānyamāya", "dhānyamāyī"⟩ ∧
    agent .da "go" = some ⟨"goda", "godā"⟩ ∧
    agent .da "go" [.sam] = some ⟨"gosandāya", "gosandāyī"⟩ ∧
    agent .da "sarva" [.pra] = some ⟨"sarvaprada", "sarvapradā"⟩ ∧
    agent .jna "pathi" [.pra] = some ⟨"pathiprajña", "pathiprajñā"⟩ ∧
    agent .khya "go" [.sam] = some ⟨"gosaṅkhya", "gosaṅkhyā"⟩ ∧
    agent .da "go" [.sam, .pra] = some ⟨"gosampradāya", "gosampradāyī"⟩ := by decide

theorem feminine_contrast :
    agent .ga "śakra" = some ⟨"śakraga", "śakragī"⟩ ∧
    agent .ga "śakra" [.sam] = some ⟨"śakrasaṅgāya", "śakrasaṅgāyī"⟩ ∧
    agent .pa "surā" = some ⟨"surāpa", "surāpī"⟩ ∧
    agent .pa "śīdhu" = some ⟨"śīdhupa", "śīdhupī"⟩ ∧
    agent .pa "kṣīra" = some ⟨"kṣīrapa", "kṣīrapā"⟩ := by decide

theorem readings :
    (derive (.act .mrj) (.object "tunda" .reached) [.pari] {idle := true}).map Forms.stem =
      some "tundaparimṛja" ∧
    (derive (.act .mrj) (.object "tunda" .reached) [.pari]).map Forms.stem =
      some "tundaparimārja" ∧
    (derive (.act .nud) (.object "śoka" .modified) [.apa] {bringsJoy := true}).map Forms.stem =
      some "śokāpanuda" ∧
    (derive (.act .nud) (.object "śoka" .modified) [.apa]).map Forms.stem = some "śokāpanoda" ∧
    (derive (.act .hr) (.object "aṃśa" .reached)).map Forms.stem = some "aṃśahara" ∧
    (derive (.act .hr) (.object "bhāra" .reached) [] {lifting := true}).map Forms.stem =
      some "bhārahāra" ∧
    (derive (.act .hr) (.object "asthi" .reached) []
      {lifting := true, indicatesAge := true}).map Forms.stem = some "asthihara" ∧
    (derive (.act .hr) (.object "puṣpa" .reached) [.aa] {habitual := true}).map Forms.stem =
      some "puṣpāhara" ∧
    (derive (.act .hr) (.object "bhāra" .reached) [.aa]).map Forms.stem =
      some "bhārāhāra" := by decide

theorem controls :
    license (.act .gam) (.object "grāma" .reached) [] {} .accusative false = none ∧
    license (.act .drs) (.object "āditya" .reached) [] {} .accusative false = none ∧
    license (.act .sru) (.object "himavat" .reached) [] {} .accusative false = none ∧
    derive .stand (.instrument "sama") [] {} .locative = none ∧
    derive (.act .hr) (.place "bhāra") = none ∧
    derive .arh (.instrument "pūjā") = none ∧
    derive (.act (.long .pa)) (.object "surā" .reached) [] {} .accusative true = none ∧
    license (.act (.long .da)) (.object "go" .reached) [.other] {} .accusative false =
      some .an ∧
    agent .da "go" [.other] = none := by decide



/-!
The Tattvabodhinī at 3.2.5 records disagreement over whether mṛj
may undergo vṛddhi here too. Pass true to include that spelling.
The alternative changes grade while retaining the very same ka.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.5.htm
-/

def variantWipe (allow : Bool) (n : B039.Nominal) (ps : List B039.Preverb)
    (m : B039.Meaning) (c : B036.CaseForm) (f : Bool) : List Forms :=
  (derive (.act .mrj) n ps m c f).toList ++
    if allow ∧ ps = [.pari] ∧ license (.act .mrj) n ps m c f = some .ka then
      [plain (word n) ("pari" ++ FirstVowel.render strongMrj) .ka]
    else []

theorem variant_spec (allow : Bool) (w : String) (t : B039.ObjectKind)
    (m : B039.Meaning) (c : B036.CaseForm) :
    variantWipe allow (.object w t) [.pari] m c false =
      if w = "tunda" ∧ m.idle then
        [⟨w ++ "parimṛja", w ++ "parimṛjā"⟩] ++
          (if allow then [⟨w ++ "parimārja", w ++ "parimārjā"⟩] else [])
      else [⟨w ++ "parimārja", w ++ "parimārjī"⟩] := by
  have grade_eq : FirstVowel.render strongMrj = "mārj" := rfl
  unfold variantWipe
  rw [act_eq _ _ _ _ _ _ rfl]
  by_cases sense : w = "tunda" ∧ m.idle = true <;>
    simp [licensing, role, rule, choose, B039.compound, B039.blocked,
      B039.objectChoice, word, sense, spell, plain, ordered, grades, grade_eq,
      feminine_routes, String.append_assoc]

-- connects: Panini.Batch.B170 | Panini.Batch.B064 | variant_recovery | Optional vṛddhi before ka can obscure the stem contrast but preserves the feminine evidence for ka.
theorem variant_recovery (allow : Bool) (w : String) (t : B039.ObjectKind)
    (m : B039.Meaning) (c : B036.CaseForm) (z : Forms)
    (hz : z ∈ variantWipe allow (.object w t) [.pari] m c false) :
    endsAA (some z) = true ↔ w = "tunda" ∧ m.idle = true := by
  rw [variant_spec] at hz
  split at hz
  · rename_i sense
    cases allow <;> simp at hz
    · subst z
      simp [endsAA, sense]
    · rcases hz with rfl | rfl <;> simp [endsAA, sense]
  · rename_i sense
    simp at hz
    subst z
    simp [endsAA, sense]

theorem contrast_lost_and_restored :
    variantWipe true (.object "tunda" .reached) [.pari] {idle := true} .accusative false =
      [⟨"tundaparimṛja", "tundaparimṛjā"⟩, ⟨"tundaparimārja", "tundaparimārjā"⟩] ∧
    variantWipe true (.object "tunda" .reached) [.pari] {} .accusative false =
      [⟨"tundaparimārja", "tundaparimārjī"⟩] ∧
    variantWipe true (.object "tunda" .reached) [.pari] {idle := true} .accusative true =
      [] := by decide

end Panini.Derivation.ObjectRoots

