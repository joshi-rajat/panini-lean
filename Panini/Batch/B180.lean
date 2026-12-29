import Std

/-!
# 7.4.64–83. Local operations on the abhyāsa

The text and the carried terms are from ashtadhyayi-com/data, revision
1ad4bfdf66bf73763e4be689d37382e46288bfe4, entries 74064–74083.

* [Kāśikāvṛtti, 7.4.58–85](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/)
  supplies the lexical contrasts, the scope of abhyāsasya and the worked examples.
* [Nyāsa on 7.4.67](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.67.htm)
  explains the glide reduction and the intervening morphology in the negative example.
* [Kāśikā on 7.4.65](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.65.htm)
  identifies the two exceptional śatṛ forms of kṛ and dyut.
* [Kāśikā and Nyāsa on 7.4.74](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.74.htm)
  distinguish the Vedic and ordinary perfect of sū.
* [Laghu-Siddhāntakaumudī, ṇyanta](https://samskritsamhita.org/book/laghu-siddhanta-kaumudi/node/c877a52674d322a7d02494ea0)
  and [the commentaries on 7.4.81](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.81.htm)
  clarify the following sounds in the desiderative.

The functions below work in stages. A trigger, register, lexical identity
and already selected consonant of the copy are supplied. Where an onset
is rendered, it is IAST, with "" denoting no consonant. Later assimilation,
accent, stem formation, suffix choice and external sandhi are outside the
model. A supplied remainder in a spelling example fixes those other choices.
Unchanged output outside a stage's domain means only that this stage did
nothing. The model does not claim that arbitrary inputs are grammatical.
-/

namespace Panini.Batch.B180

inductive Register where
  | ordinary | vedic
  deriving DecidableEq, Repr

inductive Trigger where
  | lit (kit : Bool) | shlu | san | yang | yangLuk | other
  deriving DecidableEq, Repr

def Trigger.perfect : Trigger → Bool
  | .lit _ => true
  | _ => false

def Trigger.intensive : Trigger → Bool
  | .yang | .yangLuk => true
  | _ => false

inductive Vowel where
  | a | aa | i | ii | u | uu | r | rr | e | o
  deriving DecidableEq, Repr

def Vowel.text : Vowel → String
  | .a => "a" | .aa => "ā" | .i => "i" | .ii => "ī" | .u => "u"
  | .uu => "ū" | .r => "ṛ" | .rr => "ṝ" | .e => "e" | .o => "o"

structure Copy where
  onset : String
  vowel : Vowel
  deriving DecidableEq, Repr

def Copy.text (s : Copy) : String := s.onset ++ s.vowel.text

def Copy.withVowel (s : Copy) (v : Vowel) : Copy := {s with vowel := v}

def Vowel.short : Vowel → Vowel
  | .aa => .a | .ii | .e => .i | .uu | .o => .u | .rr => .r
  | v => v

/-- A local implementation of urat before the special augment operations. -/
def urat (s : Copy) : Copy :=
  match s.vowel with
  | .r | .rr => s.withVowel .a
  | _ => s

-- coverage: 7.4.66 | urat_exact | Only a final vocalic r of either quantity changes, with the onset preserved
theorem urat_exact (c : String) (v : Vowel) :
    (urat ⟨c, v⟩).onset = c ∧
    (urat ⟨c, v⟩ ≠ ⟨c, v⟩ ↔ v = .r ∨ v = .rr) ∧
    (v = .r ∨ v = .rr → urat ⟨c, v⟩ = ⟨c, .a⟩) := by
  cases v <;> simp [urat, Copy.withVowel]

def reduced (c : String) (v : Vowel) : Copy := urat ⟨c, v.short⟩

/-- Only the short i/u grades needed after shortening and urat. -/
def guna (s : Copy) : Copy :=
  match s.vowel with
  | .i => s.withVowel .e
  | .u => s.withVowel .o
  | _ => s

/-! ## Intensive length, grade and the special k-initial copies

The k-marked augment belongs to the reduplicate. It is independent of a
k-marked perfect ending. The caller supplies the augment selected elsewhere.
-/

inductive Addition where
  | none | nuk | rik | riik | vik
  deriving DecidableEq, Repr

def Addition.marked : Addition → Bool
  | .none => false
  | _ => true

def Addition.text : Addition → String
  | .none => "" | .nuk => "n" | .rik => "ri" | .riik => "rī" | .vik => "vi"

def intensiveCopy (t : Trigger) (a : Addition) (s : Copy) : Copy :=
  if t.intensive then
    if s.vowel == .a && !a.marked then s.withVowel .aa else guna s
  else s

-- coverage: 7.4.82 | intensive_grades | In both intensive contexts reduced i and u take the e and o grades
theorem intensive_grades (c : String) (t : Trigger) (a : Addition) :
    intensiveCopy t a ⟨c, .i⟩ = ⟨c, if t.intensive then .e else .i⟩ ∧
    intensiveCopy t a ⟨c, .u⟩ = ⟨c, if t.intensive then .o else .u⟩ := by
  cases t <;> exact ⟨rfl, rfl⟩

-- coverage: 7.4.83 | intensive_length_iff | Short a lengthens exactly in an intensive without a k-marked augment in this inventory
theorem intensive_length_iff (c : String) (t : Trigger) (a : Addition) :
    intensiveCopy t a ⟨c, .a⟩ = ⟨c, .aa⟩ ↔
      (t = .yang ∨ t = .yangLuk) ∧ a = .none := by
  cases t <;> cases a <;> simp [intensiveCopy, Trigger.intensive, Addition.marked,
    Copy.withVowel, guna]

example : (intensiveCopy .yang .none (reduced "p" .a)).text ++ "pacyate" = "pāpacyate" ∧
    (intensiveCopy .yangLuk .nuk (reduced "y" .a)).vowel = .a := by decide

/-- Restricted to the k of kṛṣ and the cited kṛ participle.
The ordinary palatal counterpart comes from 7.4.62. -/
inductive KSource where
  | krsh | krParticiple | other
  deriving DecidableEq

def kOnset (r : Register) (t : Trigger) (k : KSource) : String :=
  match r, t, k with
  | .vedic, .yang, .krsh | .vedic, .yangLuk, .krParticiple => "k"
  | _, _, _ => "c"

def kIntensive (r : Register) (t : Trigger) (k : KSource) (a : Addition) : String :=
  let s := reduced (kOnset r t k) .r
  (intensiveCopy t a s).text ++ a.text

-- coverage: 7.4.64 | krsh_register | Vedic krsh retains k in overt yang, in contrast to ordinary c
theorem krsh_register (t : Trigger) :
    (kOnset .vedic t .krsh = "k" ↔ t = .yang) ∧
    kOnset .ordinary t .krsh = "c" ∧
    kIntensive .vedic .yang .krsh .riik = "karī" ∧
    kIntensive .ordinary .yang .krsh .riik = "carī" := by
  cases t <;> simp [kOnset] <;> decide

/-- The Vedic śatṛ witness karikrat of the long nipātana list.
Its right-hand portion krat is fixed externally. We compute the exceptional
retention of k, the a from ṛ and the short ri augment in the copy. -/
def krWitness (r : Register) (t : Trigger) : Option String :=
  if r == .vedic && t == .yangLuk then
    some (kIntensive r t .krParticiple .rik ++ "krat")
  else none

theorem karikrat_only (r : Register) (t : Trigger) :
    krWitness r t = some "karikrat" ↔ r = .vedic ∧ t = .yangLuk := by
  cases r <;> cases t <;> simp [krWitness] <;> decide

/-! ## Samprasāraṇa before ordinary loss of the second consonant

The second member of the onset supplies the replacement vowel. The
first member of vyath survives. An intervening derivation is represented
by a positive gap between causative svāpi and the reduplicating suffix.
-/

inductive Glide where
  | y | v

def Glide.vocalize : Glide → Vowel
  | .y => .i
  | .v => .u

inductive ClusterRoot where
  | dyut | svapi (gap : Nat) | vyath

def clusterInput : ClusterRoot → String × Glide × Vowel
  | .dyut => ("d", .y, .u)
  | .svapi _ => ("s", .v, .aa)
  | .vyath => ("v", .y, .a)

def clusterCopy (x : ClusterRoot) (t : Trigger) : Copy :=
  let (c, g, v) := clusterInput x
  let useGlide := match x with
    | .dyut => true
    | .svapi gap => gap == 0
    | .vyath => t.perfect
  if useGlide then ⟨c, g.vocalize⟩ else reduced c v

-- coverage: 7.4.67 | dyut_svapi | The second glide contributes i for dyut and u for adjacent causative svapi only
theorem dyut_svapi (t : Trigger) (gap : Nat) :
    clusterCopy .dyut t = ⟨"d", .i⟩ ∧
    clusterCopy (.svapi 0) t = ⟨"s", .u⟩ ∧
    clusterCopy (.svapi (gap + 1)) t = ⟨"s", .a⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  simp [clusterCopy, clusterInput, reduced, Vowel.short, urat]

-- coverage: 7.4.68 | vyath_perfect | Only lit vocalizes y of vyath, keeping initial v and contrasting with intensive vaa
theorem vyath_perfect (t : Trigger) :
    (clusterCopy .vyath t = ⟨"v", .i⟩ ↔ t.perfect = true) ∧
    intensiveCopy .yang .none (clusterCopy .vyath .yang) = ⟨"v", .aa⟩ := by
  cases t <;> simp [clusterCopy, clusterInput, Trigger.perfect, Glide.vocalize,
    reduced, Vowel.short, urat] <;> decide

/-- At the śatṛ junction for the cited dyut exception, samprasāraṇa is
absent. The special treatment uses a and the augment vi. Other contexts
take the ordinary path. No general decision about other Vedic tokens is
intended. -/
def dyutParticipleCopy (r : Register) (t : Trigger) : String :=
  if r == .vedic && t == .yangLuk then
    let (c, _, _) := clusterInput .dyut
    (intensiveCopy t .vik ⟨c, .a⟩).text ++ Addition.vik.text
  else (intensiveCopy t .none (clusterCopy .dyut t)).text

-- coverage: 7.4.65 | two_participles | The two Vedic yaṅ-luk witnesses karikrat and davidyutat show exceptional k plus ri and a plus vi
theorem two_participles (r : Register) (t : Trigger) :
    (krWitness r t = some "karikrat" ↔ r = .vedic ∧ t = .yangLuk) ∧
    (dyutParticipleCopy r t ++ "dyutat" = "davidyutat" ↔ r = .vedic ∧ t = .yangLuk) ∧
    dyutParticipleCopy .ordinary .yangLuk = "de" ∧
    dyutParticipleCopy .ordinary .yang = "de" := by
  refine ⟨karikrat_only r t, ?_⟩
  cases t with
  | lit k => cases k <;> cases r <;> decide
  | _ => cases r <;> decide

/-! ## Perfect junctions

The productive cases here are simple monosyllables. A final group is a
list of consonant tokens, including one token for an aspirate. In counting
for nuṭ the ṛ of ṛdh contributes one additional r, as in the Kāśikā.
The simple constructor excludes the separately named lexemes. We study
the ordinary agentive perfect of bhū and do not decide questions of voice.
-/

structure Shape where
  onset : String
  nucleus : Vowel
  finals : List String
  deriving DecidableEq, Repr

inductive Lexeme where
  | iN | ashReach | ashEat | bhu
  | simple (shape : Shape)
  deriving DecidableEq, Repr

def Lexeme.shape : Lexeme → Shape
  | .iN => ⟨"", .i, []⟩
  | .ashReach | .ashEat => ⟨"", .a, ["ś"]⟩
  | .bhu => ⟨"b", .uu, []⟩
  | .simple s => s

def Shape.copy (s : Shape) : Copy := reduced s.onset s.nucleus

def Shape.halCount (s : Shape) : Nat :=
  s.finals.length + (if s.nucleus == .r then 1 else 0)

def Copy.initialA (s : Copy) : Bool := s.onset == "" && s.vowel == .a

structure Junction where
  copy : Copy
  nut : Bool
  deriving DecidableEq, Repr

def Junction.text (j : Junction) : String := j.copy.text ++ (if j.nut then "n" else "")

def perfectStage (l : Lexeme) (t : Trigger) : Junction :=
  let s := l.shape.copy
  if !t.perfect then ⟨s, false⟩
  else if s.initialA then
    ⟨s.withVowel .aa, l.shape.halCount == 2 || l == .ashReach⟩
  else if l == .iN && t == .lit true then ⟨s.withVowel .ii, false⟩
  else if l == .bhu then ⟨s.withVowel .a, false⟩
  else ⟨s, false⟩

-- coverage: 7.4.69 | iN_length | Only a k-marked perfect ending lengthens the reduplicated i of iṇ
theorem iN_length (t : Trigger) :
    (perfectStage .iN t).copy = ⟨"", .ii⟩ ↔ t = .lit true := by
  cases t with
  | lit k => cases k <;> decide
  | _ => decide

-- coverage: 7.4.70 | initial_length | A reduced initial a lengthens before either type of lit ending, unlike medial a in pac
theorem initial_length (xs : List String) (k : Bool) :
    (perfectStage (.simple ⟨"", .a, xs⟩) (.lit k)).copy = ⟨"", .aa⟩ ∧
    (perfectStage (.simple ⟨"p", .a, ["c"]⟩) (.lit k)).copy = ⟨"p", .a⟩ ∧
    (perfectStage (.simple ⟨"", .a, xs⟩) .other).copy = ⟨"", .a⟩ := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 7.4.71 | double_final_nut | For regular monosyllables nuṭ follows lengthened initial a exactly at count two
theorem double_final_nut (s : Shape) (t : Trigger) :
    (perfectStage (.simple s) t).nut = true ↔
    t.perfect = true ∧ s.copy.initialA = true ∧ s.halCount = 2 := by
  cases h : t.perfect <;> cases ha : s.copy.initialA <;>
    simp [perfectStage, Lexeme.shape, h, ha]

example : (perfectStage (.simple ⟨"", .a, ["ñ", "j"]⟩) (.lit false)).text = "ān" ∧
    (perfectStage (.simple ⟨"", .r, ["dh"]⟩) (.lit true)).text = "ān" ∧
    (perfectStage (.simple ⟨"", .a, ["ṭ"]⟩) (.lit true)).text = "ā" := by decide

-- coverage: 7.4.72 | ash_contrast | With identical sound shapes only aś in the aśnoti sense adds n after ā
theorem ash_contrast (k : Bool) :
    Lexeme.ashReach.shape = Lexeme.ashEat.shape ∧
    (perfectStage .ashReach (.lit k)).text = "ān" ∧
    (perfectStage .ashEat (.lit k)).text = "ā" ∧
    (perfectStage .ashReach .san).nut = false := by
  cases k <;> decide

-- coverage: 7.4.73 | bhu_perfect | Agentive bhū has a in its perfect copy, unlike the u of the desiderative and o of the intensive
theorem bhu_perfect (k : Bool) :
    (perfectStage .bhu (.lit k)).copy = ⟨"b", .a⟩ ∧
    (perfectStage .bhu (.lit false)).text ++ "bhūva" = "babhūva" ∧
    (perfectStage .bhu .san).copy = ⟨"b", .u⟩ ∧
    intensiveCopy .yang .none (perfectStage .bhu .yang).copy = ⟨"b", .o⟩ := by
  cases k <;> decide

/-! The singular perfect of sū is a separate attestation. Only this
Vedic token is meant by the Vedic branch. The ordinary stem ṣuv includes
the effects of other rules. Vedic v is represented as the vuK augment. -/

inductive Pada where
  | parasmai | atmane
  deriving DecidableEq

structure SuParts where
  copy : Copy
  stem : String
  vuk : Bool
  pada : Pada

def suPerfect (r : Register) : SuParts :=
  let base := reduced "s" .uu
  match r with
  | .vedic => ⟨base.withVowel .a, "sū", true, .parasmai⟩
  | .ordinary => ⟨base, "ṣuv", false, .atmane⟩

def SuParts.text (s : SuParts) : String :=
  s.copy.text ++ s.stem ++ (if s.vuk then "v" else "") ++
    (match s.pada with | .parasmai => "a" | .atmane => "e")

-- coverage: 7.4.74 | su_attestation | Vedic third singular sasūva combines a, vuk and parasmai in contrast to ordinary suṣuve
theorem su_attestation :
    (suPerfect .vedic).text = "sasūva" ∧ (suPerfect .ordinary).text = "suṣuve" ∧
    (suPerfect .vedic).vuk = true ∧ (suPerfect .ordinary).vuk = false ∧
    (suPerfect .vedic).pada ≠ (suPerfect .ordinary).pada := by decide

/-! ## Ślu

The lexical sample includes two hā readings. Only the o-hāṅ one belongs
to the second triad. The onset field is supplied after other consonant
rules. For bahulam the sample is limited to cited positive and negative
tokens. There is no general permission to vary every Vedic form.
-/

inductive ShluRoot where
  | nij | vij | vish
  | bhr | maa | ohaa | haa
  | arti | piparti
  | vash | vac | sac | daa | jan | dhaa
  deriving DecidableEq

def ShluRoot.seed : ShluRoot → Copy
  | .nij => reduced "n" .i
  | .vij | .vish => reduced "v" .i
  | .bhr => reduced "b" .r
  | .maa => reduced "m" .aa
  | .ohaa | .haa => reduced "j" .aa
  | .arti => reduced "" .r
  | .piparti => reduced "p" .r
  | .vash | .vac => reduced "v" .a
  | .sac => reduced "s" .a
  | .daa | .dhaa => reduced "d" .aa
  | .jan => reduced "j" .a

def shluStage (reg : Register) (t : Trigger) (x : ShluRoot) : Copy :=
  let s := x.seed
  if t == .shlu then
    match x with
    | .nij | .vij | .vish => guna s
    | .bhr | .maa | .ohaa | .arti | .piparti => s.withVowel .i
    | .vash | .vac | .sac => if reg == .vedic then s.withVowel .i else s
    | _ => s
  else s

theorem shlu_guard (reg : Register) (t : Trigger) (x : ShluRoot) (h : t ≠ .shlu) :
    shluStage reg t x = x.seed := by
  simp [shluStage, h]

-- coverage: 7.4.75 | nij_triad | In the ślu sample exactly nij, vij and viṣ give e, with perfect nij retaining i
theorem nij_triad (reg : Register) (x : ShluRoot) :
    ((shluStage reg .shlu x).vowel = .e ↔ x = .nij ∨ x = .vij ∨ x = .vish) ∧
    (shluStage reg (.lit false) .nij).text = "ni" := by
  cases reg <;> cases x <;> decide

-- coverage: 7.4.76 | bhr_triad | The three i copies bi, mi and ji contrast with the other ha and perfect bhr
theorem bhr_triad (reg : Register) :
    ([.bhr, .maa, .ohaa, .haa] : List ShluRoot).map
      (fun x => (shluStage reg .shlu x).text) = ["bi", "mi", "ji", "ja"] ∧
    (shluStage reg (.lit false) .bhr).text = "ba" := by
  cases reg <;> decide

-- coverage: 7.4.77 | arti_piparti | The two vocalic r copies first yield a by urat and then i under shlu
theorem arti_piparti (reg : Register) :
    ShluRoot.arti.seed.vowel = .a ∧ ShluRoot.piparti.seed.vowel = .a ∧
    shluStage reg .shlu .arti = ⟨"", .i⟩ ∧
    shluStage reg .shlu .piparti = ⟨"p", .i⟩ := by
  cases reg <;> decide

-- coverage: 7.4.78 | vedic_shlu_tokens | Cited Vedic vash, vac, sac show i while daa, jan, dhaa retain a
theorem vedic_shlu_tokens :
    ([.vash, .vac, .sac, .daa, .jan, .dhaa] : List ShluRoot).map
      (fun x => (shluStage .vedic .shlu x).text) = ["vi", "vi", "si", "da", "ja", "da"] ∧
    (shluStage .ordinary .shlu .vac).vowel = .a ∧
    (shluStage .vedic (.lit false) .vac).vowel = .a := by decide

/-! ## Desideratives

The copy and the following root are different inputs. In e.g. the
causative desiderative of bhū, the copy still reflects u while the
following root already shows bhā-. A list gives the permitted outputs,
with the substituted form first when two are possible.
-/

inductive C where
  | p | ph | b | bh | m | y | v | r | l | j
  | s | sh | d | ca | t | h | other
  deriving DecidableEq, Repr

def C.labial : C → Bool
  | .p | .ph | .b | .bh | .m => true
  | _ => false

def C.glide : C → Bool
  | .y | .v | .r | .l => true
  | _ => false

def C.direct (c : C) : Bool := c.labial || c.glide || c == .j

def Vowel.aClass : Vowel → Bool
  | .a | .aa => true
  | _ => false

inductive Six where
  | sru | shru | dru | pru | plu | cyu
  deriving DecidableEq, Repr

def Six.cluster : Six → C × C
  | .sru => (.s, .r)
  | .shru => (.sh, .r)
  | .dru => (.d, .r)
  | .pru => (.p, .r)
  | .plu => (.p, .l)
  | .cyu => (.ca, .y)

def Six.copy : Six → Copy
  | .sru => reduced "s" .u
  | .shru => reduced "ś" .u
  | .dru => reduced "d" .u
  | .pru | .plu => reduced "p" .u
  | .cyu => reduced "c" .u

inductive Following where
  | single (c : C)
  | listed (x : Six)
  | unlisted (first second : C) (rest : List C)
  deriving DecidableEq, Repr

/-- The lexical exception permits one intervening consonant. The
unlisted case models other nonsingleton onsets only. -/
def uChoices (s : Copy) (f : Following) (next : Vowel) : List Copy :=
  if next.aClass then
    match f with
    | .single c => if c.direct then [s.withVowel .i] else [s]
    | .listed x =>
      if x.cluster.2.glide then [s.withVowel .i, s] else [s]
    | .unlisted _ _ _ => [s]
  else [s]

def sanStage (t : Trigger) (s : Copy) (f : Following) (next : Vowel) : List Copy :=
  if t == .san then
    match s.vowel with
    | .a => [s.withVowel .i]
    | .u | .uu => uChoices s f next
    | _ => [s]
  else [s]

-- coverage: 7.4.79 | san_short_a | Only short a changes to i in the a-class before san, independently of the following sounds
theorem san_short_a (onset : String) (f : Following) (v : Vowel) :
    sanStage .san ⟨onset, .a⟩ f v = [⟨onset, .i⟩] ∧
    sanStage .san ⟨onset, .aa⟩ f v = [⟨onset, .aa⟩] ∧
    sanStage (.lit false) ⟨onset, .a⟩ f v = [⟨onset, .a⟩] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 7.4.80 | san_u_direct | With a single consonant, u and long u change only before labial, glide or j plus a or aa
theorem san_u_direct (onset : String) (c : C) (v : Vowel) (grade : Vowel)
    (hu : grade = .u ∨ grade = .uu) :
    sanStage .san ⟨onset, grade⟩ (.single c) v = [⟨onset, .i⟩] ↔
      (c.labial = true ∨ c.glide = true ∨ c = .j) ∧ (v = .a ∨ v = .aa) := by
  have hv : v.aClass = true ↔ v = .a ∨ v = .aa := by cases v <;> decide
  have hc : c.direct = true ↔ c.labial = true ∨ c.glide = true ∨ c = .j := by
    simp [C.direct, or_assoc]
  rw [← hv, ← hc]
  rcases hu with rfl | rfl <;> cases h : v.aClass <;> cases g : c.direct <;>
    simp [sanStage, uChoices, h, g, Copy.withVowel]

-- coverage: 7.4.81 | six_options | Exactly i and u are available for each listed cluster before a or aa, only u elsewhere
theorem six_options (x : Six) (v : Vowel) :
    sanStage .san x.copy (.listed x) v =
      if v.aClass then [x.copy.withVowel .i, x.copy] else [x.copy] := by
  cases x <;> rfl

theorem no_other_cluster (c₁ c₂ : C) (cs : List C) (o : String) (v : Vowel) :
    sanStage .san ⟨o, .u⟩ (.unlisted c₁ c₂ cs) v = [⟨o, .u⟩] := by
  cases h : v.aClass <;> simp [sanStage, uChoices, h]

def Following.exceptional : Following → Bool
  | .listed _ => true
  | _ => false

/-- Across the three desiderative rules, the possibility of a second
output requires both the special lexical condition and its phonetic context. -/
theorem two_choices_iff (t : Trigger) (s : Copy) (f : Following) (v : Vowel) :
    (sanStage t s f v).length = 2 ↔
    t = .san ∧ (s.vowel = .u ∨ s.vowel = .uu) ∧ f.exceptional = true ∧ v.aClass = true := by
  have hu : (uChoices s f v).length = 2 ↔ f.exceptional = true ∧ v.aClass = true := by
    cases f with
    | single c =>
      cases h : v.aClass <;> cases g : c.direct <;> simp [uChoices, h, g, Following.exceptional]
    | listed x =>
      cases x <;> cases h : v.aClass <;>
        simp [uChoices, h, Six.cluster, C.glide, Following.exceptional]
    | unlisted _ _ _ => cases h : v.aClass <;> simp [uChoices, h, Following.exceptional]
  by_cases h : t = .san
  · cases hs : s.vowel <;> simp [sanStage, h, hs, hu]
  · simp [sanStage, h]

theorem desiderative_examples :
    (sanStage .san (perfectStage .bhu .san).copy (.single .bh) .uu).map Copy.text = ["bu"] ∧
    (sanStage .san (perfectStage .bhu .san).copy (.single .bh) .aa).map Copy.text = ["bi"] ∧
    (sanStage .san (clusterCopy (.svapi 0) .san) (.unlisted .s .v []) .aa).map
      Copy.text = ["su"] ∧
    (sanStage .san (clusterCopy (.svapi 2) .san) (.unlisted .s .v []) .aa).map
      Copy.text = ["si"] ∧
    (sanStage .san Six.sru.copy (.listed .sru) .aa).map
      (fun s => s.text ++ "srāvayiṣati") = ["sisrāvayiṣati", "susrāvayiṣati"] ∧
    (sanStage .san Six.sru.copy (.listed .sru) .uu).map Copy.text = ["su"] := by decide

end Panini.Batch.B180
