import Panini.Batch.B033
import Panini.Batch.B061
import Panini.Batch.B123
import Panini.Batch.B175
import Panini.Batch.B177
import Panini.Batch.B178
import Panini.Batch.B179
import Panini.Batch.B180
import Panini.Batch.B181
import Panini.Grammar.Visarga

/-!
# Two copies, three environments

Start from one unprefixed monosyllabic root. In each selected paradigm keep
the edited earlier copy, the independently graded later base and the following
material separate. Results stop before their junctions, assimilation, accent,
or word-final rules. This matters for such sequences as vart + ti, cakṛ + atus,
and can + cur. The three cells are weak active dual liṭ, overt intensive
middle present singular and intensive active present singular after yaṅ loss,
all third person. The cell and, for luk, the fact of loss are given.
We check the intensive reading before either intensive route. The inventory
limits which cells are treated and makes no negative claim outside them.

Kāśikā on the reading and the two-copy trigger
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.22.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.24.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.9.htm

For weak perfects we follow B177's reading of 7.4.11, taking the positive
guṇa illustrated in the examples. The optional short forms are still
prior to the glide before atus.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.10.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.11.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.12.htm

Compare the two sites in the intensive and the effect of īṭ on the ending
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.30.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.83.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.90.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.91.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.92.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.87.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.94.htm
-/

namespace Panini.Derivation.Reduplication
open Batch
open Grammar.Visarga (iast)

inductive Root where
  | kr | smr | svr | vrt | nrt | longK | longSh | longD | longP
  | kram | car | jap | skand | pac
  deriving Repr, DecidableEq

def block : Root → B123.Block
  | .kr => ⟨[.k], .rv, []⟩
  | .smr => ⟨[.s, .m], .rv, []⟩
  | .svr => ⟨[.s, .v], .rv, []⟩
  | .vrt => ⟨[.v], .rv, [.t]⟩
  | .nrt => ⟨[.n], .rv, [.t]⟩
  | .longK => ⟨[.k], .rrv, []⟩
  | .longSh => ⟨[.sh], .rrv, []⟩
  | .longD => ⟨[.d], .rrv, []⟩
  | .longP => ⟨[.p], .rrv, []⟩
  | .kram => ⟨[.k, .r], .a, [.m]⟩
  | .car => ⟨[.c], .a, [.r]⟩
  | .jap => ⟨[.j], .a, [.p]⟩
  | .skand => ⟨[.s, .k], .a, [.n, .d]⟩
  | .pac => ⟨[.p], .a, [.c]⟩

def consonant : B123.C → Sound
  | .k => .k | .kh => .kh | .g => .g | .gh => .gh | .ng => .«ṅ»
  | .c => .c | .ch => .ch | .j => .j | .jh => .jh | .ny => .«ñ»
  | .tt => .«ṭ» | .tth => .«ṭh» | .dd => .«ḍ» | .ddh => .«ḍh» | .nn => .«ṇ»
  | .t => .t | .th => .th | .d => .d | .dh => .dh | .n => .n
  | .p => .p | .ph => .ph | .b => .b | .bh => .bh | .m => .m
  | .y => .y | .r => .r | .l => .l | .v => .v
  | .sh => .«ś» | .ss => .«ṣ» | .s => .s | .h => .h

def slp (b : B123.Block) : List Char :=
  let nucleus := match b.vowel with
    | .a => 'a' | .aa => 'A' | .i => 'i' | .ii => 'I' | .u => 'u' | .uu => 'U'
    | .rv => 'f' | .rrv => 'F' | .lv => 'x' | .e => 'e' | .ai => 'E' | .o => 'o' | .au => 'O'
  (b.onset.map (B175.code ∘ consonant)) ++ nucleus :: b.coda.map (B175.code ∘ consonant)

def spelling (r : Root) : String := String.mk (slp (block r))

def allows (r : Root) (m : B033.Meaning) : Bool :=
  B033.select (.verb (spelling r)) m == some .yaN

def sense (r : Root) (m : B033.Meaning) : Prop :=
  match r with
  | .car | .jap => m = .blameAction
  | .kram => m = .crooked
  | _ => m = .repeated ∨ m = .intense

-- coverage: 3.1.22 | allows_iff | From the segment analysis recover the ordinary repeated or intense reading on the selected one-vowel verbs.
-- coverage: 3.1.23 | allows_iff | Only crooked motion passes for kram.
-- coverage: 3.1.24 | allows_iff | For car and jap the selector requires censure of the action.
theorem allows_iff (r : Root) (m : B033.Meaning) : allows r m = true ↔ sense r m := by
  cases r <;> cases m <;> unfold sense <;> decide

inductive Cell where
  | weak | overt | luk
  deriving Repr, DecidableEq

def inScope : Cell → Root → Bool
  | .weak, .kr | .weak, .smr | .weak, .svr => true
  | .weak, r => (block r).vowel == .rrv
  | .overt, r => (block r).vowel != .rrv
  | .luk, r => decide (r ∈ [.kr, .vrt, .nrt])

def trigger : Cell → B123.Trigger
  | .weak => .lit
  | .overt | .luk => .yang

/-- The lexical index is immaterial for the regular one-block trigger. -/
def pair (r : Root) : B123.Copies := B123.double (.one (block r))

-- coverage: 6.1.8 | advance_pair | Direct liṭ creates the two blocks of the weak route.
-- coverage: 6.1.9 | advance_pair | Both intensive routes use the same yaṅ-triggered pair and reject recopying.
theorem advance_pair (r : Root) (c : Cell) (i : Nat) (next : B123.Trigger) :
    B123.advance (trigger c) (.root i (.one (block r))) = .copied (pair r) ∧
    B123.advance next (.copied (pair r)) = .copied (pair r) := by
  cases c <;> exact ⟨rfl, rfl⟩

/-! ## The open syllable

The conversion to 7.4.59 is total. After reduction we accept only a
and ṛ, the only two reduced vowels in the sample. No root here leaves
an aspirate at the head of the copy. -/

def inputCopy (b : B123.Block) : B179.Copy :=
  let v := match b.vowel with
    | .a => B179.Vowel.a | .aa => .aa | .i => .i | .ii => .ii | .u => .u | .uu => .uu
    | .rv => .vocalicR | .rrv => .longR | .lv => .vocalicL
    | .e => .e | .ai => .ai | .o => .o | .au => .au
  ⟨b.onset.map consonant, v, b.coda.map consonant⟩

def seed? (yang : Bool) (b : B123.Block) : Option B180.Copy := do
  let x := B179.reduceCopy .other yang (inputCopy b)
  let v ← match x.v with
    | .a => some B180.Vowel.a
    | .vocalicR => some .r
    | _ => none
  return B180.urat ⟨String.join (x.onset.map iast), v⟩

def initial : Root → String
  | .kr | .longK | .kram | .car | .skand => "c"
  | .smr | .svr => "s"
  | .nrt => "n"
  | .vrt => "v"
  | .longSh => "ś"
  | .longD => "d"
  | .longP | .pac => "p"
  | .jap => "j"

-- coverage: 7.4.59 | seed_exact | The three input nuclei a, ṛ and ṝ shorten into the domain for the final urat operation.
-- coverage: 7.4.60 | seed_exact | The reduced first copy retains s in smṛ and svṛ and loses the coda of internal ṛ roots.
-- coverage: 7.4.61 | seed_exact | Skand selects k from sk before palatalization, contrasting the two s plus sonorant roots.
-- coverage: 7.4.62 | seed_exact | The selected k in skand and initial k of kṛ, kṝ and kram give c.
-- coverage: 7.4.66 | seed_exact | Each reduced ṛ copy gives a before the intensive augment is chosen.
-- connects: Panini.Batch.B123 | Panini.Batch.B179 | seed_exact | The first block supplied by doubling is reduced directly in the decoded consonant alphabet.
-- connects: Panini.Batch.B179 | Panini.Batch.B180 | seed_exact | Shortening, onset selection and palatalization feed urat without changing the second block.
theorem seed_exact (r : Root) (yang : Bool) :
    seed? yang (pair r).first = some ⟨initial r, .a⟩ ∧ (pair r).second = block r := by
  cases r <;> cases yang <;> decide

structure Step where
  copy : String
  base : String
  tail : String
  deriving Repr, DecidableEq

def Step.stem (x : Step) : String := x.copy ++ x.base

def perfectBase? (b : B123.Block) : Option B177.Base := do
  let v ← match b.vowel with
    | .rv => some B177.Vowel.vocalR
    | .rrv => some .longR
    | _ => none
  return ⟨b.onset.map (iast ∘ consonant), v, b.coda.map (iast ∘ consonant)⟩

def perfect (x : B180.Copy) (b : B123.Block) : List Step :=
  match perfectBase? b with
  | none => []
  | some y => (B177.perfectGrades y).map fun base =>
      ⟨x.text, String.join base, (B061.perfectActive .praDu).text⟩

def intensiveBase? (b : B123.Block) : Option B181.Base := do
  let v ← match b.vowel with
    | .rv => some B181.Vowel.vocalicR
    | .a => some .a
    | _ => none
  return ⟨b.onset.map (iast ∘ consonant), v, b.coda.map (iast ∘ consonant)⟩

def t : B181.Intensive → B180.Trigger
  | .yang => .yang
  | .luk => .yangLuk

/-- All nonempty augments in B181's present inventory are k-marked.
In particular ruk contributes only r. We preserve it although B180's
smaller inventory of named augments has no constructor for it. -/
def extended (m : B181.Intensive) (x : B180.Copy) (aug : String) : String :=
  let y := if aug = "" then B180.intensiveCopy (t m) .none x else x
  y.text ++ aug

theorem marked_agreement (m : B181.Intensive) (o : String) (a : B180.Addition) :
    extended m ⟨o, .a⟩ a.text =
      (B180.intensiveCopy (t m) a ⟨o, .a⟩).text ++ a.text := by
  cases m <;> cases a <;> rfl

def overtBase (y : B181.Base) : String :=
  if y.vowel = .vocalicR ∧ y.coda = [] then B178.rStem y.onset .yang
  else (B181.innerU y).text

/-- SLP1 output alphabet of the luk cells kṛ, vṛt, nṛt with ti or īti. -/
def readLuk (cs : List Char) : String :=
  String.mk (cs.map (fun c => if c = 'f' then 'ṛ' else if c = 'I' then 'ī' else c))

def lukPairs (b : B123.Block) : List (String × String) :=
  let p := slp b
  (B175.endings p .yanLuk .ordinary .usual B175.ti).flatMap fun a =>
    (B175.grade p .yanLuk a).map fun q => (readLuk q, readLuk a.text)

def intensive (m : B181.Intensive) (x : B180.Copy) (b : B123.Block) : List Step :=
  match intensiveBase? b with
  | none => []
  | some y =>
    let right := match m with
      | .yang => [(overtBase y, "ya" ++ (B061.middle .lat .praSg).text)]
      | .luk => lukPairs b
    (B181.additions m ⟨x.onset, .a⟩ y).flatMap fun aug =>
      right.map fun p => ⟨extended m x aug, p.1, p.2⟩

def edit (c : Cell) (d : B123.Copies) : List Step :=
  match seed? (c != .weak) d.first with
  | none => []
  | some x =>
    match c with
    | .weak => perfect x d.second
    | .overt => intensive .yang x d.second
    | .luk => intensive .luk x d.second

def candidates (c : Cell) (r : Root) : List Step :=
  if inScope c r then
    match B123.advance (trigger c) (.root 0 (.one (block r))) with
    | .copied d => edit c d
    | _ => []
  else []

theorem calculation (c : Cell) (r : Root) :
    candidates c r = if inScope c r then edit c (pair r) else [] := by
  unfold candidates
  rw [(advance_pair r c 0 .ordinary).1]

/-! ## Independent characterization of all the outputs -/

def lefts (c : Cell) (r : Root) : List String :=
  let a := initial r ++ "a"
  match c with
  | .weak => [a]
  | .luk => [a ++ "r", a ++ "ri", a ++ "rī"]
  | .overt =>
    match r with
    | .vrt | .nrt => [a ++ "rī"]
    | .car | .jap | .kram => [a ++ "n"]
    | .skand => [a ++ "nī"]
    | _ => [initial r ++ "ā"]

def weakBases : Root → List String
  | .kr => ["kṛ"]
  | .smr => ["smar"]
  | .svr => ["svar"]
  | .longK => ["kar"]
  | .longSh => ["śṛ", "śar"]
  | .longD => ["dṛ", "dar"]
  | .longP => ["pṛ", "par"]
  | _ => []

def overtBases : Root → List String
  | .kr => ["krī"]
  | .smr => ["smar"]
  | .svr => ["svar"]
  | .vrt => ["vṛt"]
  | .nrt => ["nṛt"]
  | .kram => ["kram"]
  | .car => ["cur"]
  | .jap => ["jap"]
  | .skand => ["skand"]
  | .pac => ["pac"]
  | _ => []

/-- Pair the chosen ending with its own grade before combining with the copies. -/
def rights : Cell → Root → List (String × String)
  | .weak, r => (weakBases r).map (·, "atus")
  | .overt, r => (overtBases r).map (·, "yate")
  | .luk, .kr => [("kar", "īti"), ("kar", "ti")]
  | .luk, .vrt => [("vṛt", "īti"), ("vart", "ti")]
  | .luk, .nrt => [("nṛt", "īti"), ("nart", "ti")]
  | .luk, _ => []

-- coverage: 7.3.84 | grade_by_ending | Kṛ receives ar with each ending of the active yaṅ-luk sample.
-- coverage: 7.3.86 | grade_by_ending | Vṛt and nṛt show light penultimate guṇa with unaugmented ti.
-- coverage: 7.3.87 | grade_by_ending | With īṭ, vowel-initial pit blocks just the medial grade in these abhyasta roots.
-- coverage: 7.3.94 | grade_by_ending | Enumerating optional īṭ precedes the grade test on each yaṅ-luk branch.
-- connects: Panini.Batch.B123 | Panini.Batch.B175 | grade_by_ending | The unshortened second block supplies the correct grade site for each augmented or plain ending.
theorem grade_by_ending (r : Root) (h : inScope .luk r = true) :
    lukPairs (pair r).second = rights .luk r := by
  cases r <;> first | decide | contradiction

-- coverage: 7.4.10 | expansion | In the weak dual smṛ and svṛ yield ar after their onset clusters, while kṛ keeps ṛ.
-- coverage: 7.4.11 | expansion | Kṝ has only kar following the edited ca in the weak dual.
-- coverage: 7.4.12 | expansion | Śṝ, dṝ and pṝ each retain the two weak dual options before glide formation.
-- coverage: 7.4.30 | expansion | Overt yaṅ gives rī in kṛ but ar in smṛ and svṛ alongside the lengthened copy.
-- coverage: 7.4.83 | expansion | Lengthen the intensive a only in the unaugmented copies of this sample.
-- coverage: 7.4.84 | expansion | Skand adds nī after the selected and palatalized onset plus short a.
-- coverage: 7.4.85 | expansion | The nasal-final kram adds n to the short copy.
-- coverage: 7.4.86 | expansion | Jap supplies n despite the final p.
-- coverage: 7.4.87 | expansion | Car takes n after the copy under expressed yaṅ.
-- coverage: 7.4.88 | expansion | Car gives can + cur, preserving a in the first member.
-- coverage: 7.4.90 | expansion | Vṛt and nṛt have only rī in the overt cell, with the base unchanged.
-- coverage: 7.4.91 | expansion | For these internal-ṛ roots all three luk augment choices combine with both ending-conditioned grades.
-- coverage: 7.4.92 | expansion | For final ṛ in kṛ all three luk choices survive and both endings take the same base.
-- connects: Panini.Batch.B177 | Panini.Batch.B178 | expansion | Compare final ṛ on the same two-block input in the weak and overt intensive branches.
-- connects: Panini.Batch.B179 | Panini.Batch.B181 | expansion | The selected onset is kept through augmentation, including skand and kram.
-- connects: Panini.Batch.B180 | Panini.Batch.B181 | expansion | The actual augment controls whether the copy's a lengthens.
-- connects: Panini.Batch.B175 | Panini.Batch.B181 | expansion | Both active endings are distributed across the three independently licensed reduplicative augments.
-- connects: Panini.Batch.B061 | Panini.Batch.B177 | expansion | In the restricted weak dual the selected grades remain paired with the actual atus ending.
theorem expansion (c : Cell) (r : Root) :
    candidates c r = (lefts c r).flatMap fun a =>
      (rights c r).map fun p => ⟨a, p.1, p.2⟩ := by
  cases c <;> cases r <;> decide

theorem member_iff (c : Cell) (r : Root) (x : Step) :
    x ∈ candidates c r ↔ x.copy ∈ lefts c r ∧ (x.base, x.tail) ∈ rights c r := by
  rw [expansion, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hm⟩
    obtain ⟨⟨b, e⟩, he, rfl⟩ := List.mem_map.mp hm
    exact ⟨ha, he⟩
  · rintro ⟨ha, he⟩
    exact ⟨x.copy, ha, List.mem_map.mpr ⟨(x.base, x.tail), he, rfl⟩⟩

theorem branches (c : Cell) (r : Root) :
    (candidates c r).Nodup ∧
    (candidates c r).length =
      if inScope c r then
        if c = .luk then 6 else if r ∈ [.longSh, .longD, .longP] then 2 else 1
      else 0 := by
  rw [expansion]
  cases c <;> cases r <;> decide

/-- The public generation request carries a meaning exactly on the two
intensive branches. A supplied luk still requires a licensed yaṅ. -/
inductive Request where
  | perfect
  | yang (m : B033.Meaning)
  | elided (m : B033.Meaning)
  deriving Repr, DecidableEq

def Request.cell : Request → Cell
  | .perfect => .weak
  | .yang _ => .overt
  | .elided _ => .luk

def Request.fits (r : Root) : Request → Prop
  | .perfect => True
  | .yang m | .elided m => sense r m

def generate (r : Root) : Request → List Step
  | .perfect => candidates .weak r
  | .yang m => if allows r m then candidates .overt r else []
  | .elided m => if allows r m then candidates .luk r else []

-- connects: Panini.Batch.B033 | Panini.Batch.B123 | generate_iff | The yaṅ selected from the actual root spelling and meaning triggers the same duplication before loss or retention.
-- connects: Panini.Batch.B033 | Panini.Batch.B181 | generate_iff | The license for kram, car and jap is checked before any n-augment and second-copy change.
theorem generate_iff (r : Root) (q : Request) (x : Step) :
    x ∈ generate r q ↔ q.fits r ∧ x.copy ∈ lefts q.cell r ∧
      (x.base, x.tail) ∈ rights q.cell r := by
  cases q with
  | perfect => simp [generate, Request.fits, Request.cell, member_iff]
  | yang m | elided m =>
    by_cases h : sense r m <;>
      simp [generate, Request.fits, Request.cell, member_iff, allows_iff, h]

/-! ## Inversion, keeping and then hiding the following material -/

def roots : List Root :=
  [.kr, .smr, .svr, .vrt, .nrt, .longK, .longSh, .longD, .longP,
   .kram, .car, .jap, .skand, .pac]

/-- Only the right-hand pair is needed for a first hypothesis. A malformed
copy can still invalidate it, so the public parser checks the whole step. -/
def hypothesis (base tail : String) : Option (Cell × Root) :=
  let c := if tail = "atus" then Cell.weak else if tail = "yate" then .overt else .luk
  (roots.find? (fun r => (rights c r).contains (base, tail))).map (c, ·)

theorem right_inverse (c : Cell) (r : Root) :
    ∀ p ∈ rights c r, hypothesis p.1 p.2 = some (c, r) := by
  cases c <;> cases r <;> decide

def parse? (x : Step) : Option (Cell × Root) :=
  (hypothesis x.base x.tail).bind fun p =>
    if x ∈ candidates p.1 p.2 then some p else none

theorem parse_iff (x : Step) (c : Cell) (r : Root) :
    parse? x = some (c, r) ↔ x ∈ candidates c r := by
  constructor
  · unfold parse?
    rw [Option.bind_eq_some]
    rintro ⟨⟨c', r'⟩, _, h⟩
    dsimp at h
    split at h
    · cases h
      assumption
    · contradiction
  · intro h
    have he := right_inverse c r (x.base, x.tail) ((member_iff ..).mp h).2
    simp [parse?, he, h]

theorem parse_generated (x : Step) (r : Root) (q : Request) :
    x ∈ generate r q ↔ parse? x = some (q.cell, r) ∧ q.fits r := by
  rw [generate_iff, parse_iff, member_iff, and_comm]

theorem identifiable {r s : Root} {q u : Request} {x : Step}
    (hx : x ∈ generate r q) (hy : x ∈ generate s u) : q.cell = u.cell ∧ r = s := by
  have eq := ((parse_generated ..).mp hx).1.symm.trans ((parse_generated ..).mp hy).1
  exact Prod.mk.inj (Option.some.inj eq)

def stems (c : Cell) (r : Root) := (candidates c r).map Step.stem

theorem stem_collision (c : Cell) (r : Root) :
    (stems c r).Nodup ↔ ¬(c = .luk ∧ r = .kr) := by
  unfold stems
  rw [expansion]
  cases c <;> cases r <;> decide

def common (r : Root) : List String :=
  (stems .overt r).filter (fun s => (stems .luk r).contains s)

theorem common_list (r : Root) :
    common r = match r with
      | .vrt => ["varīvṛt"]
      | .nrt => ["narīnṛt"]
      | _ => [] := by
  unfold common stems
  rw [expansion, expansion]
  cases r <;> decide

-- connects: Panini.Batch.B175 | Panini.Batch.B181 | shared_stem | The common rī copy yields an identical stem only where the īṭ ending also blocks the internal guṇa.
theorem shared_stem (r : Root) (m n : B033.Meaning) (s : String) :
    (s ∈ (generate r (.yang m)).map Step.stem ∧ s ∈ (generate r (.elided n)).map Step.stem) ↔
    sense r m ∧ sense r n ∧ ((r = .vrt ∧ s = "varīvṛt") ∨ (r = .nrt ∧ s = "narīnṛt")) := by
  by_cases hm : sense r m
  · by_cases hn : sense r n
    · have hh : s ∈ common r ↔
          (r = .vrt ∧ s = "varīvṛt") ∨ (r = .nrt ∧ s = "narīnṛt") := by
        rw [common_list]
        cases r <;> simp
      simpa [common, stems, generate, allows_iff, hm, hn] using hh
    · simp [generate, allows_iff, hn]
  · simp [generate, allows_iff, hm]

theorem contrasting_forms :
    generate .smr .perfect = [⟨"sa", "smar", "atus"⟩] ∧
    generate .smr (.yang .repeated) = [⟨"sā", "smar", "yate"⟩] ∧
    generate .longD .perfect = [⟨"da", "dṛ", "atus"⟩, ⟨"da", "dar", "atus"⟩] ∧
    generate .skand (.yang .intense) = [⟨"canī", "skand", "yate"⟩] ∧
    generate .car (.yang .blameAction) = [⟨"can", "cur", "yate"⟩] ∧
    generate .kram (.yang .crooked) = [⟨"can", "kram", "yate"⟩] := by decide

theorem exclusions :
    generate .jap (.yang .blameAgent) = [] ∧
    generate .kram (.yang .repeated) = [] ∧
    generate .kr (.elided .cause) = [] ∧
    parse? ⟨"vārī", "vṛt", "yate"⟩ = none ∧
    parse? ⟨"varī", "vart", "īti"⟩ = none ∧
    parse? ⟨"car", "kṛ", "ti"⟩ = none ∧
    parse? ⟨"ca", "kar", "atus"⟩ = some (.weak, .longK) ∧
    parse? ⟨"ca", "kṛ", "atus"⟩ = some (.weak, .kr) := by decide

/-- In scope, every admitted reading has an actual output. The restriction
on cell inventory is independent of lexical censure and motion readings. -/
theorem generated_iff (r : Root) (q : Request) :
    generate r q ≠ [] ↔ inScope q.cell r = true ∧ q.fits r := by
  have hm (x : Step) : x ∈ generate r q ↔ x ∈ candidates q.cell r ∧ q.fits r := by
    rw [parse_generated, parse_iff]
  have hc : candidates q.cell r ≠ [] ↔ inScope q.cell r = true := by
    have h := (branches q.cell r).2
    rw [← List.length_pos_iff, h]
    split
    · next he =>
      rw [he, eq_self, iff_true]
      split
      · decide
      · split <;> decide
    · next he => simp [he]
  rw [← hc]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨h₁, h₂⟩ := (hm x).mp hx
    exact ⟨List.ne_nil_of_mem h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h₁
    exact List.ne_nil_of_mem ((hm x).mpr ⟨hx, h₂⟩)

-- connects: Panini.Batch.B177 | Panini.Batch.B178 | common_grade | Among shared roots precisely the onset clusters permit one right-hand grade to serve both weak liṭ and overt yaṅ.
theorem common_grade (r : Root) (m : B033.Meaning) (b : String) :
    (b ∈ (generate r .perfect).map Step.base ∧ b ∈ (generate r (.yang m)).map Step.base) ↔
      sense r m ∧ ((r = .smr ∧ b = "smar") ∨ (r = .svr ∧ b = "svar")) := by
  by_cases hm : sense r m
  · have hw : (candidates .weak r).map Step.base = weakBases r := by
      rw [expansion]
      cases r <;> decide
    have ho : (candidates .overt r).map Step.base = overtBases r := by
      rw [expansion]
      cases r <;> decide
    simp only [generate, (allows_iff r m).mpr hm, if_true, hw, ho, hm, true_and]
    cases r <;> simp [weakBases, overtBases]
    rintro rfl
    decide
  · simp [generate, allows_iff, hm]

end Panini.Derivation.Reduplication
