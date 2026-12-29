import Std

/-!
# Doubling and vocalisation in 6.1.1–20

The model takes analysed phonemes and grammatical environments as inputs.
A single-vowel portion includes the consonants up to the next vowel, and
can overlap its neighbour in the input. The selected portion is copied
only once. The output retains the two occurrences separately so that
later changes can affect just one of them.

Sources for the readings, examples and exceptions are the Kāśikāvṛtti
and Jinendrabuddhi's Nyāsa under the individual rules of 6.1.
* https://sa.wikisource.org/wiki/काशिका/षष्ठोऽध्यायः/प्रथमः_पादः
* https://sa.wikisource.org/wiki/काशिकाविवरणपञ्जिका/षष्ठोऽध्यायः/प्रथमः_पादः
* S. C. Vasu under https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.3/
  and https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.17/

Scope is the regular choice of the first or second single-vowel
portion at the copying stage, including longer hosts.
We exclude special third-portion choices, denominative alternatives,
the b and r-before-y vārttikas, and optional Vedic omission. We use the
reading in which just the first consonant following the initial vowel
can be left behind by 6.1.3. The inputs already reflect any required
substitution, augment and treatment as the original (sthānivadbhāva).
The model does not infer the tense or affix from spelling. Outputs are
intermediate forms, before the usual reduction of the copy, accent,
sandhi and inflection, except where a particular effect is indicated.
-/

namespace Panini.Batch.B123

/-- Dental d is distinct from retroflex ḍ. The retroflex stops and
nasal use doubled letters, ng and ny denote ṅ and ñ, sh and ss denote
ś and ṣ. Each constructor represents one phoneme. -/
inductive C where
  | k | kh | g | gh | ng | c | ch | j | jh | ny
  | tt | tth | dd | ddh | nn | t | th | d | dh | n
  | p | ph | b | bh | m | y | r | l | v | sh | ss | s | h
  deriving DecidableEq, Repr

/-- rv, rrv and lv denote vocalic ṛ, ṝ and ḷ. -/
inductive V where
  | a | aa | i | ii | u | uu | rv | rrv | lv | e | ai | o | au
  deriving DecidableEq, Repr

inductive Phone where
  | con (initial : C)
  | vow (v : V)
  deriving DecidableEq, Repr

abbrev Text := List Phone

def consonants (xs : List C) : Text := xs.map Phone.con

def nuclei (xs : Text) : List V :=
  xs.filterMap fun
    | .vow v => some v
    | .con _ => none

@[simp] theorem nuclei_append (x y : Text) : nuclei (x ++ y) = nuclei x ++ nuclei y :=
  List.filterMap_append

@[simp] theorem nuclei_consonants (xs : List C) : nuclei (consonants xs) = [] := by
  induction xs with
  | nil => rfl
  | cons initial cs ih => exact ih

/-- One vowel surrounded by any number of consonants. -/
structure Block where
  onset : List C
  vowel : V
  coda : List C
  deriving DecidableEq, Repr

def Block.text (b : Block) : Text :=
  consonants b.onset ++ [.vow b.vowel] ++ consonants b.coda

@[simp] theorem block_nucleus (b : Block) : nuclei b.text = [b.vowel] := by
  simp only [Block.text, nuclei_append, nuclei_consonants]
  rfl

/-- If a third nucleus is present, it and the entire remainder are
outside either of the two possible targets for the regular rules. -/
def trailing : Option (V × Text) → Text
  | none => []
  | some (v, rest) => Phone.vow v :: rest

inductive Host where
  | one (b : Block)
  | many (start : List C) (v : V) (middle : List C) (w : V) (tail : List C)
      (more : Option (V × Text))
  deriving DecidableEq, Repr

def Host.two (start : List C) (v : V) (middle : List C) (w : V) (tail : List C) : Host :=
  .many start v middle w tail none

def Host.text : Host → Text
  | .one b => b.text
  | .many start v m w t more =>
      consonants start ++ [.vow v] ++ consonants m ++ [.vow w] ++ consonants t ++ trailing more

structure Window where
  pre : Text
  target : Block
  post : Text
  deriving DecidableEq, Repr

def excluded (initial : C) : Bool := initial == .n || initial == .d || initial == .r

/-- A single n, d or r does not constitute a cluster. -/
def cut : List C → List C × List C
  | x :: nextC :: cs =>
      if excluded x then ([x], nextC :: cs) else ([], x :: nextC :: cs)
  | cs => ([], cs)

theorem cut_reassembles (m : List C) : (cut m).1 ++ (cut m).2 = m := by
  match m with
  | [] => rfl
  | [_] => rfl
  | x :: nextC :: cs => cases h : excluded x <;> simp [cut, h]

def choose : Host → Window
  | .one b => ⟨[], b, []⟩
  | .many [] v m w t more =>
      ⟨[.vow v] ++ consonants (cut m).1, ⟨(cut m).2, w, t⟩, trailing more⟩
  | .many (initial :: cs) v m w t more =>
      ⟨[], ⟨initial :: cs, v, m⟩, [.vow w] ++ consonants t ++ trailing more⟩

/-- The input is completely recovered by suppressing the new copy. -/
theorem choose_reassembles (h : Host) :
    (choose h).pre ++ (choose h).target.text ++ (choose h).post = h.text := by
  cases h with
  | one b => simp [choose, Host.text]
  | many start v m w t more =>
    cases start with
    | cons initial cs => simp [choose, Host.text, Block.text, List.append_assoc]
    | nil =>
      have eq : consonants (cut m).1 ++ consonants (cut m).2 = consonants m := by
        simpa only [consonants, List.map_append] using congrArg consonants (cut_reassembles m)
      simp only [choose, Host.text, Block.text]
      apply congrArg (fun xs : Text => xs ++ trailing more)
      change ([Phone.vow v] ++ consonants (cut m).1) ++
        (consonants (cut m).2 ++ [Phone.vow w] ++ consonants t) =
        ([Phone.vow v] ++ consonants m ++ [Phone.vow w]) ++ consonants t
      simp only [← List.append_assoc]
      rw [List.append_assoc [Phone.vow v] (consonants (cut m).1), eq]

structure Copies where
  pre : Text
  first : Block
  second : Block
  post : Text
  deriving DecidableEq, Repr

def double (h : Host) : Copies :=
  let w := choose h
  ⟨w.pre, w.target, w.target, w.post⟩

def Copies.abhyaasa (d : Copies) : Text := d.first.text
def Copies.abhyasta (d : Copies) : Text := d.abhyaasa ++ d.second.text
def Copies.text (d : Copies) : Text := d.pre ++ d.abhyasta ++ d.post
def Copies.onAbhyaasa (d : Copies) (f : Block → Block) : Copies :=
  { d with first := f d.first }

/-- Every regular doubling inserts exactly one nucleus, independently
of the sizes of the consonant clusters and of the untouched text. -/
theorem one_extra_nucleus (h : Host) :
    (nuclei (double h).text).length = (nuclei h.text).length + 1 := by
  have eq := congrArg (fun s : Text => (nuclei s).length) (choose_reassembles h)
  simp only [double, Copies.text, Copies.abhyasta, Copies.abhyaasa, nuclei_append,
    block_nucleus, List.length_append, List.length_cons, List.length_nil] at eq ⊢
  omega

-- coverage: 6.1.1 | double_first | Copy the entire sole vowel-bearing block or the maximal first block of a consonant-initial host.
theorem double_first (b : Block) (initial : C) (cs m t : List C) (v w : V)
    (more : Option (V × Text)) :
    (double (.one b)).text = b.text ++ b.text ∧
    (double (.many (initial :: cs) v m w t more)).text =
      (Block.mk (initial :: cs) v m).text ++ (Block.mk (initial :: cs) v m).text ++
      ([Phone.vow w] ++ consonants t ++ trailing more) := by
  simp [double, choose, Copies.text, Copies.abhyasta, Copies.abhyaasa]

-- coverage: 6.1.2 | second_nucleus | A vowel-initial host with multiple vowels copies the second in place, with the full surviving onset and coda.
theorem second_nucleus (v w : V) (m t : List C) (more : Option (V × Text)) :
    (double (.many [] v m w t more)).first = ⟨(cut m).2, w, t⟩ ∧
    nuclei (double (.many [] v m w t more)).text = [v, w, w] ++ nuclei (trailing more) := by
  constructor
  · rfl
  · simp only [double, choose, Copies.text, Copies.abhyasta, Copies.abhyaasa,
      nuclei_append, nuclei_consonants, block_nucleus]
    rfl

-- coverage: 6.1.3 | cluster_boundary | Move just the initial n, d or r of a second-position cluster outside the duplicated span, retaining a singleton.
theorem cluster_boundary (v w : V) (x nextC : C) (cs t : List C)
    (more : Option (V × Text)) :
    let d := double (.many [] v (x :: nextC :: cs) w t more)
    d.pre = (if x = .n ∨ x = .d ∨ x = .r then [.vow v, .con x] else [.vow v]) ∧
    d.first.onset = (if x = .n ∨ x = .d ∨ x = .r then nextC :: cs else x :: nextC :: cs) ∧
    (double (.many [] v [x] w t more)).first.onset = [x] := by
  by_cases h : x = .n ∨ x = .d ∨ x = .r <;>
    simp [double, choose, cut, excluded, or_assoc, h, consonants]

/-- The desiderative of und supplies the two-vowel host undiṣ.
Compare īkṣiṣ, where k remains, and a singleton n. -/
example :
    (double (.two [] .u [.n, .d] .i [.ss])).text =
      [.vow .u, .con .n, .con .d, .vow .i, .con .ss, .con .d, .vow .i, .con .ss] ∧
    (double (.two [] .ii [.k, .ss] .i [.ss])).first.onset = [.k, .ss] ∧
    (double (.two [] .a [.n] .i [.ss])).first.onset = [.n] := by decide

-- coverage: 6.1.4 | edit_first_only | An abhyāsa operation edits the earlier occurrence while the original host remains intact after removal of that copy.
theorem edit_first_only (h : Host) (f : Block → Block) :
    let d := (double h).onAbhyaasa f
    d.abhyaasa = (f (choose h).target).text ∧
    d.pre ++ d.second.text ++ d.post = h.text :=
  ⟨rfl, choose_reassembles h⟩

-- coverage: 6.1.5 | joint_scope | Abhyasta covers both copies together and is strictly longer than either single component in vowel count.
theorem joint_scope (d : Copies) :
    nuclei d.abhyasta = [d.first.vowel, d.second.vowel] ∧
    d.abhyasta ≠ d.abhyaasa ∧ d.abhyasta ≠ d.second.text := by
  have p : nuclei d.abhyasta = [d.first.vowel, d.second.vowel] := by
    simp [Copies.abhyasta, Copies.abhyaasa]
  refine ⟨p, ?_, ?_⟩
  · intro e
    rw [e, Copies.abhyaasa, block_nucleus] at p
    simp at p
  · intro e
    rw [e, block_nucleus] at p
    simp at p

/-! ### Lexical designation and the contexts that license doubling

Kāśikā on 6.1.6 explicitly counts jakṣ and six further roots through
vevīṅ, with consecutive citations 1072–1078 in the linked edition.
Indices here are local to that numbering. Zero stands for an unindexed
derived host. A lexical abhyasta does not thereby contain an abhyāsa.
-/

inductive Stage where
  | root (citation : Nat) (host : Host)
  | copied (d : Copies)
  | nonverbal (s : Text)
  deriving DecidableEq, Repr

def Stage.text : Stage → Text
  | .root _ h => h.text
  | .copied d => d.text
  | .nonverbal s => s

def Stage.earlier : Stage → Option Text
  | .copied d => some d.abhyaasa
  | _ => none

def Stage.joint : Stage → Option Text
  | .copied d => some d.abhyasta
  | .root i h => if 1072 ≤ i ∧ i < 1072 + 7 then some h.text else none
  | .nonverbal _ => none

inductive Trigger where
  | lit | san | yang | shlu | cang | ordinary
  deriving DecidableEq, Repr

/-- For san and yaṅ the host includes the relevant derived material
(e.g. iṭ in und-i-ṣ). Ślu is a morphologically marked disappearance.
A missing phonetic suffix on its own is no trigger. -/
def advance (t : Trigger) : Stage → Stage
  | .root i h => if t = .ordinary then .root i h else .copied (double h)
  | s => s

-- coverage: 6.1.6 | lexical_scope | The seven consecutive Kāśikā citations confer whole-root abhyasta status without blocking a new liṭ copy.
theorem lexical_scope (i : Nat) (h : Host) :
    ((Stage.root i h).joint = some h.text ∧
     (Stage.root i h).earlier = none ∧
     (advance .lit (.root i h)).earlier = some (choose h).target.text) ↔
      1072 ≤ i ∧ i ≤ 1078 := by
  simp [Stage.joint, Stage.earlier, advance, double, Copies.abhyaasa]
  omega

/-- In jāgṛ, the first maximal single-vowel portion is jāg. -/
example :
    let s := Stage.root 1073 (.two [.j] .aa [.g] .rv [])
    s.joint = some s.text ∧ s.earlier = none ∧
    (advance .lit s).earlier = some [.con .j, .vow .aa, .con .g] := by decide

/-- In daridrā just dar is selected. See Prakriyāsarvasva on 6.1.1
at https://sanskritvidya.com/panini/6/1/1. The lexical designation
covers all three original nuclei. The new joint designation has two. -/
example :
    let s := Stage.root 1074 (.many [.d] .a [.r] .i [.d, .r] (some (.aa, [])))
    (s.joint.map nuclei = some [.a, .i, .aa]) ∧
    (advance .lit s).earlier = some [.con .d, .vow .a, .con .r] ∧
    (advance .lit s).joint.map nuclei = some [.a, .a] ∧
    nuclei (advance .lit s).text = [.a, .a, .i, .aa] := by decide

def lengthen : V → V
  | .a => .aa
  | .i => .ii
  | .u => .uu
  | .rv => .rrv
  | v => v

def tuj : Block := ⟨[.t], .u, [.j]⟩

/-- Narrow Vedic witness for 6.1.7, the long ū of tūtujāna.
Nyāsa limits this instance to the observed kānac environment. The
change can be applied even when the copy has already lost its coda. -/
def tujLength (vedic kanac : Bool) (d : Copies) : Copies :=
  if vedic && kanac && d.second == tuj then
    d.onAbhyaasa fun b => { b with vowel := lengthen b.vowel }
  else d

-- coverage: 6.1.7 | tuj_length_scope | In the Vedic kānac example lengthen only the first tu and rule out ordinary or non-kānac use.
theorem tuj_length_scope (vedic kanac : Bool) :
    let d := (double (.one tuj)).onAbhyaasa fun b => { b with coda := [] }
    let out := tujLength vedic kanac d
    out.abhyaasa = [.con .t, .vow (if vedic && kanac then .uu else .u)] ∧
    out.second = tuj ∧ (out ≠ d ↔ vedic = true ∧ kanac = true) := by
  cases vedic <;> cases kanac <;> decide

-- coverage: 6.1.8 | lit_changes_iff | On the regular branch liṭ changes the sound string precisely for analysed roots lacking a structural copy.
theorem lit_changes_iff (s : Stage) :
    (advance .lit s).text ≠ s.text ↔ ∃ i h, s = .root i h := by
  cases s with
  | root i h =>
    simp [advance, Stage.text]
    intro eq
    have delta := one_extra_nucleus h
    rw [eq] at delta
    omega
  | copied _ | nonverbal _ => simp [advance]

/-- The anabhyāsa condition is shared. Later triggers cannot add
another pair to an already copied host, even with a different affix. -/
theorem once_only (t next : Trigger) (s : Stage) (ht : t ≠ .ordinary) :
    advance next (advance t s) = advance t s := by
  cases s <;> simp [advance, ht]

-- coverage: 6.1.9 | san_yang | Both derived-root triggers copy the selected portion, admitting the augment in the second portion under san and excluding recopying.
theorem san_yang (i : Nat) (h : Host) :
    advance .san (.root i h) = .copied (double h) ∧
    advance .yang (.root i h) = .copied (double h) ∧
    advance .san (advance .yang (.root i h)) = advance .yang (.root i h) ∧
    (advance .san (.root 0 (.two [] .a [.tt] .i [.ss]))).earlier =
      some [.con .tt, .vow .i, .con .ss] :=
  ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 6.1.10 | shlu_effect | A ślu deletion doubles the eligible host, whereas unmarked absence leaves that same input intact.
theorem shlu_effect (i : Nat) (h : Host) :
    (advance .shlu (.root i h)).joint = some ((choose h).target.text ++ (choose h).target.text) ∧
    advance .shlu (.root i h) ≠ advance .ordinary (.root i h) ∧
    advance .ordinary (.root i h) = .root i h :=
  ⟨rfl, by simp [advance], rfl⟩

example : (advance .shlu (.root 0 (.one ⟨[.h], .u, []⟩))).text =
    [.con .h, .vow .u, .con .h, .vow .u] := by decide

/-- Restricted preparation for 6.1.11. The caller supplies a causative
after ṇi deletion, with ā before a final consonant and eligible for
the 7.4.1 shortening cited by Kāśikā. Augments are external to this
domain. We only compute the result up to the copying operation. -/
def cangAfterDeletion (onset : List C) (finalC : C) : Stage :=
  let longStem : Block := ⟨onset, .aa, [finalC]⟩
  let prepared := { longStem with vowel := V.a }
  advance .cang (.root 0 (.one prepared))

-- coverage: 6.1.11 | cang_prepared | For the pāc pattern after ṇi deletion, both copies reflect prior shortening in the root domain.
theorem cang_prepared (start : List C) (finalC : C) :
    (cangAfterDeletion start finalC).earlier =
        some (consonants start ++ [.vow .a, .con finalC]) ∧
    nuclei (cangAfterDeletion start finalC).text = [.a, .a] := by
  constructor
  · simp [cangAfterDeletion, advance, Stage.earlier, double, choose,
          Copies.abhyaasa, Block.text, consonants]
  · simp only [cangAfterDeletion, advance, reduceCtorEq, ↓reduceIte, Stage.text,
        double, choose, Copies.text, Copies.abhyasta, Copies.abhyaasa,
        nuclei_append, block_nucleus]
    rfl

example : (cangAfterDeletion [.p] .c).text =
    [.con .p, .vow .a, .con .c, .con .p, .vow .a, .con .c] := by decide

/-! ### The three exceptional forms of 6.1.12

The input blocks denote dāś 'give', sah 'endure' and mih 'sprinkle'
in the senses identified in the Kāśikā. Their exceptional kvasu branch
suppresses doubling and iṭ. For other inputs only the regular liṭ copying
stage is displayed, without attempting a general participle derivation.
-/

def daash : Block := ⟨[.d], .aa, [.sh]⟩
def sah : Block := ⟨[.s], .a, [.h]⟩
def mih : Block := ⟨[.m], .i, [.h]⟩

def kvasuBase (q : Block) : Stage :=
  if q = daash ∨ q = sah ∨ q = mih then
    .root 0 (.one ⟨q.onset, lengthen q.vowel, if q = mih then [.ddh] else q.coda⟩)
  else advance .lit (.root 0 (.one q))

def exceptionalNom (q : Block) : Option Text :=
  match kvasuBase q with
  | .root _ h => some (h.text ++ [.con .v, .vow .aa, .con .n])
  | _ => none

-- coverage: 6.1.12 | kvasu_exceptions | Exactly the three modelled exceptional nominatives bypass the liṭ copy and assemble directly with vān.
theorem kvasu_exceptions (q : Block) :
    ((kvasuBase q).earlier = none ↔ q = daash ∨ q = sah ∨ q = mih) ∧
    exceptionalNom daash = some [.con .d, .vow .aa, .con .sh, .con .v, .vow .aa, .con .n] ∧
    exceptionalNom sah = some [.con .s, .vow .aa, .con .h, .con .v, .vow .aa, .con .n] ∧
    exceptionalNom mih = some [.con .m, .vow .ii, .con .ddh, .con .v, .vow .aa, .con .n] := by
  constructor
  · unfold kvasuBase
    split <;> simp_all [advance, Stage.earlier]
  · decide

/-! ### A shared saṃprasāraṇa operation

In these inputs the target semivowel precedes the single nucleus.
The model performs 1.1.45 and the contraction of 6.1.108 together,
so yaj gives ij at this intermediate step. Only the glide immediately
before the nucleus is processed. In vyadh this leaves the v intact.
See Kāśikā on 6.1.13–20, 6.1.37 and S. C. Vasu on
https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.108/
and https://brijs.github.io/ashtadhyayi-explorer/sutra/6.4.2/.
-/

def glideVowel : C → Option V
  | .y => some .i
  | .v => some .u
  | .r => some .rv
  | .l => some .lv
  | _ => none

def vocalise (q : Block) : Block :=
  match q.onset.reverse with
  | [] => q
  | g0 :: rest =>
    match glideVowel g0 with
    | none => q
    | some v => ⟨rest.reverse, v, q.coda⟩

theorem vocalise_last (before after : List C) (glide : C) (old newV : V)
    (h : glideVowel glide = some newV) :
    vocalise ⟨before ++ [glide], old, after⟩ = ⟨before, newV, after⟩ := by
  simp [vocalise, h]

inductive Formation where
  | mainSyang | subordinateSyang | otherYaa
  deriving DecidableEq, Repr

inductive Compound where
  | tatpurusha | bahuvrihi | other
  deriving DecidableEq, Repr

def putra : Text := [.con .p, .vow .u, .con .t, .con .r, .vow .a]
def pati : Text := [.con .p, .vow .a, .con .t, .vow .i]
def bandhu : Text := [.con .b, .vow .a, .con .n, .con .dh, .vow .u]

/-- Restricted to a feminine in -yā after a consonant. The derivation
distinguishes the principal ṣyaṅ from a subordinate use or a formally
similar ending. The y of the ending alone is vocalised and the new i is
lengthened as in 6.4.2. Compare kārīṣagandhīputra in Kāśikā 6.1.13. -/
def compoundText (origin : Formation) (kind : Compound)
    (stem : Text) (lastC : C) (right : Text) : Text :=
  let ending : Block := ⟨[.y], .aa, []⟩
  let changed := vocalise ending
  let chosen :=
    if origin = .mainSyang ∧
        ((kind = .tatpurusha ∧ (right = putra ∨ right = pati)) ∨
         (kind = .bahuvrihi ∧ right = bandhu)) then
      { changed with vowel := lengthen changed.vowel }
    else ending
  stem ++ [.con lastC] ++ chosen.text ++ right

-- coverage: 6.1.13 | tatpurusha_ii | A main ṣyaṅ in the consonant-plus-yā pattern yields ī before precisely the whole tatpuruṣa members putra or pati.
theorem tatpurusha_ii (origin : Formation) (stem right : Text) (lastC : C) :
    compoundText origin .tatpurusha stem lastC right =
      stem ++ [.con lastC] ++ [.vow .ii] ++ right ↔
    origin = .mainSyang ∧ (right = putra ∨ right = pati) := by
  simp only [compoundText, reduceCtorEq, true_and, false_and, or_false,
    List.append_cancel_right_eq, List.append_cancel_left_eq]
  split
  · exact iff_of_true (by decide) (by assumption)
  · exact iff_of_false (by decide) (by assumption)

-- coverage: 6.1.14 | bandhu_ii | Before exactly bandhu the change is controlled by bahuvrīhi status and the origin of the feminine suffix.
theorem bandhu_ii (origin : Formation) (kind : Compound) (stem : Text) (lastC : C) :
    compoundText origin kind stem lastC bandhu =
      stem ++ [.con lastC] ++ [.vow .ii] ++ bandhu ↔
    origin = .mainSyang ∧ kind = .bahuvrihi := by
  simp only [compoundText, List.append_cancel_right_eq, List.append_cancel_left_eq]
  cases origin <;> cases kind <;> decide

/-- A longer member beginning with putra, or a subordinate ṣyaṅ, does
not supply the licensed context. -/
example :
    let kula : Text := [.con .k, .vow .u, .con .l, .vow .a]
    compoundText .mainSyang .tatpurusha [] .dh (putra ++ kula) =
        [.con .dh, .con .y, .vow .aa] ++ (putra ++ kula) ∧
    compoundText .subordinateSyang .tatpurusha [] .dh pati =
        [.con .dh, .con .y, .vow .aa] ++ pati := by decide

/-! ### 6.1.15–20, root versus copy

These lists refer to the verbal senses specified by Kāśikā. Only the
listed homonyms and eligible verbal suffixes are in scope. The caller
supplies kit or ṅit, including status conferred by other rules.
We omit veñ, vyeñ, hveñ, śvi from the general first list and the
perfect substitute vay from the second. Their special environments
would require further rules. The specific vyeñ intensive is included
separately. The lists are not a test for other roots' eligibility.

We compute the immediate contraction, before changes such as 6.4.2,
7.4.60, 7.4.66 or consonant substitutions. For example, output uc
from vac on the kit branch precedes uk in ukta.
-/

def vac : Block := ⟨[.v], .a, [.c]⟩
def svap : Block := ⟨[.s, .v], .a, [.p]⟩
def yaj : Block := ⟨[.y], .a, [.j]⟩
def vap : Block := ⟨[.v], .a, [.p]⟩
def vah : Block := ⟨[.v], .a, [.h]⟩
def vas : Block := ⟨[.v], .a, [.s]⟩
def vad : Block := ⟨[.v], .a, [.d]⟩

def grah : Block := ⟨[.g, .r], .a, [.h]⟩
def jyaa : Block := ⟨[.j, .y], .aa, []⟩
def vyadh : Block := ⟨[.v, .y], .a, [.dh]⟩
def vash : Block := ⟨[.v], .a, [.sh]⟩
def vyac : Block := ⟨[.v, .y], .a, [.c]⟩
def vrashc : Block := ⟨[.v, .r], .a, [.sh, .c]⟩
def prach : Block := ⟨[.p, .r], .a, [.ch]⟩
def bhrasj : Block := ⟨[.bh, .r], .a, [.s, .j]⟩

def vacGroup : List Block := [vac, svap, yaj, vap, vah, vas, vad]
def grahGroup : List Block := [grah, jyaa, vyadh, vash, vyac, vrashc, prach, bhrasj]

inductive Marker where
  | kit | ngit | plain
  deriving DecidableEq, Repr

/-- The regular marker test, prior to the particular yaṅ rules. -/
def atMarker (m : Marker) (q : Block) : Block :=
  if m ≠ .plain ∧ ((m = .kit ∧ q ∈ vacGroup) ∨ q ∈ grahGroup)
  then vocalise q else q

-- coverage: 6.1.15 | vac_kit | On seven roots including vac, svap and yaj the kit branch makes a real glide change and plain or ordinary ṅit does not.
theorem vac_kit (q : Block) (member : q ∈ vacGroup) :
    atMarker .kit q = vocalise q ∧ atMarker .kit q ≠ q ∧
    atMarker .ngit q = q ∧ atMarker .plain q = q := by
  have test : vacGroup.all (fun x => decide (vocalise x ≠ x ∧ x ∉ grahGroup)) = true :=
    by decide
  obtain ⟨changed, separate⟩ := of_decide_eq_true (List.all_eq_true.mp test q member)
  simp [atMarker, member, changed, separate]

-- coverage: 6.1.16 | grah_both | For eight specified roots either regular ṅit or inherited kit vocalises the glide, preserving the coda.
theorem grah_both (q : Block) (member : q ∈ grahGroup) :
    atMarker .kit q = vocalise q ∧ atMarker .ngit q = vocalise q ∧
    atMarker .ngit q ≠ q ∧ (atMarker .ngit q).coda = q.coda ∧ atMarker .plain q = q := by
  have test : grahGroup.all
      (fun x => decide (vocalise x ≠ x ∧ (vocalise x).coda = x.coda)) = true := by decide
  obtain ⟨changed, keep⟩ := of_decide_eq_true (List.all_eq_true.mp test q member)
  simp [atMarker, member, changed, keep]

example :
    atMarker .kit vac = ⟨[], .u, [.c]⟩ ∧ atMarker .kit yaj = ⟨[], .i, [.j]⟩ ∧
    atMarker .ngit grah = ⟨[.g], .rv, [.h]⟩ ∧
    atMarker .kit vyadh = ⟨[.v], .i, [.dh]⟩ ∧
    atMarker .kit ⟨[.y], .aa, []⟩ = ⟨[.y], .aa, []⟩ := by decide

/-- Kāśikā on 6.1.17 distinguishes the non-kit case from the kit case.
For kit the prior root change feeds duplication. For non-kit only the
abhyāsa undergoes this operation on the two groups. -/
def perfect (kit : Bool) (q : Block) : Copies :=
  let base := atMarker (if kit then .kit else .plain) q
  let d := double (.one base)
  if kit = false ∧ (q ∈ vacGroup ∨ q ∈ grahGroup) then d.onAbhyaasa vocalise else d

-- coverage: 6.1.17 | perfect_scope | For the two restricted groups, contrast non-kit liṭ changing only the first copy with kit root change before doubling.
theorem perfect_scope (q : Block) (member : q ∈ vacGroup ∨ q ∈ grahGroup) :
    (perfect false q).first = vocalise q ∧ (perfect false q).second = q ∧
    (perfect true q).first = vocalise q ∧ (perfect true q).second = vocalise q ∧
    (perfect false q).second ≠ (perfect true q).second := by
  have changed : q ≠ vocalise q := by
    rcases member with h | h
    · obtain ⟨eq, ne, _⟩ := vac_kit q h
      exact (eq ▸ ne : vocalise q ≠ q).symm
    · obtain ⟨_, eq, ne, _⟩ := grah_both q h
      exact (eq ▸ ne : vocalise q ≠ q).symm
  simp [perfect, atMarker, member, double, choose, Copies.onAbhyaasa, changed]

example :
    (perfect false vac).text = [.vow .u, .con .c, .con .v, .vow .a, .con .c] ∧
    (perfect false vyadh).first = ⟨[.v], .i, [.dh]⟩ ∧
    (perfect false vyadh).second = vyadh := by decide

/-- The root portion of causative svāpi is svāp. Here ṇi is represented
by the morphological analysis. We retain sup for the caṅ copying stage
after collapsing the intervening u → o → u described by Kāśikā 6.1.18. -/
def sleepStem (causative : Bool) (t : Trigger) : Block :=
  let longForm := { svap with vowel := lengthen svap.vowel }
  if causative then
    if t = .cang then vocalise longForm else longForm
  else svap

-- coverage: 6.1.18 | sleep_before_cang | Causative svāp yields sup only in the caṅ branch of this preparation, feeding both copies.
theorem sleep_before_cang (causative : Bool) (t : Trigger) :
    (sleepStem causative t = ⟨[.s], .u, [.p]⟩ ↔ causative = true ∧ t = .cang) ∧
    (advance .cang (.root 0 (.one (sleepStem true .cang)))).joint =
      some [.con .s, .vow .u, .con .p, .con .s, .vow .u, .con .p] := by
  cases causative <;> cases t <;> decide

def syam : Block := ⟨[.s, .y], .a, [.m]⟩
def vye : Block := ⟨[.v, .y], .e, []⟩

/-- Yaṅ has marker ṅ. Its specific prohibition for vaś takes priority
over the ordinary 6.1.16 operation. This is the root component only,
before any further transformations of the intensive. -/
def intensive (q : Block) : Block :=
  if q = vash then q
  else if q ∈ [svap, syam, vye] then vocalise q
  else atMarker .ngit q

-- coverage: 6.1.19 | intensive_three | Yaṅ gives sup, sim, vi respectively in the root component before lengthening and later intensive operations.
theorem intensive_three :
    intensive svap = ⟨[.s], .u, [.p]⟩ ∧ intensive syam = ⟨[.s], .i, [.m]⟩ ∧
    intensive vye = ⟨[.v], .i, []⟩ ∧
    atMarker .ngit svap = svap ∧ atMarker .ngit syam = syam ∧ atMarker .ngit vye = vye :=
  by decide

-- coverage: 6.1.20 | vash_override | Yaṅ blocks otherwise licensed vaś to uś while the other represented grah roots retain ordinary ṅit behaviour.
theorem vash_override (q : Block) (member : q ∈ grahGroup) :
    intensive vash = vash ∧ atMarker .ngit vash = ⟨[], .u, [.sh]⟩ ∧
    (intensive q ≠ atMarker .ngit q ↔ q = vash) := by
  refine ⟨by decide, by decide, ?_⟩
  have test : grahGroup.all (fun x => decide (x ∉ [svap, syam, vye])) = true := by decide
  have outside := of_decide_eq_true (List.all_eq_true.mp test q member)
  by_cases h : q = vash
  · subst q
    decide
  · rw [intensive, if_neg h, if_neg outside]
    simp [h]

end Panini.Batch.B123
