import Panini.Batch.B111
import Panini.Batch.B112
import Panini.Batch.B128
import Panini.Batch.B135
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B175
import Panini.Batch.B185

/-!
# From a comparison to its possible degree stems and back

Use the strict-score model of B111, with one focal object and one score
per rival. The separate-standard flag records the syntactic analysis even
for groups. We select one of nine nominal inputs. Paṭu is the regular
quality control, pācaka the non-quality control and kartṛ a tṛc agent.
The other six are the lexical cases of 5.3.60–64. The Kāśikā on 5.3.60
explicitly licenses the two vowel-initial affixes here even where the
ordinary quality test would fail. The replacement is evidence of this
exception. Praśasya need not be classified as a regular quality word.

The outputs are uninflected stems in IAST. The internal alphabet is SLP1.
We assume bha before the vowel-initial suffixes and a pada edge before
tara and tama in yuvan. For kartṛ the preceding kar grade is supplied.
We omit possessor derivatives, finite hosts and subsequent feminization.
The last section takes a separately given compound analysis.

Kāśikā on comparison, the class restriction and its exceptions
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.57.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.58.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.59.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.60.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.62.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.64.htm
-/

namespace Panini.Derivation.Evaluative
open Batch

inductive Head where
  | lexical (word : B112.Lexeme)
  | pacaka | kartr
  deriving Repr, DecidableEq

def Head.text : Head → String
  | .lexical l => l.spelling
  | .pacaka => "pAcaka"
  | .kartr => "kartf"

def Head.kind : Head → B111.Base
  | .lexical .patu => .quality
  | .kartr => .trc
  | _ => .otherNominal

structure Scale where
  score : Nat
  rivals : List Nat
  separate : Bool
  deriving Repr, DecidableEq

def Scale.wins (q : Scale) : Prop :=
  q.rivals ≠ [] ∧ ∀ n ∈ q.rivals, n < q.score

instance (q : Scale) : Decidable q.wins := by unfold Scale.wins; infer_instance

def Scale.pair (q : Scale) : Bool := q.separate || q.rivals.length == 1

def comparison (d : B112.Degree) : Bool := decide (d = .tarap ∨ d = .iyasun)

def plain (pair : Bool) : B112.Degree := if pair then .tarap else .tamap
def strong (pair : Bool) : B112.Degree := if pair then .iyasun else .isthan

/-- A simple B111 selection followed by any additional lexical license.
This tests the actual availability of a substitute, independently of
whether the unreplaced word can also survive the next stage. -/
def exceptional (h : Head) (d : B112.Degree) : Bool :=
  match h with
  | .lexical l => (B112.bases l d).any (· != l.spelling)
  | _ => false

def extend (h : Head) : B111.DegreeSuffix → List B112.Degree
  | .tarap => if exceptional h .iyasun then [.tarap, .iyasun] else [.tarap]
  | .tamap => if exceptional h .isthan then [.tamap, .isthan] else [.tamap]
  | .iyasun => [.iyasun]
  | .isthan => [.isthan]

def select (reg : B111.Register) (q : Scale) (h : Head) : List B112.Degree :=
  (B111.degrees reg h.kind q.separate q.score q.rivals).flatMap (extend h)

def permits (reg : B111.Register) : Head → Bool
  | .pacaka => false
  | .kartr => decide (reg = .vedic)
  | .lexical _ => true

def suffixes (reg : B111.Register) (pair : Bool) (h : Head) : List B112.Degree :=
  if permits reg h then [plain pair, strong pair] else [plain pair]

private theorem expansion (reg : B111.Register) (h : Head) (b : Bool) :
    ((if b then B111.DegreeSuffix.tarap else .tamap) ::
      B111.offer (h.kind = .quality ∨ (reg = .vedic ∧ (h.kind = .trn ∨ h.kind = .trc)))
        [if b then .iyasun else .isthan]).flatMap (extend h) = suffixes reg b h := by
  cases h with
  | lexical l => cases l <;> cases reg <;> cases b <;> decide
  | _ => cases reg <;> cases b <;> decide

-- coverage: 5.3.55 | select_eq | A strict maximum over at least two rivals without a separate standard takes the highest degree.
-- coverage: 5.3.57 | select_eq | One rival or an expressed standard selects the comparative only with strict superiority.
-- coverage: 5.3.58 | select_eq | Paṭu receives the vowel option, pācaka does not, and the lexical substitutes have an independent license.
-- coverage: 5.3.59 | select_eq | Kartṛ additionally receives the vowel suffix only in Vedic comparison.
-- connects: Panini.Batch.B111 | Panini.Batch.B112 | select_eq | Extend the ranking and class test to the substitution cases without declaring each such word a quality.
theorem select_eq (reg : B111.Register) (q : Scale) (h : Head) :
    select reg q h = if q.wins then suffixes reg q.pair h else [] := by
  by_cases hw : q.wins
  · have he : q.rivals ≠ [] ∧ ∀ n ∈ q.rivals, n < q.score := hw
    rw [if_pos hw]
    unfold select B111.degrees
    rw [B111.offer, if_pos he]
    by_cases hp : q.separate = true ∨ q.rivals.length = 1
    · rw [if_pos hp, show q.pair = true by simpa [Scale.pair] using hp]
      exact expansion reg h true
    · rw [if_neg hp, show q.pair = false by simpa [Scale.pair, not_or] using hp]
      exact expansion reg h false
  · have hn : ¬ (q.rivals ≠ [] ∧ ∀ n ∈ q.rivals, n < q.score) := hw
    simp [select, B111.degrees, B111.offer, hn, hw]

theorem select_iff (reg : B111.Register) (q : Scale) (h : Head) (d : B112.Degree) :
    d ∈ select reg q h ↔ q.wins ∧ comparison d = q.pair ∧
      (d.vocalic = true → permits reg h = true) := by
  rw [select_eq]
  split
  · next hw =>
    rw [and_iff_right hw]
    cases e : q.pair <;> cases he : permits reg h <;> cases d <;>
      simp [suffixes, he, comparison, plain, strong] <;> decide
  · next hw => simp [hw]

/-!
## Later stem and suffix edits

The vṛddha branch in B112 stops at jya. Retain the independent varṣ
substitution of 6.4.157, as explicitly directed under 5.3.62. An unchanged
yuvan enters the glide operation of 6.4.156. The one-vowel substitutes
śra, jya and kan must survive the ordinary ṭi cut. After jya, āyas needs
a + ā contraction where śra + īyas instead needs guṇa.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.154.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.156.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.157.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.160.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.163.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm
-/

def sources (h : Head) (d : B112.Degree) : List String :=
  match h with
  | .lexical l => B112.bases l d ++
      (if l = .vrddha ∧ d.vocalic then [l.spelling] else [])
  | _ => [h.text]

def beforeT (s : String) : List Char :=
  if s = "yuvan" then
    (B185.nLopa ⟨[.y, .u, .v, .a], .n⟩ true true .other).map B175.code
  else s.toList

abbrev Pieces := List Char × List Char

def vocalicPlans (h : Head) (s : String) (pair : Bool) : List Pieces :=
  if h = .kartr ∨ s = "yuvan" ∨ s = "vfdDa" then
    [B158.degreePlan s.toList (h == .kartr) (if pair then .iyas else .istha)]
  else
    B159.degreePairs .ordinary s.toList (if pair then .iyas else .istha)

def plans (h : Head) (d : B112.Degree) (s : String) : List Pieces :=
  if d.vocalic then vocalicPlans h s (comparison d)
  else [(beforeT s, d.material.toList)]

def coalesce (p : Pieces) : List Char :=
  if p.1.getLast? = some 'a' ∧ p.2.head? = some 'A' then
    B128.homogeneous p.1.dropLast .a .short .a .long p.2.tail
  else B158.joinPieces p

/-- IAST rendering of the closed SLP1 alphabet used below. -/
def letter : Char → String
  | 'A' => "ā" | 'I' => "ī" | 'f' => "ṛ" | 'S' => "ś" | 'z' => "ṣ"
  | 'Q' => "ḍh" | 'w' => "ṭ" | 'W' => "ṭh" | 'D' => "dh"
  | c => String.singleton c

structure Path where
  suffix : B112.Degree
  source : String
  pieces : Pieces
  deriving Repr, DecidableEq

def Path.stem (x : Path) : String := String.join ((coalesce x.pieces).map letter)

def paths (h : Head) (d : B112.Degree) : List Path :=
  (sources h d).flatMap fun s => (plans h d s).map fun p => ⟨d, s, p⟩

def realize (h : Head) (d : B112.Degree) : List String := (paths h d).map Path.stem

theorem path_iff (h : Head) (d : B112.Degree) (x : Path) :
    x ∈ paths h d ↔ x.suffix = d ∧ x.source ∈ sources h d ∧ x.pieces ∈ plans h d x.source := by
  rw [paths, List.mem_flatMap]
  constructor
  · rintro ⟨s, hs, hm⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact ⟨rfl, hs, hp⟩
  · rintro ⟨rfl, hs, hp⟩
    exact ⟨x.source, hs, List.mem_map.mpr ⟨x.pieces, hp, rfl⟩⟩

/-- A comparison table independent of the SLP1 transducer. These columns
describe realizations after selection. Pācaka has no vowel column in use. -/
def ordinaryStem : Head → String
  | .lexical .prashasya => "praśasya"
  | .lexical .vrddha => "vṛddha"
  | .lexical .antika => "antika"
  | .lexical .badha => "bāḍha"
  | .lexical .yuvan => "yuva"
  | .lexical .alpa => "alpa"
  | .lexical .patu => "paṭu"
  | .pacaka => "pācaka"
  | .kartr => "kartṛ"

def vowelStems (pair : Bool) : Head → List String
  | .lexical .prashasya => if pair then ["śreyas", "jyāyas"] else ["śreṣṭha", "jyeṣṭha"]
  | .lexical .vrddha => if pair then ["jyāyas", "varṣīyas"] else ["jyeṣṭha", "varṣiṣṭha"]
  | .lexical .antika => if pair then ["nedīyas"] else ["nediṣṭha"]
  | .lexical .badha => if pair then ["sādhīyas"] else ["sādhiṣṭha"]
  | .lexical .yuvan => if pair then ["kanīyas", "yavīyas"] else ["kaniṣṭha", "yaviṣṭha"]
  | .lexical .alpa => if pair then ["kanīyas", "alpīyas"] else ["kaniṣṭha", "alpiṣṭha"]
  | .lexical .patu => if pair then ["paṭīyas"] else ["paṭiṣṭha"]
  | .pacaka => []
  | .kartr => if pair then ["karīyas"] else ["kariṣṭha"]

-- coverage: 8.2.7 | ordinary_stems | Before tara and tama the assumed nominal pada edge of yuvan loses n.
-- connects: Panini.Batch.B112 | Panini.Batch.B185 | ordinary_stems | Resolve consonant-initial degrees without an early substitute and apply n-lopa to the surviving yuvan.
theorem ordinary_stems (h : Head) (b : Bool) :
    realize h (plain b) = [ordinaryStem h ++ (if b then "tara" else "tama")] := by
  cases h with
  | lexical l => cases l <;> cases b <;> decide
  | _ => cases b <;> decide

-- coverage: 5.3.60 | vowel_stems | The śra branch of praśasya produces śreyas and śreṣṭha.
-- coverage: 5.3.61 | vowel_stems | Preserve jya alongside śra in both degrees.
-- coverage: 5.3.62 | vowel_stems | Vṛddha shares jya with praśasya and retains the distinct varṣ branch.
-- coverage: 5.3.63 | vowel_stems | The neda and sādha substitutions feed final vowel loss for antika and bāḍha respectively.
-- coverage: 5.3.64 | vowel_stems | The optional kan branch survives together with the changed yuvan or the regular alpa.
-- coverage: 6.4.154 | vowel_stems | The tṛc agent loses both sounds of tṛ on the licensed vowel branch.
-- coverage: 6.4.155 | vowel_stems | Cut the last vowel of paṭu, alpa, neda and sādha before the selected degree.
-- coverage: 6.4.156 | vowel_stems | Unreplaced yuvan gives yavīyas or yaviṣṭha by glide cut, grade and joining.
-- coverage: 6.4.157 | vowel_stems | The additional vṛddha branch produces varṣīyas or varṣiṣṭha.
-- coverage: 6.4.160 | vowel_stems | Only jya before the comparative has the special āyas ending.
-- coverage: 6.4.163 | vowel_stems | One-vowel śra, jya and kan avoid the ordinary ṭi cut.
-- coverage: 6.1.78 | vowel_stems | In the yuvan branch o becomes av before either vowel-initial ending.
-- coverage: 6.1.87 | vowel_stems | The a of śra with i or ī, and that of jya with i, gives e.
-- coverage: 6.1.101 | vowel_stems | Jya plus āyas coalesces to jyāyas on both lexical branches.
-- connects: Panini.Batch.B112 | Panini.Batch.B158 | vowel_stems | Distinguish the continuing yuvan branch from kan and the later varṣ alternative from jya.
-- connects: Panini.Batch.B112 | Panini.Batch.B159 | vowel_stems | The actual one-vowel substitutes control ṭi protection and the initial of īyas.
-- connects: Panini.Batch.B159 | Panini.Batch.B128 | vowel_stems | The āyas resulting specifically from jya triggers a plus ā contraction at this boundary.
theorem vowel_stems (h : Head) (b : Bool) (ok : h ≠ .pacaka) :
    realize h (strong b) = vowelStems b h := by
  cases h with
  | lexical l => cases l <;> cases b <;> decide
  | kartr => cases b <;> decide
  | pacaka => contradiction

/-! ## Selection, realization and a finite inverse -/

def generate (reg : B111.Register) (q : Scale) (h : Head) : List Path :=
  (select reg q h).flatMap (paths h)

def stems (reg : B111.Register) (q : Scale) (h : Head) : List String :=
  (generate reg q h).map Path.stem

-- connects: Panini.Batch.B111 | Panini.Batch.B159 | generate_iff | A trace requires a winning context for that degree and the correctly edited pieces from that same source.
theorem generate_iff (reg : B111.Register) (q : Scale) (h : Head) (x : Path) :
    x ∈ generate reg q h ↔ q.wins ∧ comparison x.suffix = q.pair ∧
      (x.suffix.vocalic = true → permits reg h = true) ∧
      x.source ∈ sources h x.suffix ∧ x.pieces ∈ plans h x.suffix x.source := by
  rw [generate, List.mem_flatMap]
  simp only [select_iff, path_iff]
  constructor
  · rintro ⟨d, ⟨hw, hc, hv⟩, rfl, hs, hp⟩
    exact ⟨hw, hc, hv, hs, hp⟩
  · rintro ⟨hw, hc, hv, hs, hp⟩
    exact ⟨x.suffix, ⟨hw, hc, hv⟩, rfl, hs, hp⟩

def paradigm (reg : B111.Register) (b : Bool) (h : Head) : List String :=
  (ordinaryStem h ++ (if b then "tara" else "tama")) ::
    (if permits reg h then vowelStems b h else [])

-- connects: Panini.Batch.B111 | Panini.Batch.B158 | stems_eq | General ranking input selects the exact stem row including the register-sensitive kartṛ edit.
theorem stems_eq (reg : B111.Register) (q : Scale) (h : Head) :
    stems reg q h = if q.wins then paradigm reg q.pair h else [] := by
  unfold stems generate
  rw [select_eq]
  split
  · by_cases hp : permits reg h = true
    · have hn : h ≠ .pacaka := by rintro rfl; contradiction
      simp only [suffixes, hp, if_true, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_append, paradigm]
      change realize h (plain q.pair) ++ realize h (strong q.pair) = _
      rw [ordinary_stems, vowel_stems h q.pair hn]
      rfl
    · simp only [suffixes, if_neg hp, List.flatMap_cons, List.flatMap_nil, List.append_nil, paradigm]
      exact ordinary_stems h q.pair
  · rfl

def heads : List Head :=
  [.lexical .prashasya, .lexical .vrddha, .lexical .antika, .lexical .badha,
   .lexical .yuvan, .lexical .alpa, .lexical .patu, .pacaka, .kartr]

theorem heads_all (h : Head) : h ∈ heads := by
  cases h with
  | lexical l => cases l <;> decide
  | _ => decide

def index (reg : B111.Register) (b : Bool) (s : String) : List Head :=
  heads.filter fun h => (paradigm reg b h).contains s

theorem index_iff (reg : B111.Register) (b : Bool) (s : String) (h : Head) :
    h ∈ index reg b s ↔ s ∈ paradigm reg b h := by simp [index, heads_all]

def parse (reg : B111.Register) (q : Scale) (s : String) : List Head :=
  if q.wins then index reg q.pair s else []

theorem parse_iff (reg : B111.Register) (q : Scale) (s : String) (h : Head) :
    h ∈ parse reg q s ↔ ∃ x ∈ generate reg q h, x.stem = s := by
  rw [← List.mem_map (f := Path.stem), ← stems, stems_eq]
  by_cases hw : q.wins <;> simp [parse, hw, index_iff]

theorem parse_nodup (reg : B111.Register) (q : Scale) (s : String) :
    (parse reg q s).Nodup := by
  unfold parse
  split
  · exact List.Pairwise.filter _ (show heads.Nodup by decide)
  · exact List.nodup_nil

def shared (pair : Bool) : List String :=
  if pair then ["jyāyas", "kanīyas"] else ["jyeṣṭha", "kaniṣṭha"]

theorem multiplicity (reg : B111.Register) (b : Bool) (h : Head) :
    ∀ s ∈ paradigm reg b h, (index reg b s).length = if s ∈ shared b then 2 else 1 := by
  cases h with
  | lexical l => cases reg <;> cases b <;> cases l <;> decide
  | _ => cases reg <;> cases b <;> decide

theorem two_sources (reg : B111.Register) (b : Bool) :
    index reg b (if b then "jyāyas" else "jyeṣṭha") =
      [.lexical .prashasya, .lexical .vrddha] ∧
    index reg b (if b then "kanīyas" else "kaniṣṭha") =
      [.lexical .yuvan, .lexical .alpa] := by cases reg <;> cases b <;> decide

-- connects: Panini.Batch.B112 | Panini.Batch.B111 | ambiguous_iff | Only the two shared substitutions of the degree chosen by the given ranking yield multiple lexical parses.
theorem ambiguous_iff (reg : B111.Register) (q : Scale) (s : String) :
    1 < (parse reg q s).length ↔ q.wins ∧ s ∈ shared q.pair := by
  by_cases hw : q.wins
  · simp only [parse, hw, if_true, true_and]
    constructor
    · intro hm
      obtain ⟨h, hh⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt hm)
      rw [multiplicity reg q.pair h s ((index_iff ..).mp hh)] at hm
      split at hm
      · assumption
      · contradiction
    · intro hs
      have hh := two_sources reg q.pair
      cases e : q.pair <;> simp [e, shared] at hs hh ⊢ <;>
        rcases hs with rfl | rfl <;> simp [hh.1, hh.2]
  · simp [parse, hw]

/-!
## Reusing the degree stem as the second member in 6.2.25

The Kāśikā specifies the readings of the first member (for example,
gamana taken as an event). We use B135's local lexical-accent instruction.
The frame supplies the accent and counts for the actual compound. Empty
output here means this rule supplies no accent instruction.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.25.htm
-/

def substitutions : List String := ["Sra", "jya", "kan"]

-- connects: Panini.Batch.B112 | Panini.Batch.B135 | targeted | The IAST words in the accent rule pick out precisely the śra, jya and kan paths after all degree edits.
theorem targeted (h : Head) (d : B112.Degree) :
    ∀ x ∈ paths h d, x.stem ∈ B135.degrees ↔ x.source ∈ substitutions := by
  cases h with
  | lexical l => cases l <;> cases d <;> decide
  | _ => cases d <;> decide

def accented (reg : B111.Register) (q : Scale) (h : Head) (f : B135.Frame)
    (k : B135.Form) (event : Bool) : List (Path × B135.Accent) :=
  (generate reg q h).flatMap fun x =>
    (B135.bhava f k event x.stem).map fun a => (x, a)

-- coverage: 6.2.25 | accented_iff | In this degree inventory preserve the event first member's lexical accent in a karmadhāraya exactly on the śra, jya and kan branches.
-- connects: Panini.Batch.B135 | Panini.Batch.B159 | accented_iff | Although later degree operations change the visible word, the earlier branch exactly predicts the compound accent instruction.
-- connects: Panini.Batch.B111 | Panini.Batch.B135 | accented_iff | An eligible event compound still requires an actual degree path selected by the comparison.
theorem accented_iff (reg : B111.Register) (q : Scale) (h : Head) (f : B135.Frame)
    (k : B135.Form) (event : Bool) (x : Path) (a : B135.Accent) :
    (x, a) ∈ accented reg q h f k event ↔
      x ∈ generate reg q h ∧ k = .karmadharaya ∧ event = true ∧
      x.source ∈ substitutions ∧ a = f.lexical := by
  rw [accented, List.mem_flatMap]
  constructor
  · rintro ⟨y, hy, ha⟩
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp ha
    cases eq
    obtain ⟨⟨hk, he, hm⟩, hf⟩ := (B135.bhava_iff ..).mp hb
    obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp hy
    exact ⟨hy, hk, he, (targeted h d _ hd).mp hm, hf⟩
  · rintro ⟨hx, hk, he, hs, ha⟩
    obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp hx
    exact ⟨x, hx, List.mem_map.mpr ⟨a, (B135.bhava_iff ..).mpr
      ⟨⟨hk, he, (targeted h d _ hd).mpr hs⟩, ha⟩, rfl⟩⟩

theorem branch_controls :
    stems .ordinary ⟨9, [4, 4], false⟩ (.lexical .vrddha) =
      ["vṛddhatama", "jyeṣṭha", "varṣiṣṭha"] ∧
    stems .ordinary ⟨9, [4, 4], true⟩ (.lexical .vrddha) =
      ["vṛddhatara", "jyāyas", "varṣīyas"] ∧
    stems .ordinary ⟨9, [4], false⟩ .kartr = ["kartṛtara"] ∧
    stems .vedic ⟨9, [4], false⟩ .kartr = ["kartṛtara", "karīyas"] ∧
    stems .ordinary ⟨9, [4], false⟩ (.lexical .yuvan) =
      ["yuvatara", "kanīyas", "yavīyas"] := by decide

theorem contrastive_inputs :
    parse .ordinary ⟨9, [4], false⟩ "jyāyas" = [.lexical .prashasya, .lexical .vrddha] ∧
    parse .ordinary ⟨9, [4], false⟩ "varṣīyas" = [.lexical .vrddha] ∧
    parse .ordinary ⟨9, [4, 3], false⟩ "jyāyas" = [] ∧
    parse .ordinary ⟨9, [9], false⟩ "kanīyas" = [] ∧
    parse .ordinary ⟨9, [], true⟩ "śreyas" = [] ∧
    parse .ordinary ⟨9, [4], true⟩ "jyeyas" = [] ∧
    parse .ordinary ⟨9, [4], true⟩ "pācakīyas" = [] := by decide

theorem event_contrast :
    let f : B135.Frame := ⟨⟨0, .udatta⟩, 2, 1⟩
    let accents := accented .ordinary ⟨9, [4], false⟩ (.lexical .alpa) f
    (accents .karmadharaya true).map (fun p => (p.1.stem, p.2)) = [("kanīyas", f.lexical)] ∧
    accents .karmadharaya false = [] ∧ accents .tatpurusa true = [] := by decide

end Panini.Derivation.Evaluative
