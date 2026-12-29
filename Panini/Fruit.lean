import Panini.Table

/-!
# How the nominative of phala changes with number

Assume an ordinary neuter nominal stem in short a, a non-vocative first
case (2.3.46), and an isolated word. We take the stem, gender and case as
inputs to the analysis. There is no lexicon, accent or sentence analysis.
We follow the substitutions for this class, including 7.1.24 as an
exception to deletion by 7.1.23. We do not decide competing readings or
model exceptional stems (e.g. 7.1.25), Vedic variants or external sandhi.

The boundary to the left of the final a stays fixed. The core computation
assumes, in particular, that the inserted n stays dental. The whole-stem
interface conservatively skips stems with possible triggers of ṇatva
(8.4.1–2), even when intervening sounds might block the change. It expects
lower-case IAST with precomposed letters. Passing this check gives no
evidence about lexical class.

For number and the first triplet of case endings, see
https://learnsanskrit.org/static/pdf/vyakarana.pdf#page=101
https://sanskritdictionary.com/panini/4-1-2

Worked examples for the three substitutions and their subsequent steps
* https://ashtadhyayi.com/sutraani/7/1/24
* https://ashtadhyayi.com/sutraani/7/1/19
* https://ashtadhyayi.com/sutraani/7/1/20

Compare P. Scharf, *Levels in Pāṇini's Aṣṭādhyāyī*, on the plural of phala
https://sanskrit.uohyd.ac.in/Symposium/papers/scharf.pdf#page=5
and the paradigm and ṇatva examples at
https://learnsanskrit.org/guide/nominals/a-stems/
https://learnsanskrit.org/vyakarana/sounds/satva-and-natva/
-/

namespace Panini.Fruit

-- coverage: 1.1.42 | dual_plural_contrast | Only short śi triggers the special designation in the neuter first case.
-- coverage: 1.1.47 | plural_steps | The m-marked augment follows the last vowel of the short-a stem.
-- coverage: 1.3.8 | phale_trace | Recognize initial ś of the substitute affix śī in the combined marker step.
-- coverage: 1.3.9 | plural_steps | Realize śi as short i while retaining its grammatical identity.
-- coverage: 1.4.21 | number_iff | Counts of at least three select plural in the counting exercise.
-- coverage: 1.4.22 | number_iff | One and two select singular and dual for this count noun.
-- coverage: 4.1.2 | first_triplet | Select just the first three sup endings by number.
-- coverage: 6.1.87 | phale_trace | Replace a plus long ī with e in the neuter dual.
-- coverage: 6.1.107 | singular_steps | Retain the first a before am in the neuter singular.
-- coverage: 6.4.8 | plural_steps | Lengthen penultimate a after insertion of n before śi.
-- coverage: 7.1.19 | phale_trace | Replace first-case au by śī in the neuter dual.
-- coverage: 7.1.20 | plural_steps | Replace first-case jas by śi in the neuter plural.
-- coverage: 7.1.24 | singular_steps | Use am in place of su for an ordinary neuter short-a stem.
-- coverage: 7.1.72 | plural_steps | Insert dental n before designated śi after a neuter short-a stem.

inductive Number where
  | singular | dual | plural
  deriving DecidableEq, Repr

/-- 1.4.21–22 on positive counts. Zero is outside this exercise. -/
def number? : Nat → Option Number
  | 0 => none
  | 1 => some .singular
  | 2 => some .dual
  | _ + 3 => some .plural

theorem number_iff (k : Nat) :
    (number? k = some .singular ↔ k = 1) ∧
    (number? k = some .dual ↔ k = 2) ∧
    (number? k = some .plural ↔ 3 ≤ k) := by
  match k with
  | 0 | 1 | 2 => decide
  | n + 3 => simp [number?]

inductive Vowel where
  | a | longA | e
  deriving DecidableEq, Repr

inductive Ending where
  | pending (number : Number)
  | su | au | jas
  | am | longShi | shortShi
  | longI | shortI | strongI
  | m | absorbed
  deriving DecidableEq, Repr

/-- Only the mutable boundary. The nasal augment belongs to the stem.
The name `strongI` preserves the designation of śi after marker deletion. -/
structure State where
  vowel : Vowel := .a
  nasal : Bool := false
  ending : Ending
  deriving DecidableEq, Repr

def start (n : Number) : State := { ending := .pending n }

inductive Rule where
  | attach | replaceSu | replaceAu | replaceJas | eraseMarker
  | classify | insertNum | lengthen | guna | keepFirst
  deriving DecidableEq, Repr

def Rule.sutra : Rule → String
  | .attach      => "4.1.2"
  | .replaceSu   => "7.1.24"
  | .replaceAu   => "7.1.19"
  | .replaceJas  => "7.1.20"
  | .eraseMarker => "1.3.8, 1.3.9"
  | .classify    => "1.1.42"
  | .insertNum   => "7.1.72, 1.1.47"
  | .lengthen    => "6.4.8"
  | .guna        => "6.1.87"
  | .keepFirst   => "6.1.107"

/-- The first triplet of 4.1.2. These are grammatical labels. We abstract
from the internal marker analysis of the original endings and of num. -/
def nominative : Number → Ending
  | .singular => .su
  | .dual => .au
  | .plural => .jas

/-- Local steps in the worked analysis. Each substitution replaces the
whole affix (1.1.55). Śī and śi lose initial ś as affixes (1.1.56,
1.3.8–9). Only short śi receives the designation sarvanāmasthāna (1.1.42).
The vowel-final branch of 7.1.72 checks aC in the Śivasūtra table and
places the augment after the last vowel (1.1.47). Only then is the stem
n-final with a penultimate a for 6.4.8. In the other branches a single
sound replaces the adjacent vowels (6.1.84), a + ī giving e by guṇa
(1.1.2, 6.1.87) and a + am retaining the first a (6.1.107). -/
def step (s : State) : Option (Rule × State) :=
  if s.vowel != .a then none
  else if s.nasal then
    if s.ending == .strongI then some (.lengthen, { s with vowel := .longA })
    else none
  else match s.ending with
    | .pending n => some (.attach, { s with ending := nominative n })
    | .su => some (.replaceSu, { s with ending := .am })
    | .au => some (.replaceAu, { s with ending := .longShi })
    | .jas => some (.replaceJas, { s with ending := .shortShi })
    | .longShi => some (.eraseMarker, { s with ending := .longI })
    | .shortShi => some (.eraseMarker, { s with ending := .shortI })
    | .shortI => some (.classify, { s with ending := .strongI })
    | .strongI =>
      if (decode .a 4).contains .a then some (.insertNum, { s with nasal := true })
      else none
    | .longI => some (.guna, { s with vowel := .e, ending := .absorbed })
    | .am => some (.keepFirst, { s with ending := .m })
    | .m | .absorbed => none

abbrev Trace := List (Rule × State)

def run : Nat → State → Trace
  | 0, _ => []
  | fuel + 1, s =>
    match step s with
    | none => []
    | some (r, t) => (r, t) :: run fuel t

def trace (n : Number) : Trace := run 6 (start n)

/-- Check every rule and intermediate state, including that no step
remains at the end. Running out of fuel early fails this check. -/
def complete : State → Trace → Bool
  | s, [] => (step s).isNone
  | s, e :: es => step s == some e && complete e.2 es

theorem trace_complete (n : Number) : complete (start n) (trace n) = true := by
  cases n <;> decide

theorem complete_unique {s : State} {xs ys : Trace}
    (hx : complete s xs = true) (hy : complete s ys = true) : xs = ys := by
  induction xs generalizing s ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [complete, Bool.and_eq_true, beq_iff_eq] at hy
      simp [complete, hy.1] at hx
  | cons x xs ih =>
    simp only [complete, Bool.and_eq_true, beq_iff_eq] at hx
    cases ys with
    | nil => simp [complete, hx.1] at hy
    | cons y ys =>
      simp only [complete, Bool.and_eq_true, beq_iff_eq] at hy
      have h : x = y := Option.some.inj (hx.1.symm.trans hy.1)
      subst y
      rw [ih hx.2 hy.2]

theorem complete_iff (n : Number) (xs : Trace) :
    complete (start n) xs = true ↔ xs = trace n := by
  exact ⟨fun h => complete_unique h (trace_complete n), fun h => h ▸ trace_complete n⟩

theorem first_triplet (n : Number) :
    (trace n).head? = some (.attach, { ending := nominative n }) ∧
    (nominative n = .su ↔ n = .singular) ∧
    (nominative n = .au ↔ n = .dual) ∧
    (nominative n = .jas ↔ n = .plural) := by
  cases n <;> decide

theorem singular_steps :
    trace .singular = [(.attach, { ending := .su }),
      (.replaceSu, { ending := .am }), (.keepFirst, { ending := .m })] := by decide

theorem plural_steps :
    trace .plural = [(.attach, { ending := .jas }),
      (.replaceJas, { ending := .shortShi }), (.eraseMarker, { ending := .shortI }),
      (.classify, { ending := .strongI }), (.insertNum, { nasal := true, ending := .strongI }),
      (.lengthen, { vowel := .longA, nasal := true, ending := .strongI })] := by decide

theorem dual_plural_contrast (n : Number) :
    (.guna ∈ (trace n).map Prod.fst ↔ n = .dual) ∧
    (.classify ∈ (trace n).map Prod.fst ↔ n = .plural) ∧
    (.insertNum ∈ (trace n).map Prod.fst ↔ n = .plural) ∧
    (.lengthen ∈ (trace n).map Prod.fst ↔ n = .plural) := by
  cases n <;> decide

def Ending.text : Ending → String
  | .pending _ | .absorbed => ""
  | .su => "su"
  | .au => "au"
  | .jas => "jas"
  | .am => "am"
  | .longShi => "śī"
  | .shortShi => "śi"
  | .longI => "ī"
  | .shortI | .strongI => "i"
  | .m => "m"

def State.stemTail (s : State) : String :=
  let v := match s.vowel with | .a => "a" | .longA => "ā" | .e => "e"
  if s.nasal then v ++ "n" else v

def State.tail (s : State) : String := s.stemTail ++ s.ending.text

/-- `base` omits the final a. The surface form uses the last state
of the very same trace that the user can inspect. -/
def form (base : String) (n : Number) : String :=
  let s := ((trace n).getLast?.map Prod.snd).getD (start n)
  base ++ s.tail

def explain (base : String) (n : Number) : List (String × String) :=
  (trace n).map fun (r, s) =>
    let sep := if (step s).isNone then "" else " + "
    let note := if r == .classify then " (sarvanāmasthāna)" else ""
    (r.sutra, base ++ (s.stemTail ++ sep ++ s.ending.text ++ note))

theorem endings (base : String) :
    form base .singular = base ++ "am" ∧ form base .dual = base ++ "e" ∧
    form base .plural = base ++ "āni" := by
  exact ⟨rfl, rfl, rfl⟩

/-- Even without the base, the final letter distinguishes number within
this fragment. This reads a generated word, independently of its trace. -/
def readNumber? (word : String) : Option Number :=
  match word.data.getLast? with
  | some 'm' => some .singular
  | some 'e' => some .dual
  | some 'i' => some .plural
  | _ => none

theorem readNumber_form (base : String) (n : Number) :
    readNumber? (form base n) = some n := by
  unfold readNumber? form
  simp only [String.data_append, List.getLast?_append]
  cases n <;> rfl

theorem form_eq_iff (b c : String) (m n : Number) :
    form b m = form c n ↔ b = c ∧ m = n := by
  constructor
  · intro h
    have hn := congrArg readNumber? h
    rw [readNumber_form, readNumber_form] at hn
    have e := Option.some.inj hn
    subst n
    have hdata := congrArg String.data h
    simp only [form, String.data_append] at hdata
    have hl := congrArg List.length hdata
    simp only [List.length_append] at hl
    exact ⟨congrArg String.mk (List.append_inj_left hdata (Nat.add_right_cancel hl)), rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- This input guard conservatively excludes possible triggers of ṇatva. -/
def base? (stem : String) : Option String :=
  match stem.data.reverse with
  | 'a' :: rest =>
    if rest.isEmpty || rest.any (fun c => ['r', 'ṣ', 'ṛ', 'ṝ'].contains c) then none
    else some ⟨rest.reverse⟩
  | _ => none

def derive? (stem : String) (count : Nat) : Option String := do
  return form (← base? stem) (← number? count)

/-- Inspect the choice of number followed by the morphological derivation.
For example, run `#eval Panini.Fruit.explain? "phala" 2`. -/
def explain? (stem : String) (count : Nat) : Option (List (String × String)) := do
  let base ← base? stem
  let n ← number? count
  let choice := match n with
    | .singular => ("1.4.22", "singular")
    | .dual => ("1.4.22", "dual")
    | .plural => ("1.4.21", "plural")
  return choice :: explain base n

theorem explanation_matches (stem : String) (count : Nat) :
    ((explain? stem count).bind List.getLast?).map Prod.snd = derive? stem count := by
  unfold explain? derive?
  cases base? stem with
  | none => rfl
  | some base =>
    cases number? count with
    | none => rfl
    | some n => cases n <;> rfl

theorem derive_iff {stem base : String} (h : base? stem = some base) (k : Nat) (n : Number) :
    derive? stem k = some (form base n) ↔ number? k = some n := by
  cases hk : number? k <;> simp [derive?, h, hk, form_eq_iff]

theorem phala :
    derive? "phala" 1 = some "phalam" ∧
    derive? "phala" 2 = some "phale" ∧
    derive? "phala" 3 = some "phalāni" := by decide

theorem phale_iff (k : Nat) : derive? "phala" k = some "phale" ↔ k = 2 := by
  change derive? "phala" k = some (form "phal" .dual) ↔ k = 2
  rw [derive_iff (base := "phal") (by decide)]
  exact (number_iff k).2.1

theorem phale_trace :
    explain "phal" .dual =
      [("4.1.2", "phala + au"), ("7.1.19", "phala + śī"),
       ("1.3.8, 1.3.9", "phala + ī"), ("6.1.87", "phale")] := by decide

theorem controls :
    derive? "vana" 1 = some "vanam" ∧ derive? "vana" 2 = some "vane" ∧
    derive? "vana" 8 = some "vanāni" ∧ derive? "phala" 0 = none ∧
    derive? "vāri" 1 = none ∧ derive? "patra" 3 = none := by decide

end Panini.Fruit
