import Panini.Pragrhya
import Panini.Fruit
import Panini.Batch.B126
import Panini.Batch.B127
import Panini.Batch.B128
import Panini.Batch.B129

/-!
# From a designation to a vowel junction

We model one external contact in continuous speech. Only operations
conditioned by the following vowel are tested. Compare the Kāśikā on
6.1.125, including the restriction on optional shortening under 6.1.127
and the examples agnī iti, vāyū iti and māle iti.
https://avg-sanskrit.org/sutras/6-1-125.html

The two domains are deliberately distinguished. B129 has no e quality.
Its short right vowels and the corresponding short or long oral left
vowels are handled by `paths`. Final e is treated separately below.
Both interfaces assume the ordinary register, separate words, no pluta
and no intervening operation. No lexical or semantic tags are inferred
from arbitrary input spellings.
-/

namespace Panini.Integration.Protection

open Panini.Pragrhya Panini.Batch
open B129 (Quality Duration)

/-- An ordinary i-initial word is distinct from the supplied non-Vedic iti. -/
def context : B129.Following → Following
  | .ordinary _ => .other
  | .upasthita => .nonVedicIti

def simple : Phone → Option (Quality × Duration)
  | .listed .a => some (.a, .short)
  | .listed .i => some (.i, .short)
  | .listed .u => some (.u, .short)
  | .listed .«ṛ» => some (.vocalicR, .short)
  | .longA => some (.a, .long)
  | .longI => some (.i, .long)
  | .longU => some (.u, .long)
  | .longR => some (.vocalicR, .long)
  | _ => none

/-- Each result is just the two-sound junction or its replacement.
The source reading carries the initial material and the nasalization
feature which B129's plain character alphabet cannot express. -/
def candidates (r : Reading) (n : B129.Following) : List B129.Form :=
  match simple r.last with
  | none => []
  | some (q, d) => B129.boundary q d r.pragrhya n

/-- Empty means unsupported. Keep provenance even when two routes
produce identical oral characters. -/
def paths (w : Form) (n : B129.Following) : List (Reading × B129.Form) :=
  (readings w (context n)).flatMap fun r => (candidates r n).map (r, ·)

theorem path_iff {w : Form} {n : B129.Following} {r : Reading} {xs : B129.Form} :
    (r, xs) ∈ paths w n ↔ r ∈ readings w (context n) ∧ xs ∈ candidates r n := by
  simp [paths, List.mem_flatMap]

-- coverage: 6.1.125 | protected_only | A designated supported reading retains both vowels and the left duration on every output path for that reading.
-- connects: Panini.Pragrhya | Panini.Batch.B129 | protected_only | Feed the classifier's actual designation and vowel into the protected branch.
theorem protected_only {w : Form} {n : B129.Following} {r : Reading}
    {q : Quality} {d : Duration} {xs : B129.Form}
    (hr : r ∈ readings w (context n)) (hs : simple r.last = some (q, d))
    (hp : r.pragrhya = true) :
    (r, xs) ∈ paths w n ↔ xs = B129.citation q d ++ [n.onset.short] := by
  rw [path_iff]
  simp [hr, candidates, hs, hp, (B129.protected_kept q n.onset d n).1]

private theorem not_pluta {x : Phone} {q : Quality} {d : Duration}
    (h : simple x = some (q, d)) : d ≠ .pluta := by
  cases x with
  | listed sound => cases sound <;> simp [simple] at h <;> simp [h.2.symm]
  | _ => simp [simple] at h <;> simp [h.2.symm]

-- connects: Panini.Pragrhya | Panini.Batch.B129 | joined_iff | A regular joining alternative occurs exactly for an unmarked licensed reading.
theorem joined_iff {w : Form} {n : B129.Following} {r : Reading}
    {q : Quality} {d : Duration} (hs : simple r.last = some (q, d)) :
    (r, B129.joined q n.onset) ∈ paths w n ↔
      r ∈ readings w (context n) ∧ r.pragrhya = false := by
  rw [path_iff]
  apply and_congr_right
  intro _
  have hd := not_pluta hs
  cases hp : r.pragrhya with
  | false =>
    simp only [candidates, hs, hp, B129.boundary, hd, Bool.false_eq_true, if_false]
    split <;> simp
  | true =>
    simp only [candidates, hs, hp, (B129.protected_kept q n.onset d n).1, List.mem_singleton]
    cases n.onset <;> cases q <;> cases d <;> decide

private theorem sole_reading {w : Form} {n : B129.Following} (r : Reading)
    (h : readings w (context n) = [r]) :
    (paths w n).map Prod.snd = candidates r n := by
  simp [paths, h, Function.comp_def]

private theorem ordinary_long_changes (q : Quality) (n : B129.Following) :
    [q.long, n.onset.short] ∉ B129.boundary q .long false n := by
  simp only [B129.boundary, Bool.false_eq_true, if_false, reduceCtorEq]
  cases n.onset <;> cases q <;> decide

-- coverage: 1.1.11 | dual_high | Dual ī and ū retain their full vowel and exclude joining and optional shortening in all B129 contexts.
-- connects: Panini.Pragrhya | Panini.Batch.B129 | dual_high | Contrast the dual's single preserved junction with the homophonous unmarked vowel's ordinary alternatives.
theorem dual_high (pre : List Phone) (n : B129.Following) (x : Phone)
    (h : x = .longI ∨ x = .longU) :
    let q : Quality := if x = .longI then .i else .u
    (paths (.word pre x {ending := .nominalDual}) n).map Prod.snd =
      [[q.long, n.onset.short]] ∧
    (paths (.word pre x {}) n).map Prod.snd = B129.boundary q .long false n ∧
    [q.long, n.onset.short] ∉ B129.boundary q .long false n := by
  rcases h with rfl | rfl <;> dsimp only <;> refine ⟨rfl, ?_, ordinary_long_changes _ _⟩
  · exact sole_reading ⟨pre, .longI, false, false⟩ rfl
  · exact sole_reading ⟨pre, .longU, false, false⟩ rfl

-- coverage: 1.1.17 | un_paths | Non-Vedic iti permits ordinary joining from plain u beside protected u, unlike an arbitrary i onset.
-- coverage: 1.1.18 | un_paths | A third designation path has nasal long ū and retains following i.
-- connects: Panini.Pragrhya | Panini.Batch.B129 | un_paths | Preserve the unmarked hiatus route separately from the two protected readings.
theorem un_paths :
    paths .un .upasthita =
      [(⟨[], .listed .u, false, false⟩, ['v','i']),
       (⟨[], .listed .u, false, false⟩, ['u','i']),
       (⟨[], .listed .u, false, true⟩, ['u','i']),
       (⟨[], .longU, true, true⟩, ['ū','i'])] ∧
    paths .un (.ordinary .i) = [(⟨[], .listed .u, false, true⟩, ['u','i'])] := by decide

/-! ## Final e

For an ordinary word-final e in this register, short a is absorbed under
6.1.109. Elsewhere we show the 6.1.78 stage, before optional y-deletion.
The SLP1 function of B128 sees only e and a, shared with IAST. The B126
replacement is rendered only over the two phones in the expansion ay.
https://avg-sanskrit.org/sutras/6-1-109.html
https://avg-sanskrit.org/sutras/6-1-78.html
-/

private def ayChar : B126.Phone → Option Char
  | .p .a => some 'a'
  | .p .y => some 'y'
  | _ => none

def unprotectedE (v : B127.V) : Option String :=
  if v = .a then some (String.mk (B128.engStep [] .e .word .ordinary .low ['a']))
  else do
    let ay ← (B126.beforeVowel (.p .e)).mapM ayChar
    return String.mk ay ++ v.text

/-- The output includes the two contact sounds or their replacement,
leaving the prefix and the material after the right vowel to the caller.
The same operation handles tagged dual and ordinary nominal e. -/
def eJunction (pre : List Phone) (a : Analysis) (v : B127.V) : List String :=
  (readings (.word pre (.listed .e) a) .other).filterMap fun r =>
    if r.pragrhya then some ("e" ++ v.text) else unprotectedE v

-- coverage: 6.1.109 | e_contrast | Ordinary final e absorbs short a where the dual e retains both.
-- coverage: 6.1.78 | e_contrast | Before twelve other onsets ordinary e gives ay at this stage and dual e is preserved.
-- connects: Panini.Pragrhya | Panini.Batch.B126 | e_contrast | A dual e excludes the ordinary ay expansion before non-a vowel onsets.
-- connects: Panini.Pragrhya | Panini.Batch.B128 | e_contrast | An unmarked e undergoes pūrvarūpa before a while its dual counterpart remains in hiatus.
theorem e_contrast (pre : List Phone) (v : B127.V) :
    eJunction pre {ending := .nominalDual} v = ["e" ++ v.text] ∧
    eJunction pre {} v = [if v = .a then "e" else "ay" ++ v.text] ∧
    eJunction pre {ending := .nominalDual} v ≠ eJunction pre {} v := by
  have dual : eJunction pre {ending := .nominalDual} v = ["e" ++ v.text] := by rfl
  have plain : eJunction pre {} v = [if v = .a then "e" else "ay" ++ v.text] := by
    cases v <;> rfl
  exact ⟨dual, plain, by rw [dual, plain]; cases v <;> decide⟩

-- coverage: 6.1.87 | guna_dual | The internal a plus ī junction produces the same e as Fruit's neuter dual trace.
-- connects: Panini.Fruit | Panini.Batch.B127 | guna_dual | Compare internal guṇa at the productive dual boundary with the actual generated nominal.
theorem guna_dual (base : String) :
    B127.realize base (.internal .short) (.plain .ii) "" = [Fruit.form base .dual] := by
  rw [(Fruit.endings base).2.1]
  change [String.join [base, "e", ""]] = [base ++ "e"]
  simp [String.join]

/-- Use only the ending projection. The prefix can be omitted here
by e_contrast, since the analysis has no adas provenance. The final
letter is checked on the generated word and number comes from Fruit.
Return none for other endings, with no implication about their sandhi. -/
def afterFruit? (base : String) (n : Fruit.Number) (v : B127.V) (tail : String) :
    Option String := do
  let word := Fruit.form base n
  if word.data.getLast? != some 'e' then none
  else
    let a : Analysis := {ending := if n = .dual then .nominalDual else .other}
    let mid ← (eJunction [] a v).head?
    return base ++ mid ++ tail

/-- Example: `fruit? "phala" 2 .a "tra"` returns the unspaced IAST
`phaleatra`. The caller supplies the initial vowel and remaining text
separately to distinguish short a from the digraphs ai and au. -/
def fruit? (stem : String) (count : Nat) (v : B127.V) (tail : String) : Option String := do
  afterFruit? (← Fruit.base? stem) (← Fruit.number? count) v tail

-- connects: Panini.Fruit | Panini.Pragrhya | afterFruit_eq | Only the actual e ending is handled and its projected dual analysis is independent of prefix.
theorem afterFruit_eq (base : String) (n : Fruit.Number) (v : B127.V) (tail : String) :
    afterFruit? base n v tail =
      if n = .dual then some (Fruit.form base n ++ v.text ++ tail) else none := by
  have ends := Fruit.endings base
  cases n <;>
    simp [afterFruit?, ends.1, ends.2.1, ends.2.2, String.data_append,
      List.getLast?_append, (e_contrast [] v).1, String.append_assoc]

-- coverage: 1.1.11 | fruit_iff | For stems accepted in Fruit, exactly count two supplies the protected nominative e handled by this API.
-- coverage: 6.1.125 | fruit_iff | The derived dual preserves its terminal e and all thirteen B127 vowel onsets without changing the tail.
-- connects: Panini.Fruit | Panini.Batch.B127 | fruit_iff | The dual generated by Fruit is unchanged in contact with every B127 vowel.
theorem fruit_iff {stem out : String} {count : Nat} {v : B127.V} {tail : String} :
    fruit? stem count v tail = some out ↔
      count = 2 ∧ ∃ word, Fruit.derive? stem count = some word ∧
        out = word ++ v.text ++ tail := by
  rw [← (Fruit.number_iff count).2.1]
  cases hb : Fruit.base? stem with
  | none => simp [fruit?, Fruit.derive?, hb]
  | some b =>
    cases hn : Fruit.number? count with
    | none => simp [fruit?, Fruit.derive?, hb, hn]
    | some n =>
      cases n <;> simp [fruit?, Fruit.derive?, hb, hn, afterFruit_eq, eq_comm]

theorem fruit_examples :
    fruit? "phala" 2 .a "tra" = some "phaleatra" ∧
    fruit? "phala" 2 .i "ti" = some "phaleiti" ∧
    fruit? "vana" 2 .ai "va" = some "vaneaiva" ∧
    fruit? "phala" 1 .i "ti" = none ∧ fruit? "phala" 3 .i "ti" = none ∧
    fruit? "vāri" 2 .i "ti" = none ∧ fruit? "phala" 0 .a "tra" = none := by decide

end Panini.Integration.Protection
