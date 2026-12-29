import Panini.Batch.B197
import Panini.Fruit

/-!
# The inserted n in ordinary neuter short-a nominatives

The caller supplies a single noncompound stem of Fruit's ordinary class,
already correct internally. Exclude exceptional stems, competing rules,
accent and external sandhi. We change only the inserted nonfinal n before
i. No lexical analysis or internal repair of the supplied stem is attempted.
The checked entry point accepts a limited lower-case, precomposed IAST
alphabet. The string tests alone cannot establish grammatical eligibility.

We follow B197's same-pada reading and its Kāśikā extensions to vocalic
ṛ and ṝ, audible anusvāra and mixtures of transparent sounds. See
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.4.1.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
and https://www.learnsanskrit.org/vyakarana/sounds/satva-and-natva/ .
-/

namespace Panini.Integration.Retroflex

open Batch

def alphabet : List Char := "aāiīuūṛṝḷeokgṅcjñṭḍṇtdnpbmyrlvśṣshṃ".toList

def iast (c : Char) : Bool := alphabet.contains c

def supported (base : String) : Bool := base.data.all iast

/-- Encode only the distinctions needed by B197's scan. In ai and au
both letters pass through. In an aspirated stop the appended h is also
transparent, leaving the effect of the stop unchanged. Other opaque
consonants can stay in IAST. Unlicensed SLP1 trigger spellings are masked. -/
def project (c : Char) : Char :=
  match c with
  | 'ṣ' => 'z' | 'ṛ' => 'f' | 'ṝ' => 'F'
  | 'ā' => 'A' | 'ī' => 'I' | 'ū' => 'U' | 'ḷ' => 'x'
  | 'ṅ' => 'N' | 'ṃ' => 'M' | 'ṇ' => 'R'
  | 'z' | 'f' | 'F' => '?'
  | other => other

def trigger (c : Char) : Bool := ['r', 'ṣ', 'ṛ', 'ṝ'].contains c

def clear (c : Char) : Bool := B197.transparent false (project c)

/-- Independently enumerate the transparent IAST letters. In particular
ṇ and n are both opaque, and an h after any stop passes the scan on. -/
theorem clear_table : ∀ c ∈ alphabet,
    clear c = "aāiīuūṛṝḷeohyvrkgṅpbmṃ".toList.contains c := by decide

theorem trigger_project (c : Char) : B197.trigger (project c) = trigger c := by
  unfold project
  split <;> try decide
  change (['r', 'z', 'f', 'F'] : List Char).contains c = _
  rw [Bool.eq_iff_iff]
  simp [trigger]
  constructor <;> rintro (h | h | h | h) <;> first | exact .inl h | contradiction

/-- The public stem parser keeps Fruit's nonempty base and final short a.
It checks the alphabet instead of vetoing every potential trigger. -/
def base? (stem : String) : Option String :=
  match stem.data.reverse with
  | 'a' :: rest =>
    if rest.isEmpty || !rest.all iast then none else some ⟨rest.reverse⟩
  | _ => none

/-- Apply the scan to the complete left context, including the actual
vowel of the completed Fruit state. -/
def nasalAfter (left : String) : Char := B197.inPada (left.data.map project)

private def finish (base : String) (s : Fruit.State) : String :=
  if s.nasal then
    let left := base ++ {s with nasal := false}.stemTail
    left ++ (if nasalAfter left = 'R' then "ṇ" else "n") ++ s.ending.text
  else base ++ s.tail

/-- Like Fruit.form, the lower-level function expects a base without
the final a and uses the last state of the derivation for that number. -/
def surface (base : String) (n : Fruit.Number) : String :=
  finish base (((Fruit.trace n).getLast?.map Prod.snd).getD (Fruit.start n))

def derive? (stem : String) (count : Nat) : Option String := do
  return surface (← base? stem) (← Fruit.number? count)

theorem unchanged (base : String) :
    surface base .singular = Fruit.form base .singular ∧
    surface base .dual = Fruit.form base .dual := ⟨rfl, rfl⟩

theorem across_long_a (base : String) :
    nasalAfter (base ++ "ā") = nasalAfter base := by
  have ha : "ā".data = ['ā'] := rfl
  have ht : B197.trigger (project 'ā') = false := by decide
  have hc : B197.transparent false (project 'ā') = true := by decide
  simp [nasalAfter, String.data_append, ha, B197.inPada, B197.scan, ht, hc]

-- connects: Panini.Fruit | Panini.Batch.B197 | plural | The completed plural trace yields a nasal chosen by B197 across the lengthened vowel.
theorem plural (base : String) : surface base .plural =
    if nasalAfter base = 'R' then base ++ "āṇi" else Fruit.form base .plural := by
  change (base ++ "ā" ++ (if nasalAfter (base ++ "ā") = 'R' then "ṇ" else "n") ++ "i") = _
  rw [across_long_a, (Fruit.endings base).2.2]
  split <;> rw [String.append_assoc, String.append_assoc] <;> rfl

/-- Witness in reading order. The gap ends just before the lengthened ā. -/
def Live (base : String) : Prop :=
  ∃ pre c gap, base.data = pre ++ c :: gap ∧ trigger c = true ∧ gap.all clear = true

theorem live_iff (base : String) : nasalAfter base = 'R' ↔ Live base := by
  have select (b : Bool) : (if b then 'R' else 'n') = 'R' ↔ b = true := by
    cases b <;> decide
  unfold nasalAfter B197.inPada
  rw [select, ← List.map_reverse, B197.scan_iff]
  constructor
  · rintro ⟨gap, c, pre, he, hg, ht⟩
    obtain ⟨gs, tail, hx, rfl, hm⟩ := List.map_eq_append_iff.mp he
    obtain ⟨x, rest, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hm
    rw [trigger_project] at ht
    rw [List.all_map] at hg
    refine ⟨rest.reverse, x, gs.reverse, ?_, ht, ?_⟩
    · simpa using congrArg List.reverse hx
    · rw [List.all_reverse]; exact hg
  · rintro ⟨pre, c, gap, he, ht, hg⟩
    refine ⟨gap.reverse.map project, project c, pre.reverse.map project, ?_, ?_, ?_⟩
    · simp [he]
    · rw [List.all_map, List.all_reverse]; exact hg
    · exact (trigger_project c).trans ht

private theorem distinct (base : String) : base ++ "āṇi" ≠ Fruit.form base .plural := by
  rw [(Fruit.endings base).2.2]
  intro he
  have hd := congrArg String.data he
  rw [String.data_append, String.data_append] at hd
  exact (by decide : "āṇi".data ≠ "āni".data) (List.append_inj_right hd rfl)

-- coverage: 8.4.1 | change_iff | A live same-pada trigger is necessary for retroflexion of Fruit's inserted n.
-- coverage: 8.4.2 | change_iff | Any transparent gap, including the final lengthened ā, permits the change at this site.
-- connects: Panini.Fruit | Panini.Batch.B197 | change_iff | The trace-based result differs exactly in the plural with a reachable trigger.
theorem change_iff (base : String) (n : Fruit.Number) :
    surface base n ≠ Fruit.form base n ↔ n = .plural ∧ Live base := by
  cases n with
  | singular => simp [(unchanged base).1]
  | dual => simp [(unchanged base).2]
  | plural =>
    rw [plural, ← live_iff]
    split <;> simp_all [distinct base]

theorem no_trigger (base : String) (h : base.data.any trigger = false) (n : Fruit.Number) :
    surface base n = Fruit.form base n := by
  apply Decidable.byContradiction
  intro hn
  obtain ⟨pre, c, gap, he, ht, _⟩ := ((change_iff base n).mp hn).2
  simp [he, List.any_append, ht] at h

/-- An opaque non-trigger blocks the entire earlier context. A later
trigger may still act, so keep the right fragment in the conclusion. -/
theorem reset (pre post : List Char) (c : Char) (ht : trigger c = false)
    (ho : clear c = false) :
    nasalAfter ⟨pre ++ c :: post⟩ = nasalAfter ⟨post⟩ := by
  change B197.inPada ((pre ++ c :: post).map project) = B197.inPada (post.map project)
  rw [List.map_append, List.map_cons]
  exact B197.resetAt _ _ _ ((trigger_project c).trans ht) ho

theorem blocked (pre post : List Char) (c : Char) (ht : trigger c = false)
    (ho : clear c = false) (hp : post.any trigger = false) :
    surface ⟨pre ++ c :: post⟩ .plural = Fruit.form ⟨pre ++ c :: post⟩ .plural := by
  have h : nasalAfter ⟨post⟩ ≠ 'R' := by
    intro he
    exact ((change_iff ⟨post⟩ .plural).mpr ⟨rfl, (live_iff _).mp he⟩)
      (no_trigger ⟨post⟩ hp .plural)
  rw [plural, reset pre post c ht ho, if_neg h]

theorem read_number (base : String) (n : Fruit.Number) :
    Fruit.readNumber? (surface base n) = some n := by
  cases n with
  | singular => rw [(unchanged base).1, Fruit.readNumber_form]
  | dual => rw [(unchanged base).2, Fruit.readNumber_form]
  | plural =>
    rw [plural]
    split
    · unfold Fruit.readNumber?
      rw [String.data_append, List.getLast?_append]
      rfl
    · exact Fruit.readNumber_form _ _

theorem accepted_iff {stem base : String} :
    base? stem = some base ↔
      stem.data = base.data ++ ['a'] ∧ base.data ≠ [] ∧ supported base = true := by
  constructor
  · intro h
    unfold base? at h
    split at h
    · rename_i rest hr
      split at h
      · contradiction
      · rename_i ok
        cases h
        simp at ok
        refine ⟨?_, ?_, ?_⟩
        · simpa using congrArg List.reverse hr
        · simpa using ok.1
        · simpa [supported] using ok.2
    · contradiction
  · rintro ⟨he, hn, hs⟩
    unfold supported at hs
    simp [base?, he, hn, hs]

/-- Fruit's guard is sufficient for a dental nasal irrespective of the
alphabet. The alphabet check is needed only to use the new parser. -/
theorem fruit_guard {stem base : String} (h : Fruit.base? stem = some base) :
    base.data.any trigger = false ∧ (supported base = true → base? stem = some base) := by
  unfold Fruit.base? at h
  split at h
  · rename_i rest hr
    split at h
    · contradiction
    · rename_i ok
      cases h
      simp at ok
      constructor
      · simpa [trigger] using ok.2
      · intro hs
        refine accepted_iff.mpr ⟨?_, ?_, hs⟩
        · simpa using congrArg List.reverse hr
        · simpa using ok.1
  · contradiction

-- connects: Panini.Fruit | Panini.Batch.B197 | agreement | Every supported stem admitted by Fruit yields the same result for every count, including zero.
theorem agreement {stem base : String} (h : Fruit.base? stem = some base)
    (hs : supported base = true) (count : Nat) :
    derive? stem count = Fruit.derive? stem count := by
  obtain ⟨ht, hb⟩ := fruit_guard h
  cases hc : Fruit.number? count <;> simp [derive?, Fruit.derive?, h, hb hs, hc, no_trigger base ht]

/-- Distinguish the parser's domain extension from the phonological change
in change_iff. Even a blocked trigger made Fruit decline all three numbers. -/
theorem extension_iff {stem base : String} (h : base? stem = some base) (count : Nat) :
    derive? stem count ≠ Fruit.derive? stem count ↔
      0 < count ∧ base.data.any trigger = true := by
  obtain ⟨he, hn, hs⟩ := accepted_iff.mp h
  have hf : Fruit.base? stem = if base.data.any trigger then none else some base := by
    simp [Fruit.base?, he, hn, trigger]
  cases ht : base.data.any trigger with
  | false =>
    simp [ht] at hf
    simp [agreement hf hs count]
  | true =>
    simp [ht] at hf
    cases count with
    | zero => simp [derive?, Fruit.derive?, h, hf, Fruit.number?]
    | succ k =>
      have hnum : ∃ n, Fruit.number? (k + 1) = some n := by
        match k with
        | 0 => exact ⟨.singular, rfl⟩
        | 1 => exact ⟨.dual, rfl⟩
        | _ + 2 => exact ⟨.plural, rfl⟩
      obtain ⟨n, hn⟩ := hnum
      simp [derive?, Fruit.derive?, h, hf, hn]

/-- The count and the phonological context are both necessary. -/
theorem retroflex_plural_iff {stem base : String} (h : base? stem = some base) (count : Nat) :
    derive? stem count = some (base ++ "āṇi") ↔ 3 ≤ count ∧ Live base := by
  rw [← (Fruit.number_iff count).2.2]
  cases hn : Fruit.number? count with
  | none => simp [derive?, h, hn]
  | some n =>
    simp [derive?, h, hn]
    constructor
    · intro he
      have hr : Fruit.readNumber? (base ++ "āṇi") = some .plural := by
        unfold Fruit.readNumber?
        rw [String.data_append, List.getLast?_append]
        rfl
      have hnum := (read_number base n).symm.trans ((congrArg Fruit.readNumber? he).trans hr)
      refine ⟨Option.some.inj hnum, ?_⟩
      have eq := Option.some.inj hnum
      subst n
      exact ((change_iff base .plural).mp (by rw [he]; exact distinct base)).2
    · rintro ⟨rfl, hl⟩
      rw [plural, if_pos ((live_iff base).mpr hl)]

/-- These are tests under the stipulated ordinary-neuter analysis. The
two words containing r split on the intervening ṇ of kāraṇa. -/
theorem boundary_examples :
    derive? "vana" 3 = some "vanāni" ∧
    derive? "phala" 8 = some "phalāni" ∧
    derive? "patra" 1 = some "patram" ∧ derive? "patra" 2 = some "patre" ∧
    Fruit.derive? "patra" 3 = none ∧ derive? "patra" 3 = some "patrāṇi" ∧
    Fruit.derive? "kāraṇa" 3 = none ∧ derive? "kāraṇa" 3 = some "kāraṇāni" := by decide

theorem excluded_examples :
    derive? "patra" 0 = none ∧ derive? "a" 3 = none ∧ derive? "vāri" 3 = none ∧
    derive? "r vana" 3 = none ∧ derive? "patRa" 3 = none := by decide

/-- Fragments only. Compare kh with th, and a blocked signal with a
fresh trigger after the blocker. -/
theorem context_examples :
    nasalAfter "ṣā" = 'R' ∧ nasalAfter "ṛṃhā" = 'R' ∧ nasalAfter "ṝkhā" = 'R' ∧
    nasalAfter "ṝthā" = 'n' ∧ nasalAfter "raṇā" = 'n' ∧ nasalAfter "raṇarā" = 'R' := by decide

end Panini.Integration.Retroflex
