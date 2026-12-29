import Panini.Batch.B133
import Panini.Batch.B134
import Panini.Batch.B136
import Panini.Batch.B139
import Panini.Batch.B142
import Panini.Grammar.Scheduler

/-!
# Bahuvrīhis ending in mukha

The Kāśikā on 6.2.169 gives three readings of prakṣālita-mukha. If the
final accent on mukha is declined, the prefixed niṣṭhā can receive final
accent under 6.2.110, or keep its gati accent. In contrast, the Kāśikā
on 6.2.168 explicitly gives the earlier prohibition priority over the
comparison option for go, muṣṭi and vatsa. We test this priority against
simple catalog order. The strengths below encode only that local reading.

Kāśikāvṛtti ad the following rules, using the numbers inside the commentary
where the page header differs
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.110.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.167.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.168.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.169.htm

Assume a licensed bahuvrīhi with exactly one udātta in its independently
accented first member, before boundary changes. Inputs use IAST, with ai
and au representing single nuclei. Positions count vowels from one.
The supplied morphology, comparison reading and body-part sense are
external analyses. Other special provisions, compound-final suffixes,
proper names, svarita and forms without a first-member udātta are outside
this slice. The formulas apply to records as data. Grammatical readings
require coherent records, e.g. go is not a prefixed participle.
-/

namespace Panini.Derivation.FinalAccent

open Batch Grammar.Scheduler

inductive Form where
  | ordinary | indeclinable | direction
  | kta (up : Option B136.Gati)
  | ktavatu (up : Option B136.Gati)
  deriving DecidableEq, Repr

def Form.kind : Form → B142.LeftKind
  | .ordinary => .ordinary
  | .indeclinable => .indeclinable
  | .direction => .direction
  | .kta _ | .ktavatu _ => .nistha

def Form.suffix : Form → B139.Affix
  | .kta _ => .kta
  | .ktavatu _ => .ktavatu
  | _ => .other

def Form.preverb : Form → Option String
  | .kta p | .ktavatu p => p.map B136.Gati.stem
  | _ => none

structure Input where
  left : String
  old : Nat
  form : Form := .ordinary
  body : Bool := true
  comparison : Bool := false
  deriving Repr

def Input.width (c : Input) := B134.width c.left
def Input.valid (c : Input) : Bool := decide (0 < c.old ∧ c.old ≤ c.width)
def Input.blocked (c : Input) :=
  c.form.kind == .indeclinable || c.form.kind == .direction || B142.exclusions.contains c.left
def Input.variableEnd (c : Input) := c.form.kind == .nistha || c.comparison
def Input.finalOn (c : Input) := c.body && !c.blocked

/-! The `prior` branch requests all licensed earlier readings. -/

def proposals (body blocked variableEnd : Bool) : List (Candidate B142.Accent) :=
  if body then
    [⟨⟨6,2,167⟩, by decide, 1, .peak 2, none⟩] ++
    (if blocked then [⟨⟨6,2,168⟩, by decide, 3, .prior, none⟩] else []) ++
    (if variableEnd then [⟨⟨6,2,169⟩, by decide, 2, .peak 2, some .prior⟩] else [])
  else [⟨⟨6,2,1⟩, by decide, 0, .prior, none⟩]

def choose (c : Input) (p : Policy) :=
  resolve p (proposals c.body c.blocked c.variableEnd)

private theorem resolved (a b v : Bool) :
    resolve .strength (proposals a b v) =
      if a && !b then if v then [.peak 2, .prior] else [.peak 2] else [.prior] := by
  cases a <;> cases b <;> cases v <;> decide

-- coverage: 6.2.167 | agrees | Anatomical mukha takes its second vowel under the basic rule with no exception or option
-- coverage: 6.2.168 | agrees | The lexical, directional and indeclinable exclusions preempt even the optional branch
-- coverage: 6.2.169 | agrees | Niṣṭhā or comparison permits both final accent and recourse to the earlier rules outside exclusions
-- connects: Panini.Grammar.Scheduler | Panini.Batch.B142 | agrees | Scored proposals reproduce the independent mukha decision for every lexical and semantic analysis
theorem agrees (c : Input) :
    choose c .strength = B142.mukha c.left c.form.kind c.body c.comparison := by
  change resolve _ _ = B142.grant 2 c.finalOn c.variableEnd
  rw [resolved]
  change (if c.finalOn then _ else _) = _
  cases c.finalOn <;> cases c.variableEnd <;> decide

-- coverage: 6.2.168 | order_failure | A later-rule-only resolver disagrees precisely on an anatomical blocked optional case
theorem order_failure (c : Input) :
    choose c .later ≠ B142.mukha c.left c.form.kind c.body c.comparison ↔
      c.body = true ∧ c.blocked = true ∧ c.variableEnd = true := by
  rw [← agrees]
  unfold choose
  cases c.body <;> cases c.blocked <;> cases c.variableEnd <;> decide

/-- Interpret the local boundary instruction in one-based vowel coordinates. -/
def boundary (i : B139.Instruction) (width old : Nat) : List Nat :=
  let atSite : B139.Site → Nat
    | .leftFinal => width
    | .rightInitial => width + 1
  match i with
  | .pass => [old]
  | .require s => [atSite s]
  | .allow s => [atSite s, old]

/-- Label the two vowels at the junction by their actual indices. For
any realization of the prior site the position adapter gives exactly
the alternatives of the earlier vowel-tier operation. -/
theorem boundary_exact (i : B139.Instruction) (j : B139.Junction Nat)
    (old : Nat) (prior : List (Nat × Bool)) (h : B139.high prior = [old])
    (next : j.right = j.left + 1) :
    (B139.realize i j [prior]).map B139.high =
      (boundary i j.left old).map (fun k => [k]) := by
  cases i with
  | pass => simp [B139.realize, boundary, h]
  | require s | allow s =>
    cases s <;> simp [B139.realize, B139.one_high, h, next, boundary]

def earlier (c : Input) : List Nat :=
  let saved := B134.assign {kind := .bahuvrihi} c.left "mukha" (some (B134.acute c.old))
  let instruction := B139.bahuEnd c.left "mukha" .ordinary .bahuvrihi
    c.form.preverb c.form.suffix
  boundary instruction c.width saved.pos

-- coverage: 6.2.1 | earlier_eq | The supplied first-member udātta survives on the branch preserving prakṛtisvara
-- coverage: 6.2.110 | earlier_eq | For a prefixed niṣṭhā there is an additional left-final branch before mukha
-- connects: Panini.Batch.B134 | Panini.Batch.B139 | earlier_eq | Retention supplies the alternative to the optional prefixed participle instruction
theorem earlier_eq (c : Input) :
    earlier c = if c.form.preverb.isSome then [c.width, c.old] else [c.old] := by
  unfold earlier
  rw [(B134.bahuvrihiPitch _ _ _).1]
  cases h : c.form with
  | kta p | ktavatu p =>
    cases p <;> simp [B139.bahuEnd, Form.preverb, Form.suffix, boundary, B134.acute]
  | _ => simp [B139.bahuEnd, Form.preverb, Form.suffix, boundary, B134.acute]

def expand (c : Input) : B142.Accent → List Nat
  | .prior => earlier c
  | .peak i => [c.width + i]

/-- Keep the derivations separate even if the lexical peak happens to
coincide with the first member's final vowel. -/
def sites (c : Input) (p : Policy := .strength) : List Nat :=
  if c.valid then (choose c p).flatMap (expand c) else []

theorem sites_eq (c : Input) (h : c.valid = true) :
    sites c =
      if c.finalOn then
        if c.variableEnd then (c.width + 2) :: earlier c else [c.width + 2]
      else earlier c := by
  rw [sites, if_pos h, choose, resolved]
  change List.flatMap _ (if c.finalOn then _ else _) = _
  cases c.finalOn <;> cases c.variableEnd <;> simp [expand]

theorem valid_iff (c : Input) : c.valid = true ↔ 0 < c.old ∧ c.old ≤ c.width := by
  simp [Input.valid]

/-- Inverting a single observation. A left-final peak may also be the
inherited accent. No choice between those explanations is forced. -/
-- coverage: 6.2.110 | site_iff | A new left-final site requires a prefixed niṣṭhā and an available nonfinal branch
-- coverage: 6.2.169 | site_iff | Exactly the optional or absent right-final prescription leaves the earlier derivations available
-- connects: Panini.Batch.B139 | Panini.Batch.B142 | site_iff | Invert the combined predictions including both possible refinements of prior
theorem site_iff (c : Input) (i : Nat) :
    i ∈ sites c ↔ c.valid = true ∧
      ((c.finalOn = true ∧ i = c.width + 2) ∨
       ((c.finalOn = false ∨ c.variableEnd = true) ∧
         (i = c.old ∨ (c.form.preverb.isSome = true ∧ i = c.width)))) := by
  cases h : c.valid with
  | false => simp [sites, h]
  | true =>
    rw [sites_eq c h, earlier_eq]
    cases c.finalOn <;> cases c.variableEnd <;> cases c.form.preverb.isSome <;> simp [or_comm]

theorem bounds (c : Input) (i : Nat) (hi : i ∈ sites c) :
    0 < i ∧ i ≤ c.width + 2 ∧ i ≠ c.width + 1 := by
  obtain ⟨hv, hs⟩ := (site_iff c i).mp hi
  obtain ⟨_, _⟩ := (valid_iff c).mp hv
  rcases hs with ⟨_, rfl⟩ | ⟨_, rfl | ⟨_, rfl⟩⟩ <;> omega

theorem final_iff (c : Input) (h : c.valid = true) :
    c.width + 2 ∈ sites c ↔ c.body = true ∧ c.blocked = false := by
  have ho := ((valid_iff c).mp h).2
  have ne : c.width + 2 ≠ c.old := by omega
  simp [site_iff, h, ne, Input.finalOn]

/-- Requiring a genuine position in the first member ensures an
observable discrepancy. It cannot be hidden by coincident earlier sites. -/
-- coverage: 6.2.168 | visible_failure | Exact disagreement of the predicted udātta lists under catalog and prohibition priority
-- connects: Panini.Grammar.Scheduler | Panini.Batch.B139 | visible_failure | A wrong precedence cannot be masked by either of the first-member alternatives
theorem visible_failure (c : Input) (h : c.valid = true) :
    sites c .later ≠ sites c ↔
      c.body = true ∧ c.blocked = true ∧ c.variableEnd = true := by
  constructor
  · intro hd
    apply (order_failure c).mp
    rw [← agrees]
    intro eq
    exact hd (by simp only [sites, eq])
  · rintro ⟨hb, hx, hv⟩ he
    have later : choose c .later = [.peak 2, .prior] := by
      rw [choose, hb, hx, hv]
      decide
    have hf : c.width + 2 ∈ sites c .later := by simp [sites, h, later, expand]
    rw [he, final_iff _ h] at hf
    simp [hx] at hf

/-- Three derivations need not mean three different places. -/
-- coverage: 6.2.110 | three_distinct | The additional prefixed participle accent must differ from the lexical site to yield three positions
-- coverage: 6.2.169 | three_distinct | Three distinct sites require unblocked anatomical mukha and a prefixed niṣṭhā
theorem three_distinct (c : Input) (h : c.valid = true) :
    ((sites c).length = 3 ∧ (sites c).Nodup) ↔
      c.finalOn = true ∧ c.form.preverb.isSome = true ∧ c.old < c.width := by
  have ho := ((valid_iff c).mp h).2
  have ne : c.width + 2 ≠ c.old := by omega
  have hv : c.form.preverb.isSome = true → c.variableEnd = true := by
    unfold Input.variableEnd
    cases c.form <;> simp [Form.kind, Form.preverb]
  rw [sites_eq c h, earlier_eq]
  cases h₁ : c.finalOn <;> cases h₂ : c.form.preverb.isSome <;>
    cases h₃ : c.variableEnd <;> simp_all [ne] <;> omega

/-! ## Computing the inherited accent instead of supplying it

Take the uninterrupted gati chain immediately before kta in the first
member, with no external kāraka. The caller gives the corresponding left
stem and its parse, with no loss of vowel slots through sandhi. A separate
condition in the theorem ensures at least one vowel after the last gati.
An empty result here means the object-kta route did not apply.
-/

def fromKta (left : String) (xs : List B136.Gati) (g : B136.Gati) (d : B136.Denotes) :
    List Nat :=
  (B136.fromGatis (xs ++ [g]) (.kta d)).flatMap fun ms =>
    match ms with
    | [m] => sites {left, old := m.idx + 1, form := .kta (some g)}
    | _ => []

-- coverage: 6.2.49 | kta_sites | The immediate gati's inherited udātta accounts for the third site exactly on the object-kta route
-- coverage: 6.2.110 | kta_sites | Left-final accent is distinct from the gati site given a vocalic participial remainder
-- coverage: 6.2.169 | kta_sites | All three sites of the prefixed participle plus anatomical mukha are computed, with no others
-- connects: Panini.Batch.B136 | Panini.Batch.B134 | kta_sites | The last gati of an arbitrary chain supplies the retained first-member accent with index conversion
-- connects: Panini.Batch.B136 | Panini.Batch.B142 | kta_sites | Anatomical mukha can replace the gati site by a final peak two vowels beyond the left stem
theorem kta_sites (left : String) (xs : List B136.Gati) (g : B136.Gati) (d : B136.Denotes)
    (hw : B136.spanOf xs + B136.width g.stem < B134.width left)
    (hx : left ∉ B142.exclusions) :
    let w := B134.width left
    let j := B136.spanOf xs + g.localIndex + 1
    fromKta left xs g d = (if d = .object then [w + 2, w, j] else []) ∧
      (fromKta left xs g d).Nodup := by
  let w := B134.width left
  let j := B136.spanOf xs + g.localIndex + 1
  have hj : j < w := by
    have hg := B136.localIndex_bound g
    unfold j w
    omega
  let c : Input := {left, old := j, form := .kta (some g)}
  have h : c.valid = true := (valid_iff c).mpr ⟨Nat.zero_lt_succ _, Nat.le_of_lt hj⟩
  have hf : c.finalOn = true := by
    simp [Input.finalOn, Input.blocked, c, Form.kind, hx]
  have hs : sites c = [w + 2, w, j] := by
    rw [sites_eq c h, earlier_eq, hf]
    rfl
  have hd : [w + 2, w, j].Nodup := by
    simp
    omega
  unfold fromKta
  rw [B136.lastGati]
  cases d with
  | object =>
    change sites c ++ [] = [w + 2, w, j] ∧ (sites c ++ []).Nodup
    simp only [List.append_nil, hs, hd, and_self]
  | _ => exact ⟨rfl, List.nodup_nil⟩

/-! ## From positions to marked vowels

The vowel tier uses B142's counting tokens e and o for the diphthongs
ai and au. They are labels for the vowel slots, not a phonological
substitution. The inverse below recovers all positions, not the spelling.
-/

private theorem count_eq (xs : List Char) :
    (B133.nuclei (B142.tokens xs)).length = B134.countVowels xs := by
  fun_induction B134.countVowels xs <;>
    simp_all [B134.countVowels, B133.nuclei, B142.tokens, B133.isVowel,
      List.filter_cons, Nat.add_comm]
  split <;> simp_all [Nat.add_comm]

def vowels (c : Input) : List Char :=
  B133.nuclei (B142.tokens c.left.toList) ++ B133.nuclei "mukha".toList

-- connects: Panini.Batch.B134 | Panini.Batch.B142 | vowel_count | The diphthong tokenizer and the independent first-member width agree before adding the two vowels in mukha
theorem vowel_count (c : Input) : (vowels c).length = c.width + 2 := by
  rw [vowels, List.length_append, count_eq]
  rfl

def render (c : Input) : List B133.Tier :=
  (sites c).map fun i => B133.accent (i-1) (vowels c)

private theorem splitAtSite (xs : List Char) (i : Nat) (hi : i < xs.length) :
    ∃ left v right, xs = left ++ v :: right ∧ left.length = i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero => exact ⟨[], a, xs, rfl, rfl⟩
    | succ i =>
      obtain ⟨l, v, r, e, hl⟩ := ih i (Nat.lt_of_succ_lt_succ hi)
      exact ⟨a :: l, v, r, by simp [e], by simp [hl]⟩

-- connects: Panini.Batch.B133 | Panini.Batch.B142 | render_iff | Exactly one udātta on each licensed vowel in the tokenized compound, with both flanks unmarked
theorem render_iff (c : Input) (out : B133.Tier) :
    out ∈ render c ↔ ∃ l v r, vowels c = l ++ v :: r ∧
      l.length + 1 ∈ sites c ∧ out = B133.unmarked l ++ (v, true) :: B133.unmarked r := by
  rw [render, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨h, hb, _⟩ := bounds c i hi
    obtain ⟨l, v, r, e, hl⟩ := splitAtSite (vowels c) (i-1) (by rw [vowel_count]; omega)
    refine ⟨l, v, r, e, ?_, ?_⟩
    · rwa [show l.length + 1 = i by omega]
    · rw [e, ← hl, B133.accentAt]
  · rintro ⟨l, v, r, e, hi, rfl⟩
    exact ⟨l.length + 1, hi, by rw [e, Nat.add_sub_cancel, B133.accentAt]⟩

def readBack (out : B133.Tier) := (out.takeWhile fun p => !p.2).length + 1

private theorem readAt (vs : List Char) (i : Nat) (h : i < vs.length) :
    readBack (B133.accent i vs) = i + 1 := by
  induction vs generalizing i with
  | nil => simp at h
  | cons v vs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have e := ih i (Nat.lt_of_succ_lt_succ h)
      simpa [readBack, B133.accent] using e

/-- Each derivation is recovered in order. In particular, even repeated
vowels in the first member do not collapse two different accent sites. -/
theorem recover (c : Input) : (render c).map readBack = sites c := by
  rw [render, List.map_map]
  refine Eq.trans ?_ (List.map_id (sites c))
  apply List.map_congr_left
  intro i hi
  obtain ⟨h, hb, _⟩ := bounds c i hi
  simp only [Function.comp_apply, id_eq]
  rw [readAt _ _ (by rw [vowel_count]; omega)]
  omega

/-! ## Examples and controls -/

private def washed : Input :=
  { left := "prakṣālita", old := 1, form := .kta (some .pra) }

-- coverage: 6.2.169 | washed_face | Three distinct udātta contours for prakṣālita-mukha in the body-part sense
-- connects: Panini.Batch.B136 | Panini.Batch.B133 | washed_face | The gati-derived reading and two alternatives agree with the actual six-vowel contours
theorem washed_face :
    fromKta "prakṣālita" [] .pra .object = [6, 4, 1] ∧
    fromKta "prakṣālita" [] .pra .object = sites washed ∧
    vowels washed = ['a', 'ā', 'i', 'a', 'u', 'a'] ∧
    (render washed).map (List.map Prod.snd) =
      [[false, false, false, false, false, true],
       [false, false, false, true, false, false],
       [true, false, false, false, false, false]] := by decide

example :
    fromKta "pradhauta" [] .pra .object = [5, 3, 1] ∧
    fromKta "prakṣālita" [] .pra .agent = [] ∧
    sites {washed with body := false} = [4, 1] ∧
    (B133.lexical "śuṣka").flatMap (fun z =>
      sites {left := "śuṣka", old := z + 1, form := .kta none}) = [4, 1] := by decide

example :
    sites {left := "go", old := 1, comparison := true} = [1] ∧
    sites {left := "go", old := 1, comparison := true} .later = [3, 1] ∧
    sites {left := "go", old := 2} = [] ∧
    sites {left := "bhadra", old := 2} = [4] := by decide

end Panini.Derivation.FinalAccent
