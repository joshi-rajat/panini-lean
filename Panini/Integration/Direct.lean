import Panini.FruitAgreement

/-!
# Two direct cases, one surface paradigm

The input is an ordinary neuter short-a common noun, in the non-vocative
nominative or accusative, in isolation. The caller supplies its lexical
class and case. We use B160's explicit affix substitutions, then run the
remaining boundary steps in Fruit. In particular the accusative singular
records substitution of am for am, even though the spelling is unchanged.

As in Fruit, a base omits the last a. The low-level functions assume that
the inserted n stays dental. The whole-stem functions apply Fruit's
conservative spelling guard and reject zero counts. They do not recognize
lexical exceptions, Vedic alternatives, accent or external sandhi. The
inverses below concern exactly the outputs of this model.
-/

namespace Panini.Integration.Direct

open Batch.B160

def column : Fruit.Number → Count
  | .singular => .sg
  | .dual => .du
  | .plural => .pl

def initial (d : Direct) (n : Fruit.Number) : Sup := .direct d (column n)

def noun (base : String) : Nominal := ⟨base.data ++ ['a'], .common, true⟩

def substitute (base : String) (d : Direct) (n : Fruit.Number) : Ending :=
  directEnding (noun base) d (column n)

theorem rewrite_eq (base : String) (d : Direct) (n : Fruit.Number) :
    rewriteSup .ordinary (noun base) (initial d n) = [substitute base d n] := rfl

-- coverage: 4.1.2 | initial_citations | The two direct triplets are su, au, jas and am, auṭ, śas before substitution.
theorem initial_citations :
    [Fruit.Number.singular, .dual, .plural].map (fun n => (initial .nom n).citation) =
      ["su", "au", "jas"] ∧
    [Fruit.Number.singular, .dual, .plural].map (fun n => (initial .acc n).citation) =
      ["am", "auṭ", "śas"] := by decide

theorem citation_eq_iff (d e : Direct) (m n : Fruit.Number) :
    (initial d m).citation = (initial e n).citation ↔ d = e ∧ m = n := by
  cases d <;> cases e <;> cases m <;> cases n <;> decide

-- connects: Panini.FruitAgreement | Panini.Batch.B160 | replacement_agreement | Both direct cases agree with every replacement in a checked nominative run.
theorem replacement_agreement (base : String) (d : Direct) (n : Fruit.Number)
    (xs : Fruit.Trace) (ok : Fruit.complete (Fruit.start n) xs = true) :
    [substitute base d n] = FruitAgreement.replacements xs := by
  have h := (FruitAgreement.complete_agreement (noun base).stem
    (by simp [noun]) n xs ok).2
  rw [← h, ← rewrite_eq]
  have link : FruitAgreement.slot n = initial .nom n := by cases n <;> rfl
  rw [link]
  cases d with
  | nom => rfl
  | acc => exact (neuterSyncretism .ordinary (noun base).stem .common (column n)).symm

/-- A retained affix and luk have no interpretation as an explicit substitute. -/
def resume? : Ending → Option Fruit.State
  | .replace "am" => some { ending := .am }
  | .replace "śī" => some { ending := .longShi }
  | .replace "śi" => some { ending := .shortShi }
  | _ => none

/-- The state expected after the second step of Fruit's nominative run. -/
def shared : Fruit.Number → Fruit.State
  | .singular => { ending := .am }
  | .dual => { ending := .longShi }
  | .plural => { ending := .shortShi }

-- coverage: 7.1.24 | substitution | Both direct singulars of the specified short-a neuter substitute am, including am for am.
-- coverage: 7.1.19 | substitution | The two neuter dual endings produce the same long śī state.
-- coverage: 7.1.20 | substitution | Both ordinary common neuter plural endings produce the short śi state.
-- connects: Panini.Batch.B160 | Panini.Fruit | substitution | Only explicit replacements enter the corresponding boundary states, with vowel length retained.
theorem substitution (base : String) (d : Direct) (n : Fruit.Number) :
    substitute base d n = .replace (shared n).ending.text ∧
    resume? (substitute base d n) = some (shared n) := by
  have eq := replacement_agreement base d n _ (Fruit.trace_complete n)
  have cert : FruitAgreement.replacements (Fruit.trace n) =
      [.replace (shared n).ending.text] := by cases n <;> rfl
  rw [cert, List.singleton_inj] at eq
  refine ⟨eq, ?_⟩
  rw [eq]
  cases n <;> rfl

private theorem defined (base : String) (d : Direct) (n : Fruit.Number) :
    (resume? (substitute base d n)).isSome := by
  rw [(substitution base d n).2]
  rfl

/-- Read the actual output of B160. No default boundary is needed. -/
def boundary (base : String) (d : Direct) (n : Fruit.Number) : Fruit.State :=
  (resume? (substitute base d n)).get (defined base d n)

theorem boundary_eq (base : String) (d : Direct) (n : Fruit.Number) :
    boundary base d n = shared n := by
  have get {o : Option Fruit.State} (h : o.isSome) {v} (eq : o = some v) : o.get h = v := by
    subst o
    rfl
  exact get _ (substitution base d n).2

structure History where
  base : String
  initial : Sup
  replacement : Ending
  boundary : Fruit.State
  steps : Fruit.Trace
  deriving DecidableEq, Repr

def history (base : String) (d : Direct) (n : Fruit.Number) : History :=
  let s := boundary base d n
  ⟨base, initial d n, substitute base d n, s, Fruit.run 4 s⟩

/-- The suffix of a checked run is forced by the state after substitution. -/
-- connects: Panini.Fruit | Panini.Batch.B160 | steps_unique | Replaying from the selected B160 substitution accepts exactly the computed remaining steps.
theorem steps_unique (base : String) (d : Direct) (n : Fruit.Number) (xs : Fruit.Trace) :
    Fruit.complete (history base d n).boundary xs = true ↔ xs = (history base d n).steps := by
  have ok : Fruit.complete (history base d n).boundary (history base d n).steps = true := by
    simp only [history, boundary_eq]
    cases n <;> decide
  exact ⟨fun h => Fruit.complete_unique h ok, fun h => h ▸ ok⟩

-- connects: Panini.Fruit | Panini.Batch.B160 | steps_eq_fruit | The tail after both direct substitutions is exactly the nominative trace after its first two steps.
theorem steps_eq_fruit (base : String) (d : Direct) (n : Fruit.Number) :
    (history base d n).steps = (Fruit.trace n).drop 2 := by
  simp only [history, boundary_eq]
  cases n <;> rfl

/-- The six histories are distinguished by the original ending, even
when its spelling happens to equal the replacement. -/
theorem history_eq_iff (b c : String) (d e : Direct) (m n : Fruit.Number) :
    history b d m = history c e n ↔ b = c ∧ d = e ∧ m = n := by
  constructor
  · intro eq
    exact ⟨congrArg History.base eq, (citation_eq_iff d e m n).mp
      (congrArg (fun h : History => h.initial.citation) eq)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem replacement_eq_iff (b c : String) (d e : Direct) (m n : Fruit.Number) :
    (history b d m).replacement = (history c e n).replacement ↔ m = n := by
  change substitute b d m = substitute c e n ↔ _
  rw [(substitution b d m).1, (substitution c e n).1]
  cases m <;> cases n <;> decide

theorem steps_eq_iff (b c : String) (d e : Direct) (m n : Fruit.Number) :
    (history b d m).steps = (history c e n).steps ↔ m = n := by
  rw [steps_eq_fruit, steps_eq_fruit]
  cases m <;> cases n <;> decide

-- coverage: 6.1.107 | singular_path | After substitution of am the last step keeps the stem vowel in both direct cases.
theorem singular_path (base : String) (d : Direct) :
    (history base d .singular).steps = [(.keepFirst, {ending := .m})] := by
  rw [steps_eq_fruit, Fruit.singular_steps]
  rfl

-- coverage: 1.3.8 | dual_path | Initial ś in the long substitute is treated as a marker in both direct cases.
-- coverage: 1.3.9 | dual_path | Removing the marker preserves long ī as the input of guṇa.
-- coverage: 6.1.87 | dual_path | Each direct dual has a plus long ī replaced with e after marker deletion.
theorem dual_path (base : String) (d : Direct) :
    (history base d .dual).steps = [(.eraseMarker, {ending := .longI}),
      (.guna, {vowel := .e, ending := .absorbed})] := by
  rw [steps_eq_fruit]
  rfl

-- coverage: 1.1.42 | plural_path | The short śi substitute receives the designation encoded as strongI in both direct plurals.
-- coverage: 1.1.47 | plural_path | The dental augment is placed after the last vowel in these eligible direct plurals.
-- coverage: 7.1.72 | plural_path | Both direct plurals insert n after the short-a stem and before the designated ending.
-- coverage: 6.4.8 | plural_path | The final step lengthens the penultimate a of the augmented stem in either direct plural.
theorem plural_path (base : String) (d : Direct) :
    (history base d .plural).steps = [(.eraseMarker, {ending := .shortI}),
      (.classify, {ending := .strongI}), (.insertNum, {nasal := true, ending := .strongI}),
      (.lengthen, {vowel := .longA, nasal := true, ending := .strongI})] := by
  rw [steps_eq_fruit, Fruit.plural_steps]
  rfl

def History.surface (h : History) : String :=
  let final := (h.steps.getLast?.map Prod.snd).getD h.boundary
  h.base ++ final.tail

def form (base : String) (d : Direct) (n : Fruit.Number) : String :=
  (history base d n).surface

-- connects: Panini.Batch.B160 | Panini.Fruit | form_eq_fruit | Finishing either direct case from the selected substitute yields the same word as Fruit.
theorem form_eq_fruit (base : String) (d : Direct) (n : Fruit.Number) :
    form base d n = Fruit.form base n := by
  simp only [form, History.surface, history, boundary_eq]
  cases n <;> rfl

theorem readNumber_form (base : String) (d : Direct) (n : Fruit.Number) :
    Fruit.readNumber? (form base d n) = some n := by
  rw [form_eq_fruit, Fruit.readNumber_form]

/-- Equality of surfaces forgets exactly the case, even across bases. -/
theorem form_eq_iff (b c : String) (d e : Direct) (m n : Fruit.Number) :
    form b d m = form c e n ↔ b = c ∧ m = n := by
  rw [form_eq_fruit, form_eq_fruit, Fruit.form_eq_iff]

theorem case_not_recoverable (base : String) (n : Fruit.Number) :
    ¬ ∃ f : String → Direct, ∀ d, f (form base d n) = d := by
  rintro ⟨f, h⟩
  have eq := congrArg f ((form_eq_iff base base .nom .acc n n).mpr ⟨rfl, rfl⟩)
  rw [h, h] at eq
  contradiction

def history? (stem : String) (d : Direct) (count : Nat) : Option History := do
  return history (← Fruit.base? stem) d (← Fruit.number? count)

def derive? (stem : String) (d : Direct) (count : Nat) : Option String :=
  (history? stem d count).map History.surface

-- connects: Panini.Batch.B160 | Panini.Fruit | derive_eq_fruit | Guarded direct case generation has the same success, rejection and spelling as Fruit for every stem and count.
theorem derive_eq_fruit (stem : String) (d : Direct) (count : Nat) :
    derive? stem d count = Fruit.derive? stem count := by
  unfold derive? history? Fruit.derive?
  cases Fruit.base? stem with
  | none => rfl
  | some base =>
    cases Fruit.number? count with
    | none => rfl
    | some n => exact congrArg some (form_eq_fruit base d n)

/-- Read the number, then check the entire predicted spelling before
returning the two compatible cases. A final i alone is insufficient. -/
def analyze (stem word : String) : List (Direct × Fruit.Number) :=
  match Fruit.base? stem, Fruit.readNumber? word with
  | some base, some n =>
    if form base .nom n = word then [(.nom, n), (.acc, n)] else []
  | _, _ => []

theorem analyze_form {stem base : String} (h : Fruit.base? stem = some base)
    (d : Direct) (n : Fruit.Number) :
    analyze stem (form base d n) = [(.nom, n), (.acc, n)] := by
  simp only [analyze, h, readNumber_form]
  rw [if_pos ((form_eq_iff base base .nom d n n).mpr ⟨rfl, rfl⟩)]

theorem mem_analyze_iff (stem word : String) (d : Direct) (n : Fruit.Number) :
    (d, n) ∈ analyze stem word ↔
      ∃ base, Fruit.base? stem = some base ∧ form base d n = word := by
  constructor
  · intro h
    unfold analyze at h
    split at h
    · rename_i base k hb _
      split at h
      · rename_i he
        have eq : n = k := by
          rcases List.mem_cons.mp h with h | h
          · exact congrArg Prod.snd h
          · exact congrArg Prod.snd (List.mem_singleton.mp h)
        exact ⟨base, hb, ((form_eq_iff base base d .nom n k).mpr ⟨rfl, eq⟩).trans he⟩
      · contradiction
    · contradiction
  · rintro ⟨base, hb, rfl⟩
    rw [analyze_form hb]
    cases d <;> simp

/-- Guess a short-a stem by taking off the length of the expected surface
ending. This guess still needs to pass the guard and forward comparison. -/
def guessStem? (word : String) : Option String := do
  let n ← Fruit.readNumber? word
  let width := (Fruit.form "" n).data.length
  return ⟨word.data.take (word.data.length - width) ++ ['a']⟩

def reconstruct (word : String) : List (String × Direct × Fruit.Number) :=
  match guessStem? word with
  | none => []
  | some stem => (analyze stem word).map fun dn => (stem, dn)

theorem accepted_stem {stem base : String} (h : Fruit.base? stem = some base) :
    stem = String.mk (base.data ++ ['a']) := by
  unfold Fruit.base? at h
  split at h
  · rename_i rest hr
    split at h
    · contradiction
    · have eq := Option.some.inj h
      subst base
      have rev := congrArg List.reverse hr
      rw [List.reverse_reverse, List.reverse_cons] at rev
      exact congrArg String.mk rev
  · contradiction

theorem guess_form {stem base : String} (h : Fruit.base? stem = some base)
    (d : Direct) (n : Fruit.Number) : guessStem? (form base d n) = some stem := by
  unfold guessStem?
  rw [readNumber_form, form_eq_fruit, accepted_stem h]
  simp [Fruit.form, String.data_append, List.take_left]

/-- A generated word has exactly two analyses, including when no stem is
supplied. The spelling uniquely determines the stem and number here. -/
theorem reconstruct_form {stem base : String} (h : Fruit.base? stem = some base)
    (d : Direct) (n : Fruit.Number) :
    reconstruct (form base d n) = [(stem, .nom, n), (stem, .acc, n)] := by
  simp only [reconstruct, guess_form h, analyze_form h, List.map_cons, List.map_nil]

theorem mem_reconstruct_iff (word stem : String) (d : Direct) (n : Fruit.Number) :
    (stem, d, n) ∈ reconstruct word ↔
      ∃ base, Fruit.base? stem = some base ∧ form base d n = word := by
  constructor
  · intro h
    unfold reconstruct at h
    split at h
    · contradiction
    · obtain ⟨dn, hm, eq⟩ := List.mem_map.mp h
      cases eq
      exact (mem_analyze_iff _ _ _ _).mp hm
  · rintro ⟨base, hb, rfl⟩
    rw [reconstruct_form hb]
    cases d <;> simp

theorem reconstruct_shape (word : String) :
    reconstruct word = [] ∨ ∃ stem n, reconstruct word = [(stem, .nom, n), (stem, .acc, n)] := by
  cases h : reconstruct word with
  | nil => exact .inl rfl
  | cons a tail =>
    obtain ⟨stem, d, n⟩ := a
    have hm : (stem, d, n) ∈ reconstruct word := by rw [h]; exact List.mem_cons_self
    obtain ⟨base, hb, rfl⟩ := (mem_reconstruct_iff _ _ _ _).mp hm
    exact .inr ⟨stem, n, h.symm.trans (reconstruct_form hb d n)⟩

/-- Inverting a successful count-based derivation does not require a
dictionary or prior knowledge of the input stem. -/
theorem derive_iff (stem word : String) (d : Direct) (count : Nat) :
    derive? stem d count = some word ↔
      ∃ n, Fruit.number? count = some n ∧ (stem, d, n) ∈ reconstruct word := by
  cases hb : Fruit.base? stem <;> cases hn : Fruit.number? count <;>
    simp [derive?, history?, form, hb, hn, mem_reconstruct_iff]

theorem derive_form_iff {stem base : String} (h : Fruit.base? stem = some base)
    (d e : Direct) (k : Nat) (n : Fruit.Number) :
    derive? stem d k = some (form base e n) ↔ Fruit.number? k = some n := by
  rw [derive_eq_fruit, form_eq_fruit, Fruit.derive_iff h]

-- coverage: 1.4.21 | count_readings | In each direct case, any count of at least three and no other count yields the modeled plural.
-- coverage: 1.4.22 | count_readings | In each direct case, one and two respectively characterize the singular and dual surfaces.
theorem count_readings {stem base : String} (h : Fruit.base? stem = some base)
    (d : Direct) (k : Nat) :
    (derive? stem d k = some (base ++ "am") ↔ k = 1) ∧
    (derive? stem d k = some (base ++ "e") ↔ k = 2) ∧
    (derive? stem d k = some (base ++ "āni") ↔ 3 ≤ k) := by
  obtain ⟨sg, du, pl⟩ := Fruit.endings base
  rw [derive_eq_fruit, ← sg, ← du, ← pl, Fruit.derive_iff h, Fruit.derive_iff h,
    Fruit.derive_iff h]
  exact Fruit.number_iff k

/-- Replay a supplied record by checking the input, the entire alternative
list, the conversion of the substitute, and every remaining step. -/
def check (base : String) (d : Direct) (n : Fruit.Number) (h : History) : Bool :=
  decide (h.base = base ∧ h.initial = initial d n ∧
    rewriteSup .ordinary (noun h.base) h.initial = [h.replacement] ∧
    resume? h.replacement = some h.boundary ∧ Fruit.complete h.boundary h.steps = true)

-- connects: Panini.Batch.B160 | Panini.Fruit | check_iff | The affix rewrite followed by boundary conversion and complete step replay accepts exactly the generated record.
theorem check_iff (base : String) (d : Direct) (n : Fruit.Number) (h : History) :
    check base d n h = true ↔ h = history base d n := by
  rw [check, decide_eq_true_eq]
  constructor
  · obtain ⟨b, first, sub, state, tail⟩ := h
    rintro ⟨rfl, rfl, he, hs, ht⟩
    simp only [rewrite_eq, List.singleton_inj] at he
    subst sub
    rw [(substitution _ _ _).2, Option.some.injEq] at hs
    change shared n = state at hs
    subst state
    have eq := (steps_unique b d n tail).mp (by
      simp only [history, boundary_eq]
      exact ht)
    rw [eq]
    simp only [history, boundary_eq]
  · rintro rfl
    exact ⟨rfl, rfl, rewrite_eq base d n,
      by simp only [history, boundary_eq, (substitution base d n).2],
      (steps_unique base d n _).mpr rfl⟩

theorem phala_accusative :
    derive? "phala" .acc 1 = some "phalam" ∧
    derive? "phala" .acc 2 = some "phale" ∧
    derive? "phala" .acc 5 = some "phalāni" ∧
    reconstruct "phale" = [("phala", .nom, .dual), ("phala", .acc, .dual)] ∧
    reconstruct "vanāni" = [("vana", .nom, .plural), ("vana", .acc, .plural)] := by
  decide +kernel

theorem controls :
    derive? "phala" .acc 0 = none ∧ derive? "patra" .acc 3 = none ∧
    derive? "vāri" .acc 2 = none ∧ analyze "phala" "vane" = [] ∧
    reconstruct "phali" = [] ∧ reconstruct "patrāni" = [] ∧
    check "phal" .acc .dual (history "phal" .nom .dual) = false ∧
    check "phal" .acc .singular
      {history "phal" .acc .singular with replacement := .keep (.direct .acc .sg)} = false ∧
    check "phal" .acc .plural {history "phal" .acc .plural with steps := []} = false := by
  decide +kernel

end Panini.Integration.Direct
