import Panini.Table

/-!
# Augmentation and substitution in Aṣṭādhyāyī 1.1.46–55

The inputs are already analysed. Lists contain individual sounds, with
indicatory letters removed. A caller supplies the relevant marker and
establishes that the operation is licensed and has no special exception.
These functions do not decide whether a rule orders an augment, a
substitution, or neither. Examples show intermediate strings.

For the two edge positions and the last vowel, see the teaching example
of num at https://learnsanskrit.org/static/pdf/vyakarana.pdf#page=87 and
S. C. Vasu's commentary, including the exceptional placement in masj
(which is outside the regular rule modelled here).
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.46/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.47/
-/

namespace Panini.Substitution

variable {α : Type}

/-- Use aC from 1.1.71 on the literal table. The generic operation below
can also be used with a vowel test that distinguishes long vowels. -/
def isVowel (x : Sound) : Bool := (decode .a 4).contains x

inductive AugmentMark where
  | «ṭit» | kit | mit
  deriving DecidableEq, Repr

/-- Scan the tail first. Failure means there is no vowel to anchor the
insertion. A vowel further left is considered only after this failure. -/
def afterLast (vowel : α → Bool) (extra : List α) : List α → Option (List α)
  | [] => none
  | x :: xs =>
    match afterLast vowel extra xs with
    | some ys => some (x :: ys)
    | none => if vowel x then some (x :: (extra ++ xs)) else none

/-- 1.1.46 ādyantau ṭakitau and 1.1.47 mid aco 'ntyāt paraḥ.
The host is the single unit receiving the augment. -/
def augment (vowel : α → Bool) (mark : AugmentMark) (extra host : List α) :
    Option (List α) :=
  match mark with
  | .«ṭit» => some (extra ++ host)
  | .kit => some (host ++ extra)
  | .mit => afterLast vowel extra host

variable {vowel : α → Bool} {extra host out : List α}

/-- Adding a ṭ-marked and a k-marked augment at opposite ends yields
the same string in either order, provided both insertions are licensed. -/
theorem edge_commute (left right : List α) :
    ((augment vowel .«ṭit» left host).bind (augment vowel .kit right) =
      some (left ++ host ++ right)) ∧
    ((augment vowel .kit right host).bind (augment vowel .«ṭit» left) =
      some (left ++ host ++ right)) := by
  simp [augment]

theorem afterLast_none_iff :
    afterLast vowel extra host = none ↔ ∀ x ∈ host, vowel x = false := by
  induction host with
  | nil => simp [afterLast]
  | cons x xs ih =>
    rw [afterLast, List.forall_mem_cons, ← ih]
    cases h : afterLast vowel extra xs <;> cases vowel x <;> simp

theorem mit_at_last_vowel (before rest : List α) (x : α)
    (hx : vowel x = true) (hr : ∀ z ∈ rest, vowel z = false) :
    augment vowel .mit extra (before ++ x :: rest) =
      some (before ++ x :: (extra ++ rest)) := by
  change afterLast _ _ _ = _
  induction before with
  | nil => simp [afterLast, (afterLast_none_iff (extra := extra)).mpr hr, hx]
  | cons y ys ih => simp only [List.cons_append, afterLast, ih]

/-- Both directions hold, including hosts with repeated copies of a vowel.
No choice of an earlier vowel can satisfy the condition on the suffix. -/
theorem mit_iff :
    augment vowel .mit extra host = some out ↔
      ∃ before x rest, host = before ++ x :: rest ∧ vowel x = true ∧
        (∀ z ∈ rest, vowel z = false) ∧ out = before ++ x :: (extra ++ rest) := by
  constructor
  · change afterLast _ _ _ = _ → _
    induction host generalizing out with
    | nil => simp [afterLast]
    | cons x xs ih =>
      rw [afterLast]
      cases h : afterLast vowel extra xs with
      | none =>
        cases hx : vowel x with
        | false => simp
        | true =>
          intro e
          exact ⟨[], x, xs, rfl, hx, afterLast_none_iff.mp h, (Option.some.inj e).symm⟩
      | some ys =>
        intro e
        obtain ⟨pre, y, suf, rfl, hy, hs, rfl⟩ := ih h
        exact ⟨x :: pre, y, suf, rfl, hy, hs, (Option.some.inj e).symm⟩
  · rintro ⟨pre, x, suf, rfl, hx, hs, rfl⟩
    exact mit_at_last_vowel pre suf x hx hs

/-- All three placements insert one contiguous block, preserving the
entire host in order on either side of that block. -/
theorem augment_split {mark : AugmentMark} (h : augment vowel mark extra host = some out) :
    ∃ left right, host = left ++ right ∧ out = left ++ extra ++ right := by
  cases mark with
  | «ṭit» => exact ⟨[], host, rfl, (Option.some.inj h).symm⟩
  | kit => exact ⟨host, [], by simp, by simpa [augment] using h.symm⟩
  | mit =>
    obtain ⟨pre, x, suf, rfl, _, _, rfl⟩ := mit_iff.mp h
    exact ⟨pre ++ [x], suf, by simp, by simp⟩

theorem augment_length {mark : AugmentMark} (h : augment vowel mark extra host = some out) :
    out.length = host.length + extra.length := by
  obtain ⟨left, right, rfl, rfl⟩ := augment_split h
  simp only [List.length_append]
  omega

/-- On vowel-final hosts, m- and k-marked augments agree in position. -/
theorem mit_eq_kit (before : List α) (x : α) (hx : vowel x = true) :
    augment vowel .mit extra (before ++ [x]) = augment vowel .kit extra (before ++ [x]) := by
  rw [mit_at_last_vowel before [] x hx (by simp)]
  simp [augment]

theorem payas_num :
    augment isVowel .mit [.n] [.p, .a, .y, .a, .s] =
      some [.p, .a, .y, .a, .n, .s] := by decide

theorem iT_at_start :
    augment isVowel .«ṭit» [.i] [.s, .y, .a] = some [.i, .s, .y, .a] := by decide

/-!
## Scope of a prescribed nonempty substitute

R. Rajpopat, *In Pāṇini We Trust*, Appendix A, pp. 219–223,
https://www.cam.ac.uk/system/files/rajpopat_phd_thesis_15_dec_2022.pdf#page=221
compares two readings. We implement the bare precedence diagram he
attributes to the Siddhāntakaumudī (53 over 55 over 54 over 52), and his
own division by side. The former is a fixed ordering for this experiment.
It omits individual qualifications such as Kātyāyana's treatment of tātAṄ.
The example below illustrates why that qualification matters.

For placement, counting only pronounced segments, and examples see Vasu
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.52/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.53/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.54/
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.55/
-/

inductive Reading where
  | skOrder | rajpopat
  deriving DecidableEq, Repr

/-- For a right-hand operand we distinguish whether the rule gives its
left context in the ablative. -/
inductive Site where
  | left | right | rightAfterAblative
  deriving DecidableEq, Repr

/-- Only the two relevant it markers are discriminated here. We assume
that the replacement does not bear both of them. -/
inductive SubstituteMark where
  | plain | «ṅit» | «śit»
  deriving DecidableEq, Repr

inductive Scope where
  | final | initial | whole
  deriving DecidableEq, Repr

/-- 1.1.52–55. The input to the size test is the replacement without its
markers. Empty replacements are excluded at the entry point below. -/
def scope (reading : Reading) (site : Site) (mark : SubstituteMark)
    (body : List α) : Scope :=
  if mark = .«ṅit» ∧ (reading = .skOrder ∨ site = .left) then .final       -- 53
  else if 1 < body.length ∨ mark = .«śit» then .whole                    -- 55
  else if site = .rightAfterAblative ∨ (reading = .rajpopat ∧ site = .right)
    then .initial                                                        -- 54
  else .final                                                            -- 52

/-- Exact boundary of disagreement in *scope*. A one-sound target can
hide such disagreements when we compare the resulting strings. -/
theorem scope_disagreement_iff (site : Site) (mark : SubstituteMark)
    (body : List α) (hb : body ≠ []) :
    scope .skOrder site mark body ≠ scope .rajpopat site mark body ↔
      (site ≠ .left ∧ mark = .«ṅit») ∨
      (site = .right ∧ mark = .plain ∧ body.length = 1) := by
  have hp := List.length_pos_iff.mpr hb
  by_cases hm : 1 < body.length
  · have he : body.length ≠ 1 := by omega
    cases site <;> cases mark <;> simp [scope, hm, he]
  · have he : body.length = 1 := by omega
    cases site <;> cases mark <;> simp [scope, he]

def edit (whereTo : Scope) (original body : List α) : List α :=
  match whereTo with
  | .final => original.dropLast ++ body
  | .initial => body ++ original.tail
  | .whole => body

/-- Both target and substitute must be present. Lopa is outside this
positive-length fragment. -/
def substitute (reading : Reading) (site : Site) (mark : SubstituteMark)
    (original body : List α) : Option (List α) :=
  if original.isEmpty || body.isEmpty then none
  else some (edit (scope reading site mark body) original body)

theorem substitute_iff {r : Reading} {s : Site} {m : SubstituteMark}
    {original body : List α} :
    substitute r s m original body = some out ↔
      original ≠ [] ∧ body ≠ [] ∧ edit (scope r s m body) original body = out := by
  cases original <;> cases body <;> simp [substitute]

theorem one_sound_target (r : Reading) (s : Site) (m : SubstituteMark)
    (x : α) (body : List α) (hb : body ≠ []) :
    substitute r s m [x] body = some body := by
  refine substitute_iff.mpr ⟨by simp, hb, ?_⟩
  cases scope r s m body <;> simp [edit]

/-- A target of two *different* sounds distinguishes all three scopes.
Whole replacement has a different length. The two edge edits can be
distinguished by counting occurrences of the original first sound. -/
theorem two_sound_test [DecidableEq α] {x z : α} (hx : x ≠ z)
    (body : List α) (a b : Scope) :
    edit a [x, z] body = edit b [x, z] body ↔ a = b := by
  constructor
  · intro he
    have hl := congrArg List.length he
    have hc := congrArg (List.count x) he
    cases a <;> cases b <;> first | rfl | simp [edit, Ne.symm hx] at hl hc
  · rintro rfl
    rfl

/-- For fixed site, marking and substitute, the readings agree on all
target lists exactly when they agree on a single two-sound test above.
The probe tests the list operations, with no claim of lexical licensing. -/
theorem readings_agree_iff [DecidableEq α] {x z : α} (hx : x ≠ z)
    (s : Site) (m : SubstituteMark) (body : List α) :
    (∀ original, substitute .skOrder s m original body =
      substitute .rajpopat s m original body) ↔
    substitute .skOrder s m [x, z] body = substitute .rajpopat s m [x, z] body := by
  refine ⟨fun h => h [x, z], ?_⟩
  intro he original
  by_cases hb : body = []
  · simp [substitute, hb]
  have hs : scope .skOrder s m body = scope .rajpopat s m body := by
    apply (two_sound_test hx body _ _).mp
    simpa [substitute, hb] using he
  simp only [substitute, hs]

theorem final_plain (r : Reading) (pre : List α) (x y : α) :
    substitute r .left .plain (pre ++ [x]) [y] = some (pre ++ [y]) := by
  simp [substitute, edit, scope]

/-- The left-hand ṅit exception works for arbitrarily long replacements. -/
theorem final_ngit (r : Reading) (pre : List α) (x : α) (body : List α) (hb : body ≠ []) :
    substitute r .left .«ṅit» (pre ++ [x]) body = some (pre ++ body) := by
  refine substitute_iff.mpr ⟨by simp, hb, ?_⟩
  simp [edit, scope]

theorem initial_plain (r : Reading) (rest : List α) (x y : α) :
    substitute r .rightAfterAblative .plain (x :: rest) [y] = some (y :: rest) := by
  simp [substitute, edit, scope]

/-- In both readings 1.1.55 overrides even 1.1.54 for an ordinary
multi-sound replacement, or a śit replacement of any positive length. -/
theorem whole (r : Reading) (s : Site) (m : SubstituteMark) (original body : List α)
    (ho : original ≠ []) (hb : body ≠ []) (hm : m ≠ .«ṅit»)
    (h : 1 < body.length ∨ m = .«śit») :
    substitute r s m original body = some body := by
  refine substitute_iff.mpr ⟨ho, hb, ?_⟩
  simp [edit, scope, hm, h]

/-- For a multi-sound right-hand ṅit substitute the disagreement
is visible on every target of length greater than one. -/
theorem right_ngit_distinct (original body : List α)
    (ho : 1 < original.length) (hb : 1 < body.length) :
    substitute .skOrder .right .«ṅit» original body ≠
      substitute .rajpopat .right .«ṅit» original body := by
  have no : original ≠ [] := List.length_pos_iff.mp (by omega)
  have nb : body ≠ [] := List.length_pos_iff.mp (by omega)
  have raj : substitute .rajpopat .right .«ṅit» original body = some body := by
    exact substitute_iff.mpr ⟨no, nb, by simp [scope, hb, edit]⟩
  rw [raj, Ne, substitute_iff]
  rintro ⟨_, _, he⟩
  have h := congrArg List.length he
  simp [scope, edit] at h
  omega

/-- In 6.3.97, ap following the stated ablative context gets initial ī. -/
theorem ap_initial (r : Reading) :
    substitute r .rightAfterAblative .plain ["a", "p"] ["ī"] = some ["ī", "p"] :=
  initial_plain r ["p"] "a" "ī"

/-- The ś of iŚ in 5.3.3 triggers replacement of all of idam. -/
theorem idam_whole (r : Reading) :
    substitute r .left .«śit» ["i", "d", "a", "m"] ["i"] = some ["i"] :=
  whole _ _ _ _ _ (by decide) (by decide) (by decide) (.inr rfl)

/-- Isolate the effect on tu in the optional 7.1.35 example. The first
string is the overprediction of the bare order without a special proviso. -/
theorem tatang_comparison :
    substitute .skOrder .right .«ṅit» ["t", "u"] ["t", "ā", "t"] =
        some ["t", "t", "ā", "t"] ∧
    substitute .rajpopat .right .«ṅit» ["t", "u"] ["t", "ā", "t"] =
        some ["t", "ā", "t"] := by decide

/-!
## The genitive in an instruction

G. Cardona, *Derivation and interpretation in Pāṇini's system*, §5.2.1,
https://sanskritlibrary.org/syntaxParis/papers/cardonaDer.pdf#page=35
explains the two genitives of 6.4.34. In this fragment the caller has
identified genitives, resolved the contextually bound ones, and supplied
the spans they denote. 1.1.49 supplies the relation for each remaining one.
-/

inductive Genitive (α : Type) where
  | bound (value : α)
  | unbound (value : α)
  deriving DecidableEq, Repr

def targets (terms : List (Genitive α)) : List α :=
  terms.filterMap fun
    | .unbound x => some x
    | .bound _ => none

theorem mem_targets_iff {terms : List (Genitive α)} {x : α} :
    x ∈ targets terms ↔ Genitive.unbound x ∈ terms := by
  rw [targets, List.mem_filterMap]
  constructor
  · rintro ⟨g, hg, he⟩
    cases g with
    | bound => contradiction
    | unbound => exact (Option.some.inj he) ▸ hg
  · exact fun h => ⟨.unbound x, h, rfl⟩

structure Span (α : Type) where
  before : List α
  here : List α
  after : List α
  deriving DecidableEq, Repr

/-- The entry point for a single replacement. Leave multiple targets
unresolved, since choosing one of them would require further information. -/
def onGenitive (r : Reading) (s : Site) (m : SubstituteMark)
    (terms : List (Genitive (Span α))) (body : List α) : Option (List α) :=
  match targets terms with
  | [t] => (substitute r s m t.here body).map fun result =>
      t.before ++ result ++ t.after
  | _ => none

theorem onGenitive_iff {r : Reading} {s : Site} {m : SubstituteMark}
    {terms : List (Genitive (Span α))} {body : List α} :
    onGenitive r s m terms body = some out ↔
      ∃ t result, targets terms = [t] ∧ substitute r s m t.here body = some result ∧
        out = t.before ++ result ++ t.after := by
  unfold onGenitive
  cases targets terms with
  | nil => simp
  | cons t rest =>
    cases rest with
    | cons => simp
    | nil =>
      cases he : substitute r s m t.here body <;> simp [he, eq_comm]

/-- The bound śāsaḥ denotes the entire root, the unbound upadhāyāḥ
the penultimate sound. Show only the intermediate step before retroflexion. -/
theorem sas_penultimate (r : Reading) :
    onGenitive r .left .plain
      [.bound ⟨[], ["ś", "ā", "s"], []⟩, .unbound ⟨["ś"], ["ā"], ["s"]⟩]
      ["i"] = some ["ś", "i", "s"] := by
  cases r <;> decide

/-!
## Choosing among sounds

1.1.50 calls for a nearest substitute. A ranking supplied by the caller
may encode the relevant kind of resemblance. Vasu discusses multiple
criteria at https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.50/.
We provide a concrete place comparison only for 1.1.48, where shortening
has already been prescribed. See the four shortenings in Vasu's commentary
at https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.48/.
-/

/-- Retain every minimizer of a natural-number dissimilarity score, in
the original order. Neither uniqueness nor an arbitrary tie break is assumed. -/
def nearest (score : α → Nat) (xs : List α) : List α :=
  xs.filter fun x => xs.all fun y => score x ≤ score y

theorem mem_nearest_iff {score : α → Nat} {xs : List α} {x : α} :
    x ∈ nearest score xs ↔ x ∈ xs ∧ ∀ y ∈ xs, score x ≤ score y := by
  simp [nearest, List.all_eq_true]

theorem nearest_nonempty (score : α → Nat) (xs : List α) (h : xs ≠ []) :
    ∃ x, x ∈ nearest score xs := by
  simp only [mem_nearest_iff]
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases he : xs = []
    · subst xs
      exact ⟨x, by simp⟩
    obtain ⟨y, hy, hm⟩ := ih he
    rcases Nat.le_total (score x) (score y) with xy | yx
    · refine ⟨x, List.mem_cons_self, ?_⟩
      rw [List.forall_mem_cons]
      exact ⟨Nat.le_refl _, fun z hz => Nat.le_trans xy (hm z hz)⟩
    · exact ⟨y, List.mem_cons_of_mem x hy, List.forall_mem_cons.mpr ⟨yx, hm⟩⟩

/-- The palatal or labial component shared by eC and its short correlate.
No full phonetic classification of other sounds is intended. -/
private def commonPlace : Sound → Option Bool
  | .e | .ai | .i => some true
  | .o | .au | .u => some false
  | _ => none

def shortenEC (x : Sound) : List Sound :=
  if x ∈ decode .e 4 then
    nearest (fun candidate => if commonPlace x = commonPlace candidate then 0 else 1) (decode .i 2)
  else []

/-- An exhaustive characterization over the 42 distinct table sounds. -/
theorem shortenEC_eq (x : Sound) :
    shortenEC x = if x = .e ∨ x = .ai then [.i]
                  else if x = .o ∨ x = .au then [.u] else [] := by
  cases x <;> decide

theorem shortenEC_unique (x : Sound) (hx : x ∈ decode .e 4) :
    ∃ candidate ∈ decode .i 2, shortenEC x = [candidate] := by
  have ec : decode .e 4 = [.e, .o, .ai, .au] := by decide
  simp [ec] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨.i, by decide, by decide⟩
  · exact ⟨.u, by decide, by decide⟩
  · exact ⟨.i, by decide, by decide⟩
  · exact ⟨.u, by decide, by decide⟩

/-!
## 1.1.51 ur aṇ raparaḥ

Adopt the reading including ḷ with l discussed by Vasu at
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.51/.
The substitute must be a single member of aṆ (first Ṇ). In particular
the rule does not attach r to an entire string beginning with a.
A caller using a richer alphabet supplies the base-sound projection
(including ā, ī, ū, ṝ under a, i, u, ṛ) and the consonants r and l.
-/

def rapara (base : α → Sound) (r l old : α) (body : List α) : List α :=
  match body with
  | [v] =>
    if base v ∈ decode .a 1 then
      if base old = .«ṛ» then [v, r]
      else if base old = .«ḷ» then [v, l]
      else [v]
    else [v]
  | other => other

theorem rapara_changed_iff (base : α → Sound) (r l old : α) (body : List α) :
    rapara base r l old body ≠ body ↔
      (base old = .«ṛ» ∨ base old = .«ḷ») ∧
      ∃ v, body = [v] ∧ base v ∈ decode .a 1 := by
  cases body with
  | nil => simp [rapara]
  | cons v tail =>
    cases tail with
    | cons => simp [rapara]
    | nil =>
      by_cases hv : base v ∈ decode .a 1
      · by_cases hr : base old = .«ṛ»
        · simp [rapara, hv, hr]
        · by_cases hl : base old = .«ḷ» <;> simp [rapara, hv, hr, hl]
      · simp [rapara, hv]

/-- For a single ordinary replacement in a left-hand target, determine
the extent of the edit from the prescribed sound, before supplying r/l.
Otherwise the two resulting sounds could spuriously trigger 1.1.55. -/
def finalWithLiquid (reading : Reading) (pre : List Sound) (old choice : Sound) : List Sound :=
  edit (scope reading .left .plain [choice]) (pre ++ [old]) (rapara id .r .l old [choice])

theorem liquid_placement (reading : Reading) (pre : List Sound) (choice : Sound)
    (hc : choice ∈ decode .a 1) :
    finalWithLiquid reading pre .«ṛ» choice = pre ++ [choice, .r] ∧
    finalWithLiquid reading pre .«ḷ» choice = pre ++ [choice, .l] := by
  simp [finalWithLiquid, scope, edit, rapara, hc]

theorem kr_to_kar (reading : Reading) :
    finalWithLiquid reading [.k] .«ṛ» .a = [.k, .a, .r] :=
  (liquid_placement reading [.k] .a (by decide)).1

-- coverage: 1.1.46 | edge_commute | Preidentified ṭit and kit augments at opposite host edges.
-- coverage: 1.1.47 | mit_iff | Regular mit after the last vowel, excluding exceptional placement in masj.
-- coverage: 1.1.48 | shortenEC_eq | Shortening already prescribed, with the literal eC and iK sounds.
-- coverage: 1.1.49 | mem_targets_iff | Interprets genitives given a prior analysis of contextual binding.
-- coverage: 1.1.50 | mem_nearest_iff | All minimizers of a supplied dissimilarity score, instantiated for shortening.
-- coverage: 1.1.51 | liquid_placement | Single first-aṆ substitute, using the reading including ḷ and l.
-- coverage: 1.1.52 | final_plain | Unmarked single sound in a left-hand target.
-- coverage: 1.1.53 | final_ngit | Positive-length ṅit in a left-hand target, under both readings.
-- coverage: 1.1.54 | initial_plain | Single plain substitute after an ablative context.
-- coverage: 1.1.55 | whole | Multiple sounds or śit without ṅit, excluding lopa.
end Panini.Substitution
