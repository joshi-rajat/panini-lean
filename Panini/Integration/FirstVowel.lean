import Panini.Batch.B127
import Panini.Batch.B128
import Panini.Fruit

/-!
# The first vowel at an am boundary

This comparison separates the morphological choice of am from the sound
operation on an already selected ending. Fruit supplies a neuter nominative
singular derivation, including su → am under 7.1.24. B128 has only masculine
and feminine tags. We prove that *both* settings yield the same ordinary
local replacement, without assigning either gender to the neuter stem.
B127 supplies the two-input, one-output junction. Its span counts refer to
that representation, not to individual letters in the opaque base.

The scope is the simple vowel series with short and long quantities, no
pluta, no accent and no Vedic alternatives. The comparisons of am retention
range over a, i, u. B128 defers short ṛ before am to other stem operations.
For phala + am and its relation to the ordinary long replacement see
https://sanskritvidya.com/hi/panini/6/1/107 . For the internal short-a
case see https://sanskritvidya.com/panini/6/1/97 .
-/

namespace Panini.Integration.FirstVowel

open Batch.B127 Batch.B128

/-- Translate the SLP1 vowels and m used in B128's local outputs here.
Other characters pass through. The IAST base never passes through this map. -/
def render (xs : Segments) : String :=
  String.mk (xs.map fun c => match c with
    | 'A' => 'ā' | 'I' => 'ī' | 'U' => 'ū' | 'f' => 'ṛ' | 'F' => 'ṝ' | x => x)

def asVowel : Series → Qty → V
  | .a, .short => .a
  | .a, .long => .aa
  | .i, .short => .i
  | .i, .long => .ii
  | .u, .short => .u
  | .u, .long => .uu
  | .r, .short => .r
  | .r, .long => .rr

def asQuantity : Qty → Quantity
  | .short => .short
  | .long => .long

theorem vowel_spellings (x : Series) (q : Qty) :
    render [vocalic x q] = (asVowel x q).text := by
  cases x <;> cases q <;> rfl

/-- Keep the final m outside the two-vowel span. -/
def amJunction (base : String) (x : Series) (q : Qty) : Junction :=
  ⟨[base], (asVowel x q).text, "a", ["m"]⟩

/-- Run B128 on the local suffix only, then restore the opaque IAST base. -/
def amForms (base : String) (x : Series) (q : Qty) (g : Gender) : List String :=
  (nominal x q .am g .ordinary).map fun ys => base ++ render ys

-- coverage: 6.1.84 | am_joint | At a supplied am boundary after either length of a, i or u, two vowel spans become one and m survives.
-- connects: Panini.Batch.B127 | Panini.Batch.B128 | am_joint | Compare the actual ordinary am forms with replacement of the two spans by the left vowel.
theorem am_joint (base : String) (x : Series) (hx : x ≠ .r) (q : Qty) (g : Gender) :
    let j := amJunction base x q
    String.join j.source = base ++ render (vocalic x q :: Sup.am.letters) ∧
    (j.surface j.left).length + 1 = j.source.length ∧
    amForms base x q g = [String.join (j.surface j.left)] := by
  dsimp only
  refine ⟨?_, (jointReplacement _ _).1, ?_⟩
  · cases x <;> cases q <;> simp [amJunction, Junction.source, String.join,
      asVowel, V.text, Sup.letters, vocalic, render, String.append_assoc] <;> rfl
  · rw [amForms, am_keeps_quantity x hx q g]
    cases x <;> cases q <;> simp [amJunction, Junction.surface, String.join,
      asVowel, V.text, vocalic, render, String.append_assoc] <;> rfl

/-- A stronger test than counting the final m. Both the input and output
of the last operation must coincide with the states in a checked trace. -/
-- coverage: 7.1.24 | checked_singular_agreement | The checked neuter singular trace supplies am after su before the final contraction.
-- coverage: 6.1.107 | checked_singular_agreement | Every complete Fruit singular trace agrees with ordinary am retention for either B128 gender setting.
-- connects: Panini.Fruit | Panini.Batch.B127 | checked_singular_agreement | The actual before and after states are the source and single-span surface of a B127 junction.
-- connects: Panini.Fruit | Panini.Batch.B128 | checked_singular_agreement | Both B128 am branches yield the surface of the actual final Fruit step with arbitrary base.
theorem checked_singular_agreement (base : String) (g : Gender) {xs : Fruit.Trace}
    (h : Fruit.complete (Fruit.start .singular) xs = true) :
    let j := amJunction base .a .short
    ∃ prior final,
      xs = [(.attach, {ending := .su}), (.replaceSu, prior), (.keepFirst, final)] ∧
      prior.ending = .am ∧ Fruit.step prior = some (.keepFirst, final) ∧
      String.join j.source = base ++ prior.tail ∧
      String.join (j.surface j.left) = base ++ final.tail ∧
      amForms base .a .short g = [base ++ final.tail] ∧
      base ++ final.tail = Fruit.form base .singular := by
  dsimp only
  rw [(Fruit.complete_iff .singular xs).mp h, Fruit.singular_steps]
  have hjoin := am_joint base .a (by decide) .short g
  let prior : Fruit.State := {ending := .am}
  let final : Fruit.State := {ending := .m}
  have hs : String.join ((amJunction base .a .short).surface
      (amJunction base .a .short).left) = base ++ final.tail := by
    change String.join [base, "a", "m"] = base ++ "am"
    simp [String.join, String.append_assoc]
  exact ⟨prior, final, rfl, rfl, rfl, hjoin.1, hs, hjoin.2.2.trans (congrArg (fun y => [y]) hs), rfl⟩

/-- The guard is Fruit's own short-a stem check. It cannot establish lexical
class or neuter gender. These are still supplied premises of the fragment. -/
theorem guarded_singular {stem base : String} (h : Fruit.base? stem = some base) (g : Gender) :
    (Fruit.derive? stem 1).toList = amForms base .a .short g := by
  obtain ⟨_, _, _, _, _, _, _, ha, hf⟩ :=
    checked_singular_agreement base g (Fruit.trace_complete .singular)
  rw [(Fruit.derive_iff h 1 .singular).mpr rfl, ha, hf]
  rfl

/-- An accepted stem has exactly the opaque left context and short a
that the boundary calculation assumes. -/
theorem recover_stem {stem base : String} (h : Fruit.base? stem = some base) :
    stem = base ++ "a" := by
  unfold Fruit.base? at h
  split at h
  · rename_i rest hr
    split at h
    · contradiction
    · have hb := Option.some.inj h
      subst base
      have hs := congrArg List.reverse hr
      rw [List.reverse_reverse, List.reverse_cons] at hs
      exact congrArg String.mk hs
  · contradiction

/-- The source word and the trace-selected output agree with the two
independent calculations for an arbitrary accepted stem. -/
-- connects: Panini.Fruit | Panini.Batch.B127 | guarded_trace_surface | Join the actual accepted stem to am and compare the final surface to the last state of any valid singular trace.
-- connects: Panini.Fruit | Panini.Batch.B128 | guarded_trace_surface | The list of ordinary am surfaces equals the singleton selected from the validated trace for any accepted stem.
theorem guarded_trace_surface {stem base : String} (h : Fruit.base? stem = some base)
    {xs : Fruit.Trace} (hc : Fruit.complete (Fruit.start .singular) xs = true) (g : Gender) :
    let j := amJunction base .a .short
    let last := xs.getLast?.map fun step => base ++ step.2.tail
    String.join j.source = stem ++ "am" ∧
    last = some (String.join (j.surface j.left)) ∧
    last.toList = amForms base .a .short g ∧ last = Fruit.derive? stem 1 := by
  obtain ⟨_, _, hxs, _, _, _, hs, ha, hf⟩ := checked_singular_agreement base g hc
  dsimp only
  constructor
  · rw [recover_stem h]
    change String.join [base, "a", "a", "m"] = base ++ "a" ++ "am"
    simp [String.join, String.append_assoc]
  · rw [hxs, hs, ha, (Fruit.derive_iff h 1 .singular).mpr rfl, ← hf]
    exact ⟨rfl, rfl, rfl⟩

/-!
## Where ordinary vowel operations agree and where they do not

For plain a/ā on the left and a simple vowel on the right, B127's external
grade alternatives and B128's homogeneous merger have complementary
domains. A raw two-vowel sequence from B128 means no contraction at this
step. A list of zero B127 alternatives means no proposal. Neither is a
license to keep the two vowels as the final pronunciation.
-/

-- coverage: 6.1.87 | plain_split | For external a or ā before both quantities of i, u and ṛ the grade spans are e, o and ar. Before a or ā there is no grade proposal.
-- coverage: 6.1.101 | plain_split | With a or ā on the left, exactly the simple vowels without an external grade proposal contract to long ā in the homogeneous step.
-- connects: Panini.Batch.B127 | Panini.Batch.B128 | plain_split | On the simple-vowel inventory the nonempty external grade proposals coincide exactly with uncontracted pairs under homogeneous.
theorem plain_split (q : Qty) (x : Series) (n : Qty) :
    let choices := alternatives (.pada (asQuantity q)) (.plain (asVowel x n))
    let merged := homogeneous [] .a q x n []
    choices = (match x with
      | .a => [] | .i => ["e"] | .u => ["o"] | .r => ["ar"]) ∧
    (choices = [] ↔ render merged = V.aa.text) ∧
    (choices ≠ [] ↔ merged = [vocalic .a q, vocalic x n]) := by
  cases q <;> cases x <;> cases n <;> decide

-- coverage: 6.1.97 | internal_overlap_iff | Internal short a followed by short a is the only overlap of the two local contractions with left a or ā and a simple right vowel.
-- connects: Panini.Batch.B127 | Panini.Batch.B128 | internal_overlap_iff | B127's internal plain alternative and B128's homogeneous contraction both fire exactly on short a plus short a.
theorem internal_overlap_iff (q : Qty) (x : Series) (n : Qty) :
    (alternatives (.internal (asQuantity q)) (.plain (asVowel x n)) ≠ [] ∧
      (homogeneous [] .a q x n []).length = 1) ↔
      q = .short ∧ x = .a ∧ n = .short := by
  cases q <;> cases x <;> cases n <;> decide

/-- With am, a blind homogeneous step gives the expected string only for ā.
In particular the unmatched i and u series still have an extra a. -/
theorem blind_merger_iff (x : Series) (hx : x ≠ .r) (q : Qty) (g : Gender) :
    [homogeneous [] x q .a .short ['m']] = nominal x q .am g .ordinary ↔
      x = .a ∧ q = .long := by
  rw [am_keeps_quantity x hx q g]
  cases x <;> cases q <;> decide

/-- The candidate that lengthens the first vowel differs from the ordinary
am operation exactly on the short inputs, including i and u. -/
theorem first_long_iff (x : Series) (hx : x ≠ .r) (q : Qty) (g : Gender) :
    [firstLong x .am g] = nominal x q .am g .ordinary ↔ q = .long := by
  rw [am_keeps_quantity x hx q g]
  cases x <;> cases q <;> cases g <;> decide

/-- Treating the ending as a bare a followed by m loses information.
B127 can recover the spelling for short a from its internal rule. It
offers no plain output after ā at this boundary. -/
-- connects: Panini.Batch.B127 | Panini.Batch.B128 | internal_am_iff | The plain internal spelling and the ordinary am spelling agree precisely on short a among the two a lengths.
theorem internal_am_iff (base : String) (q : Qty) (g : Gender) :
    realize base (.internal (asQuantity q)) (.plain .a) "m" = amForms base .a q g ↔
      q = .short := by
  rw [amForms, am_keeps_quantity _ (by decide)]
  cases q
  · change [String.join [base, "a", "m"]] = [base ++ "am"] ↔ Qty.short = .short
    simp [String.join, String.append_assoc]
  · change [] = [base ++ "ām"] ↔ Qty.long = .short
    simp

/-- Deliberately unguarded alternative generator for a + am. It unions
the plain internal and homogeneous candidates at one boundary. -/
def unchecked (base : String) : List String :=
  realize base (.internal .short) (.plain .a) "m" ++
    [base ++ render (homogeneous [] .a .short .a .short ['m'])]

-- connects: Panini.Fruit | Panini.Batch.B128 | extra_long_candidate | Naively allowing homogeneous contraction after the short-a stem introduces an extra long-vowel form rejected by Fruit.
-- connects: Panini.Fruit | Panini.Batch.B127 | extra_long_candidate | The unguarded combination includes B127's correct internal spelling plus a second incorrect alternative for every accepted stem.
theorem extra_long_candidate {stem base : String} (h : Fruit.base? stem = some base) :
    unchecked base = (Fruit.derive? stem 1).toList ++ [base ++ "ām"] ∧
    base ++ "ām" ∉ (Fruit.derive? stem 1).toList := by
  constructor
  · have he : realize base (.internal .short) (.plain .a) "m" =
        amForms base .a .short .masc := (internal_am_iff base .short .masc).mpr rfl
    rw [unchecked, he, guarded_singular h .masc]
    rfl
  · rw [(Fruit.derive_iff h 1 .singular).mpr rfl, (Fruit.endings base).1]
    simp
    intro he
    have hd := congrArg String.data he
    rw [String.data_append, String.data_append] at hd
    exact (by decide : "ām".data ≠ "am".data) (List.append_cancel_left hd)

theorem controls :
    unchecked "phal" = ["phalam", "phalām"] ∧
    Fruit.derive? "phala" 1 = some "phalam" ∧
    amForms "phal" .a .short .fem = ["phalam"] ∧
    amForms "" .i .short .masc = ["im"] ∧
    amForms "" .i .long .fem = ["īm"] ∧
    amForms "" .u .short .masc = ["um"] ∧
    amForms "" .u .long .fem = ["ūm"] ∧
    render (homogeneous [] .u .short .a .short ['m']) = "uam" ∧
    render (firstLong .i .am .masc) = "īm" ∧
    amForms "" .r .short .masc = ["ṛam"] := by decide

end Panini.Integration.FirstVowel
