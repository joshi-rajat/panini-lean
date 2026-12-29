import Std

/-!
# Personal endings from 3.4.88 through 3.4.107

An executable, local model of the two padas in the usual three-by-three order.
The input is the regular tiṅ inventory with its markers removed. We distinguish
a termination, its initial augment and the feature of the whole substituted
affix. The output is a sequence of phonemes at the morphological stage. In
particular ā + ai, jh and the s clusters have *not* undergone further changes.

The model omits stem selection, exceptional person exchanges in the Veda,
external sandhi, accent realization and all later operations, including 3.4.108
on jhi. A choice in leṭ expresses a local alternative, with no claim that
every resulting combination is attested for a particular root.

Sources: Pāṇini, [3.4.78–107](https://ashtadhyayi.github.io/suutra/3.4/),
and the Kāśikā and Nyāsa ad loc. in the
[Sanskrit Documents collection](https://sanskritdocuments.org/learning_tools/ashtadhyayi/).
See also [the tiṅ matrix](https://web.stanford.edu/~kiparsky/Papers/hyderabad.pdf),
example 119. Specific interpretive choices are documented below.
-/

namespace Panini.Batch.B062

inductive Pada where
  | para | atma
  deriving DecidableEq, Repr

inductive Person where
  | prathama | madhyama | uttama
  deriving DecidableEq, Repr

inductive Number where
  | sg | du | pl
  deriving DecidableEq, Repr

/-- Doubled vowels are long. Aspirates and ai are single sounds. -/
inductive Sound where
  | a | aa | i | ii | u | e | ai | t | th | dh | jh | s | n | m | v | h | r | y
  deriving DecidableEq, Repr

abbrev Sounds := List Sound

/-- Split before the last vowel (the beginning of ṭi). -/
structure Ending where
  front : Sounds
  ti : Sounds
  deriving DecidableEq, Repr

def ting : Pada → Person → Number → Ending
  | .para, .prathama, .sg => ⟨[.t], [.i]⟩
  | .para, .prathama, .du => ⟨[.t], [.a, .s]⟩
  | .para, .prathama, .pl => ⟨[.jh], [.i]⟩
  | .para, .madhyama, .sg => ⟨[.s], [.i]⟩
  | .para, .madhyama, .du => ⟨[.th], [.a, .s]⟩
  | .para, .madhyama, .pl => ⟨[.th], [.a]⟩
  | .para, .uttama, .sg => ⟨[.m], [.i]⟩
  | .para, .uttama, .du => ⟨[.v], [.a, .s]⟩
  | .para, .uttama, .pl => ⟨[.m], [.a, .s]⟩
  | .atma, .prathama, .sg => ⟨[.t], [.a]⟩
  | .atma, .prathama, .du => ⟨[.aa, .t], [.aa, .m]⟩
  | .atma, .prathama, .pl => ⟨[.jh], [.a]⟩
  | .atma, .madhyama, .sg => ⟨[.th], [.aa, .s]⟩
  | .atma, .madhyama, .du => ⟨[.aa, .th], [.aa, .m]⟩
  | .atma, .madhyama, .pl => ⟨[.dh, .v], [.a, .m]⟩
  | .atma, .uttama, .sg => ⟨[], [.i]⟩
  | .atma, .uttama, .du => ⟨[.v, .a, .h], [.i]⟩
  | .atma, .uttama, .pl => ⟨[.m, .a, .h], [.i]⟩

def raw (d : Pada) (p : Person) (n : Number) : Sounds :=
  (ting d p n).front ++ (ting d p n).ti

/-- 3.4.79–80 supply an e-final middle form for both loṭ and leṭ.
In the thās → se exception even the material preceding e changes. -/
def beforeE (p : Person) (n : Number) : Sounds :=
  if raw .atma p n = [.th, .aa, .s] then [.s] else (ting .atma p n).front

def middleE (p : Person) (n : Number) : Sounds := beforeE p n ++ [.e]

/-- A local change confined to a suffix-final sound. -/
def changeLast (old : Sound) (replacement xs : Sounds) : Sounds :=
  if xs.getLast? = some old then xs.dropLast ++ replacement else xs

theorem changeLast_hit (x : Sound) (ys xs : Sounds) :
    changeLast x ys (xs ++ [x]) = xs ++ ys := by
  simp [changeLast]

theorem changeLast_miss (x z : Sound) (h : z ≠ x) (ys xs : Sounds) :
    changeLast x ys (xs ++ [z]) = xs ++ [z] := by
  simp [changeLast, h]

/-! ## Leṭ and the shared lopa operations

The Kāśikā [on 3.4.95](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.95.htm)
distinguishes the ā of the two dual endings from āṭ. The first change excludes
the optional second change [in 3.4.96](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.96.htm).
For the two deletions see [3.4.97](https://sanskritdictionary.com/panini/3-4-97)
and [3.4.98](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.98.htm).
-/

/-- Final s is handled before i, so the s exposed in si → s is never
reconsidered. The choices become fixed for the ṅit layer below. -/
def elide (omitI omitS : Bool) (d : Pada) (p : Person) (xs : Sounds) : Sounds :=
  let ys := if omitS && p == .uttama then changeLast .s [] xs else xs
  if omitI && d == .para then changeLast .i [] ys else ys

def subjPara (omitI omitS : Bool) (p : Person) (n : Number) : Sounds :=
  elide omitI omitS .para p (raw .para p n)

def subjAtma (raiseE : Bool) (p : Person) (n : Number) : Sounds :=
  match middleE p n with
  | .aa :: rest => .ai :: rest
  | xs => if raiseE then changeLast .e [.ai] xs else xs

def initialA (long : Bool) : Sound := if long then .aa else .a

def subjunctive (long raiseE omitI omitS : Bool) (d : Pada) (p : Person) (n : Number) :
    Sounds :=
  initialA long :: (match d with
    | .para => subjPara omitI omitS p n
    | .atma => subjAtma raiseE p n)

-- coverage: 3.4.94 | subjunctive_augments | In every regular tiṅ slot the two initial augments differ in length and leave the same nonempty termination.
theorem subjunctive_augments (e i s : Bool) (d : Pada) (p : Person) (n : Number) :
    ∃ xs : Sounds, xs ≠ [] ∧
      subjunctive false e i s d p n = .a :: xs ∧
      subjunctive true e i s d p n = .aa :: xs := by
  cases d with
  | para =>
    refine ⟨subjPara i s p n, ?_, rfl, rfl⟩
    cases p <;> cases n <;> cases i <;> cases s <;> decide
  | atma =>
    refine ⟨subjAtma e p n, ?_, rfl, rfl⟩
    cases p <;> cases n <;> cases e <;> decide

-- coverage: 3.4.95 | dual_ai | In leṭ āte and āthe change their own ā alone, retaining e and preserving the distinct augment.
theorem dual_ai (long e i s : Bool) :
    subjunctive long e i s .atma .prathama .du = [initialA long, .ai, .t, .e] ∧
    subjunctive long e i s .atma .madhyama .du = [initialA long, .ai, .th, .e] :=
  ⟨rfl, rfl⟩

-- coverage: 3.4.96 | optional_e_exact | In the nine middle endings the optional change of e to ai acts precisely outside the two ā-initial duals.
theorem optional_e_exact (p : Person) (n : Number) :
    (subjAtma false p n ≠ subjAtma true p n ↔ n ≠ .du ∨ p = .uttama) ∧
    (subjAtma false p n ≠ subjAtma true p n →
      subjAtma false p n = middleE p n ∧
      subjAtma true p n = beforeE p n ++ [.ai]) := by
  cases p <;> cases n <;> decide

-- coverage: 3.4.97 | optional_i_exact | The leṭ final i choice changes just tip, sip, mip and jhi, independently of the s choice.
theorem optional_i_exact (s : Bool) (p : Person) (n : Number) :
    (subjPara true s p n ≠ subjPara false s p n ↔
      n = .sg ∨ (p = .prathama ∧ n = .pl)) ∧
    (subjPara true s p n ≠ subjPara false s p n →
      subjPara false s p n = subjPara true s p n ++ [.i]) := by
  cases s <;> cases p <;> cases n <;> decide

-- coverage: 3.4.98 | optional_s_exact | Only uttama dual and plural allow removal of final s in the regular parasmaipada leṭ grid.
theorem optional_s_exact (i : Bool) (p : Person) (n : Number) :
    (subjPara i true p n ≠ subjPara i false p n ↔ p = .uttama ∧ n ≠ .sg) ∧
    (subjPara i true p n ≠ subjPara i false p n →
      subjPara i false p n = subjPara i true p n ++ [.s]) := by
  cases i <;> cases p <;> cases n <;> decide

theorem subjunctive_middle_immune (long e i s : Bool) (p : Person) (n : Number) :
    subjunctive long e i s .atma p n = subjunctive long e false false .atma p n := rfl

/-! ## The regular ṅit operations

See [3.4.99](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.99.htm),
[3.4.100](https://sanskritdictionary.com/panini/3-4-100) and
[3.4.101](https://jyotisha.vedicreader.com/v/s/3.4.101).
We give the whole ending substitutions precedence over final deletion.
In particular mi becomes am, preserving short a.
-/

def substituteFour : Sounds → Sounds
  | [.t, .a, .s] => [.t, .aa, .m]
  | [.th, .a, .s] => [.t, .a, .m]
  | [.th, .a] => [.t, .a]
  | [.m, .i] => [.a, .m]
  | xs => xs

def secondary (d : Pada) (p : Person) (n : Number) : Sounds :=
  let xs := raw d p n
  elide true true d p (if d = .para then substituteFour xs else xs)

-- coverage: 3.4.99 | secondary_s | The ṅit layer fixes vas and mas to the s-deleted leṭ variants, excluding both retained alternatives.
theorem secondary_s (n : Number) (hn : n ≠ .sg) :
    secondary .para .uttama n = subjPara false true .uttama n ∧
    secondary .para .uttama n ++ [.s] = raw .para .uttama n ∧
    secondary .para .uttama n ≠ subjPara false false .uttama n := by
  cases n <;> first | contradiction | decide

-- coverage: 3.4.100 | secondary_i | At the regular ṅit layer ti and si lose i while all three uttama middle endings retain it.
theorem secondary_i (n : Number) :
    secondary .para .prathama .sg = [.t] ∧
    secondary .para .madhyama .sg = [.s] ∧
    secondary .atma .uttama n = (ting .atma .uttama n).front ++ [.i] := by
  cases n <;> decide

-- coverage: 3.4.101 | four_in_order | All four whole parasmaipada substitutions in the ṅit layer survive the two final deletion operations.
theorem four_in_order :
    secondary .para .prathama .du = [.t, .aa, .m] ∧
    secondary .para .madhyama .du = [.t, .a, .m] ∧
    secondary .para .madhyama .pl = [.t, .a] ∧
    secondary .para .uttama .sg = [.a, .m] := by decide

/-! ## Loṭ

[3.4.85](https://jyotisha.vedicreader.com/v/s/3.4.85) supplies the limited
laṅ analogy. The independent hi and ni replacements escape both i → u and
deletion. The [Kāśikā on 3.4.88](https://jyotisha.vedicreader.com/v/s/3.4.88)
makes the *marker* optional. For the overrides see
[3.4.89](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.89.htm),
[3.4.90](https://sanskritdictionary.com/panini/3-4-90),
[3.4.91](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.91.htm),
[3.4.92](https://vedicreader.com/v/s/3.4.92) and
[3.4.93](https://brijs.github.io/ashtadhyayi-explorer/sutra/3.4.93/).
-/

inductive Register where
  | ordinary
  | vedic (retainP : Bool)
  deriving DecidableEq, Repr

def lotPara (p : Person) (n : Number) : Sounds :=
  match raw .para p n with
  | [.s, .i] => [.h, .i]
  | [.m, .i] => [.n, .i]
  | xs => if xs.getLast? = some .i then changeLast .i [.u] xs else secondary .para p n

def lotAtma (p : Person) (n : Number) : Sounds :=
  let replacement : Sounds :=
    if p = .uttama then [.ai] else
      match (beforeE p n).getLast? with
      | some .s => [.v, .a]
      | some .v => [.a, .m]
      | _ => [.aa, .m]
  changeLast .e replacement (middleE p n)

structure Imperative where
  augment : Sounds
  body : Sounds
  pit : Bool
  deriving DecidableEq, Repr

def imperative (r : Register) (d : Pada) (p : Person) (n : Number) : Imperative :=
  let pit := match p, d, n with
    | .uttama, _, _ => true
    | .prathama, .para, .sg => true
    | .madhyama, .para, .sg =>
      match r with
      | .ordinary => false
      | .vedic keep => keep
    | _, _, _ => false
  ⟨if p = .uttama then [.aa] else [],
    if d = .para then lotPara p n else lotAtma p n, pit⟩

-- coverage: 3.4.88 | vedic_hi | In second singular parasmaipada loṭ both Vedic marker choices preserve hi, while ordinary hi is apit.
theorem vedic_hi (keep : Bool) :
    imperative (.vedic keep) .para .madhyama .sg = ⟨[], [.h, .i], keep⟩ ∧
    imperative .ordinary .para .madhyama .sg = ⟨[], [.h, .i], false⟩ :=
  ⟨rfl, rfl⟩

theorem vedic_marker_local (d : Pada) (p : Person) (n : Number) :
    (imperative (.vedic true) d p n ≠ imperative .ordinary d p n) ↔
    d = .para ∧ p = .madhyama ∧ n = .sg := by
  cases d <;> cases p <;> cases n <;> decide

-- coverage: 3.4.89 | imperative_ni | In loṭ the mi slot gives ā plus ni with its i intact, contrasting with secondary am.
theorem imperative_ni (r : Register) :
    imperative r .para .uttama .sg = ⟨[.aa], [.n, .i], true⟩ ∧
    secondary .para .uttama .sg = [.a, .m] :=
  ⟨rfl, rfl⟩

/-- The shared loṭ/laṅ results occupy exactly five parasmaipada slots.
The mi exception is thereby separated from both other uttama endings. -/
theorem agreement_with_secondary (p : Person) (n : Number) :
    lotPara p n = secondary .para p n ↔
      n = .du ∨ (n = .pl ∧ p ≠ .prathama) := by
  cases p <;> cases n <;> decide

-- coverage: 3.4.90 | imperative_default | The e to ām change in the regular loṭ middle grid survives exactly in prathama and madhyama dual.
theorem imperative_default (p : Person) (n : Number) :
    lotAtma p n = beforeE p n ++ [.aa, .m] ↔
    p = .prathama ∨ (p = .madhyama ∧ n = .du) := by
  cases p <;> cases n <;> decide

-- coverage: 3.4.91 | imperative_sv | In middle loṭ se and dhve give sva and dhvam, with the intervening dual retaining the default ām.
theorem imperative_sv :
    middleE .madhyama .sg = [.s, .e] ∧ lotAtma .madhyama .sg = [.s, .v, .a] ∧
    lotAtma .madhyama .du = [.aa, .th, .aa, .m] ∧
    middleE .madhyama .pl = [.dh, .v, .e] ∧ lotAtma .madhyama .pl = [.dh, .v, .a, .m] := by
  decide

-- coverage: 3.4.92 | imperative_uttama | In either pada exactly the uttama loṭ row receives initial ā, and all six such endings are pit.
theorem imperative_uttama (r : Register) (d : Pada) (p : Person) (n : Number) :
    ((imperative r d p n).augment = [.aa] ↔ p = .uttama) ∧
    (p = .uttama → (imperative r d p n).pit = true) := by
  cases p <;> simp [imperative]

-- coverage: 3.4.93 | imperative_ai | Exactly uttama in the loṭ middle grid changes its suffixal e to ai, leaving the preceding segment intact.
theorem imperative_ai (p : Person) (n : Number) :
    lotAtma p n = beforeE p n ++ [.ai] ↔ p = .uttama := by
  cases p <;> cases n <;> decide

/-! ## Liṅ

The general [sīyuṭ](https://brijs.github.io/ashtadhyayi-explorer/sutra/3.4.102/)
gives way to yāsuṭ in parasmaipada. Following the Kāśikā on
[3.4.103](https://jyotisha.vedicreader.com/v/s/3.4.103) and
[3.4.104](https://vedicreader.com/v/s/3.4.104), udātta concerns the augment,
while the special ṅit/kit treatment concerns the affix as a whole. We track
only markers supplied here. For the two middle replacements see
[3.4.105](https://brijs.github.io/ashtadhyayi-explorer/sutra/3.4.105/) and
[3.4.106](https://brijs.github.io/ashtadhyayi-explorer/sutra/3.4.106/).
The [Kāśikā on 3.4.107](https://jyotisha.vedicreader.com/v/s/3.4.107)
places suṭ on the consonant, including the internal consonants of the duals.
-/

inductive Sense where
  | potential | benediction
  deriving DecidableEq, Repr

inductive Mark where
  | ng | k
  deriving DecidableEq, Repr

def lingBase (d : Pada) (p : Person) (n : Number) : Sounds :=
  let base := secondary d p n
  match d, base with
  | .atma, [.jh, .a] => [.r, .a, .n]
  | .atma, [.i] => [.a]
  | _, xs => xs

def sut (xs : Sounds) : Sounds :=
  xs.flatMap fun c => if c = .t ∨ c = .th then [.s, c] else [c]

structure Optative where
  augment : Sounds
  highAugment : Bool
  affixMark : Option Mark
  body : Sounds
  deriving DecidableEq, Repr

def Optative.sounds (o : Optative) : Sounds := o.augment ++ o.body

def ling (sense : Sense) (d : Pada) (p : Person) (n : Number) : Optative :=
  let body := sut (lingBase d p n)
  match d with
  | .atma => ⟨[.s, .ii, .y], false, none, body⟩
  | .para => ⟨[.y, .aa, .s], true,
      some (if sense = .benediction then .k else .ng), body⟩

-- coverage: 3.4.102 | siyu_exact | The initial three sounds of either liṅ are sīy exactly in ātmanepada, including where suṭ also applies.
theorem siyu_exact (sense : Sense) (d : Pada) (p : Person) (n : Number) :
    (ling sense d p n).sounds.take 3 = [.s, .ii, .y] ↔ d = .atma := by
  cases d
  · exact iff_of_false (by intro h; cases h) (by intro h; cases h)
  · exact iff_of_true rfl rfl

-- coverage: 3.4.103 | yasu_potential | Potential parasmaipada liṅ prepends accented yās to the suṭ-processed secondary ending and treats the affix as ṅit.
theorem yasu_potential (p : Person) (n : Number) :
    (ling .potential .para p n).sounds = [.y, .aa, .s] ++ sut (secondary .para p n) ∧
    (ling .potential .para p n).highAugment = true ∧
    (ling .potential .para p n).affixMark = some .ng := by
  cases p <;> cases n <;> decide

-- coverage: 3.4.104 | benediction_override | Benediction changes the parasmaipada affix marker to k, keeps the same accented augment and leaves the middle model untouched.
theorem benediction_override (p : Person) (n : Number) :
    (ling .benediction .para p n).affixMark = some .k ∧
    (ling .benediction .para p n).highAugment = true ∧
    (ling .benediction .para p n).sounds = (ling .potential .para p n).sounds ∧
    ling .benediction .atma p n = ling .potential .atma p n :=
  ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 3.4.105 | jha_to_ran | In either middle liṅ the whole jha ending yields ran, which occurs in no other middle slot.
theorem jha_to_ran (sense : Sense) (p : Person) (n : Number) :
    (ling sense .atma p n).body = [.r, .a, .n] ↔ raw .atma p n = [.jh, .a] := by
  change sut (lingBase .atma p n) = _ ↔ _
  cases p <;> cases n <;> decide

-- coverage: 3.4.106 | it_to_a | The entire iṭ ending alone becomes short a in middle liṅ, excluding the final i of vahi and mahi.
theorem it_to_a (sense : Sense) (p : Person) (n : Number) :
    (ling sense .atma p n).body = [.a] ↔ raw .atma p n = [.i] := by
  change sut (lingBase .atma p n) = _ ↔ _
  cases p <;> cases n <;> decide

-- coverage: 3.4.107 | sut_inside | In a liṅ ending suṭ inserts s directly before t or th even after an internal vowel, without replacing the initial augment.
theorem sut_inside (left right : Sounds) (c : Sound) (hc : c = .t ∨ c = .th) :
    sut (left ++ c :: right) = sut left ++ .s :: c :: sut right := by
  simp [sut, List.flatMap_append, hc]

theorem sut_coexistence (sense : Sense) :
    (ling sense .atma .prathama .du).sounds = [.s, .ii, .y, .aa, .s, .t, .aa, .m] ∧
    (ling sense .atma .madhyama .du).sounds = [.s, .ii, .y, .aa, .s, .th, .aa, .m] ∧
    (ling sense .atma .madhyama .pl).sounds = [.s, .ii, .y, .dh, .v, .a, .m] ∧
    (ling sense .para .prathama .sg).sounds = [.y, .aa, .s, .s, .t] :=
  ⟨rfl, rfl, rfl, rfl⟩

end Panini.Batch.B062
