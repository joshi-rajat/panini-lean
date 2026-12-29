import Panini.Batch.B021
import Panini.Batch.B022
import Panini.Batch.B023
import Panini.Batch.B134
import Panini.Batch.B137
import Panini.Batch.B138
import Panini.Grammar.Phonemes

/-!
# Primary pitch after selection and ordering of the members

The input supplies eligible subantas and their semantic analysis, lexical
keys in IAST and one genuine lexical peak in each member. We work on the
two stems before junction and inflection, with no dependent svarita or
phonetic realization. Counts are per member. In particular, adjacent
vowels at a member boundary have not yet fused. A first member with no
lexical peak is outside the domain. The accent pass composes the default
and retention of B134 with the specified local override in B137, assuming
no other independent accent rule applies. It is not a global resolver.

Positions in a complete accent are one-based over the two members.
The local pitches in B137 are zero-based and typed by member width.
The optional concrete focus uses separate SLP1 codes validated against
the IAST keys. The Phonemes inventory is required only for this step.

Kāśikā readings and examples follow the project's numbering. In the
Sanskrit Documents display some page numbers differ by one from the
numbers in the commentary.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.53.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.54.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.55.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.223.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.62.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.63.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.72.htm
-/

namespace Panini.Derivation.CompoundAccent

open Batch Grammar

structure Word where
  text : String
  extra : Nat
  lexical : B137.Stress extra
  size : B134.width text = extra + 1

/-- Check a one-based lexical accent on a vocalic member. The caller
supplies well-formed IAST and the correct lexical analysis. -/
def word? (s : String) (i : Nat) (t : B137.Tone) : Option Word :=
  match h : B134.width s with
  | 0 => none
  | n + 1 =>
    if ok : 0 < i ∧ i ≤ n + 1 then some ⟨s, n, ⟨⟨i-1, by omega⟩, t⟩, h⟩ else none

def pitch : B137.Tone → B134.Pitch
  | .udatta => .udatta
  | .svarita => .svarita

def shift {n : Nat} (offset : Nat) (s : B137.Stress n) : B134.Accent :=
  ⟨offset + (s.vowel.val + 1), pitch s.tone⟩

def Word.peak (w : Word) := shift 0 w.lexical

theorem word_domain (s : String) (i : Nat) (t : B137.Tone) :
    (word? s i t).isSome = true ↔ 0 < i ∧ i ≤ B134.width s := by
  unfold word?
  split
  · simp; omega
  · split <;> simp_all

theorem peak_bounds (w : Word) :
    0 < w.peak.pos ∧ w.peak.pos ≤ B134.width w.text := by
  have h := w.lexical.vowel.isLt
  rw [w.size]
  simp only [Word.peak, shift]
  omega

def total (x y : Word) : B137.Accent x.extra y.extra → B134.Accent
  | .first a => shift 0 a
  | .second b => shift (B134.width x.text) b

/-- Embed B134's actual choice back into a typed local position. The
retained lexical accent and the final vowel of the second member cannot
occupy the same position. -/
def localChoice (x y : Word) (f : B134.Frame) : B137.Accent x.extra y.extra :=
  let a := B134.assign f x.text y.text (some x.peak)
  if a.pos ≤ B134.width x.text then .first x.lexical
  else .second ⟨⟨y.extra, Nat.lt_succ_self _⟩, .udatta⟩

-- connects: Panini.Batch.B134 | Panini.Batch.B137 | local_exact | Encoding an assigned peak in the local member type and translating back preserves position and pitch.
theorem local_exact (x y : Word) (f : B134.Frame) :
    total x y (localChoice x y f) = B134.assign f x.text y.text (some x.peak) := by
  have hr : 0 < B134.width y.text := by rw [y.size]; omega
  have iff := B134.location_iff f x.text y.text x.peak (peak_bounds x).2 hr
  unfold localChoice
  dsimp only
  split
  · rename_i h
    simp [total, B134.assign, iff.mp h, Word.peak]
  · rename_i h
    have hn := mt iff.mpr h
    simp [total, shift, pitch, B134.assign, hn, B134.compoundFinal, B134.acute, y.size]

def assign (x y : Word) (f : B134.Frame) (p : B137.Policy) : List B134.Accent :=
  (B137.realize p x.lexical (localChoice x y f)).map (total x y)

theorem assign_eq (x y : Word) (f : B134.Frame) (p : B137.Policy) :
    let back := B134.assign f x.text y.text (some x.peak)
    assign x y f p = match p with
      | .defer => [back]
      | .optionalRetention => [x.peak, back]
      | .optionalInitial => [B134.acute 1, back]
      | .initial => [B134.acute 1] := by
  cases p <;> simp only [assign, B137.realize, List.map_cons, List.map_nil, local_exact] <;> rfl

theorem assigned_bounds {x y : Word} {f : B134.Frame} {p : B137.Policy} {a : B134.Accent}
    (ha : a ∈ assign x y f p) :
    0 < a.pos ∧ a.pos ≤ B134.width x.text + B134.width y.text := by
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
  cases m with
  | first s =>
    have h := s.vowel.isLt
    simp only [total, shift, x.size, y.size]
    omega
  | second s =>
    have h := s.vowel.isLt
    simp only [total, shift, x.size, y.size]
    omega

/-- Width agreement also excludes an SLP1 segmentation with two distinct
vowels where the lexical IAST count treats ai or au as a diphthong. -/
def Codes (w : Word) (s : String) : Prop :=
  Phonemes.slpToIAST? s = some w.text ∧ B138.countV s = B134.width w.text

instance (w : Word) (s : String) : Decidable (Codes w s) := by unfold Codes; infer_instance

def locate? (x y : Word) (s t : String) (a : B134.Accent) : Option B138.Focus :=
  if Codes x s ∧ Codes y t ∧ 0 < a.pos then B138.focus (s.data ++ t.data) (a.pos - 1)
  else none

-- connects: Panini.Grammar.Phonemes | Panini.Batch.B138 | located | Checked member spellings allow an exact split around the assigned vowel in the unaltered SLP1 input.
-- connects: Panini.Batch.B137 | Panini.Batch.B138 | located | Every alternative of the local policies lands on a vowel at precisely its whole-compound position.
theorem located {x y : Word} {f : B134.Frame} {p : B137.Policy} {a : B134.Accent}
    (ha : a ∈ assign x y f p) {s t : String} (hs : Codes x s) (ht : Codes y t) :
    ∃ u v z, locate? x y s t a = some (u,v,z) ∧ s.data ++ t.data = u ++ v :: z ∧
      B138.isVowel v = true ∧ (u.filter B138.isVowel).length + 1 = a.pos := by
  obtain ⟨hp, hb⟩ := assigned_bounds ha
  have h : a.pos - 1 < ((s.data ++ t.data).filter B138.isVowel).length := by
    rw [List.filter_append, List.length_append]
    change a.pos - 1 < B138.countV s + B138.countV t
    rw [hs.2, ht.2]
    omega
  obtain ⟨u,v,z,hf,hd,hv,hi⟩ := B138.focus_total _ _ h
  rw [locate?, if_pos ⟨hs, ht, hp⟩]
  exact ⟨u, v, z, hf, hd, hv, by omega⟩

/-! ## Apposition and possession

We consider nāpita and kulāla as artisan terms. The unaccented lexical
pair pāpa plus either term admits two different analyses. The term
pāpa is predicated of the artisan in the censure reading. The genitive
reading has a distinct possessor. We output compound accents only. The
separate phrase represented by none in B022 receives no compound pitch.
-/

def artisanHead : String → B137.Head
  | "nāpita" => .napita
  | "kulāla" => .kulala
  | h => .other h

def Artisan (y : Word) := y.text = "nāpita" ∨ y.text = "kulāla"

instance (y : Word) : Decidable (Artisan y) := by unfold Artisan; infer_instance

/-- Consume the order actually returned by the formation rule. Each
lexical peak belongs to a specific input word. -/
def onPair (x y : Word) (f : B134.Frame) (p : B137.Policy) (pair : String × String) :
    List B134.Accent :=
  if pair = (x.text, y.text) then assign x y f p else []

def censure (x y : Word) (i j : Nat) (focus : B021.Focus) : List B134.Accent :=
  if x.text ∈ B021.initialCensure ∧ Artisan y then
    match B021.censure (B021.word y.text j) (B021.word x.text i) focus with
    | none => []
    | some a =>
      let p := B137.classify a.first.key (artisanHead a.last.key) .apposition .ordinary
      onPair x y {} p (a.first.key, a.last.key)
  else []

def genitive (x y : Word) (i j : Nat) (related praise : Bool) : List B134.Accent :=
  if Artisan y then
    (B022.readings (B022.basic x.text i) (B022.basic y.text j) .possession .usual related).flatMap
      fun a => match a with
      | none => []
      | some pair =>
        let p := B137.classify pair.1 (artisanHead pair.2) .genitive
          (if praise then .praise else .ordinary)
        onPair x y {} p pair
  else []

def last (x y : Word) := B134.compoundFinal x.text y.text

private theorem artisan_default (x y : Word) (hy : Artisan y) :
    B134.assign {} x.text y.text (some x.peak) = last x y := by
  unfold last
  rcases hy with h | h <;> rw [h] <;> rfl

private theorem artisan_possessive (x y : Word) (hy : Artisan y) (praise : Bool) :
    B137.classify x.text (artisanHead y.text) .genitive (if praise then .praise else .ordinary) =
      if x.text = "grāma" ∨ x.text = "rājan" ∧ praise = true then .optionalRetention else .defer := by
  rcases hy with h | h <;> rw [h] <;> cases praise <;>
    simp [B137.classify, artisanHead, B137.nominal, B137.retainIf]

-- coverage: 2.2.8 | genitive_eq | Distinct referents and relatedness are required for the genitive artisan compounds.
-- coverage: 6.2.62 | genitive_eq | Grāma before either artisan retains its actual lexical accent as an alternative to the compound-final pitch.
-- coverage: 6.2.63 | genitive_eq | Under the genitive license rājan has the retention alternative precisely in praise.
-- connects: Panini.Batch.B022 | Panini.Batch.B137 | genitive_eq | Only the compound branches of genitive analysis can receive the optional pitch of the possessor.
theorem genitive_eq (x y : Word) (hy : Artisan y) (i j : Nat) (related praise : Bool) :
    genitive x y i j related praise =
      if related = true ∧ i ≠ j then
        if x.text = "grāma" ∨ x.text = "rājan" ∧ praise = true then [x.peak, last x y]
        else [last x y]
      else [] := by
  rw [genitive, if_pos hy]
  by_cases h : i = j
  · subst j
    cases related <;> simp [B022.readings, B022.genitive, B022.basic]
  rw [B022.ordinary_genitive _ _ _ _ h]
  cases related with
  | false => simp
  | true =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, onPair, ite_true, true_and, if_pos h]
    rw [artisan_possessive x y hy praise, assign_eq, artisan_default x y hy]
    by_cases e : x.text = "grāma" ∨ x.text = "rājan" ∧ praise = true <;> simp [e, h]

-- coverage: 2.1.54 | censure_eq | The two special censure terms precede the artisan only with matching reference and criticism in that capacity.
-- coverage: 6.2.68 | censure_eq | Initial udātta is optional on pāpa but absent from the aṇaka control, with the compound-final alternative preserved.
-- connects: Panini.Batch.B021 | Panini.Batch.B137 | censure_eq | Apposition places the criticism before the head. The initial accent option depends on the actual ordered terms.
theorem censure_eq (x y : Word) (hx : x.text = "pāpa" ∨ x.text = "aṇaka") (hy : Artisan y)
    (i j : Nat) (focus : B021.Focus) :
    censure x y i j focus =
      if focus = .asDescribed ∧ i = j then
        if x.text = "pāpa" then [B134.acute 1, last x y] else [last x y]
      else [] := by
  have h : x.text ∈ B021.initialCensure := by simp [B021.initialCensure, hx]
  rw [censure, if_pos ⟨h, hy⟩]
  have rule : B137.classify x.text (artisanHead y.text) .apposition .ordinary =
      if x.text = "pāpa" then .optionalInitial else .defer := by
    rcases hx with a | a <;> rcases hy with b | b <;> rw [a,b] <;> decide
  by_cases e : focus = .asDescribed ∧ i = j
  · obtain ⟨rfl, rfl⟩ := e
    have ok := (B021.censure_first (B021.word y.text i) (B021.word x.text i)
      .asDescribed _ hx).mpr ⟨rfl, rfl, rfl⟩
    rw [ok]
    simp only [B021.word, rule, onPair, if_pos rfl, assign_eq, artisan_default x y hy]
    by_cases b : x.text = "pāpa" <;> simp [b]
  · have bad : B021.censure (B021.word y.text j) (B021.word x.text i) focus = none := by
      cases h' : B021.censure (B021.word y.text j) (B021.word x.text i) focus with
      | none => rfl
      | some a =>
        have t := (B021.censure_first _ _ _ _ hx).mp h'
        exact False.elim (e ⟨t.1, t.2.1⟩)
    rw [bad, if_neg e]

/-- On an unaccented pāpa plus artisan pair, the initial udātta
disambiguates. The final udātta is compatible with both analyses. -/
-- connects: Panini.Batch.B021 | Panini.Batch.B022 | papa_ambiguity | The contrasting referential analyses share the final peak and only censure also licenses the initial one.
theorem papa_ambiguity (x y : Word) (hx : x.text = "pāpa") (hy : Artisan y)
    (i j : Nat) (hne : i ≠ j) (a : B134.Accent) :
    (a ∈ censure x y i i .asDescribed ∧ a ∈ genitive x y i j true false ↔ a = last x y) ∧
    (a ∈ censure x y i i .asDescribed ∧ a ∉ genitive x y i j true false ↔ a = B134.acute 1) := by
  have ne : B134.acute 1 ≠ last x y := by
    intro eq
    have he := congrArg B134.Accent.pos eq
    simp only [last, B134.compoundFinal, B134.acute, x.size, y.size] at he
    omega
  rw [censure_eq _ _ (.inl hx) hy, genitive_eq _ _ hy]
  by_cases h : a = last x y
  · subst a
    simp [hx, hne, Ne.symm ne]
  · simp [hx, hne, h]

/-- An accidentally initial lexical accent and a prescribed initial
udātta can sound alike. A contrast in lexical pitch only affects the
retention route. -/
theorem preserve_or_reset (x x' y : Word) (hy : Artisan y)
    (h : x.text = x'.text) (i j : Nat) (hne : i ≠ j) :
    (x.text = "grāma" →
      (genitive x y i j true false = genitive x' y i j true false ↔ x.peak = x'.peak)) ∧
    (x.text = "pāpa" → censure x y i i .asDescribed = censure x' y i i .asDescribed) := by
  constructor
  · intro hx
    rw [genitive_eq _ _ hy, genitive_eq _ _ hy]
    simp [last, ← h, hx, hne]
  · intro hx
    rw [censure_eq x y (.inl hx) hy, censure_eq x' y (.inl (h.symm.trans hx)) hy]
    simp [last, ← h, hx]

/-! ## Similes with and without the property word

An overt comparison compounds the standard with the shared property.
For the implicit case we take the siṃha subcase of vyāghrādi. The target
now comes first, and the lion is a standard in second position. The
lexical peak of the standard is therefore not an accent on the target.
-/

def explicit (target : B021.Nominal) (standard quality : Word) (i j : Nat)
    (u v : List String) : List B134.Accent :=
  match B021.simile target (B021.word standard.text i) u v (some (B021.word quality.text j)) with
  | none => []
  | some a =>
    onPair standard quality {first := .standardOfComparison} .defer (a.first.key, a.last.key)

def implicitLion (target standard : Word) (i j : Nat) (u v : List String) :
    List B134.Accent :=
  match B021.simile (B021.word target.text i) (B021.word standard.text j) u v none with
  | none => []
  | some a =>
    if a.last.key = "siṃha" then
      let p := B137.classify a.first.key .simha .apposition .comparison
      onPair target standard {} p (a.first.key, a.last.key)
    else []

-- coverage: 2.1.55 | explicit_eq | A common overt quality with matching reference puts the standard first, while the target remains outside.
-- coverage: 6.2.2 | explicit_eq | The first member denoting a comparison standard keeps its lexical position and tone.
-- connects: Panini.Batch.B021 | Panini.Batch.B134 | explicit_eq | The explicit simile supplies the standard as the first member to the primary accent assignment.
theorem explicit_eq (target : B021.Nominal) (s q : Word) (i j : Nat) (u v : List String) :
    explicit target s q i j u v =
      if q.text ∈ u ∧ q.text ∈ v ∧ target.locus = j ∧ i = j then [s.peak] else [] := by
  unfold explicit
  cases h : B021.simile target (B021.word s.text i) u v (some (B021.word q.text j)) with
  | none =>
    rw [if_neg]
    rintro ⟨hu,hv,hx,hi⟩
    have ok := (B021.explicit_comparison target (B021.word s.text i) (B021.word q.text j)
      u v _).mpr ⟨hu,hv,hx,hi,rfl⟩
    rw [h] at ok
    contradiction
  | some a =>
    obtain ⟨hu,hv,hx,hi,rfl⟩ := (B021.explicit_comparison _ _ _ _ _ _).mp h
    simp only [B021.word] at hu hv hi hx
    simp only [B021.word, onPair, ite_true, assign_eq, if_pos (show
      q.text ∈ u ∧ q.text ∈ v ∧ target.locus = j ∧ i = j from ⟨hu,hv,hx,hi⟩)]
    rfl

-- coverage: 2.1.56 | lion_eq | A common implicit property and matching reference give target first with siṃha as the second member.
-- coverage: 6.2.72 | lion_eq | Initial udātta of the target before the comparison standard siṃha, independently of both lexical peaks.
-- connects: Panini.Batch.B021 | Panini.Batch.B137 | lion_eq | For the implicit lion simile the ordered second member licenses a forced initial accent on the first.
theorem lion_eq (x s : Word) (i j : Nat) (u v : List String) :
    implicitLion x s i j u v =
      if s.text = "siṃha" ∧ u.any (fun k => v.contains k) = true ∧ i = j then
        [B134.acute 1] else [] := by
  by_cases hs : s.text = "siṃha"
  · simp [implicitLion, B021.simile, B021.offer, B021.word, hs, B021.standards,
      onPair, assign_eq, B137.classify, B137.initialIf]
    by_cases ex : (∃ k, k ∈ u ∧ k ∈ v) ∧ i = j
    · rw [if_pos ex, if_pos ex]; simp
    · rw [if_neg ex, if_neg ex]
  · unfold implicitLion
    cases h : B021.simile (B021.word x.text i) (B021.word s.text j) u v none with
    | none => simp [hs]
    | some a =>
      obtain ⟨_, _, _, rfl⟩ := (B021.implicit_comparison _ _ _ _ _).mp h
      simp [B021.word, hs]

/-! ## Externally referring descriptions

For the general bahuvrīhi route we assume the remaining compatibility
conditions of B023, excluding conflicts and independent exceptions. The
two keys must differ so the returned string order identifies the owners
of the lexical peaks. The special pair is kept at the stage before āhita
and agni undergo vowel sandhi. Nothing here projects through that fusion.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.36.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.2.37.htm
-/

structure Item where
  word : Word
  referent : Nat
  form : B023.Vibhakti := .nom
  qualifier : Bool := false
  suffix : B023.Krt := .other

def Item.part (a : Item) : B023.Part := ⟨a.word.text, a.form, a.qualifier, a.suffix⟩

abbrev Reading := B023.Pair × B134.Accent

def marked (a b : Item) : Reading := ((a.word.text, b.word.text), a.word.peak)

def perOrder (a b : Item) (p : B023.Pair) : List Reading :=
  let members := if p.1 = a.word.text then (a.word,b.word) else (b.word,a.word)
  (assign members.1 members.2 {kind := .bahuvrihi} .defer).map fun z => (p, z)

def describe (a b : Item) (target : Nat) (v : B023.Vibhakti) : List Reading :=
  if a.word.text = b.word.text then []
  else
    (B023.descriptionOrders (a.referent, a.part) (b.referent, b.part) target v).flatMap
      (perOrder a b)

def qualified (a : Item) : Prop :=
  a.form = .loc ∨ a.qualifier = true ∨ a.suffix = .kta ∨ a.suffix = .ktavatu

instance (a : Item) : Decidable (qualified a) := by unfold qualified; infer_instance

private theorem first_iff (a : Item) : B023.firstFeature a.part = true ↔ qualified a := by
  unfold qualified Item.part
  cases a.suffix <;> simp [B023.firstFeature, B023.nistha, or_assoc]

private theorem per_order (a b : Item) (h : a.word.text ≠ b.word.text) :
    perOrder a b (a.word.text, b.word.text) = [marked a b] ∧
    perOrder a b (b.word.text, a.word.text) = [marked b a] := by
  simp [perOrder, assign_eq, Ne.symm h, marked, B134.bahuvrihiPitch]

-- coverage: 2.2.24 | description_eq | An external target and non-nominative relation are necessary before either ordered accent is available.
-- coverage: 6.2.1 | description_eq | Each licensed order retains the actual first member's primary site and pitch.
-- connects: Panini.Batch.B023 | Panini.Batch.B134 | description_eq | Both ordinary and exceptional orders feed the corresponding lexical owner into the bahuvrīhi pitch rule.
theorem description_eq (a b : Item) (target : Nat) (v : B023.Vibhakti) :
    describe a b target v =
      if a.word.text ≠ b.word.text ∧ target ≠ a.referent ∧ target ≠ b.referent ∧ v ≠ .nom then
        if B023.firePair a.part b.part || B023.firePair b.part a.part then [marked a b, marked b a]
        else if qualified a ∧ ¬qualified b then [marked a b]
        else if qualified b ∧ ¬qualified a then [marked b a]
        else []
      else [] := by
  by_cases h : a.word.text = b.word.text
  · simp [describe, h]
  obtain ⟨p,q⟩ := per_order a b h
  have e : B023.analyze (.description [a.referent, b.referent] target v) =
      some (.bahuvrihi, .optional) ↔ target ≠ a.referent ∧ target ≠ b.referent ∧ v ≠ .nom := by
    simp [B023.external_description, and_assoc]
  have hx := first_iff a
  have hy := first_iff b
  simp only [describe, if_neg h, B023.descriptionOrders, B023.bahuvrihiOrders]
  by_cases ok : target ≠ a.referent ∧ target ≠ b.referent ∧ v ≠ .nom
  · have guard : a.word.text ≠ b.word.text ∧ target ≠ a.referent ∧ target ≠ b.referent ∧
        v ≠ .nom := ⟨h, ok⟩
    rw [if_pos (e.mpr ok), if_pos guard]
    cases f : (B023.firePair a.part b.part || B023.firePair b.part a.part) <;>
      cases i : B023.firstFeature a.part <;> cases j : B023.firstFeature b.part <;>
      simp [← hx, ← hy, i, j, show a.part.stem = a.word.text from rfl,
        show b.part.stem = b.word.text from rfl, p, q]
  · rw [if_neg (mt e.mp ok), if_neg (fun e => ok e.2)]
    rfl

/-- With just one first-position claim and no optional pair, reversing
the input does not change either the order or the lexical owner. -/
-- coverage: 2.2.35 | ordinary_order | A sole qualifying or locative feature puts its bearer and the bearer's lexical peak first in a licensed description.
-- coverage: 2.2.36 | ordinary_order | Niṣṭhā on one side only forces that member's lexical peak in the ordinary subdomain.
-- connects: Panini.Batch.B023 | Panini.Batch.B137 | ordinary_order | Reordering two inputs to put the eligible member first carries its typed lexical stress with it.
theorem ordinary_order (a b : Item) (target : Nat) (v : B023.Vibhakti)
    (hne : a.word.text ≠ b.word.text) (ha : target ≠ a.referent) (hb : target ≠ b.referent)
    (hv : v ≠ .nom) (h : qualified a) (g : ¬qualified b)
    (left : B023.firePair a.part b.part = false) (right : B023.firePair b.part a.part = false) :
    describe a b target v = [marked a b] ∧ describe b a target v = [marked a b] := by
  simp [description_eq, hne, Ne.symm hne, ha, hb, hv, h, g, left, right]

-- coverage: 2.2.37 | fire_order | Optional niṣṭhā-first order of āhita and agni supplies both lexical owners. Their resulting peaks coincide exactly when the original peaks agree.
-- connects: Panini.Batch.B023 | Panini.Batch.B134 | fire_order | Both genuine orders survive with separately selected primary accents before vowel fusion.
theorem fire_order (a b : Item) (target : Nat) (v : B023.Vibhakti)
    (ha : target ≠ a.referent) (hb : target ≠ b.referent) (hv : v ≠ .nom)
    (ax : a.word.text = "āhita") (ak : a.suffix = .kta)
    (bx : b.word.text = "agni") (bk : b.suffix = .other) :
    describe a b target v = [marked a b, marked b a] ∧
    (((describe a b target v).map Prod.snd).Nodup ↔ a.word.peak ≠ b.word.peak) := by
  have yes : B023.firePair a.part b.part = true := by
    simp [B023.firePair, Item.part, ax, ak, bx, bk]
  simp [description_eq, ax, bx, ha, hb, hv, yes, marked]

/-! ## Concrete pitch sites

The lexical udātta of śastrī is final and that of grāma initial in the
Kāśikā. In tests where the input pitch is ignored (for example on a
second member) its value is a test parameter. The fire-pair test uses
deliberately different supplied positions to check provenance.
-/

private def blade : Word := ⟨"śastrī", 1, ⟨1, .udatta⟩, by decide⟩
private def dark : Word := ⟨"śyāmā", 1, ⟨0, .udatta⟩, by decide⟩
private def man : Word := ⟨"puruṣa", 2, ⟨2, .udatta⟩, by decide⟩
private def lion : Word := ⟨"siṃha", 1, ⟨1, .udatta⟩, by decide⟩
private def bad : Word := ⟨"pāpa", 1, ⟨1, .udatta⟩, by decide⟩
private def village : Word := ⟨"grāma", 1, ⟨0, .udatta⟩, by decide⟩
private def barber : Word := ⟨"nāpita", 2, ⟨0, .udatta⟩, by decide⟩

theorem similes :
    explicit (B021.word "devadattā" 0) blade dark 0 0 ["śyāmā"] ["śyāmā"] =
      [B134.acute 2] ∧
    locate? blade dark "SastrI" "SyAmA" (B134.acute 2) = some ("Sastr".data, 'I', "SyAmA".data) ∧
    implicitLion man lion 0 0 ["śūra"] ["śūra"] = [B134.acute 1] ∧
    implicitLion man lion 0 0 ["śūra"] ["śyāma"] = [] ∧
    implicitLion man lion 0 1 ["śūra"] ["śūra"] = [] := by
  decide +kernel

theorem barber_contrast :
    (censure bad barber 0 0 .asDescribed).map (locate? bad barber "pApa" "nApita") =
      [some (['p'], 'A', "panApita".data), some ("pApanApit".data, 'a', [])] ∧
    genitive bad barber 0 1 true false = [B134.acute 5] ∧
    genitive village barber 0 1 true false = [B134.acute 1, B134.acute 5] ∧
    censure bad barber 0 0 .unrelated = [] ∧ genitive bad barber 0 0 true false = [] ∧
    genitive bad barber 0 1 false false = [] := by
  decide +kernel

private def installed : Item :=
  {word := ⟨"āhita", 2, ⟨2, .udatta⟩, by decide⟩, referent := 1, suffix := .kta}

private def fire : Item :=
  {word := ⟨"agni", 1, ⟨0, .udatta⟩, by decide⟩, referent := 1}

theorem two_owners :
    describe installed fire 0 .gen =
      [(("āhita","agni"), B134.acute 3), (("agni","āhita"), B134.acute 1)] ∧
    describe fire installed 0 .nom = [] ∧
    describe installed fire 1 .gen = [] := by
  decide +kernel

theorem invalid_pitch_or_spelling :
    (word? "śastrī" 0 .udatta).isSome = false ∧
    (word? "gaura" 3 .udatta).isSome = false ∧
    (word? "gaura" 2 .svarita).isSome = true ∧
    locate? blade dark "Sastri" "SyAmA" (B134.acute 2) = none ∧
    locate? blade dark "SastrI" "SyAmA" (B134.acute 5) = none := by
  decide +kernel

end Panini.Derivation.CompoundAccent
