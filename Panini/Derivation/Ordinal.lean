import Panini.Batch.B008
import Panini.Batch.B104
import Panini.Batch.B105
import Panini.Derivation.Feminine

/-!
# Ordinal adjectives in the feminine

We start with the numerical completion reading, in the common register,
for B104's inventory of 21 cardinal expressions. A count of prior members
determines whether a new member completes the given rank. Grammatical
number describes the feminine referents of the adjective, independently
of rank. No literal filling, Vedic alternatives, vārttika alternatives for
fourth, special lexical senses, accent or oblique inflection is included.

B104 supplies the base allomorphs and augment spellings, including tṛ
before tīya. We examine the *affix* before augmentation for its markers.
The ṭ of an augment does not serve as evidence for feminine formation.
We assume independent short-a adjectives, so 4.1.15 competes with the
default 4.1.4. The ordinary direct cells at pause use Feminine's shared
short-a input, feminine suffix, attachment and sound operations.

Sources for the scope and choices:
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
  Kāśikā on 5.2.48–58 and 5.2.77, especially the mandatory tamaṭ in
  ṣaṣṭi and the alternatives in ekaṣaṣṭi.
* https://sanskritvidya.com/hi/panini/4/1/15
* https://en.wikisource.org/wiki/Sanskrit_Grammar_(Whitney)/Chapter_VI
  The feminine endings of ordinal adjectives. The allowed short forms
  of the decades here follow the Kāśikā.
-/

namespace Panini.Derivation.Ordinal

open Batch
open B104 (Count Plan)
open B063 (Stri)
open B160 (Direct)

/-- Keep the derivational choice when checking the count. -/
def choices (n : Count) (prior : Nat) : List Plan :=
  if prior + 1 = n.value then B104.plans (.cardinal n) .common else []

-- coverage: 5.2.48 | ordinal_projection | Forgetting plan information gives the same numerical completion operation on every represented cardinal.
theorem ordinal_projection (n : Count) (prior : Nat) :
    (choices n prior).map (B104.render (.cardinal n)) =
      B104.nextMember n prior .common := by
  unfold choices B104.nextMember B104.forms
  split <;> rfl

theorem choice_iff (n : Count) (prior : Nat) (p : Plan) :
    p ∈ choices n prior ↔
    prior + 1 = n.value ∧ p ∈ B104.plans (.cardinal n) .common := by
  unfold choices
  split <;> simp_all

def retroT : B008.Phone := .c (.stop .retroflex .voiceless)

def taught : Plan → List B008.Phone
  | .tiya => [.c (.stop .dental .voiceless), B008.oral .ii, .c .y, B008.oral .a]
  | _ => [.c (.stop .retroflex .voiced), B008.oral .a, retroT]

def markers (p : Plan) : List B008.Phone :=
  (B008.analyse (.affix true false) (taught p)).flatMap B008.Piece.lost

def route (p : Plan) : B064.Route :=
  B064.fromSuffix (if p = .tiya then "tīya" else "ḍaṭ") (markers p |>.contains retroT)

def suffix (p : Plan) : Stri := if route p = .ngip then .ngip else .tap

-- coverage: 1.3.3 | marker_choice | The non-inflectional final ṭ of ḍaṭ remains available as a marker, including on augmented plans.
-- coverage: 1.3.7 | marker_choice | In the two underlying affixes only initial ḍ is marked by the initial stop rule.
-- coverage: 1.3.9 | marker_choice | The overt affix residue is a for ḍaṭ and unchanged tīya for its substitute.
-- connects: Panini.Batch.B008 | Panini.Batch.B064 | marker_choice | The lost ṭ licenses ṅīp even though both residues end in short a.
theorem marker_choice (p : Plan) :
    markers p = (if p = .tiya then [] else [.c (.stop .retroflex .voiced), retroT]) ∧
    B008.surface (.affix true false) (taught p) =
      (if p = .tiya then taught p else [B008.oral .a]) ∧
    route p = (if p = .tiya then .tap else .ngip) := by
  cases p <;> exact ⟨rfl, rfl, rfl⟩

def raw (n : Count) (p : Plan) : String := B104.render (.cardinal n) p

/-- The body for the two shared feminine derivations excludes final a. -/
def body (n : Count) (p : Plan) : String := String.mk (raw n p).data.dropLast

def expected (n : Count) : Stri := if n.value ≤ 3 then .tap else .ngip

-- coverage: 4.1.4 | licensed_suffix | The default ṭāp survives for the two tīya ordinals.
-- coverage: 4.1.15 | licensed_suffix | Every remaining represented common ordinal keeps a ṭ-marked ḍaṭ and selects ṅīp.
-- connects: Panini.Batch.B104 | Panini.Batch.B064 | licensed_suffix | Each permitted plan supplies a genuine short-a base and exactly the rank-appropriate feminine affix.
theorem licensed_suffix (n : Count) (p : Plan) (hp : p ∈ B104.plans (.cardinal n) .common) :
    raw n p = body n p ++ "a" ∧ suffix p = expected n := by
  have each : ∀ q ∈ B104.plans (.cardinal n) .common,
      raw n q = body n q ++ "a" ∧ suffix q = expected n := by
    cases n
    case tens e d => cases e <;> cases d <;> decide
    all_goals decide
  exact each p hp

def forms (n : Count) (prior : Nat) (d : Direct) (k : B160.Count) : List String :=
  (choices n prior).flatMap fun p => Feminine.inflect (body n p) (suffix p) d k

/-- The independent paradigm describes each result without changing order
or merging alternatives. -/
-- connects: Panini.Batch.B104 | Panini.Derivation.Feminine | cells | The actual selection of ḍaṭ or tīya and its augment reaches the six shared feminine inflections.
theorem cells (n : Count) (prior : Nat) (d : Direct) (k : B160.Count) :
    forms n prior d k =
      (choices n prior).map (fun p => body n p ++ Feminine.tail (expected n) d k) := by
  have aux (ps : List Plan) (h : ∀ p ∈ ps, p ∈ B104.plans (.cardinal n) .common) :
      (ps.flatMap fun p => Feminine.inflect (body n p) (suffix p) d k) =
        ps.map (fun p => body n p ++ Feminine.tail (expected n) d k) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons, Feminine.inflect_eq,
        (licensed_suffix n p (h p (by simp))).2,
        ih (by intro q hq; exact h q (by simp [hq]))]
      rfl
  exact aux _ (fun p hp => ((choice_iff n prior p).mp hp).2)

theorem forms_iff (n : Count) (prior : Nat) (d : Direct) (k : B160.Count) (word : String) :
    word ∈ forms n prior d k ↔
      prior + 1 = n.value ∧ ∃ p ∈ B104.plans (.cardinal n) .common,
        body n p ++ Feminine.tail (expected n) d k = word := by
  simp only [cells, List.mem_map, choice_iff]
  constructor
  · rintro ⟨p, ⟨h, hp⟩, hw⟩
    exact ⟨h, p, hp, hw⟩
  · rintro ⟨h, p, hp, hw⟩
    exact ⟨p, ⟨h, hp⟩, hw⟩

theorem admitted (n : Count) (prior : Nat) (d : Direct) (k : B160.Count) :
    forms n prior d k ≠ [] ↔ prior + 1 = n.value := by
  rw [cells]
  unfold choices
  split <;> simp_all [B104.cardinal_nonempty]

/-! ## Recovering rank and plan from the direct cases

The endings are suffix-free, even when the body is an arbitrary string.
After stripping an ending, look up only permitted plans. Verify the actual
case and number by inflecting the recovered stem. -/

private def stripRev : List Char → Option String
  | 'ā' :: xs | 'ī' :: xs | 'e' :: xs
  | 'm' :: 'ā' :: xs | 'm' :: 'ī' :: xs
  | 'ḥ' :: 'ā' :: xs | 'ḥ' :: 'ī' :: xs
  | 'u' :: 'a' :: 'y' :: xs | 'ḥ' :: 'a' :: 'y' :: xs => some (String.mk xs.reverse)
  | _ => none

def strip (word : String) : Option String := stripRev word.data.reverse

theorem strip_tail (b : String) (s : Stri) (d : Direct) (k : B160.Count) :
    strip (b ++ Feminine.tail s d k) = some b := by
  unfold strip
  rw [String.data_append, List.reverse_append]
  cases s <;> cases d <;> cases k <;>
    change some (String.mk b.data.reverse.reverse) = some b <;>
    rw [List.reverse_reverse] <;> rfl

def cardinals : List Count :=
  [.dvi, .tri, .catur, .pancan, .sas, .saptan, .sata, .dvisata, .sahasra] ++
    ([false, true].flatMap fun e =>
      [B104.Decade.ten, .twenty, .thirty, .forty, .sixty, .seventy].map (.tens e ·))

def candidates : List (Count × Plan) :=
  cardinals.flatMap fun n => (B104.plans (.cardinal n) .common).map (n, ·)

def locate (word : String) : Option (Count × Plan) :=
  candidates.find? fun (n, p) => strip word == some (body n p)

/-- All represented bare and augmented bodies are distinguishable, even
when the inflectional ending and the prior count are unknown. -/
private theorem lookup_body (n : Count) (p : Plan)
    (hp : p ∈ B104.plans (.cardinal n) .common) :
    (candidates.find? fun (m, q) => some (body n p) == some (body m q)) = some (n, p) := by
  have each : ∀ q ∈ B104.plans (.cardinal n) .common,
      (candidates.find? fun (m, r) => some (body n q) == some (body m r)) = some (n, q) := by
    cases n
    case tens e d => cases e <;> cases d <;> decide
    all_goals decide
  exact each p hp

theorem locate_cell (n : Count) (p : Plan)
    (hp : p ∈ B104.plans (.cardinal n) .common) (d : Direct) (k : B160.Count) :
    locate (body n p ++ Feminine.tail (expected n) d k) = some (n, p) := by
  unfold locate
  simp only [strip_tail]
  exact lookup_body n p hp

private theorem locate_permitted (word : String) (n : Count) (p : Plan)
    (h : locate word = some (n, p)) : p ∈ B104.plans (.cardinal n) .common := by
  have hmem : (n, p) ∈ candidates := List.mem_of_find?_eq_some h
  simp [candidates, List.mem_flatMap] at hmem
  exact hmem.2

/-- Locating the body alone can give a false positive. Check the ending
through an actual generation step before accepting. -/
def recognize (word : String) (d : Direct) (k : B160.Count) : Option (Count × Plan) :=
  match locate word with
  | none => none
  | some (n, p) =>
    if word ∈ Feminine.inflect (body n p) (suffix p) d k then some (n, p) else none

theorem recognize_iff (word : String) (d : Direct) (k : B160.Count) (n : Count) (p : Plan) :
    recognize word d k = some (n, p) ↔
      p ∈ B104.plans (.cardinal n) .common ∧
      body n p ++ Feminine.tail (expected n) d k = word := by
  constructor
  · unfold recognize
    split
    · simp
    · rename_i m q h
      split
      · rename_i hw
        intro eq
        cases eq
        have hp := locate_permitted _ _ _ h
        rw [Feminine.inflect_eq, (licensed_suffix _ _ hp).2] at hw
        exact ⟨hp, (List.mem_singleton.mp hw).symm⟩
      · simp
  · rintro ⟨hp, rfl⟩
    simp [recognize, locate_cell n p hp d k, Feminine.inflect_eq, (licensed_suffix n p hp).2]

-- connects: Panini.Batch.B104 | Panini.Derivation.Feminine | parse_iff | Recovering and reinflecting a plan recognizes exactly the surfaces of the common-register completion with the prior count enforced.
theorem parse_iff (word : String) (n : Count) (prior : Nat) (d : Direct) (k : B160.Count) :
    word ∈ forms n prior d k ↔
      prior + 1 = n.value ∧ ∃ p, recognize word d k = some (n, p) := by
  simp only [forms_iff, recognize_iff]

/-- A valid word fixes rank, prior count and grammatical number. The two
direct cases coincide exactly in the dual and in the ā-stem plural. -/
theorem same_word {word : String} {n : Count} {prior : Nat} {d : Direct} {k : B160.Count}
    (hw : word ∈ forms n prior d k) (m : Count) (i : Nat) (e : Direct) (l : B160.Count) :
    word ∈ forms m i e l ↔
      n = m ∧ prior = i ∧ k = l ∧ (d = e ∨ k = .du ∨ (n.value ≤ 3 ∧ k = .pl)) := by
  have ht : expected n = .tap ↔ n.value ≤ 3 := by
    unfold expected
    split <;> simp_all
  obtain ⟨hn, p, hp, hword⟩ := (forms_iff _ _ _ _ _).mp hw
  subst word
  rw [forms_iff]
  constructor
  · rintro ⟨hm, q, hq, heq⟩
    have good := locate_cell m q hq e l
    rw [heq, locate_cell n p hp d k] at good
    cases good
    have he := (Feminine.cells_eq_iff _ _ _ _ _ _ _).mp heq.symm
    rw [ht] at he
    exact ⟨rfl, Nat.succ.inj (hn.trans hm.symm), he.2⟩
  · rintro ⟨rfl, rfl, rfl, h⟩
    refine ⟨hn, p, hp, Eq.symm ?_⟩
    apply (Feminine.cells_eq_iff _ _ _ _ _ _ _).mpr
    rw [ht]
    exact ⟨rfl, rfl, h⟩

theorem distinct (n : Count) (prior : Nat) (d : Direct) (k : B160.Count) :
    (forms n prior d k).Nodup := by
  have unique : (B104.plans (.cardinal n) .common).Nodup := by
    cases n
    case tens e dec => cases e <;> cases dec <;> decide
    all_goals decide
  rw [cells]
  unfold choices
  split
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ unique
    intro p q hp hq hne heq
    have same := congrArg locate heq
    change locate (body n p ++ Feminine.tail (expected n) d k) =
        locate (body n q ++ Feminine.tail (expected n) d k) at same
    rw [locate_cell n p hp, locate_cell n q hq] at same
    cases same
    exact hne rfl
  · simp

-- coverage: 5.2.56 | two_surfaces | Optional tamaṭ survives in two distinct feminine surfaces in every direct cell on the represented optional domain.
-- coverage: 5.2.57 | two_surfaces | The rank threshold at a hundred excludes two alternatives also for dviśata.
-- coverage: 5.2.58 | two_surfaces | For the represented decades from sixty to below a hundred only eka-initial ranks retain both choices.
theorem two_surfaces (n : Count) (prior : Nat) (d : Direct) (k : B160.Count) :
    (forms n prior d k).Nodup ∧
    ((forms n prior d k).length = 2 ↔
      prior + 1 = n.value ∧ 20 ≤ n.value ∧ n.value < 100 ∧
        (n.value < 60 ∨ n.numeralInitial = true)) := by
  refine ⟨distinct n prior d k, ?_⟩
  have pair : (B104.plans (.cardinal n) .common).length = 2 ↔
      B104.plans (.cardinal n) .common = [.bareDat, .onDat .tamat] := by
    cases n
    case tens e dec => cases e <;> cases dec <;> decide
    all_goals decide
  rw [cells, List.length_map, ← B104.optional_tama n .common, ← pair]
  unfold choices
  split <;> simp_all

/-! ## A second use of the same tīya derivation

For the text-learning examples of 5.2.77, form a derivative with kan
from an ordinal. On the luk branch the pre-ordinal stem is available
again. In particular, deletion of tīya also undoes the change tri → tṛ.
Only B105's examples of the second and third readings are handled. The
Kāśikā also gives the fourth reading, outside this submodel. This is
a parallel derivation from the ordinal, before feminine formation. -/

def learning (n : Count) (prior : Nat) (g : B105.Grasping) : List B105.Form :=
  if g = .text then
    (choices n prior).flatMap fun p =>
      if p = .tiya then [B105.kan (raw n p), B105.kan n.stem] else []
  else []

-- coverage: 5.2.77 | learning_agreement | For the second and third readings the count-checked derivation recovers B105's two kan alternatives, excluding literal grasping.
-- connects: Panini.Batch.B104 | Panini.Batch.B105 | learning_agreement | Deriving the retained ordinal and restoring the cardinal on luk reproduces exactly the restricted acquisition outputs.
theorem learning_agreement (n : Count) (prior : Nat) (g : B105.Grasping) :
    learning n prior g =
      if prior + 1 = n.value then B105.acquisition g n.stem else [] := by
  unfold learning choices
  by_cases h : prior + 1 = n.value
  · rw [if_pos h, if_pos h]
    clear h
    cases n with
    | tens e d => cases e <;> cases d <;> cases g <;> decide
    | _ => cases g <;> decide
  · simp [h]

/-- Within this two-example restriction the same source plans that
admit text acquisition would choose ṭāp in the feminine. This is a
coincidence of the domain, not a feminine condition on kan. -/
theorem common_source (n : Count) (prior : Nat) (g : B105.Grasping) :
    learning n prior g ≠ [] ↔
      g = .text ∧ ∃ p ∈ choices n prior, suffix p = .tap := by
  rw [learning_agreement]
  unfold choices
  split
  · rename_i h
    clear h
    cases n with
    | tens e d => cases e <;> cases d <;> cases g <;> decide
    | _ => cases g <;> decide
  · simp

-- coverage: 5.2.54 | second_and_third | Second receives tīya and yields feminine dvitīyā, with dvika on the separate learning branch after luk.
-- coverage: 5.2.55 | second_and_third | Third shows tṛ before surviving tīya in both outputs, while trika restores tri after luk.
theorem second_and_third :
    forms .dvi 1 .nom .sg = ["dvitīyā"] ∧
    forms .tri 2 .nom .sg = ["tṛtīyā"] ∧
    learning .dvi 1 .text = [⟨.kan, "dvitīyaka"⟩, ⟨.kan, "dvika"⟩] ∧
    learning .tri 2 .text = [⟨.kan, "tṛtīyaka"⟩, ⟨.kan, "trika"⟩] ∧
    learning .tri 2 .physicalObject = [] ∧ learning .tri 3 .text = [] := by decide

-- coverage: 5.2.49 | single_digit_examples | Common maṭ before ḍaṭ in the fifth and seventh persists in feminine direct cells.
-- coverage: 5.2.51 | single_digit_examples | Both numeral thuk stems, fourth and sixth, take feminine ī with the local retroflex spelling preserved for sixth.
theorem single_digit_examples :
    forms .catur 3 .nom .sg = ["caturthī"] ∧
    forms .pancan 4 .nom .du = ["pañcamyau"] ∧
    forms .sas 5 .acc .sg = ["ṣaṣṭhīm"] ∧
    forms .saptan 6 .acc .pl = ["saptamīḥ"] := by decide

theorem decade_examples :
    forms (.tens true .ten) 10 .nom .sg = ["ekādaśī"] ∧
    forms (.tens false .twenty) 19 .nom .sg = ["viṃśī", "viṃśatitamī"] ∧
    forms (.tens false .sixty) 59 .nom .sg = ["ṣaṣṭitamī"] ∧
    forms (.tens true .sixty) 60 .acc .sg = ["ekaṣaṣṭīm", "ekaṣaṣṭitamīm"] ∧
    forms .dvisata 199 .nom .sg = ["dviśatatamī"] := by decide

theorem inverse_examples :
    recognize "dvitīyāḥ" .nom .pl = some (.dvi, .tiya) ∧
    recognize "dvitīyāḥ" .acc .pl = some (.dvi, .tiya) ∧
    recognize "ekaṣaṣṭīm" .acc .sg = some (.tens true .sixty, .bareDat) ∧
    recognize "ekaṣaṣṭitamīm" .acc .sg = some (.tens true .sixty, .onDat .tamat) ∧
    recognize "ṣaṣṭī" .nom .sg = none ∧
    recognize "caturthā" .nom .sg = none ∧
    recognize "pañcamīḥ" .nom .pl = none ∧
    forms .tri 3 .acc .sg = [] := by decide

end Panini.Derivation.Ordinal
