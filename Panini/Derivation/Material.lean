import Panini.Batch.B004
import Panini.Batch.B086
import Panini.Batch.B087
import Panini.Batch.B158
import Panini.Batch.B170

/-!
# A product of a product, and why the first suffix matters

The two first derivatives of palāśa with aṇ and añ have identical
unaccented stems. In an ordinary further product the ñ marker can
still distinguish them. The Kāśikā on 4.3.155 contrasts pālāśa and
kapota's derivative kāpota with bailvamaya. The Nyāsa explicitly
includes 4.3.141 in the scope of this exception to 4.3.144.

The initial request supplies the semantic relation, the genitive
condition and the use of the thing described. We consider ordinary
speech outside conventional names. The lexicon is deliberately small.
The two initial accents that illustrate opposite sides of the option
in 4.3.141 follow B086. At other lexical overrides the initial pitch
is immaterial. We work in SLP1 with no accent transcription or
inflection. Each letter denotes a single sound.

Further derivation here is a fresh product reading of an already
vṛddha derivative, with a genitive source, outside food and clothing.
No intervening boundary, other lexical override or change of register
is considered. The first mayaṭ paths do not reach this vṛddha
restriction. Their absence from the continuation is a scope limit.
Every step is conditional on the indicated reading being supplied.

Commentaries and examples, with numbering as in the project table
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.135.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.136.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.138.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.141.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.143.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.144.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.154.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.155.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.73.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
-/

namespace Panini.Derivation.Material

open Batch

inductive Base where
  | palasa | karira | bilva | mudga | kapota | trapu | jatu
  deriving DecidableEq, Repr

def Base.src : Base → B086.Source
  | .palasa => ⟨"palASa", .tree, .low⟩
  | .karira => ⟨"karIra", .tree, .high⟩
  | .bilva => ⟨"bilva", .tree, .low⟩
  | .mudga => ⟨"mudga", .herb, .low⟩
  | .kapota => ⟨"kapota", .animate, .high⟩
  | .trapu => ⟨"trapu", .other, .high⟩
  | .jatu => ⟨"jatu", .other, .high⟩

structure Request where
  genitive : Bool := true
  sense : B086.Sense := .product
  useAs : B086.Use := .ordinary
  deriving DecidableEq, Repr

def Request.context (q : Request) : B086.Context :=
  { genitive := q.genitive, sense := q.sense, useAs := q.useAs }

inductive Suffix where
  | an | anj | mayat
  deriving DecidableEq, Repr

def read? : B086.Affix → Option Suffix
  | .an => some .an
  | .anj => some .anj
  | .mayat => some .mayat
  | _ => none

def Suffix.early : Suffix → B086.Affix
  | .an => .an
  | .anj => .anj
  | .mayat => .mayat

def Suffix.late : Suffix → B087.Affix
  | .an => .«aṇ»
  | .anj => .«añ»
  | .mayat => .«mayaṭ»

def select (b : Base) (q : Request) : List Suffix :=
  (B086.material b.src q.context).filterMap read?

/-- The normal form of the earlier selection excluding optional mayaṭ. -/
def special : Base → List Suffix
  | .palasa | .karira => [.an, .anj]
  | .kapota => [.anj]
  | _ => [.an]

-- coverage: 4.3.136 | lexical | The included bilvādi tree and herb both have core aṇ.
-- coverage: 4.3.141 | lexical | Both initial pitch outcomes give the aṇ and añ alternatives on palāśa and karīra.
-- coverage: 4.3.154 | lexical | The animate kapota core agrees with the later animal rule.
-- connects: Panini.Batch.B086 | Panini.Batch.B087 | lexical | Translate core affixes in both directions and compare the animal choice before adding optional mayaṭ.
theorem lexical (b : Base) :
    B086.core b.src = (special b).map Suffix.early ∧
    ((special b).map Suffix.late = B087.choices (.animal .kapota) .ordinary ↔
      b = .kapota) ∧
    B086.bySound Base.palasa.src.stem Base.palasa.src.initialPitch = .anj ∧
    B086.bySound Base.karira.src.stem Base.karira.src.initialPitch = .an := by
  cases b <;> decide

theorem core_eq (b : Base) :
    B086.core b.src = (special b).map Suffix.early := (lexical b).1

-- coverage: 4.3.143 | selection | On these sources ordinary non-food, non-clothing speech adds mayaṭ even alongside special affixes.
theorem selection (b : Base) (q : Request) :
    select b q = if B086.inScope b.src.kind q.context then
        if q.useAs = .ordinary then .mayat :: special b else special b
      else [] := by
  have hf : b.src.stem ≠ "pizwa" := by cases b <;> decide
  have hv : B086.vrddha b.src.stem = false ∧ b.src.stem ∉ B086.saraGroup := by
    cases b <;> decide
  have hi : ((special b).map Suffix.early).filterMap read? = special b := by
    cases b <;> rfl
  simp only [select, B086.material, hf, false_and, if_false, B086.generalChoices,
    hv.1, hv.2, Bool.false_eq_true, or_self, core_eq, Request.context, true_and]
  split <;> try split
  all_goals simp [read?, hi]

/-- No loss or duplication at the conversion between the two inventories. -/
theorem preserved (b : Base) (q : Request) :
    (select b q).map Suffix.early = B086.material b.src q.context := by
  rw [selection]
  have hf : b.src.stem ≠ "pizwa" := by cases b <;> decide
  have hv : B086.vrddha b.src.stem = false ∧ b.src.stem ∉ B086.saraGroup := by
    cases b <;> decide
  simp only [B086.material, hf, false_and, if_false, B086.generalChoices,
    hv.1, hv.2, Bool.false_eq_true, or_self, core_eq, Request.context, true_and]
  split <;> try split
  all_goals rfl

-- coverage: 4.3.134 | scope | Genitive products are licensed on all seven inputs. An unrelated meaning yields no path.
-- coverage: 4.3.135 | scope | Parts are restricted to the included animal, herb and three trees, excluding tin and lac.
theorem scope (b : Base) (q : Request) :
    select b q ≠ [] ↔ q.genitive = true ∧
      (q.sense = .product ∨ (q.sense = .part ∧ b ≠ .trapu ∧ b ≠ .jatu)) := by
  have h := B086.materialScope b.src q.context
  rw [← preserved] at h
  simp only [ne_eq, List.map_eq_nil_iff] at h
  rw [ne_eq, h]
  cases b <;> cases q with
    | mk g s u => cases s <;> simp [B086.inScope, Base.src, Request.context]

/-! ## Compose the grade, the bha operation and the exponent -/

def Suffix.marker : Suffix → B170.Marker
  | .an => .nit
  | .anj => .nyit
  | .mayat => .plain

def graded (s : String) (a : Suffix) :=
  B170.strengthen (.taddhita a.marker false) (B086.prepared s a.early)

/-- The vowel-initial exponents condition bha here. The m-initial
exponent leaves the final vowel in place. Tin and lac have acquired ṣ
before the vowel-final test. -/
def join (xs : List Char) (a : Suffix) : String :=
  let bha := a.late.body.toList.head?.any B158.vowel
  String.mk (if bha then B158.aiEdit (.tad .other) xs else xs) ++ a.late.body

def render (s : String) (a : Suffix) := join (graded s a) a

-- coverage: 6.4.148 | join_a | Final a drops before the two vowel-initial secondary suffixes and survives before mayaṭ.
-- connects: Panini.Batch.B158 | Panini.Batch.B087 | join_a | The surface exponent determines whether the final vowel is subject to deletion.
theorem join_a (xs : List Char) :
    join (xs ++ ['a']) .an = String.mk (xs ++ ['a']) ∧
    join (xs ++ ['a']) .anj = String.mk (xs ++ ['a']) ∧
    join (xs ++ ['a']) .mayat = String.mk (xs ++ ['a']) ++ "maya" := by
  have h := (B158.ai_loss xs 'a' (by decide) .other).1
  change String.mk (B158.aiEdit (.tad .other) (xs ++ ['a'])) ++ "a" =
      String.mk (xs ++ ['a']) ∧
    String.mk (B158.aiEdit (.tad .other) (xs ++ ['a'])) ++ "a" =
      String.mk (xs ++ ['a']) ∧ _
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 4.3.138 | suk | Trapu and jatu have ṣuk before aṇ, precluding final vowel loss there.
-- connects: Panini.Batch.B086 | Panini.Batch.B170 | suk | The u-final exceptions receive ṣ before grading, while mayaṭ leaves the original stem intact.
theorem suk (b : Base) (h : b = .trapu ∨ b = .jatu) :
    B086.bySound b.src.stem b.src.initialPitch = .anj ∧
    B086.prepared b.src.stem .an = b.src.stem.data ++ ['z'] ∧
    B086.prepared b.src.stem .mayat = b.src.stem.data ∧
    (graded b.src.stem .an).getLast? = some 'z' ∧
    render b.src.stem .an = (if b = .trapu then "trApuza" else "jAtuza") := by
  rcases h with rfl | rfl <;> decide

def available (b : Base) := Suffix.mayat :: special b

theorem subset {b : Base} {q : Request} {a : Suffix}
    (ha : a ∈ select b q) : a ∈ available b := by
  rw [selection] at ha
  split at ha
  · split at ha
    · exact ha
    · exact List.mem_cons_of_mem _ ha
  · contradiction

-- coverage: 7.2.117 | first_grade | The initial vowel is strengthened for both marked suffixes on every eligible base, with no change for mayaṭ.
-- coverage: 1.1.73 | first_grade | Exactly the two marked derivatives become vṛddha in the seven-base comparison.
-- connects: Panini.Batch.B170 | Panini.Batch.B004 | first_grade | The strengthened initial vowel is read back from the complete stem.
-- connects: Panini.Batch.B170 | Panini.Batch.B086 | first_grade | Check the staged grade and final vowel rule against the earlier independent spelling.
theorem first_grade (b : Base) (a : Suffix) (ha : a ∈ available b) :
    graded b.src.stem a =
      (if a = .mayat then b.src.stem.data
       else B086.strengthen (B086.prepared b.src.stem a.early)) ∧
    render b.src.stem a = B086.spell b.src.stem a.early ∧
    (B004.initialGrade (render b.src.stem a).data = true ↔ a ≠ .mayat) := by
  revert ha
  cases b <;> cases a <;> decide

def stems (b : Base) (q : Request) : List String :=
  (select b q).map (render b.src.stem)

-- connects: Panini.Batch.B086 | Panini.Batch.B158 | all_stems | Agreement with the spelling list for every request, preserving repeated spellings and list order.
theorem all_stems (b : Base) (q : Request) :
    stems b q = B086.forms b.src q.context := by
  rw [stems, B086.forms, ← preserved, List.map_map]
  exact List.map_congr_left fun a ha => (first_grade b a (subset ha)).2.1

/-! ## Test the earlier suffix in a new derivation -/

def relation : B086.Sense → B087.Sense
  | .product => .«vikāra»
  | .part => .avayava
  | .unrelated => .unrelated

structure Path where
  base : Base
  suffix : Suffix
  deriving DecidableEq, Repr

def Path.stem (p : Path) := render p.base.src.stem p.suffix

def Path.prior (p : Path) : List B086.Affix :=
  B086.generalChoices ⟨p.stem, .other, .high⟩ {}

def Path.next? (p : Path) (q : Request) : Option Suffix :=
  if B004.initialGrade p.stem.data then
    if B087.nextSuffix (relation q.sense) p.suffix.late = .«añ» then some .anj
    else p.prior.head?.bind read?
  else none

def Path.product? (p : Path) (q : Request) : Option String :=
  (p.next? q).map (render p.stem)

-- coverage: 4.3.144 | default_mayat | The vṛddha criterion alone suffices for obligatory general mayaṭ at a new ordinary product step, before considering the earlier marker.
-- connects: Panini.Batch.B004 | Panini.Batch.B086 | default_mayat | The initial-grade test implies the speech default on any such derivative.
theorem default_mayat (s : String) (h : B004.initialGrade s.data = true) :
    B086.generalChoices ⟨s, .other, .high⟩ {} = [.mayat] := by
  apply (B086.compulsoryMayat _).mpr
  left
  change (s.toList.find? B086.isVowel).any (fun v => ['A', 'E', 'O'].contains v) = true at h
  change B086.vrddha s = true
  unfold B086.vrddha
  cases hf : s.toList.find? B086.isVowel with
  | none => rw [hf] at h; contradiction
  | some c =>
    rw [hf] at h
    simp at h
    rcases h with rfl | rfl | rfl <;> rfl

theorem relevant {p : Path} {q : Request} (ha : p.suffix ∈ select p.base q) :
    relation q.sense ≠ .unrelated := by
  have h := ((scope p.base q).mp (List.ne_nil_of_mem ha)).2
  rcases h with h | ⟨h, _⟩ <;> rw [h] <;> decide

-- coverage: 4.3.155 | next_suffix | A first product or part in añ forces further product añ over the vṛddha default. Aṇ leaves mayaṭ intact.
-- connects: Panini.Batch.B086 | Panini.Batch.B087 | next_suffix | Keep the earlier affix identity through spelling so the ñit exception can override the new general choice.
theorem next_suffix {p : Path} {q : Request} (ha : p.suffix ∈ select p.base q) :
    p.next? q = match p.suffix with
      | .an => some .mayat
      | .anj => some .anj
      | .mayat => none := by
  have h : B004.initialGrade p.stem.data = true ↔ p.suffix ≠ .mayat :=
    (first_grade _ _ (subset ha)).2.2
  unfold Path.next?
  split
  · rename_i hv
    have prior : p.prior = [.mayat] := default_mayat _ hv
    have hn := h.mp hv
    simp only [B087.nextSuffix, relevant ha, ne_eq, prior]
    cases e : p.suffix <;> simp_all [Suffix.late, B087.Affix.«ñit», read?]
  · rename_i hv
    have hm : p.suffix = .mayat := Decidable.of_not_not (mt h.mpr hv)
    rw [hm]

theorem product_stem {p : Path} {q : Request} (ha : p.suffix ∈ select p.base q) :
    p.product? q = match p.suffix with
      | .an => some (p.stem ++ "maya")
      | .anj => some p.stem
      | .mayat => none := by
  rw [Path.product?, next_suffix ha]
  have hs := subset ha
  revert hs
  clear ha
  cases p with
  | mk b a => cases b <;> cases a <;> decide

/-- Once the first rederivation is admitted, each further abstract
suffix step in B087 retains that choice. This concerns suffixes only. -/
-- connects: Panini.Batch.B086 | Panini.Batch.B087 | stable_suffix | An earlier licensed material suffix and sense seed the repeated product selector for any number of further steps.
theorem stable_suffix {p : Path} {q : Request} {a : Suffix}
    (ha : p.suffix ∈ select p.base q) (hn : p.next? q = some a) (n : Nat) :
    B087.iterateSuffix n (B087.nextSuffix (relation q.sense) p.suffix.late) = a.late := by
  rw [next_suffix ha] at hn
  cases e : p.suffix with
  | an =>
    rw [e] at hn
    cases hn
    simp only [B087.nextSuffix, Suffix.late, B087.Affix.«ñit», Bool.false_eq_true,
      and_false, if_false]
    induction n with
    | zero => rfl
    | succ _ ih => rw [B087.iterateSuffix, ih]; rfl
  | anj =>
    rw [e] at hn
    cases hn
    exact B087.repeatedDerivation _ _ (relevant ha) (by decide) n
  | mayat => rw [e] at hn; contradiction

/-! ## Inversion with an unknown lexical source -/

def lexicon : List Base := [.palasa, .karira, .bilva, .mudga, .kapota, .trapu, .jatu]

def paths (q : Request) : List Path :=
  lexicon.flatMap fun b => (select b q).map (Path.mk b)

/-- The first column includes every licensed derivative. The second is
populated only for the vṛddha continuation treated above. -/
def derive (q : Request) : List (String × Option String) :=
  (paths q).map fun p => (p.stem, p.product? q)

def analyze (q : Request) (word : String) : List Path :=
  (paths q).filter fun p => p.stem == word

def analyzePair (q : Request) (word product : String) : List Path :=
  (analyze q word).filter fun p => p.product? q == some product

theorem mem_paths (p : Path) (q : Request) :
    p ∈ paths q ↔ p.suffix ∈ select p.base q := by
  have hb : p.base ∈ lexicon := by cases p.base <;> decide
  cases p with
  | mk b a =>
    change b ∈ lexicon at hb
    simp [paths, hb]

theorem maximal {q : Request} {p : Path} (h : p ∈ paths q) : p ∈ paths {} := by
  rw [mem_paths]
  have he : select p.base {} = available p.base := by cases p.base <;> rfl
  rw [he]
  exact subset ((mem_paths ..).mp h)

theorem inverse_iff (p : Path) (q : Request) (w : String) :
    p ∈ analyze q w ↔ p.suffix ∈ select p.base q ∧ p.stem = w := by
  simp [analyze, mem_paths]

theorem pair_iff (p : Path) (q : Request) (w w' : String) :
    p ∈ analyzePair q w w' ↔
      p.suffix ∈ select p.base q ∧ p.stem = w ∧ p.product? q = some w' := by
  simp [analyzePair, inverse_iff, and_assoc]

/-- The only possible collision in the full search space. -/
def twins (p r : Path) : Bool :=
  (p.base == .palasa || p.base == .karira) && p.base == r.base &&
    ((p.suffix == .an && r.suffix == .anj) || (p.suffix == .anj && r.suffix == .an))

private theorem collision_table :
    ∀ p ∈ paths {}, ∀ r ∈ paths {}, p.stem = r.stem ↔ p = r ∨ twins p r := by
  decide +kernel

theorem collision_iff {p r : Path} {q q' : Request} (h : p ∈ paths q) (k : r ∈ paths q') :
    p.stem = r.stem ↔ p = r ∨ twins p r :=
  collision_table p (maximal h) r (maximal k)

private theorem same_context {p r : Path} {q : Request}
    (h : p ∈ paths q) (ht : twins p r = true) : r ∈ paths q := by
  simp [twins] at ht
  obtain ⟨⟨hb, he⟩, ha⟩ := ht
  rw [mem_paths, ← he, selection]
  rw [mem_paths, selection] at h
  split at h
  · rename_i hs
    rw [if_pos hs]
    rcases hb with hb | hb <;> rcases ha with ha | ha <;>
      split <;> simp [special, hb, ha.2]
  · contradiction

/-- A same-spelling alternative with the other nasal marker really is
available under the very same request. -/
theorem readings_iff {p : Path} {q : Request} (h : p ∈ paths q) (r : Path) :
    r ∈ analyze q p.stem ↔ p = r ∨ twins p r := by
  constructor
  · intro k
    obtain ⟨hr, he⟩ := List.mem_filter.mp k
    exact (collision_iff h hr).mp (eq_of_beq he).symm
  · intro he
    have hr : r ∈ paths q := by
      rcases he with rfl | ht
      · exact h
      · exact same_context h ht
    exact List.mem_filter.mpr ⟨hr, beq_iff_eq.mpr ((collision_iff h hr).mpr he).symm⟩

private theorem longer (s : String) : s ++ "maya" ≠ s := by
  intro h
  have hl := congrArg (fun w : String => w.data.length) h
  simp [String.data_append, show "maya".data = ['m','a','y','a'] from rfl] at hl

/-- The two observations identify the source and first suffix, even
if one request is for a part and the other for a product. -/
-- connects: Panini.Batch.B086 | Panini.Batch.B087 | separation | Exactly the first-stage collisions are separated by the later ñit test, independently of which licensed initial sense was used.
theorem separation {p r : Path} {q q' : Request} (h : p ∈ paths q) (k : r ∈ paths q') :
    p.stem = r.stem ∧ p.product? q = r.product? q' ↔ p = r := by
  rw [product_stem ((mem_paths ..).mp h), product_stem ((mem_paths ..).mp k)]
  constructor
  · rintro ⟨e, e'⟩
    rcases (collision_iff h k).mp e with eq | ht
    · exact eq
    simp only [twins, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
    rcases ht.2 with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [ha, hb, e] at e'
      exact False.elim (longer _ (Option.some.inj e'))
    · rw [ha, hb, e] at e'
      exact False.elim (longer _ (Option.some.inj e'.symm))
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem recover {p : Path} {q : Request} {w : String}
    (h : p ∈ paths q) (hp : p.product? q = some w) (r : Path) :
    r ∈ analyzePair q p.stem w ↔ r = p := by
  rw [pair_iff, ← mem_paths, ← hp]
  constructor
  · rintro ⟨hr, he⟩
    exact (separation hr h).mp he
  · rintro rfl
    exact ⟨h, rfl, rfl⟩

theorem paths_nodup (q : Request) : (paths q).Nodup := by
  cases q with
  | mk g s u => cases g <;> cases s <;> cases u <;> decide +kernel

theorem derive_nodup (q : Request) : (derive q).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (paths_nodup q)
  intro p r hp hr hpr he
  exact hpr ((separation hp hr).mp (Prod.mk.inj he))

private theorem singleton {xs : List Path} {p : Path} (hn : xs.Nodup)
    (h : ∀ r, r ∈ xs ↔ r = p) : xs = [p] := by
  cases xs with
  | nil => have := (h p).mpr rfl; contradiction
  | cons x xs =>
    have hx := (h x).mp (by simp)
    subst x
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hy := (h y).mp (by simp)
      subst y
      simp at hn

/-- The inverse search returns exactly one entry on generated pairs,
including multiplicity, and no entries on rejected pairs. -/
theorem exact_search (q : Request) (word product : String) :
    (analyzePair q word product).length =
      if (word, some product) ∈ derive q then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨p, hp, e⟩ := List.mem_map.mp h
    obtain ⟨rfl, he⟩ := Prod.mk.inj e
    have nd : (analyzePair q p.stem product).Nodup :=
      List.Pairwise.filter _ (List.Pairwise.filter _ (paths_nodup q))
    rw [singleton nd (recover hp he)]
    rfl
  · rename_i h
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨ha, hs, he⟩ := (pair_iff ..).mp hp
    exact h (List.mem_map.mpr ⟨p, (mem_paths ..).mpr ha, Prod.ext hs he⟩)

/-! ## Checked positive and negative controls -/

theorem first_examples :
    stems .palasa {} = ["palASamaya", "pAlASa", "pAlASa"] ∧
    stems .karira {sense := .part} = ["karIramaya", "kArIra", "kArIra"] ∧
    stems .kapota {sense := .part} = ["kapotamaya", "kApota"] ∧
    stems .mudga {useAs := .food} = ["mOdga"] ∧
    stems .trapu {} = ["trapumaya", "trApuza"] ∧
    stems .trapu {sense := .part} = [] ∧
    stems .jatu {genitive := false} = [] ∧
    stems .bilva {sense := .unrelated} = [] := by decide +kernel

theorem ambiguity_examples :
    analyze {} "pAlASa" = [⟨.palasa,.an⟩, ⟨.palasa,.anj⟩] ∧
    analyzePair {} "pAlASa" "pAlASa" = [⟨.palasa,.anj⟩] ∧
    analyzePair {} "pAlASa" "pAlASamaya" = [⟨.palasa,.an⟩] ∧
    analyzePair {} "pAlASa" "palASamaya" = [] ∧
    analyzePair {sense := .part} "kArIra" "kArIra" = [⟨.karira,.anj⟩] ∧
    analyzePair {sense := .part} "kArIra" "kArIramaya" = [⟨.karira,.an⟩] := by
  decide +kernel

theorem independent_examples :
    analyzePair {} "bElva" "bElvamaya" = [⟨.bilva,.an⟩] ∧
    analyzePair {} "bElva" "bElva" = [] ∧
    analyzePair {} "kApota" "kApota" = [⟨.kapota,.anj⟩] ∧
    analyzePair {} "kApota" "kApotamaya" = [] ∧
    analyze {useAs := .food} "mudgamaya" = [] ∧
    analyze {sense := .part} "jAtuza" = [] := by decide +kernel

end Panini.Derivation.Material
