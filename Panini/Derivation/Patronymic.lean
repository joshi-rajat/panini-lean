import Panini.Batch.B007
import Panini.Batch.B068
import Panini.Batch.B069
import Panini.Batch.B070
import Panini.Batch.B071
import Panini.Batch.B197

/-!
# Descent from five named ancestors

The input names the original ancestor, not the immediately preceding
relative. Assume the choice to use a taddhita in the descent sense,
the masculine readings of B068, and B071's coherent kinship data, including
its restricted senior collateral test. The Boolean tests compatibility
with a genitive base. Children are outside the gotra/yuvan question.

We apply B071's address rule to the *designation*, even at depth two.
The theorem `chronology_iff` locates precisely where the simpler reading
of distance in B068 would lose a path. Neither the stored depth nor the
family is changed to implement respectful address. We exclude regional
alternatives, gotra elision, accent and case endings. Outputs precede any
further taddhita. The last section separately tests luk on affix paths.

Kāśikāvṛtti examples and readings
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.90.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.91.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.94.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.101.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.156.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.166.htm
-/

namespace Panini.Derivation.Patronymic

open Batch
open B071 (Family Tone Designation)

inductive Founder where
  | garga | vatsa | daksa | upagu | yaska
  deriving DecidableEq, Repr

def Founder.name : Founder → String
  | .garga => "garga"
  | .vatsa => "vatsa"
  | .daksa => "dakṣa"
  | .upagu => "upagu"
  | .yaska => "yaska"

/-- Convert just the contrasts needed by the SLP1 vowel and ṇatva tests
on the IAST stems here. In particular au is a single vowel. -/
private def slp : List Char → List Char
  | [] => []
  | 'a' :: 'u' :: tail => 'O' :: slp tail
  | 'ā' :: tail => 'A' :: slp tail
  | 'ṣ' :: tail => 'z' :: slp tail
  | x :: tail => x :: slp tail

/-- Only āyana and āyani have a dental n here. Test its entire left
context in the word, after the exponent and the base have been joined. -/
private def natva (s : String) : String :=
  match s.toList.reverse with
  | x :: 'n' :: rev =>
    let left := rev.reverse
    let c := if B197.inPada (slp left) = 'R' then 'ṇ' else 'n'
    String.mk (left ++ [c, x])
  | _ => s

structure Base where
  stem : String
  source : B071.GotraSource

/-- Realize the inner affix supplied by B068.gotra. In the selected lexicon
only Upagu requires the u → av boundary before a. The two yañ bases end
in short a. The caller handles lexical eligibility. -/
def base (n : Founder) (g : B068.Affix) : Option Base :=
  let graded := String.mk (B069.strengthen n.name.toList.dropLast)
  match g with
  | .«yañ» => some ⟨graded ++ "ya", .«yañ»⟩
  | .«iñ» => some ⟨B069.render n.name (B069.plain .iNj), .«iñ»⟩
  | .«aṇ» =>
    let stem := if n = .upagu then graded ++ "ava" else B069.render n.name (B069.plain .aN)
    some ⟨stem, .«aṇ»⟩
  | _ => none

def outer : B071.Affix → Option (B068.Affix × B070.Affix)
  | .«iñ» => some (.«iñ», .inj)
  | .«phiñ» => some (.«phiñ», .phinj)
  | .phak => some (.phak, .phak)
  | _ => none

structure Reading where
  path : B068.Path
  stem : String
  deriving DecidableEq, Repr

def finish (g : B068.Affix) (b : Base) : Option B071.Step → Option Reading
  | none => some ⟨[g], b.stem⟩
  | some step => do
    guard (step.base = String.mk (slp b.stem.toList) ∧ step.augment = .bare)
    let (suffix, affix) ← outer step.affix
    return ⟨[g, suffix], natva (B070.render b.stem affix)⟩

def derive (n : Founder) (f : Family) (t : Tone) (genitive : Bool) : List Reading :=
  if genitive then
    (B068.gotra n.name {}).flatMap fun g =>
      match base n g with
      | none => []
      | some b =>
        (B071.continuations f t (String.mk (slp b.stem.toList)) b.source).filterMap (finish g b)
  else []

/-- Reference outputs independent of the stem, vowel and ṇatva computations. -/
def reference : Founder → Designation → Reading
  | .garga, .gotra => ⟨[.«yañ»], "gārgya"⟩
  | .garga, .yuvan => ⟨[.«yañ», .phak], "gārgyāyaṇa"⟩
  | .vatsa, .gotra => ⟨[.«yañ»], "vātsya"⟩
  | .vatsa, .yuvan => ⟨[.«yañ», .phak], "vātsyāyana"⟩
  | .daksa, .gotra => ⟨[.«iñ»], "dākṣi"⟩
  | .daksa, .yuvan => ⟨[.«iñ», .phak], "dākṣāyaṇa"⟩
  | .upagu, .gotra => ⟨[.«aṇ»], "aupagava"⟩
  | .upagu, .yuvan => ⟨[.«aṇ», .«iñ»], "aupagavi"⟩
  | .yaska, .gotra => ⟨[.«aṇ»], "yāska"⟩
  | .yaska, .yuvan => ⟨[.«aṇ», .«phiñ»], "yāskāyani"⟩

private def step (b : Base) : Designation → Option B071.Step
  | .gotra => none
  | .yuvan => some (B071.younger (String.mk (slp b.stem.toList)) b.source)

private theorem ready (n : Founder) :
    ∃ g b, B068.gotra n.name {} = [g] ∧ base n g = some b ∧
      ∀ d, finish g b (step b d) = some (reference n d) := by
  cases n
  · exact ⟨.«yañ», ⟨"gārgya", .«yañ»⟩, by decide, rfl, by intro d; cases d <;> decide⟩
  · exact ⟨.«yañ», ⟨"vātsya", .«yañ»⟩, by decide, rfl, by intro d; cases d <;> decide⟩
  · exact ⟨.«iñ», ⟨"dākṣi", .«iñ»⟩, by decide, rfl, by intro d; cases d <;> decide⟩
  · exact ⟨.«aṇ», ⟨"aupagava", .«aṇ»⟩, by decide, rfl, by intro d; cases d <;> decide⟩
  · exact ⟨.«aṇ», ⟨"yāska", .«aṇ»⟩, by decide, rfl, by intro d; cases d <;> decide⟩

-- coverage: 4.1.95 | derive_eq | Dakṣa has iñ in gotra and retains its derivational source under further phak
-- coverage: 4.1.101 | derive_eq | The yañ and iñ bases yield phak when the kinship and tone analysis chooses yuvan
-- coverage: 4.1.105 | derive_eq | Garga and Vatsa follow the gotra yañ branch before either continuation
-- coverage: 4.1.112 | derive_eq | In the Yaska example the inner aṇ gives yāska, which can then feed the younger formation
-- coverage: 4.1.156 | derive_eq | Yāska receives phiñ while longer aupagava receives iñ on the yuvan reading
-- coverage: 8.4.2 | derive_eq | In the rendered phak stems the scan through intervening sounds gives ṇ after r and ṣ but n in vātsyāyana
-- connects: Panini.Batch.B068 | Panini.Batch.B071 | derive_eq | Gotra affix selection feeds address-sensitive continuation and the vowel count test
-- connects: Panini.Batch.B069 | Panini.Batch.B070 | derive_eq | The initial strengthening and inner stem are inputs to the outer suffix renderer
-- connects: Panini.Batch.B070 | Panini.Batch.B197 | derive_eq | Apply single-pada nasal retroflexion to joined stems with a penultimate n
theorem derive_eq (n : Founder) (f : Family) (t : Tone) (genitive : Bool) :
    derive n f t genitive =
      if genitive then (B071.address f t).map (reference n) else [] := by
  obtain ⟨g, b, hg, hb, he⟩ := ready n
  have hs (ds : List Designation) :
      (ds.map (step b)).filterMap (finish g b) = ds.map (reference n) := by
    induction ds with
    | nil => rfl
    | cons d ds ih => simp [List.filterMap_cons, he, ih]
  cases genitive with
  | false => rfl
  | true =>
    simp only [derive, hg, hb, List.flatMap_cons, List.flatMap_nil, List.append_nil, if_true]
    exact hs (B071.address f t)

/-- Compare our outputs with the two precomputed family spellings in the
grammatical-number fragment. That fragment also has a separate founder grade. -/
-- connects: Panini.Batch.B007 | Panini.Batch.B071 | family_forms | Independent family spellings agree after restricting the grade by kinship and tone
theorem family_forms (k : B007.Family) (f : Family) (t : Tone) :
    let n : Founder := match k with | .garga => .garga | .vatsa => .vatsa
    (derive n f t true).map Reading.stem =
      (B071.address f t).map fun d =>
        B007.patronymic k (match d with | .gotra => .gotra | .yuvan => .yuvan) := by
  dsimp only
  rw [derive_eq, if_pos rfl, List.map_map]
  apply List.map_congr_left
  intro d _
  cases k <;> cases d <;> rfl

/-! ## Can one just pass a Boolean yuvan request to the distance model? -/

def chronological (n : Founder) (f : Family) (t : Tone) : List B068.Path :=
  (B071.address f t).flatMap fun d =>
    B068.derive n.name {} true (.descent f.depth) (d == .yuvan)

private theorem beyond (n : Founder) (d : Designation) (k : Nat) :
    B068.derive n.name {} true (.descent (k+3)) (d == .yuvan) = [(reference n d).path] := by
  change B068.derive n.name {} true (.descent 3) (d == .yuvan) = _
  cases n <;> cases d <;> decide

private theorem atTwo (n : Founder) (d : Designation) :
    B068.derive n.name {} true (.descent 2) (d == .yuvan) = [(reference n .gotra).path] := by
  cases n <;> cases d <;> decide

-- coverage: 4.1.93 | chronology_iff | Every chosen gotra path agrees with a single suffix from the original ancestor in the distance model
-- coverage: 4.1.94 | chronology_iff | Both models agree on all yuvan paths beyond the grandson for these five masculine descent readings
-- coverage: 4.1.166 | chronology_iff | Respectful address of a grandson is exactly the obstruction to using the unmodified distance test
-- connects: Panini.Batch.B068 | Panini.Batch.B071 | chronology_iff | Exact domain of agreement between address-sensitive continuations and passing a yuvan request to the distance selector
theorem chronology_iff (n : Founder) (f : Family) (t : Tone) :
    (derive n f t true).map Reading.path = chronological n f t ↔
      f.depth ≠ 2 ∨ t ≠ .respect := by
  rw [derive_eq, if_pos rfl, List.map_map]
  unfold chronological
  by_cases h : 3 ≤ f.depth
  · have h₂ : f.depth ≠ 2 := by omega
    have e : f.depth = f.depth - 3 + 3 := by omega
    rw [iff_true_intro (Or.inl h₂ : f.depth ≠ 2 ∨ t ≠ .respect), iff_true, e]
    induction B071.address f t with
    | nil => rfl
    | cons d ds ih => simp only [List.map_cons, List.flatMap_cons, beyond, List.singleton_append,
                                Function.comp_apply, ih]
  by_cases h₂ : f.depth = 2
  · have hg := (B071.grandsonThreshold f).2 h₂
    have hne : (reference n .yuvan).path ≠ (reference n .gotra).path := by cases n <;> decide
    cases t <;> simp [B071.address, hg, h₂, atTwo, hne]
  · have h₁ : f.depth < 2 := by omega
    cases t <;> simp [B071.address, B071.ordinary, h₁, h₂]

/-! ## Recovering the founder and designation from the stem -/

/-- Eligibility without constructing a list. Only censure can reverse a
mandatory younger status. With no mandatory trigger, senior collateral
kin or respect can license an additional yuvan form. -/
def eligible (f : Family) (t : Tone) : Designation → Prop
  | .gotra => 2 ≤ f.depth ∧
      (f.depth = 2 ∨ (f.livingAncestor || f.elderBrother) = false ∨ t = .censure)
  | .yuvan => 2 ≤ f.depth ∧
      (t = .respect ∨ (3 ≤ f.depth ∧ (f.livingAncestor || f.elderBrother || f.seniorKin) = true))

private theorem mem_address (f : Family) (t : Tone) (d : Designation) :
    d ∈ B071.address f t ↔ eligible f t d := by
  by_cases h : 3 ≤ f.depth
  · have h₂ : 2 ≤ f.depth := by omega
    have hne : f.depth ≠ 2 := by omega
    unfold B071.address
    rw [B071.fourthOnward f h]
    cases d <;> simp only [eligible, h, h₂, hne] <;>
      cases (f.livingAncestor || f.elderBrother) <;> cases f.seniorKin <;> cases t <;> decide
  by_cases h₂ : f.depth = 2
  · unfold B071.address
    rw [(B071.grandsonThreshold f).2 h₂]
    cases d <;> cases t <;> simp [eligible, h₂]
  · have h₁ : f.depth < 2 := by omega
    cases d <;> cases t <;>
      simp [B071.address, B071.ordinary, h₁, eligible, Nat.not_le.mpr h₁]

theorem spelling_injective (n m : Founder) (d e : Designation) :
    (reference n d).stem = (reference m e).stem ↔ n = m ∧ d = e := by
  cases n <;> cases m <;> cases d <;> cases e <;> decide

-- coverage: 4.1.92 | spelling_iff | Every licensed stem requires genitive compatibility for this selected descent construction
-- coverage: 4.1.162 | spelling_iff | Neither grade is licensed under two ancestral links in the five-founder model
-- coverage: 4.1.163 | spelling_iff | Beyond depth two any living ancestor excludes gotra spellings except in censure
-- coverage: 4.1.164 | spelling_iff | A living elder brother has the same effect as a living ancestor from depth three on
-- coverage: 4.1.165 | spelling_iff | Under the senior collateral test living kin can add a yuvan spelling without excluding gotra
-- coverage: 4.1.167 | spelling_iff | Censure restores the gotra spelling while preserving the yuvan option in a mandatory younger case
theorem spelling_iff (n m : Founder) (f : Family) (t : Tone) (genitive : Bool)
    (d : Designation) :
    (reference m d).stem ∈ (derive n f t genitive).map Reading.stem ↔
      genitive = true ∧ n = m ∧ eligible f t d := by
  rw [derive_eq, ← mem_address]
  cases genitive with
  | false => simp
  | true =>
    rw [if_pos rfl, List.map_map, List.mem_map]
    simp only [Function.comp_apply, spelling_injective, true_and]
    constructor
    · rintro ⟨e, he, hn, rfl⟩
      exact ⟨hn, he⟩
    · rintro ⟨hn, hd⟩
      exact ⟨d, hd, hn, rfl⟩

/-- Analyze a bare IAST stem before luk. A successful lexical match
still needs to satisfy the family and tone conditions. -/
def identify (s : String) : Option (Founder × Designation) :=
  let founders : List Founder := [.garga, .vatsa, .daksa, .upagu, .yaska]
  let grades : List Designation := [.gotra, .yuvan]
  let pairs := founders.flatMap fun n => grades.map fun d => (n, d)
  pairs.find? fun p => (reference p.1 p.2).stem == s

theorem identify_iff (s : String) (n : Founder) (d : Designation) :
    identify s = some (n, d) ↔ (reference n d).stem = s := by
  constructor
  · intro h
    unfold identify at h
    have hs := List.find?_some h
    exact eq_of_beq hs
  · rintro rfl
    cases n <;> cases d <;> decide

/-- Both directions cover arbitrary query strings, including unknown
spellings. No search over the family or the address is needed. -/
theorem inverse (s : String) (n : Founder) (f : Family) (t : Tone) (genitive : Bool) :
    s ∈ (derive n f t genitive).map Reading.stem ↔
      genitive = true ∧ ∃ d, identify s = some (n, d) ∧ eligible f t d := by
  constructor
  · rw [derive_eq]
    cases genitive with
    | false => simp
    | true =>
      rw [if_pos rfl, List.map_map, List.mem_map]
      rintro ⟨d, hd, hs⟩
      exact ⟨rfl, d, (identify_iff _ _ _).mpr hs, (mem_address _ _ _).mp hd⟩
  · rintro ⟨hg, d, hi, hd⟩
    rw [← (identify_iff _ _ _).mp hi]
    exact (spelling_iff _ _ _ _ _ _).mpr ⟨hg, rfl, hd⟩

example :
    identify "gārgyāyaṇa" = some (.garga, .yuvan) ∧
    identify "gārgyāyana" = none ∧ identify "vātsyāyaṇa" = none := by decide

/-! ## Continuing the derivation

Keep the founder fixed. A path records markers but no spelling, so it
cannot distinguish Garga from Vatsa. We test the new affix for vowel
onset and membership in the prāg-dīvyatīya domain. We do not attach it.
Repeated paths from different readings are intentionally retained.
-/

def beforeFurther (n : Founder) (f : Family) (t : Tone) (domain vowel : Bool) :
    List B068.Path :=
  (derive n f t true).flatMap fun a => B068.beforeFurther domain vowel a.path

private theorem witness (n : Founder) (f : Family) (t : Tone) (domain vowel : Bool)
    (p : B068.Path) :
    p ∈ beforeFurther n f t domain vowel ↔
      ∃ d, eligible f t d ∧ p ∈ B068.beforeFurther domain vowel (reference n d).path := by
  rw [beforeFurther, derive_eq, if_pos rfl, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hp⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    exact ⟨d, (mem_address _ _ _).mp hd, hp⟩
  · rintro ⟨d, hd, hp⟩
    exact ⟨_, List.mem_map.mpr ⟨d, (mem_address _ _ _).mpr hd, rfl⟩, hp⟩

/-- Even a mandatory younger designation can leave only the inner
affix visible. Without these two conditions it cannot do so. -/
-- coverage: 4.1.90 | bare_path_iff | Younger iñ disappears before a vowel-initial affix in the given domain, allowing the inner path alone
-- coverage: 4.1.91 | bare_path_iff | The optional elision of phak and phiñ likewise allows a bare inner path for any licensed yuvan
-- connects: Panini.Batch.B068 | Panini.Batch.B071 | bare_path_iff | Characterize every source of a bare path after luk using the same family and form of address
theorem bare_path_iff (n : Founder) (f : Family) (t : Tone) (domain vowel : Bool) :
    (reference n .gotra).path ∈ beforeFurther n f t domain vowel ↔
      eligible f t .gotra ∨ (eligible f t .yuvan ∧ domain = true ∧ vowel = true) := by
  have present : (reference n .gotra).path ∈
      B068.beforeFurther domain vowel (reference n .gotra).path := by
    cases n <;> cases domain <;> cases vowel <;> decide
  have erased : (reference n .gotra).path ∈
      B068.beforeFurther domain vowel (reference n .yuvan).path ↔
      domain = true ∧ vowel = true := by
    cases n <;> cases domain <;> cases vowel <;> decide
  rw [witness]
  constructor
  · rintro ⟨d, hd, hp⟩
    cases d with
    | gotra => exact Or.inl hd
    | yuvan => exact Or.inr ⟨hd, erased.mp hp⟩
  · rintro (hg | ⟨hy, he⟩)
    · exact ⟨.gotra, hg, present⟩
    · exact ⟨.yuvan, hy, erased.mpr he⟩

-- coverage: 4.1.90 | full_path_iff | In the triggering context only Upagu among the five loses the option to keep the younger affix
-- coverage: 4.1.91 | full_path_iff | Retention of phak or phiñ remains possible for every family that licenses the younger reading
theorem full_path_iff (n : Founder) (f : Family) (t : Tone) (domain vowel : Bool) :
    (reference n .yuvan).path ∈ beforeFurther n f t domain vowel ↔
      eligible f t .yuvan ∧ (domain = false ∨ vowel = false ∨ n ≠ .upagu) := by
  have impossible : (reference n .yuvan).path ∉
      B068.beforeFurther domain vowel (reference n .gotra).path := by
    cases n <;> cases domain <;> cases vowel <;> decide
  have retained : (reference n .yuvan).path ∈
      B068.beforeFurther domain vowel (reference n .yuvan).path ↔
      domain = false ∨ vowel = false ∨ n ≠ .upagu := by
    cases n <;> cases domain <;> cases vowel <;> decide
  rw [witness]
  constructor
  · rintro ⟨d, hd, hp⟩
    cases d with
    | gotra => exact False.elim (impossible hp)
    | yuvan => exact ⟨hd, retained.mp hp⟩
  · rintro ⟨hy, hr⟩
    exact ⟨.yuvan, hy, retained.mpr hr⟩

private def grandson : Family :=
  { subject := ⟨60, true⟩, ancestors := [⟨30, true⟩, ⟨0, false⟩] }

private def greatGrandson : Family :=
  { subject := ⟨90, true⟩, ancestors := grandson.subject :: grandson.ancestors }

example :
    (derive .daksa grandson .respect true).map Reading.stem = ["dākṣi", "dākṣāyaṇa"] ∧
    chronological .daksa grandson .respect = [[.«iñ»], [.«iñ»]] ∧
    (derive .daksa grandson .neutral true).map Reading.stem = B069.nameForms "dakṣa" ∧
    derive .daksa grandson .respect false = [] := by decide

example :
    (derive .upagu greatGrandson .neutral true).map Reading.stem =
      (B070.forms "aupagava").map Prod.snd ∧
    (derive .upagu greatGrandson .censure true).map Reading.stem = ["aupagava", "aupagavi"] ∧
    beforeFurther .upagu greatGrandson .neutral true true = [[.«aṇ»]] ∧
    beforeFurther .yaska greatGrandson .neutral true true = [[.«aṇ»], [.«aṇ», .«phiñ»]] := by
  decide

end Panini.Derivation.Patronymic
