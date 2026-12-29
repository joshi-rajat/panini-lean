import Panini.Batch.B016
import Panini.Batch.B017
import Panini.Batch.B024
import Panini.Grammar.Paradigm

/-!
# Verbal placement or a case relation

One indeclinable prādi occurrence with a proposed interpretation.
A candidate host represents an independently possible verbal association.
Absence of a relational prescription cannot supply that association. When
one is available, B016 supplies both gati and upasarga. A successful
karmapravacanīya analysis overrides it here. When resolution leaves a
verbal link we test the order of the two distinct, uncombined units as
in B017. We do not infer phonological contact from Vedic association.

Follow the Kāśikā on 1.4.80–91 and 2.3.8–10. In 84 use a causal sign,
in 85 the army and river type of connection, in 89 the ablative limit
construction, in 90 distinguish indication from exclusion. The numerical
comparisons represent strict inferiority in rank and excess in quantity
on separate scales. Each nominal prediction concerns one linked token.

* https://sa.wikisource.org/wiki/काशिकावृत्तिः/प्रथमोध्यायः
* https://sanskritvidya.com/panini/1/4/82
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.89.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.90.htm
* https://ashtadhyayi.github.io/suutra/2.3/2.3.8/
* https://sanskritvidya.com/panini/2/3/9
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.10.htm

Only placement is compared across registers. Inflection below uses
ordinary common masculine and neuter short-a stems with Paradigm's
assumptions, including pause forms. These are predictions for the
dependent alone. Lexical suitability of each reading is presupposed.
-/

namespace Panini.Derivation.PreverbPlacement

open Batch Grammar Integration
open B017 (Particle Register Analysis)
open B063 (Case Count)
open Paradigm (Gender)

inductive Reading where
  | unmarked
  | cause
  | association
  | rank (subject standard : Nat)
  | measure (total base : Nat)
  | exclusion
  | limit (edge : B017.Boundary)
  | reference (kind : B017.Reference)
  deriving DecidableEq, Repr

def frame : Reading → B017.Frame
  | .unmarked => .other
  | .cause => .causalSign
  | .association => .association
  | .rank a b => .rank a b
  | .measure a b => .measure a b
  | .exclusion => .exclusion
  | .limit e => .limit e
  | .reference k => .reference k

def word : Particle → B016.Word
  | .anu => .anu | .upa => .upa | .apa => .apa | .pari => .pari
  | .ang => .aang | .prati => .prati | .abhi => .abhi | .adhi => .adhi
  | .su => .su | .ati => .ati | .api => .api

def prior (p : Particle) (v : Option B016.Verb) : Option B017.Verbal :=
  if (B016.classify (B016.particle (word p)) v).upasarga then some .upasarga else none

theorem prior_iff (p : Particle) (v : Option B016.Verb) :
    prior p v = some .upasarga ↔ v ≠ none := by
  cases v with
  | none => simp [prior, B016.classify]
  | some v =>
    have he : B016.classify (B016.particle (word p)) (some v) = ⟨.required, true⟩ :=
      (B016.combinedDesignation _ _ _ _).mpr ⟨by simp, rfl, by cases p <;> decide⟩
    simp [prior, he]

/-- An independent test on the supplied interpretation. No lexical
word in this inventory automatically imposes a relation by itself. -/
def licenses (p : Particle) : Reading → Prop
  | .unmarked => False
  | .cause | .association => p = .anu
  | .rank a b => a < b ∧ (p = .anu ∨ p = .upa)
  | .measure a b => b < a ∧ p = .upa
  | .exclusion => p = .apa ∨ p = .pari
  | .limit _ => p = .ang
  | .reference k =>
      (p = .prati ∨ p = .pari ∨ p = .anu) ∨ (p = .abhi ∧ k ≠ .share)

theorem licensed_iff (p : Particle) (s : Reading) :
    p ∈ B017.candidates (frame s) ↔ licenses p s := by
  cases s with
  | rank a b => by_cases h : a < b <;> simp [frame, B017.candidates, licenses, h]
  | measure a b => by_cases h : b < a <;> simp [frame, B017.candidates, licenses, h]
  | reference k =>
    by_cases h : k = .share <;>
      simp [frame, B017.candidates, B017.referenceParticles, licenses, h, or_assoc]
  | _ => simp [frame, B017.candidates, licenses]

structure Site where
  particle : Nat
  root : Nat
  linked : Option B016.Verb
  deriving DecidableEq, Repr

/-- Resolve the designation before filtering for placement. An
unclassified fallback carries no positive analysis in this fragment. -/
def resolve (reg : Register) (q : Site) (p : Particle) (s : Reading) : List Analysis :=
  (B017.analyses p (frame s) (prior p q.linked)).filter fun a =>
    a != .fallback none && B017.verbalCheck reg q.particle q.root a != some false

-- coverage: 1.4.83 | relational_iff | The scoped designation survives regardless of the proposed verb's position.
-- coverage: 1.4.84 | relational_iff | Causal sign selects anu and the accusative under the heading.
-- coverage: 1.4.85 | relational_iff | The selected association reading of anu survives even when ordinary verbal placement would fail.
-- coverage: 1.4.90 | relational_iff | All four reference readings preempt the placement check with prati, pari or anu.
-- coverage: 1.4.91 | relational_iff | Among the reference readings abhi excludes precisely the share interpretation.
theorem relational_iff (reg : Register) (q : Site) (p : Particle) (s : Reading)
    (c : Option B017.Case) :
    .kp c ∈ resolve reg q p s ↔ licenses p s ∧ c = B017.dependent (frame s) := by
  simp [resolve, B017.scope_iff, licensed_iff, B017.verbalCheck]

private theorem preverb (p : Particle) (s : Reading) (v : Option B016.Verb) :
    .fallback (some .upasarga) ∈ B017.analyses p (frame s) (prior p v) ↔
      ¬licenses p s ∧ v ≠ none := by
  have h : frame s ≠ .authority .beforeKr := by cases s <;> simp [frame]
  by_cases hp : p ∈ B017.candidates (frame s) <;>
    simp [B017.analyses, hp, h, ← licensed_iff, eq_comm (a := some B017.Verbal.upasarga),
      prior_iff]

-- coverage: 1.4.60 | verbal_iff | Only a supplied verbal link passes the prādi classification into the placement check.
-- coverage: 1.4.81 | verbal_iff | Vedic order can be reversed exactly when a verbal analysis survives and the slots differ.
-- coverage: 1.4.82 | verbal_iff | Vedic separation in either order after testing the competing relational interpretations.
-- connects: Panini.Batch.B016 | Panini.Batch.B017 | verbal_iff | Test the earlier designation against semantic displacement and both orders of placement.
theorem verbal_iff (reg : Register) (q : Site) (p : Particle) (s : Reading) :
    .fallback (some .upasarga) ∈ resolve reg q p s ↔
      ¬licenses p s ∧ q.linked ≠ none ∧
        (q.root = q.particle + 1 ∨ reg = .vedic ∧ q.root ≠ q.particle) := by
  cases reg <;>
    simp [resolve, preverb, B017.verbalCheck, B017.ordinary_placement, B017.vedic_distinct,
      and_assoc]
  omega

/-- Keep the analyses of possible verbal hosts in their original order.
Different analyses at the same token are allowed. -/
def hosts (reg : Register) (i : Nat) (p : Particle) (s : Reading)
    (vs : List (Nat × B016.Verb)) : List (Nat × B016.Verb) :=
  vs.filter fun jv => decide (.fallback (some .upasarga) ∈
    resolve reg ⟨i, jv.1, some jv.2⟩ p s)

theorem mem_hosts (reg : Register) (i : Nat) (p : Particle) (s : Reading)
    (vs : List (Nat × B016.Verb)) (j : Nat) (v : B016.Verb) :
    (j, v) ∈ hosts reg i p s vs ↔ (j, v) ∈ vs ∧ ¬licenses p s ∧
      (j = i + 1 ∨ reg = .vedic ∧ j ≠ i) := by
  simp [hosts, verbal_iff]

-- coverage: 1.4.80 | ordinary_host_unique | Surviving ordinary host hypotheses must point to the same token, even across lexical analyses.
theorem ordinary_host_unique {i j k : Nat} {p : Particle} {s : Reading}
    {vs : List (Nat × B016.Verb)} {v w : B016.Verb}
    (hj : (j, v) ∈ hosts .ordinary i p s vs) (hk : (k, w) ∈ hosts .ordinary i p s vs) :
    j = k := by
  simp [mem_hosts] at hj hk
  exact hj.2.2.trans hk.2.2.symm

theorem additional_host (i j : Nat) (v : B016.Verb) (p : Particle) (s : Reading)
    (vs : List (Nat × B016.Verb)) :
    ((j, v) ∈ hosts .vedic i p s vs ∧ (j, v) ∉ hosts .ordinary i p s vs) ↔
      (j, v) ∈ vs ∧ ¬licenses p s ∧ (j < i ∨ i + 1 < j) := by
  by_cases h : (j, v) ∈ vs <;> by_cases l : licenses p s <;>
    simp [mem_hosts, h, l] <;> omega

def project : Analysis → Option Case
  | .kp (some .accusative) => some .acc
  | .kp (some .ablative) => some .abl
  | .kp (some .locative) => some .loc
  | _ => none

def rows (q : Site) (p : Particle) (s : Reading) (dependent target : Nat) : List Case :=
  if dependent = target then (resolve .ordinary q p s).filterMap project else []

/-- This value is used only on a licensed interpretation. -/
def row : Reading → Case
  | .measure .. => .loc
  | .limit _ | .exclusion => .abl
  | _ => .acc

theorem rows_eq (q : Site) (p : Particle) (s : Reading) (d x : Nat) :
    rows q p s d x = if d = x ∧ p ∈ B017.candidates (frame s) then [row s] else [] := by
  have h : frame s ≠ .authority .beforeKr := by cases s <;> simp [frame]
  by_cases hl : d = x
  · by_cases hp : p ∈ B017.candidates (frame s)
    · simp [rows, hl, resolve, B017.analyses, hp, h, B017.verbalCheck]
      cases s <;> try rfl
      simp [frame, B017.candidates] at hp
    · simp [rows, hl, resolve, B017.analyses, hp, project]
  · simp [rows, hl]

-- coverage: 2.3.8 | row_iff | Accusative is restricted to the linked token and yields to the excess, exclusion and limit readings in scope.
theorem row_iff (q : Site) (p : Particle) (s : Reading) (d x : Nat) (c : Case) :
    c ∈ rows q p s d x ↔ d = x ∧ licenses p s ∧ c = row s := by
  rw [rows_eq, ← licensed_iff]
  split <;> simp_all

/-! Compare the overlapping interpretations in B024. Its indication key
here denotes an ordinary landmark. Its excess key presupposes strict
excess. This comparison does not identify it with rank or equality. -/

def particle24 : B024.Particle → Particle
  | .anu => .anu | .prati => .prati | .pari => .pari | .upa => .upa
  | .adhi => .adhi | .apa => .apa | .ang => .ang

def row24 : B024.Vibhakti → Case
  | .acc => .acc | .ins => .instr | .dat => .dat | .abl => .abl | .loc => .loc

def linked24 (p : B024.Particle) (s : B024.Sense) (d x : Nat) : List Case :=
  (B024.govern (.particle p s) d x).map row24

-- coverage: 1.4.88 | overlap | Exclusion with apa or pari is distinguished from the landmark use of pari.
-- coverage: 1.4.89 | overlap | The selected ablative āṅ construction feeds the same case computation for either endpoint convention.
-- coverage: 2.3.9 | overlap | A positive excess makes upa eligible for the linked locative, equality and deficiency fail.
-- coverage: 2.3.10 | overlap | Compare the two ablative environments against independent linked-token governance.
-- connects: Panini.Batch.B017 | Panini.Batch.B024 | overlap | Agreement on the shared seven particle keys for landmark, exclusion, boundary and qualified excess.
theorem overlap (q : Site) (p : B024.Particle) (e : B017.Boundary) (a b d x : Nat) :
    rows q (particle24 p) (.reference .landmark) d x = linked24 p .indication d x ∧
    rows q (particle24 p) .exclusion d x = linked24 p .exclusion d x ∧
    rows q (particle24 p) (.limit e) d x = linked24 p .limit d x ∧
    rows q (particle24 p) (.measure a b) d x =
      (if b < a then linked24 p .excess d x else []) := by
  simp only [rows_eq, frame, B017.candidates]
  by_cases h : d = x <;> by_cases k : b < a <;>
    simp only [h, k, row, linked24, B024.govern, B024.guarded, decide_true, decide_false,
      Bool.false_eq_true, if_true, if_false, true_and, false_and] <;>
    cases p <;> decide

/-! ## Reading the dependent in either direction -/

structure Query where
  site : Site
  particle : Particle
  dependent : Nat
  target : Nat
  stem : String
  gender : Gender
  deriving Repr

def generate (q : Query) (s : Reading) (count : Nat) : List String :=
  (rows q.site q.particle s q.dependent q.target).flatMap fun c =>
    (Paradigm.derive? q.stem q.gender c count).getD []

/-- Search the complete paradigm first. Retain the compatible semantic
hypotheses and their possible numbers in the supplied hypothesis order. -/
def recover (q : Query) (ss : List Reading) (form : String) : List (Reading × Count) :=
  ss.flatMap fun s =>
    (Paradigm.analyze q.stem q.gender form).filterMap fun cn =>
      if cn.1 ∈ rows q.site q.particle s q.dependent q.target then some (s, cn.2)
      else none

theorem mem_recover (q : Query) (ss : List Reading) (s : Reading) (form : String)
    (n : Count) :
    (s, n) ∈ recover q ss form ↔ s ∈ ss ∧ q.dependent = q.target ∧ licenses q.particle s ∧
      (row s, n) ∈ Paradigm.analyze q.stem q.gender form := by
  simp only [recover, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨s', hs, ⟨c, n'⟩, hw, e⟩
    split at e
    · rename_i h
      rw [row_iff] at h
      change q.dependent = q.target ∧ licenses q.particle s' ∧ c = row s' at h
      cases e
      rw [h.2.2] at hw
      exact ⟨hs, h.1, h.2.1, hw⟩
    · contradiction
  · rintro ⟨hs, hx, hl, hw⟩
    refine ⟨s, hs, (row s, n), hw, if_pos ?_⟩
    exact (row_iff _ _ _ _ _ _).mpr ⟨hx, hl, rfl⟩

theorem mem_generate (q : Query) (s : Reading) (k : Nat) (form : String) :
    form ∈ generate q s k ↔
      q.dependent = q.target ∧ licenses q.particle s ∧
      ∃ n, NumberCase.number? k = some n ∧
        (row s, n) ∈ Paradigm.analyze q.stem q.gender form := by
  rw [generate, rows_eq, ← Paradigm.derive_inverse_iff]
  split
  · rename_i h
    rw [licensed_iff] at h
    cases hw : Paradigm.derive? q.stem q.gender (row s) k <;>
      simp [h.1, h.2, hw]
  · rename_i h
    rw [licensed_iff] at h
    simp [← and_assoc, h]

-- connects: Panini.Batch.B017 | Panini.Grammar.Paradigm | inverse | Agreement between a count-driven derivation and a full paradigm search for each proposed relation.
theorem inverse (q : Query) (ss : List Reading) (s : Reading) (k : Nat) (form : String) :
    (s ∈ ss ∧ form ∈ generate q s k) ↔
      ∃ n, NumberCase.number? k = some n ∧ (s, n) ∈ recover q ss form := by
  simp only [mem_generate, mem_recover]
  constructor
  · rintro ⟨hs, hx, hl, n, hk, hw⟩
    exact ⟨n, hk, hs, hx, hl, hw⟩
  · rintro ⟨n, hk, hs, hx, hl, hw⟩
    exact ⟨hs, hx, hl, n, hk, hw⟩

/-- No count or interpretation is fixed in advance. Both readings
must be available for the same particle and the same linked token. -/
def Shared (q : Query) (s t : Reading) (k l : Nat) : Prop :=
  ∃ form ∈ generate q s k, form ∈ generate q t l

theorem shared_iff (q : Query) (s t : Reading) (k l : Nat) {base : String}
    (hb : Retroflex.base? q.stem = some base) :
    Shared q s t k l ↔ q.dependent = q.target ∧
      licenses q.particle s ∧ licenses q.particle t ∧
      ∃ m n, NumberCase.number? k = some m ∧ NumberCase.number? l = some n ∧
        (row t, n) ∈ Paradigm.readings q.gender (row s) m := by
  simp only [Shared, mem_generate, Paradigm.analyze, hb, Paradigm.mem_search_iff,
    ← Paradigm.syncretism_iff base]
  constructor
  · rintro ⟨form, ⟨hd, hs, m, hk, hs'⟩, _, ht, n, hl, ht'⟩
    exact ⟨hd, hs, ht, m, n, hk, hl, form, hs', ht'⟩
  · rintro ⟨hd, hs, ht, m, n, hk, hl, form, hs', ht'⟩
    exact ⟨form, ⟨hd, hs, m, hk, hs'⟩, hd, ht, n, hl, ht'⟩

-- coverage: 1.4.86 | upa_ambiguity | Anu can express strict inferiority but cannot supply the opposed excess reading of the same nominal.
-- coverage: 1.4.87 | upa_ambiguity | Across the two upa comparisons, a form can be shared exactly by the neuter accusative dual and locative singular.
-- connects: Panini.Batch.B017 | Panini.Grammar.Paradigm | upa_ambiguity | Exact numerical, lexical and inflectional conditions for two comparison readings of one spelling.
theorem upa_ambiguity (q : Query) (a b total standard k l : Nat) {base : String}
    (hb : Retroflex.base? q.stem = some base) :
    Shared q (.rank a b) (.measure total standard) k l ↔
      q.dependent = q.target ∧ a < b ∧ standard < total ∧ q.particle = .upa ∧
        q.gender = .neuter ∧ k = 2 ∧ l = 1 := by
  have clash (g : Gender) (m n : Count) :
      (Case.loc, n) ∈ Paradigm.readings g .acc m ↔
        g = .neuter ∧ m = .du ∧ n = .sg := by
    cases g <;> cases m <;> cases n <;> decide
  rw [shared_iff _ _ _ _ _ hb]
  simp only [licenses, row, clash, ← (NumberCase.count_iff k).2.2.1,
    ← (NumberCase.count_iff l).2.1]
  constructor
  · rintro ⟨hd, ⟨ha, _⟩, ⟨ht, hp⟩, _, _, hk, hl, hg, rfl, rfl⟩
    exact ⟨hd, ha, ht, hp, hg, hk, hl⟩
  · rintro ⟨hd, ha, ht, hp, hg, hk, hl⟩
    exact ⟨hd, ⟨ha, Or.inr hp⟩, ⟨ht, hp⟩, .du, .sg, hk, hl, hg, rfl, rfl⟩

-- coverage: 1.4.88 | exclusion_separate | Pari cannot hide the exclusion versus reference distinction in a shared nominal spelling, even if number is unknown.
theorem exclusion_separate (q : Query) (r : B017.Reference) (k l : Nat) {base : String}
    (hb : Retroflex.base? q.stem = some base) :
    ¬Shared q .exclusion (.reference r) k l := by
  rw [shared_iff _ _ _ _ _ hb]
  rintro ⟨_, _, _, m, n, _, _, hc⟩
  change (Case.acc, n) ∈ Paradigm.readings q.gender .abl m at hc
  cases q.gender <;> cases m <;> cases n <;> simp [Paradigm.readings] at hc

/-- Endpoints can provide evidence unavailable from inflection. We
interpret a positive observation as inclusion of the queried site. -/
def boundaryReadings (q : Query) (k stop site : Nat) (form : String) :
    List B017.Boundary :=
  [B017.Boundary.exclusive, .inclusive].filter fun e =>
    B017.reaches e stop site && decide (form ∈ generate q (.limit e) k)

-- coverage: 1.4.89 | endpoint | With a licensed ablative form, only a positive observation right at the limit isolates the inclusive reading.
theorem endpoint (q : Query) (k stop site : Nat) (form : String)
    (h : form ∈ generate q (.limit .exclusive) k) :
    boundaryReadings q k stop site form =
      if site < stop then [.exclusive, .inclusive]
      else if site = stop then [.inclusive] else [] := by
  have same : generate q (.limit .inclusive) k = generate q (.limit .exclusive) k := by
    simp [generate, rows_eq, frame, B017.candidates, row]
  by_cases a : site < stop
  · simp [boundaryReadings, B017.reaches, same, h, a]
  · by_cases b : site = stop <;> simp [boundaryReadings, B017.reaches, same, h, a, b]

private def proposals : List (Nat × B016.Verb) :=
  [(1, .gam), (4, .i), (6, .gam), (8, .i)]

theorem placement_examples :
    hosts .ordinary 5 .ang .unmarked proposals = [(6, .gam)] ∧
    hosts .vedic 5 .ang .unmarked proposals = proposals ∧
    hosts .vedic 5 .ang (.limit .inclusive) proposals = [] ∧
    resolve .ordinary ⟨5, 6, none⟩ .abhi (.reference .share) = [] ∧
    resolve .ordinary ⟨5, 6, some .gam⟩ .abhi (.reference .share) =
      [.fallback (some .upasarga)] ∧
    resolve .ordinary ⟨5, 6, some .gam⟩ .abhi (.reference .landmark) =
      [.kp (some .accusative)] := by decide

/-- Schematic analyses of one common noun. The lexical choice illustrates
the inflectional ambiguity without proposing an attested sentence. -/
private def comparison : Query :=
  ⟨⟨5, 7, none⟩, .upa, 2, 2, "phala", .neuter⟩

theorem nominal_examples :
    generate comparison (.rank 1 3) 2 = ["phale"] ∧
    generate comparison (.measure 4 3) 1 = ["phale"] ∧
    recover comparison [.rank 1 3, .rank 3 3, .measure 4 3, .measure 3 3] "phale" =
      [(.rank 1 3, .du), (.measure 4 3, .sg)] ∧
    generate {comparison with target := 3} (.measure 4 3) 1 = [] ∧
    generate {comparison with particle := .anu} (.measure 4 3) 1 = [] ∧
    generate {comparison with particle := .pari} .exclusion 1 = ["phalāt", "phalād"] ∧
    boundaryReadings {comparison with particle := .ang} 1 10 10 "phalād" =
      [.inclusive] := by decide

end Panini.Derivation.PreverbPlacement
