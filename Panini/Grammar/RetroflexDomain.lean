import Panini.Batch.B197
import Panini.Batch.B198
import Panini.Batch.B199

/-!
# What crosses the boundary before one dental n?

Input is SLP1 split as source | gap n rest. We decide the selected site
before any subsequent sandhi. In particular R is ṇ, z is ṣ and f/F are
ṛ/ṝ. The boundary and derivation are inputs. The code never infers them
from a spelling. The ordinary word-final prohibition excludes special
survivals such as the vocative of √an. For cross-member decisions only
the source can license the change. An independently triggered nasal in
the second member needs its own internal analysis.

Readings follow the Kāśikā as in the imported modules. See in particular
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.4.11.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.4.12.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.4.13.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.4.34.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.4.35.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.4.37.htm
-/

namespace Panini.Grammar.RetroflexDomain

open Batch

/-! ### A bounded summary computed in one pass -/

structure Summary where
  active : Bool
  clear : Bool
  last : Option Char
  vowels : Nat
  velar : Bool
  deriving Repr, DecidableEq

def empty : Summary := ⟨false, true, none, 0, false⟩

def add (s : Summary) (c : Char) : Summary :=
  ⟨B198.step s.active c, s.clear && B198.transparent c, some c,
   min 2 (s.vowels + if B198.vowel c then 1 else 0), s.velar || B198.velar c⟩

def summarize (xs : List Char) : Summary := xs.foldl add empty

/-- Only the distinctions zero, one and at least two matter for 8.4.12. -/
def join (s t : Summary) : Summary :=
  ⟨t.active || (s.active && t.clear), s.clear && t.clear, t.last.or s.last,
   min 2 (s.vowels + t.vowels), s.velar || t.velar⟩

private def spec (xs : List Char) : Summary :=
  ⟨xs.foldl B198.step false, xs.all B198.transparent, xs.getLast?,
   min 2 (xs.filter B198.vowel).length, xs.any B198.velar⟩

private theorem spec_add (xs : List Char) (c : Char) :
    add (spec xs) c = spec (xs ++ [c]) := by
  cases hv : B198.vowel c <;>
    simp [spec, add, List.foldl_append, List.filter_append, hv] <;> omega

theorem summarize_eq (xs : List Char) :
    summarize xs = ⟨xs.foldl B198.step false, xs.all B198.transparent, xs.getLast?,
      min 2 (xs.filter B198.vowel).length, xs.any B198.velar⟩ := by
  have aux (ys pre : List Char) : ys.foldl add (spec pre) = spec (pre ++ ys) := by
    induction ys generalizing pre with
    | nil => simp
    | cons c ys ih => rw [List.foldl_cons, spec_add, ih]; simp
  exact aux xs []

private theorem effect (xs : List Char) (active : Bool) :
    xs.foldl B198.step active =
      (xs.foldl B198.step false || (active && xs.all B198.transparent)) := by
  induction xs generalizing active with
  | nil => simp
  | cons c xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (B198.step false c), List.all_cons]
    unfold B198.step
    cases active <;> cases B198.trigger c <;> cases B198.transparent c <;> simp

/-- Source and gap may themselves be assembled from any number of
separately summarized chunks. No character data are needed to join them. -/
theorem summarize_append (xs ys : List Char) :
    summarize (xs ++ ys) = join (summarize xs) (summarize ys) := by
  simp only [summarize_eq, join, List.foldl_append, List.all_append, List.any_append,
    List.getLast?_append, List.filter_append, List.length_append]
  rw [effect ys (xs.foldl B198.step false)]
  congr 1
  omega

/-- A caller with precomputed chunks can discard their text and fold
just their summaries. Chunk boundaries here have no grammatical force. -/
def combine (chunks : List Summary) : Summary := chunks.foldl join empty

theorem combine_correct (xs : List (List Char)) :
    combine (xs.map summarize) = summarize xs.flatten := by
  have aux (ys : List (List Char)) (pre : List Char) :
      (ys.map summarize).foldl join (summarize pre) = summarize (pre ++ ys.flatten) := by
    induction ys generalizing pre with
    | nil => simp
    | cons head rest ih =>
      rw [List.map_cons, List.foldl_cons, ← summarize_append, ih]
      simp
  exact aux xs []

theorem combine_bounded (chunks : List (List Char)) :
    (combine (chunks.map summarize)).vowels ≤ 2 := by
  rw [combine_correct, summarize_eq]
  exact Nat.min_le_left _ _

theorem transparent_agree (c : Char) :
    B197.transparent false c = B198.transparent c := by
  have split₁ : "hyvrkKgGNpPbBmM".toList =
      "hyvr".toList ++ "kKgGN".toList ++ "pPbBmM".toList := rfl
  have split₂ : "hyvrpPbBmM".toList = "hyvr".toList ++ "pPbBmM".toList := rfl
  rw [Bool.eq_iff_iff]
  simp only [B197.transparent, B198.transparent, B198.velar, split₁, split₂,
    Bool.false_and, Bool.not_false, Bool.and_true, Bool.or_eq_true,
    List.contains_iff_mem, List.mem_append]
  change B198.vowel c = true ∨ _ ↔ _
  simp only [or_assoc, or_left_comm, or_comm]

-- connects: Panini.Batch.B197 | Panini.Batch.B198 | scan_agree | Reversed nearest-first scan and forward fold agree on every complete left context.
theorem scan_agree (xs : List Char) :
    B197.scan false xs.reverse = xs.foldl B198.step false := by
  have aux (ys pre : List Char) :
      B197.scan false (ys ++ pre.reverse) =
        ys.reverse.foldl B198.step (B197.scan false pre.reverse) := by
    induction ys with
    | nil => simp
    | cons c ys ih =>
      simp only [List.cons_append, B197.scan, List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil, ih, B198.step, transparent_agree]
      rw [Bool.and_comm]
      rfl
  simpa [B197.scan] using aux xs.reverse []

theorem internal_agree (xs : List Char) :
    B197.inPada xs = if (summarize xs).active then 'R' else 'n' := by
  rw [B197.inPada, scan_agree, summarize_eq]

/-!
### Domain and grammatical history

The nominal operation is limited to the inherited 8.4.11 sites, with
the B198 assumption that all relevant vowels and velars are in the gap.
Use .other as a negative control. The compound route takes both the
final-g filter of B197's default reading of agaḥ and B198's final-ṣ
filter. The comparison theorems below explicitly delimit the overlaps.

For a kṛt target, .general is B198's domain outside subsequent lexical
exceptions. The flag is the retained ṇic history. In .direct the base
is the B199 noncausative analysis at affixation. A base's visible
spelling at the target may already reflect intervening grade changes.
See https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.4.29.htm
and https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.4.30.htm .
-/

inductive History where
  | general (nic : Bool)
  | direct (base : B199.Base)
  deriving DecidableEq

inductive Boundary where
  | internal
  | word
  | compound (site : B198.NominalSite)
  | krt (history : History)
  deriving DecidableEq

def sourcePath (src gap : Summary) : Bool :=
  src.active && src.last != some 'z' && gap.clear

/-- A new word resets the scan. In a compound or preverb analysis, the
gap can transmit the source but cannot originate the cross-boundary path. -/
def path (cut : Boundary) (src gap : Summary) : Bool :=
  match cut with
  | .internal => (join src gap).active
  | .word => gap.active
  | .compound _ => src.last != some 'g' && sourcePath src gap
  | .krt _ => sourcePath src gap

def krtPolicy : History → B198.Treatment
  | .general nic => if nic then .both else .change
  | .direct b =>
    if b ∈ B199.excludedBases then .keep
    else if B199.nasalCluster b.segments then
      if b.segments.head?.any B199.ic then .change else .keep
    else if B199.consonantFirst b.segments && B199.icPenult b.segments then .both
    else .change

/-- Treatment only if the path is available and the target is nonfinal. -/
def policy (cut : Boundary) (gap : Summary) : B198.Treatment :=
  match cut with
  | .internal | .word => .change
  | .compound site =>
    if site = .other then .keep
    else if gap.vowels == 1 || gap.velar then .change else .both
  | .krt h => if B198.vowel (gap.last.getD '_') then krtPolicy h else .keep

def choose (cut : Boundary) (src gap : Summary) (rest : String) : B198.Treatment :=
  if path cut src gap && rest != "" then policy cut gap else .keep

def outcome (cut : Boundary) (src gap rest : String) : B198.Treatment :=
  choose cut (summarize src.toList) (summarize gap.toList) rest

def forms (cut : Boundary) (src gap rest : String) : List String :=
  (outcome cut src gap rest).variants.map fun nasal => src ++ gap ++ nasal ++ rest

/-- An independent positional description of a trigger surviving to the
right edge, in the natural order of the input. -/
def Survives (xs : List Char) : Prop :=
  ∃ pre c post, xs = pre ++ c :: post ∧ B198.trigger c = true ∧
    post.all B198.transparent = true

-- coverage: 8.4.2 | active_iff | The complete preceding sequence contains a trigger followed only by allowed interveners, including an empty gap.
theorem active_iff (xs : List Char) : (summarize xs).active = true ↔ Survives xs := by
  simp [summarize_eq, B198.scan_spec, Survives]

def Licensed (cut : Boundary) (src gap : List Char) : Prop :=
  match cut with
  | .internal => Survives (src ++ gap)
  | .word => Survives gap
  | .compound _ => src.getLast? ≠ some 'g' ∧ Survives src ∧
      src.getLast? ≠ some 'z' ∧ gap.all B198.transparent = true
  | .krt _ => Survives src ∧ src.getLast? ≠ some 'z' ∧ gap.all B198.transparent = true

theorem path_iff (cut : Boundary) (src gap : List Char) :
    path cut (summarize src) (summarize gap) = true ↔ Licensed cut src gap := by
  cases cut with
  | internal => rw [path, ← summarize_append, active_iff]; rfl
  | word => exact active_iff gap
  | compound _ | krt _ =>
    simp [path, sourcePath, Licensed, ← active_iff, summarize_eq, and_assoc]

/-- All three possibilities. Failure may come from the domain, the final
position, or a lexical/morphological veto after a successful scan. -/
theorem decision_iff (cut : Boundary) (src gap rest : String) :
    let ok := Licensed cut src.toList gap.toList ∧ rest ≠ ""
    let p := policy cut (summarize gap.toList)
    (outcome cut src gap rest = .keep ↔ ¬ok ∨ p = .keep) ∧
    (outcome cut src gap rest = .change ↔ ok ∧ p = .change) ∧
    (outcome cut src gap rest = .both ↔ ok ∧ p = .both) := by
  simp only [outcome, choose, Bool.and_eq_true, ← path_iff, bne_iff_ne]
  split <;> simp_all

-- coverage: 8.4.37 | ordinary_final | Final n stays dental in all four selected ordinary domains, excluding the √an vocative.
theorem ordinary_final (cut : Boundary) (src gap : String) :
    forms cut src gap "" = [src ++ gap ++ "n"] := by
  simp [forms, outcome, choose, B198.Treatment.variants]

-- coverage: 8.4.1 | boundary_loss | Exact loss of ordinary same-word retroflexion on introducing an independent word boundary.
/-- Inserting a word boundary removes a mandatory change precisely when
the source survives, the gap is transparent and no fresh trigger survives
inside that gap. In particular, a new word need not be trigger-free. -/
theorem boundary_loss (src gap rest : String) :
    (outcome .internal src gap rest = .change ∧ outcome .word src gap rest = .keep) ↔
      rest ≠ "" ∧ Survives src.toList ∧ gap.toList.all B198.transparent = true ∧
        ¬ Survives gap.toList := by
  simp only [outcome, choose, path, join, policy, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ← active_iff]
  have hc : (summarize gap.toList).clear = gap.toList.all B198.transparent := by
    rw [summarize_eq]
  rw [hc]
  by_cases hr : rest = ""
  · simp [hr]
  · cases hg : (summarize gap.toList).active <;> simp [hr]

/-! ### Comparisons on shared domains -/

theorem source_agree (src gap : String) :
    sourcePath (summarize src.toList) (summarize gap.toList) = B198.reaches src gap := by
  simp [sourcePath, B198.reaches, B198.pending, summarize_eq]

private theorem link_eq (src gap : String) :
    B197.link src gap =
      (src.toList.getLast? != some 'g' && B198.pending src && gap.toList.all B198.transparent) := by
  have ht : B197.transparent false = B198.transparent := funext transparent_agree
  have hd : (B197.GScope.finalG == .interveningG) = false := by decide
  simp [B197.link, B198.pending, ht, hd, scan_agree]

-- connects: Panini.Batch.B197 | Panini.Batch.B198 | filters_differ | Characterize every difference between B197's default link and the B198 cross-boundary test.
/-- A domain difference, independent of nominal-site eligibility. The
first filter tests final g and the second final ṣ. The two vetoes are
observable precisely when the common phonological test has succeeded. -/
theorem filters_differ (src gap : String) :
    B197.link src gap ≠ B198.reaches src gap ↔
      B198.pending src = true ∧ gap.toList.all B198.transparent = true ∧
        (src.toList.getLast? = some 'g' ∨ src.toList.getLast? = some 'z') := by
  rw [link_eq, B198.reaches]
  cases B198.pending src <;> cases gap.toList.all B198.transparent <;>
    simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and] <;> try simp
  by_cases hg : src.data.getLast? = some 'g'
  · simp [hg]
  by_cases hz : src.data.getLast? = some 'z'
  · simp [hz]
  simp [hg, hz, bne_iff_ne.mpr hg, bne_iff_ne.mpr hz]

theorem joint_path (src gap : String) (site : B198.NominalSite) :
    path (.compound site) (summarize src.toList) (summarize gap.toList) =
      (B197.link src gap && B198.reaches src gap) := by
  rw [path, source_agree, link_eq, B198.reaches]
  have hs : (summarize src.toList).last = src.toList.getLast? := by rw [summarize_eq]
  rw [hs]
  cases B198.pending src <;> cases gap.toList.all B198.transparent <;> simp

theorem compound_agree (src gap : String) (site : B198.NominalSite)
    (hz : src.toList.getLast? ≠ some 'z') :
    path (.compound site) (summarize src.toList) (summarize gap.toList) =
      B197.link src gap := by
  rw [path, source_agree]
  have hn : (src.data.getLast? != some 'z') = true := bne_iff_ne.mpr hz
  simp [link_eq, B198.reaches, summarize_eq, hn, Bool.and_assoc]

/-- The nasals in the inherited nominal sites, including the contrast
between a stem-final and a stem-internal n. -/
def slot : B197.Origin → B198.NominalSite
  | .stem afterN => if afterN.isEmpty then .stemEnd else .other
  | .num => .num
  | .caseEnding => .inflection

-- coverage: 8.4.11 | nominal_default | On the nonfinal domain without a forcing override, the full alternatives agree for every nasal origin.
-- connects: Panini.Batch.B197 | Panini.Batch.B198 | nominal_default | Translate B197's origin to B198's site and recover the optional default outside 8.4.12–13.
theorem nominal_default (src gap rest : String) (origin : B197.Origin)
    (hz : src.toList.getLast? ≠ some 'z') (hr : rest ≠ "")
    (hv : (gap.toList.filter B198.vowel).length ≠ 1)
    (hk : gap.toList.any B198.velar = false) :
    forms (.compound (slot origin)) src gap rest =
      B197.fill (src ++ gap) rest (B197.compound src (.nominal gap origin)) := by
  have hc : min 2 (gap.toList.filter B198.vowel).length ≠ 1 := by omega
  change min 2 (gap.data.filter B198.vowel).length ≠ 1 at hc
  change gap.data.any B198.velar = false at hk
  have hn : String.singleton 'n' = "n" := rfl
  have hR : String.singleton 'R' = "R" := rfl
  unfold forms outcome choose
  rw [compound_agree src gap _ hz]
  cases origin with
  | stem tail =>
    cases he : tail.isEmpty <;> cases hl : B197.link src gap <;>
      simp [policy, summarize_eq, slot, B197.compound, B197.Head.before, B197.localOptions,
        B197.fill, B198.Treatment.variants, hr, hl, hc, hk, he, hn, hR]
  | num | caseEnding =>
    cases hl : B197.link src gap <;>
      simp [policy, summarize_eq, slot, B197.compound, B197.Head.before, B197.localOptions,
        B197.fill, B198.Treatment.variants, hr, hl, hc, hk, hn, hR]

-- coverage: 8.4.12 | nominal_override | One vowel forces change at inherited sites under B198's second-member placement assumptions.
-- coverage: 8.4.13 | nominal_override | A velar forces change at the same sites, even with multiple vowels.
-- connects: Panini.Batch.B197 | Panini.Batch.B198 | nominal_override | B198's full nominal alternatives agree when the B197 final-g restriction is clear.
theorem nominal_override (src gap rest : String) (site : B198.NominalSite)
    (hg : src.toList.getLast? ≠ some 'g') :
    forms (.compound site) src gap rest = B198.nominal src gap rest site := by
  have cap (n : Nat) : min 2 n = 1 ↔ n = 1 := by omega
  change src.data.getLast? ≠ some 'g' at hg
  have gate : (B197.link src gap && B198.reaches src gap) = B198.reaches src gap := by
    rw [link_eq, B198.reaches]
    have h : (src.data.getLast? != some 'g') = true := bne_iff_ne.mpr hg
    cases B198.pending src <;> cases gap.data.all B198.transparent <;> simp [h]
  unfold forms outcome choose
  rw [joint_path, gate]
  simp [policy, summarize_eq, cap, B198.nominal, B198.edit]

-- coverage: 8.4.29 | krt_general | For ordinary postvocalic kṛt n outside later exclusions, both procedures compute the same full forms.
-- coverage: 8.4.30 | krt_general | With ṇic history the procedures preserve the same two alternatives when the path and site permit them.
theorem krt_general (p : B198.Preverb) (nic : Bool) (gap rest : String) :
    forms (.krt (.general nic)) p.text gap rest = B198.krtN p nic gap rest := by
  unfold forms outcome choose
  rw [path, source_agree]
  simp [policy, krtPolicy, B198.krtN, B198.edit, summarize_eq]

/-!
### Bridge to the sound-table model

B199 uses short representatives for vowel quantities, omits independent
anusvāra and does not treat vocalic ṛ as a new trigger. Thus the trigger
agreement below deliberately excludes ṛ in the scanned source. For direct
kṛt comparison the caller supplies the actual pre-n gap and certifies only
the two observations shared with B199's derivational representation.
-/

def slp : Sound → Char
  | .a => 'a' | .i => 'i' | .u => 'u' | .«ṛ» => 'f' | .«ḷ» => 'x'
  | .e => 'e' | .o => 'o' | .ai => 'E' | .au => 'O'
  | .h => 'h' | .y => 'y' | .v => 'v' | .r => 'r' | .l => 'l'
  | .«ñ» => 'Y' | .m => 'm' | .«ṅ» => 'N' | .«ṇ» => 'R' | .n => 'n'
  | .jh => 'J' | .bh => 'B' | .gh => 'G' | .«ḍh» => 'Q' | .dh => 'D'
  | .j => 'j' | .b => 'b' | .g => 'g' | .«ḍ» => 'q' | .d => 'd'
  | .kh => 'K' | .ph => 'P' | .ch => 'C' | .«ṭh» => 'W' | .th => 'T'
  | .c => 'c' | .«ṭ» => 'w' | .t => 't' | .k => 'k' | .p => 'p'
  | .«ś» => 'S' | .«ṣ» => 'z' | .s => 's'

def spell (xs : B199.Phonemes) : String := ⟨xs.map slp⟩

def sounds : B198.Treatment → B199.Phonemes
  | .keep => [.n]
  | .change => [.«ṇ»]
  | .both => [.n, .«ṇ»]

theorem phonetic_tests (x : Sound) :
    B198.transparent (slp x) = B199.transparent x ∧
    B198.vowel (slp x) = B199.vowel x ∧
    B198.trigger (slp x) = (x == .r || x == .«ṣ» || x == .«ṛ») := by
  cases x <;> decide

-- connects: Panini.Batch.B198 | Panini.Batch.B199 | table_scan | The one-pass summary agrees with B199 on all projected sources without vocalic ṛ.
theorem table_scan (xs : B199.Phonemes) (hf : Sound.«ṛ» ∉ xs) :
    (summarize (spell xs).toList).active = B199.triggered xs := by
  have aux (ys : List Sound) (h : Sound.«ṛ» ∉ ys) (on : Bool) :
      (ys.map slp).foldl B198.step on =
        ys.foldl (fun b x => x == .r || x == .«ṣ» || (b && B199.transparent x)) on := by
    induction ys generalizing on with
    | nil => rfl
    | cons x ys ih =>
      simp only [List.mem_cons, not_or] at h
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih h.2]
      have hx : (x == Sound.«ṛ») = false := beq_eq_false_iff_ne.mpr (Ne.symm h.1)
      simp [B198.step, (phonetic_tests x).1, (phonetic_tests x).2.2, hx]
  rw [summarize_eq]
  exact aux xs hf false

theorem preverb_agree (pre : B199.Phonemes) (hf : Sound.«ṛ» ∉ pre) :
    let s := summarize (spell pre).toList
    (s.active && s.last != some 'z') = B199.preverbTrigger pre := by
  have last (o : Option Sound) : (o.map slp != some 'z') = (o != some .«ṣ») := by
    cases o with
    | none => rfl
    | some x => cases x <;> decide
  dsimp only
  rw [table_scan pre hf, summarize_eq, B199.preverbTrigger]
  change (B199.triggered pre && (pre.map slp).getLast? != some 'z') = _
  rw [List.getLast?_map, last, Bool.and_comm]

-- connects: Panini.Batch.B198 | Panini.Batch.B199 | internal_table | Internal decision agrees through final-n blocking outside the literal kṣubhnā exception and ṛ trigger.
theorem internal_table (left right : B199.Phonemes) (hf : Sound.«ṛ» ∉ left)
    (hx : ¬(left = [.k, .«ṣ», .u, .bh] ∧ right.head? = some .a)) :
    sounds (outcome .internal "" (spell left) (spell right)) =
      [B199.internalN left right] := by
  have hp : path .internal (summarize "".toList) (summarize (spell left).toList) =
      B199.triggered left := by
    rw [path, ← summarize_append]
    exact table_scan left hf
  have hr : (spell right != "") = !right.isEmpty := by
    cases right with
    | nil => rfl
    | cons x ys =>
      apply bne_iff_ne.mpr
      intro he
      have hd := congrArg String.data he
      contradiction
  rw [outcome, choose, hp, hr, B199.internalN, if_neg hx]
  cases B199.triggered left <;> cases right.isEmpty <;> rfl

private theorem direct_eq (pre : B199.Phonemes) (b : B199.Base) (prior : Sound) :
    B199.krtN pre b prior =
      if B199.preverbTrigger pre && b.segments.all B199.transparent && B199.vowel prior
      then sounds (krtPolicy (.direct b)) else [.n] := by
  unfold B199.krtN
  cases B199.preverbTrigger pre <;> cases b.segments.all B199.transparent <;>
    cases B199.vowel prior <;> simp [krtPolicy]
  split
  · rfl
  · split <;> split <;> rfl

-- coverage: 8.4.35 | direct_agree | A final ṣ excludes transmission from the preverb in both noncausative kṛt procedures.
-- connects: Panini.Batch.B198 | Panini.Batch.B199 | direct_agree | Cross-boundary scan plus direct root history matches B199 on the shared phonetic observations.
theorem direct_agree (pre : B199.Phonemes) (hf : Sound.«ṛ» ∉ pre) (b : B199.Base)
    (prior : Sound) (gap rest : String) (hr : rest ≠ "")
    (hg : gap.toList.all B198.transparent = b.segments.all B199.transparent)
    (hv : B198.vowel (gap.toList.getLast?.getD '_') = B199.vowel prior) :
    sounds (outcome (.krt (.direct b)) (spell pre) gap rest) = B199.krtN pre b prior := by
  rw [outcome, choose, path, sourcePath, preverb_agree pre hf, policy, summarize_eq gap.toList,
    direct_eq]
  dsimp only
  rw [hg, hv, bne_iff_ne.mpr hr, Bool.and_true]
  cases B199.preverbTrigger pre <;> cases b.segments.all B199.transparent <;>
    cases B199.vowel prior <;> rfl

/-! ### Which distinctions are observable in the generated strings? -/

private theorem nasal_distinct (left right : String) :
    left ++ "n" ++ right ≠ left ++ "R" ++ right := by
  intro he
  have hd := congrArg String.data he
  simp only [String.data_append] at hd
  exact (by decide : "n".data ≠ "R".data)
    (List.append_cancel_left (List.append_cancel_right hd))

theorem rendering_injective (src gap rest : String) (a b : B198.Treatment) :
    (a.variants.map fun n => src ++ gap ++ n ++ rest) =
      (b.variants.map fun n => src ++ gap ++ n ++ rest) ↔ a = b := by
  have h := nasal_distinct (src ++ gap) rest
  cases a <;> cases b <;> simp [B198.Treatment.variants, h, Ne.symm h]

/-- The criterion is exact for the complete list of strings, including
both variants in the optional case and their order. -/
theorem forms_iff (cut : Boundary) (src gap rest : String) :
    let ok := Licensed cut src.toList gap.toList ∧ rest ≠ ""
    let p := policy cut (summarize gap.toList)
    let dental := src ++ gap ++ "n" ++ rest
    let retroflex := src ++ gap ++ "R" ++ rest
    (forms cut src gap rest = [dental] ↔ ¬ok ∨ p = .keep) ∧
    (forms cut src gap rest = [retroflex] ↔ ok ∧ p = .change) ∧
    (forms cut src gap rest = [dental, retroflex] ↔ ok ∧ p = .both) := by
  have h := decision_iff cut src gap rest
  dsimp only at h
  rw [← rendering_injective src gap rest _ .keep,
    ← rendering_injective src gap rest _ .change,
    ← rendering_injective src gap rest _ .both] at h
  exact h

/-- Pūñ and pūṅ have the same projected sounds. Kāśikā 8.4.34 explicitly
contrasts prapavanam with prapavaṇam (the latter before somasya in the
example). We show the isolated forms before external sandhi. -/
def puY : B199.Base := .ordinary [.p, .u]

-- coverage: 8.4.34 | history_iff | Pūñ and pūṅ give different complete forms exactly on the live postvocalic nonfinal preverb path.
-- connects: Panini.Batch.B198 | Panini.Batch.B199 | history_iff | B198's reach test determines exactly when B199's pūñ exclusion changes the result.
theorem history_iff (src gap rest : String) :
    forms (.krt (.direct puY)) src gap rest ≠ forms (.krt (.direct .puNg)) src gap rest ↔
      B198.reaches src gap = true ∧ rest ≠ "" ∧
        B198.vowel (gap.toList.getLast?.getD '_') = true := by
  have hy : krtPolicy (.direct puY) = .keep := by decide
  have hn : krtPolicy (.direct .puNg) = .change := by decide
  unfold forms Ne
  rw [rendering_injective]
  unfold outcome choose
  rw [path, path, source_agree]
  simp only [policy, hy, hn, summarize_eq, Bool.and_eq_true, bne_iff_ne]
  by_cases hp : B198.reaches src gap = true <;> by_cases hr : rest = "" <;>
    cases hv : B198.vowel (gap.toList.getLast?.getD '_') <;> simp [hp, hr]

theorem pu_example :
    puY.segments = B199.Base.puNg.segments ∧
    forms (.krt (.direct puY)) "pra" "pava" "am" = ["prapavanam"] ∧
    forms (.krt (.direct .puNg)) "pra" "pava" "am" = ["prapavaRam"] := by decide

/-- Even a predictor that sees both the projected root and the full
pre-edit split cannot recover both answers after the root label is lost. -/
theorem history_required :
    ¬ ∃ predict : List Sound → String → String → String → List String,
      ∀ b ∈ [puY, B199.Base.puNg],
        predict b.segments "pra" "pava" "am" =
          forms (.krt (.direct b)) "pra" "pava" "am" := by
  rintro ⟨f, h⟩
  have e := (h puY (by decide)).symm.trans (h .puNg (by decide))
  exact (history_iff "pra" "pava" "am").mpr (by decide) e

/-- Test the same spelling as a single word, across an independent word
boundary and at the nasal of num in a compound. Only the last analysis
is asserted for māṣavāpāni. The other two are controls on the scan. -/
theorem three_boundaries :
    forms .internal "mAza" "vApA" "i" = ["mAzavApARi"] ∧
    forms .word "mAza" "vApA" "i" = ["mAzavApAni"] ∧
    forms (.compound .num) "mAza" "vApA" "i" = ["mAzavApAni", "mAzavApARi"] ∧
    forms (.compound .num) "kzIra" "pA" "i" = ["kzIrapARi"] ∧
    forms (.compound .num) "vastra" "yugA" "i" = ["vastrayugARi"] := by decide

/-- Raw context controls, including the scope difference for ṛ. A
trigger in the second word licenses its internal scan only. -/
theorem controls :
    outcome .word "pra" "ra" "a" = .change ∧
    outcome (.krt (.general false)) "upa" "ra" "a" = .keep ∧
    outcome (.krt (.general false)) "niz" "pA" "am" = .keep ∧
    outcome .internal "niz" "pA" "am" = .change ∧
    B198.pending (spell [.«ṛ»]) = true ∧ B199.triggered [.«ṛ»] = false := by decide

/-- The two possible filter discrepancies on sound fragments, and their
common rejection by the combined compound path. -/
theorem filter_controls :
    B197.link "fg" "aya" = false ∧ B198.reaches "fg" "aya" = true ∧
    B197.link "niz" "pA" = true ∧ B198.reaches "niz" "pA" = false ∧
    outcome (.compound .num) "fg" "aya" "i" = .keep ∧
    outcome (.compound .num) "niz" "pA" "i" = .keep := by decide

end Panini.Grammar.RetroflexDomain
