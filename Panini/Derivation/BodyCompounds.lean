import Panini.Batch.B007
import Panini.Batch.B065
import Panini.Batch.B066
import Panini.Batch.B127
import Panini.Batch.B142
import Panini.Batch.B197
import Panini.Derivation.Feminine

/-!
# When a body part changes the feminine paradigm

Kāśikā 4.1.48–60, including the jāta exclusion on 52 and the scope of 57.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.52.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.170.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.171.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.48.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.3.htm
Vasu on the optional compound junction before oṣṭha, vārttika at 6.1.94.
https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.94/

Take an already licensed, independently denoting, short-a base, with its
semantic, compound and register analysis. As in B065 and B066, only the
specified local prescriptions and lexical samples are tested. A body part
may stand **before** a participle or be the **final** constituent. The two
uses of svāṅga feed different conditions. Where a first member's spelling
is supplied, it includes any joining changes except those computed below.

The inflection interface uses the ordinary non-vocative direct cases at
pause. It projects ṅīṣ and ṅīp to the same long-ī paradigm only after
selection. Feminine's tag ngip here denotes this segmental paradigm.
The Vedic special case is a stem claim only. Passing its stem to the
ordinary table does not posit a Vedic paradigm.
-/

namespace Panini.Derivation.BodyCompounds
open Panini.Batch
open B160 (Direct Count)
open B063 (Stri)
open B066 (Affix Part)

/-- A shared inflection interface. Exclude u-final formations. -/
def series : Affix → Option Stri
  | .tap => some .tap
  | .ngis | .ngip => some .ngip
  | .ung => none

def cells (b : String) (as : List Affix) (d : Direct) (n : Count) : List String :=
  (as.filterMap series).flatMap fun s => Feminine.inflect b s d n

theorem cells_eq (b : String) (as : List Affix) (d : Direct) (n : Count) :
    cells b as d n = (as.filterMap series).map (fun s => b ++ Feminine.tail s d n) := by
  unfold cells
  induction as.filterMap series with
  | nil => rfl
  | cons h t ih => rw [List.flatMap_cons, ih, Feminine.inflect_eq]; rfl

/-- A word generated under one analysis can be tested against another
with the same stem body, even across number and case boundaries. -/
theorem compareCells (b : String) (as : List Affix) (s : Stri) (d e : Direct) (n m : Count) :
    b ++ Feminine.tail s d n ∈ cells b as e m ↔
      s ∈ as.filterMap series ∧ n = m ∧ (d = e ∨ n = .du ∨ (s = .tap ∧ n = .pl)) := by
  rw [cells_eq, List.mem_map]
  constructor
  · rintro ⟨t, ht, eq⟩
    obtain ⟨rfl, rest⟩ := (Feminine.cells_eq_iff _ _ _ _ _ _ _).mp eq.symm
    exact ⟨ht, rest⟩
  · rintro ⟨hs, rest⟩
    exact ⟨s, hs, ((Feminine.cells_eq_iff ..).mpr ⟨rfl, rest⟩).symm⟩

/-! ## The preceding ṅīṣ rules

For designations, retain B065's restriction to the wife reading, including
its supplied spelling of ānuk. No claim about a general feminine fallback
when this route is silent. -/

def earlier : B065.Affix → List Affix
  | .none => []
  | .nis => [.ngis]
  | .nip => [.ngip]
  | .tap => [.tap]

def wives (b : String) (title : Bool) (d : Direct) (n : Count) :=
  (B065.forms49 b title .wife).flatMap fun x => cells x.base (earlier x.suffix) d n

-- coverage: 4.1.48 | wives_eq | The title and pālaka tests persist in every direct cell of the relational use.
-- coverage: 4.1.49 | wives_eq | All seven compulsory augments and the two mātula branches precede the same ī inflection.
-- connects: Panini.Batch.B065 | Panini.Derivation.Feminine | wives_eq | Keep the augmented and unaugmented bodies distinct through sup realization.
theorem wives_eq (b : String) (title : Bool) (d : Direct) (n : Count) :
    wives b title d n =
      if title && !B065.palakaFinal b then
        let aug := (B065.augment49 b).base ++ Feminine.tail .ngip d n
        let base := b ++ Feminine.tail .ngip d n
        if b ∈ B065.obligatory49 then [aug]
        else if b = "mātul" then [aug, base] else [base]
      else [] := by
  by_cases ht : title && !B065.palakaFinal b
  · by_cases hm : b ∈ B065.obligatory49 <;> by_cases hu : b = "mātul" <;>
      simp only [wives, B065.forms49, B065.byAssociation, Bool.and_true, ht, hm] <;>
      simp [hu, B065.augment49, B065.nis, cells_eq, earlier, series]
  · simp [wives, B065.forms49, B065.byAssociation, ht]

/-- The same first constituent drives both the purchase-specific rule
and the more general slight-quantity construction. -/
abbrev Left := B065.Left B065.FirstWord

def means (l : Left) := (B065.memberOf l).any (fun x => x.role == .means)
def instrument (l : Left) (slight : Bool) :=
  B066.participle true (.tatpurusa (means l) slight)

-- coverage: 4.1.50 | instrumentalComparison | Krīta takes the ī paradigm whenever the means is internal, independently of a slight-amount predicate.
-- coverage: 4.1.51 | instrumentalComparison | For an ordinary kta tatpuruṣa the same internal means requires a slight-amount interpretation of the whole compound.
-- connects: Panini.Batch.B065 | Panini.Batch.B066 | instrumentalComparison | In every direct cell the general rule's ī option implies the specific purchase rule's ī option with this left analysis.
theorem instrumentalComparison (l : Left) (slight : Bool) (b : String) (d : Direct) (n : Count) :
    b ++ Feminine.tail .ngip d n ∈ cells b (instrument l slight) d n ↔
    (B065.bought l).base ++ Feminine.tail .ngip d n ∈
      cells (B065.bought l).base (earlier (B065.bought l).suffix) d n ∧
      slight = true := by
  rw [compareCells, compareCells]
  cases l with
  | absent => cases slight <;> simp [instrument, means, B065.memberOf, B065.bought,
      B065.tap, B066.participle, earlier, series]
  | separate x => cases slight <;> simp [instrument, means, B065.memberOf, B065.bought,
      B065.tap, B066.participle, earlier, series]
  | member x =>
    cases x with
    | mk w r => cases r <;> cases slight <;> simp [instrument, means, B065.memberOf,
        B065.bought, B065.nis, B065.tap, B066.participle, earlier, series]

theorem earlierExamples :
    wives "mātul" true .acc .sg = ["mātulānīm", "mātulīm"] ∧
    wives "indr" true .nom .sg = ["indrāṇī"] ∧
    wives "gopālak" true .nom .sg = [] ∧
    (let l : Left := .member ⟨"vastra", .means⟩
     cells (B065.bought l).base (earlier (B065.bought l).suffix) .acc .sg = ["vastrakrītīm"]) ∧
    cells "abhravilipt" (instrument (.member ⟨"abhra", .means⟩) true) .nom .sg =
      ["abhraviliptī"] ∧
    cells "candanānulipt" (instrument (.member ⟨"candana", .means⟩) false) .nom .sg =
      ["candanānuliptā"] := by
  simp only [wives_eq, cells_eq]
  decide

/-! ## Body part first, kta last

Restrict to the jāti reading including the covering control. Take the
prior-accent fallback to be nonfinal in this sample. Kta status is a
premise. Retain the Kāśikā's exclusion of jāta even on a branch with
final accent. Set aside special senses such as pāṇigṛhīta. -/

structure Kta where
  left : String
  lastCore : String
  covering : Bool
  bodyFirst : Bool
  deriving DecidableEq, Repr

def Kta.last (k : Kta) := k.lastCore ++ "a"

def peaks (k : Kta) :=
  B142.participle k.left k.last (if k.covering then .covering else .species) true

def peakPresent (k : Kta) := decide (B142.Accent.peak (B142.nuclei k.last) ∈ peaks k)

/-- A prior branch can coexist with a final peak here only for jāta.
Both branches then lead to ṭāp. -/
def ktaMenu (k : Kta) : List Affix :=
  if k.last = "jāta" then [.tap]
  else B066.participle true (.bahuvrihi (peakPresent k) k.bodyFirst)

def peakAllowed (k : Kta) : Prop :=
  k.covering = false ∧ k.last ∉ B142.ktaExclusions ∧ 0 < B142.nuclei k.last

-- coverage: 6.2.170 | peak_iff | For a class term, the computed final accent of a kta derivative depends on the covering and three lexical exclusions.
theorem peak_iff (k : Kta) : peakPresent k = true ↔ peakAllowed k := by
  unfold peakPresent peaks peakAllowed
  cases k.covering <;> simp [B142.kta_peak_iff]

-- coverage: 4.1.52 | kta_cells | A body-part first member requires ī in this final-accent kta sample except for jāta.
-- coverage: 4.1.53 | kta_cells | With a non-body first member, the same final peak adds ī while retaining ā.
-- connects: Panini.Batch.B142 | Panini.Batch.B066 | kta_cells | The actual kta accent output feeds the obligatory and optional branches and the jāta exception.
theorem kta_cells (k : Kta) (b : String) (d : Direct) (n : Count) :
    let ws := cells b (ktaMenu k) d n
    (b ++ Feminine.tail .ngip d n ∈ ws ↔ peakAllowed k ∧ k.last ≠ "jāta") ∧
    (b ++ Feminine.tail .tap d n ∈ ws ↔
      (peakAllowed k ∧ k.last ≠ "jāta" → k.bodyFirst = false)) := by
  dsimp only
  rw [compareCells, compareCells, ← peak_iff]
  by_cases hj : k.last = "jāta" <;> cases hp : peakPresent k <;> cases hb : k.bodyFirst <;>
    simp [ktaMenu, B066.participle, series, hj, hp, hb]

-- coverage: 6.2.171 | jataContrast | Optional accent on dantajāta gives a single feminine paradigm, against two on the single-peak surāpīta.
-- connects: Panini.Batch.B142 | Panini.Derivation.Feminine | jataContrast | The number of accent options does not predict the number of distinct direct forms.
theorem jataContrast (d : Direct) (n : Count) :
    let tooth : Kta := ⟨"danta", "jāt", false, true⟩
    let wine : Kta := ⟨"surā", "pīt", false, false⟩
    peaks tooth = [.peak 2, .prior] ∧ peaks wine = [.peak 2] ∧
    cells "dantajāt" (ktaMenu tooth) d n = ["dantajāt" ++ Feminine.tail .tap d n] ∧
    cells "surāpīt" (ktaMenu wine) d n =
      ["surāpīt" ++ Feminine.tail .ngip d n, "surāpīt" ++ Feminine.tail .tap d n] := by
  simp only [cells_eq]
  exact ⟨by decide, by decide, rfl, rfl⟩

theorem participleExamples :
    cells "ūrubhinn" (ktaMenu ⟨"ūru", "bhinn", false, true⟩) .nom .sg = ["ūrubhinnī"] ∧
    cells "vastracchann" (ktaMenu ⟨"vastra", "chann", true, false⟩) .nom .sg =
      ["vastracchannā"] ∧
    cells "surāpīt" (ktaMenu ⟨"surā", "pīt", false, false⟩) .nom .pl =
      ["surāpītyaḥ", "surāpītāḥ"] := by
  simp only [cells_eq]
  decide


/-! ## Body part last
The lexical inventory and the sound tokens, including aspirates, are
those of B066. For an interpretation with fixed initial, use its actual
subordination, semantic and proper-name flags throughout. -/

structure Reading where
  first : B066.First := .other
  sense : B066.Sense := .subordinatePart
  name : Bool := false
  vedic : Bool := false
  deriving DecidableEq, Repr

def menu (p : Part) (r : Reading) := B066.body r.first p r.sense r.name r.vedic

def barred (p : Part) (r : Reading) : Prop :=
  r.sense ≠ .subordinatePart ∨ r.first ∈ [B066.First.saha, .nan, .vidyamana] ∨
    (r.name = true ∧ p ∈ [Part.nakha, .mukha])

def special (p : Part) (r : Reading) : Prop :=
  r.first = .dirgha ∧ p = .jihva ∧ r.name = true ∧ r.vedic = true

/-- State the observable contrast in terms of sound and lexical tests.
The seven restorations bypass only the sound and kroḍādi restrictions. -/
def Eligible (p : Part) (r : Reading) : Stri → Prop
  | .tap => barred p r ∨ ¬special p r
  | .ngip => ¬barred p r ∧ (special p r ∨
      (B066.cluster p = false ∧ B066.vowelCount p ≤ 2 ∧ p ∉ B066.krodaGroup) ∨
      p ∈ B066.seven)

-- coverage: 4.1.54 | selected_iff | Derive the two paradigms from subordinate anatomical use and the cluster test on the sound tokens.
-- coverage: 4.1.55 | selected_iff | The seven listed endings restore the ī branch under the outer restrictions.
-- coverage: 4.1.56 | selected_iff | The vowel-count test and two kroḍādi exemplars remain visible in the inverse criterion.
-- coverage: 4.1.57 | selected_iff | Saha, nañ and vidyamāna suppress the ī path even in the restored seven.
theorem selected_iff (p : Part) (r : Reading) (s : Stri) :
    s ∈ (menu p r).filterMap series ↔ Eligible p r s := by
  unfold menu B066.body
  have test : (B066.ordinaryPart p || B066.seven.contains p) = true ↔
      (B066.cluster p = false ∧ B066.vowelCount p ≤ 2 ∧ p ∉ B066.krodaGroup) ∨
      p ∈ B066.seven := by simp [B066.ordinaryPart, and_assoc]
  unfold Eligible barred special
  rw [← test]
  split
  · cases s <;> simp only [*] <;> simp [series]
  · rename_i hb
    simp only [hb]
    split
    · cases s <;> simp only [*] <;> simp [series]
    · split
      · split <;> cases s <;> simp only [*] <;> simp [series]
      · cases s <;> simp only [*] <;> simp [series]

/-- The input list represents competing interpretations of one joined
body. It can include principal or non-anatomical readings as controls.
A different spelling of the body itself must be tested separately. -/
def recover (b : String) (p : Part) (rs : List Reading) (word : String) :
    List (Reading × Direct × Count) :=
  rs.flatMap fun r =>
    [Direct.nom, .acc].flatMap fun d =>
      ([Count.sg, .du, .pl].filter (fun n => word ∈ cells b (menu p r) d n)).map
        (fun n => (r, d, n))

theorem recover_iff (b : String) (p : Part) (rs : List Reading) (r : Reading)
    (d : Direct) (n : Count) (w : String) :
    (r, d, n) ∈ recover b p rs w ↔ r ∈ rs ∧ w ∈ cells b (menu p r) d n := by
  have hd : d ∈ [Direct.nom, .acc] := by cases d <;> decide
  have hn : n ∈ [Count.sg, .du, .pl] := by cases n <;> decide
  simp only [recover, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨r', hr, d', _, n', ⟨_, hw⟩, rfl, rfl, rfl⟩
    exact ⟨hr, hw⟩
  · rintro ⟨hr, hw⟩
    exact ⟨r, hr, d, hd, n, ⟨hn, hw⟩, rfl, rfl, rfl⟩

-- connects: Panini.Batch.B066 | Panini.Derivation.Feminine | recovery | All six direct cells recover the exact surviving analyses, including the extra plural syncretism on the ā branch.
theorem recovery (b : String) (p : Part) (rs : List Reading) (r : Reading)
    (s : Stri) (d e : Direct) (n m : Count) :
    (r, e, m) ∈ recover b p rs (b ++ Feminine.tail s d n) ↔
      r ∈ rs ∧ Eligible p r s ∧ n = m ∧ (d = e ∨ n = .du ∨ (s = .tap ∧ n = .pl)) := by
  rw [recover_iff, compareCells, selected_iff]

/-- Direction preserves the entire unaccented paradigm. The two
technical suffixes share an ī paradigm. -/
-- coverage: 4.1.60 | noDirectionalTrace | Vary just the directional category at a fixed segmental body to compare suffix effects in all six cells.
theorem noDirectionalTrace (b : String) (p : Part) (r : Reading) (d : Direct) (n : Count) :
    cells b (menu p {r with first := .direction}) d n =
      cells b (menu p {r with first := .other}) d n := by
  simp only [cells_eq, menu, B066.direction_preserves_blocks, List.filterMap_map]
  have he : series ∘ B066.directionalReplacement = series := by
    funext a
    cases a <;> rfl
  rw [he]


/-! ## A sample of actual compounds

The short a of nāsika, jaṅgha and jihva here arises by shortening
the corresponding feminine ā-final subordinate. For the remaining
members take the compound form in B066. Supply sa and a as the initial
allomorphs of saha and nañ in the cited consonant-initial cases. -/

def core (s : String) := String.mk s.toList.dropLast

def body (p : Part) := String.join (B066.sounds p)

def joinPart (left : String) (p : Part) : String :=
  if p ∈ [Part.nasika, .jangha, .jihva] then
    B007.realize (.compound .simple .simple) .feminine true .none left (.femA (core (body p)))
  else left ++ body p

-- coverage: 1.2.48 | shortened | The three supplied subordinate ā stems reach exactly the short-a compound forms used in the suffix tests.
-- connects: Panini.Batch.B007 | Panini.Batch.B066 | shortened | Shortening and the independently segmented final members agree character for character.
theorem shortened (left : String) (p : Part) : joinPart left p = left ++ body p := by
  unfold joinPart
  split
  · rw [(B007.subordinateFinal .simple .simple rfl rfl .feminine left _).2.2.1,
        String.append_assoc]
    congr 1
    cases p <;> decide
  · rfl

def first : Part → String
  | .mukha => "candra" | .nakha => "tāmra" | .kesa => "ati"
  | .gulpha => "su" | .jihva | .jangha => "dīrgha"
  | .kroda | .sapha => "kalyāṇa" | .jaghana => "pṛthu" | .lalata => "mahā"
  | .nasika => "tuṅga" | .udara => "tila" | .ostha => "bimba"
  | .danta => "sama" | .karna => "cāru" | .srnga => "tīkṣṇa"

/-- After short a the two vowel-initial heads need a joint operation.
In bimba + oṣṭha keep the optional second-vowel result separately
from ordinary vṛddhi, before either feminine ending is chosen. -/
def joined (p : Part) : List String :=
  let left := first p
  let rest := (body p).drop 1
  match p with
  | .udara => (B127.ordinary .u).map (fun o => core left ++ o ++ rest)
  | .ostha =>
    B127.keepSecond (core left) "a" "o" rest ::
      (B127.ordinary .o).map (fun au => core left ++ au ++ rest)
  | _ => [joinPart left p]

def exampleReading (p : Part) (name vedic : Bool) : Reading :=
  { first := if first p = "dīrgha" then .dirgha else .other, name, vedic }

def forms (p : Part) (name vedic : Bool) (d : Direct) (n : Count) :=
  (joined p).flatMap fun s => cells (core s) (menu p (exampleReading p name vedic)) d n

theorem citation (s : String) (p : Part) (r : Reading) :
    cells (core s) (menu p r) .nom .sg = (menu p r).map (B066.vocalicForm s) := by
  rw [cells_eq]
  unfold menu B066.body
  split
  · rfl
  · split
    · rfl
    · split
      · split <;> rfl
      · rfl

-- connects: Panini.Batch.B127 | Panini.Batch.B066 | lipAlternatives | Optional pararūpa before oṣṭha and independent optional ī produce four different forms in every ordinary direct cell.
theorem lipAlternatives (d : Direct) (n : Count) :
    forms .ostha false false d n =
      ["bimboṣṭh" ++ Feminine.tail .ngip d n, "bimboṣṭh" ++ Feminine.tail .tap d n,
       "bimbauṣṭh" ++ Feminine.tail .ngip d n, "bimbauṣṭh" ++ Feminine.tail .tap d n] ∧
    (forms .ostha false false d n).Nodup := by
  have h : forms .ostha false false d n =
      ["bimboṣṭh" ++ Feminine.tail .ngip d n, "bimboṣṭh" ++ Feminine.tail .tap d n,
       "bimbauṣṭh" ++ Feminine.tail .ngip d n, "bimbauṣṭh" ++ Feminine.tail .tap d n] := by
    simp only [forms, cells_eq]
    rfl
  refine ⟨h, ?_⟩
  rw [h]
  cases d <;> cases n <;> decide

-- coverage: 4.1.59 | nameInVerse | Among the four flag settings, only a Vedic name gives obligatory ī on the shortened jihvā member.
-- connects: Panini.Batch.B007 | Panini.Batch.B066 | nameInVerse | The special stem overcomes the cluster block after the ā-final subordinate has shortened.
theorem nameInVerse (name vedic : Bool) :
    (joined .jihva).flatMap (fun s =>
      (menu .jihva (exampleReading .jihva name vedic)).map (B066.vocalicForm s)) =
      if name && vedic then ["dīrghajihvī"] else ["dīrghajihvā"] := by
  cases name <;> cases vedic <;> decide

theorem sevenExamples :
    B066.seven.map (fun p => forms p false false .nom .sg) =
      [["tuṅganāsikī", "tuṅganāsikā"], ["tilodarī", "tilodarā"],
       ["bimboṣṭhī", "bimboṣṭhā", "bimbauṣṭhī", "bimbauṣṭhā"],
       ["dīrghajaṅghī", "dīrghajaṅghā"], ["samadantī", "samadantā"],
       ["cārukarṇī", "cārukarṇā"], ["tīkṣṇaśṛṅgī", "tīkṣṇaśṛṅgā"]] := by
  simp only [forms, citation]
  decide

theorem unlistedContrasts :
    forms .kesa false false .acc .sg = ["atikeśīm", "atikeśām"] ∧
    forms .gulpha false false .nom .sg = ["sugulphā"] ∧
    forms .kroda false false .nom .sg = ["kalyāṇakroḍā"] ∧
    forms .jaghana false false .nom .sg = ["pṛthujaghanā"] ∧
    forms .lalata false false .nom .sg = ["mahālalāṭā"] := by
  simp only [forms, cells_eq]
  decide


/-! ## One name flag, two effects

Use the same proper-name judgment for feminine suffix choice and for
the dental n in śūrpa + nakha. B197 consumes SLP1 for the trigger.
The unmarked branch is a descriptive control on that segmentation. -/

def nails (name : Bool) (g : B197.GScope) (d : Direct) (n : Count) :=
  let endings := menu .nakha { name }
  (B197.compound "SUrpa" (.general "" name) g).flatMap fun c =>
    let nasal := if c = 'R' then "ṇ" else "n"
    cells ("śūrpa" ++ nasal ++ (core (body .nakha)).drop 1) endings d n

-- coverage: 4.1.58 | nameEffect | Naming excludes ī on nakha in every direct cell while changing the stem-internal nasal with this first member.
-- coverage: 8.4.3 | nameEffect | With śūrpa first both readings of agaḥ produce the same retroflex contrast between name and description.
-- connects: Panini.Batch.B066 | Panini.Batch.B197 | nameEffect | A shared name flag both removes an inflectional branch and triggers cross-member ṇatva.
theorem nameEffect (name : Bool) (g : B197.GScope) (d : Direct) (n : Count) :
    nails name g d n =
      if name then ["śūrpaṇakh" ++ Feminine.tail .tap d n]
      else ["śūrpanakh" ++ Feminine.tail .ngip d n, "śūrpanakh" ++ Feminine.tail .tap d n] := by
  simp only [nails, cells_eq]
  cases g <;> cases name <;> rfl

/-- Reject the combination of retroflex ṇ with ī, and recover name
status even for ā forms by the nasal alone. -/
theorem noHybrids (name : Bool) (g : B197.GScope) (d : Direct) (n : Count) :
    "śūrpaṇakh" ++ Feminine.tail .ngip d n ∉ nails name g d n ∧
    ("śūrpanakh" ++ Feminine.tail .tap d n ∈ nails name g d n ↔ name = false) ∧
    ("śūrpaṇakh" ++ Feminine.tail .tap d n ∈ nails name g d n ↔ name = true) := by
  rw [nameEffect]
  cases name <;> cases d <;> cases n <;> decide

def faceReadings : List Reading := [{}, {name := true}, {sense := .nonAnatomical}]

/-- For mukha, the ī form separates three candidate analyses while the
ā plural merges those analyses and the two case rows. -/
theorem faceAmbiguity :
    recover "candramukh" .mukha faceReadings "candramukhyaḥ" =
      [({}, .nom, .pl)] ∧
    recover "candramukh" .mukha faceReadings "candramukhīḥ" =
      [({}, .acc, .pl)] ∧
    recover "candramukh" .mukha faceReadings "candramukhāḥ" =
      faceReadings.flatMap (fun r => [(r, .nom, .pl), (r, .acc, .pl)]) ∧
    recover "candramukh" .mukha faceReadings "candramukham" = [] := by
  simp only [recover, cells_eq]
  decide


def companions : List (String × B066.First) :=
  [("sa", .saha), ("a", .nan), ("vidyamāna", .vidyamana)]

def restricted (p : Part) (d : Direct) (n : Count) :=
  companions.flatMap fun x =>
    cells (core (joinPart x.1 p)) (menu p {first := x.2}) d n

/-- The same left restriction acts on an ordinary member and on a
member independently rescued by the seven-word list. -/
theorem initialControl (d : Direct) (n : Count) :
    let t := Feminine.tail .tap d n
    restricted .kesa d n = ["sakeś" ++ t, "akeś" ++ t, "vidyamānakeś" ++ t] ∧
    restricted .nasika d n = ["sanāsik" ++ t, "anāsik" ++ t, "vidyamānanāsik" ++ t] := by
  simp only [restricted, cells_eq]
  exact ⟨rfl, rfl⟩


end Panini.Derivation.BodyCompounds
