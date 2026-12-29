import Panini.Grammar.Paradigm
import Panini.Derivation.Regional
import Panini.Derivation.LineageGrades
import Panini.Batch.B065
import Panini.Batch.B109
import Panini.Batch.B150
import Panini.Batch.B157
import Panini.Batch.B173

/-!
# Place and direction derivatives in a residual reading, 4.2.92–104

Sources for the examples, competing suffixes and limits:
* [Kāśikā, 4.2.92–105](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/)
* [The separate and reversed bank names](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.93.htm)
* [The ṣ of ṣphak](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.99.htm)
* [Direction and time](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.101.htm)
* [The restricted adverb list](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.104.htm)

The paraphrase, its semantic compatibility, and the decision to form a
derivative are supplied. The scope check uses B076's finite sample of
relations and cases. It is a necessary outer gate. Further prescriptions
can intervene, so lexical options below are local to this rule window,
with the Raṅku controls of B077. Assume no unrepresented special rules.
Referent tests matter only for 96 and 100. The Varṇu flag identifies the
kanthā itself. This module constructs unaccented stems in SLP1 and then
reads them as IAST. It does not parse an arbitrary Sanskrit sentence.
-/

namespace Panini.Derivation.PlaceSuffix

open Batch Grammar
open B076 (Relation SupportingCase)
open B077 (Affix Referent Region)

inductive Site where
  | rastra | avarapara | avara | para | paravara
  | grama | katri | umbhi | nagara
  | kula | kuksi | griva | nadi | mahi | varanasi
  | daksina | pascat | puras | kapisi | ranku
  | div | prac | apac | udac | pratyac | kantha
  deriving DecidableEq, Repr

def Site.slp : Site → String
  | .rastra => "rAzwra" | .avarapara => "avArapAra"
  | .avara => "avAra" | .para => "pAra" | .paravara => "pArAvAra"
  | .grama => "grAma" | .katri => "katri" | .umbhi => "umBi" | .nagara => "nagara"
  | .kula => "kula" | .kuksi => "kukzi" | .griva => "grIvA"
  | .nadi => "nadI" | .mahi => "mahI" | .varanasi => "vArARasI"
  | .daksina => "dakziRA" | .pascat => "paScAt" | .puras => "puras"
  | .kapisi => "kApiSI" | .ranku => "raNku"
  | .div => "div" | .prac => "prAc" | .apac => "apAc" | .udac => "udac"
  | .pratyac => "pratyac" | .kantha => "kanTA"

def scope (r : Relation) (c : SupportingCase) : Bool :=
  decide (c = B076.support r) && !B076.earlier r && !B076.toponym r

def offered (s : Site) (t : Referent) (g : Region) : List Affix :=
  match s with
  | .avara | .para | .paravara => [.kha] -- extensions recorded in the Kāśikā
  | _ => B077.lexical s.slp t g

def choices (s : Site) (t : Referent) (g : Region) (r : Relation) (c : SupportingCase) :=
  if scope r c then offered s t g else []

theorem offered_nonempty (s : Site) (t : Referent) (g : Region) :
    offered s t g ≠ [] := by
  cases s <;> first | exact List.cons_ne_nil _ _ | (cases t <;> exact List.cons_ne_nil _ _)
                     | (cases g <;> exact List.cons_ne_nil _ _)

-- coverage: 4.2.92 | residual_exact | For all 26 site keys, the available local plans require precisely the three residual readings with their own supporting cases in B076.
-- connects: Panini.Batch.B076 | Panini.Batch.B077 | residual_exact | The śeṣa and supporting-case gate determines nonemptiness for every represented site and referent.
theorem residual_exact (s : Site) (t : Referent) (g : Region) (r : Relation)
    (c : SupportingCase) :
    choices s t g r c ≠ [] ↔
    ((r = .bornIn ∨ r = .presentIn) ∧ c = .locative) ∨
      (r = .arrivedFrom ∧ c = .ablative) := by
  have h : (choices s t g r c ≠ []) ↔ scope r c = true := by
    unfold choices
    split <;> simp_all [offered_nonempty]
  rw [h]
  cases r <;> cases c <;> decide

/-!
### Realizing the chosen suffixes

Use the same bha vowel operations and in-pada ṇatva test as the
patronymic model. Only the grade-relevant markers are projected here.
The ṣ of ṣphak is recovered separately for feminine formation. We
transcribe pratyac in its weak analysis as prati + residual c. For
udac we use the añc branch with an independently lost nasal. The B157
suffix argument in that branch serves only as a witness to bha, since
its finite inventory lacks yat. This does not posit a second suffix.
-/

def mark : Affix → B170.Marker
  | .aN => .nit
  | .khaY | .dhakaY | .vuY | .aY | .yaY | .iY => .nyit
  | .dhak | .tyak | .sphak | .thak | .vuk => .kit
  | _ => .plain

def exponent (s : String) : Affix → List Char
  | .gha => B159.expandInitial ['G','a']
  | .kha | .khaY => B159.expandInitial ['K','a']
  | .dhakaY => B159.expandInitial ['Q','a','k','a']
  | .dhak => B159.expandInitial ['Q','a']
  | .sphak => B159.expandInitial ['P','a']
  | .ya | .yat | .yaY => ['y','a']
  | .tyak | .tyap => ['t','y','a']
  | .aN | .aY | .nya => ['a']
  | .thak => B173.thaSuffix s "" ['W','a']
  | .vuk | .vuY => B159.glideAffix true ['v','u']
  | .iY => ['i']
  | .cha => B159.expandInitial ['C','a']

def weak (s : String) : List Char :=
  if s == "udac" then ((B157.bhaStage .anDeriv (.anc "ud" false)).headD "").toList
  else if s == "pratyac" then ((B150.forms "prati" (.anc "c")).headD "").toList ++ ['c']
  else s.toList

def front (s : String) (a : Affix) : List Char :=
  let w := match a with
    | .tyak | .tyap => s.toList
    | .yat => weak s
    | _ => LineageGrades.bha s.toList
  B170.strengthen (.taddhita (mark a) false) w

/-- Extend the o-to-av junction of the earlier lineage model to ā
of ṣphak. All other o examples in the site inventory face short a. -/
def contact (w e : List Char) : List Char :=
  match w.reverse, e with
  | 'o' :: pre, 'A' :: _ =>
    pre.reverse ++ (B126.beforeVowel (.p .o)).map (fun p => B175.code p.radical) ++ e
  | _, _ => LineageGrades.contact w e

def build (s : String) (a : Affix) : String :=
  String.mk (LineageGrades.nasal (contact (front s a) (exponent s a)))

/-- Equality is on lists in order including repeated analyses. The
three commentary additions compare the renderer on supplied kha. -/
-- connects: Panini.Batch.B077 | Panini.Derivation.LineageGrades | agrees | Every selected site suffix realizes as in B077 with the shared bha, junction and retroflexion operations.
-- connects: Panini.Batch.B077 | Panini.Batch.B170 | agrees | The first-vowel strengthening from actual marker classes agrees with the lexical renderer on all offered plans.
-- connects: Panini.Batch.B077 | Panini.Batch.B159 | agrees | Replacing the affix initials and nasalized vu supplies the exponents of the offered suffixes.
theorem agrees (s : Site) (t : Referent) (g : Region) :
    (offered s t g).map (build s.slp) =
      (offered s t g).map (B077.attach s.slp) := by
  cases s <;> first | rfl | (cases t <;> rfl) | (cases g <;> rfl)

def realize (s : Site) (a : Affix) : Option (Affix × String) :=
  (Phonemes.slpToIAST? (build s.slp a)).map (a, ·)

def outputs (s : Site) (t : Referent) (g : Region) (r : Relation) (c : SupportingCase) :=
  (choices s t g r c).filterMap (realize s)

/-- Every offered path has a well-formed transliteration, including
the three extensions and every alternative on grāma or Raṅku. -/
-- connects: Panini.Batch.B077 | Panini.Grammar.Phonemes | exact_paths | Transliteration preserves the exact list of suffix analyses on every supported lexical query.
theorem exact_paths (s : Site) (t : Referent) (g : Region) (r : Relation)
    (c : SupportingCase) :
    (outputs s t g r c).map Prod.fst = choices s t g r c := by
  unfold outputs choices
  split
  · cases s <;> first | rfl | (cases t <;> rfl) | (cases g <;> rfl)
  · rfl

def localForms (s : Site) (t : Referent := .person) (g : Region := .elsewhere) :=
  outputs s t g .presentIn .locative

def surfaces (s : Site) (t : Referent) (g : Region) (r : Relation) (c : SupportingCase) :=
  (outputs s t g r c).map Prod.snd

-- coverage: 4.2.93 | realm_banks | Rāṣṭra with gha and avārapāra with kha reproduce both residual queries for every relation and case of B076.
-- connects: Panini.Batch.B076 | Panini.Batch.B159 | realm_banks | The gha and kha replacements plus junctions reproduce the IAST residual predictions including every rejected case.
theorem realm_banks (r : Relation) (c : SupportingCase) :
    surfaces .rastra .person .elsewhere r c = B076.residual "rāṣṭra" r c ∧
    surfaces .avarapara .person .elsewhere r c = B076.residual "avārapāra" r c := by
  cases r <;> cases c <;> exact ⟨rfl,rfl⟩

theorem bank_extensions :
    localForms .avara = [(.kha, "avārīṇa")] ∧
    localForms .para = [(.kha, "pārīṇa")] ∧
    localForms .paravara = [(.kha, "pārāvārīṇa")] := by
  exact ⟨rfl,rfl,rfl⟩

/-!
### From alternative stems to alternating words

Keep the affix label through nominal inflection. For Kāpiśī the
Kāśikā contrasts neuter madhu with feminine drākṣā. The denotation
"grape" is outside B077's finite inventory. Its affix list is the
common one for the site, proved invariant below. The ṣ marker selects
ṅīṣ. Only after that choice do we reuse the ordinary long-ī direct
cells of Feminine (whose spelling model calls its ī class ngip).
-/

def inflect (xs : List (Affix × String)) (gender : Paradigm.Gender)
    (c : B063.Case := .nom) (n : Nat := 1) : List (Affix × String) :=
  xs.flatMap fun x =>
    ((Paradigm.derive? x.2 gender c n).getD []).map (x.1, ·)

-- coverage: 4.2.94 | village | The ya and khañ derivatives of grāma both survive through masculine nominative singular and instrumental singular.
-- coverage: 4.2.95 | village | Grāma additionally has ḍhakañ by katryādi, with the corresponding katri, umbhi and nagara derivations.
-- connects: Panini.Batch.B077 | Panini.Grammar.Paradigm | village | The three grāma stems supply two distinct cells each without losing the affix label.
theorem village :
    inflect (localForms .grama) .masc =
      [(.ya,"grāmyaḥ"),(.khaY,"grāmīṇaḥ"),(.dhakaY,"grāmeyakaḥ")] ∧
    inflect (localForms .grama) .masc .instr =
      [(.ya,"grāmyeṇa"),(.khaY,"grāmīṇena"),(.dhakaY,"grāmeyakeṇa")] ∧
    localForms .katri = [(.dhakaY,"kātreyaka")] ∧
    localForms .umbhi = [(.dhakaY,"aumbheyaka")] ∧
    localForms .nagara = [(.dhakaY,"nāgareyaka")] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

-- coverage: 4.2.96 | paired | At kula, kukṣi and grīvā each referent selects its own ḍhakañ or ordinary aṇ with the resulting stem.
theorem paired (t : Referent) :
    localForms .kula t = (if t = .dog then [(.dhakaY,"kauleyaka")] else [(.aN,"kaula")]) ∧
    localForms .kuksi t = (if t = .sword then [(.dhakaY,"kaukṣeyaka")] else [(.aN,"kaukṣa")]) ∧
    localForms .griva t = (if t = .ornament then [(.dhakaY,"graiveyaka")] else [(.aN,"graiva")]) := by
  cases t <;> exact ⟨rfl,rfl,rfl⟩

-- coverage: 4.2.97 | river_forms | Three -ī stems in the nadyādi sample lose ī before ḍhak and produce their neuter singular forms.
-- connects: Panini.Batch.B158 | Panini.Batch.B159 | river_forms | Final ī loss and the ḍh substitution meet at the same boundary on all three inputs.
theorem river_forms :
    inflect (localForms .nadi .honey) .neuter = [(.dhak,"nādeyam")] ∧
    inflect (localForms .mahi .honey) .neuter = [(.dhak,"māheyam")] ∧
    inflect (localForms .varanasi .honey) .neuter = [(.dhak,"vārāṇaseyam")] := by
  exact ⟨rfl,rfl,rfl⟩

def withMarker (x : Affix × String) : List B065.Form :=
  match x.2.toList.reverse with
  | 'a' :: rest =>
    B065.markedOrGaura (String.mk rest.reverse) (if x.1 = .sphak then some 'ṣ' else none)
  | _ => []

def longI (xs : List (Affix × String)) (d : B160.Direct) (n : B160.Count) :=
  (xs.flatMap withMarker).flatMap fun f =>
    if f.suffix = .nis then Feminine.inflect f.base .ngip d n else []

-- coverage: 4.2.99 | kapisi | Ṣphak yields kāpiśāyanam for neuter honey and retains ṣ as the condition for feminine kāpiśāyanī.
-- coverage: 4.1.41 | kapisi | The ṅīṣ branch from ṣphak survives through all six ordinary direct cells, with a same-spelling unmarked control.
-- connects: Panini.Batch.B077 | Panini.Batch.B065 | kapisi | The site selects the marked affix, whose indicatory ṣ licenses ṅīṣ.
-- connects: Panini.Batch.B065 | Panini.Derivation.Feminine | kapisi | The newly selected ī stem feeds both direct cases in every number.
theorem kapisi (t : Referent) (g : Region) (d : B160.Direct) (n : B160.Count) :
    localForms .kapisi t g = [(.sphak,"kāpiśāyana")] ∧
    inflect (localForms .kapisi .honey g) .neuter = [(.sphak,"kāpiśāyanam")] ∧
    B065.stems ((localForms .kapisi t g).flatMap withMarker) = ["kāpiśāyanī"] ∧
    longI (localForms .kapisi t g) d n = ["kāpiśāyan" ++ Feminine.tail .ngip d n] ∧
    withMarker (.aN,"kāpiśāyana") = [] := by
  refine ⟨rfl,rfl,rfl,?_,rfl⟩
  change Feminine.inflect "kāpiśāyan" .ngip d n ++ [] = _
  rw [List.append_nil, Feminine.inflect_eq]

-- coverage: 4.2.100 | ranku | The aṇ and ṣphak choices for a cow survive inflection, with separate human and blanket controls.
-- connects: Panini.Batch.B158 | Panini.Batch.B126 | ranku | The same graded final o yields av before both short a of aṇ and long ā of the expanded ṣphak.
-- connects: Panini.Batch.B159 | Panini.Batch.B197 | ranku | The n of newly expanded ṣphak retroflexes across the actual intervening segments at Raṅku.
theorem ranku :
    front "raNku" .aN = "rANko".toList ∧ front "raNku" .sphak = "rANko".toList ∧
    inflect (localForms .ranku .cow) .masc = [(.aN,"rāṅkavaḥ"),(.sphak,"rāṅkavāyaṇaḥ")] ∧
    inflect (localForms .ranku .person) .masc = [(.vuY,"rāṅkavakaḥ")] ∧
    localForms .ranku .blanket = [(.aN,"rāṅkava")] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-!
For the comparison with Regional use that module's coding of the human,
human-related, animal and remaining groups. The latter two are represented
there by a cow and blanket. A locative is fixed on both sides.
-/

def representative (t : Regional.Target) : Referent :=
  if t = .cow then .cow else if Regional.linked t then .person else .blanket

-- connects: Panini.Derivation.Regional | Panini.Grammar.Phonemes | regional_ranku | The regional Raṅku paths transformed from SLP1 coincide with the new IAST forms under the shared locative restriction.
theorem regional_ranku (t : Regional.Target) (r : Relation) :
    (Regional.forms .ranku t r .locative).filterMap Phonemes.slpToIAST? =
      surfaces .ranku (representative t) .elsewhere r .locative := by
  cases r <;> first | rfl | (cases t <;> rfl)

/-- A spatial value of prāc and a temporal indeclinable prāk
have different analyses before affixation. Temporal ṭyu and ṭyul
are supplied here from the 4.2.101 commentary since B080's finite
time lexicon lacks prāk. We preserve both plans despite homography. -/
inductive East where | direction | time

def east : East → List ((Affix ⊕ B080.Affix) × String)
  | .direction => (localForms .prac).map fun x => (.inl x.1, x.2)
  | .time => B080.augmentedPair.map fun p => (.inr p.affix,B080.render "prāk" p)

-- coverage: 4.2.101 | directions | Five spatial or non-temporal yat stems contrasted with the later temporal -tana paths for prāk.
-- connects: Panini.Batch.B077 | Panini.Batch.B080 | directions | The spatial prāc stem and supplied temporal prāk yield distinct sets of analyses, keeping both -tana paths.
-- connects: Panini.Batch.B077 | Panini.Batch.B150 | directions | The prati-plus-residual-c treatment supplies the weak vowel of pratīcya.
theorem directions :
    localForms .div = [(.yat,"divya")] ∧
    localForms .apac = [(.yat,"apācya")] ∧
    localForms .udac = [(.yat,"udīcya")] ∧
    localForms .pratyac = [(.yat,"pratīcya")] ∧
    east .direction = [(.inl .yat,"prācya")] ∧
    east .time = [(.inr .tyu,"prāktana"),(.inr .tyuL,"prāktana")] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ### Recovering the field that selects an exception -/

/-- No deduplication by spelling. In particular the same form can
legitimately recover several referents. -/
def recover {α β : Type} (domain : List α) (emit : α → List (β × String)) (w : String) :=
  domain.flatMap fun a =>
    ((emit a).filter fun x => x.2 == w).map fun x => (a,x.1)

theorem recover_iff {α β : Type} (domain : List α) (emit : α → List (β × String))
    (w : String) (a : α) (b : β) :
    (a,b) ∈ recover domain emit w ↔ a ∈ domain ∧ (b,w) ∈ emit a := by
  unfold recover
  rw [List.mem_flatMap]
  simp only [List.mem_map,List.mem_filter,Prod.mk.injEq,beq_iff_eq]
  constructor
  · rintro ⟨_,ha,⟨_,_⟩,⟨hw,rfl⟩,rfl,rfl⟩
    exact ⟨ha,hw⟩
  · rintro ⟨ha,hw⟩
    exact ⟨_,ha,(b,w),⟨hw,rfl⟩,rfl,rfl⟩

def targets : List Referent := [.dog,.sword,.ornament,.cow,.person,.blanket,.honey]

def referents (s : Site) (g : Region) (r : Relation) (c : SupportingCase) :=
  recover targets fun t => outputs s t g r c

theorem referents_iff (s : Site) (g : Region) (r : Relation) (c : SupportingCase)
    (w : String) (t : Referent) (a : Affix) :
    (t,a) ∈ referents s g r c w ↔
    scope r c = true ∧ a ∈ offered s t g ∧
      Phonemes.slpToIAST? (build s.slp a) = some w := by
  have h : t ∈ targets := by cases t <;> decide
  unfold referents
  rw [recover_iff, and_iff_right h, outputs, choices]
  split
  · rename_i hs
    simp [hs,List.mem_filterMap,realize,Prod.mk.injEq]
  · rename_i hs
    simp [hs]

def who (s : Site) := referents s .elsewhere .presentIn .locative

theorem diagnostic_stems :
    who .kula "kauleyaka" = [(.dog,.dhakaY)] ∧
    who .kula "kaula" =
      [(.sword,.aN),(.ornament,.aN),(.cow,.aN),(.person,.aN),(.blanket,.aN),(.honey,.aN)] ∧
    who .kuksi "kaukṣeyaka" = [(.sword,.dhakaY)] ∧
    who .griva "graiveyaka" = [(.ornament,.dhakaY)] ∧
    who .ranku "rāṅkavāyaṇa" = [(.dog,.sphak),(.cow,.sphak)] ∧
    who .ranku "rāṅkavaka" = [(.person,.vuY)] ∧
    who .ranku "rāṅkavāyana" = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def regions (w : String) :=
  recover [Region.elsewhere,.varnu]
    (fun g => inflect (localForms .kantha .person g) .masc) w

-- coverage: 4.2.102 | kantha | The ordinary ṭhak derivative recovers the non-Varṇu reading from masculine nominative singular.
-- coverage: 4.2.103 | kantha | At Varṇu vuk displaces ṭhak, with the region recoverable from the independently inflected word.
-- connects: Panini.Batch.B173 | Panini.Batch.B159 | kantha | The regional exception switches from ṭh to vu replacement, in each case with loss of final ā.
theorem kantha (t : Referent) :
    localForms .kantha t .elsewhere = [(.thak,"kānthika")] ∧
    localForms .kantha t .varnu = [(.vuk,"kānthaka")] ∧
    regions "kānthikaḥ" = [(.elsewhere,.thak)] ∧
    regions "kānthakaḥ" = [(.varnu,.vuk)] ∧
    regions "kanthakaḥ" = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-!
### Constructing the input to 4.2.104

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.12.htm

These five B109 keys have ASCII substituted stems in the selected
place and source cells. Supply internal tas of tasil before another
affix. B109's isolated citation has visarga instead. The tags tasi
and tra in B077 classify the resulting adverbs. Follow the reading
admitting both kva and kutra. The inner relation can be ablative even
when the outer derivative is a local association. Time adverbs of this
sample are a control. A missing tyap analysis says nothing about other
derivatives of the adverb.
-/

inductive Key where | idam | tad | yad | kim | dvi
  deriving DecidableEq, Repr

def Key.base : Key → B109.Base
  | .idam => .idam | .tad => .tad | .yad => .yad | .kim => .kim | .dvi => .dvi

inductive Inner where | place | source | time
  deriving DecidableEq, Repr

def Inner.use : Inner → B109.Use
  | .place => .place .ordinary | .source => .ablative | .time => .time

def classify (a : B109.Affix) (s : String) : Option B077.Adverb :=
  match a with
  | .tasil => some (.tasi s)
  | .tral => some (.tra s)
  | .ha | .atSuffix => some (.simple (B109.joinForm a s))
  | _ => none

/-- Require tyap among the B077 adverb choices before computing
its ungraded surface independently through the common builder. -/
def tyap? (adv : B077.Adverb) : Option String :=
  if (B077.adverbForms adv).contains (B077.attach adv.text .tyap) then
    Phonemes.slpToIAST? (build adv.text .tyap)
  else none

def qual (k : Key) (u : Inner) : List (B109.Affix × String) :=
  (B109.choose k.base u.use).flatMap fun a =>
    (B109.stems k.base a).filterMap fun s =>
      (((classify a s).bind tyap?).map (a, ·))

/-- The selected 5.3 branches determine the exact list of surviving
inner affixes even when several are offered. -/
-- connects: Panini.Batch.B109 | Panini.Batch.B077 | adverb_domain | All and only the source and spatial plans on four pronouns survive the restricted external tyap test.
theorem adverb_domain (k : Key) (u : Inner) :
    (qual k u).map Prod.fst =
      if u = .time then [] else B109.choose k.base u.use := by
  cases k <;> cases u <;> rfl

theorem adverb_nonempty (k : Key) (u : Inner) :
    qual k u ≠ [] ↔ k ≠ .dvi ∧ u ≠ .time := by
  have h := adverb_domain k u
  rw [ne_eq, ← List.map_eq_nil_iff (f := @Prod.fst B109.Affix String), h]
  cases k <;> cases u <;> decide

-- coverage: 4.2.104 | double_suffix | Restricted tyap on amā, iha, kva and derived tas and tra inputs. Upariṣṭāt, tatra without the supplied tra analysis and temporal idam are excluded.
-- coverage: 5.3.7 | double_suffix | Tasil on the ablative of idam and tad feeds tyap with internal s, distinguished from the isolated visarga.
-- coverage: 5.3.10 | double_suffix | Ordinary locative tral on tad and yad supplies tatra and yatra before tyap.
-- coverage: 5.3.11 | double_suffix | Ha on idam supplies iha before tyap.
-- coverage: 5.3.12 | double_suffix | The optional reading of at alongside tral on kim produces both kvatya and kutratya.
-- connects: Panini.Batch.B109 | Panini.Batch.B077 | double_suffix | The inner affix and substituted pronoun supply the actual compatible input for the external tyap operation.
theorem double_suffix :
    tyap? (.simple "amA") = some "amātya" ∧
    qual .idam .place = [(.ha,"ihatya")] ∧
    qual .kim .place = [(.atSuffix,"kvatya"),(.tral,"kutratya")] ∧
    qual .tad .place = [(.tral,"tatratya")] ∧
    qual .yad .place = [(.tral,"yatratya")] ∧
    B109.forms .idam .ablative = ["itaḥ"] ∧
    qual .idam .source = [(.tasil,"itastya")] ∧
    qual .tad .source = [(.tasil,"tatastya")] ∧
    tyap? (.simple "tatra") = none ∧
    tyap? (.simple "uparizwAt") = none ∧ qual .idam .time = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- coverage: 4.2.98 | marked_tya | The three tyak directions trigger strengthening and retain their final segment. None qualifies as an ordinary simple tyap input here.
-- connects: Panini.Batch.B077 | Panini.Batch.B170 | marked_tya | The shared -tya exponent coexists with an initial grade change for k and an unchanged first vowel for p.
theorem marked_tya :
    localForms .daksina = [(.tyak,"dākṣiṇātya")] ∧
    localForms .pascat = [(.tyak,"pāścāttya")] ∧
    localForms .puras = [(.tyak,"paurastya")] ∧
    [Site.daksina,.pascat,.puras].filterMap (fun s => tyap? (.simple s.slp)) = [] ∧
    build "puras" .tyap = "purastya" ∧
    build "iha" .tyak = "Ehatya" ∧ tyap? (.simple "iha") = some "ihatya" := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def fromWhere (w : String) :=
  recover [Inner.place,.source,.time] (qual .idam) w

theorem provenance :
    fromWhere "ihatya" = [(.place,.ha)] ∧
    fromWhere "itastya" = [(.source,.tasil)] ∧
    fromWhere "itaḥtya" = [] ∧ fromWhere "aihatya" = [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-! ### Inversion through nominal inflection

The case of the source in the paraphrase and the case of the derived
a-stem are separate coordinates. The latter may be an oblique even
when the former is locative. As in Paradigm, gender and number are
supplied for the intended referent. -/

def analyse (s : Site) (g : Region) (r : Relation) (support : SupportingCase)
    (gender : Paradigm.Gender) (c : B063.Case) (n : Nat) :=
  recover targets fun t => inflect (outputs s t g r support) gender c n

theorem inflect_mem_iff (xs : List (Affix × String)) (gender : Paradigm.Gender)
    (c : B063.Case) (n : Nat) (a : Affix) (word : String) :
    (a,word) ∈ inflect xs gender c n ↔
      ∃ stem, (a,stem) ∈ xs ∧ word ∈ (Paradigm.derive? stem gender c n).getD [] := by
  unfold inflect
  rw [List.mem_flatMap]
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_,stem⟩,hs,_,hw,rfl,rfl⟩
    exact ⟨stem,hs,hw⟩
  · rintro ⟨stem,hs,hw⟩
    exact ⟨(a,stem),hs,word,hw,rfl,rfl⟩

-- connects: Panini.Batch.B076 | Panini.Grammar.Paradigm | analyse_iff | Inverting any ordinary cell requires both a compatible supporting case and the actual nominal output in the independently chosen surface case.
-- connects: Panini.Batch.B077 | Panini.Grammar.Phonemes | analyse_iff | A recovered affix must be offered and must produce the correctly transliterated input to that nominal derivation.
theorem analyse_iff (s : Site) (g : Region) (r : Relation) (support : SupportingCase)
    (gender : Paradigm.Gender) (c : B063.Case) (n : Nat)
    (t : Referent) (a : Affix) (word : String) :
    (t,a) ∈ analyse s g r support gender c n word ↔
      scope r support = true ∧ a ∈ offered s t g ∧
      ∃ stem, Phonemes.slpToIAST? (build s.slp a) = some stem ∧
        word ∈ (Paradigm.derive? stem gender c n).getD [] := by
  have h : t ∈ targets := by cases t <;> decide
  unfold analyse
  rw [recover_iff, and_iff_right h, inflect_mem_iff]
  have hstem (w : String) : (a,w) ∈ outputs s t g r support ↔
      scope r support = true ∧ a ∈ offered s t g ∧
      Phonemes.slpToIAST? (build s.slp a) = some w := by
    rw [← referents_iff, referents, recover_iff, and_iff_right h]
  simp only [hstem, and_assoc, exists_and_left]

theorem case_contrast :
    analyse .kula .elsewhere .presentIn .locative .masc .instr 1 "kauleyakena" =
      [(.dog,.dhakaY)] ∧
    analyse .kula .elsewhere .presentIn .instrumental .masc .instr 1 "kauleyakena" = [] ∧
    analyse .kula .elsewhere .presentIn .locative .masc .nom 1 "kauleyakena" = [] ∧
    analyse .kula .elsewhere .presentIn .locative .masc .instr 2 "kauleyakena" = [] ∧
    analyse .kula .elsewhere .presentIn .locative .masc .instr 0 "kauleyakena" = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Derivation.PlaceSuffix
