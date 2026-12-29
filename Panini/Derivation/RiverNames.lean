import Panini.Batch.B003
import Panini.Batch.B150
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B173
import Panini.Grammar.Phonemes
import Panini.Derivation.PlaceName
import Panini.Derivation.Possessor
import Panini.Derivation.Feminine

/-!
# Named rivers and other places at 4.2.81–91

The search combines the earlier place-name account with a selected
continuation. Each reading assumes a possible naming convention and
fixes the paraphrase. In the continuation we study presence, except
for proximity to Suvāstu and takṣan. The authorization of a name still
requires the matching fact, its case and the two geographical guards.
This does not assign every available geographical sense to every stem.

We follow the Kāśikā's nominatives, including masculine naḍasa and
neuter ṭhac, ṭhak and cha outcomes. For additional cha examples we
extend the same neuter convention. The matup river names supplement
the B076 samples by named illustrations of 6.3.119–120 and 8.2.11.
The m in ikṣumatī and drumatī follows 4.2.85 and that in madhumān
follows 4.2.86. Applying the B186 name setting unconditionally would
give v here. We exhibit this tension explicitly and follow the listed
forms for the m group. We do not infer a universal rule about proper
names. The v in ahīvatī uses 8.2.11 as in the Nyāsa. Unaccented
nominatives are given at pause. The earlier śirīṣa alternatives retain
PlaceName's convention for the village reading.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.91.htm
-/

namespace Panini.Derivation.RiverNames

open Batch Grammar
open B076 (Plan)
open PlaceName (Context)

inductive Water where
  | udumbara | masaka | puskara | iksu | dru | suvastu
  | amara | ajira | khadira | pulina | sara | ahi
  deriving DecidableEq, Repr

inductive Land where
  | madhu | bisa | iksu | kumuda | nada | vetasa | sada | sikha
  | utkara | saphara | bilva | krunca | taksan | suvastu
  deriving DecidableEq, Repr

inductive Name where
  | river (r : Water) | locality (l : Land)
  deriving DecidableEq, Repr

def Water.slp : Water → String
  | .udumbara => "udumbara" | .masaka => "maSaka" | .puskara => "puzkara"
  | .iksu => "ikzu" | .dru => "dru" | .suvastu => "suvAstu"
  | .amara => "amara" | .ajira => "ajira" | .khadira => "Kadira"
  | .pulina => "pulina" | .sara => "Sara" | .ahi => "ahi"

def Land.slp : Land → String
  | .madhu => "maDu" | .bisa => "bisa" | .iksu => "ikzu"
  | .kumuda => "kumuda" | .nada => "naqa" | .vetasa => "vetasa"
  | .sada => "SAda" | .sikha => "SiKA"
  | .utkara => "utkara" | .saphara => "SaPara" | .bilva => "bilva"
  | .krunca => "kruYcA" | .taksan => "takzan" | .suvastu => "suvAstu"

def Name.slp : Name → String
  | .river r => r.slp
  | .locality l => l.slp

def Name.site : Name → B076.Site
  | .river _ => .river
  | .locality _ => .other

def Name.extra : Name → Bool
  | .river .amara | .river .ajira | .river .khadira
  | .river .pulina | .river .sara | .river .ahi => true
  | _ => false

def plans (x : Name) : List Plan :=
  (Phonemes.slpToIAST? x.slp).toList.flatMap fun s =>
    if x.extra then [.add .matup] else B076.plans s x.site

/-- Quantity is preserved for display and suppressed for the B185
edge test only. The exceptional extended name takes its head from
B186 after the lexical lengthening. -/
def edge (ps : B163.Stem) : Option B185.Edge := do
  let p :: rest := ps.reverse | none
  return ⟨rest.reverse.map B163.Phone.base, p.base⟩

def matHead (ps : B163.Stem) (named : Bool) : Option Sound := do
  if named then
    let [.basic onset] := B186.matHeads (ps.map Possessor.translate) .name false | none
    return onset
  let e ← edge ps
  let [onset,.a,.t] := B185.matup B185.sampleYavadi e | none
  return onset

/-- Inspecting all named inputs with just the name flag erases the
attested m onset. The two settings also differ after long ī in ahīvatī. -/
def compareHeads (s : String) : Option (Sound × Sound) := do
  let ps ← Phonemes.readSLP? s
  return (← matHead ps false, ← matHead ps true)

-- connects: Panini.Batch.B185 | Panini.Batch.B186 | name_comparison | Compare ordinary edge-conditioned matup with the unrestricted name switch on the very same stems.
theorem name_comparison :
    compareHeads "ikzu" = some (.m,.v) ∧ compareHeads "dru" = some (.m,.v) ∧
    compareHeads "maDu" = some (.m,.v) ∧ compareHeads "ahI" = some (.m,.v) ∧
    compareHeads "udumbarA" = some (.v,.v) := by decide +kernel

structure Form where
  stem : String
  word : String
  deriving DecidableEq, Repr

/-- Matup with its marker u licenses ṅīp. Masculine inflection uses
the long vowel, num and the final-cluster loss of Possessor. -/
def matForms (x : Name) (body : String) : List Form := Id.run do
  let some ps := Phonemes.readSLP? body | return []
  let some onset := matHead ps (x == .river .ahi) | return []
  let b := Integration.Nasal.spell ps
  let t := b ++ Possessor.iast [onset,.a,.t]
  match x with
  | .river _ =>
    return (B063.proposals .feminine (.regular t ['u','p'])).flatMap fun
      | .extended pre .ngip =>
        (Feminine.inflect pre .ngip .nom .sg).map (Form.mk (Feminine.stem pre .ngip))
      | _ => []
  | .locality _ =>
    return (Possessor.matWindow .sg onset).map fun f =>
      ⟨t, b ++ String.join (f.map Possessor.display)⟩

def matBases (x : Name) (marked : Bool) : List String :=
  if marked then [String.mk (B158.ditEdit true x.slp.data)]
  else B150.forms x.slp .matup B150.named

def mat (x : Name) (marked : Bool) : List Form :=
  (matBases x marked).flatMap (matForms x)

-- coverage: 6.3.119 | quantity | Ordinary multisyllabic a-final river inputs lengthen unless listed in ajirādi.
-- coverage: 6.3.120 | quantity | The two shorter members śara and ahi receive the long final vowel too.
-- connects: Panini.Batch.B150 | Panini.Batch.B076 | quantity | The extended matup sample retains the ordinary matup choice through the quantity exceptions.
theorem quantity (r : Water) (h : r ≠ .suvastu) :
    plans (.river r) = [.add .matup] ∧
    matBases (.river r) false = [if r ∈ [.udumbara,.masaka,.puskara,.amara,.sara,.ahi]
      then B150.lengthen r.slp else r.slp] ∧
    (B150.lengthen r.slp ∈ matBases (.river r) false ↔
       r ∈ [.udumbara,.masaka,.puskara,.amara,.sara,.ahi]) := by
  cases r <;> first | contradiction | decide +kernel


/-! ## Competing audible affixes -/

def thematic (slp : List Char) (gender : B007.Gender := .neuter) : List Form :=
  (Phonemes.slpToIAST? (String.mk slp)).toList.flatMap fun s =>
    (PlaceName.nominative s ⟨gender, .singular⟩).map (Form.mk s)

/-- The case of Suvāstu is independent of matup. First-vowel vṛddhi
and final-u guṇa give the base with o. The junction before a gives
av, and the river takes the feminine of this aṇ derivative. -/
def anForms (x : Name) : List Form := Id.run do
  let strong := B170.strengthen (.taddhita .nit false) x.slp.data
  let 'o' :: rest := (B158.uEdit (.tad .other) strong).reverse | return []
  let av := (B126.beforeVowel (.p .o)).map (fun p => B175.code p.radical)
  let base := rest.reverse ++ av
  match x with
  | .locality _ => return thematic (base ++ ['a'])
  | .river _ =>
    let some body := Phonemes.slpToIAST? (String.mk base) | return []
    if B064.aChoice false .general .ordinary { stem := body ++ "a", suffixName := "aṇ" } =
        .ngip then
      return (Feminine.inflect body .ngip .nom .sg).map (Form.mk (Feminine.stem body .ngip))
    else return []

/-- The two lexical edits occur on the base before kuk. A kit augment
goes at the right edge, putting the retained k directly before cha. -/
def preKuk (s : String) : String :=
  if s = "kruYcA" then s.dropRight 1 ++ "a"
  else if s = "takzan" then s.dropRight 1 else s

def kuk (s : String) : Option (List Char) := do
  let base := (preKuk s).data.map String.singleton
  let joined ← B003.edge base [.sound "k", .it "u", .it "k"]
  return (String.join joined).data

def cha (s : String) (augmented : Bool) : List Form :=
  let bases := if augmented then (kuk s).toList else [s.data]
  bases.flatMap fun b =>
    thematic (B158.aiEdit (.tad .cha) b ++ B159.expandInitial ['C','a'])

def ika (s : String) (marker : B170.Marker) : List Form :=
  let graded := B170.strengthen (.taddhita marker false) s.data
  thematic (B158.aiEdit (.tad .other) graded ++ B173.thaSuffix s "" ['W','a'])

def realize (x : Name) : Plan → List Form
  | .add .aN => anForms x
  | .add .matup => mat x false
  | .add .Dmatup => mat x true
  | .add .Dvalac => thematic (B158.ditEdit true x.slp.data ++ "vala".data)
  | .add .valac => thematic (B158.ditEdit false x.slp.data ++ "vala".data)
  | .add .cha => cha x.slp false
  | .kukCha => cha x.slp true
  | .add .Thak => ika x.slp .kit
  | .add .Thac => ika x.slp .plain
  | .add .sa => thematic (x.slp.data ++ "sa".data) .masculine
  | _ => []

def branches (x : Name) : List (Plan × Form) :=
  (plans x).flatMap fun p => (realize x p).map (p, ·)

def observe (x : Name) := (branches x).map fun (p,f) => (p,f.word)

def reference : Name → List (Plan × String)
  | .river .udumbara => [(.add .matup, "udumbarāvatī")]
  | .river .masaka => [(.add .matup, "maśakāvatī")]
  | .river .puskara => [(.add .matup, "puṣkarāvatī")]
  | .river .iksu => [(.add .matup, "ikṣumatī")]
  | .river .dru => [(.add .matup, "drumatī")]
  | .river .suvastu => [(.add .aN, "sauvāstavī")]
  | .river .amara => [(.add .matup, "amarāvatī")]
  | .river .ajira => [(.add .matup, "ajiravatī")]
  | .river .khadira => [(.add .matup, "khadiravatī")]
  | .river .pulina => [(.add .matup, "pulinavatī")]
  | .river .sara => [(.add .matup, "śarāvatī")]
  | .river .ahi => [(.add .matup, "ahīvatī")]
  | .locality .madhu => [(.add .matup, "madhumān")]
  | .locality .bisa => [(.add .matup, "bisavān")]
  | .locality .iksu => [(.add .matup, "ikṣumān"), (.kukCha, "ikṣukīyam")]
  | .locality .kumuda => [(.add .Thac, "kumudikam"), (.add .Thak, "kaumudikam"),
      (.add .Dmatup, "kumudvān")]
  | .locality .nada => [(.add .sa, "naḍasaḥ"), (.add .Dmatup, "naḍvān"),
      (.add .Dvalac, "naḍvalam"), (.kukCha, "naḍakīyam")]
  | .locality .vetasa => [(.add .Dmatup, "vetasvān"), (.kukCha, "vetasakīyam")]
  | .locality .sada => [(.add .Dvalac, "śādvalam")]
  | .locality .sikha => [(.add .valac, "śikhāvalam")]
  | .locality .utkara => [(.add .cha, "utkarīyam")]
  | .locality .saphara => [(.add .cha, "śapharīyam")]
  | .locality .bilva => [(.kukCha, "bilvakīyam")]
  | .locality .krunca => [(.kukCha, "kruñcakīyam")]
  | .locality .taksan => [(.kukCha, "takṣakīyam")]
  | .locality .suvastu => [(.add .aN, "sauvāstavam")]

-- coverage: 4.2.77 | observed | The Suvāstu exceptions use aṇ, giving a river in ī and a non-river name in am.
-- coverage: 4.2.85 | observed | The sampled conventional river names have the matup feminine except for Suvāstu.
-- coverage: 4.2.86 | observed | Madhu, bisa and ikṣu supply masculine matup nominatives beyond the river context.
-- coverage: 4.2.87 | observed | Ḍmatup deletes the final vowel of kumuda, naḍa and vetasa while preserving each parallel choice.
-- coverage: 4.2.88 | observed | Ḍvalac on naḍa and śāda gives the neuter nominatives naḍvalam and śādvalam.
-- coverage: 4.2.89 | observed | Śikhā with valac preserves the long vowel in śikhāvalam.
-- coverage: 4.2.90 | observed | Utkara and śaphara have plain cha without k and lose their final vowel.
-- coverage: 4.2.91 | observed | Six augmented cha examples include the special shortening in kruñcā and n loss in takṣan.
-- connects: Panini.Batch.B150 | Panini.Batch.B063 | observed | The quantity decision carries through the ugit matup feminine even in the ajira exceptions.
-- connects: Panini.Batch.B158 | Panini.Derivation.Possessor | observed | The shortened ḍmatup inputs feed the m or v decision and the singular cluster loss.
-- connects: Panini.Batch.B003 | Panini.Batch.B159 | observed | Augmented forms place k at the base edge before the īya replacement of cha.
-- connects: Panini.Batch.B170 | Panini.Batch.B173 | observed | Both ṭh paths of kumuda give ika, only ṭhak raises the initial vowel.
theorem observed (x : Name) : observe x = reference x ∧
    (branches x).map Prod.fst = plans x ∧ ∀ p ∈ plans x, (realize x p).length = 1 := by
  cases x with
  | river r => cases r <;> decide +kernel
  | locality l => cases l <;> decide +kernel

/-- Exact agreement on the earlier lexicon, before the nominative.
The six additional conventional rivers have no prior derivation there. -/
-- connects: Panini.Batch.B076 | Panini.Grammar.Phonemes | stem_comparison | Reconstruct B076's stems in order from the SLP1 bases for all shared readings.
theorem stem_comparison (x : Name) :
    let prior := (Phonemes.slpToIAST? x.slp).toList.flatMap fun s => B076.forms s x.site
    prior = if x.extra then [] else (branches x).map (fun p => p.2.stem) := by
  cases x with
  | river r => cases r <;> decide +kernel
  | locality l => cases l <;> decide +kernel


/-! ## One supporting environment and two independent tests

We use PlaceName's exact facts and its supporting-case translation.
Ordinary stems and augmented stems are both tested against B075 *before*
choosing the more specific site and lexical rules. -/

def Name.near : Name → Bool
  | .river .suvastu | .locality .suvastu | .locality .taksan => true
  | _ => false

def Name.base (x : Name) := B075.Base.plain x.slp.data

def Name.fact (x : Name) :=
  if x.near then B075.Fact.near x.base else .present x.base

def Name.relation (x : Name) : B076.Relation :=
  if x.near then .near else .contains

inductive Reading where
  | earlier (r : PlaceName.Reading)
  | later (x : Name)
  deriving DecidableEq, Repr

def Reading.fact : Reading → B075.Fact
  | .earlier r => r.fact
  | .later x => x.fact

def Reading.relation : Reading → B076.Relation
  | .earlier r => r.relation
  | .later x => x.relation

abbrev Eligible (q : Context) (r : Reading) : Prop :=
  q.land = true ∧ q.naming = true ∧ q.source = B076.support r.relation ∧ r.fact ∈ q.facts

def initial (q : Context) (x : Name) :=
  if x.fact ∈ q.facts then
    B075.place q.land q.naming (PlaceName.caseOf q.source) x.base [x.fact]
  else none

-- connects: Panini.Batch.B075 | Panini.Batch.B076 | initial_eq | Only the supplied case and matching fact authorize an initial geographical affix for the later names.
theorem initial_eq (q : Context) (x : Name) :
    initial q x = if Eligible q (.later x) then some (B075.placeAffix x.base) else none := by
  have he : B075.evidence x.base [x.fact] (PlaceName.caseOf q.source) = true ↔
      q.source = B076.support x.relation := by
    cases hv : q.source <;> cases hn : x.near <;>
      simp [B075.evidence, PlaceName.caseOf, Name.fact, hn, Name.relation, B076.support]
  by_cases h : x.fact ∈ q.facts <;>
    simp [initial, B075.place, B075.license, h, Eligible, Reading.fact, Reading.relation, he]

def generate (q : Context) : Reading → List (Plan × String)
  | .earlier r => (PlaceName.derive q r).flatMap PlaceName.observe
  | .later x => match initial q x with
    | none => []
    | some _ => observe x

def dictionary : Reading → List (Plan × String)
  | .earlier r => PlaceName.expected r
  | .later x => reference x

-- connects: Panini.Derivation.PlaceName | Panini.Derivation.Possessor | generate_eq | The same naming, case and evidence predicate governs older lup alternatives and the matup nominatives.
theorem generate_eq (q : Context) (r : Reading) :
    generate q r = if Eligible q r then dictionary r else [] := by
  cases r with
  | earlier e => exact PlaceName.observed_eq q e
  | later x =>
    rw [generate, initial_eq]
    by_cases h : Eligible q (.later x)
    · rw [if_pos h, if_pos h]; exact (observed x).1
    · rw [if_neg h, if_neg h]

theorem generate_iff (q : Context) (r : Reading) (p : Plan) (w : String) :
    (p,w) ∈ generate q r ↔ Eligible q r ∧ (p,w) ∈ dictionary r := by
  rw [generate_eq]
  by_cases h : Eligible q r <;> simp [h]

/-- The same supporting fact can yield two legitimate names. A
nominative of presence supplies the two Udumbara outcomes and the
corresponding ikṣu alternatives. Proximity to Suvāstu is genitive. -/
def both (q : Context) (s t : Reading) :=
  generate q s ++ generate q t

-- coverage: 4.2.81 | udumbara | The Udumbara janapada retains overt aṇ alongside the river matup choice under exactly the same fact.
-- coverage: 4.2.85 | udumbara | Change of site alone gives udumbarāvatī in place of the district's audumbaraḥ.
theorem udumbara (q : Context) :
    both q (.earlier .udumbara) (.later (.river .udumbara)) =
      (if Eligible q (.earlier .udumbara) then
        [(.add .aN, "audumbaraḥ"), (.add .matup, "udumbarāvatī")] else []) := by
  rw [both, generate_eq, generate_eq]
  change (if Eligible q (.earlier .udumbara) then _ else _) ++
    (if Eligible q (.earlier .udumbara) then _ else _) = _
  split <;> rfl

-- coverage: 4.2.86 | iksu | Presence of ikṣu licenses the nonriver matup and kuk-cha alongside the distinct river feminine.
theorem iksu (q : Context) :
    both q (.later (.river .iksu)) (.later (.locality .iksu)) =
      (if Eligible q (.later (.river .iksu)) then
        [(.add .matup, "ikṣumatī"), (.add .matup, "ikṣumān"), (.kukCha, "ikṣukīyam")]
       else []) := by
  rw [both, generate_eq, generate_eq]
  change (if Eligible q (.later (.river .iksu)) then _ else _) ++
    (if Eligible q (.later (.river .iksu)) then _ else _) = _
  split <;> rfl

theorem suvastu (q : Context) :
    both q (.later (.river .suvastu)) (.later (.locality .suvastu)) =
      (if Eligible q (.later (.river .suvastu)) then
        [(.add .aN, "sauvāstavī"), (.add .aN, "sauvāstavam")] else []) := by
  rw [both, generate_eq, generate_eq]
  change (if Eligible q (.later (.river .suvastu)) then _ else _) ++
    (if Eligible q (.later (.river .suvastu)) then _ else _) = _
  split <;> rfl


/-! ## Search without a known site or a known source -/

def readings : List Reading :=
  [PlaceName.Reading.pancala, .kuru, .matsya, .anga, .vanga, .magadha,
    .udumbara, .vidisa, .sirisa, .sarkara, .well .datta false, .well .datta true,
    .well .gupta false, .well .gupta true, .well .dirghavaratra false,
    .well .dirghavaratra true].map Reading.earlier ++
  [Water.udumbara, .masaka, .puskara, .iksu, .dru, .suvastu,
    .amara, .ajira, .khadira, .pulina, .sara, .ahi].map (fun r => .later (.river r)) ++
  [Land.madhu, .bisa, .iksu, .kumuda, .nada, .vetasa, .sada, .sikha,
    .utkara, .saphara, .bilva, .krunca, .taksan, .suvastu].map (fun l => .later (.locality l))

theorem all_readings (r : Reading) : r ∈ readings := by
  cases r with
  | earlier e =>
    cases e with
    | well m b => cases m <;> cases b <;> decide
    | _ => decide
  | later x =>
    cases x with
    | river r => cases r <;> decide
    | locality l => cases l <;> decide

def index := readings.flatMap fun r => (dictionary r).map (r, ·)

def candidates (w : String) : List (Reading × Plan) :=
  (index.filter fun p => p.2.2 = w).map fun p => (p.1,p.2.1)

def recover (q : Context) (w : String) : List (Reading × Plan) :=
  (candidates w).filter fun p => Eligible q p.1

theorem candidates_iff (w : String) (r : Reading) (p : Plan) :
    (r,p) ∈ candidates w ↔ (p,w) ∈ dictionary r := by
  have he : (r,p) ∈ candidates w ↔ (r,p,w) ∈ index := by simp [candidates]
  rw [he]
  simp [index, all_readings]

theorem inverse (q : Context) (w : String) (r : Reading) (p : Plan) :
    (r,p) ∈ recover q w ↔ (p,w) ∈ generate q r := by
  simp [recover, candidates_iff, generate_iff, and_comm]

def rivals (r : Reading) (p : Plan) (w : String) : List (Reading × Plan) :=
  match r with
  | .earlier (.well m _) =>
    [(.earlier (.well m false), .add (if m = .dirghavaratra then .aNj else .aN)),
     (.earlier (.well m true), .add .aNj)]
  | .earlier .sirisa =>
    if w = "śairīṣakaḥ" then [(.earlier .sirisa, .add .vuNj), (.earlier .sirisa, .add .kak)]
    else [(r,p)]
  | _ => [(r,p)]

private theorem exhaustive (r : Reading) :
    ∀ z ∈ dictionary r, candidates z.2 = rivals r z.1 z.2 := by
  cases r with
  | earlier e =>
    cases e with
    | well m b => cases m <;> cases b <;> decide +kernel
    | _ => decide +kernel
  | later x =>
    cases x with
    | river r => cases r <;> decide +kernel
    | locality l => cases l <;> decide +kernel

private theorem shared (q : Context) (r : Reading) (p : Plan) (w : String)
    (h : Eligible q r) : ∀ z ∈ rivals r p w, Eligible q z.1 := by
  cases r with
  | later x => simpa [rivals] using h
  | earlier e =>
    cases e with
    | well m b => simp only [rivals, List.mem_cons, List.not_mem_nil, or_false]
                  rintro z (rfl | rfl) <;> cases m <;> exact h
    | sirisa =>
      simp only [rivals]
      split <;> simp <;> exact h
    | _ => simpa [rivals] using h

/-- The only ambiguous generated words are the paired banks and the
two converging śirīṣa paths, even when no original reading is supplied. -/
-- coverage: 4.2.82 | exact_recovery | The śirīṣa lup word is unique, while two audible special affixes share śairīṣakaḥ.
-- coverage: 4.2.83 | exact_recovery | Both the lup and the overt ordinary śarkarā nominative have unique analyses across the full index.
-- coverage: 4.2.84 | exact_recovery | The two extra śarkarā options remain identifiable alongside the gaṇa options.
theorem exact_recovery {q : Context} {r : Reading} {p : Plan} {w : String}
    (h : (p,w) ∈ generate q r) : recover q w = rivals r p w := by
  obtain ⟨he,hw⟩ := (generate_iff q r p w).mp h
  have hc : candidates w = rivals r p w := exhaustive r (p,w) hw
  rw [recover, hc, List.filter_eq_self]
  intro z hz
  exact decide_eq_true (shared q r p w he z hz)

theorem later_unique {q : Context} {x : Name} {p : Plan} {w : String}
    (h : (p,w) ∈ generate q (.later x)) : recover q w = [(.later x,p)] :=
  exact_recovery h

theorem controls :
    candidates "naḍakīyam" = [(.later (.locality .nada), .kukCha)] ∧
    candidates "ikṣumatī" = [(.later (.river .iksu), .add .matup)] ∧
    candidates "śarkarā" = [(.earlier .sarkara, .lup .aN)] ∧
    candidates "śairīṣakaḥ" =
      [(.earlier .sirisa, .add .vuNj), (.earlier .sirisa, .add .kak)] ∧
    candidates "bhāgīrathī" = [] ∧ candidates "ikṣuvatī" = [] ∧
    candidates "naḍavān" = [] ∧ candidates "kruñcākīyam" = [] ∧
    recover ⟨true,true,.genitive,[.homeOf (.plain "suvAstu".data)]⟩ "sauvāstavī" = [] ∧
    recover ⟨true,true,.nominative,[.present (.plain "ikzu".data)]⟩ "ikṣukīyam" =
      [(.later (.locality .iksu), .kukCha)] := by decide +kernel


/-! ## A shared stem outside the geographical search

The Kāśikā contrasts a town with a pillar. We use the valac reading
alone in each case. Other gaṇa options such as ra on śikhā are outside
the scope of the B076 lexical sample. The pillar comes from the
possessive designation of 5.2.113 and is not added to the place index.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
-/

def pillar (r : B107.Reading) : List (String × String) :=
  (B107.stems "śikhā" (B107.conditioned "śikhā" r)).flatMap fun base =>
    (B063.proposals .feminine (.regular base [])).flatMap fun
      | .extended s .tap =>
        (Feminine.inflect (B076.strip s) .tap .nom .sg).map (base, ·)
      | _ => []

-- coverage: 4.2.89 | sikhavala | The neuter town takes the same valac base as the feminine designation for the pillar but differs in inflection.
-- coverage: 5.2.113 | sikhavala | On the śikhā branch only the designation supplies the pillar reading with ṭāp.
-- connects: Panini.Batch.B076 | Panini.Batch.B107 | sikhavala | The place and possessive routes meet on the base śikhāvala.
-- connects: Panini.Batch.B107 | Panini.Derivation.Feminine | sikhavala | The short a in the possessor base licenses the long feminine nominative.
theorem sikhavala (r : B107.Reading) :
    let town := branches (.locality .sikha)
    town.map (fun p => p.2.word) = ["śikhāvalam"] ∧
    pillar r = (if r = .designation then
      (town.map fun p => (p.2.stem, "śikhāvalā")) else []) ∧
    pillar .designation = [("śikhāvala","śikhāvalā")] ∧
    candidates "śikhāvalā" = [] := by
  cases r <;> decide +kernel

end Panini.Derivation.RiverNames
