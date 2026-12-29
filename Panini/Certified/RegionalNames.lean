import Panini.RuleExact
import Panini.Certified.OriginSense
import Panini.Batch.B078

/-!
# Genealogy, place words and reference in 4.2.111–145

The Kāśikā for these readings is the Puṣpā edition
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/ .
We follow the numbering of the pinned text. Some other editions count
one fewer preceding rule, so the wording fixes the correspondence.
The fourth member of 126 is discussed separately below.

This is the suffix-selection step in a śaiṣika derivation. Each query
supplies the full supporting analysis to OriginSense. The intended
relation may concern birth, provenance, ownership, etc. It is distinct
from the earlier meaning responsible for a derived source and from the
kind of thing now described. A successful proposal specifies the source
occurrence and base, retaining differences of indicatory letters even
when two suffixes have similar visible forms. The optional choice of
a paraphrase instead of derivation lies outside this step.

Each rule states its own contribution. A general grant is evaluated
before more specific prescriptions, unless a particular interaction is
explicitly included. A restrictive rule can confirm the grant or bar
it, identifying the affected prescription. A bar leaves other rules to
supply any alternative. This is independent of subsequent accent, stem
gradation, it deletion, suffix substitution and inflection.

The stem field uses single-sound SLP1 in this module. OriginSense.active
uses the semantic and syntactic fields only. Word keys are disambiguated
prātipadikas in the senses identified by the commentary. In particular
the territory, clan and ordinary lexical uses are separate analyses.
A name of a place, its region and whether it designates a village or a
janapada are geographic facts. A final compound member is supplied only
for a genuine compound. Vṛddha is the designation already assigned in
the current analysis under 1.1.73–75 and any independently applicable
extensions, including nonphonetic assignments.
-/

namespace Panini.Certified.RegionalNames

open OriginSense (Frame Residual active active_iff)
open Batch.B078 (vowels)

inductive Act where
  | grant (affix : String)
  | bar (prescription : Nat) (affix : String)
  | change (newBase : String) (affix : String)
  deriving DecidableEq

inductive Clan where
  | eastern | bharata | other
  deriving DecidableEq

/-- The immediately preceding taddhita derivation. Kaṇvādi is membership
of its input lexeme in the independently transmitted gaṇa. Gotra describes
the meaning in which that particular suffix was originally prescribed. -/
structure Prior where
  suffix : String
  gotra : Bool
  kanvadi : Bool
  clan : Clan

inductive Locality where
  | none | village | borderVillage | territory | borderTerritory | other
  deriving DecidableEq

inductive Number where
  | singular | dual | plural
  deriving DecidableEq

/-- A foot soldier is a human. A human attribute is something located
in a person, including a laugh, utterance or hair tuft. -/
inductive Target where
  | person | footSoldier | humanAttribute | boat | bovine | gruel
  | path | chapter | maxim | recreation | elephant | dung | other
  deriving DecidableEq

inductive Assessment where
  | contempt | proficiency | neutral
  deriving DecidableEq

structure Facts where
  prior : Option Prior := none
  vrddha : Bool := false
  locality : Locality := .none
  eastern : Bool := false
  vahika : Bool := false
  usinara : Bool := false
  bharadvaja : Bool := false
  desert : Bool := false
  numbers : List Number := [.singular,.dual,.plural]
  finalMember : Option String := none
  target : Target := .other
  sauvira : Bool := false
  assessment : Assessment := .neutral

structure Query where
  frame : Frame
  facts : Facts
  proposal : Nat × String × Act

abbrev Menu := String → Facts → List Act
abbrev Selection := String → Facts → List String

def generate (p : Menu) (f : Frame) (a : Facts) : List (Nat × String × Act) :=
  if active f then (p f.stem a).map fun y => (f.source,f.stem,y) else []

def run (p : Menu) (q : Query) :=
  (generate p q.frame q.facts).contains q.proposal

def Law (l : String → Facts → Act → Prop) (q : Query) :=
  Residual q.frame ∧ q.proposal.1 = q.frame.source ∧ q.proposal.2.1 = q.frame.stem ∧
    l q.frame.stem q.facts q.proposal.2.2

private theorem menuIff (p : Menu) (l : String → Facts → Act → Prop)
    (h : ∀ k a y, y ∈ p k a ↔ l k a y) :
    ∀ q, run p q = true ↔ Law l q := by
  rintro ⟨f,a,i,b,y⟩
  simp [run,generate,Law,active_iff,h,and_assoc,
    eq_comm (a := f.source),eq_comm (a := f.stem)]
  intro _
  constructor
  · rintro ⟨_,h₁,h₂,h₃,rfl⟩
    exact ⟨h₂,h₃,h₁⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨_,h₃,h₁,h₂,rfl⟩

def choose (p : Selection) := run (fun k a => (p k a).map Act.grant)
def Accepts (l : String → Facts → String → Prop) :=
  Law (fun k a y => ∃ t, y = .grant t ∧ l k a t)

private theorem selectionIff (p : Selection) (l : String → Facts → String → Prop)
    (h : ∀ k a t, t ∈ p k a ↔ l k a t) :
    ∀ q, choose p q = true ↔ Accepts l q := by
  apply menuIff
  intro k a y
  simp only [List.mem_map,h,eq_comm (a := y),and_comm]

def pick {α : Type} (b : Bool) (ts : List α) := if b then ts else []

@[simp] theorem pick_iff {α : Type} (b : Bool) (ts : List α) (t : α) :
    t ∈ pick b ts ↔ b = true ∧ t ∈ ts := by
  cases b <;> simp [pick]

private def test (k : String) (a : Facts) (y : Act) : Query :=
  ⟨{stem := k},a,(1,k,y)⟩

private def ofBase (k : String) (a : Facts) (y : Act) : Query :=
  ⟨{stem := k, relation := .remaining .gen, role := .gen},a,(1,k,y)⟩

/-! ## Prior derivation and the general vṛddha rule

The test of two vowels applies to the current iñ stem. Kāśi as a
clan name illustrates 113, distinct from the place name in 116.
The bhavat of 115 is vṛddha through tyadādi, while the present
participle is outside this prescription.
-/

def kanva : Selection := fun _ a =>
  pick (a.prior.any fun d => d.kanvadi && d.gotra) ["aṇ"]

private def descendant : Facts :=
  {prior := some ⟨"yañ", true, true, .other⟩, vrddha := true}

-- coverage: 4.2.111 | exactKanva | Give aṇ to a stem ending in a suffix prescribed for gotra after a Kaṇvādi source.
-- reading: 4.2.111 | exactKanva | Kāśikā places gotra on the earlier prescription, with a new śaiṣika relation now in force | Individual derivational history, gaṇa membership of the prior source, current case and meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactKanva : RuleExact "4.2.111" (choose kanva)
    (Accepts fun _ a t =>
      (∃ d, a.prior = some d ∧ d.kanvadi = true ∧ d.gotra = true) ∧ t = "aṇ") := by
  refine ⟨selectionIff _ _ ?_,⟨ofBase "kARvya" descendant (.grant "aṇ"),by decide⟩,
    ⟨ofBase "kaRva" {} (.grant "aṇ"),by decide⟩⟩
  intro k a t
  cases e : a.prior <;> simp [kanva,e]

def gotraIn (d : Prior) := d.gotra && d.suffix == "iñ"
def inStem : Selection := fun _ a => pick (a.prior.any gotraIn) ["aṇ"]

private def daksi : Facts := {prior := some ⟨"iñ",true,false,.other⟩,vrddha := true}

-- coverage: 4.2.112 | exactIn | Give aṇ to a gotra iñ stem before the restriction on disyllabic clan names.
-- reading: 4.2.112 | exactIn | Kāśikā continues gotra as the meaning of the prior iñ and ends the Kaṇvādi condition | Last derivational suffix and its original sense, supporting śaiṣika analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactIn : RuleExact "4.2.112" (choose inStem)
    (Accepts fun _ a t =>
      (∃ d, a.prior = some d ∧ d.gotra = true ∧ d.suffix = "iñ") ∧ t = "aṇ") := by
  refine ⟨selectionIff _ _ ?_,⟨ofBase "dAkzi" daksi (.grant "aṇ"),by decide⟩,
    ⟨ofBase "sOtaNgami" {prior := some ⟨"iñ",false,false,.other⟩} (.grant "aṇ"),by decide⟩⟩
  intro k a t
  cases e : a.prior <;> simp [inStem,e,gotraIn]

def clanBar : Menu := fun k a =>
  pick ((vowels k.toList).length == 2 &&
    a.prior.any (fun d => gotraIn d && d.clan != .other)) [.bar 112 "aṇ"]

private theorem two_iff (w : List Char) : w.length = 2 ↔ ∃ x y, w = [x,y] := by
  match w with
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ => simp

private theorem clan_iff (c : Clan) :
    c ≠ .other ↔ c = .eastern ∨ c = .bharata := by
  cases c <;> decide

private def clanKasi : Facts :=
  {prior := some ⟨"iñ",true,false,.bharata⟩,vrddha := true}

-- coverage: 4.2.113 | exactClan | Block the 112 aṇ on exactly two-vowel iñ stems of eastern or Bharata gotras.
-- reading: 4.2.113 | exactClan | Kāśikā distinguishes the clans from place words and counts the vowels in the suffixed source | Stem sounds, prior suffix and meaning, clan identity, present relation and case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactClan : RuleExact "4.2.113" (run clanBar)
    (Law fun k a y => (∃ v w, vowels k.toList = [v,w]) ∧
      (∃ d, a.prior = some d ∧ d.gotra = true ∧ d.suffix = "iñ" ∧
        (d.clan = .eastern ∨ d.clan = .bharata)) ∧ y = .bar 112 "aṇ") := by
  refine ⟨menuIff _ _ ?_,⟨ofBase "kASi" clanKasi (.bar 112 "aṇ"),by decide⟩,
    ⟨ofBase "dAkzi" daksi (.bar 112 "aṇ"),by decide⟩⟩
  intro k a y
  cases e : a.prior <;> simp [clanBar,e,two_iff,clan_iff,gotraIn,and_assoc]

def general : Selection := fun _ a => pick a.vrddha ["cha"]

-- coverage: 4.2.114 | exactGeneral | Give cha in the residual senses on any vṛddha source, without a gotra or area condition.
-- reading: 4.2.114 | exactGeneral | Kāśikā general grant on vṛddha before displacement by individual special prescriptions | Prior designation, linked supporting occurrences and case for the intended relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactGeneral : RuleExact "4.2.114" (choose general)
    (Accepts fun _ a t => a.vrddha = true ∧ t = "cha") := by
  refine ⟨selectionIff _ _ ?_,⟨ofBase "kASi" clanKasi (.grant "cha"),by decide⟩,
    ⟨ofBase "nara" {} (.grant "cha"),by decide⟩⟩
  intros
  simp [general]

def bhavat : Selection := fun k a => pick (a.vrddha && k == "Bavat") ["ṭhak","chas"]

-- coverage: 4.2.115 | exactBhavat | Offer ṭhak and chas for vṛddha bhavat, preserving the distinct suffix-final s.
-- reading: 4.2.115 | exactBhavat | Kāśikā contrasts the tyadādi designation with the homophonous unmarked participle | Citation, vṛddha analysis, present relation and source case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactBhavat : RuleExact "4.2.115" (choose bhavat)
    (Accepts fun k a t => a.vrddha = true ∧ k = "Bavat" ∧ (t = "ṭhak" ∨ t = "chas")) := by
  refine ⟨selectionIff _ _ ?_,⟨ofBase "Bavat" {vrddha := true} (.grant "chas"),by decide⟩,
    ⟨ofBase "Bavat" {} (.grant "ṭhak"),by decide⟩⟩
  intros
  simp [bhavat,and_assoc]

theorem clanContrast :
    choose inStem (ofBase "kASi" clanKasi (.grant "aṇ")) ∧
    run clanBar (ofBase "kASi" clanKasi (.bar 112 "aṇ")) ∧
    choose general (ofBase "kASi" clanKasi (.grant "cha")) ∧
    ¬run clanBar (ofBase "pAnnAgAri" clanKasi (.bar 112 "aṇ")) := by decide


/-! ## Villages, eastern regions and territories

The same vowel at the end of a stem can occur in multiple regions.
119 first dispenses with vṛddha. 120 imposes it in the east. From
121 the designation continues but the east condition does not persist
until restated at 123. The ending tests in 122 are phonological. The
test of a final member in 126 is structural.
-/

def place (a : Facts) := a.locality != .none
def Place (a : Facts) := a.locality ≠ .none
def elevated (a : Facts) := place a && a.vrddha
def Elevated (a : Facts) := Place a ∧ a.vrddha = true
def territory (a : Facts) :=
  [Locality.territory,.borderTerritory].contains a.locality
def Territory (a : Facts) := a.locality = .territory ∨ a.locality = .borderTerritory

private theorem place_iff (a : Facts) : place a = true ↔ Place a := by simp [place,Place]
private theorem elevated_iff (a : Facts) : elevated a = true ↔ Elevated a := by
  simp [elevated,Elevated,place_iff]
private theorem territory_iff (a : Facts) : territory a = true ↔ Territory a := by
  simp [territory,Territory]

def vahikaVillage (a : Facts) :=
  a.vrddha && a.vahika && [Locality.village,.borderVillage].contains a.locality

def VahikaVillage (a : Facts) :=
  a.vrddha = true ∧ a.vahika = true ∧ (a.locality = .village ∨ a.locality = .borderVillage)

private theorem village_iff (a : Facts) : vahikaVillage a = true ↔ VahikaVillage a := by
  simp [vahikaVillage,VahikaVillage,and_assoc]

def village : Selection := fun _ a => pick (vahikaVillage a) ["ṭhañ","ñiṭha"]
def usinara : Selection := fun k a =>
  pick (vahikaVillage a && a.usinara) (village k a ++ general k a)

private def sakala : Facts := {locality := .village,vahika := true,vrddha := true}
private def ahvajala : Facts := {sakala with usinara := true}

-- coverage: 4.2.117 | exactVillage | Offer ṭhañ and ñiṭha for a vṛddha word denoting a Vāhīka village.
-- reading: 4.2.117 | exactVillage | Kāśikā general village grant before the Uśīnara option, retaining both marker arrangements | Geographic denotation, vṛddha designation, linked case and śaiṣika relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactVillage : RuleExact "4.2.117" (choose village)
    (Accepts fun _ a t => VahikaVillage a ∧ (t = "ṭhañ" ∨ t = "ñiṭha")) := by
  refine ⟨selectionIff _ _ ?_,⟨test "SAkala" sakala (.grant "ñiṭha"),by decide⟩,
    ⟨test "SAkala" {sakala with locality := .territory} (.grant "ṭhañ"),by decide⟩⟩
  intros
  simp [village,village_iff]

-- coverage: 4.2.118 | exactUsinara | Preserve the two Vāhīka affixes and reinstate cha in the Uśīnara subregion.
-- reading: 4.2.118 | exactUsinara | Kāśikā explicitly lists three outcomes and continues both vṛddha and Vāhīka village | Village, regional and subregional analysis, prior designation and supported relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactUsinara : RuleExact "4.2.118" (choose usinara)
    (Accepts fun _ a t => VahikaVillage a ∧ a.usinara = true ∧
      (t = "ṭhañ" ∨ t = "ñiṭha" ∨ t = "cha")) := by
  refine ⟨selectionIff _ _ ?_,⟨test "AhvajAla" ahvajala (.grant "cha"),by decide⟩,
    ⟨test "SAkala" sakala (.grant "cha"),by decide⟩⟩
  intro k a t
  cases h : a.vrddha <;> simp [usinara,village,general,village_iff,VahikaVillage,h,
    and_assoc,or_assoc]
  intro hv hl _
  simp [hv,hl,or_assoc]

def ends (s : String) (c : Char) := s.toList.getLast? == some c
def Ends (s : String) (c : Char) := ∃ t, s.toList = t ++ [c]

private theorem end_iff (s : String) (c : Char) : ends s c = true ↔ Ends s c :=
  (beq_iff_eq).trans List.getLast?_eq_some_iff

def penult (s : String) (c : Char) := s.toList.reverse[1]? == some c
def Penult (s : String) (c : Char) := ∃ t z, s.toList = t ++ [c,z]

private theorem penult_iff (s : String) (c : Char) : penult s c = true ↔ Penult s c := by
  simp only [penult,beq_iff_eq,Penult]
  constructor
  · intro h
    match e : s.toList.reverse with
    | [] | [_] => rw [e] at h; simp at h
    | z :: y :: ys =>
      rw [e] at h
      simp at h
      subst y
      exact ⟨ys.reverse,z,by simpa using congrArg List.reverse e⟩
  · rintro ⟨p,z,e⟩
    rw [e]
    simp

def uPlace (k : String) (a : Facts) := place a && (ends k 'u' || ends k 'U')
def UPlace (k : String) (a : Facts) := Place a ∧ (Ends k 'u' ∨ Ends k 'U')

private theorem uPlace_iff (k : String) (a : Facts) : uPlace k a = true ↔ UPlace k a := by
  simp [uPlace,UPlace,place_iff,end_iff]

def uSuffix : Selection := fun k a => pick (uPlace k a) ["ṭhañ"]

private def town : Facts := {locality := .village}
private def easternTown : Facts := {town with eastern := true}

-- coverage: 4.2.119 | exactU | Select ṭhañ for place words ending in short or long u.
-- reading: 4.2.119 | exactU | Kāśikā ends the vṛddha and paired-affix requirements before the regional restriction | Stem sounds, geographic reference and supported śaiṣika relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactU : RuleExact "4.2.119" (choose uSuffix)
    (Accepts fun k a t => UPlace k a ∧ t = "ṭhañ") := by
  refine ⟨selectionIff _ _ ?_,⟨test "nizAdakarzU" town (.grant "ṭhañ"),by decide⟩,
    ⟨ofBase "pawu" {} (.grant "ṭhañ"),by decide⟩⟩
  intros
  simp [uSuffix,uPlace_iff]

def eastU : Menu := fun k a =>
  pick (a.eastern && uPlace k a) [if a.vrddha then .grant "ṭhañ" else .bar 119 "ṭhañ"]

-- coverage: 4.2.120 | exactEastU | Confirm the eastern ṭhañ on vṛddha u-final place words and prohibit the 119 grant otherwise in that region.
-- reading: 4.2.120 | exactEastU | Kāśikā takes the provision as a restriction on eastern place names and contrasts Mallavāstu | Place, region, stem sounds, vṛddha, case and intended relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactEastU : RuleExact "4.2.120" (run eastU)
    (Law fun k a y => a.eastern = true ∧ UPlace k a ∧
      ((a.vrddha = true ∧ y = .grant "ṭhañ") ∨ (a.vrddha = false ∧ y = .bar 119 "ṭhañ"))) := by
  refine ⟨menuIff _ _ ?_,⟨test "mallavAstu" easternTown (.bar 119 "ṭhañ"),by decide⟩,
    ⟨test "mallavAstu" easternTown (.grant "ṭhañ"),by decide⟩⟩
  intro k a y
  cases h : a.vrddha <;> simp [eastU,h,uPlace_iff,and_assoc]

def arid : Selection := fun k a =>
  pick (elevated a && (a.desert || penult k 'y')) ["vuñ"]

private def rich : Facts := {locality := .other,vrddha := true}

-- coverage: 4.2.121 | exactArid | Give vuñ on a vṛddha place word denoting a desert or having penultimate y.
-- reading: 4.2.121 | exactArid | Kāśikā takes dhanvan as desert denotation, exemplified by Airāvata, with no eastern condition | Stem sounds, geographic denotation, designation and supported relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactArid : RuleExact "4.2.121" (choose arid)
    (Accepts fun k a t => Elevated a ∧ (a.desert = true ∨ Penult k 'y') ∧ t = "vuñ") := by
  refine ⟨selectionIff _ _ ?_,⟨test "ErAvata" {rich with desert := true} (.grant "vuñ"),by decide⟩,
    ⟨test "ErAvata" rich (.grant "vuñ"),by decide⟩⟩
  intros
  simp [arid,elevated_iff,penult_iff,and_assoc]

def tailOf (s w : String) := w.toList.isSuffixOf s.toList
def TailOf (s w : String) := ∃ p, p ++ w.toList = s.toList

private theorem tail_iff (s w : String) : tailOf s w = true ↔ TailOf s w :=
  List.isSuffixOf_iff_suffix

def trio : Selection := fun k a =>
  pick (elevated a && ["prasTa","pura","vaha"].any (tailOf k)) ["vuñ"]

-- coverage: 4.2.122 | exactTrio | Give vuñ on a vṛddha place word ending in prastha, pura or vaha.
-- reading: 4.2.122 | exactTrio | Kāśikā distributes anta to each item and allows pura even outside the east | Whole stem sounds, geographic denotation, designation and linked relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactTrio : RuleExact "4.2.122" (choose trio)
    (Accepts fun k a t => Elevated a ∧
      (TailOf k "prasTa" ∨ TailOf k "pura" ∨ TailOf k "vaha") ∧ t = "vuñ") := by
  refine ⟨selectionIff _ _ ?_,⟨test "nAndIpura" rich (.grant "vuñ"),by decide⟩,
    ⟨test "nAndIpura" {vrddha := true} (.grant "vuñ"),by decide⟩⟩
  intros
  simp [trio,tail_iff,elevated_iff,and_assoc,or_assoc]

def eastern : Selection := fun k a =>
  pick (elevated a && a.eastern && (penult k 'r' || ends k 'I')) ["vuñ"]

-- coverage: 4.2.123 | exactEastern | Require the east for vuñ after a vṛddha place name with penultimate r or final long ī.
-- reading: 4.2.123 | exactEastern | Kāśikā construes prācām with the place, for both phonological branches | Sounds, region and place analysis, vṛddha, supporting meaning and case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactEastern : RuleExact "4.2.123" (choose eastern)
    (Accepts fun k a t => Elevated a ∧ a.eastern = true ∧
      (Penult k 'r' ∨ Ends k 'I') ∧ t = "vuñ") := by
  refine ⟨selectionIff _ _ ?_,⟨test "kAkandI" {rich with eastern := true} (.grant "vuñ"),by decide⟩,
    ⟨test "dAttAmitrI" rich (.grant "vuñ"),by decide⟩⟩
  intros
  simp [eastern,elevated_iff,penult_iff,end_iff,and_assoc]

def country : Selection := fun _ a => pick (a.vrddha && territory a) ["vuñ"]

private def nation : Facts := {locality := .territory,numbers := [.plural]}

-- coverage: 4.2.124 | exactCountry | Select vuñ for vṛddha janapadas, including boundary territories but excluding mere border villages.
-- reading: 4.2.124 | exactCountry | Kāśikā takes the boundary itself to be a janapada and protects its vuñ against garta-cha | Territorial denotation and boundary status, vṛddha and supported residual meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactCountry : RuleExact "4.2.124" (choose country)
    (Accepts fun _ a t => a.vrddha = true ∧ Territory a ∧ t = "vuñ") := by
  refine ⟨selectionIff _ _ ?_,⟨test "ABisAra" {rich with locality := .territory} (.grant "vuñ"),by decide⟩,
    ⟨test "mOYjI" {rich with locality := .borderVillage} (.grant "vuñ"),by decide⟩⟩
  intros
  simp [country,territory_iff,and_assoc]

def onlyPlural (a : Facts) := a.numbers.contains .plural && a.numbers.all (· == .plural)
def OnlyPlural (a : Facts) := .plural ∈ a.numbers ∧ ∀ n ∈ a.numbers, n = .plural

private theorem plural_iff (a : Facts) : onlyPlural a = true ↔ OnlyPlural a := by
  simp [onlyPlural,OnlyPlural]

def plurals : Selection := fun _ a => pick (territory a && onlyPlural a) ["vuñ"]

-- coverage: 4.2.125 | exactPlural | Give vuñ also to non-vṛddha territorial and boundary names if exclusively plural.
-- reading: 4.2.125 | exactPlural | Kāśikā includes both designations and requires lexical plurality, excluding occasional plural use from ekaśeṣa | Lexical number inventory, territory type, supporting relation and case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactPlural : RuleExact "4.2.125" (choose plurals)
    (Accepts fun _ a t => Territory a ∧ OnlyPlural a ∧ t = "vuñ") := by
  refine ⟨selectionIff _ _ ?_,⟨test "aNga" nation (.grant "vuñ"),by decide⟩,
    ⟨test "vartanI" {locality := .territory} (.grant "vuñ"),by decide⟩⟩
  intros
  simp [plurals,territory_iff,plural_iff,and_assoc]

/-- The pinned wording has vaktra and varta. Compare the explicit split
at https://sanskritvidya.com/hi/panini/4/2/126 and Bālamanoramā's
bāhuvartaka at https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.126.htm .
The Puṣpā edition instead prints garta as the fourth member. The Nyāsa
distinguishes the final member from the bare form following bahuc. -/
def four : Selection := fun _ a =>
  pick (place a && a.finalMember.any (["kacCa","agni","vaktra","varta"].contains ·)) ["vuñ"]

-- coverage: 4.2.126 | exactFour | Give vuñ on a place compound whose last member is kaccha, agni, vaktra or varta.
-- reading: 4.2.126 | exactFour | Pinned vaktra and varta reading with Nyāsa on structural final members, irrespective of vṛddha | Geographic meaning, true compound analysis, source case and residual relation | https://sanskritvidya.com/hi/panini/4/2/126
theorem exactFour : RuleExact "4.2.126" (choose four)
    (Accepts fun _ a t => Place a ∧
      (a.finalMember = some "kacCa" ∨ a.finalMember = some "agni" ∨
       a.finalMember = some "vaktra" ∨ a.finalMember = some "varta") ∧ t = "vuñ") := by
  refine ⟨selectionIff _ _ ?_,⟨test "bahuvarta" {town with finalMember := some "varta"} (.grant "vuñ"),by decide⟩,
    ⟨test "bahukacCa" town (.grant "vuñ"),by decide⟩⟩
  intro k a t
  cases e : a.finalMember <;> simp [four,e,place_iff,and_assoc]


/-! ## What the derivative denotes

Dhūmādi is given in full for the Puṣpā recension, dividing out the
three nongeographic extensions and gaṇasūtras 95–96. Kūla uses the
Sauvīra identification of the referent following Nyāsa's kaulaka.
Samudra is the sea, where a ship and a person, unlike mere water,
are the designated referents. The three words already supplied with
vuñ in their geographic uses can also take it in other uses.

At 128 the assessment qualifies what is described by the derivative.
The Nyāsa distinguishes the ordinary and proper-name uses of nagara in
explaining the *counterexamples* outside these assessments. There aṇ
or ḍhakañ is available on other grounds. We impose no naming condition
on the positive wording nagaraśabdāt. At 129 we include the transmitted
extensions and the optional outcome for gomaya.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.127.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.128.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.129.htm
-/

def human (r : Target) := [Target.person,.footSoldier].contains r
def Human (r : Target) := r = .person ∨ r = .footSoldier
def personal (r : Target) := human r || r == .humanAttribute
def Personal (r : Target) := Human r ∨ r = .humanAttribute

private theorem human_iff (r : Target) : human r = true ↔ Human r := by simp [human,Human]
private theorem personal_iff (r : Target) : personal r = true ↔ Personal r := by
  simp [personal,Personal,human_iff]

private def dhumaPlaces :=
  ["DUma","KaRqa","SaSAdana","ArjunAda","dARqAyanasTalI","mAhakasTalI","GozasTalI",
   "mAzasTalI","rAjasTalI","rAjagfha","satrAsAha","BakzAsTalI","madrakUla","gartakUla",
   "AYjIkUla","dvyAhAva","tryAhAva","saMhIya","varvara","varcagarta","mAWara","Goza",
   "Sizya","mitra","vala","ArAjYI","DArtarAjYI","avayAta","tIrTa","kukzi","antarIpa",
   "dvIpa","aruRa","ujjayinI","dakziRApaTa","sAketa"]

def DhumaPlace (k : String) :=
  k = "DUma" ∨ k = "KaRqa" ∨ k = "SaSAdana" ∨ k = "ArjunAda" ∨ k = "dARqAyanasTalI" ∨
  k = "mAhakasTalI" ∨ k = "GozasTalI" ∨ k = "mAzasTalI" ∨ k = "rAjasTalI" ∨
  k = "rAjagfha" ∨ k = "satrAsAha" ∨ k = "BakzAsTalI" ∨ k = "madrakUla" ∨
  k = "gartakUla" ∨ k = "AYjIkUla" ∨ k = "dvyAhAva" ∨ k = "tryAhAva" ∨ k = "saMhIya" ∨
  k = "varvara" ∨ k = "varcagarta" ∨ k = "mAWara" ∨ k = "Goza" ∨ k = "Sizya" ∨
  k = "mitra" ∨ k = "vala" ∨ k = "ArAjYI" ∨ k = "DArtarAjYI" ∨ k = "avayAta" ∨
  k = "tIrTa" ∨ k = "kukzi" ∨ k = "antarIpa" ∨ k = "dvIpa" ∨ k = "aruRa" ∨
  k = "ujjayinI" ∨ k = "dakziRApaTa" ∨ k = "sAketa"

private theorem dhuma_iff (k : String) : k ∈ dhumaPlaces ↔ DhumaPlace k := by
  simp [dhumaPlaces,DhumaPlace]

def dhuma : Selection := fun k a =>
  pick ((place a && dhumaPlaces.contains k) || ["videha","Anarta","pATeya"].contains k ||
        (k == "kUla" && a.sauvira) || (k == "samudra" && (a.target == .boat || human a.target))) ["vuñ"]

-- coverage: 4.2.127 | exactDhuma | Give vuñ to Dhūmādi with the three nonlocal extensions and the restrictions on kūla and samudra.
-- reading: 4.2.127 | exactDhuma | Kāśikā in the Puṣpā recension with gaṇasūtras 95 and 96 and Nyāsa on Sauvīra | Lexical source, geography, target and its Sauvīra identity, supported case and meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactDhuma : RuleExact "4.2.127" (choose dhuma)
    (Accepts fun k a t =>
      ((Place a ∧ DhumaPlace k) ∨ k = "videha" ∨ k = "Anarta" ∨ k = "pATeya" ∨
       (k = "kUla" ∧ a.sauvira = true) ∨ (k = "samudra" ∧ (a.target = .boat ∨ Human a.target))) ∧
      t = "vuñ") := by
  refine ⟨selectionIff _ _ ?_,⟨ofBase "videha" {} (.grant "vuñ"),by decide⟩,
    ⟨test "samudra" {locality := .other} (.grant "vuñ"),by decide⟩⟩
  intros
  simp [dhuma,dhuma_iff,place_iff,human_iff,or_assoc]

def nagara : Selection := fun k a => pick (k == "nagara" && a.assessment != .neutral) ["vuñ"]

-- coverage: 4.2.128 | exactNagara | Select vuñ on nagara in a residual meaning expressing contempt or proficiency.
-- reading: 4.2.128 | exactNagara | Kāśikā on the evaluation of the derivative, with Nyāsa distinguishing the two neutral counterexamples | Lexical nagara, evaluative context, source relation and case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactNagara : RuleExact "4.2.128" (choose nagara)
    (Accepts fun k a t => k = "nagara" ∧
      (a.assessment = .contempt ∨ a.assessment = .proficiency) ∧ t = "vuñ") := by
  refine ⟨selectionIff _ _ ?_,
    ⟨test "nagara" {town with assessment := .proficiency,target := .person} (.grant "vuñ"),by decide⟩,
    ⟨test "nagara" {town with target := .person} (.grant "vuñ"),by decide⟩⟩
  intro k a t
  cases e : a.assessment <;> simp [nagara,e]

def forest : Selection := fun k a =>
  pick (k == "araRya" && (human a.target ||
    [Target.path,.chapter,.maxim,.recreation,.elephant].contains a.target)) ["vuñ"] ++
  pick (k == "araRya" && a.target == .dung) ["vuñ","ṇa"]

-- coverage: 4.2.129 | exactForest | Give vuñ from araṇya for a human and the further listed targets, with vuñ or ṇa for cow dung.
-- reading: 4.2.129 | exactForest | Kāśikā including the two supplements and Nyāsa limiting optionality to gomaya | Lexical source, derivative referent, supporting case and śaiṣika relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactForest : RuleExact "4.2.129" (choose forest)
    (Accepts fun k a t =>
      (k = "araRya" ∧ (Human a.target ∨ a.target = .path ∨ a.target = .chapter ∨
        a.target = .maxim ∨ a.target = .recreation ∨ a.target = .elephant) ∧ t = "vuñ") ∨
      (k = "araRya" ∧ a.target = .dung ∧ (t = "vuñ" ∨ t = "ṇa"))) := by
  refine ⟨selectionIff _ _ ?_,
    ⟨test "araRya" {target := .dung} (.grant "ṇa"),by decide⟩,
    ⟨test "araRya" {target := .person} (.grant "ṇa"),by decide⟩⟩
  intros
  simp [forest,human_iff,and_assoc]

/-! ## Interaction between territory and personal reference

Kuru and Yugandhara denote the plural janapadas of 125, as do Madra
and Vṛji. Kuru is also in Kacchādi. Kāśikā at 130 expressly resolves
the human cases by 134, including things inhering in a person. The two
affixes in the other Kuru cases need no further choice of derivational
explanation here. We keep the same input for the ordinally later rules.
-/

def relaxed : Selection := fun k a =>
  pick (territory a && onlyPlural a && ["kuru","yuganDara"].contains k)
    (if k == "kuru" && personal a.target then ["vuñ"] else ["vuñ","aṇ"])

-- coverage: 4.2.130 | exactRelaxed | Give vuñ or aṇ to territorial Kuru and Yugandhara, with vuñ alone for Kuru in the human domain.
-- reading: 4.2.130 | exactRelaxed | Kāśikā treats both as plural territories and resolves the Kuru overlap using 134 | Lexical number use, territorial identity, target, relation and case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactRelaxed : RuleExact "4.2.130" (choose relaxed)
    (Accepts fun k a t => Territory a ∧ OnlyPlural a ∧ (k = "kuru" ∨ k = "yuganDara") ∧
      (t = "vuñ" ∨ (t = "aṇ" ∧ ¬ (k = "kuru" ∧ Personal a.target)))) := by
  refine ⟨selectionIff _ _ ?_,⟨test "yuganDara" nation (.grant "aṇ"),by decide⟩,
    ⟨test "kuru" {nation with target := .humanAttribute} (.grant "aṇ"),by decide⟩⟩
  intro k a t
  by_cases h : k = "kuru" ∧ Personal a.target
  · simp [relaxed,territory_iff,plural_iff,personal_iff,h,h.1,h.2,and_assoc]
  · simp only [relaxed,Bool.and_eq_true,beq_iff_eq,personal_iff,h,if_false]
    simp [territory_iff,plural_iff,h,and_assoc]

def tribes : Selection := fun k a =>
  pick (territory a && onlyPlural a && ["madra","vfji"].contains k) ["kan"]

-- coverage: 4.2.131 | exactTribes | Give kan for the territorial names Madra and Vṛji in place of the plural-territory vuñ.
-- reading: 4.2.131 | exactTribes | Kāśikā with Nyāsa and Bālamanoramā on the two janapadas understood under 125 | Territorial and number analyses, lexical identity and supported residual relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactTribes : RuleExact "4.2.131" (choose tribes)
    (Accepts fun k a t => Territory a ∧ OnlyPlural a ∧
      (k = "madra" ∨ k = "vfji") ∧ t = "kan") := by
  refine ⟨selectionIff _ _ ?_,⟨test "vfji" nation (.grant "kan"),by decide⟩,
    ⟨test "kuru" nation (.grant "kan"),by decide⟩⟩
  intros
  simp [tribes,territory_iff,plural_iff,and_assoc]

def kPlace : Selection := fun k a => pick (place a && penult k 'k') ["aṇ"]

-- coverage: 4.2.132 | exactKPlace | Give aṇ after a place word with penultimate k, including final u.
-- reading: 4.2.132 | exactKPlace | Kāśikā on the whole deśa domain including Ikṣvāku, before later exceptions | Stem sounds, place reference, intended residual sense and source case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactKPlace : RuleExact "4.2.132" (choose kPlace)
    (Accepts fun k a t => Place a ∧ Penult k 'k' ∧ t = "aṇ") := by
  refine ⟨selectionIff _ _ ?_,⟨test "ikzvAku" nation (.grant "aṇ"),by decide⟩,
    ⟨test "ikzvAku" {} (.grant "aṇ"),by decide⟩⟩
  intros
  simp [kPlace,place_iff,penult_iff,and_assoc]


/-! The Puṣpā Kacchādi list includes both Kaccha, which need not
denote an exclusively plural territory, and Vijāpaka, which also
triggers 132. The inclusion of both matters for the personal rule.
Cattle and gruel in 136 are the two particular uses of go and yavāgū.
-/

def kacchadi :=
  ["kacCa","sinDu","varRu","ganDAra","maDumat","kamboja","kaSmIra","sAlva",
   "kuru","raNku","aRu","KaRqa","dvIpa","anUpa","ajavAha","vijApaka","kulUna"]

def regional (k : String) (a : Facts) := place a && kacchadi.contains k
def Regional (k : String) (a : Facts) :=
  Place a ∧
  (k = "kacCa" ∨ k = "sinDu" ∨ k = "varRu" ∨ k = "ganDAra" ∨ k = "maDumat" ∨
   k = "kamboja" ∨ k = "kaSmIra" ∨ k = "sAlva" ∨ k = "kuru" ∨ k = "raNku" ∨
   k = "aRu" ∨ k = "KaRqa" ∨ k = "dvIpa" ∨ k = "anUpa" ∨ k = "ajavAha" ∨
   k = "vijApaka" ∨ k = "kulUna")

private theorem regional_iff (k : String) (a : Facts) :
    regional k a = true ↔ Regional k a := by
  simp [regional,Regional,kacchadi,place_iff]

def kaccha : Selection := fun k a => pick (regional k a) ["aṇ"]
def people : Selection := fun k a => pick (regional k a && personal a.target) ["vuñ"]

-- coverage: 4.2.133 | exactKaccha | Give aṇ for the seventeen Kacchādi place words before more specific denotation tests.
-- reading: 4.2.133 | exactKaccha | Kāśikā Puṣpā list with geographic use and no requirement of exclusive plurality | Lexical identity, place denotation, supporting case and śaiṣika relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactKaccha : RuleExact "4.2.133" (choose kaccha)
    (Accepts fun k a t => Regional k a ∧ t = "aṇ") := by
  refine ⟨selectionIff _ _ ?_,⟨test "kacCa" {locality := .other} (.grant "aṇ"),by decide⟩,
    ⟨test "kacCa" {} (.grant "aṇ"),by decide⟩⟩
  intros
  simp [kaccha,regional_iff]

-- coverage: 4.2.134 | exactPeople | Substitute the vuñ prescription for Kacchādi when the derivative denotes a person or something located in a person.
-- reading: 4.2.134 | exactPeople | Kāśikā includes human attributes and continues the full geographic list, prior to 135 | Place word, analysis of the referent, linked case and sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactPeople : RuleExact "4.2.134" (choose people)
    (Accepts fun k a t => Regional k a ∧ Personal a.target ∧ t = "vuñ") := by
  refine ⟨selectionIff _ _ ?_,
    ⟨test "vijApaka" {nation with target := .humanAttribute} (.grant "vuñ"),by decide⟩,
    ⟨test "sinDu" {nation with target := .bovine} (.grant "vuñ"),by decide⟩⟩
  intros
  simp [people,regional_iff,personal_iff,and_assoc]

def salva (k : String) (a : Facts) := k == "sAlva" && regional k a

private theorem salva_iff (k : String) (a : Facts) :
    salva k a = true ↔ k = "sAlva" ∧ Place a := by
  by_cases h : k = "sAlva" <;> simp [salva,h,regional,kacchadi,place_iff]

def infantry : Selection := fun k a =>
  pick (salva k a && personal a.target)
    (if a.target == .footSoldier then kaccha k a else people k a)

private def soldier : Facts := {nation with target := .footSoldier}

-- coverage: 4.2.135 | exactInfantry | Keep vuñ on personal Sālva uses except a foot soldier, who reverts to aṇ.
-- reading: 4.2.135 | exactInfantry | Kāśikā niyama with the Nyāsa fallback to 133 explicitly resolved | Geographic Sālva, human or attribute analysis including infantry, linked relation and case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactInfantry : RuleExact "4.2.135" (choose infantry)
    (Accepts fun k a t => k = "sAlva" ∧ Place a ∧
      (((a.target = .person ∨ a.target = .humanAttribute) ∧ t = "vuñ") ∨
       (a.target = .footSoldier ∧ t = "aṇ"))) := by
  refine ⟨selectionIff _ _ ?_,⟨test "sAlva" soldier (.grant "aṇ"),by decide⟩,
    ⟨test "sAlva" soldier (.grant "vuñ"),by decide⟩⟩
  intro k a t
  by_cases h : k = "sAlva"
  · have r : regional k a = true ↔ Place a := by simp [h,regional,kacchadi,place_iff]
    cases e : a.target <;> simp [infantry,salva_iff,kaccha,people,r,h,personal,human,
      e,regional,place_iff,kacchadi,and_assoc]
  · simp [infantry,salva_iff,h]

def products : Selection := fun k a =>
  pick (salva k a && [Target.bovine,.gruel].contains a.target) ["vuñ"]

-- coverage: 4.2.136 | exactProducts | Give vuñ specifically for a bovine or yavāgū gruel associated with Sālva.
-- reading: 4.2.136 | exactProducts | Kāśikā extends the Sālva prescription to these two nonhuman referents | Geographic identity, referent, semantic relation and case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactProducts : RuleExact "4.2.136" (choose products)
    (Accepts fun k a t => k = "sAlva" ∧ Place a ∧
      (a.target = .bovine ∨ a.target = .gruel) ∧ t = "vuñ") := by
  refine ⟨selectionIff _ _ ?_,
    ⟨test "sAlva" {nation with target := .gruel} (.grant "vuñ"),by decide⟩,
    ⟨test "sinDu" {nation with target := .gruel} (.grant "vuñ"),by decide⟩⟩
  intros
  simp [products,salva_iff,and_assoc]

/-- Resolve the 133–136 prescriptions as a group. In particular the
human restriction on Kuru and the Sālva infantry distinction coexist. -/
def byTarget : Selection := fun k a =>
  let special := infantry k a ++ products k a
  if !special.isEmpty then special
  else if (people k a).isEmpty then kaccha k a else people k a

theorem contrasts :
    byTarget "sAlva" soldier = ["aṇ"] ∧
    byTarget "sinDu" soldier = ["vuñ"] ∧
    byTarget "sAlva" {nation with target := .humanAttribute} = ["vuñ"] ∧
    byTarget "sAlva" {nation with target := .bovine} = ["vuñ"] ∧
    byTarget "sinDu" {nation with target := .bovine} = ["aṇ"] ∧
    byTarget "kuru" soldier = relaxed "kuru" soldier ∧
    relaxed "yuganDara" soldier = ["vuñ","aṇ"] := by decide

/-! ## Final members, initial sequences and cha

The janapada boundary provision in 124 continues in 125. It protects
the vuñ of a border territory, including the Trigartas, from 137.
A village along the border lacks that privilege. See also the Nyāsa
at https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.124.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.137.htm .
-/

def garta : Selection := fun _ a =>
  pick (place a && a.finalMember == some "garta") ["cha"]

-- coverage: 4.2.137 | exactGarta | Grant cha on a place compound with final member garta, distinguishing prefixed bahuc.
-- reading: 4.2.137 | exactGarta | Kāśikā and Nyāsa on the general structural prescription before priority for a boundary janapada | Geographic reading, compound structure, supported case and sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactGarta : RuleExact "4.2.137" (choose garta)
    (Accepts fun _ a t => Place a ∧ a.finalMember = some "garta" ∧ t = "cha") := by
  refine ⟨selectionIff _ _ ?_,
    ⟨test "vfkagarta" {town with finalMember := some "garta"} (.grant "cha"),by decide⟩,
    ⟨test "bahugarta" town (.grant "cha"),by decide⟩⟩
  intros
  simp [garta,place_iff,and_assoc]

def gartaWithBorder : Selection := fun k a =>
  if a.locality == .borderTerritory && !(country k a ++ plurals k a).isEmpty then ["vuñ"]
  else garta k a

theorem borderPriority (k : String) (a : Facts) (b : a.locality = .borderTerritory) :
    gartaWithBorder k a = ["vuñ"] ↔ a.vrddha = true ∨ OnlyPlural a := by
  cases v : a.vrddha <;> cases p : onlyPlural a <;> cases h : a.finalMember == some "garta" <;>
    simp [gartaWithBorder,b,country,plurals,territory,garta,place,pick,v,p,h,← plural_iff]

theorem boundaryContrast :
    let d := {nation with locality := Locality.borderTerritory,finalMember := some "garta"}
    gartaWithBorder "trigarta" d = ["vuñ"] ∧
    gartaWithBorder "trigarta" {d with locality := .borderVillage} = ["cha"] := by decide


def kata : Selection := fun k a =>
  pick (place a && a.eastern && "kawa".toList.isPrefixOf k.toList) ["cha"]

-- coverage: 4.2.139 | exactKata | Select cha on a word beginning with kaṭa and denoting a place in the east.
-- reading: 4.2.139 | exactKata | Kāśikā construes prācām with the region and tests the beginning of the source | Stem sounds, geographic reading and region, current relation and case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactKata : RuleExact "4.2.139" (choose kata)
    (Accepts fun k a t => Place a ∧ a.eastern = true ∧
      (∃ r, "kawa".toList ++ r = k.toList) ∧ t = "cha") := by
  refine ⟨selectionIff _ _ ?_,⟨test "kawanagara" easternTown (.grant "cha"),by decide⟩,
    ⟨test "kawanagara" town (.grant "cha"),by decide⟩⟩
  intros
  simp [kata,place_iff,List.isPrefixOf_iff_prefix,List.IsPrefix,and_assoc]

def royal : Menu := fun k _ =>
  pick (k == "rAjan") [.change (String.mk (k.toList.dropLast ++ ['k'])) "cha"]

-- coverage: 4.2.140 | exactRoyal | Replace the last sound of rājan by k in the cha derivation.
-- reading: 4.2.140 | exactRoyal | Kāśikā takes cha as already available and expressly drops the geographic condition | Lexical rājan, linked residual relation, proposed changed stem and affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactRoyal : RuleExact "4.2.140" (run royal)
    (Law fun k _ y => k = "rAjan" ∧ y = .change "rAjak" "cha") := by
  refine ⟨menuIff _ _ ?_,⟨ofBase "rAjan" {vrddha := true} (.change "rAjak" "cha"),by decide⟩,
    ⟨ofBase "rAjan" {vrddha := true} (.grant "cha"),by decide⟩⟩
  intro k a y
  simp only [royal,pick_iff,beq_iff_eq,List.mem_singleton]
  apply and_congr_right
  rintro rfl
  rfl

/-- Here we follow the primary three-way formulation of 141, also
given in Puruṣottamadeva's Bhāṣāvṛtti. The proposed revision to k
as penultimate generally, for e.g. sausuka, is a separate supplement.
https://sa.wikisource.org/wiki/भाषावृत्तिः/चतुर्थोऽध्यायः/द्वितीयः_पादः
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.141.htm -/
def aka : Selection := fun k a =>
  pick (elevated a && (["aka","ika"].any (tailOf k) || penult k 'K')) ["cha"]

-- coverage: 4.2.141 | exactAka | Give cha to vṛddha place words ending in aka or ika or with penultimate kh.
-- reading: 4.2.141 | exactAka | Bhāṣāvṛtti and the primary Kāśikā formulation before the separate extension to penultimate k | Stem sounds, designation, geographic meaning and linked residual case relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactAka : RuleExact "4.2.141" (choose aka)
    (Accepts fun k a t => Elevated a ∧
      (TailOf k "aka" ∨ TailOf k "ika" ∨ Penult k 'K') ∧ t = "cha") := by
  refine ⟨selectionIff _ _ ?_,⟨test "SAlmalika" rich (.grant "cha"),by decide⟩,
    ⟨test "sOsuka" rich (.grant "cha"),by decide⟩⟩
  intros
  simp [aka,tail_iff,elevated_iff,penult_iff,and_assoc,or_assoc]

/-- Distinguish the fifth term hṛda of the pinned padaccheda and
Vasu's enumeration from hrada of the Puṣpā text and examples. The
Bhāṣāvṛtti page prints hṛda in the heading but has hrada in examples.
We do not silently license both spellings for one textual witness.
https://akshara.ru/sutraani/4/2/142
https://sa.wikisource.org/wiki/भाषावृत्तिः/चतुर्थोऽध्यायः/द्वितीयः_पादः -/
inductive Witness where
  | pinned | puspa
  deriving DecidableEq

def lake : Witness → String
  | .pinned => "hfda"
  | .puspa => "hrada"

def five (w : Witness) : Selection := fun _ a =>
  pick (elevated a &&
    a.finalMember.any (["kanTA","palada","nagara","grAma",lake w].contains ·)) ["cha"]

def Five (lakeTerm : String) (a : Facts) (t : String) :=
  Elevated a ∧ (a.finalMember = some "kanTA" ∨ a.finalMember = some "palada" ∨
    a.finalMember = some "nagara" ∨ a.finalMember = some "grAma" ∨
    a.finalMember = some lakeTerm) ∧ t = "cha"

theorem five_iff (w : Witness) :
    ∀ q, choose (five w) q = true ↔ Accepts (fun _ a t => Five (lake w) a t) q := by
  apply selectionIff
  intro k a t
  cases e : a.finalMember <;> simp [five,Five,e,elevated_iff,and_assoc]

-- coverage: 4.2.142 | exactFive | Give cha on vṛddha place compounds with final member kanthā, palada, nagara, grāma or hṛda.
-- reading: 4.2.142 | exactFive | Pinned padaccheda with Vasu’s hṛda enumeration and the inherited geographic condition, keeping the Puṣpā hrada variant separate | True final compound member, vṛddha, place denotation and supported sense and case | https://akshara.ru/sutraani/4/2/142
theorem exactFive : RuleExact "4.2.142" (choose (five .pinned))
    (Accepts fun _ a t => Five "hfda" a t) := by
  exact ⟨five_iff .pinned,
    ⟨test "dAkzikanTA" {rich with finalMember := some "kanTA"} (.grant "cha"),by decide⟩,
    ⟨test "dAkzikanTA" {town with finalMember := some "kanTA"} (.grant "cha"),by decide⟩⟩

theorem separateWitnesses :
    five .puspa "dAkzihrada" {rich with finalMember := some "hrada"} = ["cha"] ∧
    five .pinned "dAkzihrada" {rich with finalMember := some "hrada"} = [] := by decide

def mountain : Selection := fun k _ => pick (k == "parvata") ["cha"]
def nonhuman : Selection := fun k a =>
  pick (!human a.target && k == "parvata") (mountain k a ++ ["aṇ"])

-- coverage: 4.2.143 | exactMountain | Give cha to parvata in a residual derivation without requiring vṛddha.
-- reading: 4.2.143 | exactMountain | Kāśikā primary prescription on the word for mountain before the nonhuman option | Lexical source, case of the connected occurrence and śaiṣika relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactMountain : RuleExact "4.2.143" (choose mountain)
    (Accepts fun k _ t => k = "parvata" ∧ t = "cha") := by
  refine ⟨selectionIff _ _ ?_,
    ⟨test "parvata" {locality := .other,target := .person} (.grant "cha"),by decide⟩,
    ⟨test "parvata" {locality := .other,target := .person} (.grant "aṇ"),by decide⟩⟩
  intros
  simp [mountain]

-- coverage: 4.2.144 | exactNonhuman | Offer cha or aṇ for parvata when the derivative denotes something other than a human.
-- reading: 4.2.144 | exactNonhuman | Kāśikā includes inanimates such as fruits and water and excludes human targets from the option | Lexical source, derivative referent and supported case and relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactNonhuman : RuleExact "4.2.144" (choose nonhuman)
    (Accepts fun k a t => ¬Human a.target ∧ k = "parvata" ∧ (t = "cha" ∨ t = "aṇ")) := by
  refine ⟨selectionIff _ _ ?_,⟨test "parvata" {locality := .other} (.grant "aṇ"),by decide⟩,
    ⟨test "parvata" soldier (.grant "aṇ"),by decide⟩⟩
  intro k a t
  by_cases h : k = "parvata" <;> simp [nonhuman,mountain,h,← human_iff,and_assoc]

/-- The geographic field bharadvaja states where the place denoted by
the source lies. It is independent of any clan in the derivational
history and of the new target's origin. -/
def bharadvaja : Selection := fun k a =>
  pick (place a && a.bharadvaja && ["kfkaRa","parRa"].contains k) ["cha"]

-- coverage: 4.2.145 | exactBharadvaja | Give cha to kṛkaṇa and parṇa denoting places in the Bhāradvāja region.
-- reading: 4.2.145 | exactBharadvaja | Kāśikā attaches Bhāradvāja to the source as a geographic qualification, excluding mere clan reference | Source lexeme and geography, case and supported residual relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
theorem exactBharadvaja : RuleExact "4.2.145" (choose bharadvaja)
    (Accepts fun k a t => Place a ∧ a.bharadvaja = true ∧
      (k = "kfkaRa" ∨ k = "parRa") ∧ t = "cha") := by
  refine ⟨selectionIff _ _ ?_,⟨test "kfkaRa" {town with bharadvaja := true} (.grant "cha"),by decide⟩,
    ⟨test "parRa" town (.grant "cha"),by decide⟩⟩
  intros
  simp [bharadvaja,place_iff,and_assoc]

/-- A source without semantic support, or with only an inappropriate
case, cannot yield any of these suffix choices even if its word form
and other analyses match perfectly. -/
theorem needsSupport (p : Menu) (f : Frame) (a : Facts) (h : ¬ Residual f) :
    generate p f a = [] := by
  simp [generate,active_iff,h]

theorem syntacticControls :
    let q := test "vfkagarta" {town with finalMember := some "garta"} (.grant "cha")
    choose garta q ∧ ¬choose garta {q with frame := {q.frame with links := []}} ∧
    ¬choose garta {q with frame := {q.frame with role := .gen}} ∧
    ¬choose garta {q with proposal := (2,"vfkagarta",.grant "cha")} := by decide

end Panini.Certified.RegionalNames

