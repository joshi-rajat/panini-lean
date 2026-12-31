import Panini.Whole.Pass
import Panini.Certified.RegionalUsage
import Panini.Certified.RegionalNames
import Panini.Certified.RegionalDerivation
import Panini.Certified.Schools
import Panini.Certified.FeminineDerivations

/-!
## Whose name does the derivative bear?

One analyzed occurrence can name an object of devotion, the promulgator
of a work, or its author. We start on the derivative branch. Only a
promulgation can produce a bound title here. Its head becomes the
accusative support of a *second* derivation. Both underlying affixes
are recorded even when both undergo luk.

Scope and readings follow the Kāśikā and Nyāsa in the following places.
* 4.3.95–100, https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.100.htm
  and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.131.htm .
  Only Madra and Vṛji in their cited singular ruler readings are
  implemented for transfer. The comparison concerns the two plurals.
  Both base and affix come from the territory even when a personal
  affiliation would otherwise be supported. Other territorial
  transfers are outside the input domain. The material preference
  rule concerns an inanimate object excluding place and time.
* 4.3.101–109, https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.104.htm
  and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.107.htm .
  Only the listed teachers, direct pupils and Śaunakādi under the
  chandas heading, including Kalpa and ancient Brāhmaṇa in the
  restricted use, plus Caraka in mantra. A pupil exception requires
  the corresponding direct relationship in this lineage analysis.
  The separate antiquity rule 105 and its independent Kalpa are omitted.
  For the examples with Chagalin, Kaṭha and Śāṭha see 4.3.106–109 at
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/ .
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.66.htm
  Nyāsa on Kaṭha gives the two deletions in order. We follow its
  ordinary outer aṇ branch (4.2.59,64,66 in the pinned numbering).
  Specialized outer suffixes are outside this fragment.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.101.htm
  and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.116.htm .
  For the author of a text we handle the ordinary aṇ branch with an
  explicit check for other affix grants at the same slot.

Inputs supply disambiguated lexical identities, case and dependency
analyses, speaker biography, comparable plural forms and independent
usage evidence. The outer frame supplies the citation of the text in
SLP1. Its token must identify the work of the inner frame. We compute
the derivational history, without verifying the phonological spelling
of that citation. No residence, independent prokta, manual, directional,
discovery, naming (117–119), transport or material-transformation
rules are inferred from absent results. No accent or inflection.
-/

namespace Panini.Whole.TransferName

open Panini.Certified
open Panini.Certified.RegionalSense

/-- The land key uses SLP1 for the territorial selector. The
ruler and the transferred result have the IAST keys of RegionalSense. -/
structure Royal where
  land : String := ""
  facts : RegionalNames.Facts := {}
  holder : Bool := false
  warrior : Bool := false
  peoplePlural : String := ""
  landPlural : String := ""

structure Request where
  info : Teaching
  royal : Royal := {}
  patronymic : Option FamilyNames.Layer := none
  designation : RegionalUsage.Loyalty.Designation := .other
  usage : RegionalUsage.Corpus := {}
  strong : String := ""
  otherGrants : List (Nat × String) := []
  outer : Associations.Frame

def Request.site (q : Request) := q.info.base

def territory (q : Request) : OriginSense.Frame :=
  {frame q.site .nom with stem := q.royal.land}

def kanQuery (q : Request) : RegionalNames.Query :=
  ⟨territory q, q.royal.facts, q.site.source, q.royal.land, .grant "kan"⟩

def landKey (q : Request) : String :=
  if q.royal.land == "vfji" then "vṛji" else q.royal.land

def borrowed (q : Request) : Transfer :=
  ⟨⟨q.site, .attach q.site.source (landKey q) .kan⟩, q.royal.holder,
    q.royal.warrior, q.royal.peoplePlural, q.royal.landPlural, landKey q, .kan⟩

def replaceRuler (q : Request) :=
  q.site.kind == .person && q.royal.landPlural != "" &&
  ((q.site.stem == "mādra" && q.royal.land == "madra") ||
   (q.site.stem == "vārjya" && q.royal.land == "vfji")) &&
  RegionalNames.choose RegionalNames.tribes (kanQuery q) &&
  transfer (borrowed q)

def RoyalRight (q : Request) :=
  q.site.kind = .person ∧ q.royal.landPlural ≠ "" ∧
    ((q.site.stem = "mādra" ∧ q.royal.land = "madra") ∨
     (q.site.stem = "vārjya" ∧ q.royal.land = "vfji")) ∧
    OriginSense.Residual (territory q) ∧ RegionalNames.Territory q.royal.facts ∧
    RegionalNames.OnlyPlural q.royal.facts ∧
    Devotion q.site ∧ q.royal.holder = true ∧ q.royal.warrior = true ∧
    q.royal.peoplePlural = q.royal.landPlural

theorem replaceRuler_iff (q : Request) : replaceRuler q ↔ RoyalRight q := by
  simp only [replaceRuler, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    RegionalNames.exactTribes.iff_spec, RegionalNames.Accepts,
    RegionalNames.Law, exactTransfer.iff_spec, Transferred, kanQuery,
    borrowed, RoyalRight]
  simp [territory, frame, and_assoc]
  intro _ _ h _ _ _ _ _ _ _
  exact h.imp And.right And.right

def family (q : Request) : RegionalUsage.Loyalty.Question :=
  {site := q.site, patronymic := q.patronymic, title := q.designation,
   strong := q.strong, usage := q.usage, proposed := attach q.site .«vuñ»}

def sourceRole : OriginSense.Vibhakti → Materials.Case
  | .nom => .nom
  | .acc => .acc
  | .ins => .ins
  | .dat => .dat
  | .abl => .abl
  | .gen => .gen
  | .loc => .loc

theorem ins_iff (c : OriginSense.Vibhakti) : sourceRole c = .ins ↔ c = .ins := by
  cases c <;> simp [sourceRole]

/-- Preserve both lexical case and the source/head edge in moving to
the 4.3.116 frame. A building fails even if attributed to a maker. -/
def authorFrame (f : Site) : Materials.Frame :=
  {stem := f.stem, role := sourceRole f.role,
   sense := if f.sense == .authored then .made else .other,
   target := if [Referent.book,.verse].contains f.target then .text else .other,
   source := f.source, head := f.head, links := f.links, order := f.order}

def ordinary (q : Request) (n : Nat) : FeminineDerivations.Domain.Formation :=
  ⟨⟨n, ⟨q.site.source,q.site.stem,.stem,q.site.source⟩,
       [⟨q.site.head,"",.stem,q.site.source⟩]⟩,
    q.otherGrants, q.site.source, q.site.stem, "aṇ"⟩

theorem ordinary_iff (q : Request) (n : Nat) (lo : 41083 < n) (hi : n < 44002) :
    FeminineDerivations.Domain.basic (ordinary q n) ↔ q.site.head ≠ q.site.source ∧
      ∀ m, (q.site.source,m) ∉ q.otherGrants := by
  simp [FeminineDerivations.Domain.exactDefault.iff_spec, FeminineDerivations.Domain.basicSpec, FeminineDerivations.Domain.Related,
    ordinary, lo, hi, Feminines.Nominal]

def authorship (q : Request) :=
  q.site.nominal && Materials.creation false (authorFrame q.site) &&
    FeminineDerivations.Domain.basic (ordinary q 43116)

def Authored (q : Request) :=
  InSense .ins .authored q.site ∧ (q.site.target = .book ∨ q.site.target = .verse) ∧
    ∀ m, (q.site.source,m) ∉ q.otherGrants

theorem authorship_iff (q : Request) : authorship q ↔ Authored q := by
  by_cases h : q.site.target = .book ∨ q.site.target = .verse <;>
    simp [authorship, Materials.exactText.iff_spec, Materials.Text, Materials.Made,
    Materials.Support, authorFrame, ins_iff, ordinary_iff q 43116 (by decide) (by decide),
    Authored, InSense, OriginSense.Supported, frame, h, ne_comm (a := q.site.head),
    and_assoc, and_left_comm, and_comm]

/-- The tag remembers which prescription supplies the affix. -/
inductive Ground where
  | object | king | sacred | familyName | transferred | author
  | four | sage | disciple | shaunakaGroup | kalapin | chagalin | caraka
  deriving DecidableEq

def grounds : List Ground :=
  [.object,.king,.sacred,.familyName,.transferred,.author,
   .four,.sage,.disciple,.shaunakaGroup,.kalapin,.chagalin,.caraka]

theorem covers (g : Ground) : g ∈ grounds := by cases g <;> decide

def Ground.mark : Ground → Mark
  | .object => .«ṭhak»
  | .king => .«ṭhañ»
  | .sacred => .vun
  | .familyName => .«vuñ»
  | .transferred => .kan
  | .four => .«chaṇ»
  | .sage | .disciple | .shaunakaGroup => .«ṇini»
  | .chagalin => .«ḍhinuk»
  | .author | .kalapin | .caraka => .«aṇ»

def Ground.prokta : Ground → Option Nat
  | .four => some 102
  | .sage => some 103
  | .disciple => some 104
  | .shaunakaGroup => some 106
  | .kalapin => some 108
  | .chagalin => some 109
  | .caraka => some 101
  | _ => none

/-- The direct-pupil privilege is computed before the two named
exceptions displace its suffix. Kaṭha keeps that privilege. -/
def propose (q : Request) : Ground → Bool
  | .object => material (attempt q.site .«ṭhak»)
  | .king => q.site.kind == .person && ruler (attempt q.site .«ṭhañ»)
  | .sacred => (q.site.kind == .person || q.site.kind == .deity) && personal (attempt q.site .vun)
  | .familyName => !replaceRuler q && q.site.stem != "mahārāja" && RegionalUsage.Loyalty.proposal (family q)
  | .transferred => replaceRuler q
  | .author => authorship q
  | .four => fourTeachers (suggest q.info .«chaṇ»)
  | .sage => seers (suggest q.info .«ṇini»)
  | .disciple => pupils (suggest q.info .«ṇini») &&
      !kalapin (suggest q.info .«aṇ») && !chagalin (suggest q.info .«ḍhinuk»)
  | .shaunakaGroup => shaunakaMark (suggest q.info .«ṇini»)
  | .kalapin => pupils (suggest q.info .«ṇini») && kalapin (suggest q.info .«aṇ»)
  | .chagalin => pupils (suggest q.info .«ṇini») && chagalin (suggest q.info .«ḍhinuk»)
  | .caraka => q.info.genre == .mantra && q.site.stem == "caraka" &&
      expounded q.site && studying q.info && FeminineDerivations.Domain.basic (ordinary q 43101)

def Entitled (q : Request) : Ground → Prop
  | .object => Devotion q.site ∧ Insentient q.site.kind ∧ ¬Land q.site.kind ∧ q.site.kind ≠ .time
  | .king => q.site.kind = .person ∧ Devotion q.site ∧ q.site.stem = "mahārāja"
  | .sacred => (q.site.kind = .person ∨ q.site.kind = .deity) ∧ Devotion q.site ∧
      ((q.site.stem = "vāsudeva" ∧ q.site.kind = .deity) ∨ q.site.stem = "arjuna")
  | .familyName => ¬RoyalRight q ∧ q.site.stem ≠ "mahārāja" ∧ RegionalUsage.Loyalty.Law (family q)
  | .transferred => RoyalRight q
  | .author => Authored q
  | .four => Vedic q.info ∧
      (q.site.stem = "tittiri" ∨ q.site.stem = "varatantu" ∨
       q.site.stem = "khaṇḍika" ∨ q.site.stem = "ukha")
  | .sage => Vedic q.info ∧ q.info.sage = true ∧
      (q.site.stem = "kāśyapa" ∨ q.site.stem = "kauśika")
  | .disciple => Vedic q.info ∧ Immediate q.info ∧
      q.site.stem ≠ "kalāpin" ∧ q.site.stem ≠ "chagalin"
  | .shaunakaGroup => Vedic q.info ∧ q.site.stem ∈ shaunaka
  | .kalapin => Vedic q.info ∧ Immediate q.info ∧ q.site.stem = "kalāpin"
  | .chagalin => Vedic q.info ∧ Immediate q.info ∧ q.site.stem = "chagalin"
  | .caraka => q.info.genre = .mantra ∧ q.site.stem = "caraka" ∧
      Expounded q.site ∧ Student q.info ∧ q.site.head ≠ q.site.source ∧
      ∀ m, (q.site.source,m) ∉ q.otherGrants

theorem propose_iff (q : Request) (g : Ground) : propose q g ↔ Entitled q g := by
  have bk (x : Reading) : kalapin x = false ↔ ¬Kalapin x := by
    rw [← exactKalapin.iff_spec]
    simp
  have bc (x : Reading) : chagalin x = false ↔ ¬Chagalin x := by
    rw [← exactChagalin.iff_spec]
    simp
  have br : replaceRuler q = false ↔ ¬RoyalRight q := by
    rw [← replaceRuler_iff]
    simp
  cases g <;>
    simp [propose, bk, bc, br, Entitled, exactMaterial.iff_spec, exactRuler.iff_spec, exactVun.iff_spec,
      Material, Ruler, Personal, Offer, attempt, RegionalUsage.Loyalty.exactVunj.iff_spec,
      replaceRuler_iff, authorship_iff, exactTeachers.iff_spec, exactSeers.iff_spec,
      exactPupils.iff_spec, exactKalapin.iff_spec, exactChagalin.iff_spec,
      exactShaunaka.iff_spec, exactExpounded.iff_spec, studying_iff,
      ordinary_iff q 43101 (by decide) (by decide), FourTeachers, Seers, Pupils,
      Kalapin, Chagalin, Shaunaka, Bound, suggest, attach, Request.site,
      Bool.not_eq_true, and_assoc]
  · intro hv _
    simp [hv]
  · exact fun hv _ _ => hv
  · exact fun hv _ _ => hv

/-! The learner's chapter-4.2 question is built from the grammatical
role of the *work*. Its proposed aṇ is checked before it can be lost. -/

def studyRole (t : Teaching) : Schools.Study :=
  match t.nextUse with
  | .studies => .reads
  | .knows => .knows
  | _ => .other

def titleUse (t : Teaching) (n : Nat) : RegionalDerivation.TextUse :=
  {last := .prokta n
   genre := match t.genre with
     | .mantra => .mantra
     | .brahmana => .brahmana (if t.ancient then .ancient else .recent)
     | .kalpa => .kalpa
     | _ => .other
   alternatives := [.study "aṇ", .know "aṇ", .independent, .paraphrase]
   result := match t.nextUse with
     | .studies => .study "aṇ"
     | .knows => .know "aṇ"
     | .independent => .independent
     | .other => .paraphrase}

theorem confined_iff (t : Teaching) (n : Nat) :
    RegionalDerivation.confine (titleUse t n) ↔
      RegionalDerivation.Restricted (titleUse t n) ∧ Student t := by
  rw [RegionalDerivation.exactPupil.iff_spec]
  cases e : t.nextUse <;>
    simp [RegionalDerivation.pupilSpec, Student, titleUse, e]

def pending (t : Teaching) (f : Associations.Frame) : Schools.Question Schools.Lesson :=
  ⟨f, {relation := studyRole t, origin := .taughtBy t.base.stem},
   f.source.token, f.source.stem, .add "aṇ"⟩

def addOuter (t : Teaching) (f : Associations.Frame) :=
  Schools.propose Schools.school (fun _ _ => ["aṇ"]) (pending t f)

theorem addOuter_iff (t : Teaching) (f : Associations.Frame) :
    addOuter t f ↔ Associations.Related f 1 ∧ Student t := by
  unfold addOuter
  rw [Schools.exactStudy.iff_spec]
  cases e : t.nextUse <;>
    simp [Schools.Accepts, Schools.Law, pending, Schools.school, studyRole, Student, e]

def Admissible (q : Request) (g : Ground) :=
  Entitled q g ∧ ∀ n, g.prokta = some n →
    q.outer.source.token = q.site.head ∧ Associations.Related q.outer 1 ∧
    RegionalDerivation.Restricted (titleUse q.info n) ∧ Student q.info

def select (q : Request) (g : Ground) :=
  propose q g && match g.prokta with
  | none => true
  | some n => q.outer.source.token == q.site.head && addOuter q.info q.outer &&
      RegionalDerivation.confine (titleUse q.info n)

theorem select_iff (q : Request) (g : Ground) : select q g ↔ Admissible q g := by
  cases e : g.prokta <;>
    simp [select, Admissible, propose_iff, e, addOuter_iff, confined_iff,
      and_assoc, and_comm, and_left_comm]

/-- A bound work carries the actual selected outer suffix. For an
ordinary single-layer name there is no pending second operation. -/
structure Draft where
  info : Teaching
  base : String
  mark : Mark
  next : Option (Associations.Frame × String)

def draft (q : Request) (g : Ground) : Draft :=
  ⟨q.info, if g == .transferred then landKey q else q.site.stem, g.mark,
   g.prokta.map fun _ => (q.outer,"aṇ")⟩

def issue : Pass Request Ground Draft where
  accepts q := ∃ g, Admissible q g
  allows q g d := Admissible q g ∧ d = draft q g
  run q := (grounds.filter (select q)).map fun g => (g,draft q g)
  checked := by
    intro q g d
    simp [covers, select_iff, eq_comm (a := d)]
    exact ⟨fun ⟨_,h,rfl,hd⟩ => ⟨h,hd⟩, fun ⟨h,hd⟩ => ⟨g,h,rfl,hd⟩⟩
  progress := by
    intro q
    simp

/-! Two different scopes of luk. We preserve the marker that was
attached, even when it has no visible reflex. Neither source nor
suffix of a non-prokta derivative is subject to these deletions. -/

def closeQuestion (t : Teaching) (f : Associations.Frame) (m : String) :
    Schools.Question Schools.Lesson :=
  ⟨f, {relation := studyRole t, origin := .taughtBy t.base.stem, pending := some m},
   f.source.token, f.source.stem, .luk m⟩

def consume (d : Draft) : Bool :=
  match d.next with
  | none => true
  | some (f,m) => Schools.run Schools.school Schools.taught (closeQuestion d.info f m)

def Enough (d : Draft) : Prop :=
  match d.next with
  | none => True
  | some (f,_) => Associations.Related f 1 ∧ Student d.info

theorem consume_iff (d : Draft) : consume d ↔ Enough d := by
  cases e : d.next with
  | none => simp [consume, Enough, e]
  | some fm =>
    rcases fm with ⟨f,m⟩
    simp only [consume, Enough, e, Schools.exactTaught.iff_spec]
    cases h : d.info.nextUse <;>
      simp [closeQuestion, Schools.Law, Schools.school, studyRole, h, Student]

def resolve (d : Draft) : Stage :=
  match d.next with
  | none => ⟨d.info.base.source,d.base,d.mark,some d.mark⟩
  | some _ => (elide d.info d.mark).getD (priorStage d.info d.mark)

def Inner (d : Draft) (s : Stage) : Prop :=
  match d.next with
  | none => s = ⟨d.info.base.source,d.base,d.mark,some d.mark⟩
  | some _ =>
    Deleted ⟨d.info,d.mark,s⟩ ∨
      ((¬∃ r, Deleted ⟨d.info,d.mark,r⟩) ∧ s = priorStage d.info d.mark)

theorem resolve_iff (d : Draft) (s : Stage) : s = resolve d ↔ Inner d s := by
  have rule (r : Stage) : Deleted ⟨d.info,d.mark,r⟩ ↔ elide d.info d.mark = some r := by
    rw [← exactElision.iff_spec]
    simp [deleted]
  cases e : d.next with
  | none => simp [resolve, Inner, e]
  | some fm =>
    simp only [resolve, Inner, e, rule]
    cases elide d.info d.mark <;> simp [eq_comm]

abbrev Record := Nat × String × Schools.Act

def suppress (d : Draft) : Option Record :=
  d.next.map fun (f,m) => (f.source.token, f.source.stem, .luk m)

def Outer (d : Draft) (x : Option Record) : Prop :=
  match d.next with
  | none => x = none
  | some (f,m) => x = some (f.source.token,f.source.stem,.luk m)

theorem suppress_iff (d : Draft) (x : Option Record) : x = suppress d ↔ Outer d x := by
  cases e : d.next <;> simp [suppress, Outer, e]

structure Output where
  inner : Stage
  outer : Option Record
  deriving DecidableEq

def close : Pass Draft Bool Output where
  accepts := Enough
  allows d lost o := Enough d ∧ Inner d o.inner ∧ Outer d o.outer ∧ lost = o.inner.visible.isNone
  run d := if consume d then [((resolve d).visible.isNone, ⟨resolve d,suppress d⟩)] else []
  checked := by
    rintro d b ⟨i,o⟩
    by_cases h : Enough d <;>
      simp [consume_iff, h, ← resolve_iff, ← suppress_iff]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨rfl,rfl,rfl⟩
  progress := by
    intro d
    exact ⟨fun h => ⟨_,⟨resolve d,suppress d⟩,h,(resolve_iff _ _).mp rfl,
      (suppress_iff _ _).mp rfl,rfl⟩, fun ⟨_,_,h,_⟩ => h⟩

theorem issued_continues : issue.Feeds close := by
  rintro q g _ ⟨h,rfl⟩
  change Enough (draft q g)
  cases e : g.prokta with
  | none => simp [Enough, draft, e]
  | some n =>
    obtain ⟨_,hf,_,hs⟩ := h.2 n e
    simp [Enough, draft, e, hf, hs]

def pipeline := issue.chain close issued_continues

def Derives (q : Request) (g : Ground) (o : Output) :=
  Admissible q g ∧ Inner (draft q g) o.inner ∧ Outer (draft q g) o.outer

-- connects: Panini.Certified.RegionalSense | Panini.Certified.Schools | trace_iff | The selected teacher and work feed the study affix and both scopes of deletion. Only the territorial branch can replace the original base.
theorem trace_iff (q : Request) (g : Ground) (o : Output) :
    (∃ d b, ((g,d,b),o) ∈ pipeline.run q) ↔ Derives q g o := by
  simp only [pipeline.checked]
  change (∃ d b, issue.allows q g d ∧ close.allows d b o) ↔ _
  constructor
  · rintro ⟨d,b,⟨h,rfl⟩,_,hi,ho,_⟩
    exact ⟨h,hi,ho⟩
  · rintro ⟨h,hi,ho⟩
    exact ⟨draft q g, o.inner.visible.isNone, ⟨h,rfl⟩,
      issued_continues q g _ ⟨h,rfl⟩, hi,ho,rfl⟩

def derive (q : Request) := pipeline.outputs q

-- connects: Panini.Certified.RegionalNames | Panini.Certified.RegionalUsage | sound_complete | All and only the licensed histories survive. A ruling family can lose the personal operation to the territorial kan derivation.
theorem sound_complete (q : Request) (o : Output) :
    o ∈ derive q ↔ ∃ g, Derives q g o := by
  simp only [derive, Pass.outputs, List.mem_map, Prod.exists, ← trace_iff]
  constructor
  · rintro ⟨g,d,b,y,h,rfl⟩
    exact ⟨g,d,b,h⟩
  · rintro ⟨g,d,b,h⟩
    exact ⟨g,d,b,o,h,rfl⟩

theorem productive (q : Request) : derive q ≠ [] ↔ ∃ g, Admissible q g := by
  simpa [derive, Pass.outputs] using (pipeline.productive q).symm

/-- Total finite scan followed by at most one continuation per grant.
Case, dependency and lexical tests recurse only on finite input data. -/
theorem branch_bound (q : Request) : (derive q).length ≤ 13 := by
  have bound (ds : List Draft) : (ds.flatMap close.outputs).length ≤ ds.length := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have one : (close.outputs d).length ≤ 1 := by
        cases e : consume d <;> simp [Pass.outputs, close, e]
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  unfold derive pipeline
  rw [Pass.outputs_chain]
  apply Nat.le_trans (bound _)
  simp only [Pass.outputs, issue, List.length_map]
  exact List.length_filter_le _ _

/-- No operation on a personal name can survive this transfer, even if
the input includes additional usage in the sense of 4.3.99. -/
theorem royal_only (q : Request) (h : RoyalRight q) (g : Ground) :
    Admissible q g ↔ g = .transferred := by
  have hd : Devotion q.site := h.2.2.2.2.2.2.1
  have sense : q.site.sense = .devotion := hd.1.2.2.2
  have he : ¬Expounded q.site := fun e => by
    have hx : q.site.sense = .expounded := e.2.2.2
    rw [sense] at hx
    contradiction
  have ha : ¬Authored q := fun a => by
    have hx : q.site.sense = .authored := a.1.2.2.2
    rw [sense] at hx
    contradiction
  have hv : ¬Vedic q.info := fun v => he v.1
  have names : q.site.stem = "mādra" ∨ q.site.stem = "vārjya" :=
    h.2.2.1.imp And.left And.left
  rcases names with e | e <;> cases g <;>
    simp [Admissible, Entitled, Ground.prokta, e, h, h.1, hv, he, ha, Insentient, Land]

def royalOutput (q : Request) : Output :=
  ⟨⟨q.site.source,landKey q,.kan,some .kan⟩,none⟩

-- connects: Panini.Certified.RegionalNames | Panini.Certified.RegionalSense | royal_forced | For either ruler, transfer forces the territorial base and kan, excluding the personal base on every successful branch.
theorem royal_forced (q : Request) (h : RoyalRight q) (o : Output) :
    o ∈ derive q ↔ o = royalOutput q := by
  rw [sound_complete]
  rcases o with ⟨i,x⟩
  simp [Derives, royal_only q h, Inner, Outer, draft, Ground.prokta, Ground.mark,
    royalOutput, Request.site]

def doubleLuk (q : Request) : Output :=
  ⟨⟨q.site.source,"kaṭha",.«ṇini»,none⟩,
   some (q.site.head,q.outer.source.stem,.luk "aṇ")⟩

-- connects: Panini.Certified.RegionalDerivation | Panini.Certified.Schools | katha_iff | Exactly a direct Vaiśampāyana lineage licenses the Kaṭha history with two silent affixes and a linked student or knower.
theorem katha_iff (q : Request) (hk : q.site.stem = "kaṭha") (hm : q.info.genre = .mantra) :
    (∃ d b, ((Ground.disciple,d,b),doubleLuk q) ∈ pipeline.run q) ↔
      Expounded q.site ∧ (∃ tail, q.info.lineage = "vaiśampāyana" :: tail) ∧
      Student q.info ∧ q.outer.source.token = q.site.head ∧
      Associations.Related q.outer 1 := by
  rw [trace_iff]
  change q.info.base.stem = "kaṭha" at hk
  simp [Derives, Admissible, Entitled, Immediate, kalapinPupils, vaisampayanaPupils,
    Vedic, Ground.mark, Ground.prokta, draft, doubleLuk, Outer, Inner, Deleted,
    priorStage, titleUse, RegionalDerivation.Restricted, Request.site, hk, hm,
    and_assoc, and_left_comm, and_comm]
  exact fun h _ _ _ _ _ => h.symm

/-! Worked derivations. The indicated citations identify analyses in
the input. The checked output is the marked structure, before sound
rules. The tests change a single request feature wherever possible. -/
private def book (s : String) : Associations.Frame :=
  ⟨⟨2,s,.sup 3⟩,3,[2,3],[(2,3)]⟩

private def pupil (s master work : String) : Request :=
  {info := {base := teacher s, lineage := [master]}, outer := book work}

private def katha : Request := pupil "kaṭha" "vaiśampāyana" "kaWa"

example : derive katha = [doubleLuk katha] := by decide

example : derive {katha with info := {katha.info with lineage := ["other","vaiśampāyana"]}} = [] :=
  by decide

example : derive {katha with info := {katha.info with nextUse := .independent}} = [] :=
  by decide

example : derive {katha with outer := ⟨⟨7,"kaWa",.sup 3⟩,3,[7,3],[(7,3)]⟩} = [] :=
  by decide

example : derive {katha with outer := ⟨⟨2,"kaWa",.sup 0⟩,3,[2,3],[(2,3)]⟩} = [] :=
  by decide

example : derive (pupil "kalāpin" "vaiśampāyana" "kAlApa") =
    [⟨⟨1,"kalāpin",.«aṇ»,some .«aṇ»⟩,some (2,"kAlApa",.luk "aṇ")⟩] := by decide

example : derive (pupil "chagalin" "kalāpin" "CAgaleyin") =
    [⟨⟨1,"chagalin",.«ḍhinuk»,some .«ḍhinuk»⟩,some (2,"CAgaleyin",.luk "aṇ")⟩] := by decide

private def joint : Request :=
  {info := {base := teacher "kaṭhaśāṭha"}, outer := book "kAWaSAWin"}

example : derive joint =
    [⟨⟨1,"kaṭhaśāṭha",.«ṇini»,some .«ṇini»⟩,some (2,"kAWaSAWin",.luk "aṇ")⟩] := by decide

private def sage (v : Bool) : Request :=
  {info := {base := teacher "kāśyapa", sage := v, genre := .kalpa, nextUse := .knows},
   outer := book "kASyapin"}

example : derive (sage true) =
    [⟨⟨1,"kāśyapa",.«ṇini»,some .«ṇini»⟩,some (2,"kASyapin",.luk "aṇ")⟩] := by decide

example : derive (sage false) = [] := by decide

private def preferenceFor (s : String) (kind : Entity) : Request :=
  {info := {base := preferred s kind}, outer := book ""}

private def prince : Request :=
  {preferenceFor "mādra" .person with
    royal :=
      {land := "madra", holder := true, warrior := true,
       peoplePlural := "madrāḥ", landPlural := "madrāḥ",
       facts := {locality := .territory, numbers := [.plural]}}}

example : derive prince = [⟨⟨1,"madra",.kan,some .kan⟩,none⟩] := by decide

example : derive {prince with royal := {prince.royal with peoplePlural := "other"}} = [] :=
  by decide

example : derive {prince with royal := {prince.royal with holder := false}} = [] :=
  by decide

example : derive (preferenceFor "apūpa" .otherInanimate) =
    [⟨⟨1,"apūpa",.«ṭhak»,some .«ṭhak»⟩,none⟩] := by decide

example : derive (preferenceFor "grīṣma" .time) = [] := by decide

example : derive (preferenceFor "srughna" .otherPlace) = [] := by decide

example : derive {preferenceFor "vāsudeva" .person with designation := .kshatriyaName} =
    [⟨⟨1,"vāsudeva",.«vuñ»,some .«vuñ»⟩,none⟩] := by decide

example : derive {preferenceFor "vāsudeva" .deity with designation := .kshatriyaName} =
    [⟨⟨1,"vāsudeva",.vun,some .vun⟩,none⟩] := by decide

private def writer (r : Referent) : Request :=
  {info :=
    {base := {stem := "vararuci", sense := .authored, role := .ins, target := r},
     genre := .verse, nextUse := .independent}, outer := book ""}

example : derive (writer .verse) = [⟨⟨1,"vararuci",.«aṇ»,some .«aṇ»⟩,none⟩] := by decide

example : derive (writer .building) = [] := by decide

example : derive {writer .verse with otherGrants := [(1,"cha")]} = [] := by decide

example : derive {writer .verse with otherGrants := [(3,"cha")]} =
    [⟨⟨1,"vararuci",.«aṇ»,some .«aṇ»⟩,none⟩] := by decide

end Panini.Whole.TransferName
