import Panini.Whole.TransferName
import Panini.Certified.Interpretation

/-!
# From a title, a maker or a direction to the marked derivative

This extends TransferName on the derivative branch of 4.1.82. The same
instrumental dependency is used for promulgation, discovery, authorship,
production of a named object or common direction. Only a promulgated
title can supply the base for our second, accusative, dependency.

* Kāśikā and Nyāsa on 4.3.105 and 4.2.66 distinguish the independent
  Kalpa from the ancient Brāhmaṇa. We take the cited Piṅga and Aitareya
  examples, avoiding overlap with other teacher-specific prescriptions.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.105.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.66.htm
* All four ordered manual pairs are restricted to study or knowledge.
  We follow the ordinary outer aṇ account of the Nyāsa on 4.2.66,
  including Pārāśarya. Other analyses such as outer cha for that teacher
  in Bālamanoramā on 4.3.110 are outside this branch.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.110.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.111.htm
* Kāśikā on 4.3.112–119, Puṣpā recension including siridhra. The renewed
  instrumental ends the chandas condition. With uras the earlier tasi
  survives alongside yat. Only tasi receives the 1.1.38 designation.
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.114.htm

Assume analyzed nominal keys in IAST, traditional chronology, genre,
whole-expression naming and intended event as in Materials. For a pupil
the input gives the title citation and its case and dependency analysis.
We check identity of the work by token. Its spelling is supplied. For
non-prokta names we consider only independent use. In inherited slots
we implement the ordinary aṇ branch, with other effective exceptions
outside this family recorded by occurrence in otherGrants. Those
exceptions block that default only. We compute the named exceptions and
directional alternatives here. No inference about unlisted prokta
teachers, no phonology, inflection, accent or general surface parsing.
-/

namespace Panini.Whole.AncientBook

open Panini.Certified
open Panini.Certified.Materials

structure Request extends Frame where
  genre : Batch.B084.Genre := .other
  sage : Bool := false
  ancient : Bool := false
  use : RegionalSense.Use := .independent
  outer : Associations.Frame := ⟨⟨0,"",.sup 0⟩,0,[],[]⟩
  otherGrants : List (Nat × String) := []
  history : List Interpretation.Layer := []

def caseOf : Materials.Case → OriginSense.Vibhakti
  | .nom => .nom
  | .acc => .acc
  | .ins => .ins
  | .dat => .dat
  | .abl => .abl
  | .gen => .gen
  | .loc => .loc

theorem ins_iff (c : Materials.Case) : caseOf c = .ins ↔ c = .ins := by
  cases c <;> simp [caseOf]

def info (q : Request) : RegionalSense.Teaching :=
  {base :=
    {stem := q.stem, source := q.source, head := q.head, order := q.order, links := q.links,
     role := caseOf q.role,
     sense := if q.sense == .taught then .expounded
              else if q.sense == .made then .authored else .other,
     target := if [Referent.text,.monkManual,.actorManual].contains q.target
               then .book else .other}
   genre := q.genre, sage := q.sage, ancient := q.ancient, nextUse := q.use}

def parent (q : Request) : TransferName.Request :=
  {info := info q, outer := q.outer, otherGrants := q.otherGrants}

def Learner (q : Request) := q.use = .studies ∨ q.use = .knows

def Linked (q : Request) :=
  q.outer.source.token = q.head ∧ Associations.Related q.outer 1

def Clear (q : Request) := ∀ m, (q.source,m) ∉ q.otherGrants

def defaultMark (q : Request) (n : Nat) :=
  FeminineDerivations.Domain.basic (TransferName.ordinary (parent q) n)

theorem default_iff (q : Request) (n : Nat) (lo : 41083 < n) (hi : n < 44002) :
    defaultMark q n ↔ q.head ≠ q.source ∧ Clear q :=
  TransferName.ordinary_iff (parent q) n lo hi

/-! ## Competing sources for the same first affix -/

def Early (q : Request) :=
  Support .ins q.toFrame ∧ q.sense = .taught ∧ q.target = .text ∧
    q.ancient = true ∧ q.sage = true ∧
    ((q.stem = "aitareya" ∧ q.genre = .brahmana ∧ Learner q) ∨
     (q.stem = "piṅga" ∧ q.genre = .kalpa))

def early (q : Request) :=
  q.target == .text &&
  ((q.stem == "aitareya" && q.genre == .brahmana) ||
   (q.stem == "piṅga" && q.genre == .kalpa)) &&
  RegionalSense.oldWork (RegionalSense.suggest (info q) .«ṇini»)

theorem taught_iff (q : Request) :
    RegionalSense.Expounded (info q).base ↔ Support .ins q.toFrame ∧ q.sense = .taught := by
  by_cases h : q.sense = .taught <;>
    simp [RegionalSense.Expounded, RegionalSense.InSense, OriginSense.Supported,
      RegionalSense.frame, info, ins_iff, Support, h, ne_comm (a := q.source),
      and_assoc, and_left_comm, and_comm]
  split <;> simp

theorem early_iff (q : Request) : early q ↔ Early q := by
  simp only [early, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    RegionalSense.exactAncient.iff_spec, RegionalSense.OldWork, RegionalSense.suggest,
    taught_iff]
  have hb : RegionalSense.Student (info q) ↔ Learner q := Iff.rfl
  simp only [RegionalSense.Bound, RegionalSense.attach, RegionalSense.Offer,
    RegionalSense.query, hb]
  change (_ ∧ (_ ∧ _ ∧ _ ∧ ((q.genre = .brahmana ∧ Learner q ∧ _) ∨
    (q.genre = .kalpa ∧ _)))) ↔ _
  constructor
  · rintro ⟨⟨ht,⟨hs,hg⟩ | ⟨hs,hg⟩⟩,⟨hi,hr⟩,ha,hsage,hw⟩
    · simp [hg] at hw
      exact ⟨hi,hr,ht,ha,hsage,.inl ⟨hs,hg,hw⟩⟩
    · exact ⟨hi,hr,ht,ha,hsage,.inr ⟨hs,hg⟩⟩
  · rintro ⟨hi,hr,ht,ha,hsage,⟨hs,hg,hw⟩ | ⟨hs,hg⟩⟩
    · exact ⟨⟨ht,.inl ⟨hs,hg⟩⟩,⟨hi,hr⟩,ha,hsage,.inl ⟨hg,hw,trivial⟩⟩
    · exact ⟨⟨ht,.inr ⟨hs,hg⟩⟩,⟨hi,hr⟩,ha,hsage,.inr ⟨hg,.inr trivial⟩⟩

def manualQuery (q : Request) (m : Mark) : Manual :=
  ⟨request q.toFrame m, match q.use with
    | .studies => .study
    | .knows => .know
    | .independent => .standalone
    | .other => .other⟩

def ManualPair (q : Request) (a b : String) :=
  Support .ins q.toFrame ∧ q.sense = .taught ∧ Learner q ∧
    ((q.stem = a ∧ q.target = .monkManual) ∨ (q.stem = b ∧ q.target = .actorManual))

theorem first_iff (q : Request) :
    manual false (manualQuery q .nini) ↔ ManualPair q "pārāśarya" "śilālin" := by
  rw [exactNini.iff_spec]
  cases h : q.use <;>
    simp [firstPair, Teaching, Pairing, Takes, Does, manualQuery, request,
      ManualPair, Learner, h, and_assoc]

theorem second_iff (q : Request) :
    manual true (manualQuery q .ini) ↔ ManualPair q "karmanda" "kṛśāśva" := by
  rw [exactIni.iff_spec]
  cases h : q.use <;>
    simp [secondPair, Teaching, Pairing, Takes, Does, manualQuery, request,
      ManualPair, Learner, h, and_assoc]

/-- Feed the genuine default operation into ca. The additional tasi
does not depend on the availability of an ordinary aṇ. -/
def previous (q : Request) : List Effect :=
  if sameWay q.toFrame && defaultMark q 43112 then [.add q.stem .an] else []

def withTasi (q : Request) (m : Mark) :=
  extraTasi ⟨request q.toFrame m, previous q⟩

theorem withTasi_iff (q : Request) (m : Mark) :
    withTasi q m ↔ Direction q.toFrame ∧ (m = .tasi ∨ (m = .an ∧ Clear q)) := by
  unfold withTasi
  rw [exactTasi.iff_spec]
  by_cases hd : Direction q.toFrame
  · have ne : q.head ≠ q.source := hd.1.2.2.1
    by_cases hc : Clear q <;>
      simp [additional, Include, Single, Keep, Takes, Does, request, previous,
        exactDirection.iff_spec, default_iff q 43112 (by decide) (by decide), hd, hc, ne]
  · simp [additional, request, hd]

def potter (q : Request) := naming potters .vunj (request q.toFrame .vunj)
def bee (q : Request) := fourMakers (request q.toFrame .anj)

def Potter (q : Request) := Named q.toFrame ∧ Potters q.stem
def Bee (q : Request) := Named q.toFrame ∧
  (q.stem = "kṣudrā" ∨ q.stem = "bhramara" ∨ q.stem = "vaṭara" ∨ q.stem = "pādapa")

theorem potter_iff (q : Request) : potter q ↔ Potter q := by
  simp [potter, exactPotters.iff_spec, potterReading, Potter, Single, Takes, Does, request]

theorem bee_iff (q : Request) : bee q ↔ Bee q := by
  simp [bee, exactFour.iff_spec, makerReading, Bee, Single, Takes, Does, request]

theorem author_iff (q : Request) :
    TransferName.authorship (parent q) ↔ Text q.toFrame ∧ Clear q := by
  rw [TransferName.authorship_iff]
  by_cases h : q.sense = .made
  · have ht : q.sense ≠ .taught := by simp [h]
    have isText : ((info q).base.target = .book ∨ (info q).base.target = .verse) ↔
        q.target = .monkManual ∨ q.target = .actorManual ∨ q.target = .text := by
      cases e : q.target <;> simp [info, e]
    simp only [TransferName.Authored, TransferName.Request.site, parent, isText]
    simp [info, h, ht, RegionalSense.InSense, RegionalSense.frame, OriginSense.Supported, Text, Made,
      Support, ins_iff, Clear, ne_comm (a := q.source), and_assoc, and_comm, and_left_comm,
      or_assoc, or_comm, or_left_comm]
  · by_cases ht : q.sense = .taught <;>
      simp [TransferName.Authored, TransferName.Request.site, parent, info, h, ht,
        RegionalSense.InSense, Text, Made]

/-- A named text might have two reasons for aṇ. A single lexical
exception defeats both. A mere maker of an unnamed object has neither. -/
def ordinaryCreation (q : Request) :=
  (TransferName.authorship (parent q) ||
    (creation true q.toFrame && defaultMark q 43117)) && !potter q && !bee q

def OrdinaryCreation (q : Request) :=
  (Text q.toFrame ∨ Named q.toFrame) ∧ Clear q ∧ ¬Potter q ∧ ¬Bee q

theorem ordinaryCreation_iff (q : Request) : ordinaryCreation q ↔ OrdinaryCreation q := by
  have hn : Named q.toFrame → q.head ≠ q.source := fun h => h.1.1.2.2.1
  simp only [ordinaryCreation, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, author_iff, exactName.iff_spec,
    default_iff q 43117 (by decide) (by decide), potter_iff, bee_iff, OrdinaryCreation]
  constructor
  · rintro ⟨⟨⟨h,hc⟩ | ⟨h,_,hc⟩,hp⟩,hb⟩
    · exact ⟨.inl h,hc,hp,hb⟩
    · exact ⟨.inr h,hc,hp,hb⟩
  · rintro ⟨h | h,hc,hp,hb⟩
    · exact ⟨⟨.inl ⟨h,hc⟩,hp⟩,hb⟩
    · exact ⟨⟨.inr ⟨h,hn h,hc⟩,hp⟩,hb⟩

inductive Ground where
  | oldTitle | firstManual | secondManual
  | ordinaryDirection | breastDirection | additionalDirection
  | discovered | created | pottersName | fourName
  deriving DecidableEq

def grounds : List Ground :=
  [.oldTitle,.firstManual,.secondManual,.ordinaryDirection,.breastDirection,
   .additionalDirection,.discovered,.created,.pottersName,.fourName]

theorem covers (g : Ground) : g ∈ grounds := by cases g <;> decide

def Ground.mark : Ground → Mark
  | .oldTitle | .firstManual => .nini
  | .secondManual => .ini
  | .ordinaryDirection | .discovered | .created => .an
  | .breastDirection => .yat
  | .additionalDirection => .tasi
  | .pottersName => .vunj
  | .fourName => .anj

def Ground.prokta : Ground → Option Nat
  | .oldTitle => some 105
  | .firstManual => some 110
  | .secondManual => some 111
  | _ => none

def Ground.issuer : Ground → Catalog.Ref
  | .oldTitle => ⟨4,3,105⟩
  | .firstManual => ⟨4,3,110⟩
  | .secondManual => ⟨4,3,111⟩
  | .ordinaryDirection | .discovered | .created => ⟨4,1,83⟩
  | .breastDirection => ⟨4,3,114⟩
  | .additionalDirection => ⟨4,3,113⟩
  | .pottersName => ⟨4,3,118⟩
  | .fourName => ⟨4,3,119⟩

def Source (q : Request) : Ground → Prop
  | .oldTitle => Early q
  | .firstManual => ManualPair q "pārāśarya" "śilālin"
  | .secondManual => ManualPair q "karmanda" "kṛśāśva"
  | .ordinaryDirection => Direction q.toFrame ∧ q.stem ≠ "uras" ∧ Clear q
  | .breastDirection => Direction q.toFrame ∧ q.stem = "uras"
  | .additionalDirection => Direction q.toFrame
  | .discovered => Independent q.toFrame ∧ Clear q
  | .created => OrdinaryCreation q
  | .pottersName => Potter q
  | .fourName => Bee q

def license (q : Request) : Ground → Bool
  | .oldTitle => early q
  | .firstManual => manual false (manualQuery q .nini)
  | .secondManual => manual true (manualQuery q .ini)
  | .ordinaryDirection => withTasi q .an && !breast (request q.toFrame .yat)
  | .breastDirection => breast (request q.toFrame .yat)
  | .additionalDirection => withTasi q .tasi &&
      (q.stem != "uras" || breast (request q.toFrame .tasi))
  | .discovered => discovery q.toFrame && defaultMark q 43115
  | .created => ordinaryCreation q
  | .pottersName => potter q
  | .fourName => bee q

theorem license_iff (q : Request) (g : Ground) : license q g ↔ Source q g := by
  have hb (m : Mark) (h : m = .yat ∨ m = .tasi) :
      breast (request q.toFrame m) ↔ Direction q.toFrame ∧ q.stem = "uras" := by
    simp [exactUras.iff_spec, breastReading, EitherMark, Single, Keep, Takes, Does, request, h]
  cases g <;> simp only [license, Source, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, early_iff, first_iff, second_iff,
    withTasi_iff, hb .yat (.inl rfl), hb .tasi (.inr rfl), exactDiscovery.iff_spec,
    default_iff q 43115 (by decide) (by decide), ordinaryCreation_iff, potter_iff, bee_iff]
  · by_cases hd : Direction q.toFrame <;> simp [hd, and_comm]
  · by_cases hd : Direction q.toFrame <;> by_cases hu : q.stem = "uras" <;> simp [hd,hu]
  · exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.1.1.2.2.1,h.2⟩⟩

/-! ## Restriction by origin and genre, then attachment to the work -/

def title (q : Request) (n : Nat) : RegionalDerivation.TextUse :=
  let earlier := TransferName.titleUse (info q) n
  {earlier with genre := match q.target with
    | .monkManual => .monkManual
    | .actorManual => .actorManual
    | .text => earlier.genre
    | _ => .other}

theorem confine_iff (q : Request) (n : Nat) :
    RegionalDerivation.confine (title q n) ↔
    RegionalDerivation.Restricted (title q n) ∧ Learner q := by
  rw [RegionalDerivation.exactPupil.iff_spec]
  cases h : q.use <;>
    simp [RegionalDerivation.pupilSpec, title, TransferName.titleUse, info, h, Learner]

def continueTitle (q : Request) (n : Nat) :=
  let u := title q n
  (!RegionalDerivation.reserved u && q.use == .independent) ||
  (q.outer.source.token == q.head && TransferName.addOuter (info q) q.outer &&
    (!RegionalDerivation.reserved u || RegionalDerivation.confine u))

def TitleUse (q : Request) (n : Nat) :=
  (q.use = .independent ∧ ¬RegionalDerivation.Restricted (title q n)) ∨
  (Learner q ∧ Linked q)

theorem continue_iff (q : Request) (n : Nat) : continueTitle q n ↔ TitleUse q n := by
  have student : RegionalSense.Student (info q) ↔ Learner q := Iff.rfl
  simp only [continueTitle, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, beq_iff_eq, RegionalDerivation.reserved_iff, confine_iff,
    TransferName.addOuter_iff, student, TitleUse, Linked]
  by_cases hr : RegionalDerivation.Restricted (title q n) <;>
    simp [hr, and_assoc, and_left_comm, and_comm]

def Eligible (q : Request) (g : Ground) :=
  Source q g ∧ match g.prokta with
    | none => q.use = .independent
    | some n => TitleUse q n

def select (q : Request) (g : Ground) :=
  license q g && match g.prokta with
    | none => q.use == .independent
    | some n => continueTitle q n

theorem select_iff (q : Request) (g : Ground) : select q g ↔ Eligible q g := by
  cases e : g.prokta <;> simp [select, Eligible, license_iff, e, continue_iff]

/-- The announcement of a learner carries the actual case frame and
the suffix that has been authorized, before the obligatory loss. -/
structure Draft where
  request : Request
  ground : Ground
  pending : Option (Associations.Frame × String)

def draft (q : Request) (g : Ground) : Draft :=
  ⟨q,g,if q.use == .independent then none else some (q.outer,"aṇ")⟩

def issue : Pass Request Ground Draft where
  accepts q := ∃ g, Eligible q g
  allows q g d := Eligible q g ∧ d = draft q g
  run q := (grounds.filter (select q)).map fun g => (g,draft q g)
  checked := by
    intro q g d
    simp [covers, select_iff, eq_comm (a := d)]
    exact ⟨fun ⟨_,h,rfl,hd⟩ => ⟨h,hd⟩,fun ⟨h,hd⟩ => ⟨g,h,rfl,hd⟩⟩
  progress := by intro q; simp

def Ready (d : Draft) :=
  match d.pending with
  | none => True
  | some (f,_) => d.ground.prokta ≠ none ∧ f.source.token = d.request.head ∧
      Associations.Related f 1 ∧ Learner d.request

def consume (d : Draft) :=
  match d.pending with
  | none => true
  | some (f,m) => d.ground.prokta.isSome && f.source.token == d.request.head &&
      Schools.run Schools.school Schools.taught
        (TransferName.closeQuestion (info d.request) f m)

theorem consume_iff (d : Draft) : consume d ↔ Ready d := by
  cases e : d.pending with
  | none => simp [consume, Ready, e]
  | some fm =>
    rcases fm with ⟨f,m⟩
    simp only [consume, Ready, e, Bool.and_eq_true, Schools.exactTaught.iff_spec]
    cases hp : d.ground.prokta <;> cases h : d.request.use <;>
      simp [TransferName.closeQuestion, Schools.Law, Schools.school, TransferName.studyRole,
        info, h, hp, Learner, and_assoc]

theorem ready (q : Request) (g : Ground) (h : Eligible q g) : Ready (draft q g) := by
  by_cases hu : q.use = .independent
  · simp [Ready, draft, hu]
  have k := h.2
  cases e : g.prokta with
  | none => simp [e,hu] at k
  | some n =>
    rw [e] at k
    have hl := (show TitleUse q n from k).resolve_left (fun a => hu a.1)
    simp [Ready, draft, hu, e, hl.1, hl.2.1, hl.2.2]

/-! ## Recoverable morphology at both levels -/

def adverbial (q : Request) (g : Ground) :=
  Interpretation.classify (q.history ++ [.taddhita g.issuer])

theorem adverbial_iff (q : Request) (g : Ground) :
    adverbial q g ↔ g = .additionalDirection := by
  rw [adverbial, Interpretation.exactIndeclinable.iff_spec]
  have last : Interpretation.adverb (q.history ++ [.taddhita g.issuer]) ↔
      Interpretation.listed g.issuer := by
    constructor
    · rintro ⟨xs,r,e,h⟩
      have k := congrArg List.getLast? e
      simp only [List.getLast?_concat, Option.some.injEq,
        Interpretation.Layer.taddhita.injEq] at k
      exact k.symm ▸ h
    · exact fun h => ⟨q.history,g.issuer,rfl,h⟩
  rw [last]
  cases g <;> simp [Ground.issuer, Interpretation.listed]

structure Output where
  inner : Action
  indeclinable : Bool
  outer : Option TransferName.Record
  deriving DecidableEq

def finish (d : Draft) : Output :=
  ⟨(request d.request.toFrame d.ground.mark).answer, adverbial d.request d.ground,
   d.pending.map fun (f,m) => (f.source.token,f.source.stem,.luk m)⟩

def Result (d : Draft) (o : Output) :=
  o.inner = .perform d.request.source (.add d.request.stem d.ground.mark) ∧
  (o.indeclinable = true ↔ d.ground = .additionalDirection) ∧
  match d.pending with
  | none => o.outer = none
  | some (f,m) => o.outer = some (f.source.token,f.source.stem,.luk m)

theorem finish_iff (d : Draft) (o : Output) : finish d = o ↔ Result d o := by
  rcases o with ⟨i,b,x⟩
  cases e : d.pending <;>
    simp only [finish, Result, e, request, Output.mk.injEq, Option.map, ← adverbial_iff d.request d.ground]
  all_goals
    cases b <;> simp [eq_comm (a := i), eq_comm (a := x)]

def close : Pass Draft Unit Output where
  accepts := Ready
  allows d _ o := Ready d ∧ Result d o
  run d := if consume d then [((),finish d)] else []
  checked := by
    rintro d ⟨⟩ o
    by_cases h : Ready d <;> simp [consume_iff, h, ← finish_iff, eq_comm (a := o)]
  progress := by
    intro d
    exact ⟨fun h => ⟨(),_,h,(finish_iff _ _).mp rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

theorem handoff : issue.Feeds close := by
  rintro q g _ ⟨h,rfl⟩
  exact ready q g h

def pipeline := issue.chain close handoff

def Derives (q : Request) (g : Ground) (o : Output) :=
  Eligible q g ∧ o.inner = .perform q.source (.add q.stem g.mark) ∧
  (o.indeclinable = true ↔ g = .additionalDirection) ∧
  ((q.use = .independent ∧ o.outer = none) ∨
   (Learner q ∧ o.outer = some (q.head,q.outer.source.stem,.luk "aṇ")))

theorem result_iff (q : Request) (g : Ground) (o : Output) (h : Eligible q g) :
    Result (draft q g) o ↔ Derives q g o := by
  by_cases hu : q.use = .independent
  · simp [Result, draft, hu, Derives, h, Learner]
  · have k := ready q g h
    simp only [Ready, draft, beq_iff_eq, if_neg hu] at k
    obtain ⟨_,ht,_,hl⟩ := k
    simp [Result, draft, hu, Derives, h, hl, ht]

-- connects: Panini.Certified.RegionalSense | Panini.Certified.Schools | trace_iff | A licensed ancient title can bind an accusative work and lose precisely its pending learner affix.
-- connects: Panini.Certified.Materials | Panini.Certified.RegionalDerivation | trace_iff | The two ordered manual pairs enter the pupil restriction with their own prokta history.
theorem trace_iff (q : Request) (g : Ground) (o : Output) :
    (∃ d, ((g,d,()),o) ∈ pipeline.run q) ↔ Derives q g o := by
  simp only [pipeline.checked]
  change (∃ d, issue.allows q g d ∧ close.allows d () o) ↔ _
  constructor
  · rintro ⟨_,⟨h,rfl⟩,_,r⟩
    exact (result_iff q g o h).mp r
  · intro h
    exact ⟨_,⟨h.1,rfl⟩,ready q g h.1,(result_iff q g o h.1).mpr h⟩

def derive (q : Request) := pipeline.outputs q

-- connects: Panini.Certified.Materials | Panini.Certified.Interpretation | sound_complete | Tasi stays indeclinable after uras displaces the default by yat. Only the learner paths emit a second, silent suffix.
-- connects: Panini.Whole.TransferName | Panini.Certified.Materials | sound_complete | Author and name evidence converge on the same slot. The lexical maker grants displace both reasons for ordinary aṇ.
theorem sound_complete (q : Request) (o : Output) :
    o ∈ derive q ↔ ∃ g, Derives q g o := by
  simp only [derive, Pass.outputs, List.mem_map, Prod.exists, ← trace_iff]
  constructor
  · rintro ⟨g,d,⟨⟩,_,h,rfl⟩
    exact ⟨g,d,h⟩
  · rintro ⟨g,d,h⟩
    exact ⟨g,d,(),o,h,rfl⟩

theorem progress (q : Request) : derive q ≠ [] ↔ ∃ g, Eligible q g := by
  simpa [derive, Pass.outputs] using (pipeline.productive q).symm

/-- Two total passes, with one continuation at most for each of the
ten independently tested grounds. All embedded lists are finite. -/
theorem bound (q : Request) : (derive q).length ≤ 10 := by
  have step (ds : List Draft) : (ds.flatMap close.outputs).length ≤ ds.length := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have one : (close.outputs d).length ≤ 1 := by
        cases e : consume d <;> simp [Pass.outputs, close, e]
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  unfold derive pipeline
  rw [Pass.outputs_chain]
  apply Nat.le_trans (step _)
  simp only [Pass.outputs, issue, List.length_map]
  exact List.length_filter_le _ _

-- connects: Panini.Certified.Materials | Panini.Certified.Interpretation | indeclinable_iff | Recover coincidence of directions, case and the precise tasi operation from any indeclinable result, even over earlier classified layers.
theorem indeclinable_iff (q : Request) (o : Output) :
    o ∈ derive q ∧ o.indeclinable = true ↔
      Direction q.toFrame ∧ q.use = .independent ∧
      o = ⟨.perform q.source (.add q.stem .tasi),true,none⟩ := by
  rw [sound_complete]
  constructor
  · rintro ⟨⟨g,h,hi,hb,ho⟩,hu⟩
    have eg := hb.mp hu
    subst g
    have he : q.use = .independent := h.2
    have hl : ¬Learner q := by simp [Learner, he]
    have hx := (ho.resolve_right (fun a => hl a.1)).2
    exact ⟨h.1,he,by cases o; simp_all [Ground.mark]⟩
  · rintro ⟨hd,hu,rfl⟩
    exact ⟨⟨.additionalDirection,⟨hd,hu⟩,rfl,⟨fun _ => rfl,fun _ => rfl⟩,.inl ⟨hu,rfl⟩⟩,rfl⟩

/-! ## Examples and near misses -/

private def titleFrame (s : String) : Associations.Frame :=
  ⟨⟨2,s,.sup 3⟩,3,[2,3],[(2,3)]⟩

private def simple (s : String) (m : Mark) (b : Bool := false) : Output :=
  ⟨.perform 1 (.add s m),b,none⟩

private def learned (s : String) (m : Mark) (work : String) : Output :=
  ⟨.perform 1 (.add s m),false,some (2,work,.luk "aṇ")⟩

private def pinga : Request :=
  {stem := "piṅga", sense := .taught, target := .text, role := .ins, genre := .kalpa,
   ancient := true, sage := true}

private def aitareya : Request :=
  {pinga with stem := "aitareya", genre := .brahmana, use := .knows, outer := titleFrame "EtareyiR"}

example : derive pinga = [simple "piṅga" .nini] := by decide
example : derive {pinga with ancient := false} = [] := by decide
example : derive aitareya = [learned "aitareya" .nini "EtareyiR"] := by decide
example : derive {aitareya with use := .independent} = [] := by decide
example : derive {aitareya with outer := ⟨⟨7,"EtareyiR",.sup 3⟩,3,[7,3],[(7,3)]⟩} = [] := by decide

private def play : Request :=
  {stem := "śilālin", sense := .taught, target := .actorManual, role := .ins,
   use := .studies, outer := titleFrame "SElAlin"}

example : derive play = [learned "śilālin" .nini "SElAlin"] := by decide
example : derive {play with target := .monkManual} = [] := by decide
example : derive {play with use := .independent} = [] := by decide
example : derive {play with stem := "karmanda", target := .monkManual, outer := titleFrame "karmandin"} = [learned "karmanda" .ini "karmandin"] := by decide

private def byHand : Request := {stem := "kulāla", sense := .made, role := .ins}

example : derive byHand = [] := by decide
example : derive {byHand with named := true} = [simple "kulāla" .vunj] := by decide
example : derive {byHand with named := true, stem := "bhramara"} =
    [simple "bhramara" .anj] := by decide
example : derive {byHand with named := true, stem := "makṣikā"} =
    [simple "makṣikā" .an] := by decide
example : derive {byHand with named := true, target := .text} =
    [simple "kulāla" .vunj] := by decide
example : derive {play with sense := .made, use := .independent} =
    [simple "śilālin" .an] := by decide

private def discoveryCase : Request :=
  {stem := "kāśakṛtsna", role := .ins, sense := .knowledge []}

example : derive discoveryCase = [simple "kāśakṛtsna" .an] := by decide
example : derive {discoveryCase with sense := .knowledge [9]} = [] := by decide
example : derive {discoveryCase with otherGrants := [(1,"cha")]} = [] := by decide

private def front : Request :=
  {stem := "uras", role := .ins, sense := .aligned 3 3, history := [.taddhita ⟨5,3,7⟩]}

example : derive front = [simple "uras" .yat, simple "uras" .tasi true] := by decide
example : derive {front with sense := .aligned 3 1} = [] := by decide
example : derive {front with stem := "himavat"} =
    [simple "himavat" .an, simple "himavat" .tasi true] := by decide
example : derive {front with role := .gen} = [] := by decide

end Panini.Whole.AncientBook
