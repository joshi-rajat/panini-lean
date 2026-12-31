import Panini.Certified.SpecialRelations
import Panini.Whole.Arguments
import Panini.Whole.Pass

/-!
# From the supporting expression to the surviving 4.4.1–41 proposal

A request has no proposed answer or rule number. The case of the linked
occurrence must be available in the ordinary anabhihita construction.
As in the Kāśikā on 4.4.28, an adverbial accusative is a karman here.
The semantic distinction from a direct object survives case assignment.
Bare lyap apamitya has a separate entry with no sup test.

For each introduction the heading is read afresh. An exception can
replace ṭhak, combine it with another affix, or replace the base.
The independent grounds below refer to the parse, lexical groups and
contract terms. A successful path then takes a compulsory second pass
over the actual introduction, including the luk of 4.4.24.

Sources, with the lexical analyses and limits of Certified.Taddhita
and Certified.SpecialRelations. See in particular the Nyāsa on renewing
the default and the Kāśikā on 4.4.10–17, 20–24, 28 and 30–31.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.1.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.28.htm
* https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/चतुर्थोऽध्यायः/चतुर्थः_पादः

Assumptions are a coherent lexical analysis (stems in SLP1), kāraka,
sense, form, number, censure and the indicated predicate refinements.
We check order, links and prior expression, not truth of the analysis.
No exceptional case government, derivation of a lexical entry, extra
vārttika occasions, accent, marker deletion, grading or inflection.
The output is a proposed morphological operation or retained phrase.
-/

namespace Panini.Whole.SpecialWork

open Certified Certified.Taddhita
open Certified.SpecialRelations (Activity Denotes Transaction Work Domain Extension
  Anu Compound Direction Prati)
open Batch

/-- The three refinements of the coarse 'other' predicate are exclusive. -/
inductive Detail where
  | play (act : Activity) (target : Denotes)
  | give (terms : Transaction) (censured : Bool)
  | make (work : Work)
  | none

structure Input where
  p : Phrase
  count : B063.Count := .sg
  marks : List CaseAssignment.Expression := []
  detail : Detail := .none
  kind : Compound := .other
  facing : Direction := .other
  origin : Position := .other
  picked : Nat := 0
  domain : Domain := .other
  extension : Extension := .other
  anu : Anu := .other
  prati : Prati := .other

def action (x : Input) : Activity × Denotes :=
  match x.detail with
  | .play a t => (a,t)
  | _ => (.other,.other)

def contract (x : Input) : Transaction × Bool :=
  match x.detail with
  | .give t c => (t,c)
  | _ => (.notGiving,false)

def work (x : Input) : Work :=
  match x.detail with
  | .make a => a
  | _ => .other

def argument (x : Input) (r : CaseAssignment.Role) : CaseAssignment.Argument :=
  ⟨⟨x.p.predicate,x.p.occurrence,r⟩,x.marks⟩

def slot : Role → Option CaseAssignment.Role
  | .means => some .instrument
  | .agent => some .agent
  | .object | .manner => some .object
  | .other => none

def row : B089.Source → Option B063.Case
  | .instr => some .instr
  | .acc => some .acc
  | _ => none

def caseRun (x : Input) : Bool :=
  if x.p.source == .bare then x.p.form == .lyap && x.p.role == .means
  else match slot x.p.role, row x.p.source with
    | some r, some c => Arguments.ordinary (Cases.canonical (argument x r) x.count c)
    | _, _ => false

def Available (x : Input) : Prop :=
  (x.p.source = .bare ∧ x.p.form = .lyap ∧ x.p.role = .means) ∨
  ∃ r, slot x.p.role = some r ∧ row x.p.source = some (Arguments.row r) ∧
    CaseAssignment.Unexpressed (argument x r)

theorem case_iff (x : Input) : caseRun x = true ↔ Available x := by
  cases hs : x.p.source <;> cases hr : x.p.role <;>
    simp [caseRun, Available, hs, hr, slot, row, Arguments.ordinary_exact,
      Arguments.Prescribed, argument, Arguments.row] <;> simp [Cases.canonical]

/-- All introduction sites. 24 is an edit after 22, never an introduction. -/
inductive Site where
  | play | prepare | seasoning | cross | tail | boat | carati | stone | parpa | pack
  | wage | trade | arms | lap | bag | carrier | crooked | result | ktri | pair
  | mixture | powder | bean | dressing | means | direction | turn | give | loan
  | glean | guard | make | hunt | ambush | path | cry | pada | take | practice
  deriving DecidableEq

def sites : List Site :=
  [.play,.prepare,.seasoning,.cross,.tail,.boat,.carati,.stone,.parpa,.pack,
   .wage,.trade,.arms,.lap,.bag,.carrier,.crooked,.result,.ktri,.pair,
   .mixture,.powder,.bean,.dressing,.means,.direction,.turn,.give,.loan,
   .glean,.guard,.make,.hunt,.ambush,.path,.cry,.pada,.take,.practice]

theorem allSites (s : Site) : s ∈ sites := by cases s <;> decide

def number : Site → Nat
  | .play => 2 | .prepare => 3 | .seasoning => 4 | .cross => 5 | .tail => 6
  | .boat => 7 | .carati => 8 | .stone => 9 | .parpa => 10 | .pack => 11
  | .wage => 12 | .trade => 13 | .arms => 14 | .lap => 15 | .bag => 16
  | .carrier => 17 | .crooked => 18 | .result => 19 | .ktri => 20 | .pair => 21
  | .mixture => 22 | .powder => 23 | .bean => 25 | .dressing => 26 | .means => 27
  | .direction => 28 | .turn => 29 | .give => 30 | .loan => 31 | .glean => 32
  | .guard => 33 | .make => 34 | .hunt => 35 | .ambush => 36 | .path => 37
  | .cry => 38 | .pada => 39 | .take => 40 | .practice => 41

def inherited (s : Site) := (B088.ordinary (number s)).map Suffix.marked

theorem heading_iff (s : Site) (d : Suffix) :
    d ∈ inherited s ↔ d = .marked .Wak := by
  have h : 1 < number s ∧ number s < 76 := by cases s <;> decide
  have t := SpecialRelations.exactScope.iff_spec ⟨4,4,number s,d⟩
  simpa [SpecialRelations.scope, SpecialRelations.ScopeSpec, inherited, h.1, h.2] using t

/-- Which branches survive, independently of the proposed operation. -/
def instr (p : Phrase) (u : Use) := Support p .instr .means ∧ p.relation = u
def obj (p : Phrase) (u : Use) := Support p .acc .object ∧ p.relation = u
def motion (p : Phrase) := Support p .instr .means ∧ (p.relation = .eat ∨ p.relation = .go)
def fusion (p : Phrase) := instr p .fused ∧ p.sense = .substance
def aligned (x : Input) :=
  (x.kind = .avyayi ∧ x.facing = .excluding) ∨ (x.kind = .pradi ∧ x.facing = .around)

def censured (x : Input) :=
  obj x.p .other ∧ (contract x).2 = true ∧
    ((contract x).1 = .giveOther ∨ ∃ n m, (contract x).1 = .advance n m)

def Grounds (x : Input) (s : Site) : Prop :=
  let p := x.p
  match s with
  | .play =>
    instr p .other ∧
    ((((action x).1 = .gamble ∨ ((action x).1 = .dig ∧ p.stem ≠ "aNguli") ∨
        (action x).1 = .win) ∧ (action x).2 = .agent) ∨
      ((action x).1 = .won ∧ (action x).2 = .object))
  | .prepare => instr p .improveExisting ∧ p.stem ≠ "kulatTa" ∧ ¬ KPenult p.stem
  | .seasoning => instr p .improveExisting ∧ (p.stem = "kulatTa" ∨ KPenult p.stem)
  | .cross => instr p .floatAcross ∧ p.stem ≠ "gopucCa" ∧ p.stem ≠ "nO" ∧ ¬ TwoVowels p.stem
  | .tail => instr p .floatAcross ∧ p.stem = "gopucCa"
  | .boat => instr p .floatAcross ∧ (p.stem = "nO" ∨ TwoVowels p.stem)
  | .carati => motion p ∧ ¬ Stone p ∧ p.stem ∉ B088.parpadi ∧ p.stem ≠ "SvagaRa"
  | .stone => motion p ∧ Stone p
  | .parpa => motion p ∧ p.stem ∈ B088.parpadi
  | .pack => motion p ∧ p.stem = "SvagaRa"
  | .wage => instr p .earnLiving ∧ p.stem ∈ vetanaKeys
  | .trade => instr p .earnLiving ∧ (p.stem = "vasna" ∨ p.stem = "krayavikraya" ∨
      p.stem = "kraya" ∨ p.stem = "vikraya")
  | .arms => instr p .earnLiving ∧ p.stem = "AyuDa"
  | .lap => instr p .carryElsewhere ∧ p.stem ∈ B088.utsangadi
  | .bag => instr p .carryElsewhere ∧ p.stem ∈ B088.bhastradi
  | .carrier => (p.sense = .path ∨ p.sense = .shoulderYoke) ∧
      instr p .carryElsewhere ∧ (p.stem = "vivaDa" ∨ p.stem = "vIvaDa")
  | .crooked => (p.sense = .crookedMotion ∨ p.sense = .poker) ∧
      instr p .carryElsewhere ∧ p.stem = "kuwilikA"
  | .result => instr p .resultOf ∧ p.stem ∈ B088.aksadyutadi ∧ p.form ≠ .ktri
  | .ktri => instr p .resultOf ∧ p.form = .ktri
  | .pair => (p.form = .lyap ∧ Support p .bare .means ∧ p.relation = .resultOf ∧
      p.stem = "apamitya") ∨ (p.form = .ordinary ∧ instr p .resultOf ∧ p.stem = "yAcita")
  | .mixture => fusion p ∧ p.stem ≠ "cUrRa" ∧ p.stem ≠ "mudga"
  | .powder => fusion p ∧ p.stem = "cUrRa"
  | .bean => fusion p ∧ p.stem = "mudga"
  | .dressing => instr p .dressed ∧ p.sense = .condiment
  | .means => instr p .vartate ∧ (p.stem = "ojas" ∨ p.stem = "sahas" ∨ p.stem = "amBas")
  | .direction => Support p .acc .manner ∧ p.relation = .vartate ∧
      ∃ l r, p.form = .compound l r ∧ (l = "prati" ∨ l = "anu") ∧
        (r = "Ipa" ∨ r = "loma" ∨ r = "kUla")
  | .turn => Support p .acc .manner ∧ p.relation = .vartate ∧ aligned x ∧
      ((p.stem = "parimuKa" ∧ p.form = .compound "pari" "muKa") ∨
       (p.stem = "paripArSva" ∧ p.form = .compound "pari" "pArSva"))
  | .give => censured x ∧ p.stem ≠ "kusIda" ∧ p.stem ≠ "daSEkAdaSa"
  | .loan => censured x ∧
      ((p.stem = "kusIda" ∧ ∃ n m, (contract x).1 = .advance n m ∧ n < m) ∨
       (p.stem = "daSEkAdaSa" ∧ (contract x).1 = .advance 10 11))
  | .glean => obj p .glean ∧ x.origin = .fallenToGround ∧ 0 < x.picked ∧ x.picked < 2
  | .guard => obj p .protect
  | .make => obj p .other ∧
      ((p.stem = "Sabda" ∧ work x = .analyseWord) ∨
       (p.stem = "dardura" ∧ work x = .manufactureVessel))
  | .hunt => obj p .strike ∧
      ((x.domain = .bird ∧ ((x.extension = .cited ∧ p.stem = "pakzin") ∨
        x.extension = .synonym ∨ x.extension = .species)) ∨
       (x.domain = .fish ∧ ((x.extension = .cited ∧ p.stem = "matsya") ∨
        (x.extension = .synonym ∧ p.stem = "mIna") ∨ x.extension = .species)) ∨
       (x.domain = .game ∧ ((x.extension = .cited ∧ p.stem = "mfga") ∨
        x.extension = .synonym ∨ x.extension = .species)))
  | .ambush => Support p .acc .manner ∧ aligned x ∧ p.stem = "paripanTa" ∧
      p.form = .compound "pari" "panTa" ∧ (p.relation = .stand ∨ p.relation = .strike)
  | .path => obj p .runTo ∧
      (((∃ l, p.form = .compound l "mATa") ∧ p.sense = .path) ∨
       p.stem = "padavI" ∨ (p.stem = "anupada" ∧ p.form = .compound "anu" "pada" ∧
         x.kind = .avyayi ∧ x.anu = .behind))
  | .cry => obj p .runTo ∧ p.stem = "Akranda" ∧ (p.sense = .placeOfCrying ∨ p.sense = .refuge)
  | .pada => obj p .take ∧ ∃ l, p.form = .compound l "pada"
  | .take => obj p .take ∧ (p.stem = "arTa" ∨ p.stem = "lalAma" ∨
      (p.stem = "pratikaRWa" ∧ p.form = .compound "prati" "kaRWa" ∧
        x.kind = .avyayi ∧ (x.prati = .distributed ∨ x.prati = .facing)))
  | .practice => obj p .practice ∧ (p.stem = "Darma" ∨ p.stem = "aDarma")

/-- The inherited affix is explicit. An optional prescription includes
the paraphrase exactly once even if there are two affixes. -/
inductive Offer where
  | obligatory (a : Proposal)
  | one (a : Proposal)
  | both (a b : Proposal)

def Offer.Allows (p : Phrase) (a : Proposal) : Offer → Prop
  | .obligatory b => a = b
  | .one b => a = .paraphrase p.analysis ∨ a = b
  | .both b c => a = .paraphrase p.analysis ∨ a = b ∨ a = c

def Offer.list (p : Phrase) : Offer → List Proposal
  | .obligatory b => [b]
  | .one b => [.paraphrase p.analysis,b]
  | .both b c => [.paraphrase p.analysis,b,c]

theorem Offer.exact (p : Phrase) (a : Proposal) (o : Offer) :
    a ∈ o.list p ↔ o.Allows p a := by cases o <;> simp [Offer.list, Offer.Allows]

theorem Offer.progress (p : Phrase) (o : Offer) : ∃ a, o.Allows p a := by
  cases o with
  | obligatory b => exact ⟨b,rfl⟩
  | one _ | both _ _ => exact ⟨_,.inl rfl⟩

def add (p : Phrase) (d : Suffix) := Proposal.attach p.occurrence p.stem d

def offer (p : Phrase) (d : Suffix) : Site → Offer
  | .seasoning | .crooked | .bean => .one (add p (.marked .aR))
  | .tail => .one (add p (.marked .WaY))
  | .boat | .trade => .one (add p (.marked .Wan))
  | .stone => .one (add p (.marked .zWal))
  | .parpa => .one (.attach p.occurrence
      (if p.stem = "pAda" then "pad" else p.stem) (.marked .zWan))
  | .pack => .both (add p (.marked .WaY)) (add p (.marked .zWan))
  | .arms => .both (add p (.marked .Ca)) (add p (.marked .Wan))
  | .bag => .one (add p (.marked .zWan))
  | .carrier => .both (add p (.marked .zWan)) (add p d)
  | .ktri => .obligatory (add p .map)
  | .pair => .one (if p.form = .lyap then .attach p.occurrence "apamitya" .kak
      else .attach p.occurrence "yAcita" .kan)
  | .powder => .one (add p .ini)
  | .give => .one (.attach p.occurrence (if p.stem = "vfdDi" then "vfDuzi" else p.stem) d)
  | .loan => .one (add p (if p.stem = "kusIda" then .marked .zWan else .other "zWac"))
  | .cry => .both (add p (.marked .WaY)) (add p d)
  | _ => .one (add p d)

/-- Dispatch the *same* proposal and supporting expression to the local
checks. Nityam prevents an inconsistent ktri annotation on a gaṇa key
from reviving an independently usable base via the general result rule. -/
def test (x : Input) (s : Site) (a : Proposal) :=
  let q : Query := ⟨x.p,a⟩
  match s with
  | .play => SpecialRelations.instrumental ⟨q,(action x).1,(action x).2⟩
  | .prepare => early .prepared [.Wak] q
  | .seasoning => early .prepared [.aR] q
  | .cross => early .crosses [.Wak] q
  | .tail => early .crosses [.WaY] q
  | .boat => early .crosses [.Wan] q
  | .carati => early .carati [.Wak] q
  | .stone => early .carati [.zWal] q
  | .parpa => early .carati [.zWan] q
  | .pack => early .carati [.WaY,.zWan] q
  | .wage => early .livelihood [.Wak] q
  | .trade => early .livelihood [.Wan] q
  | .arms => early .livelihood [.Ca,.Wan] q
  | .lap => early .transports [.Wak] q
  | .bag => early .transports [.zWan] q
  | .carrier => carriers q
  | .crooked => crooked q
  | .result => early .broughtAbout [.Wak] q && q.phrase.form != .ktri
  | .ktri => compulsory q
  | .pair => resultPair q
  | .mixture => mixed (.marked .Wak) q
  | .powder => mixed .ini q
  | .bean => mixed (.marked .aR) q
  | .dressing => defaultRun .instr .means .dressed dressing q
  | .means => defaultRun .instr .means .vartate supports q
  | .direction => defaultRun .acc .manner .vartate direction q
  | .turn => SpecialRelations.turn ⟨q,x.kind,x.facing⟩
  | .give => SpecialRelations.give ⟨q,(contract x).1,(contract x).2⟩
  | .loan => SpecialRelations.specialLoan ⟨q,(contract x).1,(contract x).2⟩
  | .glean => gleanRun ⟨q,x.origin,x.picked⟩
  | .guard => defaultRun .acc .object .protect (fun _ => true) q
  | .make => SpecialRelations.make ⟨q,work x⟩
  | .hunt => SpecialRelations.hunt ⟨q,x.domain,x.extension⟩
  | .ambush => SpecialRelations.ambush ⟨q,x.kind,x.facing⟩
  | .path => SpecialRelations.runPath ⟨q,x.kind,x.anu⟩
  | .cry => SpecialRelations.cry q
  | .pada => defaultRun .acc .object .take padaEnding q
  | .take => SpecialRelations.take ⟨q,x.kind,x.prati⟩
  | .practice => defaultRun .acc .object .practice ethicalTerm q

set_option maxHeartbeats 1400000 in
theorem test_iff (x : Input) (s : Site) (a : Proposal) :
    test x s a = true ↔ Grounds x s ∧ (offer x.p (.marked .Wak) s).Allows x.p a := by
  cases s <;> simp only [test, Grounds, offer, Offer.Allows, add, Bool.and_eq_true,
    SpecialRelations.exactInstrumental.iff_spec, SpecialRelations.InstrumentalSpec,
    exactPrepared.iff_spec, prepareSpec,
    exactSeasoning.iff_spec, seasonSpec,
    exactCrossing.iff_spec, crossingSpec,
    exactCowTail.iff_spec, tailSpec,
    exactBoat.iff_spec, boatSpec,
    exactCarati.iff_spec, ordinaryMotion,
    exactTouchstone.iff_spec, stoneSpec,
    exactParpa.iff_spec, parpaSpec,
    exactPack.iff_spec, packSpec,
    exactWage.iff_spec, wageSpec,
    exactTrade.iff_spec, tradeSpec,
    exactArms.iff_spec, armsSpec,
    exactUtsanga.iff_spec, lapSpec,
    exactBhastra.iff_spec, bagSpec,
    exactVivadha.iff_spec, carrierSpec,
    exactKutilika.iff_spec, crookedSpec,
    exactAksadyuta.iff_spec, resultSpec,
    exactKtri.iff_spec, compulsorySpec,
    exactResultPair.iff_spec, resultPairSpec,
    exactMixture.iff_spec, mixSpec,
    exactPowder.iff_spec, powderSpec,
    exactMudga.iff_spec, beanSpec,
    exactDressing.iff_spec, dressingSpec,
    exactVartate.iff_spec, instrumentalSpec,
    exactDirection.iff_spec, directionSpec,
    SpecialRelations.exactTurn.iff_spec, SpecialRelations.TurnSpec,
    SpecialRelations.exactGive.iff_spec, SpecialRelations.GiveSpec,
    SpecialRelations.exactSpecialLoan.iff_spec, SpecialRelations.SpecialLoanSpec,
    exactGleaning.iff_spec, gleanSpec,
    exactProtection.iff_spec, guardSpec,
    SpecialRelations.exactMake.iff_spec, SpecialRelations.MakeSpec,
    SpecialRelations.exactHunt.iff_spec, SpecialRelations.HuntSpec,
    SpecialRelations.exactAmbush.iff_spec, SpecialRelations.AmbushSpec,
    SpecialRelations.exactRunPath.iff_spec, SpecialRelations.RunPathSpec,
    SpecialRelations.exactCry.iff_spec, SpecialRelations.CrySpec,
    exactPada.iff_spec, padaSpec,
    SpecialRelations.exactTake.iff_spec, SpecialRelations.TakeSpec,
    exactPractice.iff_spec, practiceSpec,
    SpecialRelations.Aligned, aligned, SpecialRelations.Tainted, censured, fusion,
    motion, obj, instr, Taddhita.Default, Material, Means, Carati, Permit, PermitTwo,
    addition, and_assoc]
  case pair => cases h : x.p.form <;> simp [h,and_assoc]
  case give => by_cases h : x.p.stem = "vfdDi" <;> simp [h,and_assoc]
  case loan => by_cases h : x.p.stem = "kusIda" <;> simp [h,and_assoc]
  case guard => simp [or_comm]
  all_goals simp [and_assoc,and_comm,and_left_comm]

/-- At most three candidates per site and exactly one inherited suffix.
Each check traverses only finite lists or the supplied stem. -/
def initial (x : Input) (s : Site) (d : Suffix) :=
  ((offer x.p d s).list x.p).filter (test x s)

theorem initial_iff (x : Input) (s : Site) (a : Proposal) :
    a ∈ initial x s (.marked .Wak) ↔ Grounds x s ∧
      (offer x.p (.marked .Wak) s).Allows x.p a := by
  rw [initial, List.mem_filter, Offer.exact, test_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.2,h⟩⟩

abbrev Middle := Site × Query

def generate (x : Input) : List (Suffix × Middle) :=
  if caseRun x then
    sites.flatMap fun s => (inherited s).flatMap fun d =>
      (initial x s d).map fun a => (d,s,⟨x.p,a⟩)
  else []

def Begin (x : Input) (d : Suffix) (m : Middle) :=
  Available x ∧ d = .marked .Wak ∧ m.2.phrase = x.p ∧ Grounds x m.1 ∧
    (offer x.p d m.1).Allows x.p m.2.answer

theorem generate_iff (x : Input) (d : Suffix) (m : Middle) :
    (d,m) ∈ generate x ↔ Begin x d m := by
  rcases m with ⟨s,p,a⟩
  unfold generate
  split
  · rename_i e
    have h := (case_iff x).mp e
    simp [List.mem_flatMap, allSites, heading_iff, initial_iff, Begin, h,
      Query.mk.injEq, eq_comm, and_assoc]
    constructor
    · rintro ⟨_,g,_,k,rfl,rfl,rfl,rfl⟩
      exact ⟨rfl,rfl,g,k⟩
    · rintro ⟨rfl,rfl,g,k⟩
      exact ⟨s,g,a,k,rfl,rfl,rfl,rfl⟩
  · rename_i e
    have h := mt (case_iff x).mpr e
    simp [Begin,h]

def introduce : Pass Input Suffix Middle where
  accepts x := Available x ∧ ∃ s, Grounds x s
  allows := Begin
  run := generate
  checked := generate_iff
  progress := by
    intro x
    constructor
    · rintro ⟨h,s,g⟩
      obtain ⟨a,t⟩ := (offer x.p (.marked .Wak) s).progress x.p
      exact ⟨.marked .Wak,(s,⟨x.p,a⟩),h,rfl,rfl,g,t⟩
    · rintro ⟨_,m,h,_,_,g,_⟩
      exact ⟨h,m.1,g⟩

/-- A luk candidate is constructed from the very same occurrence, base
and marked suffix. It must satisfy the certified erasure test. -/
def erased (p : Phrase) : Proposal := .erase p.occurrence p.stem (.marked .Wak)

def change (m : Middle) : Bool × Proposal :=
  if m.1 == .mixture && saltRun ⟨m.2, erased m.2.phrase⟩ then
    (true,erased m.2.phrase)
  else (false,m.2.answer)

def Salt (m : Middle) :=
  m.1 = .mixture ∧ fusion m.2.phrase ∧ m.2.phrase.stem = "lavaRa" ∧
    m.2.answer = add m.2.phrase (.marked .Wak)

def Effect (m : Middle) (lost : Bool) (out : Proposal) :=
  (Salt m ∧ lost = true ∧ out = erased m.2.phrase) ∨
  (¬ Salt m ∧ lost = false ∧ out = m.2.answer)

theorem change_iff (m : Middle) (lost : Bool) (out : Proposal) :
    (lost,out) = change m ↔ Effect m lost out := by
  have step : (m.1 == .mixture && saltRun ⟨m.2,erased m.2.phrase⟩) = true ↔ Salt m := by
    simp [exactSalt.iff_spec, saltSpec, Salt, fusion, instr, Material, Means,
      erased, addition, add]
  by_cases h : Salt m <;> simp [change,step,Effect,h]

def finish : Pass Middle Bool Proposal where
  accepts _ := True
  allows := Effect
  run m := [change m]
  checked m lost out := by rw [List.mem_singleton, change_iff]
  progress := by
    intro m
    exact iff_of_true trivial ⟨(change m).1,(change m).2,(change_iff _ _ _).mp rfl⟩

theorem feeds : introduce.Feeds finish := fun _ _ _ _ => trivial

def derive := introduce.chain finish feeds

/-- Characterize the entire trace, including a forged intermediate phrase
or inherited suffix. The last bit records an actual luk operation. -/
-- connects: Panini.Certified.SpecialRelations | Panini.Certified.Taddhita | complete | The numbered argument, fresh heading, exceptions, supplied meaning and actual introduction jointly determine the surviving operation and its history.
theorem complete (x : Input) (d : Suffix) (s : Site) (p : Phrase)
    (a : Proposal) (lost : Bool) (out : Proposal) :
    ((d,(s,⟨p,a⟩),lost),out) ∈ derive.run x ↔
      Available x ∧ d = .marked .Wak ∧ p = x.p ∧ Grounds x s ∧
      (offer x.p d s).Allows x.p a ∧ Effect (s,⟨p,a⟩) lost out := by
  rw [derive.checked]
  change (Begin x d (s,⟨p,a⟩) ∧ Effect (s,⟨p,a⟩) lost out) ↔ _
  simp only [Begin, and_assoc]

-- connects: Panini.Whole.Arguments | Panini.Certified.Taddhita | productive | At least one full path exists exactly for a supported case or bare lyap with a qualifying activity.
theorem productive (x : Input) :
    derive.run x ≠ [] ↔ Available x ∧ ∃ s, Grounds x s :=
  (derive.productive x).symm

theorem outputs_iff (x : Input) (out : Proposal) :
    out ∈ derive.outputs x ↔ Available x ∧
      ∃ s a lost, Grounds x s ∧ (offer x.p (.marked .Wak) s).Allows x.p a ∧
        Effect (s,⟨x.p,a⟩) lost out := by
  simp only [Pass.outputs, List.mem_map, Prod.exists, Prod.forall]
  constructor
  · rintro ⟨d,s,⟨p,a⟩,b,_,h,rfl⟩
    obtain ⟨v,rfl,rfl,g,k,t⟩ := (complete _ _ _ _ _ _ _).mp h
    exact ⟨v,s,a,b,g,k,t⟩
  · rintro ⟨v,s,a,b,g,k,t⟩
    exact ⟨.marked .Wak,s,⟨x.p,a⟩,b,out,
      (complete _ _ _ _ _ _ _).mpr ⟨v,rfl,rfl,g,k,t⟩,rfl⟩

/-- In particular, no lexical offer is itself an erasure. -/
theorem no_direct_luk (p : Phrase) (s : Site) (i : Nat) (b : String) (d : Suffix) :
    ¬ (offer p (.marked .Wak) s).Allows p (.erase i b d) := by
  cases s <;> simp [offer, Offer.Allows, add]
  split <;> simp

/-- All and only the erased outputs, recovering the exact site and affix
even after it has disappeared. There is still a separate paraphrase. -/
theorem salt_iff (x : Input) (i : Nat) (b : String) (d : Suffix) :
    Proposal.erase i b d ∈ derive.outputs x ↔
      Available x ∧ fusion x.p ∧ x.p.stem = "lavaRa" ∧ i = x.p.occurrence ∧
        b = x.p.stem ∧ d = .marked .Wak := by
  rw [outputs_iff]
  constructor
  · rintro ⟨v,s,a,_,_,k,⟨h,_,e⟩ | ⟨_,_,e⟩⟩
    · obtain ⟨_,f,l,_⟩ := h
      have w := Proposal.erase.inj e
      exact ⟨v,f,l,w⟩
    · change Proposal.erase i b d = a at e
      subst a
      exact (no_direct_luk _ _ _ _ _ k).elim
  · rintro ⟨v,f,h,rfl,rfl,rfl⟩
    refine ⟨v,.mixture,add x.p (.marked .Wak),true,?_,.inr rfl,
      .inl ⟨⟨rfl,f,h,rfl⟩,rfl,rfl⟩⟩
    simp [Grounds,f,h]

theorem unedited (x : Input) (out : Proposal) (u : x.p.relation ≠ .fused) :
    out ∈ derive.outputs x ↔ Available x ∧
      ∃ s, Grounds x s ∧ (offer x.p (.marked .Wak) s).Allows x.p out := by
  have never (s : Site) (a : Proposal) : ¬ Salt (s,⟨x.p,a⟩) :=
    fun h => u h.2.1.1.2
  rw [outputs_iff]
  constructor
  · rintro ⟨v,s,a,_,g,k,⟨h,_⟩ | ⟨_,_,e⟩⟩
    · exact (never s a h).elim
    · exact ⟨v,s,g,e.symm ▸ k⟩
  · rintro ⟨v,s,g,k⟩
    exact ⟨v,s,out,false,g,k,.inr ⟨never _ _,rfl,rfl⟩⟩

/-- Eliminate rule identifiers entirely on livelihood requests. The
default cannot leak onto commerce or arms, and the arms alternative
includes ṭhan even though āyudha is outside the commercial list. -/
def Livelihood (p : Phrase) (out : Proposal) :=
  Support p .instr .means ∧
  ((p.stem ∈ vetanaKeys ∧ (out = .paraphrase p.analysis ∨ out = add p (.marked .Wak))) ∨
   ((p.stem = "vasna" ∨ p.stem = "krayavikraya" ∨ p.stem = "kraya" ∨ p.stem = "vikraya") ∧
      (out = .paraphrase p.analysis ∨ out = add p (.marked .Wan))) ∨
   (p.stem = "AyuDa" ∧ (out = .paraphrase p.analysis ∨ out = add p (.marked .Ca) ∨
      out = add p (.marked .Wan))))

-- connects: Panini.Whole.Arguments | Panini.Certified.Taddhita | livelihood_iff | Eliminate the case and rule search to recover precisely the unexpressed instrumental livelihood alternatives.
theorem livelihood_iff (x : Input) (out : Proposal) (u : x.p.relation = .earnLiving) :
    out ∈ derive.outputs x ↔
      CaseAssignment.Unexpressed (argument x .instrument) ∧ Livelihood x.p out := by
  have only (s : Site) (g : Grounds x s) :
      s = .wage ∨ s = .trade ∨ s = .arms := by
    cases s <;> simp [Grounds,motion,fusion,instr,obj,censured,u] at g <;> simp
  have av (h : Support x.p .instr .means) :
      Available x ↔ CaseAssignment.Unexpressed (argument x .instrument) := by
    simp [Available,slot,row,h.2.2.1,h.2.2.2,Arguments.row]
  rw [unedited x out (by simp [u])]
  constructor
  · rintro ⟨v,s,g,k⟩
    rcases only s g with rfl | rfl | rfl
    · exact ⟨(av g.1.1).mp v,g.1.1,.inl ⟨g.2,k⟩⟩
    · exact ⟨(av g.1.1).mp v,g.1.1,.inr (.inl ⟨g.2,k⟩)⟩
    · exact ⟨(av g.1.1).mp v,g.1.1,.inr (.inr ⟨g.2,k⟩)⟩
  · rintro ⟨h,f,⟨w,k⟩ | ⟨w,k⟩ | ⟨w,k⟩⟩
    · exact ⟨(av f).mpr h,.wage,⟨⟨f,u⟩,w⟩,k⟩
    · exact ⟨(av f).mpr h,.trade,⟨⟨f,u⟩,w⟩,k⟩
    · exact ⟨(av f).mpr h,.arms,⟨⟨f,u⟩,w⟩,k⟩

/-- Termination is structural. This additionally bounds the number of
introductions sent to the single-result edit, regardless of input size. -/
theorem bound (x : Input) : (generate x).length ≤ 117 := by
  let dispatch := fun s => (inherited s).flatMap fun d =>
    (initial x s d).map fun a => (d,s,Query.mk x.p a)
  have each (s : Site) : (dispatch s).length ≤ 3 := by
    have fresh : inherited s = [.marked .Wak] := by cases s <;> rfl
    simp only [dispatch,fresh,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by
      cases offer x.p (.marked .Wak) s <;> simp [Offer.list])
  have aux (ss : List Site) : (ss.flatMap dispatch).length ≤ 3 * ss.length := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have h := each s
      omega
  unfold generate
  split
  · exact aux sites
  · simp

private def business (w : String) : Input :=
  {p := {stem := w, relation := .earnLiving}}
private def advance (w : String) (t : Transaction) : Input :=
  {p := {stem := w,relation := .other,source := .acc,role := .object},
   detail := .give t true}
private def blendWith (w : String) (r : Reading) : Input :=
  {p := {stem := w,relation := .fused,sense := r}}
private def free := Proposal.paraphrase [1,2]

set_option maxHeartbeats 1000000 in
theorem work_controls :
    derive.outputs (business "kraya") = [free,.attach 1 "kraya" (.marked .Wan)] ∧
    derive.outputs (business "AyuDa") =
      [free,.attach 1 "AyuDa" (.marked .Ca),.attach 1 "AyuDa" (.marked .Wan)] ∧
    derive.outputs (business "pAda") = [free,.attach 1 "pAda" (.marked .Wak)] ∧
    derive.outputs {p := {stem := "pAda",relation := .go}} =
      [free,.attach 1 "pad" (.marked .zWan)] ∧
    derive.outputs {business "kraya" with marks := [⟨⟨2,1,.instrument⟩,some .krt⟩]} = [] ∧
    derive.outputs {business "kraya" with marks := [⟨⟨2,7,.instrument⟩,some .krt⟩]} =
      [free,.attach 1 "kraya" (.marked .Wan)] ∧
    derive.outputs {p := {stem := "kraya",relation := .earnLiving,role := .agent}} = [] ∧
    derive.outputs {p := {stem := "kraya",relation := .earnLiving,edges := []}} = [] := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem contract_controls :
    derive.outputs (advance "vfdDi" (.advance 4 6)) =
      [free,.attach 1 "vfDuzi" (.marked .Wak)] ∧
    derive.outputs (advance "kusIda" (.advance 4 6)) =
      [free,.attach 1 "kusIda" (.marked .zWan)] ∧
    derive.outputs (advance "daSEkAdaSa" (.advance 10 11)) =
      [free,.attach 1 "daSEkAdaSa" (.other "zWac")] ∧
    derive.outputs (advance "daSEkAdaSa" (.advance 10 12)) = [] ∧
    derive.outputs (advance "kusIda" (.advance 8 8)) = [] ∧
    derive.outputs (advance "dviguRa" .repayment) = [] := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem processing_controls :
    derive.outputs (blendWith "lavaRa" .substance) =
      [free,.erase 1 "lavaRa" (.marked .Wak)] ∧
    derive.outputs (blendWith "lavaRa" .taste) = [] ∧
    derive.outputs (blendWith "mudga" .substance) =
      [free,.attach 1 "mudga" (.marked .aR)] ∧
    derive.outputs {p := {stem := "kftri",relation := .resultOf,form := .ktri}} =
      [.attach 1 "kftri" .map] ∧
    derive.outputs {p :=
      {stem := "apamitya",relation := .resultOf,source := .bare,form := .lyap}} =
      [free,.attach 1 "apamitya" .kak] ∧
    derive.outputs {p :=
      {stem := "pratIpa",relation := .vartate,source := .acc,
       role := .manner,form := .compound "prati" "Ipa"}} =
      [free,.attach 1 "pratIpa" (.marked .Wak)] ∧
    derive.outputs {p :=
      {stem := "pratIpa",relation := .vartate,source := .acc,
       role := .object,form := .compound "prati" "Ipa"}} = [] := by
  decide +kernel

end Panini.Whole.SpecialWork
