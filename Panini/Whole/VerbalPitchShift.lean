import Panini.Whole.EndingTone
import Panini.Certified.ClassMarkers
import Panini.Certified.PastStems
import Panini.Certified.Retention
import Panini.Certified.PitchConditions
import Panini.Certified.Nonfinite
import Panini.Derivation.NamulObjects

/-!
# Verbal accent alternatives before and after an earlier action

One analyzed finite verb, optionally preceded by a separate ṇamul
modifier with temporal agre, prathama or pūrva under 3.4.24. We follow
the participant comparison of Whole.FirstAction. The earlier action
and main action share an agent. We take the ṇamul branch alone, with
no yad, compound or recurrence. No claim about other choices at 24.

For the main verb use the general sic vs obligatory caṅ competition
of 3.1.43–44 and 48 in agent luṅ, and two laṭ environments, svapādi
and analogical agentive yak. The marked ending is checked against the
requested cell. The lexical analysis supplies the stem as it stands
at accent assignment, including iṭ and the selected vikaraṇa for the
aorist. In the yak analysis the boundary is *before* ya, and the
personal ending is supplied separately. Spellings use SLP1. These
are independent pitch positions before dependent svarita and sandhi.
No derivation of segmental allomorphs, iṭ entitlement, competing cli
substitutes beyond this pair, Vedic override, aṭ accent or other
changes in the vowel count. Use inputs within those limits.

The projected finite pada uses the context of Whole.TinSentence.
An earlier action contributes real preceding words. The resulting
lowering can identify different word-level contours. A retained
contour still determines the exact site uniquely.

Readings follow the notes in Certified.PastStems, ClassMarkers,
Nonfinite, PitchConditions, AccentBases and AccentRemainders,
in particular Kāśikā on 6.1.187–188, 194–195 and 218.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.24.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.28.htm
-/

namespace Panini.Whole.VerbalPitchShift

open Batch Certified AccentBases
open B132 (Pattern Tone acute nuclei lows)
open B183 (Contour nighata)

structure Verb where
  root : PastStems.Base
  body : String
  ending : String
  cell : AgreementEndings.Cell
  marked : String
  actor : Nat := 1
  time : Nat := 1
  gana : Nat := 0
  itAug : Bool := false
  elided : Bool := false
  hasYak : Bool := false
  citation : String := ""
  bearer : Nat := 1
  process : String := ""
  comparisons : List (String × ClassMarkers.Reading) := []

def key (v : Verb) :=
  match v.root with
  | .lex s | .nic s | .nin s | .other s => s

def assigned (v : Verb) :=
  AgreementEndings.test AgreementEndings.assign ⟨v.cell,v.marked⟩

def Marked (v : Verb) :=
  v.cell.mode ≠ .outside ∧ B018.tingNames.toList[v.cell.index]? = some v.marked

theorem assigned_iff (v : Verb) : assigned v = true ↔ Marked v :=
  AgreementEndings.exactTing.iff_spec _

def slot (v : Verb) : B063.Slot :=
  ⟨if v.cell.pada == .para then .parasmai else .atmane,
   match v.cell.person with | .prathama => .third | .madhyama => .second | .uttama => .first,
   match v.cell.number with | .sg => .sg | .du => .du | .pl => .pl⟩

def raw (v : Verb) := B061.basic v.cell.row v.cell.slot

def classification (v : Verb) : Absolutives.Designation :=
  {basis := .dhatoh, markers := (raw v).rightIt.toList, out := [.sarvadhatuka],
   personal := if assigned v then
     some (if v.cell.mode == .lung then .lung else .lat,slot v) else none}

def sarva (v : Verb) := Absolutives.assigns (classification v) .sarvadhatuka

/-- Only p and the class designation enter 1.2.4. The front field
uses t as a representative for an ordinary (non-augment) onset. -/
def request (v : Verb) : Retention.Request :=
  {left := [], suffix := .other, front := if v.itAug then .itAugment else .ordinary .t,
   result := .asNg, markers := if (raw v).pit then [.p] else [],
   classes := if sarva v then [.sarvadhatuka] else []}

def effective (v : Verb) : List Char := if Retention.fromClass (request v) then ['N'] else []

theorem sarva_of_marked (v : Verb) (a : Marked v) : sarva v = true := by
  apply (Absolutives.exactSarva.iff_spec _).mpr
  refine ⟨rfl,.inl ?_,rfl⟩
  simp [classification,(assigned_iff v).mpr a]

def Apit (v : Verb) := v.cell.pada = .atma ∨ v.cell.number ≠ .sg

theorem effective_iff (v : Verb) (a : Marked v) : 'N' ∈ effective v ↔ Apit v := by
  have p : (raw v).pit = false ↔ Apit v := by
    unfold raw Apit
    generalize v.cell = c
    rcases c with ⟨l,f,r,n⟩
    change (B061.basic (AgreementEndings.Cell.mk .lat f r n).row
      (AgreementEndings.Cell.mk .lat f r n).slot).pit = false ↔ f = .atma ∨ n ≠ .sg
    cases f <;> cases r <;> cases n <;> decide
  rw [← p]
  cases h : (raw v).pit <;>
    simp [effective,Retention.exactClass.iff_spec,Retention.classSpec,request,
      sarva_of_marked v a,h]

/-! ## Aorist formative choice -/

def past (v : Verb) : PastStems.Input :=
  {root := v.root, withIt := v.itAug, current := none,
   next := if v.cell.mode == .lung then
     .lung (if v.cell.pada == .para then .para else .middle)
       (match v.cell.person with | .prathama => .third | .madhyama => .second | .uttama => .first)
       (match v.cell.number with | .sg => .sg | .du => .du | .pl => .pl)
     else .other "outside"}

def installed (v : Verb) :=
  let q := PastStems.trial (past v) .cli
  {past v with current := if PastStems.run PastStems.cli q then some q.out.slot else none}

def formative (v : Verb) :=
  let x := installed v
  if PastStems.run PastStems.can (PastStems.trial x .can) then "caN"
  else if PastStems.run PastStems.sic (PastStems.trial x .sic) then "sic" else ""

def Special (v : Verb) :=
  PastStems.NiStem v.root ∨ v.root = .lex "śri" ∨ v.root = .lex "dru" ∨ v.root = .lex "sru"

theorem formed (v : Verb) :
    (formative v = "caN" ↔ v.cell.mode = .lung ∧ Special v) ∧
    (formative v = "sic" ↔ v.cell.mode = .lung ∧ ¬ Special v) := by
  have ok (x : PastStems.Input) (m : PastStems.Marker) :
      PastStems.Gives (PastStems.trial x m) m :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have lung : PastStems.Lung (past v) ↔ v.cell.mode = .lung := by
    by_cases m : v.cell.mode = .lung <;> simp [PastStems.Lung,past,m]
  have ins : (installed v).current = some .cli ↔ v.cell.mode = .lung := by
    have start : PastStems.run PastStems.cli (PastStems.trial (past v) .cli) = true ↔
        v.cell.mode = .lung := by
      rw [PastStems.exactCli.iff_spec,PastStems.Cli]
      exact (and_iff_left ⟨rfl,ok ..⟩).trans lung
    by_cases m : v.cell.mode = .lung <;> simp [installed,start,m] <;> rfl
  have place : PastStems.Replacing (installed v) ↔ v.cell.mode = .lung := by
    change (PastStems.Lung (past v) ∧ (installed v).current = some .cli) ↔ _
    rw [lung,ins,and_self]
  have ca : PastStems.run PastStems.can (PastStems.trial (installed v) .can) = true ↔
      v.cell.mode = .lung ∧ Special v := by
    rw [PastStems.exactCan.iff_spec,PastStems.Can,PastStems.AgentCli]
    exact and_congr ((and_iff_left (show PastStems.Agent (installed v) from .inl rfl)).trans place)
      (and_iff_left (ok ..))
  have si : PastStems.run PastStems.sic (PastStems.trial (installed v) .sic) = true ↔
      v.cell.mode = .lung := by
    rw [PastStems.exactSic.iff_spec,PastStems.Sic]
    exact (and_iff_left (ok ..)).trans place
  by_cases m : v.cell.mode = .lung <;> by_cases c : Special v <;>
    simp [formative,ca,si,m,c]

/-! ## Agentive yak

Transfer requires the bearer, agent, process and lexical entry to agree
in the two analyses. Test the veto on that very transferred proposal.
-/

def host (v : Verb) : ClassMarkers.Host := {root := key v}
def parallel (v : Verb) : ClassMarkers.Predication :=
  ⟨⟨v.actor,.agent,v.process,v.bearer⟩,assigned v,v.comparisons,[]⟩
def analog : ClassMarkers.Proposal := ⟨.analogy,.yak⟩
def site (v : Verb) : ClassMarkers.Site := ⟨parallel v,[analog]⟩

def allowedYak (v : Verb) :=
  ClassMarkers.proposed (host v) (site v) .yak &&
    !ClassMarkers.run ClassMarkers.suppress ⟨host v,site v,host v,analog⟩

def LikeObject (v : Verb) :=
  v.actor = v.bearer ∧ (key v,⟨v.actor,.object,v.process,v.bearer⟩) ∈ v.comparisons

def Barred (v : Verb) := key v = "duh.milk" ∨ key v = "snu.flow" ∨ key v = "nam.bend"

theorem yak_iff (v : Verb) (a : Marked v) :
    allowedYak v = true ↔ LikeObject v ∧ ¬ Barred v := by
  have t : ClassMarkers.proposed (host v) (site v) .yak = true ↔ LikeObject v := by
    rw [ClassMarkers.proposed_iff,ClassMarkers.Proposed]
    change (ClassMarkers.ObjectLike ⟨host v,parallel v,host v,⟨v.actor,.agent,.yak⟩⟩ ∧
      analog ∈ [analog]) ↔ _
    simp [ClassMarkers.ObjectLike,ClassMarkers.same,
      ClassMarkers.answer,ClassMarkers.TransferOf,host,parallel,LikeObject,
      (assigned_iff v).mpr a]
    exact (ClassMarkers.compare_iff (host v) (parallel v)).symm
  have b : ClassMarkers.run ClassMarkers.suppress ⟨host v,site v,host v,analog⟩ = true ↔
      Barred v ∧ LikeObject v := by
    rw [ClassMarkers.exactSuppress.iff_spec]
    change (_ ∧ Barred v ∧ _ ∧ _ ∧ ClassMarkers.Proposed (host v) (site v) .yak) ↔ _
    rw [← ClassMarkers.proposed_iff,t]
    simp [ClassMarkers.same,ClassMarkers.answer,analog]
  rw [allowedYak,Bool.and_eq_true,t,Bool.not_eq_true',← Bool.not_eq_true,b]
  exact and_congr_right fun l => not_congr (and_iff_left l)

/-! ## One candidate per vowel, in the correct domain -/

def tail (v : Verb) := if v.hasYak then "ya" ++ v.ending else v.ending
def width (v : Verb) := nuclei v.body + nuclei (tail v)

def form (v : Verb) : Form :=
  {base := v.body, ending := tail v, key := key v, gana := v.gana,
   markers := effective v, fromL := assigned v, sarva := sarva v,
   elided := v.elided, itAug := v.itAug, citation := v.citation,
   suffix := if v.hasYak then .yak else .other,
   meaning := if allowedYak v then .agent else .other}

def intrinsic (v : Verb) (k : Nat) := acute k (width v - k - 1)

def candidate (v : Verb) (k : Nat) : Ask := ⟨form v,EndingTone.strike (form v) k⟩

theorem candidate_eq (v : Verb) (k : Nat) (h : k < width v) :
    (candidate v k).out = intrinsic v k := by
  exact (EndingTone.strike_unique
    (show Peak ⟨form v,intrinsic v k⟩ k from ⟨h,rfl⟩)).symm

theorem peak_iff (v : Verb) (k j : Nat) (h : k < width v) :
    Peak (candidate v k) j ↔ k = j := by
  change (j < width v ∧ (candidate v k).out = acute j (width v - j - 1)) ↔ _
  rw [candidate_eq v k h]
  constructor
  · rintro ⟨_,e⟩
    exact Classical.byContradiction fun ne => B132.different_sites ne e
  · rintro rfl
    exact ⟨h,rfl⟩

def pastAccent (v : Verb) (q : Ask) :=
  !v.hasYak && (PitchConditions.aorist ⟨q,formative v⟩ ||
    AccentRemainders.alternating ⟨q,formative v⟩)

def PastSite (v : Verb) (k : Nat) :=
  v.hasYak = false ∧ v.cell.mode = .lung ∧ v.elided = false ∧
  ((¬ Special v ∧ (k = 0 ∨ (v.itAug = true ∧ k = nuclei v.body - 1) ∨
       (v.itAug = false ∧ k = nuclei v.body))) ∨
   (Special v ∧ 3 ≤ nuclei v.body ∧ (k = nuclei v.body - 2 ∨ k = nuclei v.body - 1)))

theorem past_iff (v : Verb) (k : Nat) (h : k < width v) (w : 0 < nuclei v.body) :
    pastAccent v (candidate v k) = true ↔ PastSite v k := by
  simp only [pastAccent,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,
    PitchConditions.exactSic.iff_spec,AccentRemainders.exactCang.iff_spec,
    PitchConditions.AoristPitch,AccentRemainders.Alternating,Initial,peak_iff v k _ h,
    (formed v).1,(formed v).2,show (candidate v k).f = form v from rfl]
  by_cases b : Special v <;> simp [b,form,w,PastSite,and_assoc]

def presentAccent (v : Verb) (q : Ask) :=
  v.cell.mode == .lat &&
    ((!v.hasYak && PitchConditions.sleep q) ||
    (!v.elided && v.cell.pada == .atma && agentYak q))

def SleepRoot (v : Verb) :=
  (v.gana = 2 ∧ (key v = "svap" ∨ key v = "Svas" ∨ key v = "an")) ∨
    (v.gana = 7 ∧ key v = "hiMs")

def PresentSite (v : Verb) (k : Nat) :=
  v.cell.mode = .lat ∧
    ((v.hasYak = false ∧ SleepRoot v ∧ Apit v ∧ v.itAug = false ∧
        ∃ c rest, v.ending.toList = c :: rest ∧ c ∈ "aAiIuUfFxXeEoO".toList) ∨
     (v.hasYak = true ∧ v.elided = false ∧ v.cell.pada = .atma ∧
       LikeObject v ∧ ¬ Barred v ∧ VowelFinal v.citation)) ∧
    (k = 0 ∨ k = nuclei v.body)

theorem present_iff (v : Verb) (k : Nat) (h : k < width v) (a : Marked v) :
    presentAccent v (candidate v k) = true ↔ PresentSite v k := by
  have y : (form v).meaning = .agent ↔ LikeObject v ∧ ¬ Barred v := by
    simp [form,yak_iff v a]
  have g : (form v).markers = effective v := rfl
  simp only [presentAccent,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,beq_iff_eq,
    PitchConditions.exactSleep.iff_spec,exactYak.iff_spec,PitchConditions.Sleep,
    AgentYak,Initial,peak_iff v k _ h,show (candidate v k).f = form v from rfl,
    y,g,effective_iff v a]
  cases e : v.hasYak <;> simp [form,tail,e,(assigned_iff v).mpr a,sarva_of_marked v a,
    PresentSite,SleepRoot,and_assoc]

def positions (v : Verb) :=
  if assigned v && decide (0 < (seats v.body).length) then
    (List.range (word (form v)).length).filter fun k =>
      let q := candidate v k
      pastAccent v q || presentAccent v q
  else []

def Site (v : Verb) (k : Nat) :=
  Marked v ∧ 0 < nuclei v.body ∧ k < width v ∧ (PastSite v k ∨ PresentSite v k)

-- connects: Panini.Certified.PastStems | Panini.Certified.AccentRemainders | positions_iff | The special replacement of cli changes which vowels are counted back from the formative boundary.
-- connects: Panini.Certified.Retention | Panini.Certified.PitchConditions | positions_iff | The selected personal ending determines effective ṅit and eligibility for the svapādi alternation.
-- connects: Panini.Certified.ClassMarkers | Panini.Certified.AccentBases | positions_iff | Transfer of yak and its lexical prohibition control the agentive alternatives on the root and ya.
theorem positions_iff (v : Verb) (k : Nat) : k ∈ positions v ↔ Site v k := by
  simp only [positions,List.mem_ite_nil_right,Bool.and_eq_true,assigned_iff,decide_eq_true_eq,
    lengthSeats,List.mem_filter,List.mem_range,size_iff,show size (form v) = width v from rfl,
    Bool.or_eq_true,Site,and_assoc]
  exact and_congr_right fun a => and_congr_right fun w => and_congr_right fun h =>
    or_congr (past_iff v k h w) (present_iff v k h a)

/-- In either agentive yak alternative the entire personal ending
agrees with the prior lowering under 186. Test the actual suffix of
the selected contour against *any* initial tones on that ending. -/
theorem yak_lowers (v : Verb) (k : Nat) (y : v.hasYak = true) (h : k ∈ positions v)
    (old : Pattern) :
    lowerEnding ⟨{body := "ya"},{sound := v.ending,fromL := assigned v,sarva := sarva v},
      old,(candidate v k).out.drop (nuclei v.body + 1)⟩ = true ↔
      old.length = nuclei v.ending := by
  obtain ⟨a,w,b,s⟩ := (positions_iff v k).mp h
  have atSite : k = 0 ∨ k = nuclei v.body := by
    rcases s with t | t
    · exact (Bool.noConfusion (t.1.symm.trans y))
    · exact t.2.2
  have sizeY : width v = nuclei v.body + (nuclei v.ending + 1) := by
    simp [width,tail,y,nuclei,List.filter_append]
    rfl
  have eq : (candidate v k).out.drop (nuclei v.body + 1) = lows (nuclei v.ending) := by
    rw [candidate_eq v k b,intrinsic,sizeY]
    rcases atSite with rfl | rfl
    · simp [acute,lows]
      congr 1
      omega
    · have len : (lows (nuclei v.body) ++ [Tone.udatta]).length = nuclei v.body + 1 :=
        by simp [lows]
      rw [show nuclei v.body + (nuclei v.ending + 1) - nuclei v.body - 1 =
            nuclei v.ending by omega,acute,← List.singleton_append,← List.append_assoc,
        ← len,List.drop_left]
  have trg : Triggers {body := "ya"} := (triggers_iff _).mp rfl
  rw [eq,exactLower.iff_spec]
  simp [LowerEnding,trg,(assigned_iff v).mpr a,sarva_of_marked v a,lows,
    List.mem_replicate]
  exact fun e => e.symm

/-! ## The earlier action

Inspect the same principal actor and time used on the finite side.
The pronunciation vowel of ṇamul is omitted, leaving am after the
two markers have been identified. The noninitial option must be
supported at the *pre-affix* vowel by the inherited l marker.
-/

structure Earlier where
  root : Nonfinite.Root
  base : String
  actor : Nat
  time : Nat
  companion : String
  sense : Nonfinite.Scope
  recurrent : Bool := false

def order (v : Verb) (e : Earlier) : Nonfinite.Sequence :=
  let a : Nonfinite.Input := {root := e.root,out := .defer}
  {i := {a with out := .build (Nonfinite.attach a .namul)}, agent := e.actor,
   mainAgent := v.actor, time := e.time, mainTime := v.time,
   upapadas := [(e.companion,e.sense)], recurrent := e.recurrent}

def EarlierAction (v : Verb) (e : Earlier) :=
  e.actor = v.actor ∧ e.time < v.time ∧ e.recurrent = false ∧
    (e.companion = "agre" ∨ e.companion = "prathama" ∨ e.companion = "pūrva") ∧
    e.sense = .participantOrder

theorem order_iff (v : Verb) (e : Earlier) :
    Nonfinite.first (order v e) = true ↔ EarlierAction v e := by
  rw [Nonfinite.exactFirst.iff_spec]
  cases s : e.sense <;>
    simp [order,Nonfinite.FirstSpec,Nonfinite.Prior,Nonfinite.Takes,Nonfinite.Form,
      Nonfinite.attach,EarlierAction,s,and_assoc]
  simp [eq_comm (b := e.companion)]

def material := String.mk Derivation.NamulObjects.residue

def modifier (e : Earlier) : Form :=
  let marks := Derivation.NamulObjects.markers.filterMap fun
    | .c .l => some 'l'
    | .c (.stop .retroflex .nasal) => some 'R'
    | _ => none
  {base := e.base, ending := material, suffix := .namul, markers := marks}

def firstPitch (e : Earlier) := acute 0 (nuclei e.base)
def lastPitch (e : Earlier) := acute (nuclei e.base - 1) 1

def localChoices (e : Earlier) :=
  let f := modifier e
  let left := EndingTone.strike f 0
  let right := EndingTone.pre f
  (if namul ⟨f,left⟩ then [left] else []) ++
    (if litAccent ⟨f,right⟩ && right != left then [right] else [])

theorem local_iff (e : Earlier) (w : 0 < nuclei e.base) (p : Pattern) :
    p ∈ localChoices e ↔ p = firstPitch e ∨ p = lastPitch e := by
  let f := modifier e
  have s : size f = nuclei e.base + 1 := by
    change nuclei e.base + nuclei (String.mk Derivation.NamulObjects.residue) = _
    rw [Derivation.NamulObjects.affix.2.2]
    rfl
  have left : Initial ⟨f,firstPitch e⟩ := by
    change 0 < size f ∧ firstPitch e = acute 0 (size f - 0 - 1)
    rw [s]
    exact ⟨by omega,rfl⟩
  have right : BeforeSuffix ⟨f,lastPitch e⟩ := by
    change nuclei e.base ≠ 0 ∧ nuclei e.base - 1 < size f ∧
      lastPitch e = acute (nuclei e.base - 1) (size f - (nuclei e.base - 1) - 1)
    rw [s]
    exact ⟨by omega,by omega,by unfold lastPitch; congr 1; omega⟩
  have a : namul ⟨f,firstPitch e⟩ = true :=
    (exactNamul.iff_spec _).mpr ⟨rfl,rfl,.inl left⟩
  have l : 'l' ∈ f.markers := by
    simp [f,modifier,Derivation.NamulObjects.affix.1]
  have b : litAccent ⟨f,lastPitch e⟩ = true :=
    (exactLit.iff_spec _).mpr ⟨l,rfl,right⟩
  have v : EndingTone.strike f 0 = firstPitch e := (EndingTone.strike_unique left).symm
  have u : EndingTone.pre f = lastPitch e := (EndingTone.strike_unique right.2).symm
  unfold localChoices
  change p ∈ ((if namul ⟨f,EndingTone.strike f 0⟩ then [EndingTone.strike f 0] else []) ++
    (if litAccent ⟨f,EndingTone.pre f⟩ && EndingTone.pre f != EndingTone.strike f 0
      then [EndingTone.pre f] else [])) ↔ _
  by_cases z : lastPitch e = firstPitch e
  · rw [u,v,a,b,z]
    simp
  · simp [u,v,a,b,z]

def fronts (v : Verb) : Option Earlier → List (Option Pattern)
  | none => [none]
  | some e =>
    if Nonfinite.first (order v e) && decide (0 < (seats e.base).length) then
      (localChoices e).map some
    else []

def Front (v : Verb) : Option Earlier → Option Pattern → Prop
  | none, p => p = none
  | some e, p => EarlierAction v e ∧ 0 < nuclei e.base ∧
      (p = some (firstPitch e) ∨ p = some (lastPitch e))

-- connects: Panini.Certified.Nonfinite | Panini.Certified.AccentBases | fronts_iff | The same-agent earlier action licenses ṇamul whose exposed l contributes the second accent site.
theorem fronts_iff (v : Verb) (m : Option Earlier) (p : Option Pattern) :
    p ∈ fronts v m ↔ Front v m p := by
  cases m with
  | none => simp [fronts,Front]
  | some e =>
    simp only [fronts,List.mem_ite_nil_right,Bool.and_eq_true,order_iff,decide_eq_true_eq,
      lengthSeats,List.mem_map,Front,← and_assoc]
    apply and_congr_right
    intro h
    simp [local_iff e h.2,or_and_right,exists_or,eq_comm]

/-! ## Finite accent in context

Keep the exact choice of independent seat in the trace, even if the
surface word is entirely low. A successful earlier action introduces
the modifier and the adverb before the finite word, nearest first in
the left context. The adverb is contextual and has no returned tier.
-/

structure Input where
  verb : Verb
  earlier : Option Earlier := none
  context : Tin.Context := {}

def iast (s : String) := (Grammar.Phonemes.slpToIAST? s).getD s

def preceding (e : Earlier) : List Calls.Prior :=
  [{description := ⟨{key := iast (e.base ++ material)},e.actor,[]⟩},
   {description := ⟨{key := e.companion},e.actor,[]⟩}]

def context (x : Input) : Tin.Context :=
  {x.context with prior := (x.earlier.toList.flatMap preceding) ++ x.context.prior}

def finiteWord (v : Verb) : SentenceAccent.Word :=
  {key := iast (v.body ++ tail v), kind := .tin, expressed := [.agent v.actor],
   number := match v.cell.number with | .sg => .singular | .du => .dual | .pl => .plural,
   person := match v.cell.person with
     | .prathama => .third | .madhyama => .addressee | .uttama => .speaker}

def target (x : Input) (p : Pattern) : Tin.Input :=
  ⟨finiteWord x.verb,p.map EndingTone.tone,context x⟩

def frame (x : Input) := Tin.actual (target x [])
def pronounced (v : Verb) (k : Nat) := (intrinsic v k).map EndingTone.tone
def flat (v : Verb) : Contour := List.replicate (width v) .anudatta

/-- The protections in this sentence model inspect the syntactic
frame. Their witnesses can be tested on one fixed reference contour.
Prove that this test also governs each actual word-level alternative. -/
def Treatment (x : Input) (b : Bool) :=
  Tin.Allowed x.context.analysis (frame x) (flat x.verb) b

theorem stable (x : Input) (p : Contour) (b : Bool) :
    Tin.Allowed x.context.analysis (frame x) p b ↔ Treatment x b := by
  unfold Treatment Tin.Allowed
  simp only [← Tin.admits,← Tin.requires]

theorem target_iff (x : Input) (k : Nat) (h : k < width x.verb) (b : Bool) (u : Contour) :
    (b,u) ∈ Tin.generate (target x (candidate x.verb k).out) ↔
      Treatment x b ∧ u = (if b then pronounced x.verb k else flat x.verb) := by
  rw [candidate_eq _ _ h,Tin.certified]
  let t := target x (intrinsic x.verb k)
  have a : Tin.Valid t := ⟨rfl,rfl⟩
  change Tin.Derives t b u ↔ _
  rw [Tin.Derives,Tin.visibility a,and_iff_right a]
  have length : t.contour.length = width x.verb := by
    change ((acute k (width x.verb - k - 1)).map _).length = _
    rw [List.length_map,(B132.one_peak ..).1]
    omega
  change (u = Tin.pitch t.contour b ∧ Tin.Allowed x.context.analysis (frame x) t.contour b) ↔ _
  rw [stable,and_comm]
  cases b <;> simp only [Tin.pitch,nighata,length] <;> rfl

abbrev Trace := Option Pattern × Nat × Bool × Contour

def run (x : Input) : List Trace :=
  (fronts x.verb x.earlier).flatMap fun m =>
    (positions x.verb).flatMap fun k =>
      (Tin.generate (target x (candidate x.verb k).out)).map fun t => (m,k,t)

def Reading (x : Input) (m : Option Pattern) (k : Nat) (b : Bool) (u : Contour) :=
  Front x.verb x.earlier m ∧ Site x.verb k ∧ Treatment x b ∧
    u = (if b then pronounced x.verb k else flat x.verb)

-- connects: Panini.Certified.AccentBases | Panini.Whole.TinSentence | run_iff | The licensed earlier action supplies an effective predecessor and both initial and inherited readings pass through the same finite accent resolution.
-- connects: Panini.Certified.PitchConditions | Panini.Certified.AccentRemainders | run_iff | Derive the eligible sites for the same analyzed finite affix and determine the resulting contour in context.
theorem run_iff (x : Input) (m : Option Pattern) (k : Nat) (b : Bool) (u : Contour) :
    (m,k,b,u) ∈ run x ↔ Reading x m k b u := by
  simp only [run,List.mem_flatMap,List.mem_map,fronts_iff,positions_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨_,f,_,s,_,a,rfl,rfl,rfl⟩
    exact ⟨f,s,(target_iff x _ s.2.2.1 b u).mp a⟩
  · rintro ⟨f,s,t⟩
    exact ⟨_,f,_,s,_,(target_iff x k s.2.2.1 b u).mpr t,rfl,rfl,rfl⟩

theorem progress (x : Input) (m : Option Pattern) (k : Nat) :
    (∃ b u, (m,k,b,u) ∈ run x) ↔ Front x.verb x.earlier m ∧ Site x.verb k := by
  constructor
  · rintro ⟨b,u,t⟩
    have h := (run_iff ..).mp t
    exact ⟨h.1,h.2.1⟩
  · rintro ⟨f,s⟩
    let t := target x (candidate x.verb k).out
    obtain ⟨b,u,h⟩ := (Tin.progress t).mp ⟨rfl,rfl⟩
    exact ⟨b,u,(run_iff ..).mpr
      ⟨f,s,(target_iff x k s.2.2.1 b u).mp ((Tin.certified ..).mpr h)⟩⟩

theorem recover (v : Verb) (k : Nat) : (pronounced v k).idxOf .udatta = k := by
  simp [pronounced,intrinsic,acute,lows,EndingTone.tone,List.idxOf_append,List.mem_replicate]

theorem audible (x : Input) (m : Option Pattern) (k : Nat) (b : Bool) (u : Contour)
    (h : (m,k,b,u) ∈ run x) : B183.Tone.udatta ∈ u ↔ b = true := by
  rw [((run_iff ..).mp h).2.2.2]
  cases b <;> simp [pronounced,intrinsic,acute,flat,List.mem_replicate,EndingTone.tone]

/-- Losing the main verb's accent collapses any two distinct choices
of independent site. This happens even when the modifier has several
readings of its own. Conversely, a retained peak distinguishes them. -/
theorem collapse {x : Input} {m : Option Pattern} {j k : Nat}
    {b c : Bool} {u v : Contour} (ne : j ≠ k)
    (h : (m,j,b,u) ∈ run x) (g : (m,k,c,v) ∈ run x) :
    u = v ↔ b = false ∧ c = false := by
  have a := ((run_iff ..).mp h).2.2.2
  have d := ((run_iff ..).mp g).2.2.2
  constructor
  · intro eq
    have same : b = true ↔ c = true := by
      rw [← audible _ _ _ _ _ h,← audible _ _ _ _ _ g,eq]
    cases b <;> cases c <;> simp at same ⊢
    have conflict : pronounced x.verb j = pronounced x.verb k := a.symm.trans (eq.trans d)
    apply ne
    simpa only [recover] using congrArg (fun p : Contour => p.idxOf .udatta) conflict
  · rintro ⟨rfl,rfl⟩
    exact a.trans d.symm

def outputs (x : Input) := (run x).map fun t => (t.1,t.2.2.2)

theorem surface_iff (x : Input) (m : Option Pattern) (u : Contour) :
    (m,u) ∈ outputs x ↔ Front x.verb x.earlier m ∧
      ((Treatment x true ∧ Site x.verb (u.idxOf .udatta) ∧
        u = pronounced x.verb (u.idxOf .udatta)) ∨
       (Treatment x false ∧ (∃ k, Site x.verb k) ∧ u = flat x.verb)) := by
  rw [outputs,List.mem_map]
  constructor
  · rintro ⟨⟨a,k,b,p⟩,t,e⟩
    change (a,p) = (m,u) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨f,s,h,o⟩ := (run_iff ..).mp t
    refine ⟨f,?_⟩
    cases b with
    | false => exact .inr ⟨h,⟨k,s⟩,o⟩
    | true =>
      change _ = pronounced x.verb k at o
      rw [o,recover]
      exact .inl ⟨h,s,rfl⟩
  · rintro ⟨f,⟨h,s,o⟩|⟨h,⟨k,s⟩,o⟩⟩
    · exact ⟨(m,_,true,u),(run_iff ..).mpr ⟨f,s,h,o⟩,rfl⟩
    · exact ⟨(m,k,false,u),(run_iff ..).mpr ⟨f,s,h,o⟩,rfl⟩

theorem after_action (x : Input) (e : Earlier) (s : x.earlier = some e)
    (o : x.context.opening = .internal) : SentenceAccent.Candidate (frame x) := by
  refine ⟨o,rfl,?_⟩
  change ∃ p ps, Calls.bare (context x).prior = p :: ps ∧ p.kind ≠ .tin
  unfold context
  rw [s]
  exact ⟨_,_,rfl,show SentenceAccent.Kind.other ≠ .tin from by decide⟩

/-- Once the earlier action supplies a predecessor, a surviving high
requires independent protection in the sentence. -/
theorem needs_protection (x : Input) (e : Earlier) (s : x.earlier = some e)
    (o : x.context.opening = .internal) (m : Option Pattern) (k : Nat)
    (f : Front x.verb x.earlier m) (a : Site x.verb k) :
    (m,k,true,pronounced x.verb k) ∈ run x ↔
      Tin.Protected x.context.analysis (frame x) (flat x.verb) := by
  simp [run_iff,Reading,f,a,Treatment,Tin.Allowed,after_action x e s o]

/-! ## Controls

Use the aorist windows lāv-iṣ-ṭām, kārṣ-ṭām and cīkara-tām from
the local 187 and 218 checks. The final -tām or -ṭām contributes
to the contour length but not the caṅ domain. No preceding aṭ.
The present examples use svapanti and the agentive lūyate reading.
The clause tests combine supplied analyses to check the interaction.
-/

def cut : Verb :=
  {root := .lex "lū", body := "lAviz", ending := "wAm", itAug := true,
   cell := ⟨.lung,.para,.prathama,.du⟩, marked := "tas"}

def make : Verb :=
  {cut with root := .lex "kṛñ", body := "kArz", itAug := false}

def causative : Verb :=
  {make with root := .nic "kṛñ", body := "cIkara", ending := "tAm"}

def sleep : Verb :=
  {root := .lex "svap", body := "svap", ending := "anti", gana := 2,
   cell := ⟨.lat,.para,.prathama,.pl⟩, marked := "jhi"}

def selfCut : Verb :=
  {root := .lex "lū", body := "lU", ending := "te", citation := "lU",
   cell := ⟨.lat,.atma,.prathama,.sg⟩, marked := "ta", hasYak := true,
   process := "cutting", comparisons := [("lū",⟨1,.object,"cutting",1⟩)]}

def modifierExample : Earlier :=
  ⟨.other 1,"lolUy",1,0,"agre",.participantOrder,false⟩

theorem aorists :
    positions cut = [0,1] ∧ positions make = [0,1] ∧
    positions causative = [1,2] ∧
    positions {cut with elided := true} = [] ∧
    positions {make with ending := "t"} = [0] ∧
    positions {causative with body := "daDa"} = [] ∧
    positions {causative with marked := "jhi"} = [] := by
  decide

theorem presents :
    positions sleep = [0,1] ∧
    positions {sleep with itAug := true} = [] ∧
    positions {sleep with gana := 3} = [] ∧
    positions selfCut = [0,1] ∧
    positions {selfCut with citation := "Bid"} = [] ∧
    positions {selfCut with bearer := 2} = [] ∧
    positions {selfCut with
      root := .lex "snu.flow", citation := "snu", body := "snu",
      comparisons := [("snu.flow",⟨1,.object,"cutting",1⟩)]} = [] := by
  decide

theorem earlier_controls :
    fronts sleep (some modifierExample) =
      [some [.udatta,.low,.low],some [.low,.udatta,.low]] ∧
    fronts sleep (some {modifierExample with base := "Boj"}) = [some [.udatta,.low]] ∧
    fronts sleep (some {modifierExample with actor := 2}) = [] ∧
    fronts sleep (some {modifierExample with time := 1}) = [] ∧
    fronts sleep (some {modifierExample with sense := .space}) = [] := by
  decide

theorem contextual :
    outputs {verb := sleep} =
      [(none,[.udatta,.anudatta,.anudatta]),(none,[.anudatta,.udatta,.anudatta])] ∧
    outputs {verb := sleep,context := EndingTone.afterYadi .direct} =
      [(none,[.udatta,.anudatta,.anudatta]),(none,[.anudatta,.udatta,.anudatta])] ∧
    run {verb := sleep,earlier := some modifierExample} =
      [(some [.udatta,.low,.low],0,false,[.anudatta,.anudatta,.anudatta]),
       (some [.udatta,.low,.low],1,false,[.anudatta,.anudatta,.anudatta]),
       (some [.low,.udatta,.low],0,false,[.anudatta,.anudatta,.anudatta]),
       (some [.low,.udatta,.low],1,false,[.anudatta,.anudatta,.anudatta])] := by
  exact ⟨rfl,rfl,rfl⟩

end Panini.Whole.VerbalPitchShift
