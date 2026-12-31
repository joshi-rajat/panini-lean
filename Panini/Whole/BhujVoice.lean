import Panini.Whole.BhujNasal
import Panini.Whole.Pass
import Panini.Certified.StemElisions

/-!
# The finite rudhādi bhuj in an agent construction

Scope: ordinary unprefixed laṭ, third singular, an independently supplied
analysis of the action as eating or protecting. No additional grants,
withdrawals, derivative, causative, Vedic alternatives, final pitch or
external sandhi. A report concerns a single event. Repetitions and other
events are harmless. A missing or contradictory reading is rejected.
The rejection of another root, use, time or agreement only means that
this construction does not cover it.

* Dhātupāṭha 7.17 and the following group note (udāttetaḥ)
  https://thevyasa.in/dhatupatha/
  Keep the same audible host as Bhuj.host .eat. Read the nasal a as
  udātta for this recital. Its low u belongs to the host and is no it.
* Kāśikā 1.3.66, 72, 77, 78, especially the exclusion of tudādi bhuj
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
* Laghu-Siddhānta-Kaumudī, rudhādi, odanaṃ bhuṅkte and mahīṃ bhunakti
  https://www.ashtadhyayi.com/laghukaumudi/18
* śnam placement and the interaction of apit and a-elision
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.78.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.4.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.111.htm
* Kāśikā 8.2.30, 36, 8.3.24, 8.4.55, 58 for consonant contacts
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
-/

namespace Panini.Whole.BhujVoice
open Batch Certified Grammar Derivation
open B018 (Pada)
open B008 (Phone oral)

def note : Phone := Bhuj.note
def entry : ItMarkers.Lexeme := Bhuj.entry .eat
def log := Markers.parse .root entry.citation
def heard := Markers.spell (Markers.audible log)

def inherent : ItMarkers.RootSelection :=
  ⟨log.map Markers.Event.piece, ⟨.finite ⟨.prathama,.singular⟩,.tang .ta⟩⟩

open ItMarkers in
def Recital :=
  nasalSpec {domain := .root, text := entry.citation, pos := 3, span := [note]} ∧
  deletionSpec ⟨(Bhuj.host .eat).map Block.sound ++ [.it note []], Markers.audible log⟩ ∧
  Markers.source log = entry.citation ∧ Markers.audible log = Bhuj.host .eat ∧
  heard = Bhuj.heard .eat ∧ ¬inherentSpec BhujVoice.inherent ∧
  log.any Markers.byBenefit = false

theorem recital : Recital := by
  refine ⟨(ItMarkers.exactNasal.iff_spec _).mp rfl,
    (ItMarkers.exactDeletion.iff_spec _).mp rfl,rfl,rfl,rfl,?_,rfl⟩
  rw [← ItMarkers.exactInherent.iff_spec]
  exact Bool.false_ne_true

inductive Report where
  | meal | protection
  | principal (result recipient : Nat)
  | cue (result recipient : Nat)
  deriving DecidableEq

def Report.fact : Report → ActiveChoice.Fact
  | .meal => .sense .other
  | .protection => .sense .protect
  | .principal i j => .principal i j
  | .cue i j => .cue i j

structure Input where
  rudhadi : List ItMarkers.Lexeme
  party : Personal.Party
  time : Tense.Calendar
  event : Nat
  reports : List (Nat × Report)
  stem : ActiveChoice.Stem := .plain .bhujRudh
  use : ActiveChoice.Use := .agent
  associate : Option B018.Associate := none

def request (x : Input) : ActiveChoice.Query :=
  {stem := x.stem, use := x.use, actor := x.party.id, event := x.event,
   facts := x.reports.map (fun r => (r.1,r.2.fact)),
   marks := if log.any Markers.byBenefit then [.svarita] else [],
   candidate := .ting (Agreement.make .atmane .prathama .eka).index}

def Eats (x : Input) := (x.event,Report.meal) ∈ x.reports
def Protects (x : Input) := (x.event,Report.protection) ∈ x.reports
def Known (x : Input) := x.stem = .plain .bhujRudh ∧ x.use = .agent
def Unambiguous (x : Input) :=
  (Eats x ∧ ¬Protects x) ∨ (Protects x ∧ ¬Eats x)

def Valid (x : Input) :=
  Known x ∧ entry ∈ x.rudhadi ∧ Unambiguous x ∧ Tense.Present x.time ∧
    Personal.controller x.party x.associate = some Eti.a

def admit (x : Input) :=
  decide (x.stem = .plain .bhujRudh ∧ x.use = .agent) &&
  Bhuj.listed x.rudhadi entry &&
  (decide ((x.event,Report.meal) ∈ x.reports) !=
    decide ((x.event,Report.protection) ∈ x.reports)) &&
  Tense.ongoing {time := x.time,result := .give .lat} &&
  decide (Personal.controller x.party x.associate = some Eti.a)

theorem admitted (x : Input) : admit x = true ↔ Valid x := by
  have diff (p q : Prop) [Decidable p] [Decidable q] :
      (decide p != decide q) = true ↔ (p ∧ ¬q) ∨ (q ∧ ¬p) := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]
  simp only [admit,Bool.and_eq_true,diff,decide_eq_true_eq,Bhuj.root,
    Tense.exactPresent.iff_spec,Valid,Known,Unambiguous,Eats,Protects]
  simp [Tense.OngoingLaw,and_assoc]

theorem protective (x : Input) :
    ActiveChoice.Has (request x) (.sense .protect) ↔ Protects x := by
  simp only [ActiveChoice.Has,request,List.mem_map,Protects]
  constructor
  · rintro ⟨⟨i,r⟩,m,h⟩
    cases r <;> simp [Report.fact] at h
    subst i
    exact m
  · exact fun m => ⟨_,m,rfl⟩

def special (x : Input) := ActiveChoice.middle ActiveChoice.useBhuj (request x)
def benefit (x : Input) := ActiveChoice.benefitMiddle ActiveChoice.marked (request x)
def spoken (x : Input) := ActiveChoice.both ActiveChoice.explicitWord (request x)

theorem grants (x : Input) (h : Known x) :
    (special x = true ↔ ¬Protects x) ∧ benefit x = false ∧ spoken x = false := by
  have m : ActiveChoice.Middle (request x) := ⟨h.2,.inl ⟨9,rfl,by decide⟩⟩
  have noMark : ¬ActiveChoice.MarkedBase (request x) := by
    change ¬(ActiveChoice.Marker.svarita ∈ [] ∨ ActiveChoice.Marker.nya ∈ [])
    simp
  have root : (request x).stem = .plain .bhujRudh := h.1
  rw [special,ActiveChoice.exactBhuj.iff_spec,ActiveChoice.NonProtective,protective,
    benefit,← Bool.not_eq_true,ActiveChoice.exactMarked.iff_spec,ActiveChoice.ForActor,
    spoken,← Bool.not_eq_true,ActiveChoice.exactWord.iff_spec,ActiveChoice.Explicit]
  simp [root,m,noMark,ActiveChoice.ApaVad,ActiveChoice.NicBase,ActiveChoice.Control,
    ActiveChoice.Bare]

/-- Only mandatory grounds enter the residue. The separate 77 test can
never grant either alternative for this recital, even with a matching cue. -/
def causes (x : Input) : List Nat :=
  (if ItMarkers.inherent inherent then [12] else []) ++
  (if special x then [66] else []) ++ (if benefit x then [72] else [])

def residue (x : Input) : RemainingVoices.Residual :=
  ⟨{occurrence := x.event,facts := [],
    grounds := (causes x).map fun i => ⟨x.event,i,.atmane,[]⟩},
   {member := .ting (Agreement.make .parasmai .prathama .eka).index}⟩

theorem residue_iff (x : Input) (h : Known x) :
    RemainingVoices.defaultRun (residue x) = true ↔ Protects x := by
  obtain ⟨a,b,_⟩ := grants x h
  have z : ItMarkers.inherent inherent = false := rfl
  have c : causes x = if special x then [66] else [] := by simp [causes,z,b]
  rw [RemainingVoices.exactResidual.iff_spec,RemainingVoices.defaultSpec]
  have p : RemainingVoices.acceptP (residue x).test :=
    ⟨rfl,rfl,.inl ⟨0,rfl,by decide⟩⟩
  rw [and_iff_left p]
  by_cases i : Protects x
  · have j : special x = false := Bool.eq_false_iff.mpr (fun e => a.mp e i)
    simp [RemainingVoices.valid,residue,c,j,i]
  · have j := a.mpr i
    simp [RemainingVoices.valid,residue,c,j,i]

def choose (x : Input) : Pada :=
  if RemainingVoices.defaultRun (residue x) then .parasmai else .atmane

def Reading (x : Input) : Pada → Prop
  | .parasmai => Protects x ∧ ¬Eats x
  | .atmane => Eats x ∧ ¬Protects x

theorem selection (x : Input) (h : Valid x) (p : Pada) :
    choose x = p ↔ Reading x p := by
  rw [choose]
  rcases h.2.2.1 with ⟨e,g⟩ | ⟨g,e⟩
  · rw [if_neg (mt (residue_iff x h.1).mp g)]
    cases p <;> simp [Reading,e,g]
  · rw [if_pos ((residue_iff x h.1).mpr g)]
    cases p <;> simp [Reading,e,g]

/-! ## Carry the actual ending across the class-sign step -/

def ending (p : Pada) := Markers.attach Eti.a log p
def citation (p : Pada) := Markers.spell (Markers.source (ending p).suffixLog)
def marks (p : Pada) := Markers.deleted (ending p).suffixLog

def following (p : Pada) : Retention.Request :=
  {left := [],suffix := .other,front := .ordinary .t,result := .asNg,
   classes := if Absolutives.assigns (Nitya.cover p) .sarvadhatuka
     then (Nitya.cover p).out else [],
   markers := if Eti.p ∈ marks p then [.p] else []}

def Ending (p : Pada) :=
  AgreementEndings.assignment ⟨Origin.cell Eti.a p, citation p⟩ ∧
  citation p = (Agreement.make p .prathama .eka).citation ∧
  (ending p).rootLog = log ∧
  Markers.source (ending p).suffixLog = Nitya.raw p ∧
  (ending p).text = (Personal.realize .lat Eti.a p).ending ∧
  Absolutives.SarvaSpec (Nitya.cover p) ∧
  (Retention.classSpec (following p) ↔ p = .atmane) ∧
  match p with
  | .parasmai => ItMarkers.finalSpec Eti.endingMark ∧ ItMarkers.deletionSpec Eti.endingLoss ∧
      (ending .parasmai).suffixLog = Eti.reading.suffixLog ∧ marks .parasmai = [Eti.p]
  | .atmane => Markers.audible (ending .atmane).suffixLog = Nitya.raw .atmane ∧
      marks .atmane = [] ∧
      AgreementEndings.middleSpec .ti ⟨Origin.cell Eti.a .atmane,(ending .atmane).text⟩

theorem ending_ok (p : Pada) : Ending p := by
  refine ⟨(AgreementEndings.exactTing.iff_spec _).mp ?_,?_,rfl,?_,
    (Markers.realized Eti.a p).1,(Absolutives.exactSarva.iff_spec _).mp ?_,?_,?_⟩
  · cases p <;> rfl
  · cases p <;> rfl
  · cases p <;> rfl
  · cases p <;> rfl
  · rw [← Retention.exactClass.iff_spec]
    cases p <;> decide
  · cases p
    · exact ⟨(ItMarkers.exactFinal.iff_spec _).mp rfl,
        (ItMarkers.exactDeletion.iff_spec _).mp rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,(AgreementEndings.exactTi.iff_spec _).mp rfl⟩

def dental : Phone := .c (.stop .dental .nasal)
def teaching : List Phone := [.c .sh,dental,oral .a,Bhuj.ma]
def signLog := Markers.parse (.affix false false) teaching
def signBody := (Markers.spell (Markers.audible signLog)).toList

def classInput (p : Pada) : PastStems.Input :=
  {root := .lex heard,form := .vocalized [.c "bh"] .u ["j"],gana := .rudh,
   current := none,next := .other (citation p),
   sarva := Absolutives.assigns (Nitya.cover p) .sarvadhatuka}

def placed (p : Pada) :=
  PastStems.shape (classInput p) [.c "bh",.v .u] [.c "j"] .snam

open ItMarkers in
def Sign (p : Pada) :=
  PastStems.Rudhadi ⟨classInput p, placed p⟩ ∧
  startSpec lashakuSpec {domain := .affix false false,text := teaching,pos := 0,span := [.c .sh]} ∧
  finalSpec {domain := .affix false false,text := teaching,pos := 3,span := [Bhuj.ma]} ∧
  deletionSpec ⟨[.it (.c .sh) [],.sound dental,.sound (oral .a),.it Bhuj.ma []],
    Markers.audible signLog⟩ ∧ Markers.source signLog = teaching ∧
  signBody = (B035.body .shnam).toList ∧
  B035.vikarana .rudhadi heard none .ordinary (.sarva .kartari) =
    [⟨"bhu".toList,.shnam,['j']⟩]

theorem sign_ok (p : Pada) : Sign p := by
  refine ⟨(PastStems.exactRudhadi.iff_spec _).mp ?_,
    (ItMarkers.exactLashaku.iff_spec _).mp rfl,(ItMarkers.exactFinal.iff_spec _).mp rfl,
    (ItMarkers.exactDeletion.iff_spec _).mp rfl,rfl,rfl,rfl⟩
  cases p <;> rfl

def trial (p : Pada) (l r z : List Char) : StemElisions.AInside :=
  ⟨l,.snam,signBody,r,
    {sounds := (ending p).text.toList,series := .sarva,
     marks := if Retention.fromClass (following p) then ['N'] else ['p']},z⟩

def reduceSign (p : Pada) (l r : List Char) :=
  let shortened := signBody.erase 'a'
  if StemElisions.aInside (trial p l r (l ++ shortened ++ r)) then shortened else signBody

def Infix (p : Pada) (u : List Char) :=
  (StemElisions.AInsideChange (trial p ['B','u'] ['j'] ['B','u','n','j']) ∧ u = ['n']) ∨
  ((∀ z, ¬StemElisions.AInsideChange (trial p ['B','u'] ['j'] z)) ∧ u = ['n','a'])

theorem infix_iff (p : Pada) (u : List Char) :
    Infix p u ↔ u = reduceSign p ['B','u'] ['j'] := by
  cases p
  · have h (z : List Char) :
        ¬StemElisions.AInsideChange (trial .parasmai ['B','u'] ['j'] z) := by
      rw [← StemElisions.exactAInside.iff_spec]
      exact Bool.false_ne_true
    simp only [Infix,h,not_false_eq_true,forall_const,false_and,false_or,true_and]
    rfl
  · have h : StemElisions.AInsideChange (trial .atmane ['B','u'] ['j'] ['B','u','n','j']) :=
      (StemElisions.exactAInside.iff_spec _).mp rfl
    have j : ¬(∀ z, ¬StemElisions.AInsideChange (trial .atmane ['B','u'] ['j'] z)) :=
      fun k => k _ h
    simp only [Infix,h,j,false_and,or_false,true_and]
    rfl

/-- The class sign precedes the light-penultimate test. Even with
the a deleted there are two consonants to the right of u. -/
def grade (p : Pada) (u z : List Char) : VerbAlternation.Site :=
  {left := ['B'],trial := 'u',right := u ++ ['j'],
   a := {cls := .sarva,text := (ending p).text.toList,tin := true,
         marks := if Retention.fromClass (following p) then [.ng] else [.p]},out := z}

theorem no_grade (p : Pada) (u : List Char) (h : Infix p u) (z : List Char) :
    ¬VerbAlternation.Internal (grade p u z) := by
  rw [← VerbAlternation.exactInternal.iff_spec,(infix_iff p u).mp h]
  cases p <;> exact Bool.false_ne_true

/-! ## Tripādī. First j becomes g. Internal n sees this g only on
the weak branch. The later homorganic substitution sees k. -/

def endingSounds (p : Pada) : List Sound :=
  (ending p).text.toList.filterMap fun
    | 't' => some .t
    | 'e' => some .e
    | 'i' => some .i
    | _ => none

def contact (p : Pada) (source dest : Sound) : ConsonantChoice.Contact :=
  {x := source, right := endingSounds p, padaEnd := false, root := some heard, out := dest}

def velar (p : Pada) :=
  if ConsonantChoice.cu (contact p .j .g) && !ConsonantChoice.turn (contact p .j .«ṣ»)
  then Sound.g else .j

def hardened (p : Pada) :=
  if ConsonantChoice.hardContact (contact p (velar p) .k) then Sound.k else velar p

def VelarSteps (p : Pada) :=
  (endingSounds p).map B175.code = (ending p).text.toList ∧
  ConsonantChoice.CuSpec (contact p .j .g) ∧
  ¬ConsonantChoice.TurnSpec (contact p .j .«ṣ») ∧
  ConsonantChoice.HardContactSpec (contact p .g .k)

theorem consonants (p : Pada) :
    VelarSteps p ∧ velar p = .g ∧ hardened p = .k := by
  unfold VelarSteps
  rw [← ConsonantChoice.exactCu.iff_spec,← ConsonantChoice.exactTurn.iff_spec,
    ← ConsonantChoice.exactHard.iff_spec]
  cases p <;> exact ⟨⟨rfl,rfl,Bool.false_ne_true,rfl⟩,rfl,rfl⟩

def internal (u : List Char) (next : Sound) : Sibilants.Contact :=
  {Sibilants.propose (Sibilants.lit .n)
    (Sibilants.lit (if u = ['n'] then next else .a)) .anusvara with
    endPada := false,startPada := false}

def site (next : Sound) (z : B200.Segment) : Consonants.NasalSite :=
  ⟨.anusvara,next,true,false,z⟩

def nosed (u : List Char) (before after : Sound) : List (List Char) :=
  if Sibilants.internal (internal u before) then
    (Consonants.nasalPaths (site after .anusvara)).filterMap fun
      | .bare z => some [B175.code z]
      | _ => none
  else [u]

def Nasal (u v : List Char) :=
  (Sibilants.InternalSpec (internal u .g) ∧
    ∃ nasal, Consonants.nasalSpec (site .k (.bare nasal)) ∧ v = [B175.code nasal]) ∨
  (¬Sibilants.InternalSpec (internal u .g) ∧ v = u)

theorem unique_nasal (nasal : Sound) :
    Consonants.nasalSpec (site .k (.bare nasal)) ↔ nasal = .«ṅ» := by
  rw [← Consonants.exactAnusvara.iff_spec,Consonants.nasalRun,List.contains_iff_mem]
  change B200.Segment.bare nasal ∈ [B200.Segment.bare .«ṅ»] ↔ _
  simp

theorem nasal_iff (u v : List Char) : v ∈ nosed u .g .k ↔ Nasal u v := by
  rw [Nasal,← Sibilants.exactInternal.iff_spec,nosed]
  have l : Consonants.nasalPaths (site .k .anusvara) = [.bare .«ṅ»] := rfl
  cases Sibilants.internal (internal u .g) <;> simp [l,unique_nasal]

/-! ## Realize the placement and recover all the evidence

Only the three root segments can occur at this interface. Unknown
segments fail the conversion. The sign and ending are read separately
from their respective logs. -/

def encode : PastStems.Sound → Option Char
  | .c "bh" => some 'B'
  | .v .u => some 'u'
  | .c "j" => some 'j'
  | _ => none

def fromPlacement (p : Pada) (stage : PastStems.Word) : List String :=
  match stage.slot, stage.left.mapM encode, stage.right.mapM encode with
  | .snam, some l, some ['j'] =>
    let u := reduceSign p l ['j']
    (nosed u (velar p) (hardened p)).filterMap fun v =>
      Phonemes.slpToIAST? (String.mk
        (l ++ v ++ [B175.code (hardened p)] ++ (ending p).text.toList))
  | _, _, _ => []

def assemble (p : Pada) :=
  (PastStems.infixSnam (classInput p)).flatMap (fromPlacement p)

def Printed (p : Pada) (v : List Char) (w : String) :=
  Phonemes.slpToIAST? (String.mk
    (['B','u'] ++ v ++ ['k'] ++ (ending p).text.toList)) = some w

def Form (p : Pada) (w : String) :=
  Recital ∧ Ending p ∧ Sign p ∧ VelarSteps p ∧
    ∃ u, Infix p u ∧ (∀ z, ¬VerbAlternation.Internal (grade p u z)) ∧
      ∃ v, Nasal u v ∧ Printed p v w

theorem placement (p : Pada) :
    assemble p = (nosed (reduceSign p ['B','u'] ['j']) .g .k).filterMap
      (fun v => Phonemes.slpToIAST? (String.mk
        (['B','u'] ++ v ++ ['k'] ++ (ending p).text.toList))) := by
  have s : PastStems.infixSnam (classInput p) = [placed p] := by cases p <;> rfl
  rw [assemble,s,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [fromPlacement]
  simp only [(consonants p).2.1,(consonants p).2.2]
  rfl

-- connects: Panini.Certified.PastStems | Panini.Certified.StemElisions | form_iff | Transfer the parsed ending's strength to the placed śnam, then compute internal nasal and stop contacts.
theorem form_iff (p : Pada) (w : String) : w ∈ assemble p ↔ Form p w := by
  rw [placement,List.mem_filterMap]
  simp only [nasal_iff]
  constructor
  · rintro ⟨v,hv,k⟩
    have i := (infix_iff p _).mpr rfl
    exact ⟨recital,ending_ok p,sign_ok p,(consonants p).1,_,i,no_grade _ _ i,v,hv,k⟩
  · rintro ⟨_,_,_,_,u,i,_,v,hv,k⟩
    exact ⟨v,(infix_iff p u).mp i ▸ hv,k⟩

/-- These spellings are consequences of the computation. Neither is
an input to the constraints in Form. -/
def spelling : Pada → String
  | .parasmai => "bhunakti"
  | .atmane => "bhuṅkte"

theorem realized (p : Pada) : assemble p = [spelling p] := by cases p <;> rfl

theorem spelled (p : Pada) (w : String) : Form p w ↔ w = spelling p := by
  rw [← form_iff,realized,List.mem_singleton]

def Derives (x : Input) (p : Pada) (w : String) :=
  Known x ∧ entry ∈ x.rudhadi ∧ Tense.Present x.time ∧
  Agreement.CertifiedChoice x.party x.associate p (Agreement.make p .prathama .eka) ∧
  Reading x p ∧ Form p w

theorem analysis (x : Input) (p : Pada) (w : String) :
    Derives x p w ↔ Valid x ∧ Reading x p ∧ Form p w := by
  have agreement :
      Agreement.CertifiedChoice x.party x.associate p (Agreement.make p .prathama .eka) ↔
      Personal.controller x.party x.associate = some Eti.a := by
    rw [Agreement.controls]
    exact and_iff_left rfl
  rw [Derives,agreement]
  constructor
  · rintro ⟨k,d,t,a,r,f⟩
    have i : Unambiguous x := by
      cases p
      · exact .inr r
      · exact .inl r
    exact ⟨⟨k,d,i,t,a⟩,r,f⟩
  · rintro ⟨⟨k,d,_,t,a⟩,r,f⟩
    exact ⟨k,d,t,a,r,f⟩

def run (x : Input) : List (Pada × String) :=
  if admit x then (assemble (choose x)).map (fun w => (choose x,w)) else []

-- connects: Panini.Certified.ActiveChoice | Panini.Certified.RemainingVoices | exact | Resolve bhuj against residual parasmaipada before choosing the ending, class infix and complete finite word.
theorem exact (x : Input) (p : Pada) (w : String) :
    (p,w) ∈ run x ↔ Derives x p w := by
  rw [run,analysis]
  split
  · rename_i a
    have h := (admitted x).mp a
    rw [and_iff_right h,← selection x h p,List.mem_map]
    constructor
    · rintro ⟨z,hz,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨rfl,(form_iff ..).mp hz⟩
    · rintro ⟨rfl,hf⟩
      exact ⟨_,(form_iff ..).mpr hf,rfl⟩
  · rename_i a
    simp [mt (admitted x).mpr a]

def grammar : Pass Input Pada String where
  accepts := Valid
  allows := Derives
  run := run
  checked := exact
  progress x := by
    constructor
    · intro h
      exact ⟨choose x,spelling (choose x),(analysis ..).mpr
        ⟨h,(selection x h _).mp rfl,(spelled ..).mpr rfl⟩⟩
    · rintro ⟨p,w,k⟩
      exact ((analysis x p w).mp k).1

/-- All scans use finite input lists. The remaining steps are a fixed
acyclic sequence with one placement and at most one internal nasal.
This also bounds the number of returned traces, including on bad input. -/
theorem bound (x : Input) : (run x).length = if admit x then 1 else 0 := by
  rw [run,realized]
  split <;> rfl

theorem read_back (x : Input) (p : Pada) :
    spelling p ∈ grammar.outputs x ↔ Valid x ∧ Reading x p := by
  rw [Pass.realizes]
  change (∃ q, Derives x q (spelling p)) ↔ _
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨k,r,f⟩ := (analysis ..).mp h
    have s := (spelled ..).mp f
    have j : p = q := by cases p <;> cases q <;> simp_all only [spelling] <;> contradiction
    exact ⟨k,j.symm ▸ r⟩
  · rintro ⟨k,r⟩
    exact ⟨p,(analysis ..).mpr ⟨k,r,(spelled ..).mpr rfl⟩⟩

def illustration (reading : Report) : Input :=
  {rudhadi := [entry],party := ⟨7,1⟩,time := {now := 5,dawn := 0,recent := 0,first := ⟨3,some 2⟩},
   event := 11,reports := [(10,.protection),(11,reading),(11,.principal 4 7),(11,.cue 4 7)]}

/-- Even a matching explicit indication of the agent's principal result
does not open a second series. A different event's reading is irrelevant. -/
theorem examples :
    run (illustration .meal) = [(.atmane,"bhuṅkte")] ∧
    run (illustration .protection) = [(.parasmai,"bhunakti")] :=
  ⟨rfl,rfl⟩

theorem rejected :
    run {illustration .meal with stem := .plain .bhujTud} = [] ∧
    run {illustration .meal with use := .patient} = [] ∧
    run {illustration .meal with rudhadi := []} = [] ∧
    run {illustration .meal with reports := [(10,.meal)]} = [] ∧
    run {illustration .meal with reports := [(11,.meal),(11,.protection)]} = [] ∧
    run {illustration .meal with party := ⟨7,2⟩} = [] ∧
    run {illustration .meal with time := {now := 6,dawn := 0,recent := 0,first := ⟨3,some 2⟩}} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem wrong_contacts :
    ¬Form .atmane "bhunakte" ∧ ¬Form .atmane "bhuṃkte" ∧ ¬Form .parasmai "bhuṅkti" := by
  rw [spelled,spelled,spelled]
  decide

end Panini.Whole.BhujVoice
