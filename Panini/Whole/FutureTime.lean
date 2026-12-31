import Panini.Whole.TukJoin
import Panini.Whole.NityaFinite
import Panini.Whole.VerbIt
import Panini.Certified.FutureActions
import Panini.Certified.Mood
import Panini.Certified.RootFormation
import Panini.Certified.RootGrades
import Panini.Derivation.LingEndings

/-!
# When the teacher's arrival is a signal

Model the prospective antecedent ā + gam, agentive parasmaipada third
singular, in ordinary speech. A directed relation says which event is
the condition for which other predicate. Identify a loṭ *meaning* on
the latter by 3.3.162–163, without demanding that the speaker actually
choose loṭ, or inflecting the consequent. Lexical identity, force and
dependencies are input analyses. Only the nine named uses count as
possible imperative meanings here. Other independent grounds are excluded.

Use times conveyed by the arrival predicate. Every possible onset must
be later than now and within today. This deliberately narrower domain
omits mixed days as well as the luṭ exception of 3.3.15. Assume the
ordinary finite reading, with no transfer for proximity, other particles,
lamentation, hope, counterfactual, obligatory participle or competing
modal construction. The muhūrta test is strict, on every possible onset.
As in the commentary, the alternatives in 8 and 9 leave the ordinary
future available. Output is the isolated antecedent, without accent or
optional segment doubling. Assume close internal contacts.

This case extends beyond the pac forecasts of Derivation.FutureSpeech.
It needs occurrence matching, the gam-specific divergence of śap and
sya, then the internal ch contact or ṣ after iṭ. No dyutādi voice choice.

Kāśikā and Nyāsa on the teacher, the direction of the relation and the
actual three forms used here
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.8.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.9.htm
Kāśikā 3.3.13, 15, 161–163 on the ordinary future and the loṭ senses
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
For the two changes of the gam environment
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.77.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.58.htm
-/

namespace Panini.Whole.FutureTime
open Batch Certified Derivation Grammar
open FutureActions (Host Clock times Future)

structure Clause where
  predicate : Host
  force : Mood.Sense

structure Scene where
  arrival : Nat
  clock : Clock
  conditions : List (Nat × Nat)
  clauses : List Clause

def host (x : Scene) : Host := ⟨"āgam",x.arrival⟩

def situation : Mood.Sense → FutureActions.Situation
  | .dispatch => .dispatch
  | .permission => .permission
  | .dueTime => .timely
  | _ => .other

/-- Check the consequent independently. No proposed tense for the
antecedent enters this test. The other predicate's time and actor are
immaterial for these two direct grants. -/
def lot (x : Scene) (c : Clause) : Bool :=
  Mood.run .direct Mood.directives (Mood.single .lot)
    {proposed := .lot, sense := c.force, event := c.predicate.token} ||
  FutureActions.check FutureActions.imperative
    ⟨c.predicate,⟨situation c.force,x.clock,0,[],[]⟩,c.predicate,.grant "loṭ"⟩

def Force (s : Mood.Sense) :=
  s = .injunction ∨ s = .bindingInvitation ∨ s = .freeInvitation ∨
  s = .respectfulEmployment ∨ s = .deliberation ∨ s = .request ∨
  s = .dispatch ∨ s = .permission ∨ s = .dueTime

theorem lot_iff (x : Scene) (c : Clause) : lot x c = true ↔ Force c.force := by
  rw [lot,Bool.or_eq_true,Mood.exactDirectiveLot.iff_spec,
    FutureActions.exactImperative.iff_spec]
  simp only [Mood.DirectiveLot,Mood.Verb,Mood.Directive,FutureActions.Imperative,
    FutureActions.fixed,FutureActions.Directs,Force]
  cases c.force <;> simp [situation]

def context (x : Scene) : FutureActions.Context :=
  {whenAt := x.clock
   links := (x.clauses.filter fun c =>
     x.conditions.contains (x.arrival,c.predicate.token) && lot x c).map
       fun c => .signalsImperative c.predicate.token}

def Prompt (x : Scene) :=
  ∃ c ∈ x.clauses, c.predicate.token ≠ x.arrival ∧
    (x.arrival,c.predicate.token) ∈ x.conditions ∧ Force c.force

-- connects: Panini.Certified.Mood | Panini.Certified.FutureActions | signal_iff | Only a distinct consequent with an imperative sense linked from this very arrival supplies the signal.
theorem signal_iff (x : Scene) :
    FutureActions.Signal (host x) (context x) ↔ Prompt x := by
  simp only [FutureActions.Signal,host,context,List.mem_map,List.mem_filter,
    Bool.and_eq_true,List.contains_iff_mem,lot_iff,
    FutureActions.Link.signalsImperative.injEq,Prompt]
  constructor
  · rintro ⟨_,ne,c,⟨hc,h,f⟩,rfl⟩
    exact ⟨c,hc,ne,h,f⟩
  · rintro ⟨c,hc,ne,h,f⟩
    exact ⟨_,ne,c,⟨hc,h,f⟩,rfl⟩

def Today (x : Scene) := ∀ s ∈ times x.clock, s.first ≤ x.clock.lastToday
def Domain (x : Scene) := Today x ∧ Future x.clock
def Late (x : Scene) :=
  ∀ s ∈ times x.clock, x.clock.now + (x.clock.extraTicks + 1) < s.first

theorem late_iff (x : Scene) : FutureActions.Delayed x.clock ↔ Late x := by
  rw [← FutureActions.delayed_iff]
  simp [FutureActions.delayed,FutureActions.after,List.all_eq_true,Late]

inductive Mode where
  | lrt | lat | ling
  deriving DecidableEq

def Licensed (x : Scene) (m : Mode) :=
  Domain x ∧ match m with
  | .lrt => True
  | .lat => Prompt x
  | .ling => Prompt x ∧ Late x

def proposal (x : Scene) (m : Mode) : FutureActions.Product :=
  ⟨host x,.grant (match m with | .lrt => "lṛṭ" | .lat => "laṭ" | .ling => "liṅ")⟩

def allow (x : Scene) (m : Mode) : Bool :=
  ((times x.clock).all fun s => decide (s.first ≤ x.clock.lastToday)) &&
  match m with
  | .lrt => FutureActions.check FutureActions.generalFuture
      ⟨host x,x.clock,proposal x m⟩
  | .lat => FutureActions.check FutureActions.indication
      ⟨host x,context x,proposal x m⟩
  | .ling => FutureActions.check FutureActions.laterSignal
      ⟨host x,context x,proposal x m⟩

theorem allow_iff (x : Scene) (m : Mode) : allow x m = true ↔ Licensed x m := by
  have time : (context x).whenAt = x.clock := rfl
  cases m <;> simp only [allow,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    FutureActions.exactGeneralFuture.iff_spec,FutureActions.exactIndication.iff_spec,
    FutureActions.exactLaterSignal.iff_spec,FutureActions.GeneralFuture,
    FutureActions.Indication,FutureActions.LaterSignal,signal_iff,time,late_iff] <;>
    simp [FutureActions.LatOrOrdinary,FutureActions.fixed,proposal,Licensed,Domain,
      Today,and_assoc,and_left_comm,and_comm]

def choices (x : Scene) := [Mode.lrt,.lat,.ling].filter (allow x)

theorem choices_iff (x : Scene) (m : Mode) : m ∈ choices x ↔ Licensed x m := by
  rw [choices,List.mem_filter,allow_iff]
  exact and_iff_right (by cases m <;> simp)

def select : Pass Scene FutureActions.Product Mode where
  accepts := Domain
  allows x p m := Licensed x m ∧ p = proposal x m
  run x := (choices x).map fun m => (proposal x m,m)
  checked := by
    intro x p m
    simp [choices_iff,eq_comm]
  progress := by
    intro x
    exact ⟨fun h => ⟨_,.lrt,⟨h,trivial⟩,rfl⟩,fun ⟨_,_,h,_⟩ => h.1⟩

theorem selected (x : Scene) : select.outputs x = choices x := by
  simp [Pass.outputs,select,Function.comp_def]

/-! Take the specific future insertion before offering the vacant
vikaraṇa slot to the general rule for an agent. -/

inductive Sign where
  | sya | sap
  deriving DecidableEq

def frame (m : Mode) : RootFormation.Frame :=
  ⟨⟨"gam",[]⟩,true,match m with | .lrt => .lrt | .lat => .lat | .ling => .lin⟩

def futureSite (m : Mode) : RootFormation.Query RootFormation.Frame RootFormation.Formation :=
  ⟨frame m,RootFormation.between (frame m) .sya⟩

def suffix (m : Mode) : Absolutives.Designation :=
  {basis := .dhatoh
   personal := some ((match m with | .lrt => .lrt | .lat => .lat | .ling => .ling),
      ⟨.parasmai,.third,.sg⟩)
   markers := [], out := [.sarvadhatuka]}

def generalSite (m : Mode) : PastStems.Input :=
  {root := .lex "gam", preverbs := ["ā"], form := .vocalized [.c "g"] .a ["m"]
   current := none, next := .other (Agreement.make .parasmai .prathama .eka).citation
   sarva := Absolutives.assigns (suffix m) .sarvadhatuka}

def insert (m : Mode) : Option Sign :=
  if RootFormation.run RootFormation.future (futureSite m) then some .sya
  else if PastStems.run PastStems.sap (PastStems.trial (generalSite m) .sap)
  then some .sap else none

def sign : Mode → Sign
  | .lrt => .sya
  | _ => .sap

-- connects: Panini.Certified.RootFormation | Panini.Certified.PastStems | insert_eq | The occupied sya slot blocks the otherwise applicable agent śap. Only the two signal alternatives expose śap.
theorem insert_eq (m : Mode) : insert m = some (sign m) := by
  have a : RootFormation.run RootFormation.future (futureSite m) = true ↔
      m = .lrt := by
    rw [RootFormation.exactFuture.iff_spec]
    cases m <;> simp [RootFormation.futureSpec,RootFormation.Verbal,
      futureSite,frame,RootFormation.between]
  have b : PastStems.run PastStems.sap (PastStems.trial (generalSite m) .sap) = true := by
    rw [PastStems.exactSap.iff_spec]
    have h : Absolutives.SarvaSpec (suffix m) := ⟨rfl,.inl ⟨_,_,rfl⟩,rfl⟩
    exact ⟨⟨⟨(Absolutives.exactSarva.iff_spec (suffix m)).mpr h,rfl⟩,.inl rfl⟩,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp only [insert,a,b,if_true]
  cases m <;> rfl

/-! The ś marker and the initial s of sya are different. Apply the
two tests to the same chosen formative, retaining SLP1 internally. -/

def chSite (g : Sign) (out : List Char) : RootGrades.Marked :=
  {root := .gam, preverb := "A", pada := .active, result := out
   affix := .other (if g = .sap then some 'S' else none)}

def itSite (g : Sign) (out : List Char) : AugmentChoices.Query :=
  {root := "gam", preverb := "A", pada := .para, out
   affix := if g = .sya then .sya else .other
   category := if g = .sya then .ardha else .sarva
   onset := if g = .sya then 's' else 'a'
   tail := if g = .sya then ['y','a'] else []}

-- connects: Panini.Certified.RootGrades | Panini.Certified.AugmentChoices | changes | The same immediate suffix decides whether the gam root takes ch or the suffix acquires iṭ. Both outputs are constrained segment by segment.
theorem changes (g : Sign) (z : List Char) :
    (RootGrades.chRun (chSite g z) = true ↔ g = .sap ∧ z = ['g','a','C']) ∧
    (AugmentChoices.gamSRun (itSite g z) = true ↔ g = .sya ∧ z = ['i','s','y','a']) := by
  rw [RootGrades.exactCh.iff_spec,AugmentChoices.exactGamS.iff_spec]
  have hs : AugmentChoices.Val 's' := by
    unfold AugmentChoices.Val
    decide
  cases g <;> simp [RootGrades.FinalCh,chSite,RootGrades.ShMarked,
    AugmentChoices.GamS,AugmentChoices.SSite,AugmentChoices.Site,
    AugmentChoices.Short,itSite,hs]

/-- Place the ch produced by 7.3.77 at the internal contact, retaining
the preverb, the root's left part and the audible thematic vowel. -/
def contact (onset : Sound) : TukJoin.Site :=
  ⟨.plain ⟨[.aa,.p .g],.p .a⟩,onset,[.p .a],false,2,0,6,9⟩

def joinCh (xs : List Char) : List String :=
  match xs with
  | ['g','a',last] =>
    (Phonemes.readSound? last).toList.flatMap fun sound =>
      (TukJoin.joined.outputs (contact sound)).map fun w => String.mk (GerundStem.code w)
  | _ => []

def chStem (g : Sign) :=
  let out := RootGrades.Entry.gam.text.dropLast ++ ['C']
  if RootGrades.chRun (chSite g out) then joinCh out else []

-- connects: Panini.Certified.RootGrades | Panini.Whole.TukJoin | ch_iff | The replacement feeds compulsory internal tuk and palatalization, supplying the actual short-a base for finite inflection.
theorem ch_iff (g : Sign) (s : String) :
    s ∈ chStem g ↔ g = .sap ∧ s = "AgacCa" := by
  have join : joinCh ['g','a','C'] =
      (TukJoin.joined.outputs (contact .ch)).map fun w => String.mk (GerundStem.code w) := rfl
  have fixed (w : B126.Form) :
      w ∈ TukJoin.joined.outputs (contact .ch) ↔ w = TukJoin.span (contact .ch) true := by
    rw [TukJoin.complete]
    have domain : TukJoin.Domain (contact .ch) :=
      ⟨⟨rfl,rfl⟩,.inl (by decide)⟩
    have no : ¬TukJoin.Optional (contact .ch) := fun h => Bool.false_ne_true h.2.1
    simp [domain,no]
  change s ∈ (if RootGrades.chRun (chSite g ['g','a','C']) then joinCh ['g','a','C'] else []) ↔ _
  have spell : String.mk (GerundStem.code (TukJoin.span (contact .ch) true)) = "AgacCa" := rfl
  simp [join,(changes ..).1,List.mem_ite_nil_right,fixed,spell,eq_comm]

/-- Inspect the affix *after* augmentation. The site includes all of
its sounds and requires a dental s at its second position. -/
def retro (xs : List Char) : SibilantLimits.Source :=
  let before := (xs.take 1).map VerbIt.readLetter
  let after := (xs.drop 2).map VerbIt.readLetter
  {inAffix := true
   site := {before,after,focus := VerbIt.readLetter (xs[1]?.getD '?')
            out := before ++ Retroflexion.lit .«ṣ» :: after}}

def itStem (g : Sign) :=
  let xs := 'i' :: AugmentChoices.body (itSite g [])
  if AugmentChoices.gamSRun (itSite g xs) && SibilantLimits.suffixS (retro xs)
  then [String.mk ('A' :: RootGrades.Entry.gam.text ++ xs.set 1 'z')] else []

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.SibilantLimits | it_iff | The i of the augmented isya supplies the trigger for ṣ in this same suffix.
theorem it_iff (g : Sign) (s : String) :
    s ∈ itStem g ↔ g = .sya ∧ s = "Agamizya" := by
  have sounded : SibilantLimits.SuffixSSpec (retro ['i','s','y','a']) :=
    (SibilantLimits.exactSuffixS.iff_spec _).mp rfl
  have body : AugmentChoices.body (itSite .sya []) = ['s','y','a'] := rfl
  cases g <;> simp [itStem,body,(changes ..).2,SibilantLimits.exactSuffixS.iff_spec,
    sounded]
  rfl

def stems (g : Sign) := itStem g ++ chStem g

def stem : Sign → String
  | .sya => "Agamizya"
  | .sap => "AgacCa"

theorem stems_iff (g : Sign) (s : String) : s ∈ stems g ↔ s = stem g := by
  cases g <;> simp [stems,it_iff,ch_iff,stem]

/-- For ordinary liṅ use the existing active singular grid through
s loss and the short-a test. Apply glide loss and the a + i junction.
The two ṭit modes retain the audible tip residue. -/
def finish (m : Mode) (s : String) : List String :=
  match m with
  | .ling =>
    let e := LingEndings.localEnding .potential ⟨.parasmai,.third,.sg⟩ s
    LingEndings.regular s (LingEndings.dropY e)
  | _ => (Phonemes.slpToIAST? (s ++ Markers.endingText .parasmai .praSg)).toList

def word : Mode → String
  | .lrt => "āgamiṣyati"
  | .lat => "āgacchati"
  | .ling => "āgacchet"

theorem finished (m : Mode) : finish m (stem (sign m)) = [word m] := by
  cases m <;> rfl

def deliver (m : Mode) :=
  (insert m).toList.flatMap fun g =>
    (stems g).flatMap fun s => (finish m s).map fun w => (g,w)

-- connects: Panini.Whole.TukJoin | Panini.Derivation.LingEndings | delivered | The thematic stem after the ch contact goes to the active singular ending, yielding distinct indicative and optative words.
theorem delivered (m : Mode) (g : Sign) (w : String) :
    (g,w) ∈ deliver m ↔ g = sign m ∧ w = word m := by
  simp only [deliver,insert_eq,Option.toList_some,List.flatMap_singleton,List.mem_flatMap,
    stems_iff,exists_eq_left,finished,List.map_cons,List.map_nil,List.mem_singleton,
    Prod.mk.injEq]

def inflect : Pass Mode Sign String where
  accepts _ := True
  allows m g w := g = sign m ∧ w = word m
  run := deliver
  checked := delivered
  progress _ := iff_of_true trivial ⟨_,_,rfl,rfl⟩

def grammar := select.chain inflect (fun _ _ _ _ => trivial)

theorem trace_iff (x : Scene) (p : FutureActions.Product) (m : Mode) (g : Sign) (w : String) :
    ((p,m,g),w) ∈ grammar.run x ↔
      Licensed x m ∧ p = proposal x m ∧ g = sign m ∧ w = word m := by
  rw [grammar.checked]
  exact and_assoc

theorem continues (x : Scene) (m : Mode) (h : Licensed x m) :
    ((proposal x m,m,sign m),word m) ∈ grammar.run x :=
  (trace_iff ..).mpr ⟨h,rfl,rfl,rfl⟩

def Reading (x : Scene) (w : String) :=
  Domain x ∧ (w = "āgamiṣyati" ∨
    Prompt x ∧ (w = "āgacchati" ∨ Late x ∧ w = "āgacchet"))

-- connects: Panini.Certified.FutureActions | Panini.Derivation.LingEndings | complete | Characterize all audible antecedents from the graph and the measured onset times without an input lakāra or stem.
theorem complete (x : Scene) (w : String) : w ∈ grammar.outputs x ↔ Reading x w := by
  rw [grammar,Pass.outputs_chain,selected,List.mem_flatMap]
  simp only [choices_iff,inflect.realizes]
  constructor
  · rintro ⟨m,⟨h,k⟩,_,_,rfl⟩
    refine ⟨h,?_⟩
    cases m with
    | lrt => exact .inl rfl
    | lat => exact .inr ⟨k,.inl rfl⟩
    | ling => exact .inr ⟨k.1,.inr ⟨k.2,rfl⟩⟩
  · rintro ⟨h,rfl|⟨a,rfl|⟨b,rfl⟩⟩⟩
    · exact ⟨.lrt,⟨h,trivial⟩,_,rfl,rfl⟩
    · exact ⟨.lat,⟨h,a⟩,_,rfl,rfl⟩
    · exact ⟨.ling,⟨h,a,b⟩,_,rfl,rfl⟩

theorem progress (x : Scene) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem witness (x : Scene) (h : Domain x) : "āgamiṣyati" ∈ grammar.outputs x :=
  (complete ..).mpr ⟨h,.inl rfl⟩

theorem optative_iff (x : Scene) :
    "āgacchet" ∈ grammar.outputs x ↔ Domain x ∧ Prompt x ∧ Late x := by
  rw [complete]
  simp [Reading]

/-- The only unbounded scans are over finite input lists. The first
pass filters three modes, each followed by one nonrecursive inflection.
Repeated links to the same order cannot duplicate a word. -/
theorem bounded (x : Scene) :
    (grammar.run x).length ≤ 3 ∧ (grammar.outputs x).Nodup := by
  have single (m : Mode) : inflect.outputs m = [word m] := by
    have h : stems (sign m) = [stem (sign m)] := by cases m <;> rfl
    simp [Pass.outputs,inflect,deliver,insert_eq,h,finished]
  have eq : grammar.outputs x = (choices x).map word := by
    rw [grammar,Pass.outputs_chain,selected]
    generalize choices x = ms
    induction ms with
    | nil => rfl
    | cons m ms ih => simp [single,ih]
  have short : (grammar.outputs x).length ≤ 3 := by
    rw [eq,List.length_map]
    exact List.length_filter_le ..
  refine ⟨by simpa [Pass.outputs] using short,?_⟩
  rw [eq]
  cases a : allow x .lrt <;> cases b : allow x .lat <;> cases c : allow x .ling <;>
    simp [choices,a,b,c,word]

def lesson : Scene :=
  {arrival := 3,clock := ⟨10,0,40,⟨13,some 0⟩,[],1⟩
   conditions := [(3,7)], clauses := [⟨⟨"adhī",7⟩,.dispatch⟩]}

theorem examples :
    grammar.outputs lesson = ["āgamiṣyati","āgacchati","āgacchet"] ∧
    grammar.outputs {lesson with clauses := [⟨⟨"adhī",7⟩,.request⟩]} =
      ["āgamiṣyati","āgacchati","āgacchet"] ∧
    grammar.outputs {lesson with clock := {lesson.clock with more := [⟨12,some 0⟩]}} =
      ["āgamiṣyati","āgacchati"] := by
  exact ⟨rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {lesson with conditions := [(7,3)]} = ["āgamiṣyati"] ∧
    grammar.outputs {lesson with clauses := [⟨⟨"adhī",7⟩,.other⟩]} = ["āgamiṣyati"] ∧
    grammar.outputs {lesson with conditions := [(3,3)],clauses := [⟨⟨"āgam",3⟩,.dispatch⟩]} =
      ["āgamiṣyati"] ∧
    grammar.outputs {lesson with clock := {lesson.clock with more := [⟨10,some 0⟩]}} = [] ∧
    grammar.outputs {lesson with clock := {lesson.clock with more := [⟨41,some 0⟩]}} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.FutureTime
