import Panini.Whole.CallingBase
import Panini.Whole.CopyStem
import Panini.Whole.Dependent
import Panini.Certified.RootGrades
import Panini.Certified.Sibilants
import Panini.Grammar.Phonemes

/-!
# The fire-builder's perfect

PastNominals.perfectWords supplies ciky- and HymnPast treats active kvasu.
Here the input gives the dates and participants of an unprefixed ciñ
“pile up” event. We ask for its agentive *middle* readings, letting the
perfect stand or replacing it by kānac. The same replacement has consequences
on both sides. Its overt vowel conditions the stem, while its status as an
l substitute cancels the proposed kṛt genitive of the object.

The Kāśikā's first example at 3.2.106 is agniṃ cikyānaḥ. Nyāsa there
identifies 7.3.58, 6.4.82 and the otherwise predicted genitive of agni.
The c-retaining cicyānaḥ is a prediction of the stated optionality.
Laghu at 7.3.58 gives both finite forms cikye and cicye. Their pairing
with this object is also a prediction.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.105.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.106.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.69.htm

Ciñ in the svādi list at 05.0005. The principal result must accrue to the
agent. A matching word makes the middle optional, so we retain it here.
The example's beneficiary analysis is a reconstruction.
* https://ashtadhyayi.com/laghukaumudi/16
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.77.htm

Take only regular doubling, the ungraded vowel of this root before
the two selected endings, third singular ta → eś or masculine nominative
singular with ordinary pausal -ḥ, one otherwise unexpressed singular
object agni, contraction of am, and anusvāra spelling before c. We fix
these agreement slots and the pausal realization of su. Exclude competing
voice grounds, other ci entries, other origins of liṭ, other Vedic
allomorphs, non-doubling, accent and further recitation changes.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
-/

namespace Panini.Whole.PerfectPast

open Batch Certified Derivation
open B008 (Phone oral)
open ActiveChoice (Fact)

inductive Route where
  | participle | finite
  deriving DecidableEq

structure Input where
  time : Tense.Calendar
  speech : Tense.Register
  event : Nat
  actor : Nat
  facts : List (Nat × Fact)
  use : ActiveChoice.Use := .agent

def ca : Phone := .c (.stop .palatal .voiceless)
def nya : Phone := .c (.stop .palatal .nasal)
def ka : Phone := .c (.stop .velar .voiceless)
def na : Phone := .c (.stop .dental .nasal)
def lex := [ca,oral .i,nya]
def rootLog := Markers.parse .root lex
def kanac := [ka,oral .aa,na,oral .a,ca]
def affixLog := Markers.parse (.affix false false) kanac

theorem root_marker :
    ItMarkers.finalSpec {domain := .root,text := lex,pos := 2,span := [nya]} ∧
    Markers.source rootLog = lex ∧ Markers.spell (Markers.audible rootLog) = "ci" ∧
    rootLog.any Markers.byBenefit = true :=
  ⟨(ItMarkers.exactFinal.iff_spec _).mp rfl,(Markers.accounting _ _).1,rfl,rfl⟩

def Route.after : Route → Tense.Sign
  | .participle => .kanac
  | .finite => .lit

def Route.member : Route → B017.LaSubstitute
  | .participle => .kanac
  | .finite => .ting (CallingBase.first .atmane).index

def ask (x : Input) (r : Route) : ActiveChoice.Query :=
  { stem := .plain .other, actor := x.actor, event := x.event, facts := x.facts,
    use := x.use, candidate := r.member,
    marks := if rootLog.any Markers.byBenefit then [.nya] else [] }

def Principal (x : Input) := ∃ i, (x.event,Fact.principal i x.actor) ∈ x.facts

def benefit (x : Input) (r : Route) :=
  let q := ask x r
  ActiveChoice.benefitMiddle ActiveChoice.marked q ||
    ActiveChoice.both ActiveChoice.explicitWord q

open ActiveChoice in
theorem benefit_iff (x : Input) (r : Route) :
    benefit x r = true ↔ x.use = .agent ∧ Principal x := by
  have mark : MarkedBase (ask x r) := by
    right
    simp [ask,root_marker.2.2.2]
  have middle : Middle (ask x r) ↔ x.use = .agent := by
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    cases r
    · exact .inr (.inr rfl)
    · exact .inl ⟨_,rfl,by decide⟩
  have either : Active (ask x r) ∨ Middle (ask x r) ↔ x.use = .agent :=
    ⟨fun h => h.elim (fun k => k.1) (fun k => k.1),fun h => .inr (middle.mpr h)⟩
  simp only [benefit,Bool.or_eq_true,exactMarked.iff_spec,ForActor,exactWord.iff_spec,
    Explicit,mark,true_or,true_and,either,VerbEvidence]
  rw [middle]
  change (Principal x ∧ ¬ WordEvidence (ask x r)) ∧ x.use = .agent ∨
    WordEvidence (ask x r) ∧ x.use = .agent ↔ _
  constructor
  · rintro (⟨⟨p,_⟩,h⟩ | ⟨⟨i,p,_⟩,h⟩)
    · exact ⟨h,p⟩
    · exact ⟨h,i,p⟩
  · rintro ⟨h,p⟩
    by_cases w : WordEvidence (ask x r)
    · exact .inr ⟨w,h⟩
    · exact .inl ⟨⟨p,w⟩,h⟩

def Admitted (x : Input) :=
  Tense.Past x.time ∧ x.speech = .chandas ∧ x.use = .agent ∧ Principal x

def source (x : Input) : Tense.Base :=
  {time := x.time,speech := x.speech,result := .give .lit}

def offer (x : Input) (r : Route) :=
  Tense.vedicPerfect (source x) &&
    Tense.tries .kanac ⟨x.speech,.lit,r.after⟩ && benefit x r

-- connects: Panini.Certified.Tense | Panini.Certified.ActiveChoice | offer_iff | Retained liṭ supplies ta and replaced liṭ supplies kānac, each checked against the recipient of this event's principal result.
theorem offer_iff (x : Input) (r : Route) : offer x r = true ↔ Admitted x := by
  have after : r.after = .kanac ∨ r.after = .lit := by cases r <;> decide
  simp only [offer,Bool.and_eq_true,Tense.exactVedicPast.iff_spec,Tense.VedicLaw,
    Tense.exactKanac.iff_spec,Tense.VedicSub,benefit_iff,source,after,
    Admitted,and_true,and_assoc,and_self_left]

/-! The vowel at the contact is read after marker deletion. -/

def Route.sounds : Route → List Char
  | .participle => (Markers.spell (Markers.audible affixLog)).toList
  | .finite => CallingBase.ending (CallingBase.substitute .atmane)

def Route.tail : Route → List Char
  | .participle => ['ā','n','a']
  | .finite => ['e']

theorem kanac_read :
    ItMarkers.startSpec ItMarkers.lashakuSpec
      {domain := .affix false false,text := kanac,pos := 0,span := [ka]} ∧
    ItMarkers.finalSpec {domain := .affix false false,text := kanac,pos := 4,span := [ca]} ∧
    ItMarkers.deletionSpec ⟨[.it ka [],.sound (oral .aa),.sound na,.sound (oral .a),.it ca []],
        Markers.audible affixLog⟩ ∧
    Markers.spell (Markers.deleted affixLog) = "kc" ∧
    Route.participle.sounds = ['ā','n','a'] :=
  ⟨(ItMarkers.exactLashaku.iff_spec _).mp rfl,(ItMarkers.exactFinal.iff_spec _).mp rfl,
    (ItMarkers.exactDeletion.iff_spec _).mp rfl,rfl,rfl⟩

theorem sounds_eq (r : Route) : r.sounds = r.tail := by
  cases r
  · exact kanac_read.2.2.2.2
  · have e : "eś" = CallingBase.substitute .atmane :=
      (CallingBase.substitute_iff _ _).mp
        ⟨(AgreementEndings.exactTing.iff_spec _).mp rfl,
          (AgreementEndings.exactPerfectMiddle.iff_spec _).mp rfl⟩
    change CallingBase.ending (CallingBase.substitute .atmane) = ['e']
    rw [← e]
    rcases (CallingBase.analyzed "eś" (.inr rfl)).2 with h | h
    · exact False.elim ((by decide : "eś" ≠ "ṇal") h.1)
    · exact h.2.2.2.2

def Route.suffix (r : Route) : StemChanges.Affix :=
  {tag := .other, sounds := r.sounds.map fun c => if c = 'ā' then 'A' else c,
   marks := match r with
     | .participle => (Markers.spell (Markers.deleted affixLog)).toList
     | .finite => ['S']}

theorem vowel (r : Route) : StemChanges.Begins (· ∈ StemChanges.vowels) r.suffix := by
  simp only [Route.suffix,sounds_eq]
  cases r
  · exact ⟨'A',['n','a'],rfl,by decide⟩
  · exact ⟨'e',[],rfl,by decide⟩

/-! Keep the reduplicant and the current initial of the root separate.
The same second vowel licenses y on either choice of initial. -/

def ci : B123.Host := .one ⟨[.c],.i,[]⟩
def twice := B123.double ci

def copySite (d : B123.Copies) : Reduplication.Doubling :=
  ⟨.root 0 ci,.other,.lit,.other,true,.copied d⟩

theorem copies_iff (d : B123.Copies) :
    Reduplication.perform Reduplication.litSite (copySite d) = true ↔ d = twice := by
  rw [Reduplication.exactLit.iff_spec]
  simp [Reduplication.Perfect,Reduplication.Regular,Reduplication.Formed,copySite]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩
    exact (CopyStem.target_unique ci d).mp h
  · exact fun h => ⟨0,ci,⟨rfl,rfl⟩,(CopyStem.target_unique ci d).mpr h⟩

def copy : List Char :=
  if Reduplication.perform Reduplication.litSite (copySite twice)
  then (CopyStem.render twice.abhyaasa).map fun p =>
    Integration.Strong.slp (Grammar.Phonemes.from126 p)
  else []

theorem copy_eq : copy = ['c','i'] := by
  rw [copy,if_pos ((copies_iff twice).mpr rfl)]
  rfl

def initial (r : Route) (c : Char) : RootGrades.Initial :=
  ⟨.ciCollect,if copy.isEmpty then .none else .own .lit,['i'],r.suffix.marks,[c,'i']⟩

def initials (r : Route) :=
  let c := RootGrades.Head.ciCollect.sound
  [B173.velar c,c].filter fun h => RootGrades.ciRun (initial r h)

theorem initial_iff (r : Route) (c : Char) :
    RootGrades.ciRun (initial r c) = true ↔ c = 'k' ∨ c = 'c' := by
  rw [RootGrades.exactCi.iff_spec]
  simp [RootGrades.Ci,initial,copy_eq]

theorem initials_eq (r : Route) : initials r = ['k','c'] := by
  change ['k','c'].filter (fun h => RootGrades.ciRun (initial r h)) = _
  simp [List.filter,(initial_iff r 'k').mpr (.inl rfl),(initial_iff r 'c').mpr (.inr rfl)]

def one (front : List Char) (c : Char) (s : StemChanges.Affix) : StemChanges.Simple :=
  {source := .root,left := front ++ [c],last := 'i',following := s,
   out := front ++ [c] ++ ['i','y']}

def many (front : List Char) (c : Char) (s : StemChanges.Affix) : StemChanges.Many :=
  ⟨.root,.noMember,front,[c],'i',s,false,front ++ [c] ++ ['y']⟩

def glide (front : List Char) (c : Char) (s : StemChanges.Affix) :=
  if StemChanges.manyY (many front c s) then (many front c s).out
  else if StemChanges.extended (one front c s) then (one front c s).out
  else front ++ [c,'i']

open StemChanges in
theorem priority (front : List Char) (c : Char) (s : Affix)
    (v : Begins (· ∈ vowels) s) :
    extended (one front c s) = true ∧
    (manyY (many front c s) = true ↔ ∃ a ∈ front ++ [c], a ∈ vowels) := by
  rw [exactExtended.iff_spec,exactManyY.iff_spec]
  have single : ¬ InternalPair [c] := by
    rintro ⟨t,a,b,h,_,_⟩
    have len := congrArg List.length h
    simp at len
  have e : Extended (one front c s) :=
    ⟨v,.inl ⟨.inl rfl,.inl rfl,rfl⟩⟩
  refine ⟨e,fun h => h.1.2.2.1,fun h => ?_⟩
  exact ⟨⟨.inl rfl,.inl rfl,h,single,v⟩,.inl rfl,rfl⟩

-- connects: Panini.Certified.Reduplication | Panini.Certified.StemChanges | glide_eq | A vowel in the retained copy changes the winning operation from iyaṅ to y, independently of the root's new initial.
theorem glide_eq (r : Route) (c : Char) :
    glide copy c r.suffix = ['c','i',c,'y'] := by
  have h := (priority copy c _ (vowel r)).2.mpr
    ⟨'i',by simp [copy_eq],by decide⟩
  rw [glide,if_pos h,many,copy_eq]
  rfl

theorem remove_copy (r : Route) : glide [] 'c' r.suffix = ['c','i','y'] := by
  obtain ⟨e,h⟩ := priority [] 'c' _ (vowel r)
  rw [glide,if_neg (mt h.mp (by simp [StemChanges.vowels])),if_pos e]
  rfl

/-! Only the analysed object position is queried. The agent already
expressed by the word is outside the set of unexpressed dependents.
Vary the history while retaining the same overt āna to isolate 2.3.69. -/

def objectSlot : CaseAssignment.Argument := ⟨⟨0,1,.object⟩,[]⟩
def dependent (fromL : Option String) : Dependent.Facts :=
  {g := {argument := objectSlot,
         head := {affix := .other,reversed := Route.participle.sounds.reverse,
                  root := Markers.spell (Markers.audible rootLog),
                  register := .chandas,substitutesFor := fromL}}}

def governed (fromL : Option String) (c : B063.Case) :=
  Dependent.accept (Cases.canonical (dependent fromL) .sg c)

theorem governed_iff (fromL : Option String) (c : B063.Case) :
    governed fromL c = true ↔
      (fromL = none ∧ c = .gen) ∨ (fromL ≠ none ∧ c = .acc) := by
  rw [governed,Dependent.accepts]
  change Dependent.test.plan.permits (dependent fromL) .sg c ↔ _
  rw [Dependent.row_iff]
  cases fromL <;>
    simp [Dependent.Row,Dependent.Fallback,Dependent.Genitive,Dependent.Survives,
      Dependent.Eligible,Dependent.Restored,Dependent.Special,Dependent.Blocked,
      Dependent.Priority,Dependent.coarse,CaseOptions.Participant,
      CaseOptions.Prohibited,CaseOptions.Varies,CaseAssignment.Unexpressed,
      dependent,objectSlot,Arguments.row,sounds_eq,Route.tail]

def objectAcc : Route → Bool
  | .participle => governed (some "liṭ") .acc
  | .finite => Arguments.ordinary (Cases.canonical objectSlot .sg .acc)

-- connects: Panini.Whole.Dependent | Panini.Whole.Arguments | object_acc | Finite and participial analyses converge on the accusative only after the participial substitute has defeated the genitive proposal.
theorem object_acc (r : Route) : objectAcc r = true := by
  cases r
  · exact (governed_iff _ _).mpr (.inr ⟨by decide,rfl⟩)
  · rw [objectAcc,Arguments.ordinary_exact]
    exact .inl ⟨by simp [CaseAssignment.Unexpressed,Cases.canonical,objectSlot],
      (Cases.reads_iff ..).mpr rfl⟩

theorem ancestry :
    governed (some "liṭ") .gen = false ∧ governed none .gen = true ∧
    governed none .acc = false := by
  simp [← Bool.not_eq_true,governed_iff]

def contraction : Sandhi.Nominal :=
  ⟨⟨Sandhi.basic .i,Sandhi.basic .a,true,[Sandhi.basic .i]⟩,.am,true⟩

def nasal : Sibilants.Contact :=
  {x := Sibilants.lit .m,y := Sibilants.lit .c,out := ⟨[.anusvara],[Sibilants.lit .c]⟩}

def phrase (r : Route) (word : List Char) : String :=
  if objectAcc r && Sandhi.accusative contraction && word.head? == some 'c' &&
      Sibilants.finalM nasal then "agniṃ " ++ String.mk word else ""

theorem phrase_eq (r : Route) (cs : List Char) :
    phrase r ('c' :: cs) = "agniṃ " ++ String.mk ('c' :: cs) := by
  have a : Sandhi.accusative contraction = true :=
    (Sandhi.exactAm.iff_spec _).mpr ⟨rfl,by unfold Sandhi.Ak; decide,rfl,rfl,.inl rfl⟩
  have m : Sibilants.finalM nasal = true :=
    (Sibilants.exactFinalM.iff_spec _).mpr
      ⟨rfl,rfl,rfl,⟨.c,rfl,by decide⟩,rfl⟩
  simp [phrase,object_acc,a,m]

def Route.pause : Route → List Char
  | .participle => ['ḥ']
  | .finite => []

def realize (r : Route) (c : Char) : String :=
  phrase r (glide copy c r.suffix ++ r.sounds ++ r.pause)

def Surface (r : Route) (c : Char) : String :=
  "agniṃ " ++ String.mk (['c','i',c,'y'] ++ r.tail ++ r.pause)

theorem realize_eq (r : Route) (c : Char) : realize r c = Surface r c := by
  rw [realize,glide_eq,sounds_eq]
  exact phrase_eq _ _

abbrev Trace := Route × Char

def issue (x : Input) (r : Route) : List (Trace × String) :=
  if offer x r then (initials r).map fun c => ((r,c),realize r c) else []

def run (x : Input) := issue x .participle ++ issue x .finite

def Reading (x : Input) (t : Trace) (w : String) :=
  Admitted x ∧ (t.2 = 'k' ∨ t.2 = 'c') ∧ w = Surface t.1 t.2

theorem issue_iff (x : Input) (r : Route) (t : Trace) (w : String) :
    (t,w) ∈ issue x r ↔ t.1 = r ∧ Reading x t w := by
  rcases t with ⟨b,d⟩
  simp only [issue,List.mem_ite_nil_right,offer_iff,List.mem_map,initials_eq,
    List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,realize_eq,Reading]
  constructor
  · rintro ⟨h,c,hc,⟨rfl,rfl⟩,rfl⟩
    exact ⟨rfl,h,hc,rfl⟩
  · rintro ⟨rfl,h,hc,rfl⟩
    exact ⟨h,d,hc,⟨rfl,rfl⟩,rfl⟩

-- connects: Panini.Certified.Tense | Panini.Certified.RootGrades | sound_complete | The two outcomes of kānac substitution preserve perfect doubling and each admits just the two realizations of ci's second initial.
-- connects: Panini.Certified.StemChanges | Panini.Whole.Dependent | sound_complete | The surviving āna participates in y formation while its inaudible l history determines the accompanying object case.
theorem sound_complete (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Reading x t w := by
  rw [run,List.mem_append,issue_iff,issue_iff,← or_and_right]
  exact and_iff_right (by cases t.1 <;> simp)

theorem progress (x : Input) : Admitted x ↔ ∃ t w, Reading x t w := by
  exact ⟨fun h => ⟨(.participle,'k'),_,h,.inl rfl,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

def grammar : Pass Input Trace String :=
  ⟨Admitted,Reading,run,sound_complete,progress⟩

theorem continues (x : Input) (h : Admitted x) (r : Route) (c : Char)
    (hc : c = 'k' ∨ c = 'c') : ((r,c),Surface r c) ∈ run x :=
  (sound_complete ..).mpr ⟨h,hc,rfl⟩

/-- Two suffix probes over finite date and fact lists. Each has two
initial trials and a single nonrecursive word and contact pass. -/
theorem bounded (x : Input) :
    (run x).length ≤ 4 ∧ ((run x).length = 4 ↔ Admitted x) := by
  by_cases h : Admitted x <;> simp [run,issue,offer_iff,initials_eq,h]

def scene : Input :=
  ⟨⟨40,30,20,⟨36,some 2⟩,[]⟩,.chandas,7,1,[(7,.principal 3 1)],.agent⟩

theorem witness :
    grammar.outputs scene =
      ["agniṃ cikyānaḥ","agniṃ cicyānaḥ","agniṃ cikye","agniṃ cicye"] := by
  rfl

theorem controls :
    run {scene with speech := .bhasa} = [] ∧
    run {scene with use := .patient} = [] ∧
    run {scene with time := {scene.time with more := [⟨38,some 2⟩]}} = [] ∧
    run {scene with facts := [(7,.incidental 3 1),(8,.principal 3 1)]} = [] ∧
    offer {scene with facts := [(7,.principal 3 1),(7,.cue 3 1)]} .participle = true ∧
    "agniṃ cikiyānaḥ" ∉ grammar.outputs scene ∧
    "agneḥ cikyānaḥ" ∉ grammar.outputs scene := by
  rw [witness]
  decide

end Panini.Whole.PerfectPast
