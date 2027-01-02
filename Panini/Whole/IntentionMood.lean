import Panini.Certified.Mood
import Panini.Certified.AgreementEndings
import Panini.Certified.Absolutives
import Panini.Certified.RootFormation
import Panini.Certified.PastStems

/-!
# From linked modal constructions to the first stem insertion

Work at one analyzed predicate. Restrict the cue groups and impediments
to its event, keeping complete pre-sandhi groups. Ordinary tense grants,
causal edges, semantic roles and event identities come from analysis.
The governor denotes a candidate dependency, checked against its content.
There is no proposed affix or preselected modal rule in the input.

Follow the readings documented in Certified.Mood for 3.3.143–160,
167–168 and 173–174. The replacements of 145, 153 and 167 have scope
over the full weaker grant. Thus an impediment that leaves only lṛṅ in
147 still suppresses ordinary lṛṭ. The optional common-agent infinitive
survives beside 159. As in Batch.B057.benediction, the use of
the whole expression as a name has its own output space. Among clausal
constructions we report the union when several analyses are supplied,
without positing precedence between unrelated grants. This is a fragment
before other interventions such as māṅ, with 157 at its local joint
grant. See in particular
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.159.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.168.htm

For the continuation supply the agreement address for an agentive use.
Record the original marked tiṅ substitute or the nonpersonal citation.
Apply the exclusive class overrides of 3.4.115–116 before using that
class for śap. The specific insertions of 3.1.33 and 43 take the slot
first, as in Whole.FutureTime for sya. Stop before gaṇa exceptions,
cli replacements, further ending changes, marker loss and phonology.
The construction of a name itself is outside this pass.
-/

namespace Panini.Whole.IntentionMood
open Batch Certified Mood

structure Clause where
  root : String
  base : Base := .verb
  sense : Sense := .other
  event : Nat := 0
  groups : List (Nat × List Word) := []
  time : Time := .unspecified
  impediments : List (Nat × Nat) := []
  ordinary : List Tense := []
  causes : List (Nat × Nat) := []
  actor : Nat := 0
  speaker : Nat := 0
  desirer : Nat := 0
  disclosedTo : Option Nat := none
  governor : Option Governor := none
  good : Bool := false
  attained : Bool := false
  nameOfWhole : Option String := none

def query (x : Clause) (a : Affix) : Query :=
  { proposed := a, base := x.base, sense := x.sense, event := x.event
    units := (x.groups.filter (fun e => e.1 == x.event)).map Prod.snd
    time := x.time, prevented := x.impediments.any (fun e => e.2 == x.event)
    ordinary := x.ordinary, causes := x.causes, actor := x.actor
    speaker := x.speaker, desirer := x.desirer, disclosedTo := x.disclosedTo
    governor := x.governor, good := x.good, attained := x.attained
    nameOfWhole := x.nameOfWhole }

theorem linked (x : Clause) (a : Affix) (u : List Word) :
    u ∈ (query x a).units ↔ (x.event,u) ∈ x.groups := by
  simp [query,List.mem_map,Prod.exists]

theorem impeded (x : Clause) (a : Affix) :
    (query x a).prevented = true ↔ ∃ c, (c,x.event) ∈ x.impediments := by
  simp [query,List.any_eq_true,Prod.exists]

def inventory : List Affix :=
  [.ling, .lot, .lrng, .tense .lat, .tense .lit, .tense .lut, .tense .lrt,
   .tense .lang, .tense .lung, .tumun, .ktic, .kta, .other]

theorem exhaustive (a : Affix) : a ∈ inventory := by
  cases a with
  | tense t => cases t <;> decide
  | _ => decide

def gather (x : Clause) (test : Query → Bool) :=
  inventory.filter (fun a => test (query x a))

theorem gather_iff (x : Clause) (test : Query → Bool) (a : Affix) :
    a ∈ gather x test ↔ test (query x a) = true := by
  rw [gather,List.mem_filter,and_iff_right (exhaustive a)]

def prefer (special ordinary : List Affix) :=
  if special.isEmpty then ordinary else special

theorem prefer_iff (xs ys : List Affix) (a : Affix) :
    a ∈ prefer xs ys ↔ a ∈ xs ∨ (a ∈ ys ∧ ¬∃ b, b ∈ xs) := by
  cases xs with
  | nil => simp [prefer]
  | cons b bs =>
    have h : ∃ t, t ∈ b :: bs := ⟨b,by simp⟩
    simp only [prefer,h,not_true_eq_false,and_false,or_false]
    rfl

def dissent (x : Clause) :=
  prefer
    (gather x (run .direct exclusiveFuture (single (.tense .lrt))) ++
     gather x (run .early jatuYad (single .ling)) ++
     gather x (pairedRule objecting))
    (gather x (run .early objecting (two .ling (.tense .lrt))))

def Special (x : Clause) (a : Affix) :=
  ExclusiveFuture (query x a) ∨ JatuYad (query x a) ∨ PairedObjection (query x a)

def Restricted (x : Clause) :=
  ((x.event,[.kim,.kila]) ∈ x.groups ∨ (x.event,[.asti]) ∈ x.groups ∨
  (x.event,[.bhavati]) ∈ x.groups ∨ (x.event,[.vidyate]) ∈ x.groups) ∨
  ((x.event,[.jatu]) ∈ x.groups ∨ (x.event,[.yad]) ∈ x.groups) ∨
  (x.event,[.yad,.ca]) ∈ x.groups ∨ (x.event,[.yatra]) ∈ x.groups

/-- A replacement is still active if prevention removes ordinary liṅ.
It suffices to exhibit its conditional alternative in that case. -/
theorem restriction (x : Clause) (a : Affix) (h : ObjectionChoices (query x a)) :
    (∃ b, Special x b) ↔ Restricted x := by
  obtain ⟨v,o,_⟩ := h
  have e : ∃ b, Early (query x b) ((query x b).proposed = .ling) := by
    by_cases k : (query x a).prevented = true ∧ (query x a).time = .future
    · exact ⟨.lrng,.inr ⟨rfl,k.1,.inr k.2⟩⟩
    · exact ⟨.ling,.inl ⟨rfl,k⟩⟩
  have verb (b : Affix) : Verb (query x b) := v
  have objection (b : Affix) : Objection (query x b) := o
  simp only [Special,ExclusiveFuture,JatuYad,PairedObjection,Paired,linked,
    verb,objection,true_and,Restricted]
  constructor
  · rintro ⟨b,⟨w,_⟩ | ⟨w,_⟩ | ⟨w,_⟩⟩
    · exact .inl w
    · exact .inr (.inl w)
    · exact .inr (.inr w)
  · obtain ⟨b,hb⟩ := e
    rintro (f | j | p)
    · exact ⟨.tense .lrt,.inl ⟨f,rfl⟩⟩
    · exact ⟨b,.inr (.inl ⟨j,hb⟩)⟩
    · exact ⟨b,.inr (.inr ⟨p,hb⟩)⟩

def Dissent (x : Clause) (a : Affix) :=
  Special x a ∨ (ObjectionChoices (query x a) ∧ ¬Restricted x)

theorem dissent_iff (x : Clause) (a : Affix) : a ∈ dissent x ↔ Dissent x a := by
  simp only [dissent,prefer_iff,List.mem_append,gather_iff,exactExclusiveFuture.iff_spec,
    exactJatuYad.iff_spec,exactPairedObjection.iff_spec,exactObjection.iff_spec,
    or_assoc,Dissent,Special]
  by_cases h : ObjectionChoices (query x a)
  · simp only [← restriction x a h,Special]
  · simp only [h,false_and]

def attitudes (x : Clause) :=
  gather x (run .early katham kathamForms) ++
  gather x (run .early kimCensure (two .ling (.tense .lrt))) ++
  gather x (pairedRule (senseIs .censure)) ++
  dissent x ++
  gather x (pairedRule (senseIs .wonder)) ++
  gather x (run .direct residual (single (.tense .lrt))) ++
  gather x (run .late assured (single .ling)) ++
  gather x (run .late confidence (single .ling)) ++
  gather x (run .late expressAssessment optionalLing) ++
  gather x (run .late causal (two .ling (.tense .lrt)))

def Attitude (x : Clause) (a : Affix) :=
  let q := query x a
  Katham q ∨ KimCensure q ∨ PairedCensure q ∨ Dissent x a ∨ PairedWonder q ∨
    Residual q ∨ Assured q ∨ Confidence q ∨ ExpressAssessment q ∨ Causal q

theorem attitudes_iff (x : Clause) (a : Affix) : a ∈ attitudes x ↔ Attitude x a := by
  simp only [attitudes,List.mem_append,gather_iff,dissent_iff,exactKatham.iff_spec,
    exactKim.iff_spec,exactPairedCensure.iff_spec,exactPairedWonder.iff_spec,
    exactResidual.iff_spec,exactAssured.iff_spec,exactConfidence.iff_spec,
    exactAssessment.iff_spec,exactCausal.iff_spec,Attitude,or_assoc]

def content (x : Clause) :=
  prefer
    (gather x (run .direct differentWish (two .ling .lot)) ++
     gather x (run .direct sharedWish (single .tumun)) ++
     gather x (run .late sharedWish (single .ling)))
    (gather x (run .late reveal (single .ling)))

def Governed (x : Clause) (a : Affix) :=
  DifferentWish (query x a) ∨ Infinitive (query x a) ∨ Restored (query x a)

def Content (x : Clause) (a : Affix) :=
  Governed x a ∨ (Reveal (query x a) ∧ ¬∃ b, Governed x b)

theorem content_iff (x : Clause) (a : Affix) : a ∈ content x ↔ Content x a := by
  simp only [content,prefer_iff,List.mem_append,gather_iff,exactDifferentWish.iff_spec,
    exactInfinitive.iff_spec,exactRestored.iff_spec,exactReveal.iff_spec,
    Content,Governed,or_assoc]

def timed (x : Clause) :=
  prefer (gather x (run .direct withYad (single .ling)))
    (gather x (run .direct timeNominal (single .tumun)))

def Timed (x : Clause) (a : Affix) :=
  TimeLing (query x a) ∨ (TimeInfinitive (query x a) ∧
    ¬∃ u, (x.event,u) ∈ x.groups ∧ .yad ∈ u)

theorem timed_iff (x : Clause) (a : Affix) : a ∈ timed x ↔ Timed x a := by
  simp only [timed,prefer_iff,gather_iff,exactTimeLing.iff_spec,
    exactTimeInfinitive.iff_spec,Timed]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨h,n⟩
    refine ⟨h,?_⟩
    rintro ⟨u,m,w⟩
    exact n ⟨.ling,h.1,h.2.1,⟨u,(linked x .ling u).mpr m,w⟩,rfl⟩
  · rintro ⟨h,n⟩
    refine ⟨h,?_⟩
    rintro ⟨b,_,_,⟨u,m,w⟩,_⟩
    exact n ⟨u,(linked x b u).mp m,w⟩

def wishes (x : Clause) :=
  content x ++ gather x (run .direct presentWish (two .ling (.tense .lat))) ++
  timed x ++ gather x (run .direct blessing (two .ling .lot))

def Wish (x : Clause) (a : Affix) :=
  let q := query x a
  Content x a ∨ PresentWish q ∨ Timed x a ∨ Benediction q

theorem wishes_iff (x : Clause) (a : Affix) : a ∈ wishes x ↔ Wish x a := by
  simp only [wishes,List.mem_append,content_iff,timed_iff,gather_iff,
    exactPresentWish.iff_spec,exactBenediction.iff_spec,
    Wish,or_assoc]

/-- Canonical inventory order collapses coincident grants. -/
def select (x : Clause) :=
  let offered := if x.nameOfWhole.isSome then
      gather x (run .direct nameBlessing (two .ktic .kta))
    else attitudes x ++ wishes x
  inventory.filter fun a => decide (a ∈ offered)

def Licensed (x : Clause) (a : Affix) :=
  (x.nameOfWhole = none ∧ (Attitude x a ∨ Wish x a)) ∨ NameBlessing (query x a)

theorem select_iff (x : Clause) (a : Affix) : a ∈ select x ↔ Licensed x a := by
  have use : (query x a).nameOfWhole = x.nameOfWhole := rfl
  cases e : x.nameOfWhole <;>
    simp [select,e,exhaustive,gather_iff,exactNameBlessing.iff_spec,
      attitudes_iff,wishes_iff,Licensed,NameBlessing,use]

theorem unique (x : Clause) : (select x).Nodup :=
  List.Pairwise.filter _ (show inventory.Nodup by decide)

/-! ## Read the actual ending and competing class designations -/

def mode : Affix → Option Absolutives.Mode
  | .ling => some .ling
  | .lot => some .lot
  | .lrng => some .lrng
  | .tense .lat => some .lat
  | .tense .lit => some .lit
  | .tense .lut => some .lut
  | .tense .lrt => some .lrt
  | .tense .lang => some .lang
  | .tense .lung => some .lung
  | _ => none

def cellMode (x : Clause) : Option Absolutives.Mode → AgreementEndings.Mode
  | some .ling => if blessing (query x .ling) then .wish else .ling
  | some .lot => .lot
  | some .lrng => .lrng
  | some .lat => .lat
  | some .lit => .lit
  | some .lut => .lut
  | some .lrt => .lrt
  | some .lang => .lang
  | some .lung => .lung
  | some .letVedic => .letV
  | none => .outside

def cell (x : Clause) (s : B063.Slot) (a : Affix) : AgreementEndings.Cell :=
  ⟨cellMode x (mode a),
    match s.pada with | .parasmai => .para | .atmane => .atma,
    match s.person with | .third => .prathama | .second => .madhyama | .first => .uttama,
    match s.count with | .sg => .sg | .du => .du | .pl => .pl⟩

def citations (x : Clause) (s : B063.Slot) (a : Affix) :=
  AgreementEndings.assign (cell x s a) ++
    match a with
    | .tumun => ["tumun"]
    | .ktic => ["ktic"]
    | .kta => ["kta"]
    | _ => []

def Cited (x : Clause) (s : B063.Slot) (a : Affix) (w : String) :=
  (∃ m, mode a = some m ∧ B018.tingNames.toList[(cell x s a).index]? = some w) ∨
  (a = .tumun ∧ w = "tumun") ∨ (a = .ktic ∧ w = "ktic") ∨ (a = .kta ∧ w = "kta")

theorem citations_iff (x : Clause) (s : B063.Slot) (a : Affix) (w : String) :
    w ∈ citations x s a ↔ Cited x s a w := by
  have h : (cell x s a).mode ≠ .outside ↔ ∃ m, mode a = some m := by
    change cellMode x (mode a) ≠ .outside ↔ _
    cases mode a with
    | none => simp [cellMode]
    | some m => cases m <;> simp [cellMode] <;> split <;> simp
  unfold citations
  rw [List.mem_append,
    ← AgreementEndings.test_iff AgreementEndings.assign ⟨cell x s a,w⟩,
    AgreementEndings.exactTing.iff_spec,AgreementEndings.assignment]
  simp only [h,Cited,exists_and_right]
  apply or_congr Iff.rfl
  cases a <;> simp

def markers (x : Clause) (s : B063.Slot) (a : Affix) : List Char :=
  match a with
  | .tumun => ['u','n']
  | .ktic => ['k','c']
  | .kta => ['k']
  | _ =>
    let c := cell x s a
    (B061.basic c.row c.slot).rightIt.toList

def designation (x : Clause) (s : B063.Slot) (a : Affix) (c : B063.Class) :
    Absolutives.Designation :=
  { basis := .dhatoh, personal := (mode a).map (fun m => (m,s))
    markers := markers x s a
    use := if blessing (query x a) then .blessing else .other, out := [c] }

def classify (x : Clause) (s : B063.Slot) (a : Affix) : Option B063.Class :=
  let d := designation x s a .ardhadhatuka
  if Absolutives.overrideAt .lit d || Absolutives.benediction d then some .ardhadhatuka
  else if Absolutives.assigns (designation x s a .sarvadhatuka) .sarvadhatuka
  then some .sarvadhatuka
  else if Absolutives.assigns d .ardhadhatuka then some .ardhadhatuka
  else none

def Bless (x : Clause) :=
  x.sense = .desire ∧ x.good = true ∧ x.attained = false

def Regular (x : Clause) (a : Affix) :=
  (∃ m, mode a = some m) ∧ a ≠ .tense .lit ∧ ¬(a = .ling ∧ Bless x)

def Effective (x : Clause) (a : Affix) (c : B063.Class) :=
  (Regular x a ∧ c = .sarvadhatuka) ∨ (¬Regular x a ∧ c = .ardhadhatuka)

theorem blessed (x : Clause) (a : Affix) :
    blessing (query x a) = true ↔ Bless x := by
  simp [blessing,senseIs,query,Bless,and_assoc]

theorem noShiMarker (x : Clause) (s : B063.Slot) (a : Affix) (h : mode a = none) :
    'ś' ∉ markers x s a := by
  cases a with
  | tense t => cases t <;> contradiction
  | other =>
    rcases s with ⟨d,p,n⟩
    cases d <;> cases p <;> cases n <;> exact of_decide_eq_true rfl
  | _ => first | contradiction | exact of_decide_eq_true rfl

theorem class_iff (x : Clause) (s : B063.Slot) (a : Affix) (c : B063.Class) :
    classify x s a = some c ↔ Effective x a c := by
  have perfect : Absolutives.overrideAt .lit (designation x s a .ardhadhatuka) = true ↔
      a = .tense .lit := by
    rw [Absolutives.exactPerfect.iff_spec]
    cases a with
    | tense t => cases t <;> simp [Absolutives.Override,designation,mode]
    | _ => simp [Absolutives.Override,designation,mode]
  have wish : Absolutives.benediction (designation x s a .ardhadhatuka) = true ↔
      a = .ling ∧ Bless x := by
    rw [Absolutives.exactBenediction.iff_spec]
    cases a with
    | tense t => cases t <;> simp [Absolutives.BenedictionSpec,Absolutives.Override,designation,mode]
    | _ => simp [Absolutives.BenedictionSpec,Absolutives.Override,designation,mode,blessed]
  have initial :
      Absolutives.assigns (designation x s a .sarvadhatuka) .sarvadhatuka = true ↔
      ∃ m, mode a = some m := by
    refine (Absolutives.exactSarva.iff_spec (designation x s a .sarvadhatuka)).trans ?_
    cases h : mode a with
    | none => simp [Absolutives.SarvaSpec,designation,h,noShiMarker x s a h]
    | some m => simp [Absolutives.SarvaSpec,designation,h]
  have rest :
      Absolutives.assigns (designation x s a .ardhadhatuka) .ardhadhatuka = true ↔
      mode a = none := by
    refine (Absolutives.exactRemainder.iff_spec (designation x s a .ardhadhatuka)).trans ?_
    cases h : mode a with
    | none => simp [Absolutives.RemainderSpec,designation,h,noShiMarker x s a h]
    | some m => simp [Absolutives.RemainderSpec,designation,h]
  unfold classify
  dsimp only
  unfold Effective Regular
  split
  · rename_i over
    rw [Bool.or_eq_true,perfect,wish] at over
    rcases over with l | w
    · simp [l] <;> exact eq_comm
    · simp [w.1,w.2] <;> exact eq_comm
  · rename_i no
    rw [Bool.or_eq_true,perfect,wish] at no
    obtain ⟨l,w⟩ := not_or.mp no
    split
    · rename_i h
      simp [(initial.mp h),l,w] <;> exact eq_comm
    · rename_i h
      rw [initial] at h
      have hm : mode a = none := by
        cases e : mode a
        · rfl
        · exact False.elim (h ⟨_,e⟩)
      rw [if_pos (rest.mpr hm)]
      simp [hm] <;> exact eq_comm

/-! ## Competing stem insertions -/

theorem prerequisites (x : Clause) (a : Affix) (h : Licensed x a) :
    x.base ≠ .nominal ∧ a ≠ .other := by
  have expand : (query x a).proposed = a := rfl
  have root : (query x a).base = x.base := rfl
  constructor
  · intro hn
    have nv : ¬Verb (query x a) := by simp [Verb,root,hn]
    simp only [Licensed,Attitude,Dissent,Special,Wish,Content,Governed,Timed,
      Katham,KimCensure,PairedCensure,ObjectionChoices,ExclusiveFuture,JatuYad,
      PairedObjection,PairedWonder,Residual,Assured,Confidence,ExpressAssessment,
      Causal,DifferentWish,Infinitive,Restored,Reveal,PresentWish,TimeLing,
      TimeInfinitive,Benediction,NameBlessing,nv,root,hn,false_and,false_or] at h
    simp at h
  · rintro rfl
    simp [Licensed,Attitude,Dissent,Special,Wish,Content,Governed,Timed,
      Katham,KimCensure,PairedCensure,ObjectionChoices,ExclusiveFuture,JatuYad,
      PairedObjection,PairedWonder,Residual,Assured,Confidence,ExpressAssessment,
      Causal,DifferentWish,Infinitive,Restored,Reveal,PresentWish,TimeLing,
      TimeInfinitive,Benediction,NameBlessing,Early,Late,Temporal,expand] at h

def frame (x : Clause) (a : Affix) : RootFormation.Frame :=
  ⟨⟨x.root,[]⟩,x.base != .nominal,
    match a with
    | .tense .lat => .lat
    | .tense .lit => .lit
    | .tense .lut => .lut
    | .tense .lrt => .lrt
    | .tense .lang => .lan
    | .tense .lung => .lun
    | .ling => .lin
    | .lot => .lot
    | .lrng => .lrn
    | _ => .other⟩

def prospective (x : Clause) (a : Affix) (g : RootFormation.Insert) :=
  RootFormation.run RootFormation.future
    ⟨frame x a,RootFormation.between (frame x a) g⟩

theorem prospective_iff (x : Clause) (a : Affix) (g : RootFormation.Insert)
    (v : x.base ≠ .nominal) :
    prospective x a g = true ↔
    ((a = .tense .lrt ∨ a = .lrng) ∧ g = .sya) ∨ (a = .tense .lut ∧ g = .tasi) := by
  rw [prospective,RootFormation.exactFuture.iff_spec]
  cases a with
  | tense t =>
    cases t <;> simp [RootFormation.futureSpec,RootFormation.Verbal,RootFormation.between,frame,v]
  | _ => simp [RootFormation.futureSpec,RootFormation.Verbal,RootFormation.between,frame,v]

def stemSite (x : Clause) (s : B063.Slot) (a : Affix) (w : String) (c : B063.Class) :
    PastStems.Input :=
  { root := .lex x.root, current := none, sarva := c == .sarvadhatuka
    next := if a = .tense .lung then
      .lung (if s.pada = .parasmai then .para else .middle)
        (match s.person with | .first => .first | .second => .second | .third => .third)
        (match s.count with | .sg => .sg | .du => .du | .pl => .pl)
      else .other w }

def aorist (q : PastStems.Input) :=
  PastStems.run PastStems.cli (PastStems.trial q .cli)

def thematic (q : PastStems.Input) :=
  PastStems.run PastStems.sap (PastStems.trial q .sap)

theorem aorist_iff (x : Clause) (s : B063.Slot) (a : Affix) (w : String) (c : B063.Class) :
    aorist (stemSite x s a w c) = true ↔ a = .tense .lung := by
  rw [aorist,PastStems.exactCli.iff_spec,PastStems.Cli]
  have g : PastStems.Gives (PastStems.trial (stemSite x s a w c) .cli) .cli :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have h : (PastStems.trial (stemSite x s a w c) .cli).x.current = none := rfl
  rw [and_iff_left (And.intro h g),← PastStems.lung_iff]
  by_cases h : a = .tense .lung <;> simp [PastStems.trial,stemSite,h,PastStems.isLung]

theorem thematic_iff (x : Clause) (s : B063.Slot) (a : Affix) (w : String) (c : B063.Class) :
    thematic (stemSite x s a w c) = true ↔ c = .sarvadhatuka := by
  rw [thematic,PastStems.exactSap.iff_spec,PastStems.Sap]
  have g : PastStems.Gives (PastStems.trial (stemSite x s a w c) .sap) .sap :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have agent : PastStems.Agent (PastStems.trial (stemSite x s a w c) .sap).x := .inl rfl
  have empty : (PastStems.trial (stemSite x s a w c) .sap).x.current = none := rfl
  rw [and_iff_left g,PastStems.Stem,and_iff_left agent,PastStems.Vacant,
    and_iff_left empty]
  exact beq_iff_eq

inductive Sign where
  | sya | tasi | cli | sap | direct
  deriving DecidableEq

def insert (x : Clause) (s : B063.Slot) (a : Affix) (w : String) (c : B063.Class) : Sign :=
  if prospective x a .sya then .sya
  else if prospective x a .tasi then .tasi
  else if aorist (stemSite x s a w c) then .cli
  else if thematic (stemSite x s a w c) then .sap
  else .direct

def Free (a : Affix) :=
  a ≠ .tense .lrt ∧ a ≠ .lrng ∧ a ≠ .tense .lut ∧ a ≠ .tense .lung

def Inserted (a : Affix) (c : B063.Class) : Sign → Prop
  | .sya => a = .tense .lrt ∨ a = .lrng
  | .tasi => a = .tense .lut
  | .cli => a = .tense .lung
  | .sap => Free a ∧ c = .sarvadhatuka
  | .direct => Free a ∧ c = .ardhadhatuka

-- connects: Panini.Certified.RootFormation | Panini.Certified.PastStems | insert_iff | An agent ending licenses śap only at the position left open by the prospective and aorist insertions.
theorem insert_iff (x : Clause) (s : B063.Slot) (a : Affix) (w : String) (c : B063.Class)
    (g : Sign) (v : x.base ≠ .nominal) :
    insert x s a w c = g ↔ Inserted a c g := by
  simp only [insert,prospective_iff x a _ v,aorist_iff,thematic_iff]
  cases a with
  | tense t => cases t <;> cases c <;> cases g <;> simp [Inserted,Free]
  | _ => cases c <;> cases g <;> simp [Inserted,Free]

structure Output where
  affix : Affix
  citation : String
  cls : B063.Class
  sign : Sign
  deriving DecidableEq

def forms (x : Clause) (s : B063.Slot) : List Output :=
  (select x).flatMap fun a =>
    (citations x s a).flatMap fun w =>
      (classify x s a).toList.map fun c => ⟨a,w,c,insert x s a w c⟩

def Derives (x : Clause) (s : B063.Slot) (o : Output) :=
  Licensed x o.affix ∧ Cited x s o.affix o.citation ∧
    Effective x o.affix o.cls ∧ Inserted o.affix o.cls o.sign

-- connects: Panini.Certified.Mood | Panini.Certified.Absolutives | sound_complete | A blessing supplies the exclusive liṅ reclassification. Its loṭ alternative still supports śap and the naming alternatives take no tiṅ.
-- connects: Panini.Certified.Mood | Panini.Certified.RootFormation | sound_complete | The surviving lṛṭ and lṛṅ grants enter the same sya slot after the objection and wish replacements.
theorem sound_complete (x : Clause) (s : B063.Slot) (o : Output) :
    o ∈ forms x s ↔ Derives x s o := by
  rcases o with ⟨a,w,c,g⟩
  simp only [forms,List.mem_flatMap,List.mem_map,Option.mem_toList,Option.mem_def,
    select_iff,citations_iff,class_iff,Output.mk.injEq,Derives]
  constructor
  · rintro ⟨_,h,_,hw,_,hc,rfl,rfl,rfl,rfl⟩
    exact ⟨h,hw,hc,(insert_iff x s _ _ _ _ (prerequisites x _ h).1).mp rfl⟩
  · rintro ⟨h,hw,hc,hg⟩
    exact ⟨a,h,w,hw,c,hc,rfl,rfl,rfl,(insert_iff x s a w c g (prerequisites x a h).1).mpr hg⟩

theorem continuation (x : Clause) (s : B063.Slot) (a : Affix) :
    (∃ w c g, Output.mk a w c g ∈ forms x s) ↔ Licensed x a := by
  constructor
  · rintro ⟨w,c,g,h⟩
    exact ((sound_complete x s _).mp h).1
  intro h
  obtain ⟨v,ne⟩ := prerequisites x a h
  have citation : ∃ w, Cited x s a w := by
    cases hm : mode a with
    | some m => exact ⟨_,.inl ⟨m,hm,AgreementEndings.indexed (cell x s a)⟩⟩
    | none =>
      cases a with
      | tense t => cases t <;> contradiction
      | _ => first | contradiction | simp [Cited]
  have cls : ∃ c, Effective x a c := by
    by_cases k : Regular x a
    · exact ⟨_,.inl ⟨k,rfl⟩⟩
    · exact ⟨_,.inr ⟨k,rfl⟩⟩
  obtain ⟨w,hw⟩ := citation
  obtain ⟨c,hc⟩ := cls
  exact ⟨w,c,insert x s a w c,(sound_complete x s _).mpr
    ⟨h,hw,hc,(insert_iff x s a w c _ v).mp rfl⟩⟩

/-- Recover the possible modal origins when all but the sya insertion
has been forgotten, including the case of simultaneous grants. -/
theorem recover_sya (x : Clause) (s : B063.Slot) (a : Affix) :
    (∃ w c, Output.mk a w c .sya ∈ forms x s) ↔
    Licensed x a ∧ (a = .tense .lrt ∨ a = .lrng) := by
  constructor
  · rintro ⟨w,c,h⟩
    obtain ⟨ha,_,_,hg⟩ := (sound_complete x s _).mp h
    exact ⟨ha,hg⟩
  · rintro ⟨ha,hg⟩
    obtain ⟨w,c,g,h⟩ := (continuation x s _).mpr ha
    obtain ⟨_,hw,hc,_⟩ := (sound_complete x s _).mp h
    exact ⟨w,c,(sound_complete x s _).mpr ⟨ha,hw,hc,hg⟩⟩

def InterruptedAt (x : Clause) :=
  (∃ c, (c,x.event) ∈ x.impediments) ∧ (x.time = .past ∨ x.time = .future)

/-- An infinitive supported here forces the identity of the two agents.
Only the finite alternative is sensitive to an impediment. -/
theorem common_content (x : Clause) (h : .tumun ∈ content x) (a : Affix) :
    a ∈ content x ↔
      a = .tumun ∨ (a = .ling ∧ ¬InterruptedAt x) ∨ (a = .lrng ∧ InterruptedAt x) := by
  rw [content_iff] at h ⊢
  have ht : Infinitive (query x .tumun) := by
    have e : (query x .tumun).proposed = .tumun := rfl
    simpa [Content,Governed,DifferentWish,Restored,Reveal,Late,e] using h
  have someGrant : ∃ b, Governed x b := ⟨.tumun,.inr (.inl ht)⟩
  have otherAgent : ¬DifferentWish (query x a) := by
    obtain ⟨g,hg,_,_,same⟩ := ht.2.1
    rintro ⟨_,⟨f,hf,_,_,diff,_⟩,_⟩
    have eq : f = g := Option.some.inj (hf.symm.trans hg)
    subst f
    exact diff same
  have blocked : Interrupted (query x a) ↔ InterruptedAt x := by
    rw [Interrupted,impeded]
    rfl
  have v : Verb (query x a) := ht.1
  have k : Common (query x a) := ht.2.1
  have e : (query x a).proposed = a := rfl
  simp only [Content,someGrant,not_true_eq_false,and_false,or_false]
  simp only [Governed,otherAgent,false_or,Infinitive,Restored,Late,v,k,true_and,e,blocked]

/-- Follow the shared-agent grant all the way to its finite and
nonfinite stem positions. Exclusion of loṭ concerns this dependency
alone, since an independent blessing could itself grant loṭ. -/
theorem shared_paths (x : Clause) (s : B063.Slot) (h : .tumun ∈ content x)
    (clause : x.nameOfWhole = none) (ordinary : ¬Bless x) :
    .lot ∉ content x ∧
    Output.mk .tumun "tumun" .ardhadhatuka .direct ∈ forms x s ∧
    (InterruptedAt x → Output.mk .lrng (cell x s .lrng).name .sarvadhatuka .sya ∈ forms x s) ∧
    (¬InterruptedAt x → Output.mk .ling (cell x s .ling).name .sarvadhatuka .sap ∈ forms x s) := by
  have usable (a : Affix) (k : a ∈ content x) : Licensed x a :=
    .inl ⟨clause,.inr (.inl ((content_iff _ _).mp k))⟩
  refine ⟨?_,(sound_complete x s _).mpr ?_,?_,?_⟩
  · simp [common_content x h]
  · exact ⟨usable _ h,.inr (.inl ⟨rfl,rfl⟩),.inr ⟨by simp [Regular,mode],rfl⟩,
      by simp [Inserted,Free]⟩
  · intro i
    apply (sound_complete x s _).mpr
    refine ⟨usable _ ((common_content x h _).mpr (.inr (.inr ⟨rfl,i⟩))),
      .inl ⟨.lrng,rfl,AgreementEndings.indexed _⟩,
      .inl ⟨by simp [Regular,mode],rfl⟩,.inr rfl⟩
  · intro i
    apply (sound_complete x s _).mpr
    refine ⟨usable _ ((common_content x h _).mpr (.inr (.inl ⟨rfl,i⟩))),
      .inl ⟨.ling,rfl,AgreementEndings.indexed _⟩,
      .inl ⟨by simp [Regular,mode,ordinary],rfl⟩,by simp [Inserted,Free]⟩

/-! ## Contrasts at one occurrence
The tests adapt the cue, dependency and naming analyses in
Certified.Mood, Batch.B056 and Batch.B057. The strings in the
output are pre-deletion citations, including the markers. -/

private def third : B063.Slot := ⟨.parasmai,.third,.sg⟩

private def dispute : Clause :=
  {root := "pac",sense := .disbelief, time := .future,
   event := 7,groups := [(7,[.yad,.ca]),(3,[.kim,.kila])],impediments := [(4,7)]}

theorem prevented_objection :
    forms dispute third = [⟨.lrng,"tip",.sarvadhatuka,.sya⟩] := by decide

theorem objection_alternatives :
    select {dispute with groups := [(7,[.jatu])],time := .past} = [.ling,.lrng] ∧
    select {dispute with groups := [(7,[.kim,.kila])]} = [.tense .lrt] ∧
    select {dispute with groups := [(7,[.kim]),(7,[.kila])],impediments := []} =
      [.ling,.tense .lrt] := by decide

private def censure : Clause :=
  {root := "pac",sense := .censure,groups := [(0,[.katham])],
   time := .past,ordinary := [.lit,.lung]}

theorem censure_origins :
    forms censure third =
      [⟨.ling,"tip",.sarvadhatuka,.sap⟩,⟨.tense .lat,"tip",.sarvadhatuka,.sap⟩,
       ⟨.tense .lit,"tip",.ardhadhatuka,.direct⟩,⟨.tense .lung,"tip",.sarvadhatuka,.cli⟩] ∧
    select {censure with groups := [(0,[.declined .katama 19])]} = [.ling,.tense .lrt] ∧
    select {censure with groups := [(0,[.yatra])]} = [.ling] := by decide

private def wonder : Clause :=
  {root := "pac",sense := .wonder,groups := [(0,[.yad,.ca])],
   time := .past,impediments := [(1,0)]}

theorem past_boundary :
    select wonder = [.ling,.lrng] ∧
    select {wonder with groups := [(0,[.yad]),(0,[.ca])]} = [.tense .lrt] ∧
    select {wonder with groups := [(0,[.yadi])]} = [] ∧
    select {wonder with sense := .assurance,groups := [(0,[.api])]} = [.lrng] := by decide

private def disclosure : Clause :=
  {root := "pac",sense := .desire,actor := 2,disclosedTo := some 2,event := 4,
   time := .future,impediments := [(1,4)]}

theorem actor_contrast :
    select disclosure = [.lrng] ∧
    select {disclosure with governor := some ⟨.wishVerb,0,4,some 2⟩} = [.ling,.lot] ∧
    select {disclosure with governor := some ⟨.wishVerb,2,4,none⟩} = [.lrng,.tumun] ∧
    select {disclosure with groups := [(4,[.kaccit])],governor := some ⟨.wishVerb,2,5,none⟩} = [] ∧
    select {root := "iṣ",base := .wishVerb,time := .present} = [.ling,.tense .lat] := by
  decide

theorem causal_overlap :
    select {root := "pac",time := .future,causes := [(2,0)]} = [.ling,.tense .lrt] ∧
    select {root := "pac",time := .future,causes := [(0,2)],sense := .intolerance} =
      [.ling,.tense .lrt] ∧
    select {root := "pac",time := .future,causes := [(1,2)]} = [] := by decide

theorem linked_yad :
    forms {root := "pac",sense := .dueTime,groups := [(0,[.vela]),(0,[.yadi]),(1,[.yad])]} third =
      [⟨.tumun,"tumun",.ardhadhatuka,.direct⟩] ∧
    forms {root := "pac",sense := .dueTime,groups := [(0,[.vela]),(0,[.yad])]} third =
      [⟨.ling,"tip",.sarvadhatuka,.sap⟩] := by decide

private def blessingUse : Clause := {root := "bhū",sense := .desire,good := true}

theorem name_or_predicate :
    forms blessingUse third =
      [⟨.ling,"tip",.ardhadhatuka,.direct⟩,⟨.lot,"tip",.sarvadhatuka,.sap⟩] ∧
    forms {blessingUse with nameOfWhole := some "bhūti"} third =
      [⟨.ktic,"ktic",.ardhadhatuka,.direct⟩,⟨.kta,"kta",.ardhadhatuka,.direct⟩] ∧
    forms {blessingUse with attained := true,nameOfWhole := some "bhūti"} third = [] := by
  decide

end Panini.Whole.IntentionMood
