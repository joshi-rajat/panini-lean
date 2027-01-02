import Panini.Certified.FutureActions
import Panini.Certified.Mood

/-!
# Which affix survives on this occurrence?

The unit of analysis is a dhātu with a token number. We stop at marked
affixes, before personal endings and phonology. Linked words, intentions,
lexical senses, agreement, and ordinary nominal licenses are input analyses.
A failed check rules out a derivation in the indicated construction only.

For a forecast use the ordinary day contrast without the separate vetoes
of 3.3.135–138, signals of an order or lamentation. The certainty reading
requires laṭ. The three optional grounds can coincide and all preserve
the same regular choice. We make no claim about conflicts between certainty
and an independently optional construction. Hope is considered separately
from these particles. For the transmitted present and general past we take
just their ordinary finite representatives laṭ and luṅ, without introducing
an earlier-day or unseen-event analysis. In the sat contrast we compare
finite expressions in free position with replacements of lṛṭ only, leaving
present participles outside the question.

See the readings in Certified.FutureActions, especially its notes on 3.3.4,
10–15, 131–134 and 3.4.1, and the comparisons in Derivation.FutureSpeech
and Derivation.NearTime. The commentaries for the two sections are
[Kāśikā III.3](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/)
and [Kāśikā III.4](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/).
-/

namespace Panini.Whole.Prospective
open Certified.FutureActions
open Certified

def probe {α : Type} (s : Host) (x : α) (a : Act) : Query α := ⟨s,x,s,a⟩

def calendar (s : Host) (t : Clock) : List String :=
  if check subsequentDay (probe s t (.grant "luṭ")) then ["luṭ"]
  else if check generalFuture (probe s t (.grant "lṛṭ")) then ["lṛṭ"] else []

def Regular (t : Clock) (a : String) :=
  LaterDay t ∧ a = "luṭ" ∨ Future t ∧ ¬LaterDay t ∧ a = "lṛṭ"

theorem calendar_iff (s : Host) (t : Clock) (a : String) :
    a ∈ calendar s t ↔ Regular t a := by
  unfold calendar
  split
  · rename_i h
    have day := (exactSubsequentDay.iff_spec _).mp h |>.2.1
    change LaterDay t at day
    simp [Regular,day]
  · rename_i h
    rw [exactSubsequentDay.iff_spec] at h
    simp [SubsequentDay,fixed,probe] at h
    simp [Regular,h,List.mem_ite_nil_right,exactGeneralFuture.iff_spec,
      GeneralFuture,fixed,probe]

def certain (c : Context) :=
  .certainty "yāvat" ∈ c.words ∨ .certainty "purā" ∈ c.words

def optional (c : Context) :=
  (.particle "kadā" ∈ c.words ∨ .particle "karhi" ∈ c.words) ∨
  ((∃ t, .seeks t ∈ c.links) ∧ (.declined "kim" ∈ c.words ∨
    .declined "katara" ∈ c.words ∨ .declined "katama" ∈ c.words)) ∨
  ∃ t, .seeks t ∈ c.links ∧ .benefitFrom t ∈ c.links

def offersLat (s : Host) (c : Context) (a : Act) :=
  check kada (probe s c a) || check desires (probe s c a) ||
    check benefits (probe s c a)

theorem offers_iff (s : Host) (c : Context) (a : Act) :
    offersLat s c a = true ↔ Future c.whenAt ∧ optional c ∧
      (a = .grant "laṭ" ∨ a = .pass) := by
  simp only [offersLat,Bool.or_eq_true,exactKada.iff_spec,exactDesires.iff_spec,
    exactBenefits.iff_spec,Kada,Desires,Benefits,fixed,LatOrOrdinary,probe,optional]
  by_cases g : a = .grant "laṭ" ∨ a = .pass <;>
    simp only [g,and_false,and_true,true_and,false_or,← and_or_left,or_assoc]

/-- Passing reopens the calendar calculation even on a mixed forecast. -/
def predict (s : Host) (c : Context) :=
  if check yavat (probe s c (.grant "laṭ")) then ["laṭ"]
  else if offersLat s c (.grant "laṭ") then
    "laṭ" :: (if offersLat s c .pass then calendar s c.whenAt else [])
  else calendar s c.whenAt

def Prediction (c : Context) (a : String) :=
  (Future c.whenAt ∧ (certain c ∨ optional c) ∧ a = "laṭ") ∨
  (¬certain c ∧ Regular c.whenAt a)

theorem predict_iff (s : Host) (c : Context) (a : String) :
    a ∈ predict s c ↔ Prediction c a := by
  have force : check yavat (probe s c (.grant "laṭ")) = true ↔
      Future c.whenAt ∧ certain c := by
    rw [exactYavat.iff_spec]
    simp [Yavat,fixed,probe,certain]
  by_cases f : Future c.whenAt
  · by_cases h : certain c <;>
      simp [predict,force,f,h,Prediction]
    by_cases o : optional c
    · have g := (offers_iff s c (.grant "laṭ")).mpr ⟨f,o,.inl rfl⟩
      have p := (offers_iff s c .pass).mpr ⟨f,o,.inr rfl⟩
      simp [g,p,o,calendar_iff]
    · have n : offersLat s c (.grant "laṭ") ≠ true :=
        fun ha => o ((offers_iff ..).mp ha).2.1
      simp [n,o,calendar_iff]
  · have n : ¬LaterDay c.whenAt := fun h => f h.1
    simp [predict,force,f,offers_iff,Prediction,calendar_iff,Regular,n]

structure Syntax where
  cases : List Vibhakti := []
  uses : List Use := []
  pada : Pada

def part (y : Syntax) (a : String) : Participle := ⟨a,y.cases,y.uses⟩

def participle (p : Pada) : String :=
  match p with
  | .parasmai => "śatṛ"
  | .atmane => "śānac"

def expand (s : Host) (y : Syntax) (a : String) : List String :=
  (if check futureSat (probe s (part y a) (.replace a (participle y.pada)))
    then [participle y.pada] else []) ++
  (if (if a = "lṛṭ" then check futureSat (probe s (part y a) .pass)
    else !compulsory (part y a)) then [a] else [])

def Fits (y : Syntax) (a b : String) :=
  (a = "lṛṭ" ∧ b = participle y.pada) ∨ (FreeUse (part y a) ∧ b = a)

theorem expand_iff (s : Host) (y : Syntax) (a b : String) :
    b ∈ expand s y a ↔ Fits y a b := by
  by_cases h : a = "lṛṭ"
  · cases p : y.pada <;>
      simp [expand,h,exactFutureSat.iff_spec,FutureSat,probe,fixed,Fits,
        p,participle,part,List.mem_ite_nil_right]
  · simp only [expand,if_neg h,List.mem_append,List.mem_ite_nil_right,
      exactFutureSat.iff_spec,free_iff]
    simp [FutureSat,probe,fixed,Fits,h,part]

def InPosition (y : Syntax) (P : String → Prop) (b : String) :=
  (P "lṛṭ" ∧ b = participle y.pada) ∨ (P b ∧ FreeUse (part y b))

theorem position_iff {s : Host} {xs : List String} {P : String → Prop}
    (h : ∀ a, a ∈ xs ↔ P a) (y : Syntax) (b : String) :
    b ∈ xs.flatMap (expand s y) ↔ InPosition y P b := by
  simp only [List.mem_flatMap,h,expand_iff,Fits,InPosition]
  constructor
  · rintro ⟨a,ha,⟨rfl,hb⟩|⟨hf,rfl⟩⟩
    · exact .inl ⟨ha,hb⟩
    · exact .inr ⟨ha,hf⟩
  · rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
    · exact ⟨_,h₁,.inl ⟨rfl,h₂⟩⟩
    · exact ⟨_,h₁,.inr ⟨h₂,rfl⟩⟩

theorem forecast_iff (s : Host) (c : Context) (y : Syntax) (b : String) :
    b ∈ (predict s c).flatMap (expand s y) ↔ InPosition y (Prediction c) b :=
  position_iff (predict_iff s c) y b

/-! ## Hope, proximity and precedence

The clipping to future time here is intentional. A past clause can also
be close, but proximity alone does not enter it in a forecast. -/

def Spoken (w : Wish) :=
  Future w.time ∧ ∃ t, HopeFor w t ∧ ∃ v, .hope v t ∈ w.words

def Swift (w : Wish) := Hope w ∧ ∃ v, .speed v ∈ w.words

def Close (t : Clock) (r : Nat) :=
  ∀ i ∈ times t, ∃ n, finish i = some n ∧ t.now - i.first ≤ r ∧ n - t.now ≤ r

def alternatives (s : Host) (w : Wish) (r : Nat) :=
  calendar s w.time ++
    (if check transfer (probe s w .asGeneralPast) then ["luṅ"] else []) ++
    (if check transfer (probe s w .asPresent) ||
        (future w.time && check nearNow (probe s ⟨w.time,r⟩ .asPresent))
      then ["laṭ"] else [])

def Alternatives (w : Wish) (r : Nat) (b : String) :=
  Regular w.time b ∨ (Hope w ∧ b = "luṅ") ∨
  ((Hope w ∨ Future w.time ∧ Close w.time r) ∧ b = "laṭ")

theorem alternatives_iff (s : Host) (w : Wish) (r : Nat) (b : String) :
    b ∈ alternatives s w r ↔ Alternatives w r b := by
  simp only [alternatives,List.mem_append,List.mem_ite_nil_right,calendar_iff,
    Bool.or_eq_true,Bool.and_eq_true,exactTransfer.iff_spec,exactNearNow.iff_spec,
    future_iff,Transfer,NearNow,fixed,probe,Alternatives,Close]
  by_cases f : Future w.time <;> simp [f,or_assoc]

def hopesFor (s : Host) (w : Wish) (r : Nat) :=
  if check voiced (probe s w (.grant "liṅ")) then ["liṅ"]
  else if check rapid (probe s w (.grant "lṛṭ")) then ["lṛṭ"]
  else alternatives s w r

def Expect (w : Wish) (r : Nat) (a : String) :=
  (Spoken w ∧ a = "liṅ") ∨
  (¬Spoken w ∧ Swift w ∧ a = "lṛṭ") ∨
  (¬Spoken w ∧ ¬Swift w ∧ Alternatives w r a)

theorem hopesFor_iff (s : Host) (w : Wish) (r : Nat) (a : String) :
    a ∈ hopesFor s w r ↔ Expect w r a := by
  have v : check voiced (probe s w (.grant "liṅ")) = true ↔ Spoken w := by
    rw [exactVoiced.iff_spec]
    simp [Voiced,fixed,probe,Spoken]
  have q : check rapid (probe s w (.grant "lṛṭ")) = true ↔ Swift w := by
    rw [exactRapid.iff_spec]
    simp [Rapid,fixed,probe,Swift]
  unfold hopesFor
  split
  · rename_i h
    simp [Expect,v.mp h]
  · rename_i h
    have hv := mt v.mpr h
    split
    · rename_i k
      simp [Expect,hv,q.mp k]
    · rename_i k
      simp [Expect,hv,mt q.mpr k,alternatives_iff]

theorem expect_iff (s : Host) (w : Wish) (r : Nat) (y : Syntax) (b : String) :
    b ∈ (hopesFor s w r).flatMap (expand s y) ↔ InPosition y (Expect w r) b :=
  position_iff (hopesFor_iff s w r) y b

theorem rapid_only (s : Host) (w : Wish) (r : Nat) (y : Syntax)
    (d : LaterDay w.time) :
    participle y.pada ∈ (hopesFor s w r).flatMap (expand s y) ↔
    ¬Spoken w ∧ Swift w := by
  rw [expect_iff]
  cases e : y.pada <;>
    simp [InPosition,Expect,Alternatives,Regular,d,e,participle]

/-! ## Free object versus incorporated object

As in Derivation.Purpose.object_agent, introducing an object as upapada
changes the agent suffix. Absence of incorporation leaves an external
object possible. The nominal branch restores only action licenses for
the same host. The object can have links elsewhere in the graph. -/

def labels (xs : List Act) :=
  xs.filterMap fun
    | .grant a => some a
    | _ => none

theorem labels_iff {α : Type} {id : String} {f : Host → α → List Act}
    {P : Query α → Prop} (cert : RuleExact id (check f) P)
    (s : Host) (x : α) (a : String) :
    a ∈ labels (f s x) ↔ P (probe s x (.grant a)) := by
  rw [← cert.iff_spec,check_iff]
  simp only [fixed,probe,true_and,labels,List.mem_filterMap]
  constructor
  · rintro ⟨op,h,e⟩
    cases op <;> simp at e
    subst a
    exact h
  · exact fun h => ⟨_,h,rfl⟩

def agent (s : Host) (p : Purpose) : Option Nat → List String
  | none => labels (infinitive s ⟨p,.agent⟩)
  | some o =>
    let focused := {p with objects := p.objects.filter fun pair => pair.1 == o}
    labels (withObject s ⟨focused,.agent⟩)

def AgentChoice (s : Host) (p : Purpose) (obj : Option Nat) (a : String) :=
  Goal s p ∧ ((obj = none ∧ a = "ṇvul") ∨
    ∃ o, obj = some o ∧ (o,s.token) ∈ p.objects ∧ a = "aṇ")

theorem agent_iff (s : Host) (p : Purpose) (obj : Option Nat) (a : String) :
    a ∈ agent s p obj ↔ AgentChoice s p obj a := by
  cases obj with
  | none =>
    rw [agent,labels_iff exactInfinitive]
    simp [Infinitive,probe,fixed,AgentChoice]
  | some o =>
    rw [agent,labels_iff exactWithObject]
    simp [WithObject,probe,fixed,AgentChoice,Goal]

inductive Reading where
  | report (a : String)
  | event (a : String)
  | actor (obj : Option Nat) (a : String)
  deriving DecidableEq

def complements (s : Host) (p : Purpose) (y : Syntax) :=
  ((calendar s p.whenAt).flatMap (expand s y)).map Reading.report ++
  (labels (infinitive s ⟨p,.action⟩) ++ labels (restored s p)).map Reading.event ++
  (agent s p none).map (.actor none) ++
  p.objects.flatMap fun pair =>
    (agent s p (some pair.1)).map (.actor (some pair.1))

def Complement (s : Host) (p : Purpose) (y : Syntax) : Reading → Prop
  | .report a => InPosition y (Regular p.whenAt) a
  | .event a => Goal s p ∧ (a = "tumun" ∨ ⟨s,.actionNominal,a⟩ ∈ p.normal)
  | .actor o a => AgentChoice s p o a

theorem complements_iff (s : Host) (p : Purpose) (y : Syntax) (z : Reading) :
    z ∈ complements s p y ↔ Complement s p y z := by
  have report := position_iff (s := s) (calendar_iff s p.whenAt) y
  cases z with
  | report a => simp [complements,Complement,report]
  | event a =>
    simp [complements,Complement,labels_iff exactInfinitive,labels_iff exactRestored,
      Infinitive,Restored,probe,fixed,← and_or_left]
  | actor o a =>
    cases o with
    | none => simp [complements,Complement,agent_iff]
    | some o =>
      simp [complements,Complement,agent_iff,AgentChoice]
      exact fun _ h _ => ⟨_,h⟩

/-! ## Reading a dependent predicate at a prospective head

Take an ordinarily present finite modifier, as in the control in
Derivation.RepeatedActions. Here the main expression is generated by
the forecast rules and actually denotes future time even with laṭ.
The Vedic past alternatives can arise from an undirected connection.
The subsequent interpretation needs a directed edge to this head.
Both endpoints and both surviving affixes are observable in the result. -/

def modifiers (d : Host) (v : Verse) : List Affixed :=
  ⟨d,"laṭ",.present⟩ ::
    (labels (inVerse d v)).map fun a => ⟨d,a,.past⟩

def readings (s d : Host) (c : Context) (v : Verse) :=
  (predict s c).flatMap fun a =>
    let head : Affixed := ⟨s,a,.future⟩
    (modifiers d v).filterMap fun m =>
      let res := ({m with time := .future},head)
      if coordinatedTime ⟨m,head,v.links,res⟩ then some res else none

def AtHead (s d : Host) (c : Context) (v : Verse) (z : Affixed × Affixed) :=
  d.token ≠ s.token ∧ (d.token,s.token) ∈ v.links ∧
  z.2.word = s ∧ z.2.time = .future ∧ Prediction c z.2.suffix ∧
  z.1.word = d ∧ z.1.time = .future ∧
  (z.1.suffix = "laṭ" ∨ v.register = .vedic ∧
    (z.1.suffix = "luṅ" ∨ z.1.suffix = "laṅ" ∨ z.1.suffix = "liṭ"))

theorem modifiers_iff (d : Host) (v : Verse) (m : Affixed) :
    m ∈ modifiers d v ↔ m = ⟨d,"laṭ",.present⟩ ∨
      (m.word = d ∧ m.time = .past ∧ v.register = .vedic ∧
        (∃ t, d.token ≠ t ∧ ((d.token,t) ∈ v.links ∨ (t,d.token) ∈ v.links)) ∧
        (m.suffix = "luṅ" ∨ m.suffix = "laṅ" ∨ m.suffix = "liṭ")) := by
  rcases m with ⟨h,a,t⟩
  simp [modifiers,labels_iff exactInVerse,InVerse,fixed,probe,and_assoc,
    and_comm,and_left_comm,eq_comm]

private theorem guarded {α : Type} {p : Prop} [Decidable p] {a b : α} :
    (if p then some a else none) = some b ↔ p ∧ a = b := by
  by_cases h : p <;> simp [h]

theorem readings_iff (s d : Host) (c : Context) (v : Verse) (z : Affixed × Affixed) :
    z ∈ readings s d c v ↔ AtHead s d c v z := by
  simp only [readings,List.mem_flatMap,List.mem_filterMap,predict_iff,modifiers_iff,
    guarded,exactCoordinatedTime.iff_spec,CoordinatedTime]
  constructor
  · rintro ⟨a,h,m,hm,⟨ne,e,_⟩,rfl⟩
    rcases hm with rfl|⟨rfl,_,r,_,g⟩
    · exact ⟨ne,e,rfl,rfl,h,rfl,rfl,.inl rfl⟩
    · exact ⟨ne,e,rfl,rfl,h,rfl,rfl,.inr ⟨r,g⟩⟩
  · rcases z with ⟨⟨h,b,t⟩,⟨u,a,k⟩⟩
    simp only [AtHead]
    rintro ⟨ne,e,rfl,rfl,hp,rfl,rfl,rfl|⟨r,g⟩⟩
    · exact ⟨a,hp,_,.inl rfl,⟨ne,e,by simp⟩,rfl⟩
    · exact ⟨a,hp,⟨_,b,.past⟩,.inr ⟨rfl,rfl,r,⟨_,ne,.inl e⟩,g⟩,
        ⟨ne,e,by simp⟩,rfl⟩

/-! ## A thwarted event

Compare censure with api or jātu, wonder with yac ca or yatra, and
emphatic assurance. Generate the ordinary prescription before inspecting
an impediment. Only these particular readings are tested. In particular
absence of a particle need not preclude some other construction.
See Certified.Mood on 3.3.150 and 152 and the scope discussion before
FutureActions.Ground. -/

structure Attitude where
  view : Mood.Sense
  units : List (List Mood.Word)
  time : Clock
  obstacles : List (Nat × Nat)

def assessment (s : Host) (x : Attitude) : Mood.Query :=
  { event := s.token, sense := x.view, units := x.units, proposed := .ling }

def particles (x : Attitude) : Judgment :=
  ⟨if x.view = .censure then .censure else .other,
    x.units.flatten.map fun
      | .api => .particle "api"
      | .jatu => .particle "jātu"
      | _ => .other ""⟩

def Blame (x : Attitude) :=
  x.view = .censure ∧ (Mood.Word.api ∈ x.units.flatten ∨ .jatu ∈ x.units.flatten)

def Amazed (x : Attitude) :=
  x.view = .wonder ∧ ([Mood.Word.yad,.ca] ∈ x.units ∨ [.yatra] ∈ x.units)

def Emphasis (x : Attitude) :=
  x.view = .assurance ∧ (Mood.Word.uta ∈ x.units.flatten ∨ .api ∈ x.units.flatten)

theorem censure_iff (s : Host) (x : Attitude) :
    check disapprove (probe s (particles x) (.grant "laṭ")) = true ↔ Blame x := by
  rw [exactDisapprove.iff_spec]
  simp only [Disapprove,probe,fixed,particles,Blame,List.mem_map]
  by_cases h : x.view = .censure
  · simp only [if_pos h,true_and,and_true]
    constructor
    · rintro (⟨w,hw,e⟩|⟨w,hw,e⟩) <;> cases w <;> simp at e
      · exact ⟨h,.inl hw⟩
      · exact ⟨h,.inr hw⟩
    · rintro ⟨_,ha|hj⟩
      · exact .inl ⟨_,ha,rfl⟩
      · exact .inr ⟨_,hj,rfl⟩
  · simp [h]

def wonder (s : Host) (x : Attitude) :=
  Mood.pairedRule (Mood.senseIs .wonder) (assessment s x)

def assure (s : Host) (x : Attitude) :=
  Mood.run .late Mood.assured (Mood.single .ling) (assessment s x)

theorem wonder_iff (s : Host) (x : Attitude) : wonder s x = true ↔ Amazed x := by
  rw [wonder,Mood.exactPairedWonder.iff_spec]
  simp [Mood.PairedWonder,Mood.Verb,Mood.Paired,Mood.Early,assessment,Amazed]

theorem assure_iff (s : Host) (x : Attitude) : assure s x = true ↔ Emphasis x := by
  rw [assure,Mood.exactAssured.iff_spec]
  simp [Mood.Assured,Mood.Verb,Mood.Occurs,Mood.Late,Mood.Interrupted,
    assessment,Emphasis,List.mem_flatten]

def background (s : Host) (x : Attitude) : Ground :=
  if assure s x then ⟨152,[⟨s,.grant "liṅ"⟩]⟩
  else if wonder s x then ⟨150,[⟨s,.grant "liṅ"⟩]⟩
  else if check disapprove (probe s (particles x) (.grant "laṭ")) then
    ⟨142,[⟨s,.grant "laṭ"⟩]⟩ else ⟨0,[]⟩

def interrupted (s : Host) (x : Attitude) : Interrupted :=
  ⟨x.time,background s x,x.obstacles⟩

def prevented (s : Host) (x : Attitude) := ∃ r, (r,s.token) ∈ x.obstacles

def afterFailure (s : Host) (x : Attitude) : List String :=
  let i := interrupted s x
  if check nonrealFuture (probe s i (.grant "lṛṅ")) ||
      check nonrealPast (probe s i (.grant "lṛṅ")) then ["lṛṅ"]
  else labels (earlyPast s i) ++ labels (i.ordinary.proposals.map Product.op)

def Outcome (s : Host) (x : Attitude) (a : String) :=
  (Blame x ∧ a = "laṭ") ∨
  ((Amazed x ∨ Emphasis x) ∧ prevented s x ∧ (Past x.time ∨ Future x.time) ∧
    a = "lṛṅ") ∨
  ((Amazed x ∨ Emphasis x) ∧
    ¬(prevented s x ∧ (Future x.time ∨ (Past x.time ∧ Emphasis x))) ∧
    a = "liṅ")

theorem ordinary (s : Host) (x : Attitude) :
    ((background s x).number = 152 ↔ Emphasis x) ∧
    ((background s x).number = 150 ↔ Amazed x) ∧
    (Ling s (background s x) ↔ Amazed x ∨ Emphasis x) ∧
    (∀ a, a ∈ labels ((background s x).proposals.map Product.op) ↔
      (Blame x ∧ a = "laṭ") ∨ ((Amazed x ∨ Emphasis x) ∧ a = "liṅ")) ∧
    ((background s x).number = 0 ∨ (background s x).number = 142 ∨
      (background s x).number = 150 ∨ (background s x).number = 152) := by
  unfold background
  split
  · rename_i h
    have e := (assure_iff ..).mp h
    simp [e,Blame,Amazed,e.1,Ling,labels]
  · rename_i h
    have e := mt (assure_iff ..).mpr h
    split
    · rename_i k
      have w := (wonder_iff ..).mp k
      simp [e,w,Blame,w.1,Ling,labels]
    · rename_i k
      have w := mt (wonder_iff ..).mpr k
      split
      · rename_i b
        simp [e,w,(censure_iff ..).mp b,Ling,labels]
      · rename_i b
        simp [e,w,mt (censure_iff ..).mpr b,Ling,labels]

-- connects: Panini.Certified.Mood | Panini.Certified.FutureActions | afterFailure_iff | The independently derived wonder and assurance grounds put past nonrealization on opposite sides of the mandatory boundary.
theorem afterFailure_iff (s : Host) (x : Attitude) (a : String) :
    a ∈ afterFailure s x ↔ Outcome s x a := by
  obtain ⟨late,early,ling,alts,bounds⟩ := ordinary s x
  have late' : 152 ≤ (background s x).number ↔ Emphasis x := by rw [← late]; omega
  have early' : 142 ≤ (background s x).number ∧ (background s x).number < 152 ∧
      (Amazed x ∨ Emphasis x) ↔ Amazed x := by
    rw [← early,← late]
    omega
  have blockedHere : Blocked s (interrupted s x) ↔
      (Amazed x ∨ Emphasis x) ∧ prevented s x := by
    simp only [Blocked,interrupted,ling,prevented]
  have extra : a ∈ labels (earlyPast s (interrupted s x)) ↔
      Past x.time ∧ prevented s x ∧ Amazed x ∧ a = "lṛṅ" := by
    rw [labels_iff exactEarlyPast]
    simp only [EarlyPast,fixed,probe,blockedHere,true_and]
    simp [interrupted]
    intro _
    constructor
    · rintro ⟨⟨g,p⟩,lo,hi,h⟩
      exact ⟨p,early'.mp ⟨lo,hi,g⟩,h⟩
    · rintro ⟨p,w,h⟩
      obtain ⟨lo,hi,g⟩ := early'.mpr w
      exact ⟨⟨g,p⟩,lo,hi,h⟩
  have exclusive : Blame x → ¬(Amazed x ∨ Emphasis x) := by
    intro b
    simp [Amazed,Emphasis,b.1]
  unfold afterFailure
  dsimp only
  split
  · rename_i h
    simp only [Bool.or_eq_true,exactNonrealFuture.iff_spec,exactNonrealPast.iff_spec,
      NonrealFuture,NonrealPast,probe,blockedHere,fixed,true_and,and_true] at h
    simp only [interrupted,late'] at h
    rw [List.mem_singleton,Outcome]
    rcases h with ⟨f,g,p⟩|⟨t,⟨g,p⟩,e⟩
    · simp [f,g,p,(show ¬Blame x from fun b => exclusive b g)]
    · simp [t,g,p,e,(show ¬Blame x from fun b => exclusive b g)]
  · rename_i h
    simp only [Bool.or_eq_true,exactNonrealFuture.iff_spec,exactNonrealPast.iff_spec,
      NonrealFuture,NonrealPast,probe,blockedHere,fixed,true_and,and_true] at h
    simp only [interrupted,late'] at h
    rw [List.mem_append,extra,interrupted,alts,Outcome]
    constructor
    · rintro (⟨t,p,w,h'⟩|b|⟨g,h'⟩)
      · exact .inr (.inl ⟨.inl w,p,.inl t,h'⟩)
      · exact .inl b
      · refine .inr (.inr ⟨g,?_,h'⟩)
        rintro ⟨p,f|⟨t,e⟩⟩
        · exact h (.inl ⟨f,g,p⟩)
        · exact h (.inr ⟨t,⟨g,p⟩,e⟩)
    · rintro (b|⟨g,p,t|f,h'⟩|⟨g,_,h'⟩)
      · exact .inr (.inl b)
      · have w := g.resolve_right (fun e => h (.inr ⟨t,⟨g,p⟩,e⟩))
        exact .inl ⟨t,p,w,h'⟩
      · exact False.elim (h (.inl ⟨f,g,p⟩))
      · exact .inr (.inr ⟨g,h'⟩)

/-! ## Vedic extension of a finite prescription

Keep the actual ordinary outputs under 3.4.7. A bargain or a predicted
effect in 3.4.8 carries its own special ground, as in the Nyāsa reading
in Certified.FutureActions. The general extension alone consults the
earlier prescription. Here we expose just the grants on this host. -/

def extend (s : Host) (d : Discourse) (g : Ground) :=
  if check required (probe s d (.grant "leṭ")) then ["leṭ"]
  else labels (subjunctive s ⟨d.register,g⟩) ++
    labels ((g.proposals.filter fun p => p.host == s).map Product.op)

def Extension (s : Host) (d : Discourse) (g : Ground) (a : String) :=
  (a = "leṭ" ∧ d.register = .vedic ∧ (SpecialMeaning s d ∨ Ling s g)) ∨
  (¬(d.register = .vedic ∧ SpecialMeaning s d) ∧ ⟨s,.grant a⟩ ∈ g.proposals)

theorem extend_iff (s : Host) (d : Discourse) (g : Ground) (a : String) :
    a ∈ extend s d g ↔ Extension s d g a := by
  have orig : a ∈ labels ((g.proposals.filter fun p => p.host == s).map Product.op) ↔
      ⟨s,.grant a⟩ ∈ g.proposals := by
    simp only [labels,List.mem_filterMap,List.mem_map,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨_,⟨⟨u,op⟩,⟨m,rfl⟩,rfl⟩,h⟩
      cases op <;> simp at h
      subst a
      exact m
    · exact fun h => ⟨_,⟨_,⟨h,rfl⟩,rfl⟩,rfl⟩
  have req : check required (probe s d (.grant "leṭ")) = true ↔
      d.register = .vedic ∧ SpecialMeaning s d := by
    rw [exactRequired.iff_spec]
    simp [Required,fixed,probe]
  unfold extend
  split
  · rename_i h
    obtain ⟨r,k⟩ := req.mp h
    simp [Extension,r,k]
  · rename_i h
    have no := mt req.mpr h
    rw [List.mem_append,orig,labels_iff exactSubjunctive]
    simp [Subjunctive,fixed,probe,Extension,no]
    by_cases v : d.register = .vedic
    · have ns : ¬SpecialMeaning s d := fun m => no ⟨v,m⟩
      simp [v,ns,and_comm]
    · simp [v]

/-- Contrast the qualifications of one actor. Keep the kṛtya readings
separate from the direct prescriptions throughout. Even if a label in
the supplied nominal table happens to be “liṅ”, it cannot serve as a
finite liṅ ground. No other special discourse meaning is posited here. -/
def direct (s : Host) (x : Request) : Ground :=
  ⟨169,(qualified s {x with normal := []}).map (Product.mk s)⟩

def qualifications (s : Host) (x : Request) (r : Register) :=
  (extend s ⟨r,[]⟩ (direct s x)).filter (· == "leṭ") ++ labels (debtor s x) ++
    labels (debtKrtya s x) ++ labels (qualified s x)

def Nominal (s : Host) (x : Request) (a : String) :=
  ∃ k, License.mk s k a ∈ x.normal ∧
    (k = .krtyaAction ∨ k = .krtyaObject ∨ k = .krtyaExceptional)

def QualifiedChoice (s : Host) (x : Request) (r : Register) (a : String) :=
  ((x.actor,.apt) ∈ x.qualities ∧
    (a = "liṅ" ∨ a = "tṛc" ∨ (r = .vedic ∧ a = "leṭ") ∨ Nominal s x a)) ∨
  (Committed x ∧ (a = "ṇini" ∨ Nominal s x a))

theorem direct_iff (s : Host) (x : Request) (a : String) :
    Product.mk s (.grant a) ∈ (direct s x).proposals ↔
    (x.actor,.apt) ∈ x.qualities ∧ (a = "liṅ" ∨ a = "tṛc") := by
  have h := exactQualified.iff_spec (probe s {x with normal := []} (.grant a))
  rw [check_iff] at h
  simpa [direct,Qualified,fixed,probe,Krtya] using h

theorem qualifications_iff (s : Host) (x : Request) (r : Register) (a : String) :
    a ∈ qualifications s x r ↔ QualifiedChoice s x r a := by
  have k : Krtya (probe s x (.grant a)) ↔ Nominal s x a := by
    simp [Krtya,probe,Nominal]
  have addition : a ∈ (extend s ⟨r,[]⟩ (direct s x)).filter (· == "leṭ") ↔
      (x.actor,.apt) ∈ x.qualities ∧ r = .vedic ∧ a = "leṭ" := by
    by_cases e : a = "leṭ"
    · simp [e,extend_iff,Extension,SpecialMeaning,Ling,direct_iff,and_comm]
    · simp [e]
  simp only [qualifications,List.mem_append,addition,
    labels_iff exactQualified,labels_iff exactDebtor,labels_iff exactDebtKrtya,
    Qualified,Debtor,DebtKrtya,k]
  simp [SpecialMeaning,fixed,probe,QualifiedChoice]
  by_cases f : (x.actor,.apt) ∈ x.qualities <;>
    by_cases c : Committed x <;> simp [f,c,or_assoc,or_left_comm,or_comm,and_comm]

/-- In this comparison a compulsory actor can be recognized from the
agent ending together with the absence of the Vedic alternative. The
only assumption on the supplied kṛtya table rules out an accidental
collision with the label used for that finite Vedic affix. -/
theorem obligation_only (s : Host) (x : Request) (h : ¬Nominal s x "leṭ") :
    "ṇini" ∈ qualifications s x .vedic ∧ "leṭ" ∉ qualifications s x .vedic ↔
    Committed x ∧ (x.actor,.apt) ∉ x.qualities := by
  by_cases fit : (x.actor,.apt) ∈ x.qualities <;>
    simp [qualifications_iff,QualifiedChoice,fit,h]

/-! ## The accompanying verb after loṭ

Generate possible orders on one dependent occurrence. Test the lexical
companion on that actual choice and record the copies of its marked
ending. In the coordinated construction one sense has to cover *all*
the conjuncts. We retain passage to regular inflection without attaching
a compulsory companion to that route. No word order or position of the
anuprayoga is encoded. See Kāśikā 3.4.2–5, particularly the ingestion
example, and the two separate readings in Certified.FutureActions. -/

structure SeriesInput where
  usage : Connected
  classes : List (Nat × Nat)
  lexicon : List (String × Nat)

inductive Order where
  | ordinary
  | command (endings : List String) (companion : String)
  deriving DecidableEq

def record : Act → Act → Option Order
  | .lot e n, .follow k => some (.command (List.replicate n e) k)
  | _, _ => none

def orders (s : Host) (x : SeriesInput) :=
  ((repeated s x.usage).flatMap fun a =>
    (resumeRoot s ⟨x.usage,a⟩).filterMap (record a)) ++
  ((joined s x.usage).flatMap fun a =>
    if a = .pass then [.ordinary] else
      (shared s ⟨⟨x.usage,a⟩,x.classes,x.lexicon⟩).filterMap (record a))

def Covers (x : SeriesInput) (k : String) :=
  ∃ kind, (k,kind) ∈ x.lexicon ∧
    ∀ e ∈ x.usage.conjuncts, (e,kind) ∈ x.classes

def Companion (s : Host) (x : SeriesInput) : Order → Prop
  | .ordinary => Group s x.usage
  | .command xs k =>
    (ConnectedTo s x.usage ∧
      (x.usage.aspect = .repeated ∨ x.usage.aspect = .intensive) ∧
      k = s.base ∧ ∃ e, xs = [e,e] ∧ Lot x.usage.verb 2 (.lot e 2)) ∨
    (Group s x.usage ∧ Covers x k ∧
      ∃ e, xs = [e] ∧ Lot x.usage.verb 1 (.lot e 1))

private theorem acts {α : Type} {id : String} {f : Host → α → List Act}
    {P : Query α → Prop} (cert : RuleExact id (check f) P)
    (s : Host) (x : α) (a : Act) : a ∈ f s x ↔ P (probe s x a) := by
  rw [← cert.iff_spec,check_iff]
  exact (and_iff_right rfl).symm

private theorem number {n : Nat} {a : Act} {g : Agreement} (h : Lot g n a) :
    ∃ e, a = .lot e n := by
  rcases h with (⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,_,⟨_,rfl⟩|⟨_,rfl⟩⟩ <;> exact ⟨_,rfl⟩

theorem orders_iff (s : Host) (x : SeriesInput) (o : Order) :
    o ∈ orders s x ↔ Companion s x o := by
  simp only [orders,List.mem_append,List.mem_flatMap,acts exactRepeated,
    acts exactJoined,Repeated,Joined,fixed,probe,true_and]
  constructor
  · rintro (⟨a,⟨_,_,h⟩,ha⟩ | ⟨a,⟨g,h⟩,ha⟩)
    · obtain ⟨e,rfl⟩ := number h
      obtain ⟨b,hb,he⟩ := List.mem_filterMap.mp ha
      obtain ⟨_,c,r,l,hb⟩ := (acts exactResumeRoot ..).mp hb
      change b = .follow s.base at hb
      subst b
      cases he
      exact .inl ⟨c,r,rfl,e,rfl,l⟩
    · rcases h with h|rfl
      · obtain ⟨e,rfl⟩ := number h
        rw [if_neg (by simp)] at ha
        obtain ⟨b,hb,he⟩ := List.mem_filterMap.mp ha
        obtain ⟨_,_,l,k,i,hk,hc,hb⟩ := (acts exactShared ..).mp hb
        change b = .follow k at hb
        subst b
        cases he
        exact .inr ⟨g,⟨i,hk,hc⟩,e,rfl,l⟩
      · simp at ha
        subst o
        exact g
  · cases o with
    | ordinary =>
      intro g
      exact .inr ⟨.pass,⟨g,.inr rfl⟩,by simp⟩
    | command xs k =>
      rintro (⟨c,r,rfl,e,rfl,l⟩|⟨g,⟨i,hk,hc⟩,e,rfl,l⟩)
      · refine .inl ⟨_,⟨c,r,l⟩,List.mem_filterMap.mpr ⟨.follow s.base,?_,rfl⟩⟩
        exact (acts exactResumeRoot ..).mpr ⟨rfl,c,r,l,rfl⟩
      · refine .inr ⟨_,⟨g,.inl l⟩,?_⟩
        rw [if_neg (by simp)]
        refine List.mem_filterMap.mpr ⟨.follow k,?_,rfl⟩
        exact (acts exactShared ..).mpr ⟨rfl,g,l,k,i,hk,hc,rfl⟩

/-! ## Contrasts on the analyses

These are constructed inputs. The incentive follows the same-object
distinction of Kāśikā 3.3.7. The cooking example follows
Derivation.FutureSpeech, and the food group uses the class assignments
of Certified.FutureActions.foodAndInflection. -/

private def cook : Host := ⟨"pac",1⟩
private def tomorrow : Clock := ⟨10,2,20,⟨22,some 0⟩,[],1⟩
private def mixed : Clock := {tomorrow with more := [⟨11,some 0⟩]}
private def yesterday : Clock := {tomorrow with initial := ⟨1,some 0⟩}
private def oblique : Syntax := ⟨[.first,.second],[],.atmane⟩
private def question : Context := ⟨mixed,[.particle "kadā"],[]⟩

theorem wordsAndDay :
    predict cook question = ["laṭ","lṛṭ"] ∧
    predict cook {question with whenAt := tomorrow} = ["laṭ","luṭ"] ∧
    predict cook ⟨mixed,[.certainty "purā"],[]⟩ = ["laṭ"] ∧
    predict cook ⟨mixed,[.declined "pur"],[]⟩ = ["lṛṭ"] ∧
    predict cook ⟨mixed,[.declined "kim"],[.seeks 3]⟩ = ["laṭ","lṛṭ"] ∧
    predict cook ⟨mixed,[],[.seeks 3,.benefitFrom 4]⟩ = ["lṛṭ"] ∧
    predict cook ⟨mixed,[],[.seeks 3,.benefitFrom 3]⟩ = ["laṭ","lṛṭ"] ∧
    (predict cook question).flatMap (expand cook oblique) = ["śānac"] ∧
    predict cook {question with whenAt := yesterday} = [] := by decide

private def hope : Wish := ⟨tomorrow,[3],[3],[],[]⟩

theorem proximityAndHope :
    hopesFor cook hope 0 = ["luṭ","luṅ","laṭ"] ∧
    hopesFor cook {hope with obtained := [3]} 12 = ["luṭ","laṭ"] ∧
    hopesFor cook {hope with words := [.speed "āśu",.hope "āśaṃse" 4]} 0 = ["lṛṭ"] ∧
    hopesFor cook {hope with words := [.speed "āśu",.hope "āśaṃse" 3]} 0 = ["liṅ"] ∧
    hopesFor cook {hope with obtained := [3], words := [.hope "āśaṃse" 3]} 0 =
      ["luṭ"] := by decide

private def rice : Purpose :=
  {whenAt := mixed, ends := [(.action 5,1)], objects := [(8,1),(9,5)],
   normal := [⟨cook,.actionNominal,"ghañ"⟩,⟨⟨"pac",2⟩,.actionNominal,"ac"⟩]}

theorem purposeAndHead :
    complements cook rice oblique = [.report "śānac",.event "tumun",.event "ghañ",
      .actor none "ṇvul",.actor (some 8) "aṇ"] ∧
    complements cook {rice with ends := [(.entity 5,1)], consequences := [(5,1)]}
      oblique = [.report "śānac"] ∧
    (⟨⟨"bhid",8⟩,"liṭ",.future⟩,⟨cook,"laṭ",.future⟩) ∈
      readings cook ⟨"bhid",8⟩ question ⟨.vedic,[(8,1)]⟩ ∧
    readings cook ⟨"bhid",8⟩ question ⟨.vedic,[(1,8)]⟩ = [] := by decide

private def obstacle : Attitude := ⟨.wonder,[[.yatra]],yesterday,[(7,1)]⟩

theorem interruptedExamples :
    afterFailure cook obstacle = ["lṛṅ","liṅ"] ∧
    afterFailure cook {obstacle with time := tomorrow} = ["lṛṅ"] ∧
    afterFailure cook {obstacle with obstacles := [(7,2)]} = ["liṅ"] ∧
    afterFailure cook {obstacle with view := .assurance, units := [[.api]]} = ["lṛṅ"] ∧
    afterFailure cook {obstacle with view := .censure, units := [[.api]]} = ["laṭ"] ∧
    afterFailure cook {obstacle with units := [[.yad],[.ca]]} = [] := by decide

private def ability : Request :=
  ⟨.other,mixed,6,[(6,.apt),(7,.inDebt)],[⟨cook,.krtyaObject,"tavya"⟩]⟩

theorem registerAndActor :
    qualifications cook ability .vedic = ["leṭ","liṅ","tṛc","tavya"] ∧
    qualifications cook {ability with actor := 7} .vedic = ["ṇini","tavya"] ∧
    extend cook ⟨.vedic,[.conjecture 8 1]⟩ (direct cook ability) = ["leṭ"] ∧
    extend cook ⟨.vedic,[.conjecture 1 8]⟩ (direct cook ability) =
      ["leṭ","liṅ","tṛc"] ∧
    extend cook ⟨.common,[.exchange 1 8]⟩ (direct cook ability) =
      ["liṅ","tṛc"] := by decide

private def food : SeriesInput :=
  ⟨⟨⟨.atmane,.other,.singular⟩,.simple,[(1,5),(3,5),(4,5)],[1,3,4]⟩,
   [(1,5),(3,5),(4,5),(3,6)],[("abhy-avahṛ",5),("pā",6)]⟩

theorem companions :
    orders ⟨"bhuj",1⟩ food = [.command ["sva"] "abhy-avahṛ",.ordinary] ∧
    orders ⟨"bhuj",1⟩ {food with classes := [(1,5),(3,5),(4,6)]} = [.ordinary] ∧
    orders ⟨"bhuj",1⟩ {food with usage := {food.usage with conjuncts := [1,1]}} = [] ∧
    orders ⟨"adhī",1⟩ ⟨⟨⟨.atmane,.listener,.plural⟩,.intensive,[(1,5)],[]⟩,[],[]⟩ =
      [.command ["sva","sva"] "adhī",.command ["dhvam","dhvam"] "adhī"] := by decide

end Panini.Whole.Prospective
