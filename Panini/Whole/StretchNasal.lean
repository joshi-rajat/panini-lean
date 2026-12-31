import Panini.Whole.StrideVoice
import Panini.Whole.DivStem
import Panini.Whole.NayaSign
import Panini.Certified.StemChanges

/-!
# Why jāyate has two derivations and janyate only one here

Bare divādi janī 'arise' in bhāva and kartṛ, transitive tan 'stretch'
in karman. The projection is the third singular of ordinary present laṭ
with a y formative. In particular the agent of tan lies outside it.
Input fixes the lexical event, participant identity and intended reference
of the verb. A participant can have one pronoun associate. The process has
no such associate. No karmakartṛ, intensive, other lexical senses, preverbs,
accent output, optional recitation or external junction.

Kāśikā on 43 lists jāyate / janyate. Nyāsa assigns these to bhāva
and rules out janyate with śyan. On 44 the pair is tāyate / tanyate,
in karman according to Bālamanoramā. On 79 the lexical restriction
is divādi jan. These are cited forms, not extensions to new cells.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.43.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.44.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.79.htm
For the low nasalized ī of janī, the role and the two signs
* https://samsaadhanii-concordance.vipran.in/dhatu/1716-janIz-prAxurBAve-jan2
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.13.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.69.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.69.htm
For internal a + ā see Bālamanoramā on 43 and Kāśikā on 101
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm

DigStem handles khan with kyap. AngaChange handles san with ktic.
RootLoss concerns agent tan with u. StrideVoice provides the two logs,
but its kram has neither this pair of nasal operations nor the whole-root
override. The internal comparison below distinguishes even the two paths
which a reader of the finished word jāyate cannot distinguish.
-/
namespace Panini.Whole.StretchNasal
open Batch Grammar Certified Derivation
open PastStems (Use)

inductive Root where
  | jan | tan
  deriving DecidableEq

inductive Event where
  | arise (actor : Nat)
  | stretch (actor patient : Nat)

def Event.root : Event → Root
  | .arise _ => .jan
  | .stretch .. => .tan

structure Request where
  event : Event
  time : Tense.Calendar
  about : Option Personal.Party
  associate : Option B018.Associate := none
  current : Option PastStems.Marker := none

/-- Actor and patient are ordinary distinct arguments. Identical indices
give the agent reading, never a grant by transfer. -/
def useOf (x : Request) : Use :=
  match x.about, x.event with
  | none, _ => .action
  | some p, .arise a => if p.id = a then .agent else .other
  | some p, .stretch a b =>
    if p.id = a then .agent else if p.id = b then .object else .other

def assigned := Agreement.make .atmane .prathama .eka

def Person (x : Request) : Prop :=
  match x.about with
  | none => x.associate = none
  | some p => Agreement.CertifiedChoice p x.associate .atmane assigned

def counted (x : Request) : Bool :=
  match x.about with
  | none => x.associate.isNone
  | some p => decide (Personal.controller p x.associate = some Eti.a)

theorem counted_iff (x : Request) : counted x = true ↔ Person x := by
  cases h : x.about with
  | none => simp [Person,counted,h]
  | some p =>
    simp only [Person,counted,h,decide_eq_true_eq,Agreement.controls]
    exact (and_iff_left rfl).symm

def denotation (r : Root) (u : Use) : Absolutives.Assignment :=
  {affix := .lakara .lat, valency := if r = .jan then .intransitive else .objectIntended
   result := match u with
    | .agent => .agent | .object => .object | .action => .action | _ => .other}

def taught : List B008.Phone :=
  [.c (.stop .palatal .voiced), B008.oral .a, .c (.stop .dental .nasal),
   .v .ii .anudatta true]

def ask : ItMarkers.Selection := ⟨.finite (Personal.grantSlot Eti.a),.tang .ta⟩
def inherent : ItMarkers.RootSelection := ⟨B008.analyse .root taught,ask⟩

def middle (r : Root) : Use → Bool
  | .agent => r == .jan && ItMarkers.inherent inherent
  | .action => ItMarkers.nonAgent ⟨.bhava,ask⟩
  | .object => ItMarkers.nonAgent StrideVoice.nonAgent
  | _ => false

def roleOK (r : Root) (u : Use) := Absolutives.finite (denotation r u) && middle r u

def Roles (r : Root) (u : Use) :=
  (r = .jan ∧ (u = .agent ∨ u = .action)) ∨ (r = .tan ∧ u = .object)

-- connects: Panini.Certified.Absolutives | Panini.Certified.ItMarkers | role_iff | For a finite impersonal reading the valency and the third singular grant must agree. Agent jan instead has a low it.
theorem role_iff (r : Root) (u : Use) : roleOK r u = true ↔ Roles r u := by
  have jan : ItMarkers.inherent inherent = true :=
    (ItMarkers.exactInherent.iff_spec _).mpr
      ⟨.inr ⟨.ii,true,by decide⟩,.inr ⟨.ta,rfl,rfl⟩⟩
  have imp : ItMarkers.nonAgent ⟨.bhava,ask⟩ = true :=
    (ItMarkers.exactNonAgent.iff_spec _).mpr ⟨.inl ⟨rfl,.inr rfl⟩,.inr ⟨.ta,rfl,rfl⟩⟩
  cases r <;> cases u <;>
    simp [roleOK,Absolutives.exactFinite.iff_spec,Absolutives.FiniteSpec,
      Absolutives.Passive,denotation,middle,jan,imp,StrideVoice.patient_middle,Roles]

inductive Sign where
  | yak | syan
  deriving DecidableEq

def sign : Sign → StrideVoice.Sign
  | .yak => .yak | .syan => .syan

def seed (r : Root) (u : Use) (m : Option PastStems.Marker) : PastStems.Input :=
  {root := .lex (if r = .jan then "janī.arise" else "tanu.stretch")
   form := .vocalized [.c (if r = .jan then "j" else "t")] .a ["n"]
   gana := if r = .jan then .div else .tan
   meaning := u, current := m, next := .other assigned.citation
   sarva := Absolutives.assigns (Nitya.cover .atmane) .sarvadhatuka}

def issue (r : Root) (u : Use) (m : Option PastStems.Marker) (s : Sign) :=
  let q := PastStems.trial (seed r u m) (sign s).mark
  roleOK r u && (PastStems.run PastStems.yak q ||
    PastStems.run (PastStems.forClass .div .syan) q)

def Route (r : Root) (u : Use) : Sign → Prop
  | .syan => r = .jan ∧ u = .agent
  | .yak => (r = .jan ∧ u = .action) ∨ (r = .tan ∧ u = .object)

-- connects: Panini.Certified.Absolutives | Panini.Certified.PastStems | issue_iff | The assigned ta and the expressed role fill a vacant slot with yak or the divādi alternative to śap.
theorem issue_iff (r : Root) (u : Use) (m : Option PastStems.Marker) (s : Sign) :
    issue r u m s = true ↔ m = none ∧ Route r u s := by
  have sv : Absolutives.assigns (Nitya.cover .atmane) .sarvadhatuka = true :=
    (Absolutives.exactSarva.iff_spec _).mpr ⟨rfl,.inl ⟨_,_,rfl⟩,rfl⟩
  simp only [issue,Bool.and_eq_true,role_iff,Bool.or_eq_true,
    PastStems.exactYak.iff_spec,PastStems.exactDivadi.iff_spec,
    PastStems.Yak,PastStems.Divadi,DivStem.gives_iff]
  cases r <;> cases u <;> cases s <;>
    simp [Roles,Route,PastStems.Stem,PastStems.Vacant,PastStems.Agent,
      PastStems.ActionOrObject,PastStems.trial,seed,sv,sign,StrideVoice.Sign.mark]

def Frame (x : Request) := Tense.Present x.time ∧ Person x ∧ x.current = none
def Domain (x : Request) := Frame x ∧ Roles x.event.root (useOf x)
def Granted (x : Request) (s : Sign) := Frame x ∧ Route x.event.root (useOf x) s

def offer (x : Request) (s : Sign) :=
  Tense.ongoing {time := x.time,result := .give .lat} && counted x &&
    issue x.event.root (useOf x) x.current s

theorem offer_iff (x : Request) (s : Sign) : offer x s = true ↔ Granted x s := by
  simp [offer,Tense.exactPresent.iff_spec,Tense.OngoingLaw,counted_iff,issue_iff,
    Granted,Frame,and_assoc]

def choose (x : Request) : Option Sign :=
  if offer x .syan then some .syan else if offer x .yak then some .yak else none

theorem choose_iff (x : Request) (s : Sign) : choose x = some s ↔ Granted x s := by
  have excludes (h : Granted x .syan) : ¬ Granted x .yak := by
    obtain ⟨_,_,a⟩ := h
    simp [Granted,Route,a]
  by_cases h : Granted x .syan
  · cases s <;> simp [choose,offer_iff,h,excludes h]
  · cases s <;> simp [choose,offer_iff,h]

structure Line where
  root : Root
  suffix : Sign
  deriving DecidableEq

def place : Pass Request Sign Line where
  accepts := Domain
  allows x s l := Granted x s ∧ l = ⟨x.event.root,s⟩
  run x := (choose x).toList.map fun s => (s,⟨x.event.root,s⟩)
  checked x s l := by
    simp [choose_iff,eq_comm (a := l)]
    constructor
    · rintro ⟨_,h,rfl,g⟩
      exact ⟨h,g⟩
    · rintro ⟨h,g⟩
      exact ⟨s,h,rfl,g⟩
  progress x := by
    constructor
    · rintro ⟨f,⟨r,u|u⟩|h⟩
      · exact ⟨.syan,_,⟨f,r,u⟩,rfl⟩
      · exact ⟨.yak,_,⟨f,.inl ⟨r,u⟩⟩,rfl⟩
      · exact ⟨.yak,_,⟨f,.inr h⟩,rfl⟩
    · rintro ⟨s,_,⟨f,h⟩,_⟩
      refine ⟨f,?_⟩
      cases s with
      | syan => exact .inl ⟨h.1,.inl h.2⟩
      | yak => exact h.imp (fun b => ⟨b.1,.inr b.2⟩) id

/-! The log supplies both the initial deleted ś and the audible onset.
The original k and the transferred ṅ satisfy the same marking condition.
No label can be recovered from the string ya alone. -/

def log (s : Sign) := StrideVoice.log (sign s)
def transfer (s : Sign) :=
  let d := PresentGrade.designation (log s)
  Naya.assignNg d .y (d.markers.contains 'p')

def affix (s : Sign) : StemChanges.Affix :=
  {tag := if s = .yak then .yak else .syan
   sounds := (PresentGrade.body (log s)).toList
   marks := (if (PresentGrade.designation (log s)).markers.contains 'k' then ['k'] else []) ++
     (if Retention.fromClass (transfer s) then ['N'] else [])}

theorem channels (s : Sign) :
    (affix s).sounds = ['y','a'] ∧ StemChanges.Marked (affix s) ∧
    (RootGrades.ShMarked (PresentGrade.initial (log s)) ↔ s = .syan) := by
  have ng : Retention.fromClass (transfer s) = true ↔ s = .syan := by
    rw [Retention.exactClass.iff_spec]
    cases s <;> unfold Retention.classSpec <;> decide
  simp only [affix,ng]
  cases s <;> unfold StemChanges.Marked RootGrades.ShMarked <;> decide

def initial (r : Root) : Char := if r = .jan then 'j' else 't'

def nasal (l : Line) (v : List Char) : StemChanges.Final :=
  {left := [initial l.root,'a'],last := 'n',following := affix l.suffix
   verb := if l.root = .jan then .jan else .tanoti
   group := if l.root = .tan then .tanadi else .other, out := v}

def grade (l : Line) : RootGrades.Marked :=
  {root := if l.root = .jan then .jan4 else .other
   affix := PresentGrade.initial (log l.suffix),pada := .middle,result := ['j','A']}

def optional (l : Line) (v : List Char) :=
  StemChanges.lastRun StemChanges.beforeY [.keep,.longA] (nasal l v) ||
  StemChanges.lastRun StemChanges.stretchYak [.longA,.keep] (nasal l v)

-- connects: Panini.Certified.Retention | Panini.Certified.StemChanges | optional_iff | A transferred ṅ on y-initial śyan meets the positive marker test but does not defeat the explicit exclusion on jan.
theorem optional_iff (l : Line) (v : List Char) :
    optional l v = true ↔ l.suffix = .yak ∧
      (v = [initial l.root,'a','A'] ∨ v = [initial l.root,'a','n']) := by
  have y : ∃ tail, (affix l.suffix).sounds = 'y' :: tail := ⟨_,(channels _).1⟩
  simp only [optional,Bool.or_eq_true,StemChanges.exactY.iff_spec,
    StemChanges.exactStretch.iff_spec,StemChanges.BeforeY,StemChanges.NRoots,
    StemChanges.StretchYak,nasal,(channels _).2.1,y]
  rcases l with ⟨r,s⟩
  cases r <;> cases s <;> simp [affix,or_comm]

-- connects: Panini.Whole.PresentGrade | Panini.Certified.RootGrades | mandatory_iff | The initial it from the placed sign activates jā only on the divādi root.
theorem mandatory_iff (l : Line) :
    RootGrades.jaRun (grade l) = true ↔ l.root = .jan ∧ l.suffix = .syan := by
  rw [RootGrades.exactJa.iff_spec]
  simp only [RootGrades.Ja,grade,(channels _).2.2]
  cases h : l.root <;> simp

inductive Edit where
  | whole | replace | retain
  deriving DecidableEq

def beforeContact (l : Line) : Edit → List Char
  | .whole => (grade l).result
  | .replace => StemChanges.realizeLast (nasal l []) .longA
  | .retain => StemChanges.realizeLast (nasal l []) .keep

def alternatives (l : Line) : List Edit :=
  if RootGrades.jaRun (grade l) then [.whole]
  else [.replace,.retain].filter fun e => optional l (beforeContact l e)

def Authorized (l : Line) (e : Edit) :=
  (l.root = .jan ∧ l.suffix = .syan ∧ e = .whole) ∨
    (l.suffix = .yak ∧ (e = .replace ∨ e = .retain))

-- connects: Panini.Certified.StemChanges | Panini.Certified.RootGrades | priority | The whole-root edit precludes both nasal paths despite the two signs sharing y and the effective marking condition.
theorem priority (l : Line) (e : Edit) :
    e ∈ alternatives l ↔ Authorized l e := by
  rcases l with ⟨r,s⟩
  cases r <;> cases s <;> cases e <;>
    simp [alternatives,mandatory_iff,optional_iff,Authorized,beforeContact,
      StemChanges.realizeLast,StemChanges.Final.old,nasal]

/-! In the internal SLP1 boundary the long vowel is A. Only a and A
are vowel candidates at the last two positions. The whole replacement
already contains a single long vowel, with j immediately before it. -/

def letter : Char → Sandhi.Letter
  | 'a' => Sandhi.basic .a | 'A' => Sandhi.aa | 'n' => Sandhi.basic .n
  | 'j' => Sandhi.basic .j | _ => Sandhi.basic .t

def window (v : List Char) : Sandhi.Window :=
  ⟨letter (v.dropLast.getLast?.getD 't'),letter (v.getLast?.getD 't'),true,[Sandhi.aa]⟩

def contract (v : List Char) :=
  if Sandhi.homogeneous (window v) then v.dropLast.dropLast ++ ['A'] else v

def write (l : Line) (e : Edit) :=
  let stem := (contract (beforeContact l e)).map fun c => if c = 'A' then 'ā' else c
  String.mk (stem ++ (affix l.suffix).sounds) ++
    Markers.endingText .atmane (Personal.slot Eti.a)

def expected (r : Root) (e : Edit) :=
  String.mk (initial r :: (if e = .retain then ['a','n'] else ['ā'])) ++ "yate"

theorem contact_iff (l : Line) (e : Edit) :
    Sandhi.homogeneous (window (beforeContact l e)) = true ↔ e = .replace := by
  rw [Sandhi.exactHomogeneous.iff_spec]
  have yes : Sandhi.Homogeneous ⟨Sandhi.basic .a,Sandhi.aa,true,[Sandhi.aa]⟩ :=
    ⟨rfl,_,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩
  cases e with
  | replace => exact iff_of_true yes rfl
  | whole => exact iff_of_false (mt (Sandhi.exactHomogeneous.iff_spec _).mpr
      Bool.false_ne_true) (by decide)
  | retain => exact iff_of_false (mt (Sandhi.exactHomogeneous.iff_spec _).mpr
      Bool.false_ne_true) (by decide)

-- connects: Panini.Certified.StemChanges | Panini.Certified.Sandhi | written | The substitution of ā for n requires an additional contraction which the whole-root jā never undergoes.
theorem written (l : Line) (e : Edit) (h : Authorized l e) :
    write l e = expected l.root e := by
  simp only [write,contract,contact_iff,(channels _).1,(Markers.realized Eti.a .atmane).1]
  rcases h with ⟨r,_,rfl⟩ | ⟨_,rfl|rfl⟩
  · rw [r]
    rfl
  · rcases l with ⟨r,s⟩
    cases r <;> rfl
  · rcases l with ⟨r,s⟩
    cases r <;> rfl

def finish : Pass Line Edit String where
  accepts l := l.suffix = .yak ∨ l.root = .jan
  allows l e w := Authorized l e ∧ w = expected l.root e
  run l := (alternatives l).map fun e => (e,write l e)
  checked l e w := by
    simp only [List.mem_map,Prod.mk.injEq,priority]
    constructor
    · rintro ⟨_,h,rfl,rfl⟩
      exact ⟨h,written _ _ h⟩
    · rintro ⟨h,rfl⟩
      exact ⟨e,h,rfl,written _ _ h⟩
  progress l := by
    constructor
    · rintro (y|r)
      · exact ⟨.retain,_,.inr ⟨y,.inr rfl⟩,rfl⟩
      · cases h : l.suffix with
        | yak => exact ⟨.replace,_,.inr ⟨h,.inl rfl⟩,rfl⟩
        | syan => exact ⟨.whole,_,.inl ⟨r,h,rfl⟩,rfl⟩
    · rintro ⟨_,_,⟨r,_⟩|⟨y,_⟩,_⟩
      · exact .inr r
      · exact .inl y

theorem safe : place.Feeds finish := by
  rintro x s _ ⟨⟨_,h⟩,rfl⟩
  cases s with
  | yak => exact .inl rfl
  | syan => exact .inr h.1

def grammar := place.chain finish safe

-- connects: Panini.Certified.PastStems | Panini.Certified.StemChanges | sound_complete | The meaning that licensed the actual ya sign determines whether the nasal survives into the finished word.
-- connects: Panini.Certified.RootGrades | Panini.Certified.Sandhi | sound_complete | The agent's jāyate and the impersonal jāyate have different origins at the internal contact.
theorem sound_complete (x : Request) (s : Sign) (l : Line) (e : Edit) (w : String) :
    ((s,l,e),w) ∈ grammar.run x ↔
      (Granted x s ∧ l = ⟨x.event.root,s⟩) ∧ Authorized l e ∧ w = expected l.root e :=
  grammar.checked x (s,l,e) w

theorem continues {x : Request} {s : Sign} {l : Line} (h : (s,l) ∈ place.run x) :
    ∃ e w, ((s,l,e),w) ∈ grammar.run x := place.continues finish safe h

theorem progress (x : Request) : Domain x ↔ ∃ t w, (t,w) ∈ grammar.run x := by
  simp only [grammar.checked]
  exact grammar.progress x

/-- A reading criterion that mentions neither a sign nor an editing step. -/
def Reading (x : Request) (w : String) :=
  Frame x ∧
    ((x.event.root = .jan ∧ useOf x = .agent ∧ w = "jāyate") ∨
     (x.event.root = .jan ∧ useOf x = .action ∧ (w = "jāyate" ∨ w = "janyate")) ∨
     (x.event.root = .tan ∧ useOf x = .object ∧ (w = "tāyate" ∨ w = "tanyate")))

theorem words_iff (x : Request) (w : String) : w ∈ grammar.outputs x ↔ Reading x w := by
  rw [grammar.realizes]
  change (∃ t : Sign × Line × Edit, (Granted x t.1 ∧ t.2.1 = ⟨x.event.root,t.1⟩) ∧
    Authorized t.2.1 t.2.2 ∧ w = expected t.2.1.root t.2.2) ↔ _
  simp only [Prod.exists]
  constructor
  · rintro ⟨s,l,e,⟨⟨f,h⟩,rfl⟩,a,rfl⟩
    refine ⟨f,?_⟩
    cases s with
    | syan =>
      obtain ⟨r,u⟩ := h
      have k : e = .whole := a.elim (fun b => b.2.2) (fun b => nomatch b.1)
      exact .inl ⟨r,u,by rw [k,r]; rfl⟩
    | yak =>
      have k : e = .replace ∨ e = .retain :=
        a.elim (fun b => nomatch b.2.1) And.right
      rcases h with ⟨r,u⟩|⟨r,u⟩
      · refine .inr (.inl ⟨r,u,?_⟩)
        rw [r]
        rcases k with rfl|rfl
        · exact .inl rfl
        · exact .inr rfl
      · refine .inr (.inr ⟨r,u,?_⟩)
        rw [r]
        rcases k with rfl|rfl
        · exact .inl rfl
        · exact .inr rfl
  · rintro ⟨f,⟨r,u,rfl⟩|⟨r,u,rfl|rfl⟩|⟨r,u,rfl|rfl⟩⟩
    · exact ⟨.syan,⟨.jan,.syan⟩,.whole,⟨⟨f,r,u⟩,by rw [r]⟩,.inl ⟨rfl,rfl,rfl⟩,rfl⟩
    · exact ⟨.yak,⟨.jan,.yak⟩,.replace,⟨⟨f,.inl ⟨r,u⟩⟩,by rw [r]⟩,
        .inr ⟨rfl,.inl rfl⟩,rfl⟩
    · exact ⟨.yak,⟨.jan,.yak⟩,.retain,⟨⟨f,.inl ⟨r,u⟩⟩,by rw [r]⟩,
        .inr ⟨rfl,.inr rfl⟩,rfl⟩
    · exact ⟨.yak,⟨.tan,.yak⟩,.replace,⟨⟨f,.inr ⟨r,u⟩⟩,by rw [r]⟩,
        .inr ⟨rfl,.inl rfl⟩,rfl⟩
    · exact ⟨.yak,⟨.tan,.yak⟩,.retain,⟨⟨f,.inr ⟨r,u⟩⟩,by rw [r]⟩,
        .inr ⟨rfl,.inr rfl⟩,rfl⟩

/-- The retained nasal identifies the impersonal construction in this
projection. Every such input also admits its ambiguous counterpart. -/
theorem diagnostic (x : Request) :
    ("janyate" ∈ grammar.outputs x ↔ Frame x ∧ x.event.root = .jan ∧ x.about = none) ∧
    ("janyate" ∈ grammar.outputs x → "jāyate" ∈ grammar.outputs x) := by
  have a : "janyate" ∈ grammar.outputs x ↔
      Frame x ∧ x.event.root = .jan ∧ useOf x = .action := by
    simp [words_iff,Reading]
  rw [a]
  constructor
  · apply and_congr_right
    intro _
    apply and_congr_right
    intro r
    cases h : x.event with
    | arise i =>
      cases b : x.about with
      | none => simp [useOf,b,h]
      | some p => by_cases e : p.id = i <;> simp [useOf,b,h,e]
    | stretch i j => simp [h,Event.root] at r
  · rintro ⟨f,r,u⟩
    exact (words_iff ..).mpr ⟨f,.inr (.inl ⟨r,u,.inl rfl⟩)⟩

/-- Two finite passes, one sign at most and at most two survivors.
Only the input calendar is unbounded and it is scanned structurally. -/
theorem bound (x : Request) : (grammar.outputs x).length ≤ 2 := by
  rw [grammar,Pass.outputs_chain]
  cases h : choose x with
  | none => simp [Pass.outputs,place,h]
  | some s =>
    have small (l : Line) : (finish.outputs l).length ≤ 2 := by
      change (((alternatives l).map _).map Prod.snd).length ≤ 2
      rw [List.length_map,List.length_map,alternatives]
      split
      · decide
      · exact List.length_filter_le _ _
    simpa [Pass.outputs,place,h] using small ⟨x.event.root,s⟩

def birth : Request :=
  {event := .arise 4,about := some ⟨4,1⟩
   time := {now := 2,dawn := 0,recent := 0,first := ⟨1,none⟩}}
def process := {birth with about := none}
def stretching := {birth with event := .stretch 7 4}

theorem contrast :
    ((.syan,⟨.jan,.syan⟩,.whole),"jāyate") ∈ grammar.run birth ∧
    ((.yak,⟨.jan,.yak⟩,.replace),"jāyate") ∈ grammar.run process ∧
    grammar.outputs birth = ["jāyate"] ∧
    grammar.outputs process = ["jāyate","janyate"] ∧
    grammar.outputs stretching = ["tāyate","tanyate"] := by
  exact ⟨List.mem_singleton.mpr rfl,List.mem_cons_self,rfl,rfl,rfl⟩

theorem controls :
    "janyate" ∉ grammar.outputs birth ∧ "taāyate" ∉ grammar.outputs stretching ∧
    "tayate" ∉ grammar.outputs stretching ∧
    grammar.outputs {stretching with about := none} = [] ∧
    grammar.outputs {stretching with about := some ⟨9,1⟩} = [] ∧
    grammar.outputs {birth with current := some .sap} = [] ∧
    grammar.outputs {birth with about := some ⟨4,2⟩} = [] ∧
    grammar.outputs {birth with associate := some ⟨.asmad,4,.spoken⟩} = [] := by
  decide +kernel

end Panini.Whole.StretchNasal
