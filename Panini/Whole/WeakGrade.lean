import Panini.Whole.Agreement
import Panini.Whole.Pass
import Panini.Certified.RootChanges
import Panini.Certified.Retention
import Panini.Certified.VerbAlternation

/-!
# An ending loses a vowel and changes the available grades of ūrṇu

Ordinary agentive parasmaipada of adādi yu (mix) and ūrṇu (cover),
laṭ and laṅ. One counted controller, at most one associated pronoun,
prathama or madhyama, singular or dual. The lexeme, voice, tense and
prior selection of śap are supplied. We verify its luk. The two entries
are simple roots with no reduplication, iṭ or intervening augment.
A request for another class, number or person is outside this fragment.

The output is the SLP1 **root and ending interval**. The initial past
augment lies outside that interval. In particular UrRot records the
grade and t before applying the independent change of the initial ū.
No preverbs, accent, ṣatva, final s changes or claim of finished padas.
SLP1 T represents a single aspirate, A represents long ā, O represents au.

Kāśikā and Nyāsa on the priority of the special grade, the optional
grade of ūrṇu, and the apṛkta exception to that option. Compare also
Bālamanoramā on the singular and dual of yu at 7.3.89.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.89.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.90.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.91.htm
For the surviving ending, inherited markers and the absence of śap
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.100.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.72.htm
-/

namespace Panini.Whole.WeakGrade

open Batch Certified Grammar
open VerbAlternation (Text Suffix Mark)
open AgreementEndings (Cell)

inductive Root where | mix | cover
  deriving DecidableEq
inductive Tense where | present | imperfect
  deriving DecidableEq
inductive Row where | third | second
  deriving DecidableEq
inductive Count where | one | two
  deriving DecidableEq

structure Slot where
  row : Row
  count : Count
  deriving DecidableEq

structure Input where
  root : Root
  tense : Tense
  actor : Personal.Party
  associate : Option B018.Associate := none
  group : RootChanges.Class := .adadi

def Slot.person (k : Slot) : B018.Person :=
  match k.row with | .third => .prathama | .second => .madhyama

def Slot.number (k : Slot) : B018.Vacana :=
  match k.count with | .one => .eka | .two => .dvi

def Slot.origin (k : Slot) : Personal.Agreement := ⟨k.person,k.number⟩

def Slot.raw (k : Slot) := Agreement.make .parasmai k.person k.number

def decode (a : Personal.Agreement) : Option Slot :=
  match a.person, a.number with
  | .prathama, .eka => some ⟨.third,.one⟩
  | .prathama, .dvi => some ⟨.third,.two⟩
  | .madhyama, .eka => some ⟨.second,.one⟩
  | .madhyama, .dvi => some ⟨.second,.two⟩
  | _, _ => none

private theorem decode_iff (a : Personal.Agreement) (k : Slot) :
    decode a = some k ↔ a = k.origin := by
  rcases a with ⟨p,n⟩
  rcases k with ⟨r,d⟩
  cases p <;> cases n <;> cases r <;> cases d <;> decide

def opened (q : Input) :=
  RootChanges.sapBy .luk ⟨q.group,.sap,.luk⟩

theorem opened_iff (q : Input) : opened q = true ↔ q.group = .adadi := by
  simp [opened,RootChanges.exactAd.iff_spec,RootChanges.adSpec]

def select (q : Input) : Option Slot :=
  if opened q then (Personal.controller q.actor q.associate).bind decode else none

def Controls (q : Input) (k : Slot) :=
  q.group = .adadi ∧ Agreement.CertifiedChoice q.actor q.associate .parasmai k.raw

def Domain (q : Input) :=
  q.group = .adadi ∧ B018.agree q.actor.id q.associate ≠ .uttama ∧
  (q.actor.count = 1 ∨ q.actor.count = 2)

theorem select_iff (q : Input) (k : Slot) : select q = some k ↔ Controls q k := by
  have h : Agreement.CertifiedChoice q.actor q.associate .parasmai k.raw ↔
      Personal.controller q.actor q.associate = some k.origin := by
    rw [Agreement.controls]
    exact and_iff_left rfl
  rw [Controls,h,← opened_iff]
  unfold select
  cases opened q <;> cases Personal.controller q.actor q.associate <;> simp [decode_iff]

theorem controls_iff (q : Input) (k : Slot) : Controls q k ↔
    q.group = .adadi ∧ k.person = B018.agree q.actor.id q.associate ∧
      Personal.CountFits q.actor.count k.number := by
  rw [Controls,Agreement.controls]
  change (_ ∧ Personal.controller _ _ = some ⟨k.person,k.number⟩ ∧ k.raw = k.raw) ↔ _
  rw [Personal.controller_iff,and_iff_left rfl]

theorem domain_iff (q : Input) : Domain q ↔ ∃ k, Controls q k := by
  constructor
  · rintro ⟨a,b,(n|n)⟩ <;> cases e : B018.agree q.actor.id q.associate with
    | prathama =>
      first
      | exact ⟨⟨.third,.one⟩,(controls_iff _ _).mpr ⟨a,e.symm,n⟩⟩
      | exact ⟨⟨.third,.two⟩,(controls_iff _ _).mpr ⟨a,e.symm,n⟩⟩
    | madhyama =>
      first
      | exact ⟨⟨.second,.one⟩,(controls_iff _ _).mpr ⟨a,e.symm,n⟩⟩
      | exact ⟨⟨.second,.two⟩,(controls_iff _ _).mpr ⟨a,e.symm,n⟩⟩
    | uttama => exact False.elim (b e)
  · rintro ⟨k,h⟩
    obtain ⟨a,p,n⟩ := (controls_iff _ _).mp h
    refine ⟨a,?_,?_⟩
    · rw [← p]
      cases e : k.row <;> simp [Slot.person,e]
    · cases e : k.count <;> simp [Slot.number,e,Personal.CountFits] at n
      · exact .inl n
      · exact .inr n

/-- The same coordinate is retained at the three imported representations
of a tiṅ. The two modes differ only in the identity of the original la at assignment. -/
structure Address where
  tense : Tense
  slot : Slot

def Address.cell (a : Address) : Cell :=
  {Origin.cell a.slot.origin .parasmai with
    mode := match a.tense with | .present => .lat | .imperfect => .lang}

def Address.slot63 (a : Address) : B063.Slot :=
  ⟨.parasmai,match a.slot.row with | .third => .third | .second => .second,
   match a.slot.count with | .one => .sg | .two => .du⟩

def Address.pending (a : Address) : AgreementEndings.Pending :=
  ⟨a.cell.mode,.original a.slot63⟩

def Address.basic (a : Address) := B061.basic a.cell.row a.cell.slot

def Address.designation (a : Address) : Absolutives.Designation :=
  {basis := .dhatoh, personal := some
     ((match a.tense with | .present => .lat | .imperfect => .lang),a.slot63),
   markers := a.basic.rightIt.toList, out := [.sarvadhatuka]}

def Address.sarva (a : Address) :=
  Absolutives.assigns a.designation .sarvadhatuka

def Address.body (a : Address) : B062.Sounds :=
  match a.tense with
  | .present => B062.raw a.cell.pada a.cell.person a.cell.number
  | .imperfect => B062.secondary a.cell.pada a.cell.person a.cell.number

def validate (a : Address) (b : B062.Sounds) :=
  AgreementEndings.test AgreementEndings.assign ⟨a.cell,a.slot.raw.citation⟩ &&
  a.sarva &&
  match a.tense, a.slot.count with
  | .present, _ => decide (b = B062.raw a.cell.pada a.cell.person a.cell.number)
  | .imperfect, .one => AgreementEndings.test AgreementEndings.loseI ⟨a.pending,b⟩
  | .imperfect, .two => AgreementEndings.sharedRun .four ⟨a.cell,b⟩

/-- For a primary ending we require the actual phoneme list, avoiding any
ambiguity of string encoding. The secondary cases are independently read
from the rule specifications. -/
def Ending (a : Address) (b : B062.Sounds) :=
  AgreementEndings.assignment ⟨a.cell,a.slot.raw.citation⟩ ∧
  Absolutives.SarvaSpec a.designation ∧
  match a.tense, a.slot.count with
  | .present, _ => b = B062.raw a.cell.pada a.cell.person a.cell.number
  | .imperfect, .one => AgreementEndings.loseISpec ⟨a.pending,b⟩
  | .imperfect, .two => AgreementEndings.sharedSpec .four ⟨a.cell,b⟩

theorem sarva_iff (a : Address) : a.sarva = true ↔
    Absolutives.SarvaSpec a.designation := Absolutives.exactSarva.iff_spec _

private theorem valid_sarva (a : Address) : a.sarva = true := by
  apply (sarva_iff _).mpr
  exact ⟨rfl,.inl ⟨_,_,rfl⟩,rfl⟩

theorem validate_iff (a : Address) (b : B062.Sounds) :
    validate a b = true ↔ Ending a b := by
  rcases a with ⟨t,⟨r,n⟩⟩
  cases t <;> cases n <;>
    simp only [validate,Ending,Bool.and_eq_true,AgreementEndings.exactTing.iff_spec,
      sarva_iff,AgreementEndings.exactSecondaryI.iff_spec,
      AgreementEndings.exactSecondaryFour.iff_spec,decide_eq_true_eq,and_assoc]

theorem ending_iff (a : Address) (b : B062.Sounds) :
    Ending a b ↔ b = a.body := by
  have h : AgreementEndings.assignment ⟨a.cell,a.slot.raw.citation⟩ := by
    apply (AgreementEndings.exactTing.iff_spec _).mp
    rcases a with ⟨t,⟨r,n⟩⟩
    cases t <;> cases n <;> cases r <;> rfl
  simp only [Ending,h,(sarva_iff _).mp (valid_sarva a),true_and]
  rcases a with ⟨t,⟨r,n⟩⟩
  cases t with
  | present => exact Iff.rfl
  | imperfect =>
    cases r <;> cases n <;>
      simp [AgreementEndings.loseISpec,AgreementEndings.surviving,
        AgreementEndings.sharedSpec,AgreementEndings.inheritance,Address.pending,
        Address.slot63,Address.cell,Origin.cell,Slot.origin,Slot.person,Slot.number,
        Personal.person62,Personal.number62,Personal.to62,B063.jhi] <;> exact Iff.rfl

/-! The marker survives replacement. Only the sounds on the right change.
A change of the effective head is visible even to the intervening ṅit query. -/

def code : B062.Sound → Char
  | .a => 'a' | .aa => 'A' | .i => 'i' | .ii => 'I' | .u => 'u'
  | .e => 'e' | .ai => 'E' | .t => 't' | .th => 'T' | .dh => 'D'
  | .jh => 'J' | .s => 's' | .n => 'n' | .m => 'm' | .v => 'v'
  | .h => 'h' | .r => 'r' | .y => 'y'

def initial : B062.Sounds → Retention.Initial
  | .t :: _ => .ordinary .t
  | .th :: _ => .ordinary .th
  | .s :: _ => .ordinary .s
  | _ => .absent

def transfer (a : Address) (b : B062.Sounds) : Retention.Request :=
  {left := [], suffix := .other, front := initial b, result := .asNg,
   markers := if a.basic.pit then [.p] else [],
   classes := if a.sarva then [.sarvadhatuka] else [], pada := some .parasmai}

def affix (a : Address) (b : B062.Sounds) : Suffix :=
  {cls := if a.sarva then .sarva else .other,
   text := b.map code,
   marks := (if a.basic.pit then [Mark.p] else []) ++
     (if Retention.fromClass (transfer a b) then [.ng] else []),
   tin := true}

theorem pit_iff (a : Address) : a.basic.pit = true ↔ a.slot.count = .one := by
  rcases a with ⟨t,⟨r,n⟩⟩
  cases t <;> cases r <;> cases n <;> decide

theorem transfer_iff (a : Address) (b : B062.Sounds) :
    Retention.fromClass (transfer a b) = true ↔ a.slot.count = .two := by
  rw [Retention.exactClass.iff_spec]
  simp only [Retention.classSpec,transfer,valid_sarva,if_true,pit_iff]
  cases a.slot.count <;> simp

theorem marks (a : Address) (b : B062.Sounds) :
    (affix a b).marks = if a.slot.count = .one then [.p] else [.ng] := by
  simp only [affix,pit_iff,transfer_iff]
  cases a.slot.count <;> rfl

private theorem hal (a : Address) (b : B062.Sounds) (e : Ending a b) :
    VerbAlternation.Hal (affix a b) := by
  rw [(ending_iff _ _).mp e,← VerbAlternation.hal_iff]
  rcases a with ⟨t,⟨r,n⟩⟩
  cases t <;> cases r <;> cases n <;> rfl

private theorem free (a : Address) (b : B062.Sounds) (e : Ending a b) :
    VerbAlternation.Free (affix a b) ↔ a.slot.count = .one := by
  have cl := (hal a b e).1
  simp [VerbAlternation.Free,VerbAlternation.Verbal,cl,marks]
  cases a.slot.count <;> simp

/-- The apṛkta test is applied after secondary i loss and after the
dual replacement. It sees an aspirate, when present, as just one sound. -/
theorem single (a : Address) (b : B062.Sounds) (e : Ending a b) :
    VerbAlternation.Single (affix a b) ↔
    a.tense = .imperfect ∧ a.slot.count = .one := by
  rw [← VerbAlternation.single_iff,VerbAlternation.single,Bool.and_eq_true,
      VerbAlternation.hal_iff,and_iff_right (hal a b e),beq_iff_eq]
  rw [(ending_iff _ _).mp e]
  rcases a with ⟨t,⟨r,n⟩⟩
  cases t <;> cases r <;> cases n <;> decide

inductive Grade where | weak | guna | vrddhi
  deriving DecidableEq

def left : Root → Text
  | .mix => ['y']
  | .cover => ['U','r','R']

def stem (r : Root) (g : Grade) :=
  left r ++ [match g with | .weak => 'u' | .guna => 'o' | .vrddhi => 'O']

def boundary (r : Root) (a : Suffix) (luk : Bool) (g : Grade) :
    VerbAlternation.Boundary :=
  {word := String.mk (stem r .weak), a, vikLuk := luk, out := stem r g}

def regular (r : Root) (a : Suffix) :=
  VerbAlternation.regularRun
    {left := left r, trial := 'u', right := [], a, out := stem r .guna}

def boost (r : Root) (a : Suffix) (luk : Bool) :=
  VerbAlternation.shortURun (boundary r a luk .vrddhi)

def both (r : Root) (a : Suffix) (luk : Bool) :=
  VerbAlternation.urnuRun (boundary r a luk .guna)

def alone (r : Root) (a : Suffix) (luk : Bool) :=
  VerbAlternation.oneRun (boundary r a luk .guna)

/-- Arbitration only sees the root, śap history, effective sounds and
the marked affix. It cannot inspect the tense or agreement features. -/
def choose (r : Root) (a : Suffix) (luk : Bool) : List Grade :=
  if alone r a luk then [.guna]
  else if boost r a luk then
    if both r a luk && regular r a then [.vrddhi,.guna] else [.vrddhi]
  else if regular r a then [.guna] else [.weak]

private theorem regular_iff (r : Root) (a : Suffix) :
    regular r a = true ↔ VerbAlternation.Free a := by
  rw [regular,VerbAlternation.exactRegular.iff_spec]
  refine ⟨fun h => h.1,fun h => ⟨h,rfl,⟨['o'],?_,rfl⟩⟩⟩
  exact .inr (.inl ⟨.inl rfl,rfl⟩)

private theorem boost_iff (r : Root) (a : Suffix) (l : Bool) :
    boost r a l = true ↔ VerbAlternation.Strong a ∧ l = true := by
  rw [boost,VerbAlternation.exactShortU.iff_spec]
  exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,rfl,⟨left r,rfl,rfl⟩⟩⟩

private theorem both_iff (r : Root) (a : Suffix) (l : Bool) :
    both r a l = true ↔ r = .cover ∧ VerbAlternation.Strong a ∧
      ¬ VerbAlternation.Single a := by
  rw [both,VerbAlternation.exactUrnu.iff_spec]
  cases r with
  | mix =>
    constructor
    · intro h
      exact False.elim ((by decide : String.mk (stem .mix .weak) ≠ "UrRu") h.1)
    · intro h
      cases h.1
  | cover =>
    exact ⟨fun h => ⟨rfl,h.2.1,h.2.2.1⟩, fun h => ⟨rfl,h.2.1,h.2.2,.inr rfl⟩⟩

private theorem alone_iff (r : Root) (a : Suffix) (l : Bool) :
    alone r a l = true ↔ r = .cover ∧ VerbAlternation.Single a ∧ .p ∈ a.marks := by
  rw [alone,VerbAlternation.exactOne.iff_spec]
  cases r with
  | mix =>
    constructor
    · intro h
      exact False.elim ((by decide : String.mk (stem .mix .weak) ≠ "UrRu") h.1)
    · intro h
      cases h.1
  | cover =>
    exact ⟨fun h => ⟨rfl,h.2.1,h.2.2.1⟩,fun h => ⟨rfl,h.2.1,h.2.2,rfl⟩⟩

/-- Independent distribution stated entirely in terms of the input cell.
The dual has the inherited short u. In the singular, only ūrṇu licenses
o and only its imperfect excludes au. -/
def Allowed (r : Root) (a : Address) (g : Grade) :=
  (a.slot.count = .two ∧ g = .weak) ∨
  (a.slot.count = .one ∧
    ((g = .vrddhi ∧ (r = .mix ∨ a.tense = .present)) ∨
     (g = .guna ∧ r = .cover)))

-- connects: Panini.Certified.AgreementEndings | Panini.Certified.VerbAlternation | grade_iff | Final i loss feeds the single-consonant exception that removes au for ūrṇu but leaves it obligatory for yu.
-- connects: Panini.Certified.Retention | Panini.Certified.VerbAlternation | grade_iff | Even with a consonant surviving in both dual replacements the inherited ṅit status excludes regular guṇa.
theorem grade_iff (r : Root) (a : Address) (b : B062.Sounds)
    (h : Ending a b) (g : Grade) :
    g ∈ choose r (affix a b) true ↔ Allowed r a g := by
  have p : Mark.p ∈ (affix a b).marks ↔ a.slot.count = .one := by
    rw [marks]
    cases a.slot.count <;> simp
  simp only [choose,alone_iff,boost_iff,Bool.and_eq_true,both_iff,regular_iff,
    VerbAlternation.Strong,hal a b h,p,single a b h,free a b h,Allowed]
  cases a.slot.count <;> cases a.tense <;> cases r <;> simp

theorem choice_bound (r : Root) (a : Suffix) (l : Bool) :
    (choose r a l).length ≤ 2 := by
  unfold choose
  split
  · decide
  · split <;> split <;> decide

/-! The first pass carries the actual body and its agreement address.
All branches reaching the grade pass are shown to admit continuation. -/

structure Edge where
  root : Root
  addr : Address
  body : B062.Sounds
  luk : Bool

def focus (q : Input) (k : Slot) : Edge :=
  let a : Address := ⟨q.tense,k⟩
  ⟨q.root,a,a.body,opened q⟩

def start : Pass Input Slot Edge where
  accepts := Domain
  allows q k e := Controls q k ∧ e = focus q k
  run q := (select q).toList.map fun k => (k,focus q k)
  checked := by
    intro q k e
    simp [select_iff,eq_comm (a := e)]
    constructor
    · rintro ⟨a,c,rfl,f⟩
      exact ⟨c,f⟩
    · exact fun h => ⟨k,h.1,rfl,h.2⟩
  progress := by
    intro q
    simp [domain_iff]

def join (r : Root) (b : B062.Sounds) (g : Grade) : Text :=
  stem r g ++ b.map code

def Ready (e : Edge) := e.luk = true ∧ Ending e.addr e.body

def finish (e : Edge) : List (Grade × Text) :=
  if e.luk && validate e.addr e.body then
    (choose e.root (affix e.addr e.body) e.luk).map fun g => (g,join e.root e.body g)
  else []

def Final (e : Edge) (g : Grade) (w : Text) :=
  Ready e ∧ Allowed e.root e.addr g ∧ w = join e.root e.body g

theorem finish_iff (e : Edge) (g : Grade) (w : Text) :
    (g,w) ∈ finish e ↔ Final e g w := by
  have guard : (e.luk && validate e.addr e.body) = true ↔ Ready e := by
    rw [Bool.and_eq_true,validate_iff,Ready]
  rw [finish,Final]
  by_cases h : Ready e
  · rw [if_pos (guard.mpr h)]
    simp only [h,true_and,h.1,List.mem_map,Prod.mk.injEq,grade_iff _ _ _ h.2]
    constructor
    · rintro ⟨a,c,rfl,f⟩
      exact ⟨c,f.symm⟩
    · exact fun u => ⟨g,u.1,rfl,u.2.symm⟩
  · rw [if_neg (fun z => h (guard.mp z))]
    simp [h]

def witness (r : Root) (a : Address) : Grade :=
  match a.slot.count, r with
  | .two, _ => .weak
  | .one, .cover => .guna
  | .one, .mix => .vrddhi

theorem witness_allowed (r : Root) (a : Address) : Allowed r a (witness r a) := by
  unfold Allowed witness
  cases a.slot.count <;> cases r <;> simp

def lastPass : Pass Edge Grade Text where
  accepts := Ready
  allows := Final
  run := finish
  checked := finish_iff
  progress e :=
    ⟨fun h => ⟨witness e.root e.addr,_,h,witness_allowed _ _,rfl⟩,
     fun ⟨_,_,h,_,_⟩ => h⟩

theorem feeds : start.Feeds lastPass := by
  intro q k e h
  change Controls q k ∧ e = focus q k at h
  rcases h with ⟨c,rfl⟩
  exact ⟨(opened_iff _).mpr c.1,(ending_iff _ _).mpr rfl⟩

def pipeline := start.chain lastPass feeds

def run (q : Input) : List Text := pipeline.outputs q

/-- The specification quantifies over an actual licensed ending, with
no reference to the priority procedure, tests, or candidate lists. -/
def Realizes (q : Input) (w : Text) :=
  ∃ k b g, Controls q k ∧ Ending ⟨q.tense,k⟩ b ∧ Allowed q.root ⟨q.tense,k⟩ g ∧
    w = join q.root b g

-- connects: Panini.Whole.Agreement | Panini.Certified.VerbAlternation | run_iff | A counted controller and its associated pronoun fix the marked ending whose surviving length determines the available grades.
-- connects: Panini.Certified.RootChanges | Panini.Certified.AgreementEndings | run_iff | Only a verified adādi śap loss exposes the same personal ending that was licensed at the agreement address.
theorem run_iff (q : Input) (w : Text) : w ∈ run q ↔ Realizes q w := by
  rw [run,Pass.realizes]
  change (∃ p : Slot × Edge × Grade,
    (Controls q p.1 ∧ p.2.1 = focus q p.1) ∧ Final p.2.1 p.2.2 w) ↔ _
  constructor
  · rintro ⟨⟨k,e,g⟩,⟨c,he⟩,f⟩
    change e = focus q k at he
    subst e
    exact ⟨k,_,g,c,f.1.2,f.2⟩
  · rintro ⟨k,b,g,c,h,u,v⟩
    have hb := (ending_iff _ _).mp h
    subst b
    exact ⟨(k,focus q k,g),⟨c,rfl⟩,⟨(opened_iff _).mpr c.1,h⟩,u,v⟩

theorem sound {q : Input} {w : Text} (h : w ∈ run q) : Realizes q w :=
  (run_iff _ _).mp h

theorem complete {q : Input} {w : Text} (h : Realizes q w) : w ∈ run q :=
  (run_iff _ _).mpr h

theorem progress (q : Input) : Domain q ↔ ∃ w, w ∈ run q := by
  constructor
  · intro d
    obtain ⟨k,c⟩ := (domain_iff q).mp d
    let a : Address := ⟨q.tense,k⟩
    exact ⟨join q.root a.body (witness q.root a),
      complete ⟨k,a.body,witness q.root a,c,(ending_iff _ _).mpr rfl,witness_allowed _ _,rfl⟩⟩
  · rintro ⟨w,h⟩
    obtain ⟨k,_,_,c,_⟩ := sound h
    exact (domain_iff _).mpr ⟨k,c⟩

theorem reject (q : Input) : run q = [] ↔ ¬ Domain q := by
  rw [progress]
  cases run q <;> simp

/-- Both passes are total. Agreement contributes at most one address,
and there are at most two continuations, without fuel or recursion. -/
theorem run_bound (q : Input) : (run q).length ≤ 2 := by
  have bound (e : Edge) : (lastPass.outputs e).length ≤ 2 := by
    change ((finish e).map Prod.snd).length ≤ 2
    rw [List.length_map]
    unfold finish
    split
    · rw [List.length_map]
      exact choice_bound _ _ _
    · decide
  rw [run,pipeline,Pass.outputs_chain]
  change ((((select q).toList.map (fun k => (k,focus q k))).map Prod.snd).flatMap
    lastPass.outputs).length ≤ 2
  cases select q with
  | none => exact Nat.zero_le _
  | some k => simpa using bound (focus q k)

/-! Executable controls are read at the same root/ending interval. -/

private def ex (r : Root) (t : Tense) (n : Nat) : Input :=
  {root := r, tense := t, actor := ⟨8,n⟩}

private def toYou (x : Input) (id : Nat) : Input :=
  {x with associate := some ⟨.yusmad,id,.understood⟩}

example : run (ex .cover .present 1) = ["UrROti".toList,"UrRoti".toList] := by decide
example : run (ex .cover .imperfect 1) = ["UrRot".toList] := by decide
example : "UrROt".toList ∉ run (ex .cover .imperfect 1) := by decide
example : run (ex .mix .imperfect 1) = ["yOt".toList] := by decide
example : "yot".toList ∉ run (ex .mix .imperfect 1) := by decide
example : run (toYou (ex .cover .imperfect 1) 8) = ["UrRos".toList] := by decide
example : run (toYou (ex .cover .imperfect 1) 7) = ["UrRot".toList] := by decide
example : run (ex .mix .present 2) = ["yutas".toList] := by decide
example : "yotas".toList ∉ run (ex .mix .present 2) := by decide
example : run (ex .cover .imperfect 2) = ["UrRutAm".toList] := by decide
example : run (toYou (ex .cover .imperfect 2) 8) = ["UrRutam".toList] := by decide
example : run (toYou (ex .mix .present 2) 8) = ["yuTas".toList] := by decide
example : run {(ex .mix .present 1) with group := .juhotyadi} = [] := by decide
example : run (ex .cover .imperfect 0) = [] := by decide
example : run (ex .cover .imperfect 3) = [] := by decide
example : run {(ex .cover .present 1) with
    associate := some ⟨.asmad,8,.spoken⟩} = [] := by decide

end Panini.Whole.WeakGrade
