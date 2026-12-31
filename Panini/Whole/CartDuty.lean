import Panini.Whole.DutyName
import Panini.Whole.ObjectsFromEvents
import Panini.Whole.Dependent
import Panini.Certified.EndingChanges

/-!
# An object of the act as the source of a 4.4.75–84 taddhita

The construction asks for the agent's derivative on the branch of
4.1.82. It supplies neither case nor suffix. Determine the karman of
the act from the principal's ranking or parallel effects. Check the
numbered accusative on that same occurrence, taking prior exponents into
account. With labdhā the whole kṛt-dependent competition intervenes.
The tṛn and tṛc analyses of the same spelling behave differently here.

The lexical input is an analysed IAST simple stem or two nonempty
members. The first support is the target participant. The other term
denotes the principal of the same event. Their token identifiers are
distinct. The event number also identifies their semantic relation.
Assume truthful scene, number, memberships, lexical senses (including
the yoke), instrument possibilities, wedding roles, and head analyses.
The finite readings use ordinary object case, without ellipsis. Only
the gain reading uses a derived predicate, with no competing siblings.
We do not check formation of labdhā itself.

Use the Kāśikā reading of 4.4.75–84 in SemanticSuffixes. The ratha
extension is included. Directional dhurā supplements and extensions
to compound-final ploughs or carts are excluded. The later anna
prescription is separate. Output is the source sup citation and marked
attachment with isolated marker-free sounds in SLP1. Initial ḍh and
kh expand before junction, ṭh uses DutyName's segmental competition,
and luk silences the entire kha. There is no claim about stem changes,
retroflexion, feminine formation, accent or surface inflection.

https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.77.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.81.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.83.htm
Nyāsa on the cancellation of the genitive by 2.3.69
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.84.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
-/

namespace Panini.Whole.CartDuty

open Batch Certified SemanticSuffixes
open B091 (Base Outcome)
open CaseAssignment (Unexpressed)
open FeminineDerivations.Domain

inductive Agentive where
  | trn | trc
  deriving DecidableEq

inductive Mode where
  | carrying (kind : Bearing)
  | piercing (actual : Instrument) (possible : List Instrument)
  | acquiring (head : Agentive)

structure Request where
  base : Base
  mode : Mode
  scene : B015.Scene
  actor : Nat
  actorLemma : String
  target : Nat
  rank : Nat → Relations.Scale
  effects : List (Nat × Nat) := []
  parallels : List Relations.Reference := []
  token : Nat := 1
  group : Nat := 1
  basis : Feminines.Basis := .stem
  count : B063.Count := .sg
  marks : List CaseAssignment.Expression := []
  bride : Bool := false
  carrier : B092.Carrier := .other
  name : Bool := false

def event (x : Request) : ObjectsFromEvents.Action :=
  {scene := x.scene, target := x.target, token := x.token, marks := x.marks,
   grounds := .effects .other x.actor x.rank x.effects x.parallels,
   wording := match x.mode with | .acquiring _ => .derived | _ => .finite}

def objectSlot (x : Request) : CaseAssignment.Argument :=
  ⟨⟨x.token,x.target,.object⟩,x.marks⟩

def dependent (x : Request) (a : Agentive) : Dependent.Facts :=
  {g := {argument := objectSlot x,
         head := {affix := match a with | .trn => .trn | .trc => .other,
                  reversed := ['ṛ','t'], root := "labh"}}}

/-- In the tṛc control the object genitive survives. The same sounds
alone therefore cannot supply the support for the taddhita. -/
theorem dependent_acc (x : Request) (a : Agentive) :
    Dependent.test.accept (Cases.canonical (dependent x a) x.count .acc) = true ↔
      Unexpressed (objectSlot x) ∧ a = .trn := by
  rw [Dependent.test.agrees]
  change Dependent.test.plan.permits _ _ _ ↔ _
  rw [Dependent.row_iff]
  cases a <;>
    simp [Dependent.Row, Dependent.Fallback, Dependent.Genitive, Dependent.Eligible,
      Dependent.Restored, Dependent.Survives, Dependent.Blocked, Dependent.Special,
      Dependent.Priority, Dependent.coarse, CaseOptions.Participant, CaseOptions.Prohibited,
      CaseOptions.Varies, dependent, objectSlot, Arguments.row]

def ordinary (x : Request) :=
  Objects.plan.accept (Cases.canonical (ObjectsFromEvents.act (event x)) x.count .acc)

theorem finite_acc (x : Request)
    (h : (event x).wording = .finite) :
    ordinary x = true ↔ Unexpressed (objectSlot x) := by
  rw [ordinary, Objects.plan.agrees, Objects.permission]
  simp [Objects.Allowed, Objects.Omitted, ObjectsFromEvents.act, CaseAssignment.ObjectIn, h]
  rfl

def accusative (x : Request) :=
  ObjectsFromEvents.offered (event x) &&
    match x.mode with
    | .acquiring a => Dependent.test.accept (Cases.canonical (dependent x a) x.count .acc)
    | _ => ordinary x

def Argument (x : Request) :=
  ObjectsFromEvents.Supported (event x) ∧ Unexpressed (objectSlot x) ∧
    ∀ a, x.mode = .acquiring a → a = .trn

-- connects: Panini.Whole.ObjectsFromEvents | Panini.Whole.Dependent | argument_iff | The designated target must still admit the numbered accusative even under a homophonous kṛt head.
theorem argument_iff (x : Request) : accusative x = true ↔ Argument x := by
  rw [accusative, Bool.and_eq_true, ObjectsFromEvents.offered_iff, Argument]
  apply and_congr_right
  intro _
  cases h : x.mode with
  | acquiring a => simp [dependent_acc]
  | _ => simpa using finite_acc x (by simp [event,h])

inductive Ground where
  | equipment | shaft | allShafts | single | cart | plough | escort | pierce | gain
  deriving DecidableEq, Repr

def number : Ground → Nat
  | .equipment => 76 | .shaft => 77 | .allShafts => 78 | .single => 79
  | .cart => 80 | .plough => 81 | .escort => 82 | .pierce => 83 | .gain => 84

def key : Base → String
  | .simple w => w
  | .compound a b => a ++ "+" ++ b

def filled : Base → Bool
  | .simple w => w != ""
  | .compound a b => a != "" && b != ""

def WellFormed : Base → Prop
  | .simple w => w ≠ ""
  | .compound a b => a ≠ "" ∧ b ≠ ""

theorem filled_iff (b : Base) : filled b = true ↔ WellFormed b := by
  cases b <;> simp [filled, WellFormed]

def frame (x : Request) (g : Ground) : FeminineDerivations.Domain.Construction :=
  ⟨44000 + number g, ⟨x.target,key x.base,x.basis,x.group⟩, [⟨x.actor,x.actorLemma,.stem,x.token⟩]⟩

def authorized (x : Request) (g : Ground) :=
  x.actorLemma != "" && (test yatScope ⟨⟨4,4,number g⟩,.overt .yat⟩ &&
    allow ⟨frame x g,.authorize x.target (key x.base)⟩)

def Linked (x : Request) :=
  x.actorLemma ≠ "" ∧ Feminines.Nominal x.basis ∧ x.actor ≠ x.target ∧ x.token = x.group

theorem authorization (x : Request) (g : Ground) :
    authorized x g = true ↔ Linked x := by
  have b : 75 < number g ∧ number g ≤ 84 := by cases g <;> decide
  have u : number g ≤ 144 := by omega
  have l : 41082 < 44000 + number g := by omega
  have r : 44000 + number g < 53001 := by omega
  simp only [authorized, Bool.and_eq_true, exactYatScope.iff_spec, exactChoice.iff_spec]
  simp [b.1,u,allowSpec,Valid,Related,frame,l,r,Linked]

inductive Mark where
  | yat | dhak | kha | lostKha | an | thak
  deriving DecidableEq, Repr

def marked : Mark → Outcome
  | .yat => .overt .yat
  | .dhak => .overt .«ḍhak»
  | .kha => .overt .kha
  | .lostKha => .luk .kha
  | .an => .overt .«aṇ»
  | .thak => .overt .«ṭhak»

theorem marked_eq (a b : Mark) : marked a = marked b ↔ a = b := by
  cases a <;> cases b <;> decide

def journey (x : Request) : Transport :=
  ⟨x.base,.acc,match x.mode with | .carrying b => b | _ => .other⟩

def puncture (x : Request) : Pierce :=
  match x.mode with
  | .piercing a p => ⟨.acc,true,a,p⟩
  | _ => ⟨.acc,false,.none,[]⟩

def prize (x : Request) : Gain :=
  ⟨match x.base with | .simple w => w | _ => "", .acc,
   match x.mode with | .acquiring _ => true | _ => false⟩

/-- The only support requested here is the accusative. Its actual
availability is computed once at the entry to the search. -/
def assess (x : Request) (g : Ground) (m : Mark) : Bool :=
  let t := journey x
  let q : Query Transport Outcome := ⟨t,marked m⟩
  match g with
  | .equipment => test (haul apparatus) q
  | .shaft => test (haul (shaft (.simple "dhur"))) q
  | .allShafts => test (haul (shaft (.compound "sarva" "dhurā"))) q
  | .single => test (haul (shaft (.compound "eka" "dhurā"))) q
  | .cart => test (haul (implementMenu .cart)) q
  | .plough => test (haul (implementMenu .plough)) q
  | .escort => test wedding ⟨⟨t,x.bride,x.carrier,x.name⟩,marked m⟩
  | .pierce => test pierces ⟨puncture x,marked m⟩
  | .gain => m == .yat && test obtains ⟨prize x,.yat⟩

/-- Independent semantic and lexical grounds, without a search list.
The heading alone gives no yat on a cart or on unlisted loads. -/
def License (x : Request) (g : Ground) (m : Mark) : Prop :=
  match g with
  | .equipment => x.mode = .carrying .convey ∧
      (x.base = .simple "ratha" ∨ x.base = .simple "yuga" ∨
       x.base = .simple "prāsaṅga" ∨ ∃ w, x.base = .compound w "ratha") ∧ m = .yat
  | .shaft => x.mode = .carrying .convey ∧ x.base = .simple "dhur" ∧
      (m = .yat ∨ m = .dhak)
  | .allShafts => x.mode = .carrying .convey ∧ x.base = .compound "sarva" "dhurā" ∧
      m = .kha
  | .single => x.mode = .carrying .convey ∧ x.base = .compound "eka" "dhurā" ∧
      (m = .kha ∨ m = .lostKha)
  | .cart => x.mode = .carrying .convey ∧ x.base = .simple "śakaṭa" ∧ m = .an
  | .plough => x.mode = .carrying .convey ∧
      (x.base = .simple "hala" ∨ x.base = .simple "sīra") ∧ m = .thak
  | .escort => x.carrier = .groomFriend ∧ x.bride ∧ x.name ∧
      x.mode = .carrying .convey ∧ x.base = .simple "janī" ∧ m = .yat
  | .pierce => (∃ a p, x.mode = .piercing a p ∧ a ≠ .bow ∧ .bow ∉ p) ∧ m = .yat
  | .gain => m = .yat ∧ (∃ a, x.mode = .acquiring a) ∧
      (x.base = .simple "dhana" ∨ x.base = .simple "gaṇa")

theorem assess_iff (x : Request) (g : Ground) (m : Mark) :
    assess x g m = true ↔ License x g m := by
  have j : (journey x).action = .convey ↔ x.mode = .carrying .convey := by
    cases e : x.mode <;> simp [journey,e]
  have y : marked m = .overt .yat ↔ m = .yat := marked_eq m .yat
  have d : marked m = .overt .«ḍhak» ↔ m = .dhak := marked_eq m .dhak
  have k : marked m = .overt .kha ↔ m = .kha := marked_eq m .kha
  have z : marked m = .luk .kha ↔ m = .lostKha := marked_eq m .lostKha
  have a : marked m = .overt .«aṇ» ↔ m = .an := marked_eq m .an
  have t : marked m = .overt .«ṭhak» ↔ m = .thak := marked_eq m .thak

  cases g <;> simp only [assess, License, Bool.and_eq_true, beq_iff_eq,
    exactApparatus.iff_spec, exactDhur.iff_spec, exactAllShafts.iff_spec,
    exactOneShaft.iff_spec, exactCart.iff_spec, exactPlough.iff_spec, exactBride.iff_spec,
    exactPierce.iff_spec, exactGain.iff_spec, j, y,d,k,z,a,t, finalMember,
    show (journey x).source = .acc from rfl, show (journey x).base = x.base from rfl,
    true_and, and_true, eq_self]
  · cases h : x.mode <;> simp [puncture,h,and_assoc]
  · cases h : x.mode <;> cases b : x.base <;> simp [prize,h,b]

/-- A finite search index. Its adequacy follows from License, including
both explicit alternatives and the optional whole loss. -/
def trials : List (Ground × Mark) :=
  [(.equipment,.yat),(.shaft,.yat),(.shaft,.dhak),(.allShafts,.kha),(.single,.kha),
   (.single,.lostKha),(.cart,.an),(.plough,.thak),(.escort,.yat),(.pierce,.yat),(.gain,.yat)]

theorem indexed {x : Request} {g : Ground} {m : Mark} (h : License x g m) :
    (g,m) ∈ trials := by
  cases g <;> simp [License] at h <;> simp [trials] <;> exact by
    first | exact h.2.2 | exact h.2.2.2.2.2 | exact h.2 | exact h.1

def Source (x : Request) := WellFormed x.base ∧ Argument x ∧ Linked x

def search (x : Request) : List (Ground × Mark) :=
  if filled x.base && accusative x then
    trials.filter fun p => assess x p.1 p.2 && authorized x p.1
  else []

theorem search_iff (x : Request) (g : Ground) (m : Mark) :
    (g,m) ∈ search x ↔ Source x ∧ License x g m := by
  unfold search
  split
  · rename_i ok
    rw [Bool.and_eq_true, filled_iff, argument_iff] at ok
    rw [List.mem_filter, Bool.and_eq_true, assess_iff, authorization]
    exact ⟨fun h => ⟨⟨ok.1,ok.2,h.2.2⟩,h.2.1⟩,
      fun h => ⟨indexed h.2,h.2,h.1.2.2⟩⟩
  · rename_i no
    rw [Bool.and_eq_true, filled_iff, argument_iff] at no
    exact iff_of_false (by simp) (fun h => no ⟨h.1.1,h.1.2.1⟩)

structure Attachment where
  actor : Nat
  target : Nat
  base : Base
  citation : String
  mark : Mark
  deriving Repr, DecidableEq

def attach (x : Request) (m : Mark) : Attachment :=
  ⟨x.actor,x.target,x.base,B063.sup .acc x.count,m⟩

def Eligible (x : Request) := Source x ∧ ∃ g m, License x g m

def choose : Pass Request Ground Attachment where
  accepts := Eligible
  allows x g p := Source x ∧ License x g p.mark ∧ p = attach x p.mark
  run x := (search x).map fun p => (p.1,attach x p.2)
  checked := by
    intro x g p
    simp only [List.mem_map, Prod.exists, search_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨_,m,⟨s,l⟩,rfl,rfl⟩
      exact ⟨s,l,rfl⟩
    · rintro ⟨s,l,e⟩
      exact ⟨g,p.mark,⟨s,l⟩,rfl,e.symm⟩
  progress := by
    intro x
    constructor
    · rintro ⟨s,g,m,l⟩
      exact ⟨g,attach x m,s,l,rfl⟩
    · rintro ⟨g,p,s,l,_⟩
      exact ⟨s,g,p.mark,l⟩


/-! The second pass has no access to the original semantic request.
The selected mark and the ending of its host determine the sounds.
In particular the silent branch never exposes kh to 7.1.2. -/

def last : Base → String
  | .simple w | .compound _ w => w

def finalCode (b : Base) : RootGrades.Ending :=
  .other (DutyName.lastCode ((last b).toList.getLast?.getD '_'))

def change (c : Char) (s : List Char) : EndingChanges.Initial :=
  ⟨.otherAffix,[c,'a'],[],s⟩

def expose (b : Base) : Mark → List Char
  | .yat => ['y','a']
  | .dhak => if EndingChanges.initialRun (change 'Q' ['e','y','a'])
      then ['e','y','a'] else ['Q','a']
  | .kha => if EndingChanges.initialRun (change 'K' ['I','n','a'])
      then ['I','n','a'] else ['K','a']
  | .lostKha => []
  | .an => ['a']
  | .thak => (DutyName.segment (finalCode b) (DutyName.residue .thak)).2

def Visible (b : Base) (m : Mark) (s : List Char) : Prop :=
  match m with
  | .yat => s = ['y','a']
  | .dhak => EndingChanges.InitialChange (change 'Q' s)
  | .kha => EndingChanges.InitialChange (change 'K' s)
  | .lostKha => s = []
  | .an => s = ['a']
  | .thak => ∃ op, DutyName.Segment (finalCode b) ['W','a'] op s

theorem exposed_iff (b : Base) (m : Mark) (s : List Char) :
    s = expose b m ↔ Visible b m s := by
  cases m with
  | dhak | kha =>
    simp [expose, Visible, EndingChanges.exactInitial.iff_spec, EndingChanges.InitialChange,
      change, exists_or]
  | thak =>
    simp only [Visible, expose, DutyName.residue, ← DutyName.segment_iff]
    cases DutyName.segment (finalCode b) ['W','a']
    simp [eq_comm]
  | _ => rfl

structure Result where
  history : Attachment
  sounds : List Char
  deriving DecidableEq, Repr

def finish : Pass Attachment Unit Result where
  accepts _ := True
  allows p _ z := z.history = p ∧ Visible p.base p.mark z.sounds
  run p := [((),⟨p,expose p.base p.mark⟩)]
  checked := by
    rintro p ⟨⟩ ⟨q,s⟩
    simp [exposed_iff]
  progress := by
    intro p
    exact iff_of_true trivial ⟨(),⟨p,expose p.base p.mark⟩,rfl,(exposed_iff _ _ _).mp rfl⟩

theorem feeds : choose.Feeds finish := by intros _ _ _ _; trivial

def derive := choose.chain finish feeds

theorem continued {x : Request} {g : Ground} {p : Attachment}
    (h : (g,p) ∈ choose.run x) : ∃ y, ((g,p,()),y) ∈ derive.run x := by
  obtain ⟨⟨⟩,y,k⟩ := choose.continues finish feeds h
  exact ⟨y,k⟩

theorem productive (x : Request) : derive.run x ≠ [] ↔ Eligible x :=
  (derive.productive x).symm

/-- The first pass filters eleven candidate pairs. Each survivor has
exactly one continuation. All scans of the supplied scene, expression
history, instrument alternatives and lexical bases are finite. -/
theorem bounded (x : Request) : (derive.outputs x).length ≤ 11 := by
  rw [derive,Pass.outputs_chain]
  have h (ps : List Attachment) : (ps.flatMap finish.outputs).length = ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      exact Nat.add_comm 1 ps.length
  rw [h]
  simp only [choose,Pass.outputs,List.length_map]
  unfold search
  split
  · exact List.length_filter_le _ _
  · decide

def Meaning (x : Request) (y : Result) :=
  Source x ∧ (∃ g, License x g y.history.mark) ∧
    y.history = attach x y.history.mark ∧ Visible x.base y.history.mark y.sounds

-- connects: Panini.Whole.ObjectsFromEvents | Panini.Certified.SemanticSuffixes | complete | The event's designated object, its history of prior expression and the agent determine which accusative source can support any of the nine prescriptions.
-- connects: Panini.Whole.Dependent | Panini.Certified.SemanticSuffixes | complete | The labdhā reading uses the surviving accusative after genitive competition at the exact same object occurrence.
-- connects: Panini.Certified.FeminineDerivations | Panini.Certified.SemanticSuffixes | complete | The actual first nominal and event group must be authorized at the winning address inside the new yat heading.
-- connects: Panini.Certified.SemanticSuffixes | Panini.Certified.EndingChanges | complete | Only the live ḍhak and kha reach the initial substitution site, retaining both alternatives of dhur and both fates of ekadhurā.
-- connects: Panini.Certified.SemanticSuffixes | Panini.Whole.DutyName | complete | The explicit ṭhak on ploughs enters the segmental computation with its own host ending even outside the inherited ṭhak section.
theorem complete (x : Request) (y : Result) :
    y ∈ derive.outputs x ↔ Meaning x y := by
  rw [Pass.realizes]
  change (∃ t : Ground × Attachment × Unit,
    (Source x ∧ License x t.1 t.2.1.mark ∧ t.2.1 = attach x t.2.1.mark) ∧
    y.history = t.2.1 ∧ Visible t.2.1.base t.2.1.mark y.sounds) ↔ _
  constructor
  · rintro ⟨⟨g,p,⟨⟩⟩,⟨s,l,h⟩,e,v⟩
    change p = attach x p.mark at h
    have b : p.base = x.base := congrArg Attachment.base h
    rw [b] at v
    unfold Meaning
    rw [e]
    exact ⟨s,⟨g,l⟩,h,v⟩
  · rintro ⟨s,⟨g,l⟩,h,v⟩
    exact ⟨(g,attach x y.history.mark,()),⟨s,l,rfl⟩,h,v⟩

/-- Inverse query dropping address and all intermediate choices.
A loss recovers both the segmentation and the transport sense. -/
theorem silence_iff (x : Request) :
    (∃ y ∈ derive.outputs x, y.sounds = []) ↔
    Source x ∧ x.mode = .carrying .convey ∧ x.base = .compound "eka" "dhurā" := by
  constructor
  · rintro ⟨y,r,z⟩
    obtain ⟨s,⟨g,l⟩,_,v⟩ := (complete _ _).mp r
    rw [z,← exposed_iff] at v
    have m : y.history.mark = .lostKha := by
      cases a : y.history.mark with
      | lostKha => rfl
      | thak =>
        simp only [a,expose,DutyName.segment,DutyName.residue] at v
        split at v
        · contradiction
        · split at v <;> contradiction
      | _ => rw [a] at v; contradiction
    rw [m] at l
    cases g <;> simp [License] at l
    exact ⟨s,l⟩
  · rintro ⟨s,c,b⟩
    exact ⟨⟨attach x .lostKha,[]⟩,(complete _ _).mpr
      ⟨s,⟨.single,c,b,.inr rfl⟩,rfl,rfl⟩,rfl⟩

/-- Both overrides apply despite an active yat heading. -/
theorem implements (x : Request) (c : x.mode = .carrying .convey)
    (b : x.base = .simple "śakaṭa" ∨ x.base = .simple "hala" ∨ x.base = .simple "sīra")
    (y : Result) (h : y ∈ derive.outputs x) :
    (x.base = .simple "śakaṭa" ∧ y.history.mark = .an ∧ y.sounds = ['a']) ∨
    ((x.base = .simple "hala" ∨ x.base = .simple "sīra") ∧
      y.history.mark = .thak ∧ y.sounds = ['i','k','a']) := by
  obtain ⟨_,⟨g,l⟩,_,v⟩ := (complete _ _).mp h
  rw [← exposed_iff] at v
  rcases b with b|b|b <;> cases g <;> simp [License,c,b] at l
  · exact .inl ⟨b,l,by rw [v,l,b]; rfl⟩
  · exact .inr ⟨.inl b,l,by rw [v,l,b]; rfl⟩
  · exact .inr ⟨.inr b,l,by rw [v,l,b]; rfl⟩

private def cart : Request :=
  {base := .simple "śakaṭa", mode := .carrying .convey, actor := 1, actorLemma := "go", target := 2,
   scene := ⟨[1,2,3],[(1,2),(1,3)],[],[]⟩,
   rank := fun _ t => if t = 2 then 3 else 1}

private def outputs (x : Request) :=
  (derive.outputs x).map fun y => (y.history.mark,y.sounds)

example : outputs cart = [(.an,['a'])] ∧
    outputs {cart with base := .simple "sīra"} = [(.thak,['i','k','a'])] ∧
    outputs {cart with mode := .carrying .figurative} = [] ∧
    outputs {cart with target := 3} = [] ∧ outputs {cart with group := 9} = [] := by decide

example : outputs {cart with marks := [⟨⟨1,2,.object⟩,some .krt⟩]} = [] ∧
    outputs {cart with marks := [⟨⟨1,2,.agent⟩,some .krt⟩]} = [(.an,['a'])] ∧
    outputs {cart with base := .compound "parama" "ratha"} = [(.yat,['y','a'])] ∧
    outputs {cart with base := .compound "parama" "yuga"} = [] := by decide

example : outputs {cart with base := .simple "dhur"} =
      [(.yat,['y','a']),(.dhak,['e','y','a'])] ∧
    outputs {cart with base := .compound "eka" "dhurā"} =
      [(.kha,['I','n','a']),(.lostKha,[])] ∧
    outputs {cart with base := .compound "sarva" "dhurā"} =
      [(.kha,['I','n','a'])] := by decide

private def weddingDay : Request :=
  {cart with
    base := .simple "janī", actorLemma := "sakhī", bride := true,
    carrier := .groomFriend, name := true}

private def piercing : Request :=
  {cart with
    base := .simple "pāda", actorLemma := "śarkarā", count := .du,
    rank := fun _ _ => 0, effects := [(2,6)], parallels := [⟨[3],fun _ => 1,[(3,6)]⟩],
    mode := .piercing .none []}

private def gain : Request :=
  {cart with base := .simple "dhana", actorLemma := "nara", mode := .acquiring .trn}

example : outputs weddingDay = [(.yat,['y','a'])] ∧
    outputs {weddingDay with name := false} = [] ∧
    outputs piercing = [(.yat,['y','a'])] ∧
    outputs {piercing with mode := .piercing .none [.bow]} = [] ∧
    outputs {piercing with effects := [(2,7)]} = [] := by decide

example : (derive.outputs piercing).map (fun y => y.history.citation) = ["auṭ"] := by decide

example : outputs gain = [(.yat,['y','a'])] ∧
    outputs {gain with mode := .acquiring .trc} = [] ∧
    outputs {gain with base := .simple "anna"} = [] := by decide

end Panini.Whole.CartDuty
