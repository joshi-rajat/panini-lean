import Panini.Whole.Agreement
import Panini.Whole.Pass
import Panini.Certified.AugmentChoices
import Panini.Certified.PronounChanges
import Panini.Certified.VerbAlternation
import Panini.Certified.EchoVowels

/-!
# Two kinds of active liṅ at the ṛ boundary

Ordinary unprefixed agentive bhvādi hṛ and smṛ. Supply the active
reading, the liṅ sense, a counted controller and at most one associated
pronoun. No competing voice or class sign is pending. The eight slots
handled by 3.4.99–101 exclude jhi. We neither select the mood from a
clause nor extend the present/imperfect or aorist derivations.

The two liṅ readings have the same high initial augment. Only one
licenses śap, loss of the interior s sounds and then iy. In the other,
the marked y-initial exponent actually meets ṛ. Unlike the earlier
kṛ and pac examples this includes the competing *cluster* condition
and tests the ordinary grade against the effective immediate affix.

Both sides are returned separately in IAST, with yās and suṭ still
distinguishable before tripādī in a blessing. Stop before contraction,
y loss, changes to s clusters, pause and pitch realization. The
marker and high flag are historical. No Vedic alternation or claim
that these intermediate strings are attested words.

Readings from Kāśikā, with Nyāsa on retention of the final s of sip
and on the intrinsic cluster. In particular compare hriyāt and smaryāt
at 7.4.28–29 and the exclusive override at 3.4.116.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.103.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.104.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.79.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.80.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.29.htm
-/

namespace Panini.Whole.MoodAugment
open Batch Grammar Certified
open AgreementEndings (Cell Augmented)
open B062 (Sense Sounds)
abbrev Text := List Char
abbrev Slot := Personal.Agreement

inductive Root where | take | remember
  deriving DecidableEq

structure Request where
  root : Root
  sense : Sense
  agent : Personal.Party
  associate : Option B018.Associate := none

def cell (s : Sense) (a : Slot) : Cell :=
  {Origin.cell a .parasmai with mode := if s = .benediction then .wish else .ling}

def address (a : Slot) : B063.Slot :=
  ⟨.parasmai,
   match a.person with | .prathama => .third | .madhyama => .second | .uttama => .first,
   match a.number with | .eka => .sg | .dvi => .du | .bahu => .pl⟩

def base (a : Slot) := B062.secondary .para (Personal.person62 a.person)
  (Personal.number62 a.number)

def pending (s : Sense) (a : Slot) : AgreementEndings.Pending :=
  ⟨(cell s a).mode,.original (address a)⟩

def changed (s : Sense) (a : Slot) :=
  AgreementEndings.sharedRun .four ⟨cell s a,base a⟩ ||
  AgreementEndings.sharedRun .s ⟨cell s a,base a⟩ ||
  AgreementEndings.test AgreementEndings.loseI ⟨pending s a,base a⟩

def Secondary (s : Sense) (a : Slot) :=
  AgreementEndings.sharedSpec .four ⟨cell s a,base a⟩ ∨
  AgreementEndings.sharedSpec .s ⟨cell s a,base a⟩ ∨
  AgreementEndings.loseISpec ⟨pending s a,base a⟩

theorem changed_iff (s : Sense) (a : Slot) : changed s a = true ↔ Secondary s a := by
  simp only [changed,Secondary,Bool.or_eq_true,AgreementEndings.exactSecondaryFour.iff_spec,
    AgreementEndings.exactSecondaryS.iff_spec,AgreementEndings.exactSecondaryI.iff_spec,
    or_assoc]

theorem secondary_iff (s : Sense) (a : Slot) : Secondary s a ↔
    ¬ (a.person = .prathama ∧ a.number = .bahu) := by
  rw [← changed_iff]
  rcases a with ⟨p,n⟩
  cases s <;> cases p <;> cases n <;> decide

/-- The newly exposed t, including the t replacing th, is the target.
The s left by deleting i in sip is never a suṭ site. -/
theorem sut_iff (s : Sense) (a : Slot) :
    AgreementEndings.innerSpec .insertS ⟨cell s a,B062.sut (base a)⟩ ↔
    B062.Sound.t ∈ base a := by
  rw [← AgreementEndings.exactSut.iff_spec]
  rcases a with ⟨p,n⟩
  cases s <;> cases p <;> cases n <;> decide

def host (s : Sense) (a : Slot) : AgreementEndings.Host :=
  ⟨cell s a,B062.sut (base a)⟩

def insertions (s : Sense) (a : Slot) :=
  AgreementEndings.initial (some .ng) (host s a) ++
  AgreementEndings.initial (some .k) (host s a)

def Inserted (s : Sense) (a : Slot) (u : Augmented) :=
  AgreementEndings.augSpec (some .ng) ⟨host s a,u⟩ ∨
  AgreementEndings.augSpec (some .k) ⟨host s a,u⟩

theorem insertions_iff (s : Sense) (a : Slot) (u : Augmented) :
    u ∈ insertions s a ↔ Inserted s a u := by
  rw [insertions,List.mem_append,Inserted,← AgreementEndings.exactYasut.iff_spec,
    ← AgreementEndings.exactWish.iff_spec]
  simp only [AgreementEndings.test_iff]

def marked (s : Sense) (a : Slot) : Augmented :=
  (.y :: .aa :: .s :: B062.sut (base a),true,
    some (if s = .benediction then .k else .ng))

theorem insertions_eq (s : Sense) (a : Slot) : insertions s a = [marked s a] := by
  cases s <;> rfl

def designation (s : Sense) (a : Slot) (c : B063.Class) : Absolutives.Designation :=
  {basis := .dhatoh, personal := some (.ling,address a),
   markers := (B061.basic (cell s a).row (cell s a).slot).rightIt.toList,
   use := if s = .benediction then .blessing else .other, out := [c]}

def classify (s : Sense) (a : Slot) :=
  if Absolutives.benediction (designation s a .ardhadhatuka)
  then B063.Class.ardhadhatuka else .sarvadhatuka

def Effective (s : Sense) (a : Slot) (c : B063.Class) :=
  Absolutives.SarvaSpec (designation s a .sarvadhatuka) ∧
    ((Absolutives.BenedictionSpec (designation s a .ardhadhatuka) ∧ c = .ardhadhatuka) ∨
     (¬ Absolutives.BenedictionSpec (designation s a .ardhadhatuka) ∧ c = .sarvadhatuka))

theorem class_iff (s : Sense) (a : Slot) (c : B063.Class) :
    classify s a = c ↔ Effective s a c := by
  have h : Absolutives.SarvaSpec (designation s a .sarvadhatuka) :=
    (Absolutives.exactSarva.iff_spec _).mp rfl
  rw [Effective,and_iff_right h,← Absolutives.exactBenediction.iff_spec,classify]
  split <;> rename_i e <;> simp [e,eq_comm]

structure Edge where
  root : Root
  cls : B063.Class
  aug : Augmented
  deriving DecidableEq

def Edge.text (e : Edge) : Text := (AgreementEndings.spell e.aug.1).toList

def Controls (q : Request) (a : Slot) :=
  Agreement.CertifiedChoice q.agent q.associate .parasmai
    (Agreement.make .parasmai a.person a.number)

theorem controls_iff (q : Request) (a : Slot) :
    Controls q a ↔ Personal.controller q.agent q.associate = some a := by
  rw [Controls,Agreement.controls]
  exact and_iff_left rfl

def Domain (q : Request) :=
  0 < q.agent.count ∧ (3 ≤ q.agent.count → B018.agree q.agent.id q.associate ≠ .prathama)

theorem domain_iff (q : Request) :
    Domain q ↔ ∃ a, Controls q a ∧ Secondary q.sense a := by
  simp only [controls_iff,secondary_iff,Domain]
  cases h : Personal.controller q.agent q.associate with
  | none =>
    have hz := (Personal.controller_missing _ _).mp h
    simp [hz]
  | some a =>
    rcases a with ⟨p,n⟩
    obtain ⟨hp,hn⟩ := (Personal.controller_iff _ _ _ _).mp h
    rw [← hp]
    cases p <;> cases n <;> simp [Personal.CountFits] at hn ⊢ <;> omega

def prepare (q : Request) :=
  ((Personal.controller q.agent q.associate).toList.filter (changed q.sense)).flatMap fun a =>
    (insertions q.sense a).map fun u => (a,Edge.mk q.root (classify q.sense a) u)

def Issued (q : Request) (a : Slot) (e : Edge) :=
  Controls q a ∧ Secondary q.sense a ∧ e.root = q.root ∧
    Effective q.sense a e.cls ∧ Inserted q.sense a e.aug

-- connects: Panini.Whole.Agreement | Panini.Certified.AgreementEndings | prepare_iff | Classify the controller's actual secondary body before taking its high active augment.
theorem prepare_iff (q : Request) (a : Slot) (e : Edge) :
    (a,e) ∈ prepare q ↔ Issued q a e := by
  simp only [prepare,List.mem_flatMap,List.mem_filter,Option.mem_toList,
    List.mem_map,Prod.mk.injEq,changed_iff,insertions_iff,Issued,controls_iff,← class_iff]
  constructor
  · rintro ⟨_,⟨h,b⟩,u,i,rfl,rfl⟩
    exact ⟨h,b,rfl,rfl,i⟩
  · rcases e with ⟨r,c,u⟩
    rintro ⟨h,b,rfl',hc,i⟩
    exact ⟨a,⟨h,b⟩,u,i,rfl,by simp only [← rfl',hc]⟩

def start : Pass Request Slot Edge where
  accepts := Domain
  allows := Issued
  run := prepare
  checked := prepare_iff
  progress q := by
    rw [domain_iff]
    constructor
    · rintro ⟨a,h,b⟩
      refine ⟨a,⟨_,_,marked q.sense a⟩,h,b,rfl,(class_iff _ _ _).mp rfl,?_⟩
      rw [← insertions_iff,insertions_eq]
      exact List.mem_singleton.mpr rfl
    · rintro ⟨a,e,h,b,_⟩
      exact ⟨a,h,b⟩

/-! The next pass has no sense, person or number field. It can see
the high y-initial affix and its actual class and marker. -/

def Ready (e : Edge) :=
  e.text.head? = some 'y' ∧ e.aug.2.1 = true ∧
    e.aug.2.2 = some (if e.cls = .sarvadhatuka then .ng else .k)

instance (e : Edge) : Decidable (Ready e) := by unfold Ready; infer_instance

theorem accessible (q : Request) (a : Slot) (e : Edge) (h : Issued q a e) :
    Ready e := by
  rcases e with ⟨r,c,u⟩
  obtain ⟨_,_,_,hc,hu⟩ := h
  change Effective q.sense a c at hc
  change Inserted q.sense a u at hu
  rw [← class_iff] at hc
  rw [← insertions_iff,insertions_eq,List.mem_singleton] at hu
  subst c u
  rcases a with ⟨p,n⟩
  cases q.sense <;> cases p <;> cases n <;> exact ⟨rfl,rfl,rfl⟩

def onset : Root → Text
  | .take => ['h']
  | .remember => ['s','m']

def consonants (r : Root) := (onset r).map String.singleton

def site (e : Edge) : PastStems.Input :=
  {root := .lex (String.mk (onset e.root ++ ['ṛ'])),
   form := .vocalized ((consonants e.root).map PastStems.Sound.c) .rv [],
   current := none, next := .other (String.mk e.text), sarva := e.cls == .sarvadhatuka}

def sap (e : Edge) := PastStems.run PastStems.sap (PastStems.trial (site e) .sap)

theorem sap_iff (e : Edge) : sap e = true ↔ e.cls = .sarvadhatuka := by
  rw [sap,PastStems.exactSap.iff_spec]
  have g : PastStems.Gives (PastStems.trial (site e) .sap) .sap :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [PastStems.Sap,and_iff_left g]
  change PastStems.Stem (site e) ↔ _
  simp [PastStems.Stem,PastStems.Vacant,PastStems.Agent,site]

-- connects: Panini.Certified.Absolutives | Panini.Certified.PastStems | thematic_iff | The exclusive benedictive override removes the agentive śap site at the same finite ending.
theorem thematic_iff (q : Request) (a : Slot) (e : Edge) (h : Issued q a e) :
    sap e = true ↔ q.sense = .potential := by
  have cl := (class_iff _ _ _).mpr h.2.2.2.1
  rw [sap_iff,← cl]
  cases q.sense
  · exact iff_of_true rfl rfl
  · exact iff_of_false (by change B063.Class.ardhadhatuka ≠ .sarvadhatuka; decide) (by decide)

/-- The immediate affix for 7.3.84 is the sign when it is present.
The direct yāsuṭ boundary carries its own effective prohibition. For
the grade test only, spell the ending in SLP1. -/
def immediate (e : Edge) : VerbAlternation.Suffix :=
  if sap e then {cls := .sarva, text := ['a'], marks := [.p]}
  else
    {cls := if e.cls = .ardhadhatuka then .ardha else .sarva,
     text := e.text.map (fun c => if c = 'ā' then 'A' else c),
     marks := match e.aug.2.2 with
       | some .ng => [.yasNg] | some .k => [.k] | none => [],
     tin := true}

def regular (e : Edge) :=
  VerbAlternation.regularRun
    {left := onset e.root, trial := 'f', right := [], a := immediate e,
     out := onset e.root ++ ['a','r']}

-- connects: Panini.Certified.PastStems | Panini.Certified.VerbAlternation | regular_iff | Inserting śap changes the neighbour of ṛ, permitting regular grade only on the thematic path.
theorem regular_iff (e : Edge) (h : Ready e) :
    regular e = true ↔ e.cls = .sarvadhatuka := by
  rw [regular,VerbAlternation.exactRegular.iff_spec]
  have free : VerbAlternation.Free (immediate e) ↔ e.cls = .sarvadhatuka := by
    simp only [immediate,sap_iff,h.2.2,VerbAlternation.Free,VerbAlternation.Verbal]
    cases e.cls <;> simp
  constructor
  · exact fun b => free.mp b.1
  · intro hc
    exact ⟨free.mpr hc,rfl,['a','r'],.inr (.inr (.inl ⟨.inl rfl,rfl⟩)),rfl⟩

def liquid (e : Edge) : EchoVowels.Liquid :=
  let y := e.text.head? == some 'y'
  let sarva := e.cls == .sarvadhatuka
  ⟨[],consonants e.root,[],.vocalR,false,
    if y && !sarva then .benedictiveY else .other ⟨y,false,sarva,e.aug.2.2.isSome⟩⟩

def short (e : Edge) :=
  CompoundGender.check (EchoVowels.liquid EchoVowels.shortR ["r","i"])
    ⟨liquid e,consonants e.root ++ ["r","i"]⟩

def special (e : Edge) :=
  CompoundGender.check (EchoVowels.liquid EchoVowels.specialR B177.arGrade)
    ⟨liquid e,consonants e.root ++ ["a","r"]⟩

theorem short_iff (e : Edge) (h : Ready e) :
    short e = true ↔ e.cls = .ardhadhatuka ∧ e.root = .take := by
  rw [short,EchoVowels.exactShortRi.iff_spec]
  simp only [EchoVowels.ShortR,EchoVowels.LiquidAnswer,← EchoVowels.cluster_iff,
    EchoVowels.clusterRoot,liquid,h.1]
  cases e.root <;> cases e.cls <;> simp [consonants,onset]

theorem special_iff (e : Edge) (h : Ready e) :
    special e = true ↔ e.cls = .ardhadhatuka ∧ e.root = .remember := by
  rw [special,EchoVowels.exactSpecialR.iff_spec]
  simp only [EchoVowels.SpecialR,EchoVowels.LiquidAnswer,← EchoVowels.cluster_iff,
    EchoVowels.clusterRoot,liquid,h.1]
  cases e.root <;> cases e.cls <;> simp [consonants,onset]

inductive Path where | theme | ri | cluster
  deriving DecidableEq

def choose (e : Edge) : Option Path :=
  if sap e then if regular e then some .theme else none
  else if regular e then none
  else if special e then some .cluster
  else if short e then some .ri else none

/-- smṛ has ar on *both* paths, but only one is regular grade. -/
def Route (e : Edge) (p : Path) :=
  (e.cls = .sarvadhatuka ∧ p = .theme) ∨
  (e.cls = .ardhadhatuka ∧
    ((e.root = .take ∧ p = .ri) ∨ (e.root = .remember ∧ p = .cluster)))

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.EchoVowels | choose_iff | Direct kit blocks regular grade even where the cluster exception independently restores ar.
theorem choose_iff (e : Edge) (h : Ready e) (p : Path) :
    choose e = some p ↔ Route e p := by
  simp only [choose,sap_iff,regular_iff e h,special_iff e h,short_iff e h,Route]
  cases e.cls <;> cases e.root <;> simp [eq_comm]

def stem (r : Root) (p : Path) : Text :=
  onset r ++ match p with
    | .theme => ['a','r','a'] | .ri => ['r','i'] | .cluster => ['a','r']

/-! A final s exposed by loss of i is protected. This step scans the
actual augmented string and does not consult the original cell. We use
IAST for the deletion alphabet, which compares only dental s. -/

def deletion (e : Edge) : AugmentChoices.Deletion :=
  ⟨if e.cls = .sarvadhatuka then .sarva else .ardha,.ling,
   e.text.dropLast,e.text.getLast?.getD ' ',B168.deleteS e.text⟩

def trim (e : Edge) : Text :=
  if AugmentChoices.deleteRun (deletion e) then B168.deleteS e.text else e.text

def Reduced (e : Edge) (u : Text) :=
  (e.cls = .ardhadhatuka ∧ u = e.text) ∨
  (e.cls = .sarvadhatuka ∧ ∃ l z v, e.text = l ++ [z] ∧
    AugmentChoices.Strip l v ∧ u = v ++ [z])

private theorem split_last (e : Edge) (h : Ready e) :
    ∃ l z, e.text = l ++ [z] := by
  rcases List.eq_nil_or_concat e.text with z | ⟨l,b,hb⟩
  · have y := h.1
    rw [z] at y
    contradiction
  · exact ⟨l,b,by simpa using hb⟩

theorem delete_iff (e : Edge) (h : Ready e) :
    AugmentChoices.deleteRun (deletion e) = true ↔ e.cls = .sarvadhatuka := by
  obtain ⟨l,z,hz⟩ := split_last e h
  rw [AugmentChoices.exactDelete.iff_spec]
  simp only [AugmentChoices.Delete,deletion,hz,List.dropLast_concat,
    List.getLast?_concat,Option.getD_some]
  cases e.cls with
  | ardhadhatuka => simp
  | sarvadhatuka =>
    exact iff_of_true ⟨rfl,trivial,_,AugmentChoices.strip_complete l,by simp [B168.deleteS]⟩ rfl

theorem reduction_iff (e : Edge) (h : Ready e) (u : Text) :
    trim e = u ↔ Reduced e u := by
  simp only [trim,delete_iff e h,Reduced]
  by_cases hs : e.cls = .sarvadhatuka
  · simp only [hs,if_true,reduceCtorEq,false_and,false_or,true_and]
    constructor
    · rintro rfl
      obtain ⟨l,z,hz⟩ := split_last e h
      exact ⟨l,z,_,hz,AugmentChoices.strip_complete l,by simp [hz,B168.deleteS]⟩
    · rintro ⟨l,z,v,hz,hv,rfl⟩
      simp [hz,B168.deleteS,hv.sound]
  · have ha : e.cls = .ardhadhatuka := by cases c : e.cls <;> simp [c] at hs ⊢
    simp [ha,eq_comm]

def contact (e : Edge) (left u v : Text) : PronounChanges.Verbal :=
  {stem := left, root := .other, suffix := u, classes := [e.cls],
   it := match e.aug.2.2 with
     | some .ng => [.«ṅ»] | some .k => [.k] | none => [],
   ling := true, result := (left,v)}

def exchange (e : Edge) (left u : Text) :=
  let v := 'i' :: 'y' :: u.drop 2
  if PronounChanges.optative (contact e left u v) then v else u

def Site (e : Edge) (left u : Text) :=
  (∃ a, left = a ++ ['a']) ∧ e.cls = .sarvadhatuka ∧
  ∃ t, u = 'y' :: 'ā' :: t

def Joined (e : Edge) (left u v : Text) :=
  (Site e left u ∧ ∃ t, u = 'y' :: 'ā' :: t ∧ v = 'i' :: 'y' :: t) ∨
  (¬ Site e left u ∧ v = u)

private theorem site_iff (e : Edge) (left u : Text) :
    PronounChanges.optative (contact e left u ('i' :: 'y' :: u.drop 2)) = true ↔
    Site e left u := by
  rw [PronounChanges.exactOptative.iff_spec]
  simp only [PronounChanges.optativeSpec,PronounChanges.Iy,PronounChanges.ShortEnd,
    contact,Site,true_and,List.mem_singleton,List.cons_append,List.nil_append,
    Prod.mk.injEq,List.cons.injEq]
  constructor
  · exact fun ⟨a,c,t,ht,_⟩ => ⟨a,c.symm,t,ht⟩
  · rintro ⟨a,c,t,rfl⟩
    exact ⟨a,c.symm,t,rfl,rfl⟩

theorem exchange_iff (e : Edge) (left u v : Text) :
    exchange e left u = v ↔ Joined e left u v := by
  unfold exchange Joined
  dsimp only
  by_cases h : Site e left u
  · rw [if_pos ((site_iff e left u).mpr h)]
    constructor
    · intro hv
      obtain ⟨t,ht⟩ := h.2.2
      exact Or.inl ⟨h,t,ht,by rw [← hv,ht]; rfl⟩
    · rintro (⟨_,t,ht,rfl⟩ | ⟨hn,_⟩)
      · rw [ht]
        rfl
      · exact False.elim (hn h)
  · rw [if_neg (mt (site_iff e left u).mp h)]
    exact ⟨fun hu => Or.inr ⟨h,hu.symm⟩,
      fun r => r.elim (fun a => False.elim (h a.1)) (fun b => b.2.symm)⟩

abbrev Form := Text × Text
abbrev Record := Path × Text

def resolve (e : Edge) : List (Record × Form) :=
  if Ready e then
    (choose e).toList.map fun p =>
      let l := stem e.root p
      let b := trim e
      ((p,b),(l,exchange e l b))
  else []

def Resolved (e : Edge) (r : Record) (f : Form) :=
  Ready e ∧ Route e r.1 ∧ Reduced e r.2 ∧
    stem e.root r.1 = f.1 ∧ Joined e f.1 r.2 f.2

theorem resolve_iff (e : Edge) (r : Record) (f : Form) :
    (r,f) ∈ resolve e ↔ Resolved e r f := by
  rcases r with ⟨p,u⟩
  rcases f with ⟨l,v⟩
  by_cases h : Ready e
  · simp only [resolve,h,if_true,List.mem_map,Option.mem_toList,Prod.mk.injEq,
      Resolved,true_and,← reduction_iff e h,← exchange_iff]
    constructor
    · rintro ⟨k,g,⟨rfl,rfl⟩,rfl,rfl⟩
      exact ⟨(choose_iff e h _).mp g,rfl,rfl,rfl⟩
    · rintro ⟨g,rfl,rfl,rfl⟩
      exact ⟨p,(choose_iff e h _).mpr g,⟨rfl,rfl⟩,rfl,rfl⟩
  · simp [resolve,h,Resolved]

theorem productive (e : Edge) (h : Ready e) : ∃ r f, (r,f) ∈ resolve e := by
  have available : ∃ p, Route e p := by
    cases c : e.cls with
    | sarvadhatuka => exact ⟨.theme,.inl ⟨c,rfl⟩⟩
    | ardhadhatuka =>
      cases k : e.root with
      | take => exact ⟨.ri,.inr ⟨c,.inl ⟨k,rfl⟩⟩⟩
      | remember => exact ⟨.cluster,.inr ⟨c,.inr ⟨k,rfl⟩⟩⟩
  obtain ⟨p,hp⟩ := available
  rw [resolve,if_pos h,(choose_iff e h p).mpr hp]
  exact ⟨_,_,List.mem_singleton.mpr rfl⟩

def finish : Pass Edge Record Form where
  accepts := Ready
  allows := Resolved
  run := resolve
  checked := resolve_iff
  progress e := by
    constructor
    · intro h
      obtain ⟨r,f,hf⟩ := productive e h
      exact ⟨r,f,(resolve_iff ..).mp hf⟩
    · rintro ⟨r,f,h,_⟩
      exact h

theorem feeds : start.Feeds finish := accessible

def pipeline := start.chain finish feeds

def run (q : Request) := pipeline.outputs q

/-- Evidence on the controller and the original cell must have the
same realization as the input of the grade and deletion rules. The
description quantifies over the unobserved affix and the post-loss
letters, without calling the generator or its priority tests. -/
def Derives (q : Request) (f : Form) :=
  ∃ a e p u, Issued q a e ∧ Route e p ∧ Reduced e u ∧
    stem q.root p = f.1 ∧ Joined e f.1 u f.2

-- connects: Panini.Certified.AgreementEndings | Panini.Certified.AugmentChoices | sound_complete | The same yāsuṭ and suṭ assembly is consumed by the nonfinal s scan, including final s exposed by the secondary rule.
-- connects: Panini.Certified.PronounChanges | Panini.Certified.EchoVowels | sound_complete | Use the resulting yā after a thematic vowel or keep the direct y contact for the two competing changes of ṛ.
theorem sound_complete (q : Request) (f : Form) : f ∈ run q ↔ Derives q f := by
  rw [run,Pass.realizes]
  change (∃ t : Slot × Edge × Record,
    Issued q t.1 t.2.1 ∧ Resolved t.2.1 t.2.2 f) ↔ _
  constructor
  · rintro ⟨⟨a,e,p,u⟩,h,_,r,d,w,j⟩
    exact ⟨a,e,p,u,h,r,d,by rw [← h.2.2.1]; exact w,j⟩
  · rintro ⟨a,e,p,u,h,r,d,w,j⟩
    exact ⟨⟨a,e,p,u⟩,h,accessible q a e h,r,d,by rw [← h.2.2.1] at w; exact w,j⟩

theorem continues {q : Request} {a : Slot} {e : Edge} (h : (a,e) ∈ prepare q) :
    ∃ r f, ((a,e,r),f) ∈ pipeline.run q :=
  Pass.continues start finish feeds h

theorem progress (q : Request) : Domain q ↔ ∃ f, f ∈ run q := by
  rw [run]
  simp only [Pass.realizes]
  exact (pipeline.progress q).trans ⟨fun ⟨t,f,h⟩ => ⟨f,t,h⟩,fun ⟨f,t,h⟩ => ⟨t,f,h⟩⟩

/-- Two finite passes. The first reads one optional controller and
obtains one initial augment. The second makes one priority choice
and scans only that affix. No fuel or repeated search. -/
theorem bound (q : Request) : (run q).length ≤ 1 := by
  have small (e : Edge) : (finish.outputs e).length ≤ 1 := by
    change ((resolve e).map Prod.snd).length ≤ 1
    rw [List.length_map,resolve]
    split
    · cases choose e <;> simp
    · simp
  rw [run,pipeline,Pass.outputs_chain]
  change (((prepare q).map Prod.snd).flatMap finish.outputs).length ≤ 1
  rw [prepare]
  cases Personal.controller q.agent q.associate with
  | none => simp
  | some a =>
    cases h : changed q.sense a <;> simp [h,insertions_eq,small]

private def sample (r : Root) (s : Sense) (n : Nat)
    (pr : Option B018.Associate := none) : Request := ⟨r,s,⟨9,n⟩,pr⟩

private def you (i : Nat) : Option B018.Associate := some ⟨.yusmad,i,.understood⟩
private def us : Option B018.Associate := some ⟨.asmad,9,.spoken⟩

theorem contrasts :
    run (sample .take .potential 1) = [("hara".toList,"iyt".toList)] ∧
    run (sample .take .benediction 1) = [("hri".toList,"yāsst".toList)] ∧
    run (sample .remember .potential 2) = [("smara".toList,"iytām".toList)] ∧
    run (sample .remember .benediction 2) = [("smar".toList,"yāsstām".toList)] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem exposed_s :
    run (sample .take .potential 1 (you 9)) = [("hara".toList,"iys".toList)] ∧
    run (sample .take .benediction 1 (you 9)) = [("hri".toList,"yāss".toList)] ∧
    run (sample .take .potential 1 (you 8)) = [("hara".toList,"iyt".toList)] ∧
    run (sample .remember .potential 5 us) = [("smara".toList,"iyma".toList)] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    ("hara".toList,"iy".toList) ∉ run (sample .take .potential 1 (you 9)) ∧
    ("har".toList,"yāsst".toList) ∉ run (sample .take .benediction 1) ∧
    ("smri".toList,"yāsstām".toList) ∉ run (sample .remember .benediction 2) ∧
    ("smar".toList,"yātām".toList) ∉ run (sample .remember .benediction 2) ∧
    run (sample .remember .potential 0 us) = [] ∧
    run (sample .remember .potential 5) = [] := by
  rw [exposed_s.1,contrasts.2.1,contrasts.2.2.2]
  exact ⟨by decide,by decide,by decide,by decide,rfl,rfl⟩

end Panini.Whole.MoodAugment
