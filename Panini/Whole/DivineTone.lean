import Panini.Whole.KinJoin
import Panini.Certified.LengthConditions
import Panini.Certified.FinalAccent
import Panini.Certified.AccentRemainders

/-!
# Which divine pairs keep one, two or three high vowels?

The previous KinJoin pass stops at the member windows and deliberately
returns no unchanged Vāyu branch. GodsTone excludes double retention.
Here an unchanged Indra before Vāyu is a genuine compound, and an
internally compounded Bṛhaspati can contribute two peaks of its own.

* Kāśikā on mutual coordination and on the ordering conflict in indravāyū,
  plus the priority of the shorter member
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.29.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.33.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.34.htm
* Kāśikā and Nyāsa on the divine name from bṛhat and pati with dental
  loss and suṭ. Take the initial-high analysis of bṛhat recorded under
  140, as in the Nyāsa on 141. No other accent variant is inferred.
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.157.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.140.htm
* The three examples indrāsomau, indrāvaruṇau and indrābṛhaspatī
  in 141 and 6.3.26. The Kāśikā on 142 contrasts indravāyū with
  indrāpūṣaṇau. Vāyu and Pūṣan both have initial anudātta here.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.141.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.142.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.26.htm
* Compound-final background and nominal n loss
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.223.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm

One joined mutual reading, two distinct nominative singular occurrences,
Indra and one of these five consonant-initial partners. The analysis
supplies referents, the customary association or recipients per offering,
and for bṛhat + pati a genitive analysis and the naming status. Require
association throughout this restricted study, including the Vāyu control.
This is a scope choice for comparing ānaṅ with its explicit veto. No
claim that such association is necessary for all applications of 141.

Assume internal suP elision, nominal pada status for the first member,
connected speech and ungraded stems. Output the stem windows and primary
pitch per vowel before external dual inflection. In particular pūṣan is
still a stem. The later n deletion inside the first window preserves all
vowel positions. Its result never licenses an earlier accent rule.
No other order supplements, lexical alternatives, tripādī changes or
dependent recitation tones.
-/

namespace Panini.Whole.DivineTone

open Batch Certified
open B126 (Phone Form)
open FinalAccent (Pitch Member Frame Slot score)
open KinJoin (text script)

def indraFront : Form := [.p .i,.p .n,.p .d,.p .r]
def brhat : Form := [.p .b,.p .«ṛ»,.p .h,.p .a,.p .t]
def patiFront : Form := [.p .p,.p .a,.p .t]
def pati : Form := patiFront ++ [.p .i]
def dentalFront : Form := brhat.dropLast ++ .p .s :: patiFront
def dental : Form := dentalFront ++ [.p .i]

def code (s : Form) := String.mk (s.map script)

def lexical (k : String) (t : List Pitch) : Member :=
  ⟨k,⟨t.headD .low,.low⟩,t.tail.map fun p => ⟨p,.low⟩⟩

def firstHigh : List Pitch := [.high,.low]

def inner : Frame :=
  {left := lexical (text brhat) firstHigh, right := lexical (text pati) firstHigh,
   kind := .tatpurusa, sourceCase := .genitive, whole := text dental, named := true}

def request (n g : Bool) : LengthConditions.Su :=
  {connected := true, naming := n, sense := if g then .deity else .other,
   left := code brhat, right := code pati, verbalRoot := false, cowAgent := false,
   evidence := ⟨0,[],[],[]⟩, ordinary := [], out := dental.map script}

theorem dental_iff (n g : Bool) :
    LengthConditions.sut (request n g) = true ↔ n = true ∧ g = true := by
  rw [LengthConditions.exactSut.iff_spec]
  have l : code brhat = "bfhat" := rfl
  have r : code pati = "pati" := rfl
  have a : dental.map script = NominalBases.w "bfhaspati" := rfl
  have ne : NominalBases.w "bfhaspati" ≠
      NominalBases.w "bfhat" ++ 's' :: NominalBases.w "pati" := by decide
  cases g <;> simp [LengthConditions.SuSpec,request,l,r,a,ne]

def nested (n g : Bool) (p : List Pitch) :=
  LengthConditions.sut (request n g) &&
    FinalAccent.run .both FinalAccent.paired ⟨inner,p⟩

-- connects: Panini.Certified.LengthConditions | Panini.Certified.FinalAccent | nested_iff | Test the suṭ form after dental deletion as the whole key for the internal double retention.
theorem nested_iff (n g : Bool) (p : List Pitch) :
    nested n g p = true ↔ n = true ∧ g = true ∧ p = firstHigh ++ firstHigh := by
  have key : inner.whole = "bṛhaspati" := rfl
  rw [nested,Bool.and_eq_true,dental_iff,FinalAccent.exactPaired.iff_spec]
  simp only [FinalAccent.Assign,FinalAccent.pattern_iff,key,or_true,true_or,true_and,
    and_assoc]
  rfl

inductive Partner where
  | soma | varuna | brhatPati | pusan | vayu
  deriving DecidableEq

def Partner.front : Partner → Form
  | .soma => [.p .s,.p .o,.p .m]
  | .varuna => [.p .v,.p .a,.p .r,.p .u,.p .«ṇ»]
  | .brhatPati => dentalFront
  | .pusan => [.p .p,.uu,.p .«ṣ»,.p .a]
  | .vayu => [.p .v,.aa,.p .y]

def Partner.last : Partner → Phone
  | .soma | .varuna => .p .a
  | .brhatPati => .p .i
  | .pusan => .p .n
  | .vayu => .p .u

def Partner.body (k : Partner) := k.front ++ [k.last]

/-- The two peaks on the complex member come from the inner computation. -/
def Partner.tones : Partner → List Pitch
  | .soma => firstHigh
  | .varuna => [.high,.low,.low]
  | .brhatPati => score inner .both
  | .pusan | .vayu => [.low,.high]

structure Occurrence where
  id : Nat
  slot : Option B023.Vibhakti := some .nom
  god : Bool := true

structure Input where
  partner : Partner
  other : Occurrence
  indra : Occurrence
  ca : Option B023.Ca := some .itaretara
  customary : Bool := false
  recipients : List (List String) := []
  naming : Bool := true

def prepare (i : Input) :=
  if i.partner = .brhatPati then nested i.naming i.other.god i.partner.tones else true

theorem prepare_iff (i : Input) :
    prepare i = true ↔ (i.partner = .brhatPati → i.naming = true ∧ i.other.god = true) := by
  unfold prepare
  split
  · rename_i h
    rw [nested_iff,h]
    have same : Partner.brhatPati.tones = firstHigh ++ firstHigh := rfl
    simp [same]
  · rename_i h
    simp [h]

/-- The input inventory places the other occurrence first. The proposal
used for the compound must reverse this order. -/
def source (i : Input) : KinJoin.Input :=
  {a := {id := i.other.id,front := i.partner.front,last := i.partner.last,
         slot := i.other.slot,god := i.other.god,
         ghi := i.partner == .vayu || i.partner == .brhatPati},
   b := {id := i.indra.id,front := indraFront,last := .p .a,
         slot := i.indra.slot,god := i.indra.god},
   sense := i.ca, customary := i.customary, offerings := i.recipients}

def ordered (i : Input) := KinJoin.orient (source i) true

/-- The result follows from the vowel properties rather than the identity
of either token. In particular the ghi of Vāyu cannot force it first. -/
theorem indra_first (i : Input) (d : Bool) :
    Coordination.orderedDvandva (KinJoin.order (source i) d) = true ↔ d = true := by
  let j := source i
  have openB : Coordination.VowelA j.b.member :=
    (Coordination.acA_iff _).mp rfl
  have noA : ¬ Coordination.VowelA j.a.member := by
    rw [← Coordination.acA_iff]
    have e : Coordination.acA j.a.member = false := by
      dsimp only [j,source]
      cases i.partner <;> rfl
    simp [e]
  have notLeast : ¬ Coordination.Least (KinJoin.members j) j.a.member := by
    rw [← Coordination.shortest_iff]
    have e : Coordination.shortest (KinJoin.members j) j.a.member = false := by
      dsimp only [j,source]
      cases i.partner <;> rfl
    simp [e]
  have anyB : KinJoin.OpenA j := ⟨j.b.member,by simp [KinJoin.members],openB⟩
  rw [KinJoin.priority_iff]
  cases d
  · constructor
    · intro h
      by_cases a : KinJoin.Minima j
      · exact (notLeast (h.1 a)).elim
      · exact (noA (h.2.1 a anyB)).elim
    · intro h
      contradiction
  · refine iff_of_true ⟨?_,fun _ _ => openB,fun _ no => (no anyB).elim⟩ rfl
    rintro ⟨m,hm,small⟩
    change m ∈ KinJoin.members j at hm
    simp only [KinJoin.members,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · exact (notLeast small).elim
    · exact small

def Domain (i : Input) :=
  i.other.id ≠ i.indra.id ∧ i.other.slot = some .nom ∧ i.indra.slot = some .nom ∧
  i.ca = some .itaretara ∧ i.indra.god = true ∧ i.other.god = true ∧
  (i.customary = true ∨ ∃ r ∈ i.recipients, "indra" ∈ r ∧ text i.partner.body ∈ r) ∧
  (i.partner = .brhatPati → i.naming = true)

def formed (i : Input) :=
  prepare i && KinJoin.formed (source i) &&
    Coordination.orderedDvandva (KinJoin.order (source i) true) &&
    WordJoins.gods (KinJoin.site (ordered i))

theorem source_iff (i : Input) :
    Domain i ↔ KinJoin.Formed (source i) ∧ WordJoins.Gods (KinJoin.site (ordered i)) ∧
      (i.partner = .brhatPati → i.naming = true) := by
  unfold Domain
  simp only [KinJoin.Formed,WordJoins.Gods,and_assoc]
  rfl

theorem formed_iff (i : Input) : formed i = true ↔ Domain i := by
  have shared : WordJoins.gods (KinJoin.site (ordered i)) = true ↔
      WordJoins.Gods (KinJoin.site (ordered i)) := by
    simp [WordJoins.gods,WordJoins.Gods,and_assoc]
  simp only [formed,Bool.and_eq_true,prepare_iff,KinJoin.form_iff,indra_first,
    shared,and_true,source_iff]
  constructor
  · rintro ⟨⟨h,s⟩,g⟩
    exact ⟨s,g,fun k => (h k).1⟩
  · rintro ⟨s,g,h⟩
    exact ⟨⟨fun k => ⟨h k,g.2.1⟩,s⟩,g⟩

/-! Keep Vāyu in this domain when the ānaṅ proposal fails for precisely
that reason. No failure of association is interpreted as an unchanged
member. -/

def draft (i : Input) :=
  if KinJoin.gods (ordered i) then KinJoin.an (ordered i) else (ordered i).a.live

def Draft (k : Partner) (d : Form) :=
  (k = .vayu ∧ d = indraFront ++ [.p .a]) ∨
  (k ≠ .vayu ∧ d = indraFront ++ [.aa,.p .n])

theorem edit_iff (i : Input) (h : Domain i) :
    KinJoin.gods (ordered i) = true ↔ i.partner ≠ .vayu := by
  have g := ((source_iff i).mp h).2.1
  have l : (ordered i).a.key ≠ "vāyu" := by
    change "indra" ≠ "vāyu"
    decide
  have r : (ordered i).b.key = "vāyu" ↔ i.partner = .vayu := by
    change text i.partner.body = "vāyu" ↔ i.partner = .vayu
    cases i.partner <;> decide
  rw [KinJoin.gods_iff]
  exact ⟨fun e k => e.2.2.2.2 (r.mpr k),fun a =>
    ⟨g.1,g.2.1,g.2.2,l,mt r.mp a⟩⟩

theorem draft_iff (i : Input) (h : Domain i) (d : Form) :
    draft i = d ↔ Draft i.partner d := by
  unfold draft
  by_cases a : i.partner = .vayu
  · rw [if_neg (fun u => (edit_iff i h).mp u a)]
    simp only [Draft,a,true_and,ne_eq,not_true_eq_false,false_and,or_false]
    exact eq_comm
  · rw [if_pos ((edit_iff i h).mpr a)]
    simp only [Draft,a,false_and,false_or,ne_eq,not_false_eq_true,true_and]
    exact eq_comm

def surviving (k : Partner) : Form :=
  indraFront ++ [if k = .vayu then .p .a else .aa]

theorem survives (i : Input) (h : Domain i) :
    KinJoin.audible (draft i) = surviving i.partner := by
  have d := (draft_iff i h _).mp rfl
  rcases d with ⟨e,d⟩|⟨e,d⟩
  · rw [d,surviving,if_pos e]
    rfl
  · rw [d,surviving,if_neg e]
    rfl

/-! ## Reconcile the two outer proposals on the same stem windows. -/

def frame (i : Input) (f : Form) : Frame :=
  {left := lexical (text f) firstHigh,
   right := lexical (ordered i).b.key i.partner.tones,
   kind := .dvandva,
   leftSense := if (ordered i).a.god then .deity else .other,
   rightSense := if (ordered i).b.god then .deity else .other}

def both (b : Frame) :=
  FinalAccent.run .both FinalAccent.divine ⟨b,score b .both⟩

def blocked (b : Frame) :=
  FinalAccent.run .rightLast FinalAccent.suppress ⟨b,score b .rightLast⟩

theorem divine (i : Input) (h : Domain i) (f : Form) :
    FinalAccent.Deities (frame i f) := by
  have g := ((source_iff i).mp h).2.1
  have l : (ordered i).a.god = true := g.1
  have r : (ordered i).b.god = true := g.2.1
  simp [FinalAccent.Deities,frame,l,r]

theorem proposals (i : Input) (h : Domain i) (f : Form) :
    both (frame i f) = true ∧ (blocked (frame i f) = true ↔ i.partner = .vayu) := by
  have g := divine i h f
  constructor
  · rw [both,FinalAccent.exactDivine.iff_spec]
    exact ⟨g,(FinalAccent.pattern_iff _ _ _).mpr rfl⟩
  · rw [blocked,FinalAccent.exactSuppress.iff_spec]
    simp only [FinalAccent.Assign,FinalAccent.pattern_iff,and_true,FinalAccent.Suppressed,
      g,true_and]
    change ((lexical (text i.partner.body) i.partner.tones).first.lexical = .low ∧
      text i.partner.body ≠ "pṛthivī" ∧ text i.partner.body ≠ "rudra" ∧
      text i.partner.body ≠ "pūṣan" ∧ text i.partner.body ≠ "manthin") ↔ _
    cases i.partner <;> decide

def readTone : Pitch → B132.Tone
  | .high => .udatta
  | .low => .low
  | .svarita => .svarita

def background (i : Input) (f : Form) : AccentRemainders.Samasa :=
  ⟨⟨{base := code (f ++ (ordered i).b.live)},(score (frame i f) .rightLast).map readTone⟩,
    .elsewhere,code (ordered i).b.live,[]⟩

/-- The background places its high by counting actual vowels, including
the unlengthened Indra when no n was ever inserted. -/
-- connects: Panini.Whole.KinJoin | Panini.Certified.AccentRemainders | background_valid | Check the final accent against the surviving phoneme string on both sides of the ānaṅ veto.
theorem background_valid (i : Input) (h : Domain i) :
    AccentRemainders.compound (background i (KinJoin.audible (draft i))) = true := by
  rw [survives i h,AccentRemainders.exactCompound.iff_spec]
  refine ⟨.inr rfl,?_⟩
  let pattern (k : Partner) :=
    (score {left := lexical "" firstHigh,right := lexical "" k.tones,
            kind := .dvandva} .rightLast).map readTone
  change AccentBases.BeforeSuffix
    ⟨{base := code (surviving i.partner ++ i.partner.body)},pattern i.partner⟩
  cases i.partner <;> simp only [AccentBases.BeforeSuffix,AccentBases.Peak] <;> decide

def effective (b : Frame) :=
  if blocked b then score b .rightLast else score b .both

/-- Independent lexical specification. For the designated complex noun
check the two original contours separately from the suṭ implementation. -/
def citation : Partner → List Pitch
  | .soma => [.high,.low]
  | .varuna => [.high,.low,.low]
  | .brhatPati => firstHigh ++ firstHigh
  | .pusan | .vayu => [.low,.high]

def Contour (k : Partner) (t : List Pitch) :=
  (k = .vayu ∧ t = [.low,.low,.low,.high]) ∨
  (k ≠ .vayu ∧ t = firstHigh ++ citation k)

theorem priority (i : Input) (h : Domain i) (f : Form) (p : List Pitch) :
    effective (frame i f) = p ↔ Contour i.partner p := by
  have kept : score (frame i f) .both = firstHigh ++ citation i.partner := by
    simp only [frame,score,lexical,Member.all]
    cases i.partner <;> rfl
  have veto := (proposals i h f).2
  unfold effective
  by_cases e : i.partner = .vayu
  · rw [if_pos (veto.mpr e)]
    have one : score (frame i f) .rightLast = [.low,.low,.low,.high] := by
      simp only [frame,score,lexical,Member.all,e]
      rfl
    simp [Contour,e,one,eq_comm]
  · rw [if_neg (mt veto.mp e),kept]
    simp [Contour,e,eq_comm]

structure Result where
  left : Form
  right : Form
  tones : List Pitch
  deriving DecidableEq

def finish (i : Input) : Result :=
  let f := KinJoin.audible (draft i)
  ⟨f,(ordered i).b.live,effective (frame i f)⟩

def run (i : Input) : List (Form × Result) :=
  let f := KinJoin.audible (draft i)
  if formed i && both (frame i f) && AccentRemainders.compound (background i f)
  then [(draft i,finish i)] else []

def Derives (i : Input) (d : Form) (r : Result) :=
  Domain i ∧ Draft i.partner d ∧ KinJoin.Audible d r.left ∧
    r.right = i.partner.body ∧ Contour i.partner r.tones

theorem continues (i : Input) (h : Domain i) :
    run i = [(draft i,finish i)] := by
  simp only [run,(formed_iff i).mpr h,(proposals i h _).1,background_valid i h,
    Bool.and_self,if_true]

-- connects: Panini.Whole.KinJoin | Panini.Certified.FinalAccent | sound_complete | Feed the winning dvandva order and the actual partner through the low-initial prohibition, including Pūṣan and the unedited Vāyu.
-- connects: Panini.Certified.LengthConditions | Panini.Certified.FinalAccent | sound_complete | Place both inner peaks of the licensed Bṛhaspati name in the outer reading.
theorem sound_complete (i : Input) (d : Form) (r : Result) :
    (d,r) ∈ run i ↔ Derives i d r := by
  by_cases h : Domain i
  · rw [continues i h,List.mem_singleton,Derives,← draft_iff i h,
      ← KinJoin.audible_iff,← priority i h (KinJoin.audible (draft i))]
    constructor
    · rintro e
      cases e
      exact ⟨h,rfl,rfl,rfl,rfl⟩
    · rcases r with ⟨l,u,p⟩
      rintro ⟨_,rfl,hl,hu,hp⟩
      simp only at hl hu hp
      rw [hl,hu,← hp]
      rfl
  · have no := mt (formed_iff i).mp h
    simp [run,Derives,h,no]

theorem progress (i : Input) : Domain i ↔ ∃ d r, Derives i d r := by
  constructor
  · intro h
    exact ⟨_,_,(sound_complete i _ _).mp (by rw [continues i h]; exact List.mem_cons_self)⟩
  · rintro ⟨_,_,h,_⟩
    exact h

def machine : Pass Input Form Result where
  accepts := Domain
  allows := Derives
  run := run
  checked := sound_complete
  progress := progress

/-- Every test has fixed depth and uses only structural traversals over
finite phoneme strings, the two occurrences and input offering rows. -/
theorem bound (i : Input) : (run i).length ≤ 1 := by
  unfold run
  dsimp only
  split <;> simp

theorem alignment (i : Input) (d : Form) (r : Result) (h : (d,r) ∈ run i) :
    r.tones.length = B132.nuclei (code (r.left ++ r.right)) := by
  have a := (sound_complete i d r).mp h
  have e : r.left = surviving i.partner := by
    rw [← survives i a.1,(draft_iff i a.1 d).mpr a.2.1]
    exact (KinJoin.audible_iff _ _).mpr a.2.2.1
  rw [e,a.2.2.2.1]
  rcases a.2.2.2.2 with ⟨k,t⟩|⟨_,t⟩
  · rw [k,t]
    decide
  · rw [t]
    cases i.partner <;> decide

/-- An observable difference across all licensed analyses, independent of
the encoding of the inputs or the source of the association. -/
theorem peaks (i : Input) (d : Form) (r : Result) (h : (d,r) ∈ run i) :
    r.tones.count .high =
      if i.partner = .vayu then 1 else if i.partner = .brhatPati then 3 else 2 := by
  rcases ((sound_complete i d r).mp h).2.2.2.2 with ⟨e,t⟩|⟨e,t⟩
  · rw [t,if_pos e]
    decide
  · rw [t,if_neg e]
    cases i.partner <;> decide

def trial (k : Partner) : Input :=
  {partner := k,other := {id := 4},indra := {id := 7},customary := true}

def display (i : Input) :=
  (run i).map fun (d,r) => (text d,text (r.left ++ r.right),r.tones)

theorem triple :
    display (trial .brhatPati) =
      [("indrān","indrābṛhaspati",[.high,.low,.high,.low,.high,.low])] := by decide

theorem contrast :
    display (trial .vayu) = [("indra","indravāyu",[.low,.low,.low,.high])] ∧
    display (trial .pusan) = [("indrān","indrāpūṣan",[.high,.low,.low,.high])] := by decide

theorem offerings :
    display {trial .varuna with customary := false,recipients := [["indra","varuṇa"]]} =
      [("indrān","indrāvaruṇa",[.high,.low,.high,.low,.low])] ∧
    display (trial .soma) = [("indrān","indrāsoma",[.high,.low,.high,.low])] := by decide

theorem controls :
    run {trial .varuna with customary := false,recipients := [["indra"],["varuṇa"]]} = [] ∧
    run {trial .brhatPati with naming := false} = [] ∧
    run {trial .brhatPati with other.god := false} = [] ∧
    run {trial .vayu with ca := some .anvacaya} = [] ∧
    run {trial .vayu with indra.slot := none} = [] ∧
    run {trial .soma with indra.id := 4} = [] ∧
    ("indrān","indrāvāyu",[.high,.low,.low,.high]) ∉ display (trial .vayu) ∧
    ("indrān","indrāpūṣan",[.low,.low,.low,.high]) ∉ display (trial .pusan) := by decide

end Panini.Whole.DivineTone
