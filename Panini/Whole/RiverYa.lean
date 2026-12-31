import Panini.Whole.PrefixStack
import Panini.Certified.KrtFormation
import Panini.Certified.Obligation
import Panini.Derivation.KyapSelection
import Panini.Whole.KrtRole

/-!
# From a particle occurrence at grah to an inflected head and agent

Kāśikā 3.1.118 gives pratigṛhyam (Kāṭhaka 14.5) and apigṛhyam
(Kāṭhaka 27.3, after na) against pratigrāhyam and apigrāhyam.
Use the same commentary on 94 (mere markers do not make dissimilar
forms), 95 (including its reference to 2.3.71) and 124.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
On action linkage see 1.4.58–60 and on superseding relational uses
90, 92 and 96, especially the explicit loss of upasarga in the last.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.95.htm
The ordinary object reading, k-conditioned root change and optional
genitive of the remaining agent follow
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.70.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.16.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.71.htm

The head words are isolated projections of the contrast in the commentary.
The agent pairs are predictions. KyapSelection presupposed a preverb,
KrtRole a licensed head. Here the same occurrence must survive a rival
particle analysis, supply a preverb on a transitive proposal and produce
the gerundive which expresses this patient. YaWitness deals with sūrya.

Scope is one adjacent pra, ava, prati or api candidate, ordinary taking,
one intended neuter singular patient and one distinct agent. The supplied
slot register projects a single predication with no secondary object.
Only the ya series is considered. No technical, partisan, dependent or
feminine externality readings of 119. The dependent is an ordinary masculine
short-a noun, with its lexical class supplied. Its instrumental and genitive
are sought only when unexpressed. Spelling is at pause, with the ordinary
nominal paradigm in both registers. No Vedic inflectional variants, pitch,
junction between words, or claim that the cited clauses have our agents.
-/

namespace Panini.Whole.RiverYa

open Batch Certified Derivation Grammar Integration
open B037 (Preverb)
open B063 (Case Count)
open CaseAssignment (Slot Expression Unexpressed)

structure Input where
  pre : Preverb
  vedic : Bool
  sense : B017.Frame := .other
  reference : Certified.Particles.Reference := .nonSubstantial
  linked : List Nat
  event : Nat
  agent : Nat
  patient : Nat
  roles : List Slot
  prior : List Expression := []
  stem : String
  count : Nat

def agent (x : Input) : Slot := ⟨x.event,x.agent,.agent⟩
def patient (x : Input) : Slot := ⟨x.event,x.patient,.object⟩
def action (x : Input) : Certified.Particles.Action :=
  {node := x.event,root := .other "grah"}
def token (x : Input) : Stack.Token :=
  ⟨x.pre.text,x.sense,x.reference,x.linked⟩

def Attached (x : Input) :=
  x.pre ≠ .absent ∧ x.reference = .nonSubstantial ∧ x.event ∈ x.linked ∧
    ¬Stack.KP (action x) true (token x)

theorem attached_iff (x : Input) :
    Stack.allow (action x) true (token x) true ↔ Attached x := by
  have known : x.pre.text ∈ B015.pradi ↔ x.pre ≠ .absent := by cases x.pre <;> decide
  have forced : ¬Stack.Choice (action x) true (token x) := by
    rintro ⟨_,_,_,_,h,_⟩
    cases h
  simp only [Stack.allow_iff,Stack.Legal,if_true,Stack.Basis,Stack.Member,forced,
    or_false]
  simp [Attached,token,action,known,and_assoc]

def Subject (x : Input) :=
  Attached x ∧ x.agent ≠ x.patient ∧ agent x ∈ x.roles ∧
    Unexpressed ⟨patient x,x.prior⟩ ∧ patient x ∈ x.roles

def Trigger (x : Input) :=
  x.vedic = true ∧ (x.pre = .prati ∨ x.pre = .api)

instance (x : Input) : Decidable (Trigger x) := by unfold Trigger; infer_instance

inductive Suffix where
  | kyap | nyat
  deriving DecidableEq

def Suffix.term : Suffix → B037.Affix
  | .kyap => .kyap
  | .nyat => .nyat

def Suffix.item : Suffix → Obligation.Affix
  | .kyap => ⟨"kyap",⟨3,1,118⟩,false⟩
  | .nyat => ⟨"ṇyat",⟨3,1,124⟩,false⟩

def trial (x : Input) (s : Suffix) : KrtFormation.Query :=
  let i : KrtFormation.Input :=
    {key := "grah", sounds := [.c "g",.c "r",.a,.c "h"], preverbs := [(token x).word],
     vedic := x.vedic, transitive := x.roles.contains (patient x)}
  ⟨i,KrtFormation.assemble i .object s.item.name⟩

def marked (x : Input) := KrtFormation.run KrtFormation.vedicTaking (trial x .kyap)
def general (x : Input) := KrtFormation.run KrtFormation.basicNyat (trial x .nyat)

theorem grants (x : Input) :
    (marked x ↔ Trigger x ∧ patient x ∈ x.roles) ∧
    (general x ↔ patient x ∈ x.roles) := by
  have a : x.pre.text = "prati" ↔ x.pre = .prati := by cases x.pre <;> decide
  have b : x.pre.text = "api" ↔ x.pre = .api := by cases x.pre <;> decide
  have h : KrtFormation.NyatEnd [.c "g",.c "r",.a,.c "h"] :=
    .inr (.inr ⟨"h",[.c "g",.c "r",.a],rfl⟩)
  rw [marked,general,KrtFormation.exactVedicTaking.iff_spec,
    KrtFormation.exactBasicNyat.iff_spec]
  simp [← KrtFormation.lastPreverb,KrtFormation.Regular,← KrtFormation.parses_iff,
    trial,token,KrtFormation.assemble,Suffix.item,Trigger,a,b,h,and_assoc]

def choose (x : Input) : Option Suffix :=
  if Stack.allow (action x) true (token x) true && x.agent != x.patient &&
      x.roles.contains (agent x) && CaseAssignment.pending ⟨patient x,x.prior⟩ then
    if marked x then some .kyap else if general x then some .nyat else none
  else none

def selected (x : Input) : Suffix := if Trigger x then .kyap else .nyat

-- connects: Panini.Whole.PrefixStack | Panini.Certified.KrtFormation | priority | Only a surviving prefix of this occurrence can displace consonant-final ṇyat by the Vedic exception.
theorem priority (x : Input) (s : Suffix) :
    choose x = some s ↔ Subject x ∧ s = selected x := by
  simp only [choose,Bool.and_eq_true,attached_iff,bne_iff_ne,List.contains_iff_mem,
    CaseAssignment.exactScope.iff_spec,(grants x).1,(grants x).2,Subject]
  by_cases h : patient x ∈ x.roles <;> by_cases p : Trigger x <;>
    simp [selected,h,p,and_assoc,eq_comm (a := s),attached_iff,
      CaseAssignment.exactScope.iff_spec]

/-- The two grants furnish both the citation for marker parsing and
the provenance required for the designation used at the next stage. -/
def family (s : Suffix) : KrtRole.Family :=
  if Obligation.classifySpecial ⟨s.item,.krtya,s.item⟩ then .krtya s.item.source.n
  else .ordinary s.item.source.n (some .object) .none .other

theorem family_eq (s : Suffix) : family s = .krtya s.item.source.n := by
  have h : Obligation.classifySpecial ⟨s.item,.krtya,s.item⟩ := by
    rw [Obligation.exactKrtya.iff_spec]
    cases s <;> exact ⟨⟨⟨by decide,rfl,fun _ => by decide⟩,rfl⟩,rfl,by decide,by decide,rfl,rfl⟩
  rw [family,if_pos h]

def base (x : Input) (s : Suffix) :=
  (token x).word ++ KyapSelection.grahPre s.term ++ KyapSelection.body s.term

def frame (x : Input) (s : Suffix) : KrtRole.Frame :=
  {family := family s, verb := {key := .grah,pre := [(token x).word]},
   stem := base x s, ending := (KyapSelection.body s.term).toList,
   valency := .objectIntended, event := x.event, actor := x.agent, patient := x.patient,
   prior := x.prior}

def Free (x : Input) := Unexpressed ⟨agent x,x.prior⟩

-- connects: Panini.Certified.Obligation | Panini.Whole.KrtRole | rows | The source of the actual suffix makes the head a kṛtya. Its object reading discharges the patient before testing either genitive.
theorem rows (x : Input) (s : Suffix) (n : Count) (c : Case) :
    ((.object,c) ∈ KrtRole.choices (frame x s) .patient n ↔ c = .nom) ∧
    ((.object,c) ∈ KrtRole.choices (frame x s) .actor n ↔
      (Free x ∧ (c = .instr ∨ c = .gen)) ∨ (¬Free x ∧ c = .nom)) := by
  have body := (KyapSelection.marker_agreement .kr s.term).2.1
  simp [KrtRole.choices_iff,KrtRole.License,KrtRole.Meaning,KrtRole.Reading,
    KrtRole.Passive,KrtRole.Present,KrtRole.Row,KrtRole.Genitive,KrtRole.Live,
    KrtRole.Restored,KrtRole.OpenHead,KrtRole.Free,KrtRole.Seat.denotes,
    KrtRole.Seat.other,KrtRole.Gerundive,KrtRole.slot,Arguments.row,frame,family_eq,
    body,Free,agent]
  by_cases h : Unexpressed ⟨⟨x.event,x.agent,.agent⟩,x.prior⟩ <;> simp [h,or_comm]

def radical : Suffix → String
  | .kyap => "gṛh"
  | .nyat => "grāh"

def headWord (x : Input) (s : Suffix) := x.pre.text ++ radical s ++ "yam"

def head (x : Input) (s : Suffix) : List String :=
  if (KrtRole.choices (frame x s) .patient .sg).contains (.object,.nom) then
    (KyapSelection.inflect .neuter .nom .sg (s.term,(frame x s).stem)).map Prod.snd
  else []

-- connects: Panini.Derivation.KyapSelection | Panini.Whole.KrtRole | realized | The discharged patient permits the nominative head with precisely the grade controlled by the winning suffix.
theorem realized (x : Input) (s : Suffix) : head x s = [headWord x s] := by
  have h := (rows x s .sg .nom).1.mpr rfl
  rw [head,if_pos (List.contains_iff_mem.mpr h)]
  change (KyapSelection.inflect _ _ _ (s.term,base x s)).map Prod.snd = _
  rw [base,(KyapSelection.grah_grade s.term).1,(KyapSelection.marker_agreement .kr s.term).2.1]
  unfold headWord token
  cases x.pre <;> cases s <;> rfl

abbrev Trace := Suffix × Case × Count
abbrev Words := String × String

def branch (x : Input) (s : Suffix) (w : String) (n : Count) (c : Case) :
    List (Trace × Words) :=
  if (KrtRole.choices (frame x s) .actor n).contains (.object,c) then
    ((Nominal.grammar false).outputs ⟨x.stem,.masc,c,x.count⟩).map
      fun v => ((s,c,n),w,v)
  else []

def run (x : Input) : List (Trace × Words) :=
  (choose x).toList.flatMap fun s =>
    (head x s).flatMap fun w =>
      (NumberCase.number? x.count).toList.flatMap fun n =>
        [Case.instr,.gen].flatMap (branch x s w n)

def Domain (x : Input) :=
  Subject x ∧ Free x ∧ (∃ b, Nominal.BaseOf x.stem b) ∧ 0 < x.count

/-- A reverse specification. The dependent must have the appropriate
cell in the independent full paradigm, even for syncretic dual endings. -/
def Reading (x : Input) (t : Trace) (y : Words) :=
  Subject x ∧ Free x ∧ t.1 = selected x ∧ y.1 = headWord x t.1 ∧
    Nominal.Numbered x.count t.2.2 ∧ (t.2.1 = .instr ∨ t.2.1 = .gen) ∧
    t.2 ∈ Paradigm.analyze x.stem .masc y.2

theorem branch_iff (x : Input) (s : Suffix) (w : String) (n : Count) (c : Case)
    (k : Nominal.Numbered x.count n) (e : c = .instr ∨ c = .gen)
    (t : Trace) (y : Words) :
    (t,y) ∈ branch x s w n c ↔ Free x ∧ t = (s,c,n) ∧ y.1 = w ∧
      (c,n) ∈ Paradigm.analyze x.stem .masc y.2 := by
  have ne : c ≠ .nom := by rcases e with rfl|rfl <;> decide
  simp only [branch,List.mem_ite_nil_right,List.contains_iff_mem,(rows x s n c).2,
    e,ne,and_true,and_false,or_false,List.mem_map,Nominal.words,Nominal.inverse]
  constructor
  · rintro ⟨h,v,⟨m,j,r⟩,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain rfl := Construction.number_unique k j
    exact ⟨h,rfl,rfl,r⟩
  · rintro ⟨h,rfl,hw,r⟩
    exact ⟨h,y.2,⟨n,k,r⟩,by rw [← hw]⟩

-- connects: Panini.Certified.KrtFormation | Panini.Whole.KrtRole | complete | Recover the preverb, register, unexpressed actor and selected case from a run with the actual object gerundive, and conversely.
-- connects: Panini.Derivation.KyapSelection | Panini.Whole.Nominal | complete | Carry the marked head through its nominative and the agent through independent whole-stem verification at the chosen count.
theorem complete (x : Input) (t : Trace) (y : Words) :
    (t,y) ∈ run x ↔ Reading x t y := by
  simp only [run,List.mem_flatMap,Option.mem_toList,Option.mem_def,priority,realized,
    List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false,Nominal.column]
  constructor
  · rintro ⟨s,⟨sub,sel⟩,w,hw,n,k,c,e,m⟩
    obtain ⟨fr,rfl,hy,r⟩ := (branch_iff x s w n c k e t y).mp m
    exact ⟨sub,fr,sel,hy.trans hw,k,e,r⟩
  · rcases t with ⟨s,c,n⟩
    rintro ⟨sub,fr,sel,hy,k,e,r⟩
    exact ⟨s,⟨sub,sel⟩,_,rfl,n,k,c,e,(branch_iff _ _ _ _ _ k e _ _).mpr ⟨fr,rfl,hy,r⟩⟩

theorem admissible (x : Input) : Domain x ↔ ∃ t y, Reading x t y := by
  constructor
  · rintro ⟨sub,fr,⟨b,h⟩,pos⟩
    obtain ⟨n,k⟩ := (Alternating.has_number _).mp pos
    refine ⟨(selected x,.instr,n),(headWord x (selected x),Paradigm.form b .masc .instr n),
      sub,fr,rfl,rfl,k,.inl rfl,?_⟩
    simp only [Paradigm.analyze,(Nominal.parse_iff _ _).mpr h,Paradigm.mem_search_iff]
    exact Paradigm.form_mem ..
  · rintro ⟨⟨s,c,n⟩,⟨w,v⟩,sub,fr,_,_,k,_,r⟩
    refine ⟨sub,fr,?_,(Alternating.has_number _).mpr ⟨n,k⟩⟩
    cases h : Retroflex.base? x.stem with
    | some b => exact ⟨b,(Nominal.parse_iff _ _).mp h⟩
    | none => simp [Paradigm.analyze,h] at r

def grammar : Pass Input Trace Words where
  accepts := Domain
  allows := Reading
  run := run
  checked := complete
  progress := admissible

theorem progress (x : Input) : run x ≠ [] ↔ Domain x := (grammar.productive x).symm

/-- One prefix test, at most two grants, one marker parse, finite
role and case scans and two non-ablative nominal continuations.
All list traversals are structural. No generated form is fed back. -/
theorem pair (x : Input) (d : Domain x) : (run x).length = 2 := by
  obtain ⟨sub,fr,⟨b,h⟩,pos⟩ := d
  obtain ⟨n,k⟩ := (Alternating.has_number _).mp pos
  have each (c : Case) (e : c = .instr ∨ c = .gen) :
      (branch x (selected x) (headWord x (selected x)) n c).length = 1 := by
    have r := (rows x (selected x) n c).2.mpr (.inl ⟨fr,e⟩)
    have m := Nominal.multiplicity false ⟨x.stem,.masc,c,x.count⟩ b n h k
    have ne : c ≠ .abl := by rcases e with rfl|rfl <;> decide
    simp [branch,r,Pass.outputs]
    simpa [ne] using m
  rw [run,(priority x _).mpr ⟨sub,rfl⟩,(Nominal.column _ _).mpr k]
  simp [realized,each .instr (.inl rfl),each .gen (.inr rfl)]

theorem bound (x : Input) : (run x).length ≤ 2 := by
  by_cases h : run x = []
  · simp [h]
  · exact Nat.le_of_eq (pair x ((progress x).mp h))

/-- Even though each dual spelling has other possible readings, neither
agent row can give the other row's spelling, at any agent count. -/
theorem separate (x : Input) (s r : Suffix) (n m : Count) (w z v : String)
    (i : ((s,.instr,n),(w,v)) ∈ run x) (g : ((r,.gen,m),(z,v)) ∈ run x) : False := by
  have hi : (.instr,n) ∈ Paradigm.analyze x.stem .masc v :=
    ((complete ..).mp i).2.2.2.2.2.2
  have hg : (.gen,m) ∈ Paradigm.analyze x.stem .masc v :=
    ((complete ..).mp g).2.2.2.2.2.2
  obtain ⟨b,h⟩ := ((progress x).mp (List.ne_nil_of_mem i)).2.2.1
  rw [Paradigm.analyze,(Nominal.parse_iff _ _).mpr h,Paradigm.mem_search_iff] at hi hg
  have bad := (Paradigm.syncretism_iff b .masc .instr .gen n m).mp ⟨v,hi,hg⟩
  cases n <;> simp [Paradigm.readings] at bad

def sample (p : Preverb) (v : Bool) : Input :=
  {pre := p,vedic := v,linked := [3,5],event := 5,agent := 8,patient := 9,
   roles := [⟨5,8,.agent⟩,⟨5,9,.object⟩],stem := "rāma",count := 1}

theorem examples :
    grammar.outputs (sample .prati true) =
      [("pratigṛhyam","rāmeṇa"),("pratigṛhyam","rāmasya")] ∧
    grammar.outputs (sample .prati false) =
      [("pratigrāhyam","rāmeṇa"),("pratigrāhyam","rāmasya")] ∧
    grammar.outputs {sample .api true with count := 2} =
      [("apigṛhyam","rāmābhyām"),("apigṛhyam","rāmayoḥ")] ∧
    grammar.outputs {sample .api false with count := 3} =
      [("apigrāhyam","rāmaiḥ"),("apigrāhyam","rāmāṇām")] := ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    choose (sample .ava true) = some .nyat ∧
    choose {sample .api true with sense := .utterance .conjunction} = none ∧
    choose {sample .prati true with sense := .exchange .substitute} = none ∧
    choose {sample .prati true with linked := [3]} = none ∧
    choose {sample .api true with roles := [⟨5,8,.agent⟩,⟨3,9,.object⟩]} = none ∧
    run {sample .prati true with prior := [⟨⟨5,8,.agent⟩,some .krt⟩]} = [] ∧
    run {sample .prati true with count := 0} = [] ∧
    run {sample .prati true with stem := "hari"} = [] := by decide

end Panini.Whole.RiverYa
