import Panini.Certified.ActionNames
import Panini.Certified.Genitives
import Panini.Certified.FinalAccent
import Panini.Derivation.RestrictedCompounds
import Panini.Whole.GenitiveJoin
import Panini.Whole.KeeperTone

/-!
# The accent of the tree game, the northern game and a turn at picking flowers

Puṣpā Kāśikā 6.2.74 explicitly invokes 3.3.109 and 2.2.17. It gives
śā́labhañjikā, tā́labhañjikā and vī́raṇapuṣpapracāyikā, then northern
jīvaputrapracā́yikā and the non-game tava puṣpapracāyikā́. The acute
here marks primary udātta, not the following dependent svarita.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.74.htm

Take the action interpretation recorded by Tattvabodhinī under 3.3.109.
The Nyāsa there derives the genitive by 2.3.65. At 2.2.17 the Nyāsa
contrasts ordinary optionality with the compulsory game compound.
We query the object alone. The feminine aka supplement under 2.3.66
prevents inferring the ordinary two-role restriction from the presence
of e.g. the agent tava. No independent agent is generated here.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.109.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.65.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.66.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.17.htm

3.3.111 ends by explaining that the change of suffix is for accent.
The object is a kāraka, so 6.2.139 gives the kṛt member its own
pitch (compare the l-it illustrations there), overridden for these
eastern games. The northern game does *not* revert to compound-final.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.111.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.193.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.163.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.139.htm

The object and activity come in five lexical frames. Meaning, gender,
conventional naming, region, referents, semantic links, number and
expression inventory are inputs. Other combinations of these facts
are conditional predictions. Assume ordinary internal sup loss,
the prepared radical grades, nasal vu and direct feminine āp with
coalescence as in RestrictedCompounds. Reuse its actual -ikā builder
and only the general Unicode utilities of KeeperTone. No occupations.
We select the overt ṇvuc option for turns and only joined stems for
output. The free alternative is checked separately. Other suffixes,
external inflection, additional pitch exceptions and recitation are out.
-/

namespace Panini.Whole.PlayTone
open Batch Certified Derivation

inductive Material where
  | sala | tala | virana | jivaputra | flowers
  deriving DecidableEq

def Material.key : Material → String
  | .sala => "śāla" | .tala => "tāla" | .virana => "vīraṇapuṣpa"
  | .jivaputra => "jīvaputra" | .flowers => "puṣpa"

def Material.breaking : Material → Bool
  | .sala | .tala => true
  | _ => false

def radical (m : Material) := if m.breaking then "bhañj" else "pracāy"
def code (m : Material) := if m.breaking then "BaYj" else "pracAy"

inductive Use where
  | game | turn | description
  deriving DecidableEq

inductive History where
  | nvul | nvuc
  deriving DecidableEq

structure Input where
  material : Material
  use : Use
  named : Bool
  place : CompoundPitch.Region
  gender : ActionRelations.Gender := .fem
  dependent : Nat
  event : Nat
  links : List (Nat × Nat)
  patient : Nat
  referent : Nat
  count : B063.Count := .pl
  marks : List CaseAssignment.Expression := []

def request (x : Input) (a : History) : ActionRelations.Query :=
  let r := if x.material.breaking then "bhañj" else "ci"
  let v : ActionRelations.Input :=
    {key := r, sounds := r, sense := .action, gender := x.gender, name := x.named,
     left := {chain := if x.material.breaking then [] else [.pra],
              companion := .noun x.material.key .object},
     facts := if x.use = .turn then [.turn] else []}
  ⟨v,v.left,r,ActionRelations.add (if a = .nvul then .nvul else .nvuc)⟩

def licensed (x : Input) (a : History) : Bool :=
  match a with
  | .nvul => x.use == Use.game &&
      ActionRelations.applyOne ActionNames.namedFeminine .nvul .ordinary (request x a)
  | .nvuc => !x.named && ActionRelations.owing (request x a)

def Sense (x : Input) (a : History) :=
  x.gender = .fem ∧
    ((x.use = .game ∧ x.named = true ∧ a = .nvul) ∨
     (x.use = .turn ∧ x.named = false ∧ a = .nvuc))

theorem licensed_iff (x : Input) (a : History) : licensed x a = true ↔ Sense x a := by
  cases a <;> cases h : x.use <;>
    simp [licensed,ActionNames.exactFeminineName.iff_spec,ActionRelations.exactOwing.iff_spec,
      ActionNames.NamedReading,ActionRelations.OwingReading,ActionRelations.Feminine,
      ActionRelations.Ordinary,ActionRelations.Gives,ActionRelations.Result,
      ActionRelations.add,request,Sense,h,and_comm]

def legacy : History → B054.Affix
  | .nvul => .nvul | .nvuc => .nvuc

def head (m : Material) (a : History) :=
  (RestrictedCompounds.ika (radical m) (legacy a)).headD ""

theorem same_head (m : Material) (a : History) : head m a = radical m ++ "ikā" := by
  rw [head,RestrictedCompounds.same_ika]
  cases a <;> rfl

def object (x : Input) : CaseAssignment.Argument :=
  ⟨⟨x.event,x.patient,.object⟩,x.marks⟩

def genitive (x : Input) (a : History) :=
  let k : Option Genitives.Krt :=
    if licensed x a && head x.material a != "" then some ⟨.aka,.other,false⟩ else none
  Genitives.krt ⟨⟨k,object x,[]⟩,x.count,.gen,B063.sup .gen x.count⟩

def Available (x : Input) (a : History) :=
  Sense x a ∧ CaseAssignment.Unexpressed (object x)

-- connects: Panini.Certified.ActionNames | Panini.Certified.Genitives | genitive_iff | A named game or turn must actually issue a derivative before its unexpressed object receives the genitive at the chosen number.
theorem genitive_iff (x : Input) (a : History) : genitive x a = true ↔ Available x a := by
  have full : head x.material a ≠ "" := by
    rw [same_head]
    cases x.material <;> decide
  have role : (object x).target.role = .object := rfl
  by_cases g : Sense x a <;>
    simp [genitive,Genitives.exactKrt.iff_spec,Genitives.krtSpec,Genitives.Available,
      Genitives.Participant,CaseAssignment.Reads,B063.readSupIff,role,licensed_iff,full,g,
      Available]

def pair (x : Input) (a : History) : CompoundLimits.Gen :=
  {pair := ⟨⟨x.dependent,x.material.key,if genitive x a then some .gen else none⟩,
            ⟨x.event,head x.material a,some .nom⟩,x.links⟩
   dependentRef := x.patient, headRef := x.referent, formation := .aka .action,
   relation := .object, use := if x.use = .game then .game else .other}

def Linked (x : Input) :=
  x.dependent ≠ x.event ∧
    ((x.dependent,x.event) ∈ x.links ∨ (x.event,x.dependent) ∈ x.links)

def Eligible (x : Input) (a : History) :=
  Available x a ∧ Linked x ∧ x.referent ≠ x.patient

theorem source_iff (x : Input) (a : History) :
    CompoundLimits.Source (pair x a) ↔ Available x a ∧ Linked x := by
  by_cases h : Available x a <;>
    simp [CompoundLimits.Source,Coordination.Supported,pair,genitive_iff,Linked,h]

def joins (x : Input) (a : History) :=
  (GenitiveJoin.plans (pair x a)).contains (GenitiveJoin.joined (pair x a))

def free (x : Input) (a : History) :=
  (GenitiveJoin.plans (pair x a)).contains (GenitiveJoin.phrase (pair x a))

theorem barred_iff (x : Input) (a : History) :
    GenitiveJoin.Barred (pair x a) ↔ x.referent = x.patient := by
  simp [GenitiveJoin.Barred,CompoundLimits.Restricted,GenitiveJoin.Place,
    GenitiveJoin.Present,pair]

-- connects: Panini.Certified.Genitives | Panini.Whole.GenitiveJoin | joins_iff | Only linked distinct object and activity occurrences with the actual genitive and distinct referents reach this tatpuruṣa.
theorem joins_iff (x : Input) (a : History) : joins x a = true ↔ Eligible x a := by
  have allow : ¬GenitiveJoin.Withheld (pair x a) := by
    simp [GenitiveJoin.Withheld,pair]
  simp [joins,GenitiveJoin.join_iff,source_iff,barred_iff,allow,Eligible,and_assoc]

theorem free_iff (x : Input) (a : History) (d : Eligible x a) :
    free x a = true ↔ x.use ≠ .game := by
  have forced : GenitiveJoin.Forced (pair x a) ↔ x.use = .game := by
    cases h : x.use <;> simp [GenitiveJoin.Forced,pair,h]
  simp [free,GenitiveJoin.free_iff,source_iff,barred_iff,forced,d.1,d.2.1,d.2.2]

/-! The common surface -ikā has two vowels. The markers select either
the preceding nucleus or the final one. Count SLP1 here, IAST in the
independent output specification. This inventory has no diphthongs. -/

def count (w : String) := (B133.nuclei w.data).length
def stem (m : Material) := m.key ++ (radical m ++ "ikā")
def width (m : Material) := count (stem m)

def accentForm (m : Material) (a : History) : AccentBases.Form :=
  {base := code m,ending := "ikA",markers := if a = .nvul then ['R','l'] else ['R','c']}

def lexical (m : Material) (a : History) : B132.Pattern :=
  let f := accentForm m a
  let p := B132.acute (B132.nuclei f.base - 1) 2
  let q := B132.acute (B132.nuclei f.base + 1) 0
  if AccentBases.litAccent ⟨f,p⟩ then p
  else if AccentBases.cit ⟨f,q⟩ then q else []

theorem lexical_eq (m : Material) (a : History) :
    lexical m a = if a = .nvul then B132.acute (count (radical m) - 1) 2
      else B132.acute (count (radical m) + 1) 0 := by
  simp only [lexical,AccentBases.exactLit.iff_spec,AccentBases.exactCit.iff_spec,
    AccentBases.LitAccent,AccentBases.Cit,AccentBases.BeforeSuffix,AccentBases.Ult,
    AccentBases.Peak,AccentBases.size,accentForm]
  cases a <;> cases m <;> rfl

def slot : B132.Tone → FinalAccent.Slot
  | .udatta => ⟨.high,.low⟩ | .low => ⟨.low,.low⟩ | .svarita => ⟨.svarita,.low⟩

def left (m : Material) : FinalAccent.Member :=
  ⟨m.key,slot .low,List.replicate (count m.key - 1) (slot .low)⟩

def right (m : Material) (a : History) : FinalAccent.Member :=
  let p := lexical m a
  ⟨head m a,slot (p.headD .low),p.tail.map slot⟩

def frame (x : Input) (a : History) : FinalAccent.Frame :=
  {left := left x.material,right := right x.material a,
   kind := if joins x a then .tatpurusa else .other,sourceCase := .genitive,
   karaka := some .object,gender := .feminine,rightFunction := .action,
   rightAffix := some (.other (if a = .nvul then "ṇvul" else "ṇvuc"))}

def tone : FinalAccent.Pitch → B132.Tone
  | .high => .udatta | .low => .low | .svarita => .svarita

def retained (x : Input) (a : History) : B132.Pattern :=
  let f := frame x a
  let p := FinalAccent.score f .natural
  if FinalAccent.run .natural FinalAccent.derivative ⟨f,p⟩ then p.map tone else []

def ordinary (m : Material) (a : History) : B132.Pattern :=
  if a = .nvul then B132.acute (width m - 3) 2 else B132.acute (width m - 1) 0

-- connects: Panini.Certified.AccentBases | Panini.Certified.FinalAccent | retained_eq | The genitive object supplies a kāraka. Retaining the kṛt contour places the peak three vowels from the end for ṇvul and at the end for ṇvuc.
theorem retained_eq (x : Input) (a : History) (d : Eligible x a) :
    retained x a = ordinary x.material a := by
  have e : FinalAccent.Connected (frame x a) := by
    exact ⟨by simp [frame,joins_iff,d],.inr (.inl ⟨.object,rfl⟩)⟩
  have h := (FinalAccent.exactDerivative.iff_spec
    ⟨frame x a,FinalAccent.score (frame x a) .natural⟩).mpr
      ⟨⟨e,_,rfl⟩,(FinalAccent.pattern_iff ..).mpr rfl⟩
  simp only [retained,h,if_true]
  simp only [FinalAccent.score,frame,right,lexical_eq]
  cases x.material <;> cases a <;> rfl

def beat (copy : Bool) (s : FinalAccent.Slot) : CompoundPitch.Beat :=
  let t : CompoundPitch.Pitch := match s.lexical with
    | .low => .low | .high => .high | .svarita => .svarita
  ⟨t,if copy then t else .low⟩

def transfer (copy : Bool) (w : FinalAccent.Member) : CompoundPitch.Member :=
  ⟨w.key,beat copy w.first,w.rest.map (beat copy)⟩

def boundary (x : Input) (a : History) : CompoundPitch.Boundary :=
  {x := transfer false (frame x a).left,y := transfer true (frame x a).right,
   form := .genitive,gender := .feminine,region := x.place,
   secondAffix := if licensed x a then .aka else .none,
   uses := if free x a then [] else [.sport]}

def special (x : Input) (a : History) :=
  let b := boundary x a
  CompoundPitch.applyPitch .initial false CompoundPitch.play ⟨b,CompoundPitch.score b .initial⟩

-- connects: Panini.Whole.GenitiveJoin | Panini.Certified.CompoundPitch | special_iff | Among these two uses only the compulsory object compound supplies the game condition. Regional origin remains an independent test.
theorem special_iff (x : Input) (a : History) (d : Eligible x a) :
    special x a = true ↔ x.use = .game ∧ x.place = .east := by
  by_cases g : x.use = .game <;>
    simp [special,CompoundPitch.exactPlay.iff_spec,CompoundPitch.Assign,
      CompoundPitch.realizes_iff,CompoundPitch.Used,boundary,free_iff x a d,
      licensed_iff,d.1.1,g]

def primary (x : Input) (a : History) :=
  if special x a then
    (CompoundPitch.score (boundary x a) .initial).map KeeperTone.tone
  else retained x a

def expected (x : Input) : B132.Pattern :=
  if x.use = .game then
    if x.place = .east then B132.acute 0 (width x.material - 1)
    else B132.acute (width x.material - 3) 2
  else B132.acute (width x.material - 1) 0

theorem priority (x : Input) (a : History) (d : Eligible x a) :
    primary x a = expected x := by
  have early : (CompoundPitch.score (boundary x a) .initial).map KeeperTone.tone =
      B132.acute 0 (width x.material - 1) := by
    simp only [CompoundPitch.score,boundary,frame,right,transfer,lexical_eq]
    cases x.material <;> cases a <;> rfl
  simp only [primary,special_iff x a d,early,retained_eq x a d]
  rcases d.1.1.2 with ⟨g,_,rfl⟩ | ⟨t,_,rfl⟩
  · simp [expected,ordinary,g]
  · simp [expected,ordinary,t]

theorem peak (x : Input) :
    (expected x).count .udatta = 1 ∧
    (expected x).length = width x.material ∧
    (expected x).idxOf .udatta < width x.material := by
  have h : width x.material ≥ 3 := by cases x.material <;> decide
  unfold expected
  repeat' split
  all_goals
    simp [B132.acute,B132.lows,List.idxOf_append,List.mem_replicate,
      List.count_replicate] <;> omega

def transcribe (w : String) (p : B132.Pattern) :=
  String.mk (KeeperTone.writeAt w.data (p.idxOf .udatta))

def entry (x : Input) (a : History) :=
  let p := primary x a
  ((a,p),transcribe (x.material.key ++ head x.material a) p)

def run (x : Input) :=
  ([History.nvul,.nvuc].filter (joins x)).map (entry x)

def Reading (x : Input) (t : History × B132.Pattern) (w : String) :=
  Eligible x t.1 ∧ t.2 = expected x ∧
    KeeperTone.Printed (stem x.material) (t.2.idxOf .udatta) w

theorem print_iff (x : Input) (w : String) :
    transcribe (stem x.material) (expected x) = w ↔
      KeeperTone.Printed (stem x.material) ((expected x).idxOf .udatta) w := by
  constructor
  · rintro rfl
    obtain ⟨l,v,r,q,h,i⟩ := KeeperTone.seat (stem x.material).data _ (peak x).2.2
    refine ⟨l,v,r,q,h,i,?_⟩
    rw [transcribe,← i,q]
    exact KeeperTone.write_split l r v h
  · rintro ⟨l,v,r,q,h,i,z⟩
    apply String.ext
    rw [transcribe,← i,q,z]
    exact KeeperTone.write_split l r v h

-- connects: Panini.Certified.ActionRelations | Panini.Certified.CompoundPitch | run_iff | The lost marker and the obligation to compound jointly distinguish three placements of the written acute in five lexical frames.
theorem run_iff (x : Input) (t : History × B132.Pattern) (w : String) :
    (t,w) ∈ run x ↔ Reading x t w := by
  obtain ⟨a,p⟩ := t
  simp only [run,List.mem_map,List.mem_filter,joins_iff]
  constructor
  · rintro ⟨b,⟨_,d⟩,eq⟩
    simp only [entry,Prod.mk.injEq,priority x b d,same_head] at eq
    rcases eq with ⟨⟨rfl,rfl⟩,rfl⟩
    exact ⟨d,rfl,(print_iff x _).mp rfl⟩
  · rintro ⟨d,e,h⟩
    change p = expected x at e
    subst p
    refine ⟨a,⟨by cases a <;> decide,d⟩,?_⟩
    simp only [entry,priority x a d,same_head,Prod.mk.injEq,true_and]
    exact (print_iff x _).mpr h

theorem progress (x : Input) (a : History) (d : Eligible x a) :
    entry x a ∈ run x :=
  List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨by cases a <;> decide,(joins_iff x a).mpr d⟩,rfl⟩

def grammar : Pass Input (History × B132.Pattern) String where
  accepts x := ∃ a, Eligible x a
  allows := Reading
  run := run
  checked := run_iff
  progress x := by
    constructor
    · rintro ⟨a,d⟩
      exact ⟨(entry x a).1,(entry x a).2,(run_iff ..).mp (progress x a d)⟩
    · rintro ⟨t,_,d,_⟩
      exact ⟨t.1,d⟩

/-- Two finite tests, structural scans of the supplied lists and
one structurally recursive transcription. The two uses are disjoint. -/
theorem bounded (x : Input) : (run x).length ≤ 1 := by
  by_cases g : x.use = .game
  · have h : ¬Eligible x .nvuc := by simp [Eligible,Available,Sense,g]
    simp [run,List.filter_cons,joins_iff,h]
    split <;> simp
  · have h : ¬Eligible x .nvul := by simp [Eligible,Available,Sense,g]
    simp [run,List.filter_cons,joins_iff,h]
    split <;> simp

def tree : Input :=
  {material := .sala,use := .game,named := true,place := .east,
   dependent := 3,event := 7,links := [(3,7)],patient := 9,referent := 4}

def north : Input := {tree with material := .jivaputra,place := .north}
def turn : Input := {tree with material := .flowers,use := .turn,named := false}

set_option maxHeartbeats 1000000 in
theorem contrasts :
    grammar.outputs tree = ["śā́labhañjikā"] ∧
    grammar.outputs {tree with material := .tala} = ["tā́labhañjikā"] ∧
    grammar.outputs {tree with material := .virana} = ["vī́raṇapuṣpapracāyikā"] ∧
    grammar.outputs north = ["jīvaputrapracā́yikā"] ∧
    grammar.outputs turn = ["puṣpapracāyikā́"] ∧
    free north .nvul = false ∧ free turn .nvuc = true := by decide +kernel

theorem controls :
    grammar.outputs {tree with named := false} = [] ∧
    grammar.outputs {tree with use := .description} = [] ∧
    grammar.outputs {tree with links := [(3,8)]} = [] ∧
    grammar.outputs {tree with referent := 9} = [] ∧
    grammar.outputs {tree with marks := [⟨⟨7,9,.object⟩,some .krt⟩]} = [] ∧
    grammar.outputs {tree with marks := [⟨⟨8,9,.object⟩,some .krt⟩]} =
      ["śā́labhañjikā"] := by decide +kernel

end Panini.Whole.PlayTone
