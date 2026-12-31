import Panini.Whole.Pass
import Panini.Derivation.Krtya
import Panini.Derivation.Markers
import Panini.Certified.KrtFormation
import Panini.Certified.RootFormation
import Panini.Certified.RootGrades
import Panini.Certified.VerbAlternation
import Panini.Certified.PitchConditions

/-!
# From a conveyance reading to the independent accent of ya

Take unprefixed transitive yujir in joining or duh in milking. Compare
only the ya-residue kṛtyas in ordinary object predication. The object
and conveyance relations are resolved facts indexed by event and entity.
A conveyance reading for another pair has no force. No preverb, upapada,
Vedic use, other lexical operation, new marker, inflection, dependent
svarita or sentence lowering. Output is the stem with one independent
accent in vowel order. On this inventory SLP1 and IAST stem letters agree.

Derivation.NyatSelection.transport already treats unaccented yuj and
masculine citation. Here the same patient controls competition for the
marked chain, which feeds both guṇa and pitch. Duh and ordinary yuj
share a grade and both have a tit proposal, but only duh overrides it.
This is distinct from the vañc nasal contact in Whole.StopChange.

Kāśikā and Nyāsa distinguish the fixed velar of yugya from ordinary
yogya. The latter takes ṇyat on a consonant-final stem. No pra or ni
exception to the velar rule is in scope.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.121.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.124.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.52.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm

Use 3.1.4 for pit and the root accent of 6.1.162. The independent
svarita proposal for tit gives way to initial accent for duh per
Kāśikā 6.1.214, which explicitly distinguishes ṇyat from yat. The
project numbers follow the Kāśikā text on the linked pages.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.4.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.185.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.214.htm
-/

namespace Panini.Whole.FixedKrt

open Batch Certified Derivation
open B132 (Pattern)

inductive Root where
  | yuj | duh
  deriving DecidableEq

def Root.word : Root → String
  | .yuj => "yuj"
  | .duh => "duh"

structure Input where
  root : Root
  event : Nat
  patient : Nat
  objects : List (Nat × Nat)
  vehicles : List (Nat × Nat)
  role : KrtFormation.Role := .object
  preverbs : List String := []

def Domain (x : Input) :=
  (x.event,x.patient) ∈ x.objects ∧ x.preverbs = [] ∧ x.role = .object

def Transport (x : Input) :=
  x.root = .yuj ∧ (x.event,x.patient) ∈ x.vehicles

def base (x : Input) : KrtFormation.Input :=
  {key := match x.root with | .yuj => "yuj.join" | .duh => "duh",
   sounds := match x.root with
     | .yuj => [.c "y",.u,.c "j"]
     | .duh => [.c "d",.u,.c "h"],
   preverbs := x.preverbs,
   meaning := if x.vehicles.contains (x.event,x.patient) then .vehicle else .unspecified}

/-- Only the fixed formation has a replacement in the marked chain.
The other branch retains its lexical key even after both sound changes. -/
inductive Link where
  | kyap
  | nyat (root : Root)
  deriving DecidableEq

def Link.source : Link → Root
  | .kyap => .yuj
  | .nyat r => r

def change : Link → Option String
  | .kyap => some (KrtFormation.substituteFinal "yuj" 'g')
  | .nyat _ => none

def taught (m : Link) :=
  Krtya.taught (match m with | .kyap => .kyap | .nyat _ => .nyat)

def marked (x : Input) (m : Link) :=
  KrtFormation.assemble (base x) x.role (Markers.spell (taught m)) (change m)

def fixed (x : Input) :=
  KrtFormation.run KrtFormation.vehicle ⟨base x,marked x .kyap⟩

def ordinary (x : Input) :=
  KrtFormation.run KrtFormation.basicNyat ⟨base x,marked x (.nyat x.root)⟩

theorem fixed_iff (x : Input) :
    fixed x = true ↔ Transport x ∧ x.preverbs = [] ∧ x.role = .object := by
  rw [fixed,KrtFormation.exactVehicle.iff_spec,← KrtFormation.parses_iff]
  have key : (base x).key = "yuj.join" ↔ x.root = .yuj := by
    cases h : x.root <;> simp [base,h]
  have sense : (base x).meaning = .vehicle ↔ (x.event,x.patient) ∈ x.vehicles := by
    simp [base]
  have role : marked x .kyap = KrtFormation.assemble (base x) .object "kyap" (some "yug") ↔
      x.role = .object :=
    ⟨fun h => congrArg KrtFormation.Output.role h,fun h => by unfold marked; rw [h]; rfl⟩
  change (base x).key = "yuj.join" ∧ x.preverbs = [] ∧ (base x).meaning = .vehicle ∧
    marked x .kyap = KrtFormation.assemble (base x) .object "kyap" (some "yug") ↔ _
  rw [key,sense,role]
  simp only [Transport,and_assoc,and_left_comm,and_comm]

theorem ordinary_iff (x : Input) : ordinary x = true ↔ x.role = .object := by
  have h : KrtFormation.NyatEnd (base x).sounds := by
    cases e : x.root
    · exact .inr (.inr ⟨"j",[.c "y",.u],by simp [base,e]⟩)
    · exact .inr (.inr ⟨"h",[.c "d",.u],by simp [base,e]⟩)
  rw [ordinary,KrtFormation.exactBasicNyat.iff_spec,← KrtFormation.regular_iff]
  refine ⟨fun p => congrArg KrtFormation.Output.role p.2,fun p => ⟨h,?_⟩⟩
  change marked x (.nyat x.root) = _
  unfold marked
  rw [p]
  rfl

def pick (x : Input) : Option Link :=
  if x.objects.contains (x.event,x.patient) && x.preverbs.isEmpty then
    if fixed x then some .kyap
    else if ordinary x then some (.nyat x.root) else none
  else none

def Licenses (x : Input) (m : Link) :=
  Domain x ∧ ((Transport x ∧ m = .kyap) ∨ (¬Transport x ∧ m = .nyat x.root))

theorem pick_iff (x : Input) (m : Link) : pick x = some m ↔ Licenses x m := by
  by_cases o : (x.event,x.patient) ∈ x.objects
  · by_cases p : x.preverbs = []
    · by_cases r : x.role = .object <;> by_cases v : Transport x <;>
        simp [pick,Licenses,Domain,fixed_iff,ordinary_iff,o,p,r,v] <;> exact eq_comm
    · simp [pick,Licenses,Domain,p]
  · simp [pick,Licenses,Domain,o]

def select : Pass Input KrtFormation.Output Link where
  accepts := Domain
  allows x y m := Licenses x m ∧ y = marked x m
  run x := (pick x).toList.map fun m => (marked x m,m)
  checked := by
    intro x y m
    simp only [List.mem_map,Prod.mk.injEq,Option.mem_toList]
    exact ⟨by rintro ⟨_,h,rfl,rfl⟩; exact ⟨(pick_iff x _).mp h,rfl⟩,
      fun ⟨h,e⟩ => ⟨m,(pick_iff x m).mpr h,e.symm,rfl⟩⟩
  progress := by
    intro x
    constructor
    · intro d
      by_cases v : Transport x
      · exact ⟨_,.kyap,⟨d,.inl ⟨v,rfl⟩⟩,rfl⟩
      · exact ⟨_,.nyat x.root,⟨d,.inr ⟨v,rfl⟩⟩,rfl⟩
    · rintro ⟨_,_,⟨d,_⟩,_⟩
      exact d

/-! The same removed letters supply both the kit obstacle and pit
lowering. Convert ṇ to the SLP1 retroflex nasal R for the accent engine. -/

def history (m : Link) := Markers.parse (.affix false false) (taught m)
def body (m : Link) := Markers.spell (Markers.audible (history m))
def marks (m : Link) :=
  (Markers.spell (Markers.deleted (history m))).toList.map fun c => if c = 'ṇ' then 'R' else c

theorem recorded (m : Link) :
    Markers.source (history m) = taught m ∧ body m = "ya" ∧
    marks m = (match m with | .kyap => ['k','p'] | .nyat _ => ['R','t']) := by
  refine ⟨(Markers.accounting _ _).1,?_,?_⟩ <;> cases m <;> rfl

def raw (m : Link) := ((change m).getD m.source.word).toList

def edge (m : Link) : RootGrades.Edge :=
  let left := (raw m).dropLast
  let c := (raw m).getLast?.getD ' '
  ⟨left,c,if marks m == ['R','t'] then .nyat else .other,left ++ [B173.velar c]⟩

def stopped (m : Link) :=
  if RootGrades.velarRun (edge m) then (edge m).result else raw m

theorem velar_iff (m : Link) : RootGrades.velarRun (edge m) = true ↔ m = .nyat .yuj := by
  rw [RootGrades.exactVelar.iff_spec]
  rcases m with _ | (_ | _) <;> unfold RootGrades.Velar RootGrades.Trigger <;> decide

def suffix (m : Link) : VerbAlternation.Suffix :=
  {cls := .ardha, text := (body m).toList, marks := (marks m).filterMap fun
    | 'k' => some .k | 'p' => some .p | 'R' => some .nn | _ => none}

def site (m : Link) : VerbAlternation.Site :=
  let xs := stopped m
  let v := xs[1]?.getD ' '
  {left := xs.take 1,trial := v,right := xs.drop 2,a := suffix m,
   out := xs.take 1 ++ B175.guna v ++ xs.drop 2}

theorem grade_iff (m : Link) :
    VerbAlternation.internalRun (site m) = true ↔ m ≠ .kyap := by
  rw [VerbAlternation.exactInternal.iff_spec]
  have light : VerbAlternation.Light (site m) := by
    refine ⟨.inr (.inl ?_),?_⟩
    · rcases m with _ | (_ | _) <;> rfl
    · rcases m with _ | (_ | _)
      · exact ⟨'g',by decide,rfl⟩
      · exact ⟨'g',by decide,rfl⟩
      · exact ⟨'h',by decide,rfl⟩
  have g : VerbAlternation.Graded (site m) := by
    refine ⟨['o'],.inr (.inl ⟨.inl ?_,rfl⟩),?_⟩ <;> rcases m with _ | (_ | _) <;> rfl
  rw [VerbAlternation.Internal,or_iff_left_of_imp (fun _ => light),and_iff_left g,
    and_iff_left light]
  rcases m with _ | (_ | _) <;> unfold VerbAlternation.Free VerbAlternation.Verbal <;> decide

def radical (m : Link) :=
  String.mk (if VerbAlternation.internalRun (site m) then (site m).out else stopped m)

-- connects: Panini.Certified.RootGrades | Panini.Certified.VerbAlternation | radical_eq | The two sources of final g leave different effective marker sets for guṇa at u.
theorem radical_eq (m : Link) :
    radical m = (match m with | .kyap => "yug" | .nyat .yuj => "yog" | .nyat .duh => "doh") := by
  simp only [radical,grade_iff,stopped,velar_iff]
  rcases m with _ | (_ | _) <;> rfl

/-! Independent accent proposals on the realized stem. The named-root
exception must compare the lexical key, not the graded spelling. -/

def ask (m : Link) (out : Pattern) : AccentBases.Ask :=
  ⟨{base := radical m,ending := body m,key := m.source.word,markers := marks m,root := true},out⟩

def high : Pattern := [.udatta,.low]
def fall : Pattern := [.low,.svarita]

def special (m : Link) := AccentRemainders.fromNyat
  ⟨ask m high,if marks m == ['R','t'] then .nyat else .other⟩

def low (m : Link) :=
  let sounds := (body m).toList.map fun c =>
    if B132.isVowel c then B032.Sound.vowel c else .consonant c
  RootFormation.run RootFormation.lower
    ⟨⟨sounds,false,(marks m).contains 'p'⟩,B032.markFirst .anudatta sounds⟩

theorem special_iff (m : Link) : special m = true ↔ m = .nyat .duh := by
  rw [special,AccentRemainders.exactNyat.iff_spec]
  rcases m with _ | (_ | _) <;>
    unfold AccentRemainders.FromNyat AccentBases.Initial AccentBases.Peak <;> decide

theorem fall_iff (m : Link) : PitchConditions.falling (ask m fall) = true ↔ m ≠ .kyap := by
  rw [PitchConditions.exactFalling.iff_spec]
  rcases m with _ | (_ | _) <;> unfold PitchConditions.Falling <;> decide

theorem low_iff (m : Link) : low m = true ↔ m = .kyap := by
  simp only [low,RootFormation.exactLow.iff_spec,RootFormation.lowReading,
    ← RootFormation.mark_iff,and_true]
  rcases m with _ | (_ | _) <;> decide

theorem root_high (m : Link) : AccentBases.rootMark (ask m high) = true := by
  rw [AccentBases.exactRoot.iff_spec]
  rcases m with _ | (_ | _) <;>
    unfold AccentBases.RootMark AccentBases.BeforeSuffix AccentBases.Peak <;> decide

inductive Source where
  | root | tit | named
  deriving DecidableEq

abbrev Word := String × Pattern

def realize (m : Link) : List (Source × Word) :=
  let text := radical m ++ body m
  if special m then [(.named,text,high)]
  else if PitchConditions.falling (ask m fall) then [(.tit,text,fall)]
  else if low m && AccentBases.rootMark (ask m high) then [(.root,text,high)]
  else []

def Reading : Link → Source × Word
  | .kyap => (.root,"yugya",[.udatta,.low])
  | .nyat .yuj => (.tit,"yogya",[.low,.svarita])
  | .nyat .duh => (.named,"dohya",[.udatta,.low])

-- connects: Panini.Certified.PitchConditions | Panini.Certified.AccentRemainders | realize_eq | Duh overrides the shared tit proposal while ordinary yuj keeps its suffix svarita.
theorem realize_eq (m : Link) : realize m = [Reading m] := by
  simp only [realize,radical_eq,(recorded m).2.1,special_iff,fall_iff,root_high,
    Bool.and_true,low_iff]
  rcases m with _ | (_ | _) <;> rfl

def accent : Pass Link Source Word where
  accepts _ := True
  allows m t w := (t,w) = Reading m
  run := realize
  checked m t w := by rw [realize_eq,List.mem_singleton]
  progress m := ⟨fun _ => ⟨(Reading m).1,(Reading m).2,rfl⟩,fun _ => trivial⟩

def safe : select.Feeds accent := fun _ _ _ _ => trivial
def grammar := select.chain accent safe

/-- The criterion refers to the supplied event facts and overt word,
independently of intermediate proposals, markers and pitch priority. -/
def Attested (x : Input) (w : Word) :=
  Domain x ∧
  ((x.root = .yuj ∧ (x.event,x.patient) ∈ x.vehicles ∧ w = ("yugya",[.udatta,.low])) ∨
   (x.root = .yuj ∧ (x.event,x.patient) ∉ x.vehicles ∧ w = ("yogya",[.low,.svarita])) ∨
   (x.root = .duh ∧ w = ("dohya",[.udatta,.low])))

theorem path_iff (x : Input) (y : KrtFormation.Output) (m : Link) (t : Source) (w : Word) :
    ((y,m,t),w) ∈ grammar.run x ↔
    Licenses x m ∧ y = marked x m ∧ (t,w) = Reading m := by
  rw [grammar.checked]
  exact and_assoc

-- connects: Panini.Certified.KrtFormation | Panini.Certified.PitchConditions | complete | Event-specific priority for fixed kyap determines whether the same ya can bear independent svarita.
theorem complete (x : Input) (w : Word) : w ∈ grammar.outputs x ↔ Attested x w := by
  rw [Pass.realizes]
  simp only [Prod.exists,← grammar.checked,path_iff]
  cases r : x.root <;> by_cases v : (x.event,x.patient) ∈ x.vehicles <;>
    simp [Licenses,Transport,Attested,r,v,Reading,and_assoc]

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  simp only [Pass.realizes]
  exact (grammar.progress x).trans exists_comm

theorem continued {x y m} (h : (y,m) ∈ select.run x) :
    ∃ t w, ((y,m,t),w) ∈ grammar.run x :=
  select.continues accent safe h

/-- Two nonrecursive passes. At most one intermediate and one continuation. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 1 := by
  simp only [grammar,Pass.chain,select,accent,realize_eq]
  cases pick x <;> simp

def draft : Input :=
  {root := .yuj,event := 4,patient := 9,objects := [(4,9)],vehicles := [(4,9)]}

def other : Input := {draft with vehicles := [(5,9),(4,8)]}
def cow : Input := {other with root := .duh}

theorem examples :
    ordinary draft = true ∧ grammar.outputs draft = [("yugya",high)] ∧
    grammar.outputs other = [("yogya",fall)] ∧
    PitchConditions.falling (ask (.nyat .duh) fall) = true ∧
    grammar.outputs cow = [("dohya",high)] := by decide

theorem controls :
    ("yogya",fall) ∉ grammar.outputs draft ∧ ("yugya",high) ∉ grammar.outputs other ∧
    ("yogya",high) ∉ grammar.outputs other ∧ ("dohya",fall) ∉ grammar.outputs cow ∧
    grammar.outputs {draft with objects := [(4,8),(5,9)]} = [] ∧
    grammar.outputs {draft with role := .agent} = [] ∧
    grammar.outputs {other with preverbs := ["pra"]} = [] := by decide

end Panini.Whole.FixedKrt
