import Panini.Certified.LexicalNumber
import Panini.Certified.Declension
import Panini.Certified.WordIdentity

/-!
# From constituent evidence to the neuter ending

This is a decision at one already analysed node. See the readings and
local examples in Certified.CompoundGender, Certified.LexicalNumber,
Batch.B028–29 and Certified.Declension, especially Kāśikā and Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.12.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.14.htm .
Use the project's 2.4 numbering throughout.

The dvandva input presupposes compatible, distinct designations in
licensed order. The same members supply all semantic tests. The caller
identifies the exact recited junction, the number of referents under
enumeration, the derived day/night finals, the register and any overt
qualification. As in the local rules, a population reading and a plural
source form are distinct. Historical fields concern only the cited words.

We take the specific requirements through 11 before the class options,
with generic 6 yielding to those options. Thus e.g. lasting enmity
prevails over the animal option. The listed dual veto is specific, and
15–16 act on the survivors. We make no claim about inconsistent analyses
(e.g. mutually incompatible lexical annotations), unmodeled supplements
or independent restrictions on coordination. Silence of the collective
rules leaves ordinary enumeration. We track one collective dvandva at
a time. Repeated dvigu collections have their own count below.
-/

namespace Panini.Whole.CollectiveNumber

open Batch Certified CompoundGender
open B028 (Reading Gender)
open B161 (Count Case)

structure Member where
  word : LexicalNumber.Term
  sense : Entry := {}
  part : Part := .other
  size : Option Ordering := none

def Member.constituent (x : Member) : Constituent :=
  ⟨x.part,x.size,x.word.population,x.word.pluralForm,x.word.family == .livestock⟩

structure Input where
  first : Member
  second : Member
  rest : List Member := []
  kind : Kind := .dvandva
  known : Bool := false
  verb : String := ""
  aorist : Bool := false
  textClose : Bool := false
  practiceClose : Bool := false
  relation : Relation := .unrelated
  permanent : Bool := false
  stem : String
  number : B029.CoordNumber
  measure : Measurement := .absent
  register : B029.Register := .ordinary
  final : B029.Right

def series (x : Input) : Series :=
  ⟨x.kind,x.first.sense,x.second.sense,x.rest.map Member.sense,x.known,x.verb,
    x.aorist,x.textClose,x.practiceClose,x.relation,x.permanent⟩

def constituents (x : Input) : Compound :=
  ⟨x.kind,(x.first :: x.second :: x.rest).map Member.constituent⟩

def group (x : Input) : LexicalNumber.Group :=
  ⟨x.kind,x.first.word,x.second.word,x.rest.map Member.word⟩

def citation (x : Input) : Citation := ⟨x.kind,x.stem,x.number⟩

/-- All these tests run on the same list. No selector identifying a
winning sūtra is an input. -/
def mandatory (x : Input) : Bool :=
  let q : Query Series Reading := ⟨series x,.collective⟩
  let p : Query Compound Reading := ⟨constituents x,.collective⟩
  check (collectiveIf groupParts) p ||
  check (numberActions .schools) q || check (numberActions .sacrifices) q ||
  check (numberActions .study) q || check (numberActions .geography) q ||
  check (collectiveIf (·.all small)) p || check (numberActions .hostility) q ||
  check (numberActions .historical) q || check (citedActions .fixed) ⟨citation x,.collective⟩

def Required (x : Input) : Prop :=
  components (constituents x).members ∨ applicability .schools (series x) ∨
  applicability .sacrifices (series x) ∨ applicability .study (series x) ∨
  applicability .geography (series x) ∨ creatures (constituents x).members ∨
  applicability .hostility (series x) ∨ applicability .historical (series x) ∨
  x.stem ∈ gavashva

theorem mandatory_iff (x : Input) :
    mandatory x = true ↔ x.kind = .dvandva ∧ Required x := by
  have two : ∃ a b l, (constituents x).members = a :: b :: l := ⟨_,_,_,rfl⟩
  simp only [mandatory,Bool.or_eq_true,exactParts.iff_spec,exactSchools.iff_spec,
    exactRites.iff_spec,exactStudy.iff_spec,exactPlaces.iff_spec,exactCreatures.iff_spec,
    exactHostility.iff_spec,exactHistorical.iff_spec,exactGavashva.iff_spec,
    category,numberSpec,fixedSpec,two,true_and,or_true,true_or,and_true,
    ← List.mem_iff_append]
  by_cases h : x.kind = .dvandva <;>
    simp [series,constituents,citation,h,Required,or_assoc]

def kinds (x : Input) := check LexicalNumber.general ⟨group x,.collective⟩

def Generic (x : Input) : Prop :=
  ∀ t ∈ LexicalNumber.terms (group x),
    t.use = .kind ∧ t.domain = .inanimate ∧ t.individuals = false

theorem kinds_iff (x : Input) : kinds x = true ↔ x.kind = .dvandva ∧ Generic x := by
  rw [kinds,LexicalNumber.exactKinds.iff_spec]
  simp only [LexicalNumber.KindOnly,Generic,not_exists,not_and,Bool.not_eq_true,
    and_true,forall_and,and_assoc]
  rfl

def flexible (x : Input) :=
  check LexicalNumber.option ⟨group x,.coordinate⟩ ||
    check (numberActions .contrary) ⟨series x,.coordinate⟩

def Optional (x : Input) : Prop :=
  LexicalNumber.Named (group x) ∨ LexicalNumber.RelatedGroup (group x) ∨
    applicability .contrary (series x)

theorem flexible_iff (x : Input) :
    flexible x = true ↔ x.kind = .dvandva ∧ Optional x := by
  rw [flexible,Bool.or_eq_true,LexicalNumber.exactChoices.iff_spec,exactContraries.iff_spec]
  simp [LexicalNumber.Options,numberSpec,series,group,Optional,and_or_left,or_assoc]

def veto (x : Input) := check (citedActions .separate) ⟨citation x,.coordinate⟩
def ListedDual (x : Input) := x.number = .dual ∧ x.stem ∈ dadhipayas

theorem veto_iff (x : Input) : veto x = true ↔ x.kind = .dvandva ∧ ListedDual x := by
  rw [veto,exactDadhipayas.iff_spec]
  cases h : x.number <;> simp [separateSpec,citation,ListedDual,h,← List.mem_iff_append]

def incoming (x : Input) : List Reading :=
  if x.kind != .dvandva then []
  else if veto x then [.coordinate]
  else if mandatory x then [.collective]
  else if flexible x then [.collective,.coordinate]
  else if kinds x then [.collective] else [.coordinate]

def UnitAllowed (x : Input) :=
  x.kind = .dvandva ∧ ¬ListedDual x ∧ (Required x ∨ Generic x ∨ Optional x)

def Separate (x : Input) :=
  x.kind = .dvandva ∧ (ListedDual x ∨ (¬Required x ∧ (Optional x ∨ ¬Generic x)))

-- connects: Panini.Certified.CompoundGender | Panini.Certified.LexicalNumber | incoming_iff | The dual list vetoes the optional collective and lasting hostility defeats the ordinary animal option on a common member sequence.
theorem incoming_iff (x : Input) :
    (.collective ∈ incoming x ↔ UnitAllowed x) ∧
    (.coordinate ∈ incoming x ↔ Separate x) := by
  by_cases k : x.kind = .dvandva
  · have a := mandatory_iff x
    have b := kinds_iff x
    have c := flexible_iff x
    have d := veto_iff x
    simp only [k,true_and] at a b c d
    simp only [UnitAllowed,Separate,← a,← b,← c,← d,incoming,k,bne_self_eq_false,
      Bool.false_eq_true,if_false,true_and]
    cases veto x <;> cases mandatory x <;> cases flexible x <;> cases kinds x <;> simp
  · simp [incoming,k,UnitAllowed,Separate]

def qualified (x : Input) : List Reading :=
  let site : Counted := ⟨x.kind,incoming x,x.measure⟩
  let changes := countActions .exactAmount site ++ countActions .near site
  if changes.isEmpty then incoming x else changes

def Qualified (x : Input) : Reading → Prop
  | .collective => UnitAllowed x ∧ ¬ ∃ n, x.measure = .exactAmount n
  | .coordinate => Separate x ∨ (UnitAllowed x ∧
      ((∃ n, x.measure = .exactAmount n) ∨ ∃ n, x.measure = .near n))

private theorem override_iff (x : Input) (r : Reading) :
    let site : Counted := ⟨x.kind,incoming x,x.measure⟩
    r ∈ countActions .exactAmount site ++ countActions .near site ↔
      UnitAllowed x ∧ (((∃ n, x.measure = .exactAmount n) ∧ r = .coordinate) ∨
        ∃ n, x.measure = .near n) := by
  intro site
  rw [List.mem_append,← check_iff _ ⟨site,r⟩,← check_iff _ ⟨site,r⟩,
    exactCount.iff_spec,exactApproximate.iff_spec]
  by_cases k : x.kind = .dvandva
  · cases r <;> simp [site,countSpec,← List.mem_iff_append,(incoming_iff x).1,
      k,and_or_left]
  · simp [site,countSpec,UnitAllowed,k]

theorem qualified_iff (x : Input) (r : Reading) :
    r ∈ qualified x ↔ Qualified x r := by
  let site : Counted := ⟨x.kind,incoming x,x.measure⟩
  let changes := countActions .exactAmount site ++ countActions .near site
  have empty : changes.isEmpty = true ↔
      ¬ (UnitAllowed x ∧ ((∃ n, x.measure = .exactAmount n) ∨ ∃ n, x.measure = .near n)) := by
    rw [← show .coordinate ∈ changes ↔ UnitAllowed x ∧
        ((∃ n, x.measure = .exactAmount n) ∨ ∃ n, x.measure = .near n) from
          by simpa only [and_true] using override_iff x .coordinate]
    rw [List.isEmpty_iff]
    constructor
    · intro e
      simp [e]
    · intro no
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy
      obtain ⟨u,h⟩ := (override_iff x y).mp hy
      exact no ((override_iff x _).mpr ⟨u,h.imp_left (fun e => ⟨e.1,rfl⟩)⟩)
  change r ∈ (if changes.isEmpty then incoming x else changes) ↔ _
  split
  · rename_i h
    have bad := empty.mp h
    cases r <;> simp only [Qualified,(incoming_iff x).1,(incoming_iff x).2]
    · exact ⟨fun u => ⟨u,fun e => bad ⟨u,.inl e⟩⟩,And.left⟩
    · simp [bad]
  · rename_i h
    obtain ⟨u,exactOrNear⟩ := Classical.byContradiction (mt empty.mpr h)
    have eqn := override_iff x r
    change r ∈ changes ↔ _ at eqn
    rw [eqn]
    rcases exactOrNear with ⟨n,e⟩|⟨n,e⟩ <;> cases r <;> simp [Qualified,u,e]

/-! ## The surviving reading controls agreement

The head annotation identifies the derived rātra, ahna and aha, or
the lexical final (including vaḍavā and śiśira). As with the member
genders it is supplied at the node. The named left members are read
from the lexical analysis in the very same order used for 12. A longer
series fails the whole-pair test, but retains a derived final for 29.
-/

def initial (x : Input) : B029.Left :=
  match x.first.word.key with
  | .ashva => .ashva
  | .other "hemanta" => .hemanta
  | .other "ahan" => .ahan
  | _ => .other

def enumeration (x : Input) : Pair :=
  ⟨.enumerate x.number,x.register,if x.rest.isEmpty then initial x else .other,x.final⟩

def date (x : Input) : LexicalNumber.Day :=
  ⟨.coordinate x.number,x.register,initial x,x.final,!x.rest.isEmpty⟩

def DayFinal (y : B029.Right) := y = .ratra ∨ y = .ahna ∨ y = .aha

def Night (x : Input) :=
  x.rest = [] ∧ x.register = .vedic ∧ initial x = .ahan ∧ x.final = .ratra

def Male (x : Input) :=
  (x.rest = [] ∧ initial x = .ashva ∧ x.final = .vadava) ∨
  (x.rest = [] ∧ x.register = .vedic ∧ initial x = .hemanta ∧ x.final = .shishira) ∨
  (DayFinal x.final ∧ ¬Night x)

def masculine (x : Input) :=
  check (pairActions .horse) ⟨enumeration x,.masc⟩ ||
  check (pairActions .vedic) ⟨enumeration x,.masc⟩ ||
  check LexicalNumber.dayRule ⟨date x,.masc⟩

def night (x : Input) := check (pairActions .vedic) ⟨enumeration x,.neut⟩

theorem masculine_iff (x : Input) : masculine x = true ↔ Male x := by
  rw [masculine,Bool.or_eq_true,Bool.or_eq_true,exactHorse.iff_spec,
    exactVedic.iff_spec,LexicalNumber.exactDay.iff_spec]
  by_cases h : x.rest = [] <;> cases n : x.number <;>
    simp [pairSpec,enumeration,LexicalNumber.DaySpec,date,Male,DayFinal,Night,h,n,
      List.isEmpty_iff,or_assoc,and_comm]

theorem night_iff (x : Input) : night x = true ↔ Night x := by
  rw [night,exactVedic.iff_spec]
  by_cases h : x.rest = [] <;> cases n : x.number <;>
    simp [pairSpec,enumeration,Night,h,n,List.isEmpty_iff]

def ordinary (x : Input) : LexicalNumber.Agreement :=
  ⟨.enumerate,.other,false,(series x).words.map Entry.gender⟩

def Last (x : Input) (g : Gender) :=
  ∃ a as, (series x).words.map Entry.gender = (a :: as) ++ [g]

def agrees (x : Input) (r : Reading) (g : Gender) : Bool :=
  match r with
  | .collective =>
    check LexicalNumber.genderChoices ⟨⟨.aggregate,.other,false⟩,⟨g,false⟩⟩
  | .coordinate =>
    if night x then g == .neuter
    else if masculine x then g == .masc
    else check LexicalNumber.copyLast ⟨ordinary x,g⟩

def Agrees (x : Input) (r : Reading) (g : Gender) : Prop :=
  match r with
  | .collective => g = .neuter
  | .coordinate =>
    (Night x ∧ g = .neuter) ∨
    (¬Night x ∧ ((Male x ∧ g = .masc) ∨ (¬Male x ∧ Last x g)))

-- connects: Panini.Certified.CompoundGender | Panini.Certified.LexicalNumber | agrees_iff | Collective gender bypasses the enumerative exceptions, including Vedic ahorātra where 28 displaces 29.
theorem agrees_iff (x : Input) (r : Reading) (g : Gender) :
    agrees x r g = true ↔ Agrees x r g := by
  cases r with
  | collective =>
    rw [agrees,LexicalNumber.exactAggregate.iff_spec]
    simp [Agrees,LexicalNumber.GenderChoices]
  | coordinate =>
    cases n : night x <;> cases m : masculine x <;>
      simp [agrees,Agrees,← night_iff,← masculine_iff,n,m,LexicalNumber.exactFinal.iff_spec,
        LexicalNumber.Copies,ordinary,Last]

/-! ## Direct neuter substitutions on a live external slot

The stem input here is the current neuter aṅga after any independent
adjustments. The lexical head is ordinary (no ḍatara, ḍatama, itara,
anyatara or anya, and no principal ṣaṭ). Use a common residual key
for that class. None means no edit by *these neuter rules*, so that,
for instance, an āp dual can still receive its own independent change.
We keep the original suP even when it is elided.
-/

def gender : Gender → Declension.Gender
  | .neuter => .neuter
  | .masc => .masculine
  | .fem => .feminine

structure Frame where
  stem : String
  cas : Case

def singular (f : Frame) (g : Gender) : Declension.Singular :=
  ⟨f.stem.data,.lexical "other",gender g,.ordinary⟩

def edit (f : Frame) (g : Gender) (n : Count) : Option B160.Ending :=
  if Declension.singularRun .elision ⟨singular f g,f.cas,n,.luk⟩ then some .luk
  else if Declension.singularRun .am ⟨singular f g,f.cas,n,.replace "am"⟩ then
    some (.replace "am")
  else if Declension.run (.both .du) Declension.dualNeuter
      ⟨⟨f.stem.data,.other,gender g⟩,f.cas,n,.replace "śī"⟩ then some (.replace "śī")
  else if Declension.run (.both .pl) Declension.neuterPlural
      ⟨⟨f.stem.data,.other,gender g⟩,f.cas,n,.replace "śi"⟩ then some (.replace "śi")
  else none

def expected (f : Frame) (g : Gender) (n : Count) : Option B160.Ending :=
  if (f.cas = .nom ∨ f.cas = .acc) ∧ g = .neuter then
    some (match n with
      | .sg => if f.stem.data.getLast? = some 'a' then .replace "am" else .luk
      | .du => .replace "śī"
      | .pl => .replace "śi")
  else none

theorem edit_eq (f : Frame) (g : Gender) (n : Count) :
    edit f g n = expected f g n := by
  have zero : (¬Declension.five (.lexical "other")) := by
    simp [Declension.five]
  have gn : gender g = .neuter ↔ g = .neuter := by cases g <;> decide
  unfold edit
  repeat' split
  all_goals simp only [Declension.neuterLuk.iff_spec,Declension.neuterAm.iff_spec,
    Declension.neuterDual.iff_spec,Declension.shortShi.iff_spec,
    Declension.singularSpec,Declension.neuterSpec,Declension.shortShiSpec,
    Declension.Slot,Declension.SixClass,Declension.condition,Declension.shortA,
    singular,gn,zero,← List.getLast?_eq_some_iff] at *
  all_goals by_cases d : f.cas = .nom ∨ f.cas = .acc <;> cases n <;>
    by_cases h : g = .neuter <;> simp_all [expected]

structure Output where
  number : Count
  gender : Gender
  original : B161.Sup
  change : Option B160.Ending
  deriving DecidableEq

def emit (f : Frame) (n : Count) (g : Gender) : Output :=
  ⟨n,g,B161.source f.cas n,edit f g n⟩

def Slot (f : Frame) (o : Output) :=
  o.original = B161.source f.cas o.number ∧ o.change = expected f o.gender o.number

theorem emit_iff (f : Frame) (n : Count) (g : Gender) (o : Output) :
    emit f n g = o ↔ n = o.number ∧ g = o.gender ∧ Slot f o := by
  cases o
  simp [emit,Slot,edit_eq]
  rintro rfl rfl
  simp [eq_comm]

def column (x : Input) : Reading → Count
  | .collective => .sg
  | .coordinate => if x.number = .dual then .du else .pl

def allGenders : List Gender := [.neuter,.masc,.fem]

theorem available (g : Gender) : g ∈ allGenders := by cases g <;> decide

def run (x : Input) (f : Frame) : List (Reading × Output) :=
  (qualified x).flatMap fun r =>
    (allGenders.filter (agrees x r)).map fun g => (r,emit f (column x r) g)

def Licenses (x : Input) (f : Frame) (r : Reading) (o : Output) :=
  Qualified x r ∧ Agrees x r o.gender ∧ column x r = o.number ∧ Slot f o

-- connects: Panini.Certified.LexicalNumber | Panini.Certified.Declension | endings_iff | The licensed interpretation and its agreement decide the live suP, neuter elision or replacement, preserving both outcomes of approximation.
theorem endings_iff (x : Input) (f : Frame) (r : Reading) (o : Output) :
    (r,o) ∈ run x f ↔ Licenses x f r o := by
  simp only [run,List.mem_flatMap,List.mem_map,List.mem_filter,available,true_and,
    agrees_iff,qualified_iff,Prod.mk.injEq,emit_iff,Licenses]
  constructor
  · rintro ⟨_,u,_,a,rfl,n,rfl,s⟩
    exact ⟨u,a,n,s⟩
  · rintro ⟨u,a,n,s⟩
    exact ⟨r,u,o.gender,a,rfl,n,rfl,s⟩

/-! ## Several collections of the same dvigu

Use 2.4.1 on the occurrence list. No agreement is produced for zero
occurrences or for a dvigu in a different sense. Following the Nyāsa
reading in LexicalNumber, dvirātra and dvyaha have a special masculine
final. The tail and pātrādi annotations concern the ordinary route.
The caller supplies the neuter stem after any special n loss. The loss
decision is retained independently of the ending action.
-/

structure Collections where
  sense : DviguSense := .aggregate
  instances : List (List Nat)
  tail : LexicalNumber.Tail
  patradi : Bool := false
  final : B029.Right

def sessions (x : Collections) : Groups := ⟨.dvigu x.sense,x.instances⟩

def counted (x : Collections) : LexicalNumber.Whole :=
  ⟨.counted x.sense,x.tail,x.patradi⟩

def dviguDay (x : Collections) :=
  check LexicalNumber.dayRule ⟨⟨.dvigu,.ordinary,.other,x.final,false⟩,.masc⟩

theorem dviguDay_iff (x : Collections) : dviguDay x = true ↔ DayFinal x.final := by
  rw [dviguDay,LexicalNumber.exactDay.iff_spec]
  simp [LexicalNumber.DaySpec,DayFinal]

def columnOf : B028.Number → Count
  | .singular => .sg
  | .dual => .du
  | .plural => .pl

def collectionCount (x : Collections) (n : Count) : Prop :=
  x.sense = .aggregate ∧
    ((n = .sg ∧ x.instances.length = 1) ∨ (n = .du ∧ x.instances.length = 2) ∨
     (n = .pl ∧ 3 ≤ x.instances.length))

theorem counts (x : Collections) (n : Count) :
    n ∈ (groupActions (sessions x)).map columnOf ↔ collectionCount x n := by
  have h (m : B028.Number) : m ∈ groupActions (sessions x) ↔ groupSpec ⟨sessions x,m⟩ :=
    (check_iff groupActions ⟨sessions x,m⟩).symm.trans (exactDvigu.iff_spec _)
  simp only [List.mem_map,h]
  simp only [groupSpec,sessions,collectionCount]
  cases e : x.instances with
  | nil => simp
  | cons a l =>
    match l with
    | [] | [_] | _ :: _ :: _ => cases n <;> simp [columnOf,and_assoc,exists_and_left]

def alternatives (x : Collections) : List LexicalNumber.Result :=
  if dviguDay x then [⟨.masc,false⟩] else LexicalNumber.genderChoices (counted x)

def GenderLoss (x : Collections) (g : Gender) (loss : Bool) :=
  (DayFinal x.final ∧ g = .masc ∧ loss = false) ∨
  (¬DayFinal x.final ∧ (loss = true ↔ x.tail = .an) ∧
    ((g = .neuter ∧ (x.patradi = true ∨ x.tail ≠ .shortA)) ∨
     (g = .fem ∧ x.patradi = false ∧
       (x.tail = .shortA ∨ x.tail = .ap ∨ x.tail = .an))))

theorem alternatives_iff (x : Collections) (h : x.sense = .aggregate)
    (a : LexicalNumber.Result) :
    a ∈ alternatives x ↔ GenderLoss x a.gender a.specialLoss := by
  rcases a with ⟨g,l⟩
  unfold alternatives
  split
  · rename_i d
    simp [GenderLoss,(dviguDay_iff _).mp d]
  · rename_i d
    rw [← check_iff LexicalNumber.genderChoices ⟨counted x,⟨g,l⟩⟩,LexicalNumber.exactAggregate.iff_spec]
    simp [GenderLoss,mt (dviguDay_iff x).mpr d,LexicalNumber.GenderChoices,counted,h]

def collect (x : Collections) (f : Frame) : List (Bool × Output) :=
  ((groupActions (sessions x)).map columnOf).flatMap fun n =>
    (alternatives x).map fun a => (a.specialLoss,emit f n a.gender)

-- connects: Panini.Certified.CompoundGender | Panini.Certified.LexicalNumber | collect_iff | The count of collections selects the external slot for every surviving gender and n loss choice, with the day and night override.
theorem collect_iff (x : Collections) (f : Frame) (loss : Bool) (o : Output) :
    (loss,o) ∈ collect x f ↔
      collectionCount x o.number ∧ GenderLoss x o.gender loss ∧ Slot f o := by
  simp only [collect,List.mem_flatMap,counts]
  simp only [List.mem_map,Prod.mk.injEq,emit_iff]
  constructor
  · rintro ⟨_,c,a,m,rfl,rfl,e,s⟩
    rw [← e]
    exact ⟨c,(alternatives_iff x c.1 a).mp m,s⟩
  · rintro ⟨c,h,s⟩
    exact ⟨o.number,c,⟨o.gender,loss⟩,(alternatives_iff x c.1 _).mpr h,rfl,rfl,rfl,s⟩

/-! ## Headed compounds and the stem actually available for inflection

The heading of 19 must reach the relevant article. To test the body
separately, instantiate its inherited category with ordinary tatpuruṣa.
This leaves 19 as the actual gate on the input kind. The scope ends
before the last-member rule. In particular nañ blocks inheritance while
a genuine apatha can still be neuter. Use the ordinary two-member
last-gender branch outside the five Nyāsa exclusions in 26. The
additional cases of 18 and apatha have their own neuter prescription.

The components of 18 precede the final-member operations, whereas
patha identifies the derived final. Supply the actual stem at 1.2.47,
before contact with an external ending, following the timing in
Certified.WordIdentity. This allows an avyayībhāva to be tested here
without presupposing an overt external suP.
-/

def grant (t : Tat) (a : Article) (g : Gender) :=
  check inheritances ⟨t.kind,a.num,.neuter⟩ &&
  check (tatActions a) ⟨{t with kind := .tat .ordinary},g⟩

theorem grant_iff (t : Tat) (a : Article) (g : Gender) :
    grant t a g = true ↔ regular t.kind ∧ Condition a t ∧
      (g = .neuter ∨ (a = .option ∧ g = .fem)) := by
  rw [grant,Bool.and_eq_true,exactScope.iff_spec]
  have h : 20 ≤ a.num ∧ a.num < 26 := by cases a <;> decide
  simp only [inheritance,h.1,h.2,and_true]
  have k : regular (.tat .ordinary) := (scope_iff _).mp rfl
  cases a
  · rw [exactKantha.iff_spec]
    simp [tatSpec,k,Condition]
  · rw [exactOrigin.iff_spec]
    simp [tatSpec,k,Condition]
  · rw [exactShadow.iff_spec]
    simp [tatSpec,k,Condition]
  · rw [exactPatron.iff_spec]
    simp [tatSpec,k,Condition]
  · rw [exactAssembly.iff_spec]
    simp [tatSpec,k,Condition]
  · rw [exactFive.iff_spec]
    simp [tatSpec,k,Condition]

structure Headed where
  tat : Tat
  firstGender : Gender := .masc
  members : Option (Initial × Terminal) := none
  adverbial : Bool := false
  patha : Bool := false

def useOf (x : Headed) : Use := ⟨x.tat.kind,x.members,x.adverbial⟩

def roadSite (x : Headed) : Pair :=
  ⟨match x.tat.kind with | .tat _ => .tat | _ => .other,
   .ordinary,if x.tat.kind = .tat .nan then .negation else .other,
   if x.patha then .patha else .plain .masc⟩

def special (x : Headed) :=
  check neutral ⟨useOf x,.neuter⟩ ||
  check (pairActions .road) ⟨roadSite x,.neut⟩ ||
  [Article.kantha,.inception,.shadow,.patron,.gathering].any fun a => grant x.tat a .neuter

def Forced (x : Headed) :=
  (x.tat.kind = .avyayibhava ∨ x.adverbial = true ∨
    (∃ y ∈ [Initial.punya,.sudina], x.members = some (y,.ahan)) ∨
    (∃ y ∈ [Initial.numeral,.indeclinable], x.members = some (y,.pathin))) ∨
  (x.tat.kind = .tat .nan ∧ x.patha = true) ∨
  (regular x.tat.kind ∧
    (Condition .kantha x.tat ∨ Condition .inception x.tat ∨ Condition .shadow x.tat ∨
     Condition .patron x.tat ∨ Condition .gathering x.tat))

theorem special_iff (x : Headed) : special x = true ↔ Forced x := by
  have road : check (pairActions .road) ⟨roadSite x,.neut⟩ = true ↔
      x.tat.kind = .tat .nan ∧ x.patha = true := by
    rw [exactApatha.iff_spec]
    cases e : x.tat.kind with
    | tat t => cases t <;> simp [pairSpec,roadSite,e]
    | _ => simp [pairSpec,roadSite,e]
  simp only [special,Bool.or_eq_true,road,exactIndeclinable.iff_spec,neutralSpec,
    useOf,List.any_cons,List.any_nil,grant_iff]
  simp [Forced,and_or_left,or_assoc]

def copies (x : Headed) : LexicalNumber.Agreement :=
  ⟨match x.tat.kind with | .tat _ => .tat | _ => .other,
    .other,false,[x.firstGender,x.tat.last.lexicalGender]⟩

theorem copies_iff (x : Headed) (g : Gender) :
    check LexicalNumber.copyLast ⟨copies x,g⟩ = true ↔
      (∃ k, x.tat.kind = .tat k) ∧ g = x.tat.last.lexicalGender := by
  rw [LexicalNumber.exactFinal.iff_spec]
  have last (a b : Gender) : (∃ y ys, [a,b] = (y :: ys) ++ [g]) ↔ g = b := by
    constructor
    · rintro ⟨y,ys,h⟩
      have e : [a,b].getLast? = some g := List.getLast?_eq_some_iff.mpr ⟨y :: ys,h⟩
      exact (Option.some.inj e).symm
    · rintro rfl
      exact ⟨a,[],rfl⟩
  simp only [LexicalNumber.Copies,copies,last]
  cases x.tat.kind <;> simp

def permission (x : Headed) (g : Gender) :=
  if special x then g == .neuter
  else if grant x.tat .option .neuter then grant x.tat .option g
  else check LexicalNumber.copyLast ⟨copies x,g⟩

def Five (x : Headed) := regular x.tat.kind ∧ Condition .option x.tat

def HeadGender (x : Headed) (g : Gender) :=
  (Forced x ∧ g = .neuter) ∨
  (¬Forced x ∧ ((Five x ∧ (g = .neuter ∨ g = .fem)) ∨
    (¬Five x ∧ (∃ k, x.tat.kind = .tat k) ∧ g = x.tat.last.lexicalGender)))

theorem permission_iff (x : Headed) (g : Gender) :
    permission x g = true ↔ HeadGender x g := by
  have d : grant x.tat .option .neuter = true ↔ Five x := by simp [grant_iff,Five]
  have a : grant x.tat .option g = true ↔ Five x ∧ (g = .neuter ∨ g = .fem) := by
    simp [grant_iff,Five,and_assoc]
  cases s : special x <;> cases t : grant x.tat .option .neuter <;>
    simp [HeadGender,permission,← special_iff,a,← d,s,t,copies_iff]

open WordIdentity (Segment)

def wordGender : Gender → WordIdentity.Gender
  | .neuter => .neuter
  | .masc => .masc
  | .fem => .fem

def shortening (front : List Segment) (last : Segment) (g : Gender) (sym : Sound) :=
  WordIdentity.shortenWhen (·.gender == .neuter)
    ⟨{stage := .stem,gender := wordGender g,front,last},.short (front ++ [⟨sym,2⟩])⟩

def shortOptions (front : List Segment) (last : Segment) (g : Gender) :=
  [Sound.a,.i,.u,.«ṛ»,.«ḷ»].filter (shortening front last g)

theorem shortOptions_iff (front : List Segment) (last : Segment) (g : Gender) (sym : Sound) :
    sym ∈ shortOptions front last g ↔ g = .neuter ∧ WordIdentity.Nearest last.sound sym := by
  have keep : WordIdentity.Nearest last.sound sym → sym ∈ [Sound.a,.i,.u,.«ṛ»,.«ḷ»] := by
    rintro (⟨h,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩)
    · exact h
    · decide
    · decide
  have gn : wordGender g = .neuter ↔ g = .neuter := by cases g <;> decide
  rw [shortOptions,List.mem_filter,shortening,WordIdentity.exactNeuter.iff_spec]
  simp [WordIdentity.neuterSpec,WordIdentity.Shortened,gn]
  exact fun _ h => by simpa using keep h

def adjusted (front : List Segment) (last : Segment) (g : Gender) :=
  let ys := shortOptions front last g
  if ys.isEmpty then [front ++ [last]] else ys.map fun sym => front ++ [⟨sym,2⟩]

def Stem (front : List Segment) (last : Segment) (g : Gender) (w : List Segment) :=
  (g = .neuter ∧ ∃ sym, WordIdentity.Nearest last.sound sym ∧ w = front ++ [⟨sym,2⟩]) ∨
  ((g ≠ .neuter ∨ ¬∃ sym, WordIdentity.Nearest last.sound sym) ∧ w = front ++ [last])

theorem adjusted_iff (front : List Segment) (last : Segment) (g : Gender)
    (w : List Segment) : w ∈ adjusted front last g ↔ Stem front last g w := by
  have none : (shortOptions front last g).isEmpty = true ↔
      (g ≠ .neuter ∨ ¬∃ sym, WordIdentity.Nearest last.sound sym) := by
    rw [List.isEmpty_iff,List.eq_nil_iff_forall_not_mem]
    by_cases h : g = .neuter <;> simp [shortOptions_iff,h]
  simp only [adjusted,Stem]
  split
  · rename_i h
    rw [List.mem_singleton]
    rcases none.mp h with a|a
    · simp [a]
    · have no (sym) : ¬WordIdentity.Nearest last.sound sym := fun b => a ⟨sym,b⟩
      simp [a,no]
  · rename_i h
    simp only [mt none.mpr h,false_and,or_false,List.mem_map,shortOptions_iff]
    constructor
    · rintro ⟨sym,⟨e,k⟩,rfl⟩
      exact ⟨e,sym,k,rfl⟩
    · rintro ⟨e,sym,k,rfl⟩
      exact ⟨sym,⟨e,k⟩,rfl⟩

def stems (x : Headed) (front : List Segment) (last : Segment) :=
  (allGenders.filter (permission x)).flatMap fun g =>
    (adjusted front last g).map fun w => (g,w)

-- connects: Panini.Certified.CompoundGender | Panini.Certified.WordIdentity | stems_iff | Inherited exceptions, the supplementary neuters and apatha compete with last-member agreement before the actual final-vowel shortening.
theorem stems_iff (x : Headed) (front : List Segment) (last : Segment)
    (g : Gender) (w : List Segment) :
    (g,w) ∈ stems x front last ↔ HeadGender x g ∧ Stem front last g w := by
  simp only [stems,List.mem_flatMap,List.mem_filter,available,true_and,permission_iff,
    List.mem_map,Prod.mk.injEq,adjusted_iff]
  constructor
  · rintro ⟨_,h,_,k,rfl,rfl⟩
    exact ⟨h,k⟩
  · rintro ⟨h,k⟩
    exact ⟨g,h,w,k,rfl,rfl⟩

/-! ## Recoverability and non-loss of alternatives -/

theorem gender_exists (x : Input) (r : Reading) : ∃ g, Agrees x r g := by
  cases r with
  | collective => exact ⟨.neuter,rfl⟩
  | coordinate =>
    by_cases h : Night x
    · exact ⟨.neuter,.inl ⟨h,rfl⟩⟩
    by_cases m : Male x
    · exact ⟨.masc,.inr ⟨h,.inl ⟨m,rfl⟩⟩⟩
    let tail := x.second.sense.gender :: (x.rest.map Member.sense).map Entry.gender
    have e : tail.getLast? = some (tail.getLast (by simp [tail])) :=
      List.getLast?_eq_getLast (by simp [tail])
    obtain ⟨ys,hy⟩ := List.getLast?_eq_some_iff.mp e
    refine ⟨tail.getLast (by simp [tail]),.inr ⟨h,.inr ⟨m,x.first.sense.gender,ys,?_⟩⟩⟩
    exact congrArg (x.first.sense.gender :: ·) hy

theorem survives_iff (x : Input) (f : Frame) (r : Reading) :
    (∃ o, (r,o) ∈ run x f) ↔ Qualified x r := by
  constructor
  · rintro ⟨o,m⟩
    exact ((endings_iff ..).mp m).1
  · intro q
    obtain ⟨g,h⟩ := gender_exists x r
    exact ⟨emit f (column x r) g,(endings_iff ..).mpr ⟨q,h,rfl,rfl,edit_eq ..⟩⟩

/-- Even if the lexical final is itself neuter, the same indexed
result cannot realize both readings of one coordination. -/
theorem recover (x : Input) (f : Frame) (r t : Reading) (o : Output)
    (a : (r,o) ∈ run x f) (b : (t,o) ∈ run x f) : r = t := by
  have e := ((endings_iff ..).mp a).2.2.1.trans ((endings_iff ..).mp b).2.2.1.symm
  cases r <;> cases t <;> cases n : x.number <;> simp [column,n] at e ⊢

theorem both_iff (x : Input) (f : Frame) :
    ((∃ o, (.collective,o) ∈ run x f) ∧ (∃ o, (.coordinate,o) ∈ run x f)) ↔
      UnitAllowed x ∧ (¬ ∃ n, x.measure = .exactAmount n) ∧
        (Separate x ∨ ∃ n, x.measure = .near n) := by
  rw [survives_iff,survives_iff]
  by_cases h : UnitAllowed x <;> simp [Qualified,h]
  intro e
  simp [e]

/-! ## Tests from the local readings

The quantity variations are tests of the mechanism with the member
analyses held fixed. The outputs are technical edits, before it loss
and further adjustments to the stem.
-/

def horse : Input :=
  {first := {word := {key := .ashva,domain := .living,family := .livestock,animal := .horse}},
   second := {word := {key := .vadava,domain := .living,family := .livestock,animal := .mare},
              sense := {gender := .fem}},
   stem := "aśvavaḍava",number := .dual,final := .vadava}

def animals : Input :=
  {horse with
   second := {word := {key := .other "mahiṣa",domain := .living,
                       family := .livestock}},number := .plural,stem := "aśvamahiṣa",
   final := .plain .masc,relation := .hostility,permanent := true}

def milk : Input :=
  {first := {word := {key := .other "dadhi",family := .condiment},sense := {gender := .neuter}},
   second := {word := {key := .other "payas",family := .condiment},sense := {gender := .neuter}},
   stem := "dadhipayas",number := .dual,final := .plain .neut}

def nights : Input :=
  {first := {word := {key := .other "ahan",use := .other},sense := {gender := .neuter}},
   second := {word := {key := .other "rātri",use := .other},sense := {gender := .fem}},
   stem := "ahorātra",number := .dual,final := .ratra}

theorem named_and_hostile :
    run horse ⟨horse.stem,.nom⟩ =
      [(.collective,⟨.sg,.neuter,.su,some (.replace "am")⟩),
       (.coordinate,⟨.du,.masc,.au,none⟩)] ∧
    run animals ⟨animals.stem,.nom⟩ =
      [(.collective,⟨.sg,.neuter,.su,some (.replace "am")⟩)] ∧
    run {animals with measure := .near 10} ⟨animals.stem,.nom⟩ =
      [(.collective,⟨.sg,.neuter,.su,some (.replace "am")⟩),
       (.coordinate,⟨.pl,.masc,.jas,none⟩)] ∧
    run {animals with measure := .exactAmount 10} ⟨animals.stem,.nom⟩ =
      [(.coordinate,⟨.pl,.masc,.jas,none⟩)] := by decide +kernel

theorem listed_dual :
    run milk ⟨milk.stem,.acc⟩ =
      [(.coordinate,⟨.du,.neuter,.auT,some (.replace "śī")⟩)] ∧
    run {milk with number := .plural} ⟨milk.stem,.acc⟩ =
      [(.collective,⟨.sg,.neuter,.am,some .luk⟩),
       (.coordinate,⟨.pl,.neuter,.shas,some (.replace "śi")⟩)] ∧
    run {milk with kind := .bahuvrihi} ⟨milk.stem,.nom⟩ = [] := by decide +kernel

theorem registers :
    run nights ⟨nights.stem,.nom⟩ = [(.coordinate,⟨.du,.masc,.au,none⟩)] ∧
    run {nights with register := .vedic} ⟨nights.stem,.nom⟩ =
      [(.coordinate,⟨.du,.neuter,.au,some (.replace "śī")⟩)] ∧
    run {nights with register := .vedic} ⟨nights.stem,.gen⟩ =
      [(.coordinate,⟨.du,.neuter,.os,none⟩)] := by decide +kernel

def carpenters : Collections :=
  {instances := [[1,2,3,4,5],[6,7,8,9,10]],tail := .an,final := .plain .masc}

theorem groups :
    collect carpenters ⟨"pañcatakṣa",.nom⟩ =
      [(true,⟨.du,.neuter,.au,some (.replace "śī")⟩),(true,⟨.du,.fem,.au,none⟩)] ∧
    collect {carpenters with instances := []} ⟨"pañcatakṣa",.nom⟩ = [] ∧
    collect {carpenters with sense := .derivative} ⟨"pañcatakṣa",.nom⟩ = [] ∧
    collect {instances := [[1,2]],tail := .shortA,final := .ratra} ⟨"dvirātra",.nom⟩ =
      [(false,⟨.sg,.masc,.su,none⟩)] := by decide +kernel

def shade : Headed := {tat := {kind := .tat .ordinary,last := .chaya}}
def hall : Headed := {tat := {kind := .tat .ordinary,last := .sabha,first := .ruler "rājan"}}

theorem shadows (front : List Segment) :
    stems shade front ⟨.a,4⟩ =
      [(.neuter,front ++ [⟨.a,2⟩]),(.fem,front ++ [⟨.a,4⟩])] ∧
    stems {shade with tat.abundant := true} front ⟨.a,4⟩ =
      [(.neuter,front ++ [⟨.a,2⟩])] ∧
    stems {shade with tat.kind := .tat .karmadharaya} front ⟨.a,4⟩ =
      [(.fem,front ++ [⟨.a,4⟩])] := by
  have choices : (allGenders.filter (permission shade)) = [.neuter,.fem] ∧
      (allGenders.filter (permission {shade with tat.abundant := true})) = [.neuter] ∧
      (allGenders.filter (permission {shade with tat.kind := .tat .karmadharaya})) = [.fem] :=
    by decide +kernel
  have n : shortOptions front ⟨.a,4⟩ .neuter = [.a] := by
    have criterion (sym : Sound) : shortening front ⟨.a,4⟩ .neuter sym = true ↔ sym = .a := by
      rw [shortening,WordIdentity.exactNeuter.iff_spec]
      simp [WordIdentity.neuterSpec,wordGender,WordIdentity.Shortened,WordIdentity.Nearest]
    have test (sym : Sound) : shortening front ⟨.a,4⟩ .neuter sym = decide (sym = .a) := by
      rw [Bool.eq_iff_iff,criterion,decide_eq_true_eq]
    simp [shortOptions,List.filter,test]
  have m : shortOptions front ⟨.a,4⟩ .fem = [] := by
    simp [List.eq_nil_iff_forall_not_mem,shortOptions_iff]
  simp [stems,choices.1,choices.2.1,choices.2.2,adjusted,n,m]

theorem scope_controls :
    stems hall [] ⟨.a,4⟩ = [(.fem,[⟨.a,4⟩])] ∧
    stems {hall with tat.gathering := true} [] ⟨.a,4⟩ = [(.neuter,[⟨.a,2⟩])] ∧
    stems {hall with tat.first := .spirit,tat.gathering := true} [] ⟨.a,4⟩ =
      [(.neuter,[⟨.a,2⟩])] ∧
    stems {tat := {kind := .tat .nan,last := .other .masc},patha := true} [] ⟨.a,2⟩ =
      [(.neuter,[⟨.a,2⟩])] ∧
    stems {tat := {kind := .bahuvrihi,last := .other .masc},patha := true} [] ⟨.a,2⟩ = [] ∧
    stems {tat := {kind := .avyayibhava,last := .other .fem}} [] ⟨.i,4⟩ =
      [(.neuter,[⟨.i,2⟩])] := by decide +kernel

end Panini.Whole.CollectiveNumber
