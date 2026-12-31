import Panini.Certified.ActionNouns
import Panini.Certified.KrtFormation
import Panini.Derivation.Markers
import Panini.Derivation.YatSelection
import Panini.Derivation.Feminine
import Panini.Whole.Attachment
import Panini.Whole.StriyaGround

/-!
# When the time has come for upa-sṛ

YatSelection.first_conception starts with a reading and a readiness bit
and ends at the feminine stem. ActionAlternatives.first_iff starts with
a previous count and an aim. Here one group of individually identified
objects supplies both the semantic tests and the later nominal number.
The first-conception sense is shared with the action noun in 3.3.71.
Readiness is a further restriction of the adjective. The action noun
is a parallel witness to the meaning, never a morphological constituent.

Kāśikā 3.1.104 specifies first conception and cites upasaryā with the
cow and mare, contrasting upasāryā of an autumn approach. Nyāsa glosses
the latter as approaching. Bālamanoramā supplies the female animal and
explicit priority over ṇyat. 3.1.124 supplies that live ṛ-final rival.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.104.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.124.htm

Use the Kāśikā interpretation of prajana also at 3.3.71, as opposed
to the broader view reported at the end of Tattvabodhinī there.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.71.htm

Assume one transitive construction, agreeing feminine reference,
resolved objects, a complete dated history, and no previously failed
attempts in this sample. Dates are ordered observation points. The
opening instant is supplied per animal and counts from that instant.
Only conceptions strictly before the observation count as previous.
We infer no biological times. A town in the autumn approach example
stands for an ordinary feminine destination. No fallback is asserted
for late or premature breeding, mixed interpretations or other uses.
Only the ya comparison, ordinary direct cases at pause and distributive
count are included. The nonsingular and accusative forms are predictions.
No accent, address or external junction.

The grade, short-a feminine and common direct dual follow
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.18.htm
-/

namespace Panini.Whole.KillingYat
open Batch Certified Derivation Integration
open B160 (Direct)
open B063 (Count)

inductive Kind where
  | cow | mare | town
  deriving DecidableEq

inductive Aim where
  | conception | autumnVisit
  deriving DecidableEq

structure Input where
  targets : List Nat
  kind : Nat → Kind
  aim : Aim
  day : Nat
  opens : List (Nat × Nat) := []
  conceptions : List (Nat × Nat) := []
  preverbs : List String := ["upa"]
  role : KrtFormation.Role := .object

def Animals (x : Input) :=
  ∀ i ∈ x.targets, x.kind i = .cow ∨ x.kind i = .mare

def Timely (x : Input) :=
  ∀ i ∈ x.targets, ∃ e ∈ x.opens, e.1 = i ∧ e.2 ≤ x.day

def First (x : Input) :=
  ∀ e ∈ x.conceptions, e.1 ∈ x.targets → x.day ≤ e.2

def Ready (x : Input) :=
  Animals x ∧ Timely x ∧ First x ∧ x.aim = .conception

def Journey (x : Input) :=
  x.aim = .autumnVisit ∧ ∀ i ∈ x.targets, x.kind i = .town

def animals (x : Input) :=
  x.targets.all fun i => x.kind i == .cow || x.kind i == .mare

def timely (x : Input) :=
  x.targets.all fun i => x.opens.any fun e => e.1 == i && decide (e.2 ≤ x.day)

def first (x : Input) :=
  !x.conceptions.any fun e => x.targets.contains e.1 && decide (e.2 < x.day)

def journey (x : Input) :=
  x.aim == .autumnVisit && x.targets.all fun i => x.kind i == .town

theorem animals_iff (x : Input) : animals x ↔ Animals x := by
  simp [animals,Animals]

theorem timely_iff (x : Input) : timely x ↔ Timely x := by
  simp [timely,Timely,List.any_eq_true]

theorem first_iff (x : Input) : first x ↔ First x := by
  simp [first,First,← Bool.not_eq_true,List.any_eq_true]

theorem journey_iff (x : Input) : journey x ↔ Journey x := by
  simp [journey,Journey]

/-! Resolve the proposed process and object separately on the same
semantic record. In both queries the construction being compared is upa-sṛ.
The outer admission test checks the actual prefix list. -/

def process (x : Input) : ActionNouns.Input :=
  {key := "sṛ", sounds := "sṛ", preverbs := [.upa],
   facts := (if first x then [.first] else []) ++
     (if x.aim == .conception then [.conception] else [])}

def event (x : Input) :=
  ActionNouns.select ActionNouns.conceptionTest [.ap]
    ⟨process x,[.upa],"sṛ",.ap⟩

theorem event_iff (x : Input) :
    event x ↔ First x ∧ x.aim = .conception := by
  rw [event,ActionNouns.exactConception.iff_spec,← first_iff]
  cases a : x.aim <;> cases b : first x <;>
    simp [process,ActionNouns.ConceptionReading,ActionNouns.Ordinary,
      ActionNouns.Gives,ActionNouns.Result,a,b]

def root (x : Input) : KrtFormation.Input :=
  {key := "sṛ", sounds := [.c "s",.rv], preverbs := x.preverbs,
   gender := .f, meaning := if animals x then .animal else .unspecified,
   features := (if timely x then [.ripe] else []) ++
     (if first x && x.aim == .conception then [.firstConception] else [])}

inductive Route where
  | yat | nyat
  deriving DecidableEq

def suffix : Route → B037.Affix
  | .yat => .yat
  | .nyat => .nyat

def citation (r : Route) := Markers.spell (Krtya.taught (suffix r))

def marked (x : Input) (r : Route) :=
  KrtFormation.assemble (root x) x.role (citation r)

def special (x : Input) :=
  KrtFormation.run KrtFormation.firstMating ⟨root x,marked x .yat⟩

def ordinary (x : Input) :=
  KrtFormation.run KrtFormation.basicNyat ⟨root x,marked x .nyat⟩

theorem ordinary_iff (x : Input) : ordinary x ↔ x.role = .object := by
  rw [ordinary,KrtFormation.exactBasicNyat.iff_spec,← KrtFormation.regular_iff]
  refine ⟨fun h => congrArg KrtFormation.Output.role h.2,
    fun h => ⟨.inl ⟨[.c "s"],rfl⟩,?_⟩⟩
  change marked x .nyat = _
  unfold marked
  rw [h]
  rfl

theorem special_iff (x : Input) :
    special x ↔ x.preverbs = ["upa"] ∧ x.role = .object ∧ Ready x := by
  rw [special,KrtFormation.exactMating.iff_spec,KrtFormation.FirstMating,
    ← KrtFormation.parses_iff]
  have chain : marked x .yat = KrtFormation.assemble (root x) .object "yat" ↔
      x.role = .object := by
    refine ⟨fun h => congrArg KrtFormation.Output.role h,fun h => ?_⟩
    unfold marked
    rw [h]
    rfl
  have animal : (root x).meaning = .animal ↔ Animals x := by
    simp [root,animals_iff]
  have ripe : .ripe ∈ (root x).features ↔ Timely x := by
    rw [← timely_iff]
    cases h : first x <;> cases g : timely x <;> cases a : x.aim <;>
      simp [root,h,g,a]
  have initial : .firstConception ∈ (root x).features ↔ First x ∧ x.aim = .conception := by
    rw [← first_iff]
    cases h : first x <;> cases g : timely x <;> cases a : x.aim <;>
      simp [root,h,g,a]
  change "sṛ" = "sṛ" ∧ x.preverbs = ["upa"] ∧ KrtFormation.Gender.f = .f ∧
    (root x).meaning = .animal ∧ .ripe ∈ (root x).features ∧
    .firstConception ∈ (root x).features ∧
    marked x .yat = KrtFormation.assemble (root x) .object "yat" ↔ _
  rw [animal,ripe,initial,chain]
  simp [Ready,and_assoc,and_left_comm,and_comm]

-- connects: Panini.Certified.ActionNouns | Panini.Certified.KrtFormation | restriction | At the same female objects of upa-sṛ, the first-conception event licenses the specific adjective precisely when each time has arrived.
theorem restriction (x : Input) (p : x.preverbs = ["upa"]) (r : x.role = .object)
    (a : Animals x) : special x ↔ Timely x ∧ event x := by
  simp only [special_iff,event_iff,Ready,p,r,a,true_and]

def Common (x : Input) :=
  x.targets.Nodup ∧ 0 < x.targets.length ∧ x.preverbs = ["upa"] ∧ x.role = .object

def Domain (x : Input) := Common x ∧ (Ready x ∨ Journey x)

/-- A complete comparison requires an independently witnessed meaning
and a productive ṛ-final proposal. No measured history is turned into
an autumn journey simply because an animal missed the time condition. -/
def compareHere (x : Input) :=
  decide x.targets.Nodup && decide (0 < x.targets.length) && x.preverbs == ["upa"] &&
    ordinary x && ((animals x && timely x && event x) || journey x)

theorem compare_iff (x : Input) : compareHere x ↔ Domain x := by
  simp only [compareHere,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    ordinary_iff,animals_iff,timely_iff,event_iff,journey_iff,Domain,Common,Ready,and_assoc]

def pick (x : Input) : Option Route :=
  if compareHere x then some (if special x then .yat else .nyat) else none

def Reading (x : Input) : Route → Prop
  | .yat => Ready x
  | .nyat => Journey x

theorem pick_iff (x : Input) (r : Route) :
    pick x = some r ↔ Common x ∧ Reading x r := by
  have disjoint (h : Ready x) (j : Journey x) : False := by
    have bad := h.2.2.2.symm.trans j.1
    contradiction
  by_cases h : Common x
  · by_cases a : Ready x
    · have j : ¬Journey x := disjoint a
      cases r <;> simp [pick,compare_iff,special_iff,Domain,h,h.2.2.1,h.2.2.2,
        a,Reading,j]
    · cases r <;> by_cases j : Journey x <;>
        simp [pick,compare_iff,special_iff,Domain,h,a,Reading,j]
  · simp [pick,compare_iff,Domain,h]

theorem priority (x : Input) (h : Common x) (a : Ready x) :
    ordinary x = true ∧ special x = true ∧ pick x = some .yat ∧ pick x ≠ some .nyat := by
  have win := (pick_iff x .yat).mpr ⟨h,a⟩
  exact ⟨(ordinary_iff x).mpr h.2.2.2,
    (special_iff x).mpr ⟨h.2.2.1,h.2.2.2,a⟩,win,by simp [win]⟩

abbrev Link := Route × Nat

def Issued (x : Input) (y : KrtFormation.Output) (m : Link) :=
  Common x ∧ Reading x m.1 ∧ m.2 = x.targets.length ∧ y = marked x m.1

def primary : Pass Input KrtFormation.Output Link where
  accepts := Domain
  allows := Issued
  run x := (pick x).toList.map fun r => (marked x r,r,x.targets.length)
  checked := by
    rintro x y ⟨r,k⟩
    simp only [List.mem_map,Option.mem_toList,Option.mem_def,Prod.mk.injEq,pick_iff,Issued]
    constructor
    · rintro ⟨_,⟨a,b⟩,rfl,rfl,rfl⟩
      exact ⟨a,b,rfl,rfl⟩
    · rintro ⟨a,b,rfl,rfl⟩
      exact ⟨_,⟨a,b⟩,rfl,rfl,rfl⟩
  progress := by
    intro x
    constructor
    · rintro ⟨h,a|j⟩
      · exact ⟨_,(.yat,_),h,a,rfl,rfl⟩
      · exact ⟨_,(.nyat,_),h,j,rfl,rfl⟩
    · rintro ⟨_,⟨r,_⟩,h,b,_⟩
      exact ⟨h,by cases r with
        | yat => exact .inl b
        | nyat => exact .inr b⟩

/-! Reuse the actual marked grade computation, before adding ṭāp.
The preverb lies outside the grade site. -/

def derived (r : Route) : Feminines.Stem :=
  {word := YatSelection.iast ("upa" ++ YatSelection.spell "sf" (suffix r)),
   suffixName := citation r}

def body (r : Route) := String.mk (derived r).word.toList.dropLast

def inner : Route → String
  | .yat => "upasary"
  | .nyat => "upasāry"

-- connects: Panini.Derivation.YatSelection | Panini.Derivation.Krtya | stem_eq | The marked ya suffix retained from competition supplies the grade of final ṛ before the common audible ya.
theorem stem_eq (r : Route) : (derived r).word = inner r ++ "a" := by
  have grade : YatSelection.grade "sf".toList (suffix r) =
      (match r with | .yat => ['s','a','r'] | .nyat => ['s','A','r']) := by
    rw [YatSelection.grade]
    cases r with
    | yat =>
      rw [if_neg (mt (YatSelection.ya_class (suffix .yat)).2.2.2.mp (by decide))]
      exact B175.regularFinal ['s'] 'f' .simple (YatSelection.after .yat)
        (by decide) (by decide)
    | nyat =>
      rw [if_pos ((YatSelection.ya_class (suffix .nyat)).2.2.2.mpr rfl)]
      exact Krtya.grade_eq ['s'] .nyat
  change YatSelection.iast ("upa" ++ YatSelection.spell "sf" (suffix r)) = _
  rw [YatSelection.spell,grade]
  cases r <;> rfl

theorem tap (r : Route) : Striya.introduce (derived r) .aOrList = true := by
  rw [Striya.introduction]
  refine ⟨⟨rfl,rfl⟩,.inr ⟨(inner r).toList,?_⟩⟩
  rw [stem_eq]
  rfl

def directNumber : Count → B160.Count
  | .sg => .sg
  | .du => .du
  | .pl => .pl

def spelling (r : Route) (d : Direct) (n : Count) :=
  inner r ++ Feminine.tail .tap d (directNumber n)

def finish (d : Direct) (m : Link) : List (Count × String) :=
  (NumberCase.number? m.2).toList.flatMap fun n =>
    if Nominal.acceptsNumber (Feminine.row d) m.2 n &&
       Striya.introduce (derived m.1) .aOrList then
      (Feminine.inflect (body m.1) .tap d (directNumber n)).map (n,·)
    else []

-- connects: Panini.Whole.Attachment | Panini.Derivation.Feminine | finish_eq | The cardinality of the actual target list chooses a unique direct column including the āp substitution in both duals.
theorem finish_eq (d : Direct) (m : Link) :
    finish d m = (NumberCase.number? m.2).toList.map fun n => (n,spelling m.1 d n) := by
  have front : body m.1 = inner m.1 := by
    rw [body,stem_eq]
    cases m.1 <;> rfl
  unfold finish
  cases h : NumberCase.number? m.2 with
  | none => rfl
  | some n =>
    have cell := (Nominal.number_iff (Feminine.row d) m.2 n).mpr
      ((Nominal.column _ _).mp h)
    simp [cell,tap,front,Feminine.inflect_eq,spelling]

def inflection (d : Direct) : Pass Link Count String where
  accepts m := 0 < m.2
  allows m n w := Nominal.Numbered m.2 n ∧ w = spelling m.1 d n
  run := finish d
  checked := by
    intro m n w
    rw [finish_eq]
    simp only [List.mem_map,Prod.mk.injEq,Option.mem_toList,Option.mem_def,Nominal.column]
    exact ⟨by rintro ⟨_,h,rfl,rfl⟩; exact ⟨h,rfl⟩,
      fun ⟨h,e⟩ => ⟨n,h,rfl,e.symm⟩⟩
  progress := by
    intro m
    constructor
    · intro positive
      cases h : NumberCase.number? m.2 with
      | none => exact False.elim ((Nat.ne_of_gt positive) ((NumberCase.count_iff _).1.mp h))
      | some n => exact ⟨n,_,(Nominal.column _ _).mp h,rfl⟩
    · rintro ⟨n,_,h,_⟩
      cases n <;> simp only [Nominal.Numbered] at h <;> omega

theorem safe (d : Direct) : primary.Feeds (inflection d) := by
  intro x y m h
  change Issued x y m at h
  change 0 < m.2
  rw [h.2.2.1]
  exact h.1.2.1

def grammar (d : Direct) := primary.chain (inflection d) (safe d)

theorem continues (d : Direct) {x : Input} {y : KrtFormation.Output} {m : Link}
    (h : (y,m) ∈ primary.run x) : ∃ n w, ((y,m,n),w) ∈ (grammar d).run x :=
  primary.continues (inflection d) (safe d) h

def Form (x : Input) (d : Direct) (w : String) :=
  Common x ∧ ∃ n, Nominal.Numbered x.targets.length n ∧
    ((Ready x ∧ w = "upasary" ++ Feminine.tail .tap d (directNumber n)) ∨
     (Journey x ∧ w = "upasāry" ++ Feminine.tail .tap d (directNumber n)))

-- connects: Panini.Certified.KrtFormation | Panini.Whole.StriyaGround | complete | The competing object suffixes supply distinct grades at the actual feminine attachment site for every admitted group.
-- connects: Panini.Certified.ActionNouns | Panini.Derivation.Feminine | complete | The targets of the first-conception event must all have reached their time, and their number survives to both direct rows.
theorem complete (x : Input) (d : Direct) (w : String) :
    w ∈ (grammar d).outputs x ↔ Form x d w := by
  rw [Pass.realizes]
  change (∃ t : KrtFormation.Output × Link × Count, Issued x t.1 t.2.1 ∧
    Nominal.Numbered t.2.1.2 t.2.2 ∧ w = spelling t.2.1.1 d t.2.2) ↔ _
  constructor
  · rintro ⟨⟨y,⟨r,k⟩,n⟩,⟨a,b,e,_⟩,h,p⟩
    change k = x.targets.length at e
    subst k
    refine ⟨a,n,h,?_⟩
    cases r with
    | yat => exact .inl ⟨b,p⟩
    | nyat => exact .inr ⟨b,p⟩
  · rintro ⟨h,n,q,⟨a,p⟩|⟨j,p⟩⟩
    · exact ⟨(marked x .yat,(.yat,x.targets.length),n),⟨h,a,rfl,rfl⟩,q,p⟩
    · exact ⟨(marked x .nyat,(.nyat,x.targets.length),n),⟨h,j,rfl,rfl⟩,q,p⟩

theorem progress (x : Input) (d : Direct) : Domain x ↔ ∃ w, w ∈ (grammar d).outputs x := by
  simp only [Pass.realizes]
  exact ((grammar d).progress x).trans exists_comm

/-- Every scan traverses a finite supplied list. The two passes each
produce at most one branch. No failed candidate is retried. -/
theorem bound (x : Input) (d : Direct) : ((grammar d).run x).length ≤ 1 := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs,grammar,Pass.outputs_chain]
  change ((((pick x).toList.map (fun r => (marked x r,r,x.targets.length))).map
    Prod.snd).flatMap (fun m => (finish d m).map Prod.snd)).length ≤ 1
  cases pick x with
  | none => exact Nat.zero_le _
  | some r =>
    simp only [Option.toList_some,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,finish_eq,List.length_map]
    cases NumberCase.number? x.targets.length <;> simp

/-- Even where direct case is lost, neither the primary grade nor
the number is lost. -/
theorem readback (r s : Route) (d e : Direct) (n k : Count) :
    spelling r d n = spelling s e k ↔ r = s ∧ n = k ∧ (d = e ∨ n ≠ .sg) := by
  by_cases h : r = s
  · subst s
    rw [spelling,spelling,Feminine.cells_eq_iff]
    cases n <;> cases k <;> simp [directNumber]
  · have letter (a : Route) (b : Direct) (c : Count) :
        (spelling a b c).toList[4]? = some (if a = .yat then 'a' else 'ā') := by
      cases a <;> rfl
    refine iff_of_false (fun eq => ?_) (fun p => h p.1)
    have z := congrArg (fun w : String => w.toList[4]?) eq
    dsimp only at z
    rw [letter,letter] at z
    cases r <;> cases s <;> simp_all

def cow : Input :=
  {targets := [7],kind := fun _ => .cow,aim := .conception,day := 10,
   opens := [(7,10)],conceptions := [(5,3)]}

def pair : Input :=
  {cow with targets := [7,9],kind := fun i => if i = 7 then .cow else .mare,
            opens := [(7,10),(9,8)]}

def city : Input :=
  {targets := [5],kind := fun _ => .town,aim := .autumnVisit,day := 10}

theorem examples :
    (grammar .nom).outputs cow = ["upasaryā"] ∧
    (grammar .nom).outputs {cow with kind := fun _ => .mare} = ["upasaryā"] ∧
    (grammar .nom).outputs city = ["upasāryā"] ∧
    (grammar .acc).outputs city = ["upasāryām"] ∧
    (grammar .nom).outputs pair = ["upasarye"] ∧
    (grammar .acc).outputs pair = ["upasarye"] ∧
    (grammar .acc).outputs {pair with targets := [7,9,3],opens := (3,1)::pair.opens} =
      ["upasaryāḥ"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    event {cow with day := 9} = true ∧ special {cow with day := 9} = false ∧
    (grammar .nom).outputs {cow with day := 9} = [] ∧
    (grammar .nom).outputs {pair with conceptions := [(9,6)]} = [] ∧
    (grammar .nom).outputs {pair with opens := [(7,1),(8,1)]} = [] ∧
    (grammar .nom).outputs {pair with targets := [7,7]} = [] ∧
    (grammar .nom).outputs {cow with targets := []} = [] ∧
    (grammar .nom).outputs {cow with preverbs := ["pra"]} = [] ∧
    (grammar .nom).outputs {city with role := .agent} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.KillingYat
