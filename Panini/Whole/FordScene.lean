import Panini.Whole.NamePool
import Panini.Whole.ToolRivals
import Panini.Whole.SightCriterion

/-!
# Does an extra analysis survive into the whole clause?

Take an arbitrary list of competing instrument and location analyses for
the first nominal. Its role in naming the instrument or place is different
from its role in the event expressed by the finite verb. The second
participant, the time and the predicate stay fixed. The two participants
may swap agent and object. Both orders keep the noun positions fixed.

As in Sight, consider triples at pause. This is a test of structural
ambiguity. Animacy and plausibility of the two assignments, discourse,
accent and external contact are outside this test. The derivative
choices are those of ToolRivals and FordWord, including their lexical
assumptions. Use the transitive setting of ToolNames. The crossing
contrast holds at either transitivity as proved in FordWord.
-/

namespace Panini.Whole.FordScene
open Certified Batch Grammar
open Sight (Sentence Scene Side)
open ToolRivals (Input)

def member (x : Input) : NamePool.Analysis := ⟨x.tool.f,true⟩

def stems (b : Bool) (xs : List Input) :=
  NamePool.candidates b (xs.flatMap ToolRivals.stems) (xs.map member)

def Licenses (b : Bool) (x : Input) (s : String) :=
  ToolRivals.Licensed x s ∨
    (FordWord.Allowed b x.tool.f ∧ s = FordWord.base x.tool.f ++ "a")

-- connects: Panini.Whole.ToolRivals | Panini.Whole.FordWord | selection | All sources of a candidate stem share one lexical frame before case selection.
theorem selection (b : Bool) (xs : List Input) (s : String) :
    s ∈ stems b xs ↔ ∃ x ∈ xs, Licenses b x s := by
  simp only [stems,NamePool.candidates,List.mem_append,List.mem_flatMap,
    ToolRivals.stems_iff,List.mem_map,FordWord.stems_iff]
  constructor
  · rintro (⟨x,h,r⟩|⟨_,⟨x,h,rfl⟩,u⟩)
    · exact ⟨x,h,.inl r⟩
    · exact ⟨x,h,.inr u⟩
  · rintro ⟨x,h,r|u⟩
    · exact .inl ⟨x,h,r⟩
    · exact .inr ⟨_,⟨x,h,rfl⟩,u⟩

theorem ready {b xs s} (h : s ∈ stems b xs) : ∃ p, Nominal.BaseOf s p := by
  obtain ⟨x,_,t|⟨a,rfl⟩⟩ := (selection ..).mp h
  · exact (ToolRivals.valid t).1
  · exact ⟨_,(FordWord.grade a).2.2⟩

def Visible (xs : List Input) :=
  (∃ x ∈ xs, ReadingContrast.RiverException x.tool.f) ∧
    ¬∃ x ∈ xs, NamePool.Name (member x)

theorem missing (xs : List Input) (s : String) :
    (s ∈ stems true xs ∧ s ∉ stems false xs) ↔ Visible xs ∧ s = "avatāra" := by
  have hidden : NamePool.Hidden (xs.flatMap ToolRivals.stems) (xs.map member) ↔
      ∃ x ∈ xs, NamePool.Name (member x) := by
    have none : "avatāra" ∉ xs.flatMap ToolRivals.stems := by
      intro h
      obtain ⟨x,_,q⟩ := List.mem_flatMap.mp h
      exact (ToolRivals.valid ((ToolRivals.stems_iff ..).mp q)).2 rfl
    simp only [NamePool.Hidden,none,false_or,List.mem_map]
    exact ⟨fun ⟨_,⟨x,h,rfl⟩,n⟩ => ⟨x,h,n⟩,fun ⟨x,h,n⟩ => ⟨_,⟨x,h,rfl⟩,n⟩⟩
  have cross : NamePool.Crossing (xs.map member) ↔
      ∃ x ∈ xs, ReadingContrast.RiverException x.tool.f := by
    simp only [NamePool.Crossing,List.mem_map]
    exact ⟨fun ⟨_,⟨x,h,rfl⟩,n⟩ => ⟨x,h,n⟩,fun ⟨x,h,n⟩ => ⟨_,⟨x,h,rfl⟩,n⟩⟩
  rw [stems,NamePool.extra,cross]
  constructor
  · rintro ⟨h|⟨r,rfl⟩,n⟩
    · exact False.elim (n h)
    exact ⟨⟨r,fun a => n ((NamePool.strict_iff ..).mpr (hidden.mpr a))⟩,rfl⟩
  · rintro ⟨⟨r,n⟩,rfl⟩
    exact ⟨.inr ⟨r,rfl⟩,fun h => n (hidden.mp ((NamePool.strict_iff ..).mp h))⟩

/-- The first noun entry will be supplied by the lexical derivation. -/
structure Context where
  event : Nat
  action : Sight.Event
  time : Tense.Calendar
  firstId : Nat
  count : Nat
  second : Sight.Participant

def place (x : Context) (s : String) : Scene :=
  ⟨x.event,x.action,x.time,⟨x.firstId,.ordinary s .masc,x.count⟩,x.second⟩

def Good (x : Context) :=
  x.firstId ≠ x.second.id ∧ Tense.Present x.time ∧ 0 < x.count ∧
    x.second.noun.Available ∧ 0 < x.second.count

def both (x : Context) (s : String) :=
  (Sight.run (place x s) .first) ++ (Sight.run (place x s) .second)

def run (b : Bool) (xs : List Input) (x : Context) :=
  (stems b xs).flatMap (both x)

theorem both_iff (x : Context) (s : String) (w : Sentence) :
    w ∈ both x s ↔ ∃ a, Sight.Means (place x s) a w := by
  rw [both,List.mem_append,Sight.exact,Sight.exact]
  exact ⟨fun h => h.elim (fun t => ⟨.first,t⟩) (fun t => ⟨.second,t⟩),
    by rintro ⟨a,t⟩; cases a <;> first | exact .inl t | exact .inr t⟩

theorem sound_complete (b : Bool) (xs : List Input) (x : Context) (w : Sentence) :
    w ∈ run b xs x ↔ ∃ y ∈ xs, ∃ s, Licenses b y s ∧ ∃ a, Sight.Means (place x s) a w := by
  simp only [run,List.mem_flatMap,selection,both_iff]
  exact ⟨fun ⟨s,⟨y,h,t⟩,u⟩ => ⟨y,h,s,t,u⟩, fun ⟨y,h,s,t,u⟩ => ⟨s,⟨y,h,t⟩,u⟩⟩

theorem viable (x : Context) (s : String) :
    (∃ w, w ∈ both x s) ↔ Good x ∧ ∃ p, Nominal.BaseOf s p := by
  rw [show (∃ w, w ∈ both x s) ↔ Sight.Domain (place x s) from by
    simp only [both,List.mem_append,exists_or,← Sight.progress,or_self]]
  simp only [Sight.Domain,place,Nouns.Entry.Available,Good]
  simp [and_assoc,and_left_comm,and_comm]

theorem all_continue {b xs x} (g : Good x) {s} (h : s ∈ stems b xs) :
    ∀ a, ∃ w, w ∈ Sight.run (place x s) a := by
  intro a
  exact (Sight.progress ..).mp ⟨g.1,g.2.1,⟨ready h,g.2.2.1⟩,g.2.2.2⟩

/-- Both masculine direct case rows have two IAST characters after
the base in all three number columns. The agent decision is unnecessary. -/
theorem recover {x s w} (h : w ∈ both x s) : Unknown.restore w.1 2 = s := by
  obtain ⟨a,_,_,⟨n,k,j⟩,_⟩ := (both_iff ..).mp h
  have t : w.1 ∈ NamePool.forms s .masc (Sight.role a .first) x.count := by
    rw [NamePool.forms,Nominal.words,Nominal.inverse]
    exact ⟨n,k,j⟩
  have d := NamePool.recover t
  have e : NamePool.width .masc (Sight.role a .first) n = 2 := by
    cases a <;> cases n <;> decide +kernel
  change Nominal.Numbered x.count n at k
  rw [NamePool.cut,(Nominal.column ..).mpr k,Option.getD_some,e] at d
  exact d

theorem difference (xs : List Input) (x : Context) (w : Sentence) :
    (w ∈ run true xs x ∧ w ∉ run false xs x) ↔
      Visible xs ∧ ∃ a, Sight.Means (place x "avatāra") a w := by
  rw [← both_iff]
  constructor
  · rintro ⟨p,n⟩
    obtain ⟨s,h,q⟩ := List.mem_flatMap.mp p
    obtain ⟨v,rfl⟩ := (missing ..).mp ⟨h,fun r => n (List.mem_flatMap.mpr ⟨s,r,q⟩)⟩
    exact ⟨v,q⟩
  · rintro ⟨v,q⟩
    obtain ⟨h,n⟩ := (missing xs "avatāra").mpr ⟨v,rfl⟩
    refine ⟨List.mem_flatMap.mpr ⟨_,h,q⟩,fun r => ?_⟩
    obtain ⟨s,e,t⟩ := List.mem_flatMap.mp r
    exact n (((recover t).symm.trans (recover q)) ▸ e)

theorem observable (xs : List Input) (x : Context) :
    (∃ w, w ∈ run true xs x ∧ w ∉ run false xs x) ↔ Visible xs ∧ Good x := by
  simp only [difference,← both_iff,exists_and_left,viable]
  have ok : ∃ p, Nominal.BaseOf "avatāra" p :=
    ⟨"avatār",(Nominal.parse_iff ..).mp (by decide +kernel)⟩
  simp [ok]

def river : Input := {tool.f := FordWord.river}
def conventional : Input := {tool.f := NamePool.name.frame}
def other : Input := {tool.f := NamePool.spread.frame}

def sample (k : Nat) : Context :=
  ⟨9,.see,(PresentGrade.sample .see).time,1,k,⟨2,.ordinary "bāla" .masc,k⟩⟩

/-- Two duals erase the direction of the event. A distinct noun cannot
erase the new lexical reading. A conventional name can. -/
theorem controls :
    run true [river] (sample 2) = [("avatārau","bālau","paśyataḥ"),
      ("avatārau","bālau","paśyataḥ")] ∧
    run false [river] (sample 2) = [] ∧
    run false [river,conventional] (sample 2) = run true [river] (sample 2) ∧
    ("avatāram","bālaḥ","paśyati") ∈ run true [river,other] (sample 1) ∧
    ("avatāram","bālaḥ","paśyati") ∉ run false [river,other] (sample 1) ∧
    run true [river] {sample 1 with firstId := 2} = [] ∧
    run true [river] (sample 0) = [] := by
  decide +kernel

end Panini.Whole.FordScene
