import Panini.Whole.DeclRefer
import Panini.Whole.DeclRosterExact
import Panini.Whole.DeclCapacity

/-!
# Controller ambiguity and shared names

Keep the core plan and use two names from the 28-entry vocabulary.
The first k identities are called rāma and the next l are called
avatāra. Each is independent and ranks all others as chief goals.
The number of identities is separate from each identity's population.

Two duals permit a reversal of the controller with disjoint names.
With singulars the written cases fix both roles, yet sharing the
names still permits independent choices of both referents.
-/

namespace Panini.Whole.DeclShared
open Batch Certified
open DeclChunk (Tag)
open DeclRoster
open DeclOrigins (book noun)

def roster (k l size : Nat) : Context where
  facts := { participants := List.range (k+l)
             goals := fun a i => if i = a then 0 else 1 }
  pop := fun _ => size
  names := fun i => if i < k then [noun "rāma"]
    else if i < k+l then [noun "avatāra"] else []
  adverb := VowelScene.plain .place
  time := DeclIdentity.now
  plan := .core

theorem names (k l size i : Nat) : (roster k l size).names i ⊆ book false := by
  simp only [roster]
  rw [DeclOrigins.vocabulary,FordCatalog.inventory.1]
  split
  · decide
  split
  · decide
  · exact List.nil_subset _

def dual := roster 1 1 2
def dualWord := "rāmāvavatārāvatrapaśyataḥ"

theorem dual_names (i : Nat) : dual.names i ⊆ book false := names 1 1 2 i

theorem dual_unique {i j : Nat} {u : Nouns.Entry}
    (a : u ∈ dual.names i) (b : u ∈ dual.names j) : i = j := by
  have d : noun "rāma" ≠ noun "avatāra" := by decide
  simp only [dual,roster] at a b
  split at a <;> split at b <;> try omega
  all_goals split at * <;> simp_all <;> omega

theorem disjoint : DeclRefer.Disjoint dual :=
  fun _ _ _ a b => dual_unique a b

def left : Analysis :=
  (0,[(0,⟨"rām",.masc,.agent,.du⟩),(1,⟨"vatār",.masc,.object,.du⟩)])

def right : Analysis :=
  (1,[(0,⟨"rām",.masc,.object,.du⟩),(1,⟨"vatār",.masc,.agent,.du⟩)])

theorem both : all dual dualWord = [left,right] := by decide +kernel

theorem sharp : DeclRosterRank.count dual dualWord = 2 ∧
    DeclRosterRank.get dual dualWord 0 = some left ∧
    DeclRosterRank.get dual dualWord 1 = some right ∧ left.1 ≠ right.1 := by
  rw [DeclRosterRank.exact,DeclRosterRank.at_index,DeclRosterRank.at_index,both]
  decide

def singular (k l : Nat) := roster k l 1
def word := "rāmovatāramatrapaśyati"
def actor : Tag := ⟨"rām",.masc,.agent,.sg⟩
def goal : Tag := ⟨"vatār",.masc,.object,.sg⟩

theorem fixed :
    DeclQuery.read (DeclLexicon.machine (book false) .core) DeclLexicon.start word =
      [([actor,goal],.place,.see,.sg)] := by
  rw [DeclOrigins.vocabulary,FordCatalog.inventory.1]
  decide +kernel

variable (k l : Nat)

private theorem allowed (a i : Nat) (first : Bool) (z : Tag) :
    test (singular k l) a first (i,z) = true ↔
      DeclLexicon.entry first z ∈ (singular k l).names i ∧
      DeclGround.Grants (singular k l).facts a i z.role ∧ z.num = .sg := by
  simp only [test,DeclIntent.check,DeclIntent.offer,Bool.and_eq_true,List.contains_iff_mem,
    beq_iff_eq,DeclGround.exact,request,party,and_assoc]
  change (_ ∧ _ ∧ some B063.Count.sg = some z.num) ↔ _
  simp [eq_comm]

private theorem shape (a : Nat) (xs : Route) :
    xs ∈ read (singular k l) a word ↔ tags xs = [actor,goal] ∧
      DeclSlots.Match (DeclIntent.check (request (singular k l) a xs)) true
        (people (singular k l) xs) (tags xs) := by
  constructor
  · intro h
    obtain ⟨q,e,m,j⟩ := DeclRefer.project (names k l 1) h
    change (tags xs,q,e,m) ∈
        DeclQuery.read (DeclLexicon.machine (book false) .core) DeclLexicon.start word at j
    rw [fixed,List.mem_singleton] at j
    exact ⟨(Prod.mk.inj j).1,((DeclRosterCuts.read_iff ..).mp h).2.2.2⟩
  · rintro ⟨eq,d⟩
    have j : (tags xs,DrinkGrade.Cue.place,Sight.Event.see,B063.Count.sg) ∈
        DeclQuery.read (DeclLexicon.machine (book false) .core) DeclLexicon.start word :=
      by rw [fixed,eq]; exact List.mem_cons_self
    obtain ⟨h,f⟩ := List.mem_filter.mp j
    exact (DeclRosterCuts.read_iff ..).mpr ⟨rfl,⟨_,_,_,h⟩,((DeclLexicon.allows ..).mp f).2,d⟩

private theorem first_pick (a i : Nat) :
    test (singular k l) a true (i,actor) = true ↔ i < k ∧ i = a := by
  have name : DeclLexicon.entry true actor ∈ (singular k l).names i ↔ i < k := by
    change noun "rāma" ∈ _ ↔ _
    simp only [singular,roster]
    split
    · simp_all
    split <;> simp_all [show noun "rāma" ≠ noun "avatāra" by decide]
  rw [allowed,name]
  simp [DeclGround.Grants,DeclGround.Principal,actor,singular,roster]
  omega

private theorem second_pick (a j : Nat) (h : a < k) :
    test (singular k l) a false (j,goal) = true ↔ k ≤ j ∧ j < k+l := by
  have name : DeclLexicon.entry false goal ∈ (singular k l).names j ↔ k ≤ j ∧ j < k+l := by
    change noun "avatāra" ∈ _ ↔ _
    simp only [singular,roster]
    split
    · simp_all [show noun "avatāra" ≠ noun "rāma" by decide]; omega
    split <;> simp_all
  rw [allowed,name]
  refine ⟨And.left,fun g => ⟨g,?_,rfl⟩⟩
  have ne : j ≠ a := by omega
  refine ⟨⟨List.mem_range.mpr (by omega),fun _ => List.not_mem_nil⟩,
    List.mem_range.mpr g.2,ne,Or.inl ?_⟩
  simp [DeclGround.Highest,roster,singular,ne]
  intro i _
  split <;> decide

private theorem two (xs : Route) (h : tags xs = [actor,goal]) :
    ∃ i j, xs = [(i,actor),(j,goal)] := by
  rcases xs with _|⟨⟨i,x⟩,_|⟨⟨j,y⟩,xs⟩⟩
  · contradiction
  · simp [tags] at h
  · simp [tags] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨_,_,rfl⟩

theorem routes (a : Nat) (xs : Route) :
    xs ∈ read (singular k l) a word ↔
      a < k ∧ ∃ j, k ≤ j ∧ j < k+l ∧ xs = [(a,actor),(j,goal)] := by
  rw [shape]
  constructor
  · rintro ⟨eq,d⟩
    obtain ⟨i,j,rfl⟩ := two xs eq
    obtain ⟨h,rfl⟩ := (first_pick k l a i).mp d.1
    obtain ⟨u,v⟩ := (second_pick k l _ j h).mp d.2.1
    exact ⟨h,j,u,v,rfl⟩
  · rintro ⟨h,j,u,v,rfl⟩
    exact ⟨rfl,(first_pick k l a a).mpr ⟨h,rfl⟩,(second_pick k l a j h).mpr ⟨u,v⟩,trivial⟩

def assignment (a j : Nat) : Analysis := (a,[(a,actor),(j,goal)])

/-- Every ordered choice of a referent from each group works, and
the first referent is precisely the controller. -/
theorem analyses (x : Analysis) :
    x ∈ all (singular k l) word ↔
      ∃ a < k, ∃ j, k ≤ j ∧ j < k+l ∧ x = assignment a j := by
  obtain ⟨a,xs⟩ := x
  rw [DeclRosterExact.mem,routes]
  constructor
  · rintro ⟨ha,j,u,v,rfl⟩
    exact ⟨a,ha,j,u,v,rfl⟩
  · rintro ⟨i,hi,j,u,v,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨hi,j,u,v,rfl⟩

-- connects: Panini.Whole.DeclRosterExact | Panini.Whole.DeclRefer | valid | Recover exactly the choices of the two participants of the fixed singular clause even when each has many namesakes.
theorem valid (a : Nat) (xs : List DeclLine.Item) :
    DeclRosterExact.Valid (singular k l) a xs word ↔
      a < k ∧ ∃ j, k ≤ j ∧ j < k+l ∧
        xs = items (singular k l) [(a,actor),(j,goal)] := by
  constructor
  · intro h
    obtain ⟨i,ys,hg,rfl⟩ := (DeclRosterExact.exact ..).mp h
    rw [DeclRosterRank.at_index] at hg
    obtain ⟨ha,j,u,v,rfl⟩ :=
      (routes k l ..).mp ((DeclRosterExact.mem ..).mp (List.mem_of_getElem? hg))
    exact ⟨ha,j,u,v,rfl⟩
  · rintro ⟨ha,j,u,v,rfl⟩
    exact DeclRosterExact.sound ((DeclRosterExact.mem ..).mpr
      ((routes k l ..).mpr ⟨ha,j,u,v,rfl⟩))

private def pairs : List Analysis :=
  (List.range k).flatMap fun a => (List.range' k l).map (assignment a)

private theorem separate : (pairs k l).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    refine (List.nodup_range' 1).imp ?_
    intro i j h eq
    exact h (by simpa [assignment] using eq)
  · refine List.nodup_range.imp ?_
    intro a b ne x hx y hy eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact ne (Prod.mk.inj eq).1

private theorem pool (x : Analysis) :
    x ∈ all (singular k l) word ↔ x ∈ pairs k l := by
  rw [analyses]
  simp only [pairs,List.mem_flatMap,List.mem_map,List.mem_range,List.mem_range'_1,and_assoc]
  simp only [eq_comm]

-- connects: Panini.Whole.DeclGround | Panini.Whole.DeclRosterRank | count | Each independent controller bearing the first name can take each bearer of the second name as a chief goal, with no further analyses.
theorem count : DeclRosterRank.count (singular k l) word = k * l := by
  have size : (pairs k l).length = k * l := by
    simp [pairs,List.map_const']
  rw [DeclRosterRank.exact,← size]
  apply Nat.le_antisymm
  · exact DeclCapacity.count _ _ Eq (DeclRosterRank.distinct ..)
      (fun x h => ⟨x,(pool k l x).mp h,rfl⟩) (fun _ _ _ _ _ h d => h.trans d.symm)
  · exact DeclCapacity.count _ _ Eq (separate k l)
      (fun x h => ⟨x,(pool k l x).mpr h,rfl⟩) (fun _ _ _ _ _ h d => h.trans d.symm)

theorem unbounded :
    ∃ r : Context, r.plan = .core ∧ (∀ i, r.names i ⊆ book false) ∧
      DeclRosterRank.count r word = k := by
  exact ⟨singular k 1,rfl,names k 1 1,by rw [count,Nat.mul_one]⟩

end Panini.Whole.DeclShared
