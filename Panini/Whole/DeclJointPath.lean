import Panini.Whole.DeclJoint
import Panini.Whole.DeclChainIndex

/-!
# A shared rule order for every event after the sighting

There is one global choice of priority among the four participant
grants. Each later event has its own facts and one common simultaneous
solution for its mentions. All lines use the same lexical pool and
the same reading of the river exception. A discourse link fixes a party
and its headword, but does not carry a role from one event to another.
-/

namespace Panini.Whole.DeclJointPath
open Grammar
open DeclOrders (Rank catalog)
open DeclChain (Scene Report Port exitPort join joined target opening targets)
open DeclInfer (Input fill attach)
open DeclStory (Reading Replays)
open DeclLine (Item)
open DeclChainIndex (Table Block merge lift merged mapped suffix extend Correct)
open DeclFactor (Result)

variable (x : Rank) (k : Nat) (q : Input) (b : Bool)

def lines (s : Scene) := DeclJoint.read x k s.roster s.text

def options (s : Scene) :=
  (lines x k s).filter fun z =>
    (DeclLexicon.nouns true z.2).all (DeclSupply.supply b q.names).contains

def Valid (s : Scene) (z : Reading) :=
  DeclSupply.Covers b q.names (DeclLexicon.nouns true z.2) ∧
  Replays s.roster z.1 z.2 s.text ∧ DeclJoint.Joint x s.roster z.1 z.2

theorem member (s : Scene) (z : Reading) : z ∈ options x k q b s ↔ Valid x q b s z := by
  obtain ⟨a,xs⟩ := z
  simp only [options,lines,List.mem_filter,DeclJoint.exact,Valid,DeclStory.replay,
    ← DeclSupply.covered,List.subset_def,List.all_eq_true,List.contains_iff_mem]
  exact and_comm

def first (s : Scene) :=
  (lines x k s).flatMap fun z => (attach q b z).map fun t => (t.1,t.2,z)

theorem front (s : Scene) (p : Personal.Party) (t : TripFord.Report) (z : Reading) :
    (p,t,z) ∈ first x k q b s ↔
      t ∈ TripFord.read (fill q p) b ∧ DeclStory.same (fill q p) z.2 = true ∧
        Valid x q b s z := by
  obtain ⟨a,xs⟩ := z
  simp only [first,lines,List.mem_flatMap,List.mem_map,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨i,ys,h,_,_,m,rfl,rfl,rfl,rfl⟩
    obtain ⟨v,l,c⟩ := (DeclInfer.attach_iff ..).mp m
    obtain ⟨e,g⟩ := (DeclJoint.exact ..).mp h
    exact ⟨v,l,(DeclStory.pool ..).mp c,(DeclStory.replay ..).mpr e,g⟩
  · rintro ⟨v,l,c,e,g⟩
    exact ⟨_,_,(DeclJoint.exact ..).mpr ⟨(DeclStory.replay ..).mp e,g⟩,_,_,
      (DeclInfer.attach_iff ..).mpr ⟨v,l,(DeclStory.pool ..).mpr c⟩,rfl,rfl,rfl,rfl⟩

def Follows : List Item → List Scene → List Reading → Prop
  | _,[],[] => True
  | xs,s :: ss,z :: zs =>
    (∃ t, targets true xs = [t] ∧ opening z.2 = some t) ∧
    Valid x q b s z ∧ Follows z.2 ss zs
  | _,_,_ => False

def paths : List Scene → Port → List (List Reading)
  | [],_ => [[]]
  | s :: ss,u =>
    ((options x k q b s).filter (join u)).flatMap fun z =>
      (paths ss (exitPort z.2)).map (z :: ·)

theorem follows (xs : List Item) (ss : List Scene) (zs : List Reading) :
    zs ∈ paths x k q b ss (exitPort xs) ↔ Follows x q b xs ss zs := by
  induction ss generalizing xs zs with
  | nil => cases zs <;> simp [paths,Follows]
  | cons s ss ih =>
    cases zs with
    | nil => simp [paths,Follows,List.mem_flatMap]
    | cons z zs =>
      simp only [paths,Follows,List.mem_flatMap,List.mem_filter,member,joined,target,
        List.mem_map,List.cons.injEq,ih]
      constructor
      · rintro ⟨_,⟨m,l⟩,_,h,rfl,rfl⟩
        exact ⟨l,m,h⟩
      · rintro ⟨l,m,h⟩
        exact ⟨_,⟨m,l⟩,_,h,rfl,rfl⟩

def table : List Scene → Table
  | [] => none
  | s :: ss =>
    let t := table ss
    some ((options x k q b s).map fun z => (z,extend t z))

theorem tails (ss : List Scene) (u : Port) :
    Correct (suffix (table x k q b ss) u) (paths x k q b ss u) := by
  induction ss generalizing u with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons s ss ih =>
    simp only [table,suffix,List.filter_map,List.map_map,Function.comp_def,paths]
    apply merged
    intro z _
    exact mapped (ih _) _

def build (s : Scene) (ss : List Scene) : Block Report :=
  let t := table x k q b ss
  merge ((first x k q b s).map fun y => lift (y,·) (suffix t (exitPort y.2.2.2)))

def read (s : Scene) (ss : List Scene) : List Report :=
  (first x k q b s).flatMap fun t =>
    (paths x k q b ss (exitPort t.2.2.2)).map (t,·)

theorem correct (s : Scene) (ss : List Scene) :
    Correct (build x k q b s ss) (read x k q b s ss) := by
  unfold build read
  apply merged
  intro z _
  exact mapped (tails x k q b ss _) _

theorem reading (s : Scene) (ss : List Scene) (t : Result) (zs : List Reading) :
    (t,zs) ∈ read x k q b s ss ↔ t ∈ first x k q b s ∧
      Follows x q b t.2.2.2 ss zs := by
  simp only [read,List.mem_flatMap,List.mem_map,Prod.mk.injEq,follows]
  exact ⟨by rintro ⟨_,k,_,m,rfl,rfl⟩; exact ⟨k,m⟩,fun ⟨h,m⟩ => ⟨_,h,_,m,rfl,rfl⟩⟩

def History (s : Scene) (ss : List Scene) (p : Personal.Party) (i : Gomati.Item)
    (u n a : Nat) (xs : List Item) (zs : List Reading) :=
  (∃ trip, TripFord.Joint (fill q p) b i u n trip ∧
    DeclStory.linked (fill q p) b trip xs) ∧
    Valid x q b s (a,xs) ∧ Follows x q b xs ss zs

private theorem journey (p : Personal.Party) (i : Gomati.Item) (u n : Nat) (xs : List Item) :
    (∃ rg, (⟨i,u,rg⟩ : TripFord.Report) ∈ TripFord.read (fill q p) b ∧
      DeclStory.same (fill q p) xs = true ∧ rg.contains n = true) ↔
    ∃ trip, TripFord.Joint (fill q p) b i u n trip ∧
      DeclStory.linked (fill q p) b trip xs := by
  constructor
  · rintro ⟨rg,h,e,c⟩
    have k := (TripFord.complete (fill q p) b i u n).mp
      (List.any_eq_true.mpr ⟨_,h,by simpa using c⟩)
    obtain ⟨t,v⟩ := k
    exact ⟨t,v,(DeclStory.identity v xs).mp e⟩
  · rintro ⟨t,v,l⟩
    have k := (TripFord.complete (fill q p) b i u n).mpr ⟨t,v⟩
    simp only [TripFord.supports,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at k
    obtain ⟨⟨j,g,rg⟩,m,⟨e,d⟩,c⟩ := k
    change j = i at e
    change g = u at d
    subst j g
    exact ⟨_,m,(DeclStory.identity v xs).mpr l,c⟩

-- connects: Panini.Whole.DeclJoint | Panini.Whole.TripFord | exact | The sighting constrains the head of a chain whose events each obey one common simultaneous role assignment.
theorem exact (s : Scene) (ss : List Scene) (p : Personal.Party) (i : Gomati.Item)
    (u n a : Nat) (xs : List Item) (zs : List Reading) :
    (∃ j rg, (build x k q b s ss).2 j = some ((p,⟨i,u,rg⟩,(a,xs)),zs) ∧
        rg.contains n = true) ↔ History x q b s ss p i u n a xs zs := by
  simp only [(correct ..).2,History,← journey]
  constructor
  · rintro ⟨j,rg,m,c⟩
    obtain ⟨h,t⟩ := (reading ..).mp (List.mem_of_getElem? m)
    obtain ⟨v,e,f⟩ := (front ..).mp h
    exact ⟨⟨rg,v,e,c⟩,f,t⟩
  · rintro ⟨⟨rg,v,e,c⟩,f,t⟩
    have m := (reading x k q b s ss (p,⟨i,u,rg⟩,(a,xs)) zs).mpr
      ⟨(front ..).mpr ⟨v,e,f⟩,t⟩
    obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp m
    exact ⟨j,rg,h,c⟩

theorem catalog_eq (s : Scene) (ss : List Scene) :
    build catalog k q b s ss = DeclChainIndex.build q b s ss := by
  have e : table catalog k q b ss = DeclChainIndex.table q b ss := by
    induction ss with
    | nil => rfl
    | cons t ts ih =>
      simp only [table,DeclChainIndex.table,ih,options,DeclChain.options,lines,
        DeclJoint.catalog_eq]
  simp only [build,DeclChainIndex.build,first,DeclInfer.read,lines,DeclJoint.catalog_eq,e]

theorem first_unique (s : Scene) : (first x k q b s).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · rintro ⟨a,_|⟨z,zs⟩⟩ _
    · exact List.Pairwise.nil
    simp only [attach]
    split
    · rw [List.map_map]
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun ne h => ne (congrArg (fun t => t.2.1.agent) h))
        (List.pairwise_map.mp (TripFord.distinct (fill q z.focus) b))
    · exact List.Pairwise.nil
  · refine List.Pairwise.imp ?_ (DeclJoint.unique ..)
    intro u v ne t h w m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact fun e => ne (congrArg (fun r => r.2.2) e)

theorem unique (s : Scene) (ss : List Scene) : (read x k q b s ss).Nodup := by
  have d (u : Port) : (paths x k q b ss u).Nodup := by
    induction ss generalizing u with
    | nil => simp [paths]
    | cons t ts ih =>
      rw [paths]
      apply List.pairwise_flatMap.mpr
      constructor
      · intro z _
        exact List.pairwise_map.mpr ((ih _).imp fun ne e => ne (List.cons.inj e).2)
      · refine List.Pairwise.imp ?_ (((DeclJoint.unique ..).filter _).filter _)
        intro z v ne a h c m
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
        exact fun e => ne (List.cons.inj e).1
  apply List.pairwise_flatMap.mpr
  constructor
  · intro z _
    exact List.pairwise_map.mpr ((d _).imp fun ne e => ne (Prod.mk.inj e).2)
  · refine List.Pairwise.imp ?_ (first_unique ..)
    intro z v ne a h c m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact fun e => ne (Prod.mk.inj e).1

theorem distinct (s : Scene) (ss : List Scene) {i j : Nat} {z : Report}
    (h : (build x k q b s ss).2 i = some z) (m : (build x k q b s ss).2 j = some z) : i = j := by
  rw [(correct ..).2] at h m
  exact List.getElem?_inj (List.getElem?_eq_some_iff.mp h).choose (unique ..) (h.trans m.symm)

end Panini.Whole.DeclJointPath
