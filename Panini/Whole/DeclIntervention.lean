import Panini.Whole.DeclJointOrders

/-!
# Two independently varied lexical choices and one priority order

The sighting and the later events can interpret the river exception
differently. The sighted object must open the following clause under
the same name. Every later event uses the same order of role grants
and the same lexical policy. The initial journey is unchanged.
-/

namespace Panini.Whole.DeclIntervention
open Grammar
open DeclOrders (Rank)
open DeclChain (Scene Report exitPort)
open DeclStory (Reading)
open DeclInfer (Input fill)
open DeclRiverScope (Policy attach)
open DeclJointPath (Valid Follows lines paths table)
open DeclChainIndex (Block lift merge suffix)
open DeclLine (Item)

structure Setting where
  order : Rank
  policy : Policy

structure Question where
  input : Input
  scene : Scene
  rest : List Scene := []

def strict : Policy := ⟨false,false⟩
def later : Policy := ⟨false,true⟩
def both : Policy := ⟨true,true⟩

def normalize (g : Policy) : Policy := ⟨g.sight && g.last,g.last⟩

variable (x : Rank) (g : Policy) (q : Input) (s : Scene) (ss : List Scene)

def first :=
  (lines x 1 s).flatMap fun z => (attach q g z).map fun t => (t.1,t.2,z)

def read : List Report := (first x g q s).flatMap fun t =>
  (paths x 1 q g.last ss (exitPort t.2.2.2)).map (t,·)

def index : Block Report :=
  let t := table x 1 q g.last ss
  merge ((first x g q s).map fun y => lift (y,·) (suffix t (exitPort y.2.2.2)))

theorem correct : DeclChainIndex.Correct (index x g q s ss) (read x g q s ss) := by
  unfold index read
  apply DeclChainIndex.merged
  intro z _
  exact DeclChainIndex.mapped (DeclJointPath.tails x 1 q g.last ss _) _

theorem original (b : Bool) :
    index x ⟨b,b⟩ q s ss = DeclJointPath.build x 1 q b s ss := rfl

theorem front (p : Personal.Party) (t : TripFord.Report) (z : Reading) :
    (p,t,z) ∈ first x g q s ↔
      t ∈ TripFord.read (fill q p) g.sight ∧ DeclStory.same (fill q p) z.2 = true ∧
        Valid x q g.last s z := by
  obtain ⟨a,xs⟩ := z
  simp only [first,lines,List.mem_flatMap,List.mem_map,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨i,ys,h,_,_,m,rfl,rfl,rfl,rfl⟩
    obtain ⟨v,l,c⟩ := (DeclRiverScope.attach_iff ..).mp m
    obtain ⟨e,j⟩ := (DeclJoint.exact ..).mp h
    exact ⟨v,l,(DeclStory.pool ..).mp c,(DeclStory.replay ..).mpr e,j⟩
  · rintro ⟨v,l,c,e,j⟩
    exact ⟨_,_,(DeclJoint.exact ..).mpr ⟨(DeclStory.replay ..).mp e,j⟩,_,_,
      (DeclRiverScope.attach_iff ..).mpr ⟨v,l,(DeclStory.pool ..).mpr c⟩,rfl,rfl,rfl,rfl⟩

theorem member (p : Personal.Party) (t : TripFord.Report) (z : Reading) (zs : List Reading) :
    ((p,t,z),zs) ∈ read x g q s ss ↔
      t ∈ TripFord.read (fill q p) g.sight ∧ DeclStory.same (fill q p) z.2 = true ∧
      Valid x q g.last s z ∧ Follows x q g.last z.2 ss zs := by
  simp only [read,List.mem_flatMap,List.mem_map,Prod.mk.injEq,DeclJointPath.follows]
  constructor
  · rintro ⟨_,k,_,h,rfl,rfl⟩
    obtain ⟨m,l,v⟩ := (front ..).mp k
    exact ⟨m,l,v,h⟩
  · rintro ⟨m,l,v,h⟩
    exact ⟨_,(front ..).mpr ⟨m,l,v⟩,_,h,rfl,rfl⟩

def History (p : Personal.Party) (i : Gomati.Item) (u n a : Nat)
    (xs : List Item) (zs : List Reading) :=
  (∃ trip, TripFord.Joint (fill q p) g.sight i u n trip ∧
    DeclStory.linked (fill q p) g.sight trip xs) ∧
    Valid x q g.last s (a,xs) ∧ Follows x q g.last xs ss zs

-- connects: Panini.Whole.DeclJointPath | Panini.Whole.DeclRiverScope | exact | The policy of the sighting can differ from that of all later events, even with feedback and a single shared order.
theorem exact (p : Personal.Party) (i : Gomati.Item) (u n a : Nat)
    (xs : List Item) (zs : List Reading) :
    (∃ j rg, (index x g q s ss).2 j = some ((p,⟨i,u,rg⟩,(a,xs)),zs) ∧
      rg.contains n = true) ↔ History x g q s ss p i u n a xs zs := by
  simp only [(correct ..).2,History,← DeclJointPath.journey]
  constructor
  · rintro ⟨j,rg,m,c⟩
    obtain ⟨v,e,f,t⟩ := (member ..).mp (List.mem_of_getElem? m)
    exact ⟨⟨rg,v,e,c⟩,f,t⟩
  · rintro ⟨⟨rg,v,e,c⟩,f,t⟩
    have m := (member x g q s ss p ⟨i,u,rg⟩ (a,xs) zs).mpr ⟨v,e,f,t⟩
    obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp m
    exact ⟨j,rg,h,c⟩

def answer (h : Setting) (w : Question) :=
  (index h.order h.policy w.input w.scene w.rest).1 != 0

theorem yes (h : Setting) (w : Question) :
    answer h w = true ↔ ∃ z, z ∈ read h.order h.policy w.input w.scene w.rest := by
  rw [answer,bne_iff_ne,(correct ..).1,ne_eq,List.length_eq_zero_iff]
  exact ⟨List.exists_mem_of_ne_nil _,fun ⟨_,m⟩ => List.ne_nil_of_mem m⟩

end Panini.Whole.DeclIntervention
