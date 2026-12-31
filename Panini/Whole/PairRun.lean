import Panini.Whole.PairParts

/-!
# Generate the two-member readings from raw counts

Every surviving structural route must finish. Every spelling admitted
by the independent table has a complete path. Derivations remember
both number classes, the chosen plan and the boundary treatment.
-/

namespace Panini.Whole.Pairs
open Batch Integration Nominal
open B063 (Count)
open Internal (Mode)

structure Reading where
  n : Count
  m : Count
  mode : Mode
  deriving Repr, DecidableEq

structure History where
  start : Option Part
  pre : String
  last : Nominal.History
  tail : String

def spell (z : Story) (d : Reading) :=
  (initialOptions z d.n d.mode).map fun p => (p.1,p.2 ++ finalWord z d.mode d.m)

def render (s : Bool) (x : Input) (r : Mode) :=
  (fragments s x r).flatMap fun u =>
    ((grammar s).run (finalRequest x r)).map fun v =>
      (History.mk u.1 u.2 v.1 v.2,u.2 ++ v.2)

def Path (x : Input) (d : Reading) (h : History) (w : String) :=
  Evidence x h.start ∧ (idOf h.start,h.pre) ∈ initialOptions x.story d.n d.mode ∧
    Licenses (finalRequest x d.mode) h.last h.tail ∧ w = h.pre ++ h.tail

def Numbers (x : Input) (d : Reading) :=
  Numbered x.dependents d.n ∧ Numbered x.heads d.m

theorem render_iff (s : Bool) (x : Input) (d : Reading) (h : History) (w : String)
    (n : Numbers x d) :
    (h,w) ∈ render s x d.mode ↔ Path x d h w := by
  rcases h with ⟨a,b,t,e⟩
  simp only [render,List.mem_flatMap,List.mem_map,Prod.mk.injEq,History.mk.injEq,Path]
  constructor
  · rintro ⟨⟨u,p⟩,k,⟨l,v⟩,j,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
    obtain ⟨f,g⟩ := (fragment_iff _ _ _ _ n.1 _ _).mp k
    exact ⟨f,g,(sound_complete ..).mp j,rfl⟩
  · rintro ⟨f,g,j,rfl⟩
    exact ⟨(a,b),(fragment_iff _ _ _ _ n.1 _ _).mpr ⟨f,g⟩,(t,e),
      (sound_complete ..).mpr j,⟨rfl,rfl,rfl,rfl⟩,rfl⟩

theorem projection (s : Bool) (x : Input) (d : Reading) (n : Numbers x d) :
    (render s x d.mode).map (fun p => (idOf p.1.start,p.2)) = spell x.story d := by
  calc
    _ = ((fragments s x d.mode).map fun u => (idOf u.1,u.2)).flatMap fun u =>
        ((grammar s).outputs (finalRequest x d.mode)).map fun v =>
          (u.1,u.2 ++ v) := by
      simp [render,Pass.outputs,List.map_flatMap,List.flatMap_map,Function.comp_def]
    _ = _ := by
      rw [possibilities s x d.mode d.n n.1,finalOut s x d.mode d.m n.2]
      unfold spell
      generalize initialOptions x.story d.n d.mode = l
      induction l <;> simp_all


def readings (x : Input) : List Reading :=
  (NumberCase.number? x.dependents).toList.flatMap fun n =>
  (NumberCase.number? x.heads).toList.flatMap fun m =>
  (modes x.story x.dependents n m).map fun r => ⟨n,m,r⟩

def Admits (x : Input) (d : Reading) := Numbers x d ∧ d.mode ∈ table x.story

theorem readings_iff (x : Input) (d : Reading) : d ∈ readings x ↔ Admits x d := by
  rcases d with ⟨n,m,r⟩
  simp only [readings,List.mem_flatMap,List.mem_map,Reading.mk.injEq,Option.mem_toList,
    Option.mem_def,column,modes_iff,Admits,Numbers]
  constructor
  · rintro ⟨_,a,_,b,_,⟨_,p⟩,rfl,rfl,rfl⟩
    exact ⟨⟨a,b⟩,p⟩
  · rintro ⟨⟨a,b⟩,p⟩
    exact ⟨n,a,m,b,r,⟨a,p⟩,rfl,rfl,rfl⟩

def run (s : Bool) (x : Input) :=
  (readings x).flatMap fun d => (render s x d.mode).map fun u => ((d,u.1),u.2)

def Legal (x : Input) (t : Reading × History) (w : String) :=
  Admits x t.1 ∧ Path x t.1 t.2 w

-- connects: Panini.Whole.PairStories | Panini.Whole.PairParts | run_iff | Generate exactly the histories that meet case, structural and boundary conditions, including both empty-input checks.
theorem run_iff (s : Bool) (x : Input) (d : Reading) (h : History) (w : String) :
    ((d,h),w) ∈ run s x ↔ Legal x (d,h) w := by
  simp only [run,List.mem_flatMap,List.mem_map,Prod.mk.injEq,readings_iff,Legal]
  constructor
  · rintro ⟨_,a,⟨_,_⟩,b,⟨rfl,rfl⟩,rfl⟩
    exact ⟨a,(render_iff _ _ _ _ _ a.1).mp b⟩
  · rintro ⟨a,b⟩
    exact ⟨d,a,(h,w),(render_iff _ _ _ _ _ a.1).mpr b,⟨rfl,rfl⟩,rfl⟩

theorem generates (s : Bool) (x : Input) (d : Reading) (e : Option Edge) (w : String) :
    (∃ h, ((d,h),w) ∈ run s x ∧ idOf h.start = e) ↔
    Admits x d ∧ (e,w) ∈ spell x.story d := by
  simp only [run_iff,Legal]
  constructor
  · rintro ⟨h,⟨a,b⟩,rfl⟩
    refine ⟨a,?_⟩
    rw [← projection s x d a.1]
    exact List.mem_map.mpr ⟨(h,w),(render_iff _ _ _ _ _ a.1).mpr b,rfl⟩
  · rintro ⟨a,k⟩
    rw [← projection s x d a.1] at k
    obtain ⟨⟨h,v⟩,b,eq⟩ := List.mem_map.mp k
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨h,⟨a,(render_iff _ _ _ _ _ a.1).mp b⟩,rfl⟩

theorem finishes (s : Bool) (x : Input) (d : Reading) :
    d ∈ readings x ↔ ∃ h w, ((d,h),w) ∈ run s x := by
  rw [readings_iff]
  constructor
  · intro a
    have n : spell x.story d ≠ [] := by
      rcases d with ⟨i,j,r⟩
      cases r <;> cases i <;> exact List.cons_ne_nil _ _
    obtain ⟨⟨e,w⟩,m⟩ := List.exists_mem_of_ne_nil _ n
    obtain ⟨h,g,_⟩ := (generates s _ _ _ _).mpr ⟨a,m⟩
    exact ⟨h,w,g⟩
  · rintro ⟨h,w,a⟩
    exact ((run_iff ..).mp a).1

def Domain (x : Input) := 0 < x.dependents ∧ 0 < x.heads

def pass (s : Bool) : Pass Input (Reading × History) String where
  accepts := Domain
  allows := Legal
  run := run s
  checked x t w := run_iff s x t.1 t.2 w
  progress x := by
    simp only [Domain,Alternating.has_number,Prod.exists,← run_iff s,← finishes,readings_iff]
    constructor
    · rintro ⟨⟨n,a⟩,⟨m,b⟩⟩
      have u : table x.story ≠ [] := by cases x.story <;> decide
      obtain ⟨r,h⟩ := List.exists_mem_of_ne_nil _ u
      exact ⟨⟨n,m,r⟩,⟨a,b⟩,h⟩
    · rintro ⟨d,⟨a,b⟩,_⟩
      exact ⟨⟨_,a⟩,⟨_,b⟩⟩

end Panini.Whole.Pairs
