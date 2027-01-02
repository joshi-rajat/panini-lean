import Panini.Whole.DeclChainIndex

/-!
# Recognizing a lexical exception in a chain of any length

Each line can have many assignments of referents. The nouns recovered
from its text still agree. One successful report lets us decide what
happens to the entire index when the licensing of a river name changes.
-/

namespace Panini.Whole.DeclChainRiver
open DeclChain
open DeclChainIndex (build correct)
open DeclLexicon (nouns)
open DeclStory (Reading)
open DeclInfer (Input)
open DeclOrigins (noun)
open DeclSupply (supply)
open DeclRiver (test test_iff)

variable {q : Input} {s : Scene} {ss : List Scene} {z y : Reading}
  {xs : List DeclLine.Item} {zs : List Reading}

theorem agree {b c : Bool} (h : Valid q b s z) (k : Valid q c s y) :
    nouns true z.2 = nouns true y.2 := by
  obtain ⟨v,hv,g⟩ := DeclReferents.within h.1 h.2.1
  obtain ⟨w,hw,t⟩ := DeclReferents.within k.1 k.2.1
  rw [← hv,← hw]
  exact (DeclRecover.determine g t).1

theorem options_eq (v : Valid q false s z) : options q false s = options q true s := by
  have cut : options q false s = (options q true s).filter (fun x => test q x.2) := by
    rw [options,options,List.filter_filter]
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,test,List.all_eq_true,List.contains_iff_mem]
    exact ⟨fun h => ⟨h,fun e m => DeclSupply.extends_pool _ (h e m)⟩,And.left⟩
  rw [cut]
  apply List.filter_eq_self.mpr
  intro y k
  rw [test_iff,agree ((member ..).mp k) v]
  exact (DeclSupply.covered ..).mpr v.1

theorem paths_eq (v : Follows q false xs ss zs) (u : Port) :
    paths q false ss u = paths q true ss u := by
  induction ss generalizing xs zs u with
  | nil => rfl
  | cons s ss ih =>
    cases zs with
    | nil => exact False.elim v
    | cons z zs =>
      rw [Follows] at v
      simp only [paths,options_eq v.2.1,ih v.2.2]

theorem unchanged (h : read q false s ss ≠ []) :
    read q false s ss = read q true s ss := by
  obtain ⟨⟨t,zs⟩,m⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨k,v⟩ := (reading ..).mp m
  have eq := (DeclRiver.equality ..).resolve_left (List.ne_nil_of_mem k)
  simp only [DeclChain.read,eq,paths_eq v]

def tailNames (zs : List Reading) := zs.flatMap (fun z => nouns true z.2)

def entries (r : Report) := DeclRiver.entries r.1 ++ tailNames r.2

theorem licensed (h : Follows q true xs ss zs) :
    tailNames zs ⊆ supply true q.names ∧
      (Follows q false xs ss zs ↔ tailNames zs ⊆ supply false q.names) := by
  induction ss generalizing xs zs with
  | nil => cases zs <;> simp_all [Follows,tailNames]
  | cons s ss ih =>
    cases zs with
    | nil => exact False.elim h
    | cons z zs =>
      rw [Follows] at h
      obtain ⟨v,k⟩ := ih h.2.2
      have sub := (DeclSupply.covered ..).mpr h.2.1.1
      rw [show tailNames (z :: zs) = nouns true z.2 ++ tailNames zs from rfl,
        List.append_subset,List.append_subset,Follows]
      exact ⟨⟨sub,v⟩,fun m => ⟨(DeclSupply.covered ..).mpr m.2.1.1,k.mp m.2.2⟩,
        fun ⟨g,a⟩ => ⟨h.1,⟨(DeclSupply.covered ..).mp g,h.2.1.2⟩,k.mpr a⟩⟩

variable {r : Report} {j : Nat}

theorem retest (h : r ∈ read q true s ss) :
    entries r ⊆ supply true q.names ∧
      (r ∈ read q false s ss ↔ entries r ⊆ supply false q.names) := by
  obtain ⟨t,zs⟩ := r
  obtain ⟨m,v⟩ := (reading ..).mp h
  obtain ⟨a,b⟩ := licensed v
  rw [entries,List.append_subset,List.append_subset,reading,DeclRiver.selection,
    List.mem_filter,test_iff,b]
  exact ⟨⟨DeclRiver.admitted m,a⟩,fun c => ⟨c.1.2,c.2⟩,fun c => ⟨⟨m,c.1⟩,c.2⟩⟩

/-- Every retained index is unchanged, including all out-of-bounds queries. -/
theorem same_index (h : (build q false s ss).1 ≠ 0) :
    build q false s ss = build q true s ss := by
  rw [ne_eq,(correct ..).1,List.length_eq_zero_iff] at h
  have e := unchanged h
  apply Prod.ext
  · rw [(correct ..).1,(correct ..).1,e]
  · funext i
    rw [(correct ..).2,(correct ..).2,e]

-- connects: Panini.Whole.DeclRiver | Panini.Whole.DeclChainIndex | observed | The lexical contrast is decided by the recovered nouns of a single indexed path through any finite number of linked clauses.
theorem observed (h : (build q true s ss).2 j = some r) :
    (build q false s ss).1 = 0 ↔
      FordScene.Visible q.names ∧ noun "avatāra" ∈ entries r := by
  rw [(correct ..).2] at h
  have m := List.mem_iff_getElem?.mpr ⟨j,h⟩
  obtain ⟨inside,live⟩ := retest m
  rw [(correct ..).1,List.length_eq_zero_iff]
  constructor
  · intro empty
    apply Classical.byContradiction
    intro no
    apply List.ne_nil_of_mem (live.mpr ?_) empty
    intro e k
    by_cases t : e ∈ supply false q.names
    · exact t
    obtain ⟨v,rfl⟩ := (DeclSupply.missing ..).mp ⟨inside k,t⟩
    exact False.elim (no ⟨v,k⟩)
  · rintro ⟨v,k⟩
    apply Classical.byContradiction
    intro ne
    rw [← unchanged ne] at m
    exact ((DeclSupply.missing ..).mpr ⟨v,rfl⟩).2 (live.mp m k)

end Panini.Whole.DeclChainRiver
