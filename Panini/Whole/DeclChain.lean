import Panini.Whole.DeclRiverScope

/-!
# Any finite sequence of linked clauses

The link is a requested discourse constraint. It is not a general
claim about Sanskrit word order. Require exactly one overt object
occurrence in a clause if another line follows it. This party must
open the next line under the same headword. Restore short a before
comparing a noninitial name with an initial one. A group keeps its
identity and population across a link. Other participants and the
temporal relation between successive events are left open.

All lines use one pool of lexical analyses and one reading of 3.3.120.
Each line has its own event evidence, adverb, time, plan and text.
-/

namespace Panini.Whole.DeclChain
open Grammar Certified
open Personal (Party)
open DeclLine (Item)
open DeclStory (Reading Replays Settled)
open DeclRoster (Context)
open DeclInfer (Input fill)
open DeclFactor (Result)

structure Scene where
  roster : Context
  text : String

abbrev Key := Party × Nouns.Entry
abbrev Port := Option Key

/-- The initial name still contains its first sound. -/
def opening (xs : List Item) : Port :=
  xs.head?.map fun z => (z.focus,DeclName.name true z)

def targets : Bool → List Item → List Key
  | _,[] => []
  | first,z :: zs =>
    let tail := targets false zs
    if z.role = .object then (z.focus,DeclName.name first z) :: tail else tail

def exitPort (xs : List Item) : Port :=
  match targets true xs with
  | [k] => some k
  | _ => none

theorem target (xs : List Item) (k : Key) :
    exitPort xs = some k ↔ targets true xs = [k] := by
  unfold exitPort
  cases targets true xs with
  | nil => simp
  | cons y ys => cases ys <;> simp

def join (u : Port) (z : Reading) := u.isSome && u == opening z.2

/-- A missing target cannot match a missing first mention. -/
theorem joined (u : Port) (z : Reading) :
    join u z = true ↔ ∃ k, u = some k ∧ opening z.2 = some k := by
  cases u with
  | none => simp [join]
  | some k => simp [join]; exact eq_comm

variable (q : Input) (b : Bool)

def options (s : Scene) :=
  (DeclStory.ranked s.roster s.text).filter fun z =>
    (DeclLexicon.nouns true z.2).all (DeclSupply.supply b q.names).contains

def Valid (s : Scene) (z : Reading) :=
  DeclSupply.Covers b q.names (DeclLexicon.nouns true z.2) ∧
  Replays s.roster z.1 z.2 s.text ∧ Settled s.roster z.1 z.2

theorem member (s : Scene) (z : Reading) : z ∈ options q b s ↔ Valid q b s z := by
  obtain ⟨a,xs⟩ := z
  have m := DeclStory.third s.roster a xs s.text
  simp only [DeclStory.index,← List.mem_iff_getElem?] at m
  simp only [options,List.mem_filter,m,List.all_eq_true,List.contains_iff_mem,Valid,
    ← DeclSupply.covered,List.subset_def]
  exact and_comm

theorem distinct (s : Scene) : (options q b s).Nodup :=
  (DeclUnique.ranked ..).filter _

def paths : List Scene → Port → List (List Reading)
  | [],_ => [[]]
  | s :: ss,u =>
    ((options q b s).filter (join u)).flatMap fun z =>
      (paths ss (exitPort z.2)).map (z :: ·)

/-- No requirement that the final clause have a successor. -/
def Follows : List Item → List Scene → List Reading → Prop
  | _,[],[] => True
  | xs,s :: ss,z :: zs =>
    (∃ k, targets true xs = [k] ∧ opening z.2 = some k) ∧
    Valid q b s z ∧ Follows z.2 ss zs
  | _,_,_ => False

theorem follows (xs : List Item) (ss : List Scene) (zs : List Reading) :
    zs ∈ paths q b ss (exitPort xs) ↔ Follows q b xs ss zs := by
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

theorem paths_distinct (ss : List Scene) (u : Port) : (paths q b ss u).Nodup := by
  induction ss generalizing u with
  | nil => simp [paths]
  | cons s ss ih =>
    rw [paths]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro z _
      exact List.pairwise_map.mpr ((ih _).imp fun ne e => ne (List.cons.inj e).2)
    · refine List.Pairwise.imp ?_ ((distinct q b s).filter _)
      intro z t ne x h y k
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
      exact fun e => ne (List.cons.inj e).1

abbrev Report := Result × List Reading

def read (s : Scene) (ss : List Scene) : List Report :=
  (DeclInfer.read q b s.roster s.text).flatMap fun t =>
    (paths q b ss (exitPort t.2.2.2)).map (t,·)

theorem unique (s : Scene) (ss : List Scene) : (read q b s ss).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro z _
    exact List.pairwise_map.mpr ((paths_distinct ..).imp fun ne e => ne (Prod.mk.inj e).2)
  · refine List.Pairwise.imp ?_ (DeclUnique.distinct q b s.roster s.text)
    intro z t ne x h y k
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
    exact fun e => ne (Prod.mk.inj e).1

theorem reading (s : Scene) (ss : List Scene) (t : Result) (zs : List Reading) :
    (t,zs) ∈ read q b s ss ↔ t ∈ DeclInfer.read q b s.roster s.text ∧
      Follows q b t.2.2.2 ss zs := by
  simp only [read,List.mem_flatMap,List.mem_map,Prod.mk.injEq,follows]
  exact ⟨by rintro ⟨_,k,_,m,rfl,rfl⟩; exact ⟨k,m⟩,fun ⟨k,m⟩ => ⟨_,k,_,m,rfl,rfl⟩⟩

-- connects: Panini.Whole.DeclInfer | Panini.Whole.DeclStory | exact | A path of arbitrary finite length checks the next initial mention against the preceding overt object.
theorem exact (s : Scene) (ss : List Scene) (p : Party) (i : Gomati.Item) (u n a : Nat)
    (xs : List Item) (zs : List Reading) :
    (∃ rg, ((p,⟨i,u,rg⟩,(a,xs)),zs) ∈ read q b s ss ∧ rg.contains n = true) ↔
      DeclStory.History (fill q p) b s.roster s.text i u n a xs ∧ Follows q b xs ss zs := by
  simp only [reading,← DeclInfer.exact]
  exact ⟨by rintro ⟨rg,⟨m,h⟩,k⟩; exact ⟨⟨rg,m,k⟩,h⟩,
    by rintro ⟨⟨rg,m,k⟩,h⟩; exact ⟨rg,⟨m,h⟩,k⟩⟩

end Panini.Whole.DeclChain
