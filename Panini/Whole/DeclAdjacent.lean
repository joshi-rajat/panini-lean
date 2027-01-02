import Panini.Whole.DeclHeard

/-!
# Accent evidence between adjacent events with unknown actors

The comparison agent for the first verb of each tested pair is
read from the second event. Each pair is evaluated in the supplied
local discourse frame. Both actors and all their nominal mentions
are unobserved. This is a sequence of two-event tests, not a claim
that every verb is first in one global series.
-/

namespace Panini.Whole.DeclAdjacent
open Batch Grammar
open DeclPitch (Score)
open DeclChain (Scene Report exitPort join)
open DeclStory (Reading)
open DeclChainIndex (Block Tail Correct merge lift)
open DeclInfer (Input)
open DeclLine (Item)

structure Test where
  score : Score
  heard : B183.Contour

abbrev Step := Test × Scene

/-- Preserve the supplied context, replacing the comparison agent by
the recovered actor of the next event. DeclPitch.input supplies the
first actor from the current event. -/
def withActor (d : Test) (s : Scene) (a : Nat) : DeclHeard.Observation :=
  let c := d.score.outer
  let adjusted := {c with analysis := {c.analysis with otherAgent := a}}
  ⟨s,{d.score with outer := adjusted},d.heard⟩

def passes (v : Bool) (s : Scene) (z : Reading) (d : Test) (u : Reading) :=
  DeclHeard.matchesTone v (withActor d s u.1) z

def link (v : Bool) (s : Scene) (z : Reading) (d : Test) (u : Reading) :=
  join (exitPort z.2) u && passes v s z d u

def check (v : Bool) : Scene → Reading → List Step → List Reading → Bool
  | _,_,[],[] => true
  | s,z,(d,t) :: ts,u :: us => passes v s z d u && check v t u ts us
  | _,_,_,_ => false

def Fit (v : Bool) : Scene → Reading → List Step → List Reading → Prop
  | _,_,[],[] => True
  | s,z,(d,t) :: ts,u :: us =>
    DeclHeard.Fits v (withActor d s u.1) z ∧ Fit v t u ts us
  | _,_,_,_ => False

variable (q : Input) (b : Bool)

def paths : Scene → Reading → List Step → List (List Reading)
  | _,_,[] => [[]]
  | s,z,(d,t) :: ts =>
    ((DeclChain.options q b t).filter (link q.vedic s z d)).flatMap fun u =>
      (paths t u ts).map (u :: ·)

abbrev Table := Option (Test × List (Reading × Tail))

def suffix (v : Bool) (s : Scene) (z : Reading) : Table → Tail
  | none => (1,fun i => ([[]] : List (List Reading))[i]?)
  | some (d,rs) => merge ((rs.filter fun t => link v s z d t.1).map Prod.snd)

def table : List Step → Table
  | [] => none
  | (d,t) :: ts =>
    let next := table ts
    some (d,(DeclChain.options q b t).map fun u =>
      (u,lift (u :: ·) (suffix q.vedic t u next)))

def read (s : Scene) (ts : List Step) : List Report :=
  (DeclInfer.read q b s.roster s.text).flatMap fun r =>
    (paths q b s r.2.2 ts).map (r,·)

def build (s : Scene) (ts : List Step) : Block Report :=
  let next := table q b ts
  merge ((DeclInfer.read q b s.roster s.text).map fun r =>
    lift (r,·) (suffix q.vedic s r.2.2 next))

theorem correct (s : Scene) (ts : List Step) :
    Correct (build q b s ts) (read q b s ts) := by
  have h (z : Reading) : Correct (suffix q.vedic s z (table q b ts)) (paths q b s z ts) := by
    induction ts generalizing s z with
    | nil => exact ⟨rfl,fun _ => rfl⟩
    | cons t ts ih =>
      simp only [table,suffix,List.filter_map,List.map_map,Function.comp_def,paths]
      apply DeclChainIndex.merged
      exact fun _ _ => DeclChainIndex.mapped (ih _ _) _
  unfold build read
  apply DeclChainIndex.merged
  exact fun _ _ => DeclChainIndex.mapped (h _) _

theorem prune (s : Scene) (z : Reading) (ts : List Step) :
    paths q b s z ts =
    (DeclChain.paths q b (ts.map Prod.snd) (exitPort z.2)).filter (check q.vedic s z ts) := by
  induction ts generalizing s z with
  | nil => rfl
  | cons t ts ih =>
    simp only [paths,List.map_cons,DeclChain.paths,List.filter_flatMap,
      List.filter_map,Function.comp_def,check,ih]
    have empty (ys : List (List Reading)) : ys.filter (fun _ => false) = [] := by
      induction ys <;> simp_all only [List.filter_cons,List.filter_nil,Bool.false_eq_true,↓reduceIte]
    induction DeclChain.options q b t.2 with
    | nil => rfl
    | cons u us k =>
      cases e : passes q.vedic s z t.1 u <;> cases d : join (exitPort z.2) u <;>
        simp [List.filter_cons,link,e,d,empty] at k ⊢ <;> exact k

theorem selection (s : Scene) (ts : List Step) :
    read q b s ts = (DeclChain.read q b s (ts.map Prod.snd)).filter
      (fun r => check q.vedic s r.1.2.2 ts r.2) := by
  simp only [read,DeclChain.read,List.filter_flatMap,List.filter_map,Function.comp_def,prune]


private theorem compatible {s : Scene} {z : Reading} {ts : List Step} {zs : List Reading}
    (v : DeclStory.Replays s.roster z.1 z.2 s.text)
    (k : DeclChain.Follows q b z.2 (ts.map Prod.snd) zs) :
    check q.vedic s z ts zs = true ↔ Fit q.vedic s z ts zs := by
  induction ts generalizing s z zs with
  | nil => cases zs <;> simp [check,Fit]
  | cons t ts ih =>
    cases zs with
    | nil => exact False.elim k
    | cons u us =>
      rw [List.map_cons,DeclChain.Follows] at k
      rw [check,Fit,Bool.and_eq_true,passes,
        DeclHeard.fits (z:=z) q.vedic (withActor t.1 s u.1) v,
        ih (z:=u) (s:=t.2) k.2.1.2.1 k.2.2]

-- connects: Panini.Whole.DeclHeard | Panini.Whole.DeclChain | exact | Each pair of adjacent grammatical readings supplies both actors for the pitch test.
theorem exact (s : Scene) (ts : List Step) (p : Personal.Party)
    (i : Gomati.Item) (u n a : Nat) (xs : List Item) (zs : List Reading) :
    (∃ j rg, (build q b s ts).2 j = some ((p,⟨i,u,rg⟩,(a,xs)),zs) ∧
      rg.contains n = true) ↔
    (DeclStory.History (DeclInfer.fill q p) b s.roster s.text i u n a xs ∧
      DeclChain.Follows q b xs (ts.map Prod.snd) zs) ∧
    Fit q.vedic s (a,xs) ts zs := by
  simp only [(correct ..).2,selection]
  have key (m : DeclStory.History (DeclInfer.fill q p) b s.roster s.text i u n a xs)
      (f : DeclChain.Follows q b xs (ts.map Prod.snd) zs) :
      check q.vedic s (a,xs) ts zs = true ↔
        Fit q.vedic s (a,xs) ts zs := by
    obtain ⟨_,_,_,_,v,_⟩ := m
    exact compatible q b (z:=(a,xs)) (s:=s) v f
  constructor
  · rintro ⟨j,rg,h,c⟩
    obtain ⟨m,d⟩ := List.mem_filter.mp (List.mem_of_getElem? h)
    have e := (DeclChain.exact ..).mp ⟨rg,m,c⟩
    exact ⟨e,(key e.1 e.2).mp d⟩
  · rintro ⟨⟨m,f⟩,d⟩
    obtain ⟨rg,t,c⟩ := (DeclChain.exact ..).mpr ⟨m,f⟩
    have v : ((p,⟨i,u,rg⟩,(a,xs)),zs) ∈ read q b s ts := by
      rw [selection]
      exact List.mem_filter.mpr ⟨t,(key m f).mpr d⟩
    rw [selection] at v
    obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp v
    exact ⟨j,rg,h,c⟩

theorem unique (s : Scene) (ts : List Step) :
    (read q b s ts).Nodup := by
  rw [selection]
  exact (DeclChain.unique ..).filter _

end Panini.Whole.DeclAdjacent
