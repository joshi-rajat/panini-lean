import Panini.Whole.DeclPitchReport

/-!
# A pitch observation can prune the grammatical index

Check the audible contour before joining clauses. The two accent
histories can coincide audibly. We retain each grammatical reading
once, regardless of the number of compatible histories.
-/

namespace Panini.Whole.DeclHeard
open Batch Grammar
open DeclPitch (Score pitches)
open DeclStory (Reading)
open DeclChain (Scene Port Report exitPort join)
open DeclChainIndex (Block Table merge lift suffix extend Correct)
open DeclInfer (Input)
open DeclLine (Item)

structure Observation where
  scene : Scene
  score : Score
  heard : B183.Contour

def matchesTone (vedic : Bool) (o : Observation) (z : Reading) :=
  (pitches o.score vedic o.scene z).any fun p => p.2 == o.heard

def Fits (vedic : Bool) (o : Observation) (z : Reading) :=
  ∃ b, DeclPitch.Derives o.score vedic o.scene z b o.heard

theorem fits {z : Reading} (vedic : Bool) (o : Observation)
    (h : DeclStory.Replays o.scene.roster z.1 z.2 o.scene.text) :
    matchesTone vedic o z = true ↔ Fits vedic o z := by
  simp only [matchesTone,List.any_eq_true,Prod.exists,beq_iff_eq,Fits,
    DeclPitch.exact (s:=o.scene) (z:=z) h,exists_eq_right]

variable (q : Input) (b : Bool)

def options (o : Observation) :=
  (DeclChain.options q b o.scene).filter (matchesTone q.vedic o)

def first (o : Observation) :=
  (DeclInfer.read q b o.scene.roster o.scene.text).filter (fun r => matchesTone q.vedic o r.2.2)

def paths : List Observation → Port → List (List Reading)
  | [],_ => [[]]
  | o :: os,u =>
    ((options q b o).filter (join u)).flatMap fun z =>
      (paths os (exitPort z.2)).map (z :: ·)

def table : List Observation → Table
  | [] => none
  | o :: os =>
    let t := table os
    some ((options q b o).map fun z => (z,extend t z))

def build (o : Observation) (os : List Observation) : Block Report :=
  let t := table q b os
  merge ((first q b o).map fun y => lift (y,·) (suffix t (exitPort y.2.2.2)))

def read (o : Observation) (os : List Observation) : List Report :=
  (first q b o).flatMap fun t => (paths q b os (exitPort t.2.2.2)).map (t,·)

theorem correct (o : Observation) (os : List Observation) :
    Correct (build q b o os) (read q b o os) := by
  have h (u : Port) : Correct (suffix (table q b os) u) (paths q b os u) := by
    induction os generalizing u with
    | nil => exact ⟨rfl,fun _ => rfl⟩
    | cons t ts ih =>
      simp only [table,suffix,List.filter_map,List.map_map,Function.comp_def,paths]
      apply DeclChainIndex.merged
      exact fun _ _ => DeclChainIndex.mapped (ih _) _
  unfold build read
  apply DeclChainIndex.merged
  exact fun _ _ => DeclChainIndex.mapped (h _) _

def check (vedic : Bool) : List Observation → List Reading → Bool
  | [],[] => true
  | t :: ts,z :: zs => matchesTone vedic t z && check vedic ts zs
  | _,_ => false

theorem cut (os : List Observation) (u : Port) :
    paths q b os u =
    (DeclChain.paths q b (os.map Observation.scene) u).filter (check q.vedic os) := by
  induction os generalizing u with
  | nil => rfl
  | cons o os ih =>
    simp only [paths,List.map_cons,DeclChain.paths,List.filter_flatMap,options,
      List.filter_filter,List.filter_map,Function.comp_def,check,ih]
    induction DeclChain.options q b o.scene with
    | nil => rfl
    | cons z zs k =>
      cases e : matchesTone q.vedic o z <;> cases d : join u z <;>
        simp [List.filter_cons,e,d,k]

theorem selection (o : Observation) (os : List Observation) :
    read q b o os =
    (DeclChain.read q b o.scene (os.map Observation.scene)).filter
      (fun t => check q.vedic (o :: os) (DeclPitchReport.parts t)) := by
  simp only [read,first,DeclChain.read,List.filter_flatMap,List.filter_map,Function.comp_def,
    DeclPitchReport.parts,check,cut]
  induction DeclInfer.read q b o.scene.roster o.scene.text with
  | nil => rfl
  | cons z zs ih =>
    cases e : matchesTone q.vedic o z.2.2 <;> simp [List.filter_cons,e,ih]

def Heard (vedic : Bool) : List Observation → List Reading → Prop
  | [],[] => True
  | o :: os,z :: zs => Fits vedic o z ∧ Heard vedic os zs
  | _,_ => False

private theorem tail {xs : List Item} {os : List Observation} {zs : List Reading}
    (k : DeclChain.Follows q b xs (os.map Observation.scene) zs) :
    check q.vedic os zs = true ↔ Heard q.vedic os zs := by
  induction os generalizing xs zs with
  | nil => cases zs <;> simp [check,Heard]
  | cons o os ih =>
    cases zs with
    | nil => exact False.elim k
    | cons z zs =>
      rw [List.map_cons,DeclChain.Follows] at k
      rw [check,Heard,Bool.and_eq_true,fits (z:=z) _ o k.2.1.2.1,ih k.2.2]

-- connects: Panini.Whole.DeclPitch | Panini.Whole.DeclChain | exact | A single heard contour accepts a grammatical report once even when retention and lowering sound the same.
theorem exact (o : Observation) (os : List Observation) (p : Personal.Party)
    (i : Gomati.Item) (u n a : Nat) (xs : List Item) (zs : List Reading) :
    (∃ j rg, (build q b o os).2 j = some ((p,⟨i,u,rg⟩,(a,xs)),zs) ∧
      rg.contains n = true) ↔
    (DeclStory.History (DeclInfer.fill q p) b o.scene.roster o.scene.text i u n a xs ∧
      DeclChain.Follows q b xs (os.map Observation.scene) zs) ∧
    Heard q.vedic (o :: os) ((a,xs) :: zs) := by
  simp only [(correct ..).2,selection]
  have key (m : DeclStory.History (DeclInfer.fill q p) b o.scene.roster o.scene.text i u n a xs)
      (f : DeclChain.Follows q b xs (os.map Observation.scene) zs) :
      check q.vedic (o :: os) ((a,xs) :: zs) = true ↔
        Heard q.vedic (o :: os) ((a,xs) :: zs) := by
    obtain ⟨_,_,_,_,v,_⟩ := m
    rw [check,Heard,Bool.and_eq_true,fits (z:=(a,xs)) _ o v,tail q b f]
  constructor
  · rintro ⟨j,rg,h,c⟩
    obtain ⟨m,d⟩ := List.mem_filter.mp (List.mem_of_getElem? h)
    have e := (DeclChain.exact ..).mp ⟨rg,m,c⟩
    exact ⟨e,(key e.1 e.2).mp d⟩
  · rintro ⟨⟨m,f⟩,d⟩
    obtain ⟨rg,t,c⟩ := (DeclChain.exact ..).mpr ⟨m,f⟩
    have v : ((p,⟨i,u,rg⟩,(a,xs)),zs) ∈ read q b o os := by
      rw [selection]
      exact List.mem_filter.mpr ⟨t,(key m f).mpr d⟩
    rw [selection] at v
    obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp v
    exact ⟨j,rg,h,c⟩

theorem unique (o : Observation) (os : List Observation) :
    (read q b o os).Nodup := by
  rw [selection]
  exact (DeclChain.unique ..).filter _

end Panini.Whole.DeclHeard
