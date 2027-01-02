import Panini.Whole.DeclPitchTrack

/-!
# One indexed reading, with optional pitch histories for its finite verbs

The first index chooses an unaccented report. Its recovered actors,
nouns and verb spellings determine the local contexts for accent.
The second index chooses a history of retention and lowering. The
incoming three-tone contours and outer contexts are supplied. This
does not assign pitch to the initial journey, sighting, or nouns.
-/

namespace Panini.Whole.DeclPitchReport
open Grammar
open DeclAdaptive (trace ask plan)
open DeclPitchTrack (Line Track Aligned)
open DeclIntervention (Setting Question index)
open DeclJointPath (Follows)
open DeclChain (Report)
open DeclLine (Item)
open DeclStory (Reading)

structure Sheet where
  input : DeclInfer.Input
  start : Line
  rest : List Line

def Sheet.question (w : Sheet) : Question :=
  ⟨w.input,w.start.2,w.rest.map Prod.snd⟩

def Sheet.lines (w : Sheet) := w.start :: w.rest

def parts (r : Report) := r.1.2.2 :: r.2

def report (t : Setting) (w : Sheet) :=
  index t.order t.policy w.input w.start.2 (w.rest.map Prod.snd)

def block (w : Sheet) (r : Report) :=
  DeclPitchTrack.build w.input.vedic w.lines (parts r)

def get (t : Setting) (w : Sheet) (j k : Nat) : Option (Report × Track) :=
  (report t w).2 j |>.bind fun r => ((block w r).2 k).map (r,·)

theorem get_iff (t : Setting) (w : Sheet) (r : Report) (ps : Track) (j k : Nat) :
    get t w j k = some (r,ps) ↔
    (report t w).2 j = some r ∧ (block w r).2 k = some ps := by
  simp only [get,Option.bind_eq_some,Option.map_eq_some',Prod.mk.injEq]
  constructor
  · rintro ⟨_,m,_,a,rfl,rfl⟩
    exact ⟨m,a⟩
  · exact fun ⟨m,a⟩ => ⟨_,m,_,a,rfl,rfl⟩

private theorem tail {x : DeclOrders.Rank} {q : DeclInfer.Input} {b : Bool}
    {xs : List Item} {ds : List Line} {zs : List Reading}
    (h : Follows x q b xs (ds.map Prod.snd) zs) : Aligned ds zs := by
  induction ds generalizing xs zs with
  | nil => cases zs <;> exact h
  | cons d ds ih =>
    cases zs with
    | nil => exact False.elim h
    | cons z zs =>
      rw [List.map_cons,Follows] at h
      exact ⟨h.2.1.2.1,ih h.2.2⟩

variable {t : Setting} {w : Sheet} {r : Report} {j : Nat}

theorem aligned (h : (report t w).2 j = some r) : Aligned w.lines (parts r) := by
  obtain ⟨⟨p,u,z⟩,zs⟩ := r
  rw [report,(DeclIntervention.correct ..).2] at h
  obtain ⟨_,_,v,f⟩ := (DeclIntervention.member ..).mp (List.mem_of_getElem? h)
  exact ⟨v.2.1,tail f⟩

theorem count (h : (report t w).2 j = some r) :
    (block w r).1 = 2 ^ DeclPitchTrack.optional w.input.vedic w.lines (parts r) :=
  DeclPitchTrack.count _ (aligned h)

theorem compatible (t : Setting) (w : Sheet) (r : Report) (ps : Track) :
    (∃ j k, get t w j k = some (r,ps)) ↔ (∃ j, (report t w).2 j = some r) ∧
      DeclPitchTrack.Derives w.input.vedic w.lines (parts r) ps := by
  constructor
  · rintro ⟨j,k,h⟩
    obtain ⟨m,v⟩ := (get_iff ..).mp h
    exact ⟨⟨_,m⟩,(DeclPitchTrack.exact _ (aligned m) _).mp ⟨k,v⟩⟩
  · rintro ⟨⟨j,m⟩,v⟩
    obtain ⟨k,h⟩ := (DeclPitchTrack.exact _ (aligned m) _).mpr v
    exact ⟨j,k,(get_iff ..).mpr ⟨m,h⟩⟩

def Accented (w : Sheet) (a : Nat) (xs : List Item) (zs : List Reading) (ps : Track) :=
  DeclPitchTrack.Derives w.input.vedic w.lines ((a,xs) :: zs) ps

theorem combine (t : Setting) (w : Sheet) (p : Personal.Party) (i : Gomati.Item)
    (u n a : Nat) (xs : List Item) (zs : List Reading) (ps : Track) :
    (∃ j k rg, get t w j k = some (((p,⟨i,u,rg⟩,(a,xs)),zs),ps) ∧ rg.contains n = true) ↔
    (∃ j rg, (report t w).2 j = some ((p,⟨i,u,rg⟩,(a,xs)),zs) ∧ rg.contains n = true) ∧
      Accented w a xs zs ps := by
  constructor
  · rintro ⟨j,k,rg,m,h⟩
    obtain ⟨f,v⟩ := (get_iff ..).mp m
    exact ⟨⟨j,rg,f,h⟩,(DeclPitchTrack.exact _ (aligned f) _).mp ⟨k,v⟩⟩
  · rintro ⟨⟨j,rg,m,h⟩,v⟩
    obtain ⟨k,g⟩ := (DeclPitchTrack.exact _ (aligned m) ps).mpr v
    exact ⟨j,k,rg,(get_iff ..).mpr ⟨m,g⟩,h⟩

-- connects: Panini.Whole.DeclInterview | Panini.Whole.DeclPitchTrack | exact | The finite-word pitches depend on the actors and preceding words of the actual indexed report.
theorem exact {h t : Setting} (d : DeclInterview.decode (trace ask h plan) = some t)
    (w : Sheet) (p : Personal.Party) (i : Gomati.Item) (u n a : Nat)
    (xs : List Item) (zs : List Reading) (ps : Track) :
    (∃ j k rg, get t w j k = some (((p,⟨i,u,rg⟩,(a,xs)),zs),ps) ∧ rg.contains n = true) ↔
    DeclIntervention.History h.order h.policy w.input w.start.2 (w.rest.map Prod.snd)
      p i u n a xs zs ∧ Accented w a xs zs ps := by
  rw [combine]
  exact and_congr_left' (DeclInterview.transfer d w.question p i u n a xs zs)

-- connects: Panini.Whole.DeclStablePath | Panini.Whole.DeclPitch | stable | Every terminal role schedule leads to the same test of the finite word's allowable pitch histories.
theorem stable {h t : Setting} (d : DeclInterview.decode (trace ask h plan) = some t)
    (w : Sheet) (ac : ∀ s ∈ w.question.scene :: w.question.rest, DeclDependency.Acyclic s.roster.facts)
    (p : Personal.Party) (i : Gomati.Item) (u n a : Nat)
    (xs : List Item) (zs : List Reading) (ps : Track) :
    (∃ j k rg, get t w j k = some (((p,⟨i,u,rg⟩,(a,xs)),zs),ps) ∧ rg.contains n = true) ↔
    DeclStablePath.History h w.question p i u n a xs zs ∧ Accented w a xs zs ps := by
  rw [combine]
  exact and_congr_left' (DeclStablePath.exact d w.question ac p i u n a xs zs)

def catalog (b : Bool) : Setting := ⟨DeclOrders.catalog,⟨b,b⟩⟩

-- connects: Panini.Whole.DeclChainIndex | Panini.Whole.DeclPitch | standard | The catalog chain's recovered actors and the heard verb endings determine the accent tests for each event.
theorem standard (b : Bool) (w : Sheet) (p : Personal.Party) (i : Gomati.Item)
    (u n a : Nat) (xs : List Item) (zs : List Reading) (ps : Track) :
    (∃ j k rg, get (catalog b) w j k = some (((p,⟨i,u,rg⟩,(a,xs)),zs),ps) ∧
      rg.contains n = true) ↔
    (DeclStory.History (DeclInfer.fill w.input p) b w.start.2.roster w.start.2.text i u n a xs ∧
      DeclChain.Follows w.input b xs (w.rest.map Prod.snd) zs) ∧ Accented w a xs zs ps := by
  rw [combine,report,catalog,DeclIntervention.original,DeclJointPath.catalog_eq,DeclChainIndex.exact]

end Panini.Whole.DeclPitchReport
