import Panini.Whole.PariAmbiguity

/-!
# A sharp ambiguity bound independent of graph size and stem length

Count an analysis by edge (including orientation), entry, case and
grammatical number. Distinct derivations of that analysis count once.
-/

namespace Panini.Whole.Pari
open Batch Certified.CaseAssignment Nouns Particles
open B063 (Case Count)

open Capacity

def orientations (f : B017.Frame) : List Edge :=
  [⟨⟨.pari,f⟩,.base⟩,⟨⟨.pari,f⟩,.other⟩]

def references :=
  [B017.Reference.landmark,.characterization,.share,.distribution].flatMap fun r =>
    orientations (.reference r)

def slots (d : Bool) (c : Case) : List Edge :=
  if c = .abl then orientations .exclusion
  else if c = .acc ∧ d = false then references else []

theorem both_sides (f : B017.Frame) (x : Edge) :
    x ∈ orientations f ↔ x.use.word = .pari ∧ x.use.meaning = f := by
  obtain ⟨⟨a,b⟩,j⟩ := x
  cases j <;> simp [orientations]

theorem all_refs (x : Edge) : x ∈ references ↔ Refers x := by
  have k (r : B017.Reference) :
      r ∈ [B017.Reference.landmark,.characterization,.share,.distribution] := by
    cases r <;> decide
  simp only [references,List.mem_flatMap,k,true_and,both_sides,Refers,exists_and_left]

theorem slot_iff (x : Edge) (d : Bool) (c : Case) :
    x ∈ slots d c ↔ Reading x d c := by
  by_cases b : c = .abl
  · simp [slots,b,both_sides,Reading,Excludes]
  by_cases a : c = .acc
  · cases d <;> simp [slots,a,all_refs,Reading]
  simp [slots,a,b,Reading]

def expand (d : Bool) (rs : List Unknown.Reading) :=
  rs.flatMap fun r => (slots d r.2.1).map (·,r)

theorem expands (d : Bool) (rs : List Unknown.Reading) (x : Edge) (r : Unknown.Reading) :
    (x,r) ∈ expand d rs ↔ Reading x d r.2.1 ∧ r ∈ rs := by
  constructor
  · intro h
    obtain ⟨q,v,b⟩ := List.mem_flatMap.mp h
    obtain ⟨y,p,e⟩ := List.mem_map.mp b
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨(slot_iff ..).mp p,v⟩
  · rintro ⟨p,v⟩
    exact List.mem_flatMap.mpr ⟨r,v,List.mem_map.mpr ⟨x,(slot_iff ..).mpr p,rfl⟩⟩

theorem bound {w : String} {rs : List Unknown.Reading} (p : Unknown.identify w ⊆ rs)
    (g : Graph Edge) (t : Pitch) (d : Bool) :
    (parse g t (d,w)).length ≤ (expand d rs).length := by
  apply bound_by_cover (unique ..)
  rintro ⟨x,e,c,n⟩ h
  obtain ⟨_,b,j⟩ := (parses ..).mp h
  exact (expands ..).mpr ⟨b,p j⟩

def peaks := ["rājānam","śvānam","yuvānam","ātmānam","panthānam","manthānam"]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
private theorem finite :
    ∀ a ∈ grid, let rs := envelope a.1
      (expand false rs).length ≤ 24 ∧
      ((expand false rs).length = 24 → a.1 ∈ peaks) ∧
      (expand true rs).length < 4 := by decide +kernel

private theorem short :
    ∀ a ∈ Collision.inventory, let l := codes (key a)
      (l.map fun v => (slots false v.2.2.1).length).sum < 24 ∧
      (l.map fun v => (slots true v.2.2.1).length).sum ≤ 4 := by decide +kernel

theorem limit (g : Graph Edge) (t : Pitch) (w : String) :
    (parse g t (false,w)).length ≤ 24 ∧
    ((parse g t (false,w)).length = 24 → w ∈ peaks) ∧
    (parse g t (true,w)).length ≤ 4 := by
  by_cases k : ∃ r c n, (Entry.alternating r,c,n) ∈ Unknown.identify w
  · obtain ⟨r,c,n,h⟩ := k
    obtain ⟨a,b,j⟩ := finite _ (alternating h)
    have f := bound (cover w) g t false
    have s := bound (cover w) g t true
    change (expand false (envelope w)).length ≤ 24 at a
    change (expand true (envelope w)).length < 4 at j
    exact ⟨by omega,fun _ => b (by change (expand false (envelope w)).length = 24; omega),
      by omega⟩
  · by_cases h : Unknown.identify w = []
    · have sub : Unknown.identify w ⊆ [] := by simp [h]
      have f := bound sub g t false
      have j := bound sub g t true
      simp only [expand,List.flatMap_nil,List.length_nil] at f j
      exact ⟨by omega,by omega,by omega⟩
    obtain ⟨⟨e,c,n⟩,i⟩ := List.exists_mem_of_ne_nil _ h
    cases e with
    | alternating r => exact (k ⟨r,c,n,i⟩).elim
    | ordinary s v =>
      obtain ⟨a,p,_⟩ := represent i
      have sub : Unknown.identify w ⊆ (codes (key a)).map (read w) := by
        rintro ⟨f,b,m⟩ y
        cases f with
        | alternating r => exact (k ⟨r,b,m,y⟩).elim
        | ordinary _ _ =>
          obtain ⟨u,l,r⟩ := represent y
          rw [same p l]
          exact r
      have f := bound sub g t false
      have j := bound sub g t true
      simp only [expand,List.length_flatMap,List.length_map,List.map_map,
        Function.comp_def,Capacity.read] at f j
      obtain ⟨m,q⟩ := short a p.1
      exact ⟨by omega,fun _ => by omega,by omega⟩

theorem no_alternating {g t w} (m : (parse g t (true,w)).length = 4)
    {r c n} (h : (Entry.alternating r,c,n) ∈ Unknown.identify w) : False := by
  have v : (expand true (envelope w)).length < 4 := (finite _ (alternating h)).2.2
  have k := bound (cover w) g t true
  omega

end Panini.Whole.Pari
