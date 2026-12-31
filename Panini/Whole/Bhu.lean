import Panini.Whole.Origin

/-!
# From lexical admission and agreement to all visible paths and words
-/

namespace Panini.Whole.Origin
open Batch Grammar Bhavanti Derivation Rewriting

def Spells (z : Pieces) (w : String) :=
  (z = ["Bavanti"] ∧ w = "bhavanti") ∨ (z = ["Buvanti"] ∧ w = "bhuvanti")

def encoding (z : Pieces) := Phonemes.slpToIAST? (String.join z)

theorem write_iff {g p z} (h : (visible g p).finished z) (w : String) :
    encoding z = some w ↔ Spells z w := by
  change z = ["Bavanti"] ∨ z = ["Buvanti"] at h
  rcases h with rfl|rfl
  · change surface .target = some w ↔ _
    simp [Bhavanti.spellings.1,Spells,eq_comm]
  · change surface .rival = some w ↔ _
    simp [Bhavanti.spellings.2,Spells,eq_comm]

abbrev Route := Path × Pieces

def emit (g : Gate) (p : Score) (s : Stage) : List (Route × String) :=
  (search g p s).filterMap fun e => (encoding e.2).map fun w => (e,w)

theorem emit_iff (g : Gate) (p : Score) (s : Stage) (r : Route) (w : String) :
    (r,w) ∈ emit g p s ↔ (visible g p).Complete (pieces s) r.1 r.2 ∧ Spells r.2 w := by
  rcases r with ⟨a,z⟩
  simp only [emit,List.mem_filterMap,Option.map_eq_some',Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,_,he,rfl,rfl⟩
    have hc := (exact_search _ _ _ _ _).mp h
    exact ⟨hc,(write_iff hc.ends.2 _).mp he⟩
  · rintro ⟨h,k⟩
    exact ⟨_,(exact_search _ _ _ _ _).mpr h,w,(write_iff h.ends.2 _).mpr k,rfl,rfl⟩

theorem no_loss (g : Gate) (p : Score) (s : Stage) (r : Route)
    (h : r ∈ search g p s) : ∃ w, (r,w) ∈ emit g p s := by
  have hc := (exact_search g p s r.1 r.2).mp h
  have he : r.2 = ["Bavanti"] ∨ r.2 = ["Buvanti"] := hc.ends.2
  rcases he with e|e
  · exact ⟨_,(emit_iff _ _ _ _ _).mpr ⟨hc,.inl ⟨e,rfl⟩⟩⟩
  · exact ⟨_,(emit_iff _ _ _ _ _).mpr ⟨hc,.inr ⟨e,rfl⟩⟩⟩

def endings (g : Gate) (p : Score) : Pass Stage Route String where
  accepts _ := True
  allows s r w := (visible g p).Complete (pieces s) r.1 r.2 ∧ Spells r.2 w
  run := emit g p
  checked := emit_iff g p
  progress s := by
    obtain ⟨tr,t,k⟩ := Integration.Engine.exists_legal (system g (priority p)) s
    have h : (convert pieces tr,pieces t) ∈ search g p s :=
      List.mem_map.mpr ⟨(tr,t),Integration.Engine.mem_runs.mpr k,rfl⟩
    obtain ⟨w,hw⟩ := no_loss _ _ _ _ h
    exact iff_of_true trivial ⟨_,w,(emit_iff _ _ _ _ _).mp hw⟩

abbrev History := Markers.Reading × Stage × Route

def grammar (g : Gate) (p : Score) : Pass Request History String :=
  selection.chain (endings g p) (by intro _ _ _ _; trivial)

theorem productive (g : Gate) (p : Score) (x : Request) :
    (grammar g p).run x ≠ [] ↔ Domain x := ((grammar g p).productive x).symm

-- connects: Panini.Whole.Origin | Panini.Whole.Visible | full | Check the lexical entry and agreement, the two marker logs, each successive list of pieces and the final transcription.
theorem full (g : Gate) (p : Score) (x : Request) (r : Markers.Reading) (s : Stage)
    (a : Path) (z : Pieces) (w : String) :
    ((r,s,a,z),w) ∈ (grammar g p).run x ↔ Domain x ∧ r = log ∧ s = .start ∧
      (visible g p).Complete ["BU","a","Ji"] a z ∧ Spells z w := by
  rw [Pass.checked]
  change ((Domain x ∧ r = log ∧ s = .start) ∧
    (visible g p).Complete (pieces s) a z ∧ Spells z w) ↔ _
  by_cases e : s = .start <;> simp [e,and_assoc,pieces]

theorem output_iff (g : Gate) (p : Score) (x : Request) (w : String) :
    w ∈ (grammar g p).outputs x ↔ Domain x ∧
      ((w = "bhavanti" ∧ Completes g p ["Bavanti"]) ∨
       (w = "bhuvanti" ∧ Completes g p ["Buvanti"])) := by
  rw [Pass.outputs,List.mem_map]
  constructor
  · rintro ⟨⟨⟨r,s,a,z⟩,u⟩,run,e⟩
    change u = w at e
    subst u
    obtain ⟨d,_,_,k,⟨rfl,h⟩|⟨rfl,h⟩⟩ := (full _ _ _ _ _ _ _ _).mp run
    · exact ⟨d,.inl ⟨h,a,k⟩⟩
    · exact ⟨d,.inr ⟨h,a,k⟩⟩
  · rintro ⟨d,⟨rfl,a,h⟩|⟨rfl,a,h⟩⟩
    · exact ⟨_,(full _ _ _ _ _ _ _ _).mpr ⟨d,rfl,rfl,h,.inl ⟨rfl,rfl⟩⟩,rfl⟩
    · exact ⟨_,(full _ _ _ _ _ _ _ _).mpr ⟨d,rfl,rfl,h,.inr ⟨rfl,rfl⟩⟩,rfl⟩

theorem fused (p : Score) (x : Request) (w : String) :
    w ∈ (grammar .fused p).outputs x ↔ Domain x ∧ w = "bhavanti" := by
  rw [output_iff,(alternatives _ _).1,(alternatives _ _).2]
  simp

theorem span (p : Score) (x : Request) :
    "bhuvanti" ∈ (grammar .span p).outputs x ↔ Domain x ∧
      p ["BU","a","Ji"] .grade ≤ p ["BU","a","Ji"] .expand ∧
      p ["BU","a","anti"] .grade ≤ p ["BU","a","anti"] .contract := by
  rw [output_iff,(alternatives _ _).2]
  simp

def sample (k : Nat) : Request :=
  let e : Certified.ItMarkers.Lexeme := ⟨"bhū",B008.bhu⟩
  {dictionary := ⟨[[e]],e,.action⟩,frame := {},count := k}

def tied (g : Gate) (x : Request) := (grammar g (fun _ _ => 0)).outputs x

theorem controls :
    tied .fused (sample 3) = ["bhavanti"] ∧
    tied .span (sample 3) = ["bhavanti","bhavanti","bhavanti","bhavanti","bhavanti","bhuvanti"] ∧
    tied .span (sample 2) = [] ∧
    tied .fused {(sample 5) with associate := some ⟨.asmad,0,.understood⟩} = [] ∧
    tied .fused {(sample 5) with associate := some ⟨.asmad,1,.understood⟩} = ["bhavanti"] ∧
    tied .fused {(sample 5) with dictionary := {(sample 5).dictionary with ganas := []}} = [] := by
  decide +kernel

end Panini.Whole.Origin
