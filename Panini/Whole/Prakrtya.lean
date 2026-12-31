import Panini.Whole.GatiLyap
import Panini.Whole.Lyap

/-!
# From a particle occurrence to prakṛtya vrajati

The common subdomain is pra with kṛ, no other companions. Check the
identity of the actor and reference time on the actual finite input.
The downstream program consumes the compound built from those tokens.
-/

namespace Panini.Whole.Prakrtya
open Certified NasalPositions
open GatiLyap (Input)

def linked (x : Input) (m : Bhuj.Main) :=
  decide (x.root = .doKrn ∧ GatiLyap.name x = "pra" ∧
    x.mainAgent = m.party.id ∧ x.mainPhase = m.whenHere.start)

def scene (x : Input) (m : Bhuj.Main) (v : Bool) (c : Compound) : Lyap.Scene :=
  {site := ⟨c,.make,v⟩, main := m, agent := x.agent, completed := x.phase}

def run (x : Input) (m : Bhuj.Main) (v : Bool) :=
  if linked x m then
    (GatiLyap.build.outputs x).flatMap fun c => Lyap.run (scene x m v c)
  else []

def Ready (x : Input) (m : Bhuj.Main) :=
  x.root = .doKrn ∧ GatiLyap.name x = "pra" ∧
  x.mainAgent = m.party.id ∧ x.mainPhase = m.whenHere.start ∧
  GatiLyap.Domain x ∧ Bhuj.Going m

def predicted (v : Bool) : List (Lyap.Suffix × String) :=
  if v then [(.ktva,"prakṛtvā vrajati"),(.lyap,"prakṛtya vrajati")]
  else [(.lyap,"prakṛtya vrajati")]

theorem upstream (x : Input) : GatiLyap.build.outputs x =
    if GatiLyap.allowed x then [GatiLyap.endpoint x] else [] := by
  have h := GatiLyap.bound x
  have b : (GatiLyap.build.outputs x).length ≤ 1 := by
    simpa [Pass.outputs,GatiLyap.build] using h
  have p := GatiLyap.contexts x
  cases e : GatiLyap.build.outputs x with
  | nil =>
    have d : ¬GatiLyap.Domain x := fun a => by
      have t := (p _).mpr ⟨a,rfl⟩
      simp [e] at t
    simp [GatiLyap.allowed_iff,d]
  | cons c cs =>
    obtain ⟨d,rfl⟩ := (p c).mp (by simp [e])
    rw [e,List.length_cons] at b
    have n : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [GatiLyap.allowed_iff,d,n]

theorem full (x : Input) (m : Bhuj.Main) (v : Bool) (s : Lyap.Suffix) (w : String) :
    (s,w) ∈ run x m v ↔ Ready x m ∧
      Lyap.Derives (scene x m v (GatiLyap.endpoint x)) s w := by
  simp only [run,List.mem_ite_nil_right,linked,decide_eq_true_eq,List.mem_flatMap,
    GatiLyap.contexts,Lyap.derives_iff]
  constructor
  · rintro ⟨⟨r,n,a,t⟩,_,⟨d,rfl⟩,f⟩
    exact ⟨⟨r,n,a,t,d,f.2.2.1⟩,f⟩
  · rintro ⟨⟨r,n,a,t,d,_⟩,f⟩
    exact ⟨⟨r,n,a,t⟩,_,⟨d,rfl⟩,f⟩

theorem words (x : Input) (m : Bhuj.Main) (v : Bool) (h : Ready x m) :
    run x m v = predicted v := by
  obtain ⟨r,n,a,t,d,f⟩ := h
  have z : linked x m = true := decide_eq_true ⟨r,n,a,t⟩
  have e : Lyap.Initial (scene x m v (GatiLyap.endpoint x)) := by
    have b := d.2.2.1
    exact ⟨⟨b.1.trans a,t ▸ b.2,by simp [scene]⟩,by simp [scene],by simp [scene]⟩
  have j : Lyap.seam (scene x m v (GatiLyap.endpoint x)).site = true := by
    simp [scene,GatiLyap.endpoint,n]; rfl
  rw [run,if_pos z,upstream,if_pos ((GatiLyap.allowed_iff _).mpr d),List.flatMap_singleton,
    Lyap.run,(Lyap.initial_iff _).mpr e,j]
  simp only [scene,Bhuj.principal,(Bhuj.moving_iff _).mpr f,Bhuj.finite.1,
    GatiLyap.endpoint,n]
  cases v <;> rfl


theorem rejected (x : Input) (m : Bhuj.Main) (v : Bool) (h : ¬Ready x m) :
    run x m v = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨s,w⟩ p
  exact h ((full x m v s w).mp p).1

-- connects: Panini.Whole.GatiLyap | Panini.Whole.Lyap | exact | Build the final compound from a particle reading and a shared event, then derive both licenses and the full spelling.
theorem exact (x : Input) (m : Bhuj.Main) (v : Bool) (s : Lyap.Suffix) (w : String) :
    (s,w) ∈ run x m v ↔ Ready x m ∧
    ((s = .lyap ∧ w = "prakṛtya vrajati") ∨
      (v = true ∧ s = .ktva ∧ w = "prakṛtvā vrajati")) := by
  have f := full x m v s w
  by_cases h : Ready x m
  · rw [words x m v h]
    cases v <;> simp [predicted,h,or_comm]
  · simp [f,h]

theorem length (x : Input) (m : Bhuj.Main) (v : Bool) :
    (run x m v).length ≤ 2 ∧ (run x m v ≠ [] ↔ Ready x m) := by
  by_cases h : Ready x m
  · cases v <;> simp [words x m _ h,predicted,h]
  · simp [rejected x m v h,h]

def exampleInput := { GatiLyap.sample "pra" with agent := 7, mainAgent := 7 }

theorem controls :
    run exampleInput Lyap.main false = [(.lyap,"prakṛtya vrajati")] ∧
    run exampleInput Lyap.main true = [(.ktva,"prakṛtvā vrajati"),(.lyap,"prakṛtya vrajati")] ∧
    run (GatiLyap.sample "pra") Lyap.main false = [] ∧
    run {exampleInput with mainPhase := 4} Lyap.main true = [] ∧
    run {exampleInput with finite := [2]} Lyap.main false = [] := by
  decide +kernel

end Panini.Whole.Prakrtya
