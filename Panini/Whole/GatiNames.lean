import Panini.Whole.GatiDecisions

/-!
# A witness for the inherited nipāta label

Record introductions that suffice for the label, all tied to the
current token. For a karmapravacanīya the prādi occurrence itself
already supplies an independent witness, including when the later
heading no longer introduces nipāta.
-/

namespace Panini.Whole.Gati
open Batch Certified.Particles
open Certified.Designations (ParticleName IntroducedHere NipataLaw inheritName exactParticle)

def code (x : Site) : Rule → Nat
  | .becoming => 14061
  | .echo => 14062
  | .respect => 14063
  | .alam => 14064
  | .antar => 14065
  | .desire => 14066
  | .puras => 14067
  | .astam => 14068
  | .accha => 14069
  | .adas => 14070
  | .tiras => if x.action.root = .krn then 14072 else 14071
  | .strength => 14073
  | .inner => 14075
  | .place => 14076
  | .marriage => 14077
  | .binding => 14078
  | .analogy => 14079

theorem in_range (x : Site) (r : Rule) : 14056 < code x r ∧ code x r ≤ 14079 := by
  cases r <;> simp [code]
  split <;> decide

def introductions (x : Site) : Result → List Nat
  | .gati =>
      (sources (request x) true).map (code x) ++ if newState x then [14074] else []
  | .preverb => [14058,14059,14060]
  | .particle | .kp =>
      (if Stack.registered x.action (token x) then [14058] else []) ++
      (if cadiCheck x then [14057] else [])
  | .plain => []

def prior : Result → List ParticleName
  | .gati => [.gati]
  | .preverb => [.upasarga,.gati]
  | .kp => [.karmapravacaniya]
  | _ => []

def labels (r : Result) :=
  if r = .plain then [] else ParticleName.nipata :: prior r

def record (x : Site) (i : Nat) (r : Result) : Certified.Designations.Particle :=
  ⟨i,(introductions x r).map (·,i),prior r,labels r⟩

theorem here {x : Site} {i : Nat} {r : Result} {k : Nat}
    (p : k ∈ introductions x r) (b : 14056 < k ∧ k ≤ 14079) :
    IntroducedHere (record x i r) := by
  refine ⟨k,List.mem_map.mpr ⟨k,p,rfl⟩,b.1,by omega,?_⟩
  simp
  omega

theorem membership {x : Site} (h : Named x) : Stack.Member (token x) := by
  obtain ⟨p,j,k,_⟩ := h
  exact ⟨k ▸ Stack.listed j,p⟩

theorem evidence {x : Site} (i : Nat) {r : Result} (p : Legal x r) (h : r ≠ .plain) :
    IntroducedHere (record x i r) := by
  cases r with
  | plain => contradiction
  | preverb => exact here (k := 14060) (by simp [introductions]) (by decide)
  | kp =>
    have u := (Stack.registered_iff x.action _).mpr (membership p)
    exact here (k := 14058) (by simp [introductions,u]) (by decide)
  | gati =>
    rcases p.2.2 with ⟨k,j⟩|t
    · exact here (List.mem_append_left _ (List.mem_map.mpr
        ⟨k,(sources_iff ..).mpr j,rfl⟩)) (in_range x k)
    · have m := (optional _).mpr t
      exact here (k := 14074) (by simp [introductions,m]) (by decide)
  | particle =>
    rcases p.2.2.2 with m|j
    · have u := (Stack.registered_iff x.action _).mpr m
      exact here (k := 14058) (by simp [introductions,u]) (by decide)
    · have u := (cadi_iff _).mpr j
      exact here (k := 14057) (by simp [introductions,u]) (by decide)

-- connects: Panini.Certified.Designations | Panini.Whole.GatiDecisions | inheritance | Every positive label set has an introduction for this same token within the scope of the nipāta heading.
theorem inheritance {x : Site} (i : Nat) {r : Result} (p : Legal x r) :
    inheritName (record x i r) = true ↔ r ≠ .plain := by
  rw [exactParticle.iff_spec,NipataLaw]
  constructor
  · rintro ⟨⟨_,j,_⟩,_⟩ rfl
    simp [record,introductions] at j
  · intro h
    exact ⟨evidence i p h,fun n => by simp [record,labels,h]⟩

def checked (x : Site) (i : Nat) (v : Bool) :=
  let r := decode x v
  permit x v && (r == .plain || inheritName (record x i r))

theorem checked_iff (x : Site) (i : Nat) (v : Bool) :
    checked x i v = true ↔ Eligible x v := by
  simp only [checked,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,permit_iff]
  exact ⟨And.left,fun h => ⟨h,(Classical.em _).imp_right (inheritance i (resolves _ _ h).1).mpr⟩⟩

end Panini.Whole.Gati
