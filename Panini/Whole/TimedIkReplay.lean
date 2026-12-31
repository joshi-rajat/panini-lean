import Panini.Whole.TimedIkChoice

/-!
# Relating lookup to the two competing prescriptions

Retain the exact glide proposed by place even when a later rule
displaces it. Read both the input and the proposal from the original
sound series and check the resulting history by the local rules.
-/

namespace Panini.Whole.TimedIk
open Certified Batch B126
open Initial (Vowel)

def Listed (p : Code) (x : Sound) :=
  Technical.rangeSpec (Recital.query p (Recital.closing p) x)

theorem listed_iff {p : Code} (h : p ∈ inventory) (x : Sound) :
    Listed p x ↔ denote p x := by
  simp [Listed,Recital.exact h]

def Offered (x : Left) (z : Vowel) (dst : Sound) :=
  Listed (.i,2) x.vowel.base ∧ Listed (.a,4) z.base ∧ Listed (.y,6) dst ∧
    Interpretation.best (contest x.vowel.base dst)

-- connects: Panini.Whole.Recital | Panini.Whole.TimedIkPlace | offer | A licensed glide is the unique nearest member of the original yaṇ range for this pair of vowels.
theorem offer (x : Left) (z : Vowel) (dst : Sound) :
    Offered x z dst ↔ dst = winning x := by
  have m : glides = decode .y 6 := offered.trans «decode_yaṆ».symm
  rw [Offered,listed_iff (by decide : (.i,2) ∈ inventory),
    listed_iff (by decide : (.a,4) ∈ inventory),listed_iff (by decide : (.y,6) ∈ inventory),
    and_iff_right (ik x),and_iff_right (Initial.base_mem_aC z)]
  have eq : denote (.y,6) dst ↔ dst ∈ glides := by rw [m]
  rw [eq,picked]
  constructor
  · rintro ⟨a,b⟩
    exact (winner (ik x) dst a).mp b
  · rintro rfl
    have a : glide x.vowel.base ∈ glides := by rw [offered]; cases x <;> decide
    exact ⟨a,(winner (ik x) _ a).mpr rfl⟩

def sameFamily (x : Left) (z : Vowel) :=
  Opening.comparable (true,x.vowel.base,z.base)

theorem family_iff (x : Left) (z : Vowel) :
    sameFamily x z = true ↔ together x z = true := by
  rw [sameFamily,Opening.exactKin.iff_spec]
  cases x <;> cases z <;> decide +kernel

structure History where
  proposal : Sound
  cause : Cause
  emitted : Form
  deriving DecidableEq, Repr

def replay (t : Timing) (x : Left) (z : Vowel) : Option History :=
  (run t x z).map fun r => ⟨winning x,r.1,r.2⟩

def Valid (t : Timing) (x : Left) (z : Vowel) (h : History) :=
  Offered x z h.proposal ∧ Permit t x z h.cause h.emitted ∧
    (h.cause = .length ↔ sameFamily x z = true)

theorem decides {t : Timing} {x : Left} {z : Vowel} {d : Cause} {w : Form}
    (h : Permit t x z d w) : d = .length ↔ sameFamily x z = true := by
  have e := (license x z d w).mpr h.2
  rw [family_iff]
  cases d <;> cases k : together x z <;> simp [selected,k] at e ⊢

-- connects: Panini.Certified.Opening | Panini.Whole.TimedIkChoice | replay_iff | Check the displaced suggestion as well as the emitted span using the independent homogeneity test.
theorem replay_iff (t : Timing) (x : Left) (z : Vowel) (h : History) :
    replay t x z = some h ↔ Valid t x z h := by
  rcases h with ⟨dst,d,w⟩
  simp only [replay,Valid,offer]
  constructor
  · cases e : run t x z with
    | none => simp
    | some r =>
      rcases r with ⟨a,b⟩
      intro k
      have f : History.mk (winning x) a b = ⟨dst,d,w⟩ := Option.some.inj k
      cases f
      have p := (sound_complete ..).mp e
      exact ⟨rfl,p,decides p⟩
  · rintro ⟨rfl,h,_⟩
    rw [(sound_complete ..).mpr h]
    rfl

end Panini.Whole.TimedIk
