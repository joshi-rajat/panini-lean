import Panini.Whole.RajanLive

/-!
# From the royal relation through the full ordinary nominal ending

The head supplies gender, case and population. These are properties
of what the adjective agrees with, not of the genitive rājan.
No feminine, vocative, comparison, accent or further derivation.
-/

namespace Panini.Whole.Rajan
open Certified Grammar Batch
open OriginSense (Frame)

structure Input where
  source : Frame
  gender : Paradigm.Gender
  cas : B063.Case
  count : Nat

def head (i : Input) (s : String) : Nominal.Request :=
  ⟨s,i.gender,i.cas,i.count⟩

def run (i : Input) :=
  (build i.source).toList.flatMap fun s => (Nominal.grammar false).run (head i s)

def Derives (i : Input) (h : Nominal.History) (w : String) :=
  Domain i.source ∧ Nominal.Licenses (head i "rājakīya") h w

-- connects: Panini.Whole.RajanLive | Panini.Whole.Nominal | sound_complete | The linked genitive and the living k produce exactly the complete ordinary nominal histories of rājakīya.
theorem sound_complete (i : Input) (h : Nominal.History) (w : String) :
    (h,w) ∈ run i ↔ Derives i h w := by
  simp [run,Derives,built,Nominal.sound_complete,and_assoc]

theorem total (i : Input) : run i ≠ [] ↔ Domain i.source ∧ 0 < i.count := by
  have ok : Nominal.Domain (head i "rājakīya") ↔ 0 < i.count := by
    exact ⟨And.right,fun n => ⟨⟨"rājakīy",(Nominal.parse_iff "rājakīya" "rājakīy").mp (by decide +kernel)⟩,n⟩⟩
  by_cases d : Domain i.source
  · have h := (built i.source "rājakīya").mpr ⟨d,rfl⟩
    simp [run,h,d,Nominal.total_iff,ok]
  · have h : build i.source = none := by
      cases e : build i.source with
      | none => rfl
      | some s => exact False.elim (d ((built ..).mp e).1)
    simp [run,h,d]

def king : Frame := {stem := "rAjan",relation := .remaining .gen,role := .gen}

def sample (f : Frame) (n : Nat) :=
  (run ⟨f,.neuter,.nom,n⟩).map Prod.snd

theorem controls :
    sample king 1 = ["rājakīyam"] ∧ sample king 2 = ["rājakīye"] ∧
    sample king 3 = ["rājakīyāni"] ∧ sample king 0 = [] ∧
    sample {king with role := .loc} 1 = [] ∧
    sample {king with links := [(2,1)]} 1 = [] ∧
    sample {king with stem := "rAjak"} 1 = [] := by decide +kernel

end Panini.Whole.Rajan
