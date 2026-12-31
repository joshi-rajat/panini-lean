import Panini.Whole.EchoPair
import Panini.Certified.VowelJunctions
import Panini.Certified.Sibilants
import Panini.Certified.Consonants
import Panini.Certified.ConsonantChoice
import Panini.Batch.B181
import Panini.Batch.B132

/-!
# The internal boundary created by 8.1.6

Work with SLP1, with M for anusvāra. "Apart" records the two
pre-sandhi tokens as separately scanned. "Joined" checks selected
effects internal to the repeated particle. Both outer boundaries
are already scanned and are held fixed.
-/

namespace Panini.Whole.Verse
open Batch Certified
open VowelJunctions (Fusion Single Shared Asiddha)

inductive Particle where
  | pra | sam | upa | ud
  deriving DecidableEq, Repr

def key : Particle → String
  | .pra => "pra" | .sam => "sam" | .upa => "upa" | .ud => "ud"

def pieces : Particle → List String
  | .upa => ["u","pa"]
  | p => [key p]

def fusion : Fusion := ⟨⟨6,1,87⟩,⟨["u","p"],"a","u",["p","a"]⟩,"o",true⟩

open Sandhi in
def grade : Sandhi.Window := ⟨basic .a,basic .u,true,[basic .o]⟩

def fused : List String := fusion.joint.surface fusion.substitute
def prior := fusion.joint.source

def sides : VowelJunctions.Sharing :=
  ⟨fusion,.constituent,["u","p","o"],["o","p","a"],fused⟩

def coalesces :=
  Sandhi.basicGuna grade && VowelJunctions.mergeBoth ⟨fusion,fused⟩ &&
    VowelJunctions.share sides &&
    VowelJunctions.inspect ⟨fusion,.ordinary,.satva,prior⟩ &&
    VowelJunctions.inspect ⟨fusion,.ordinary,.tuk,prior⟩

def Coalesces :=
  Sandhi.Guna grade ∧ Single ⟨fusion,fused⟩ ∧ Shared sides ∧
    Asiddha ⟨fusion,.ordinary,.satva,prior⟩ ∧ Asiddha ⟨fusion,.ordinary,.tuk,prior⟩

theorem coalescence : coalesces = true ↔ Coalesces := by
  simp only [coalesces,Coalesces,Bool.and_eq_true,Sandhi.exactGuna.iff_spec,
    VowelJunctions.exactJoint.iff_spec,VowelJunctions.exactShare.iff_spec,
    VowelJunctions.exactInvisible.iff_spec,and_assoc]

theorem views :
    Coalesces ∧ String.join prior = "upaupa" ∧ String.join fused = "upopa" ∧
    String.join sides.left = "upo" ∧ String.join sides.right = "opa" :=
  ⟨coalescence.mp rfl,rfl,rfl,rfl,rfl⟩

open Sibilants in
def nasal : Sibilants.Contact := propose (lit .m) (lit .s) .anusvara

def nasalSite (s : B200.Segment) : Consonants.NasalSite :=
  ⟨.anusvara,.s,true,true,s⟩

theorem no_partner (s : B200.Segment) :
    ¬ Consonants.nasalSpec (nasalSite s) ∧ ¬ Consonants.wordNasalSpec (nasalSite s) := by
  rw [← Consonants.exactAnusvara.iff_spec,← Consonants.exactFinalAnusvara.iff_spec]
  have k : Consonants.nasalPaths (nasalSite s) = [] := rfl
  simp [Consonants.wordNasal,Consonants.nasalRun,k]

def voice : ConsonantChoice.Contact := {x := .d,right := [.u],out := .d}

def joined : Particle → String
  | .pra => "prapra" | .sam => "saMsam" | .upa => String.join fused | .ud => "udud"

def test : Particle → Bool
  | .pra => true
  | .sam => Sibilants.finalM nasal && (Consonants.nasalPaths (nasalSite .anusvara)).isEmpty
  | .upa => coalesces
  | .ud => ConsonantChoice.finalVoiced voice

def Boundary : Particle → Prop
  | .pra => True
  | .sam => Sibilants.FinalMSpec nasal ∧ ∀ s,
      ¬ Consonants.nasalSpec (nasalSite s) ∧ ¬ Consonants.wordNasalSpec (nasalSite s)
  | .upa => Coalesces
  | .ud => ConsonantChoice.FinalVoicedSpec voice

theorem correct (p : Particle) : test p = true ↔ Boundary p := by
  cases p with
  | pra => exact iff_of_true rfl trivial
  | sam =>
    rw [test,Bool.and_eq_true,and_iff_left (by rfl),Boundary,
      and_iff_left no_partner,Sibilants.exactFinalM.iff_spec]
  | upa => exact coalescence
  | ud => exact ConsonantChoice.exactFinalVoiced.iff_spec voice

theorem ready (p : Particle) : Boundary p := (correct p).mp (by cases p <;> rfl)

end Panini.Whole.Verse
