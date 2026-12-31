import Panini.Whole.EtiPrefix
import Panini.Certified.Sandhi
import Panini.Batch.B127

/-!
# At a + e, keep the lexical identity

Compare the special motion root with an ordinary e-initial root
under the same preverb. The phonological evidence is identical.
The winning joint span and the reason for it differ.
-/

namespace Panini.Whole.Eti
open Batch Certified Sandhi

def jointSite (z : List Letter) : Window := ⟨basic .a,basic .e,true,z⟩

def key (motion : Bool) : Head := if motion then .go else .other

def special (motion : Bool) (z : List Letter) : Trigger :=
  ⟨jointSite z,key motion,.other⟩

def usual (i : Nat) (b : Left) (motion : Bool) (z : List Letter) : EngVerb :=
  ⟨⟨jointSite z,.simple i,b.targets⟩,key motion⟩

theorem exception (motion : Bool) (z : List Letter) :
    SpecialGrade (special motion z) ↔ motion = true ∧ z = [basic .ai] := by
  rw [← exactThree.iff_spec]
  cases motion
  · change (false && [[basic .ai]].contains z) = true ↔ _
    simp
  · change [[basic .ai]].contains z = true ↔ _
    simp

theorem ordinary (i : Nat) (b : Left) (motion : Bool) (z : List Letter) :
    EngRoot (usual i b motion z) ↔ i ∈ b.targets ∧ motion = false ∧ z = [basic .e] := by
  have h : eng (basic .e) = true := by decide
  cases motion <;> simp [← exactEngRoot.iff_spec,engRoot,usual,key,test,jointSite,
    governs,h,show avarna (basic .a) = true from rfl]

def Route (i : Nat) (b : Left) (motion : Bool) (z : List Letter) :=
  SpecialGrade (special motion z) ∨ EngRoot (usual i b motion z)

theorem unique (i : Nat) (b : Left) (h : i ∈ b.targets) (motion : Bool) (z : List Letter) :
    Route i b motion z ↔ z = [basic (if motion then .ai else .e)] := by
  rw [Route,exception,ordinary]
  cases motion <;> simp [h]

theorem exclusive (i : Nat) (b : Left) (motion : Bool) (z w : List Letter) :
    SpecialGrade (special motion z) → ¬EngRoot (usual i b motion w) := by
  rw [exception,ordinary]
  rintro ⟨rfl,_⟩ ⟨_,h,_⟩
  contradiction

def join (b : Left) (v : String) :=
  if v.toList.head? = some 'e' then
    B127.realize b.front (.upasarga .short) .eti (String.mk v.toList.tail)
  else []

def output (b : Left) := b.front ++ "aiti"

def run (x : Request) (b : Left) :=
  if admit x && allowed x.prior.occurrence b then
    (core b.word).flatMap (join b)
  else []

def Licenses (x : Request) (b : Left) (w : String) :=
  Eligible x ∧ Short b.word ∧ x.prior.occurrence ∈ b.targets ∧ w = output b

theorem exact (x : Request) (b : Left) (w : String) :
    w ∈ run x b ↔ Licenses x b w := by
  have j : join b "eti" = [output b] := by
    change B127.realize b.front (.upasarga .short) .eti "ti" = _
    simp [B127.realize,B127.alternatives,B127.Junction.surface,output,String.join,String.append_assoc]
  rw [run]
  split
  · rename_i h
    obtain ⟨f,g,t⟩ := (show Eligible x ∧ Short b.word ∧ x.prior.occurrence ∈ b.targets by
      simpa only [Bool.and_eq_true,eligible,qualifies] using h)
    simp [Licenses,(form b.word).1,j,f,g,t]
  · rename_i h
    simp only [Bool.and_eq_true,eligible,qualifies] at h
    simp [Licenses]
    exact fun e s t _ => h ⟨e,s,t⟩

end Panini.Whole.Eti
