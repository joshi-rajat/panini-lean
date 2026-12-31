import Panini.Whole.RecitalShort
import Panini.Certified.Sandhi
import Panini.Certified.Interpretation
import Panini.Certified.LexicalChanges
import Panini.Certified.Opening
import Panini.Certified.VowelJunctions

/-!
# Which glide replaces a vowel?

Use the shorter table to ask whether the input belongs to ik and to
recover the ordered yaṇ proposal set. Preserve the actual vowel when
comparing articulatory places. The output of this comparison is tested
against the independent correspondence table of Sandhi at 6.1.77.
The active comparison axis is place. For these four candidates there is
always a unique place winner. In particular v shares a labial component
with u. The remaining candidates do not share it.
-/

namespace Panini.Whole.TimedIk
open Certified Batch Interpretation
open Initial (Vowel)

def slice (p : Code) :=
  (Recital.short.take (Recital.moveCut (rowEnd p.2))).drop (Recital.short.idxOf p.1)

def inGroup (p : Code) (x : Sound) :=
  (slice p).any (fun src => Recital.expands src (Technical.phone x 2) (Recital.timeOf src))

-- connects: Panini.Whole.RecitalShort | Panini.Whole.RecitalFamily | lookup | Compare the shorter source list with literal membership before assigning the closest glide.
theorem lookup {p : Code} (h : p ∈ inventory) (x : Sound) :
    inGroup p x = true ↔ denote p x := by
  change inGroup p x = true ↔ _
  rw [inGroup,List.any_eq_true]
  change Recital.Reads Recital.short (Recital.short.idxOf p.1)
    (Recital.moveCut (rowEnd p.2)) (Technical.phone x 2) ↔ _
  rw [Recital.member_eq,Recital.computed p h]
  have a := Recital.avoids x
  have b := Recital.exchange (x := x) h (Recital.normalized x).symm
  simpa [Recital.removeLiquid,Technical.phone,a,denote] using b.symm

def places : Initial.Place → List Place
  | .throat => [.guttural]
  | .palate => [.palatal]
  | .retroflex => [.retroflex]
  | .dental => [.dental]
  | .lips => [.labial]
  | .dentalLips => [.dental,.labial]
  | .throatPalate => [.guttural,.palatal]
  | .throatLips => [.guttural,.labial]

def profile (x : Sound) : Profile :=
  ⟨String.singleton (B165.letter x),places (Initial.place x),[]⟩

def glides := slice (.y,6)

theorem offered : glides = [Sound.y,.v,.r,.l] := by decide +kernel

def contest (src dst : Sound) : Contest :=
  ⟨profile src,glides.map profile,profile dst⟩

def winners (src : Sound) :=
  if inGroup (.i,2) src then glides.filter (fun dst => nearest (contest src dst)) else []

-- connects: Panini.Certified.Interpretation | Panini.Whole.RecitalShort | closest | Derive the surviving candidates from place profiles of the original sounds.
theorem closest (src dst : Sound) :
    dst ∈ winners src ↔ denote (.i,2) src ∧ dst ∈ glides ∧ best (contest src dst) := by
  have h : (.i,2) ∈ inventory := by decide
  unfold winners
  by_cases m : inGroup (.i,2) src = true
  · simp [m,(lookup h _).mp m,exactClosest.iff_spec]
  · simp [m,mt (lookup h _).mpr m]

def glide : Sound → Sound
  | .i => .y
  | .u => .v
  | .«ṛ» => .r
  | .«ḷ» => .l
  | x => x

theorem single {src : Sound} (h : denote (.i,2) src) : winners src = [glide src] := by
  have mem : (.i,2) ∈ inventory := by decide
  rw [winners,if_pos ((lookup mem _).mpr h),offered]
  rw [denote,decode_iK] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

theorem winner {src : Sound} (h : denote (.i,2) src) :
    ∀ dst ∈ glides, best (contest src dst) ↔ dst = glide src := by
  intro dst hd
  have t := closest src dst
  simpa [single h,h,hd] using t.symm

end Panini.Whole.TimedIk
