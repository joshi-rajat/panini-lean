import Panini.Whole.NityaCopy
import Panini.Certified.Sandhi
import Panini.Grammar.Visarga

/-!
# Vowels before the next copy or an outer t

The last vowel is i or e. At these two junctions a consonant
intervenes before the next vowel. Prove exclusion of the two
default vowel changes for every proposed replacement.
-/

namespace Panini.Whole.Nitya
open Batch Certified Sandhi
open Grammar.Visarga (iast)
open B018 (Pada)

def onset (r : Root) : Sound := if r = .cook then .p else .j
def vowel (p : Pada) : Sound := if p = .parasmai then .i else .e

def Quiet (a b : String) (lhs rhs : Sound) :=
  a.toList.getLast? = (iast lhs).toList.getLast? ∧
  b.toList.head? = (iast rhs).toList.head? ∧
  ∀ z, ¬ BeforeVowel yanRows ⟨basic lhs,basic rhs,true,z⟩ ∧
       ¬ BeforeVowel ecRows ⟨basic lhs,basic rhs,true,z⟩

theorem quiet (lhs rhs : Sound) (h : ac (basic rhs) = false) (z : List Letter) :
    ¬ BeforeVowel yanRows ⟨basic lhs,basic rhs,true,z⟩ ∧
    ¬ BeforeVowel ecRows ⟨basic lhs,basic rhs,true,z⟩ := by
  rw [← exactGlide.iff_spec,← exactExpansion.iff_spec]
  simp [beforeVowel,replaceFirst,test,h]

def Stable (r : Root) (p : Pada) (d : List String) :=
  Quiet (word r p) (word r p) (vowel p) (onset r) ∧
   ∀ s ∈ d, Quiet (word r p) s (vowel p) .t

theorem stable (r : Root) (p : Pada) (q : Option Scale) : Stable r p (outer q) := by
  have e : (word r p).toList.getLast? = (iast (vowel p)).toList.getLast? := by
    cases r <;> cases p <;> rfl
  refine ⟨⟨e,?_,quiet _ _ ?_⟩,fun s hs => ⟨e,?_,quiet _ _ rfl⟩⟩
  · cases r <;> cases p <;> rfl
  · cases r <;> rfl
  · cases q with
    | none => contradiction
    | some b =>
      rw [List.mem_singleton.mp hs]
      cases b.frame <;> rfl

end Panini.Whole.Nitya
