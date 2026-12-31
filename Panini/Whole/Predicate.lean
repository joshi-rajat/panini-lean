import Panini.Whole.Frame

/-!
# The same reading determines the finite branch

The reference gives an explicit third-person agreement slot, series and
stem sign before any boundary operation. It uses Personal.finish to
describe the internal record. The final text is compared separately
with the six finite forms in Clause.
-/

namespace Panini.Whole.Frame
open Batch Grammar Derivation Personal
open Clause (Reading governs finite)
open B063 (Count)
open VerbalStem (Branch)

def column : Count → B018.Vacana
  | .sg => .eka | .du => .dvi | .pl => .bahu

def series : Roles.Voice → B018.Pada
  | .active => .parasmai | .passive => .atmane

def sign : Roles.Voice → B035.Affix
  | .active => .shap | .passive => .yak

def expected (r : Reading) : Branch :=
  let a : Agreement := ⟨.prathama,column (governs r)⟩
  let p := match r.voice with
    | .active => Plan.mk a (.cooking .parasmai false)
    | .passive => middlePlan a
  ⟨finish .lat p (series r.voice),⟨"pac".data,sign r.voice,[]⟩⟩

def verbs (r : Reading) := VerbalStem.derive .lat (Clause.request r)

theorem one_verb (r : Reading) : verbs r = [expected r] := by
  rcases r with ⟨v,a,p⟩
  cases v <;> cases a <;> cases p <;> rfl

theorem one_text (r : Reading) :
    VerbalStem.render (expected r) = finite r.voice (governs r) := by
  have h := Clause.predicate_exact r
  change (verbs r).map VerbalStem.render = _ at h
  simpa only [one_verb,List.map_singleton,List.singleton_inj] using h

-- connects: Panini.Grammar.Personal | Panini.Derivation.VerbalStem | controls | Recover the controller's number, series, person and verb class sign from the same complete finite record.
theorem controls (r : Reading) (v : Branch) (hv : v ∈ verbs r) :
    B018.padaAt v.ending.index = series r.voice ∧
    B018.personAt v.ending.index = .prathama ∧
    B018.numberAt v.ending.index.val = column (governs r) ∧
    v.stem.sign = sign r.voice ∧
    v.ending.assigned.affix.map B061.Ending.citation =
      some (B018.tingNames.get v.ending.index) := by
  rw [one_verb, List.mem_singleton] at hv
  subst v
  rcases r with ⟨v,a,p⟩
  cases v <;> cases a <;> cases p <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.Frame
