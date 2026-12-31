import Panini.Whole.VipsaCoverage
import Panini.Whole.PrePause
import Panini.Whole.NearSoft

/-!
# The singular used for each member of a larger set

We take one referent at a time. Ordinary masculine subject and
predicate adjective with intrinsic content only. Use the same
1.4.21–22 and 2.3.46 tests for each. The adjective will be at
pause, the first two words will be joined to what follows.
-/

namespace Panini.Whole.Vipsa
open Batch Certified Integration Nominal
open B063 (Case Count)
open Construction
open CaseOptions (Content)

def plain : Construction (List Content) :=
  (Cases.localRule CaseOptions.exactPlain).plan

def one (s : String) : Input (List Content) := ⟨Arguments.intrinsic,s,.masc,1⟩

theorem row (s : String) (c : Case) (n : Count) :
    plain.permits (one s).context n c ↔ c = .nom := by
  change CaseOptions.plainSpec (Cases.canonical Arguments.intrinsic n c) ↔ _
  simp [CaseOptions.plainSpec,Arguments.intrinsic,Cases.reads_iff]
  intro _
  simp [Cases.canonical]

theorem rows (s : String) (n : Count) :
    plain.rows (one s).context (Grammar.Roles.nominalCount n) = [.nom] := by
  cases n <;> rfl

def BeforeWord (s : String) (h : Before) (z : Tail) :=
  plain.Selects (one s) h.1 h.2.1 ∧ Attached h.2.1 h.2.2.1 h.2.2.2.1 ∧
    Resolved h.2.2.2.1 h.2.2.2.2 z

theorem singular {s h z} (a : BeforeWord s h z) :
    h.1 = (.nom,.sg) ∧ h.2.2.2.1.suffix = "su" ∧ BaseOf s z.base ∧ z.text = "as" := by
  obtain ⟨⟨c,n⟩,x,j,y,r⟩ := h
  obtain ⟨⟨_,k,p,g⟩,⟨b,m,f,l,_,e⟩,_,_,w⟩ := a
  simp only at k p g f l e w
  subst x
  obtain rfl := (row ..).mp p
  obtain rfl := Construction.number_unique k l
  have eq : n = .sg := Construction.number_unique k (show Numbered 1 .sg from rfl)
  subst n y z
  exact ⟨rfl,rfl,f,rfl⟩

theorem subject (a : Bool) (s b : String) (k : BaseOf s b) :
    (plain.before a).outputs (one s) = [⟨b,"as"⟩] := by
  rw [before_outputs _ _ _ b .sg k (by rfl),rows]
  rfl

theorem predicate (a : Bool) (s b : String) (k : BaseOf s b) :
    (plain.derive a).outputs (one s) = [b ++ "aḥ"] := by
  rw [Construction.derive,Pass.outputs_chain]
  change ((Construction.select plain (one s)).map Prod.snd).flatMap _ = _
  have j : Construction.select plain (one s) =
      [((.nom,.sg),(one s).request .nom)] := by
    simp [Construction.select,one,(parse_iff ..).mpr k]
    rfl
  rw [j]
  simp only [List.map_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    agreement]
  simp [Input.request,one,Grammar.Paradigm.derive?,(parse_iff ..).mpr k]
  change Grammar.Paradigm.forms b .masc .nom .sg = _
  unfold Grammar.Paradigm.forms
  cases (Retroflex.nasalAfter b == 'R') <;> rfl

end Panini.Whole.Vipsa
