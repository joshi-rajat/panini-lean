import Panini.Whole.LocalWitness
import Panini.Whole.Agreement
import Panini.Whole.Bhu
import Panini.Whole.Counts

/-!
# Local certificates along complete histories

The verbal checks inspect the marked slot, before later substitutions.
The two nouns inside the clause stop before pause. The isolated noun
uses a different final check that includes its pause alternatives.
-/

namespace Panini.Whole
open Batch Grammar Derivation

namespace Evidence
open Nominal Construction
variable {I : Type} (p : Cases.Test I)

def accepts (i : Input I) (cn : Paradigm.Cell) (x : Request) :=
  (Integration.Retroflex.base? i.stem).isSome &&
    (Integration.NumberCase.number? i.count == some cn.2) &&
    p.accept (Cases.canonical i.context cn.2 cn.1) && (x == i.request cn.1)

theorem accepts_iff (i : Input I) (cn : Paradigm.Cell) (x : Request) :
    accepts p i cn x = true ↔ p.plan.Selects i cn x := by
  simp only [accepts,Construction.Selects,Bool.and_eq_true,beq_iff_eq,
    Option.isSome_iff_exists,parse_iff,column,p.agrees,and_assoc]
  rfl

def checkPath (s : Bool) (i : Input I) (t : Path) (w : String) :=
  accepts p i t.1 t.2.1 && replay s t.2.1 t.2.2 w

theorem path_iff (s : Bool) (i : Input I) (t : Path) (w : String) :
    checkPath p s i t w = true ↔ (t,w) ∈ (p.plan.derive s).run i := by
  rw [checkPath,Bool.and_eq_true,accepts_iff,validates,sound_complete,history_iff]

def prefixOK (s : Bool) (i : Input I) (t : Before) (z : Tail) :=
  let a := t.2.2.2.1
  accepts p i t.1 t.2.1 && (produce t.2.1 == some (t.2.2.1,a)) &&
    (a.suffix == B063.sup a.cas a.num) && approve s a t.2.2.2.2 &&
    (z == (⟨a.base,underlying a.gender a.cas a.num⟩ : Tail))

theorem prefix_iff (s : Bool) (i : Input I) (t : Before) (z : Tail) :
    prefixOK p s i t z = true ↔ (t,z) ∈ (p.plan.before s).run i := by
  have a : produce t.2.1 = some (t.2.2.1,t.2.2.2.1) ↔
      Attached t.2.1 t.2.2.1 t.2.2.2.1 := by
    rw [← attached_iff,Option.mem_toList,Option.mem_def]
  simp only [prefixOK,Bool.and_eq_true,beq_iff_eq,accepts_iff,a,approve_iff,
    before_iff,Resolved,selection_iff s,and_assoc]

theorem controls :
    let x : Request := ⟨"phala",.neuter,.instr,4⟩
    replay true x (witness 8 .replace "ais") "phalaiḥ" = true ∧
    replay true x (witness 7 .replace "ais") "phalaiḥ" = false ∧
    replay true x (witness 8 .raise "ais") "phalaiḥ" = false ∧
    replay true x (witness 8 .replace "ebhis") "phalaiḥ" = false ∧
    replay true x (witness 8 .replace "ais") "phalebhiḥ" = false := by
  simp only [agrees]
  exact forged_histories
end Evidence

namespace Origin
open Certified Bhavanti Rewriting
open Markers (thirdPlural)

def EvidenceFor (x : Request) (r : Markers.Reading) :=
  Listed x.dictionary ∧ r = log ∧
    Agreement.CertifiedChoice (party x) x.associate r.series
      ⟨.prathama,.bahu,2,r.text⟩ ∧
    AgreementEndings.assignment ⟨cell thirdPlural r.series,r.text⟩ ∧
    Absolutives.SarvaSpec designation ∧
    PastStems.Sap (PastStems.trial (stem r.text) .sap) ∧
    B035.vikarana .bhvadi "bhū" none .ordinary (.sarva .kartari) =
      [B035.suffixed "bhū" .shap]

theorem admission (x : Request) (r : Markers.Reading) :
    EvidenceFor x r ↔ Domain x ∧ r = log := by
  unfold EvidenceFor Domain
  rw [← person]
  constructor
  · rintro ⟨d,rfl,c,_⟩
    exact ⟨⟨d,((Agreement.controls _ _ _ _).mp c).1⟩,rfl⟩
  · rintro ⟨⟨d,h⟩,rfl⟩
    exact ⟨d,rfl,(Agreement.controls _ _ _ _).mpr ⟨h,rfl⟩,material⟩

-- connects: Panini.Whole.Agreement | Panini.Whole.Bhu | Origin.certified | Tie third plural, the actual raw count and pronoun, the marked jhi and the class sign to each path on the visible pieces.
theorem certified (g : Gate) (p : Score) (x : Request) (r : Markers.Reading) (s : Stage)
    (a : Path) (z : Pieces) (w : String) :
    ((r,s,a,z),w) ∈ (grammar g p).run x ↔ EvidenceFor x r ∧ s = .start ∧
      (visible g p).Complete ["BU","a","Ji"] a z ∧ Spells z w := by
  rw [full,admission,and_assoc]

end Origin

namespace Frame
open Clause (Reading governs)
open VerbalStem (Branch)

def controller (x : Counts) : Personal.Party :=
  match x.voice with
  | .active => ⟨1,x.boys⟩
  | .passive => ⟨2,x.fruit⟩

def observed (v : Branch) : Agreement.Ending :=
  let e := v.ending
  ⟨B018.personAt e.index,B018.numberAt e.index.val,e.index,
    (e.assigned.affix.map B061.Ending.citation).getD ""⟩

theorem read_verb (r : Reading) :
    observed (expected r) = Agreement.make (series r.voice) .prathama (column (governs r)) := by
  rcases r with ⟨v,a,p⟩
  cases v <;> cases a <;> cases p <;> rfl

theorem controller_iff (x : Counts) (r : Reading) :
    Agreement.CertifiedChoice (controller x) none (series r.voice) (observed (expected r)) ↔
      Nominal.Numbered (controller x).count (governs r) := by
  rw [read_verb,Agreement.controls]
  simp only [Agreement.make,Personal.controller_iff,B018.agree,true_and,and_true]
  cases governs r <;> rfl

def remaining (x : Counts) (r : Reading) :=
  match x.voice with
  | .active => Nominal.Numbered x.fruit r.fruit
  | .passive => Nominal.Numbered x.boys r.cooks

def Backed (x : Counts) (r : Reading) (h : Record) :=
  r.voice = x.voice ∧ remaining x r ∧ h.verb = expected r ∧
    Agreement.CertifiedChoice (controller x) none (series r.voice) (observed h.verb)

theorem backed_iff (x : Counts) (r : Reading) (h : Record) :
    Backed x r h ↔ ReadingOf x r ∧ h.verb = expected r := by
  by_cases hv : r.voice = x.voice
  · by_cases he : h.verb = expected r
    · rw [Backed,he,controller_iff _ _,ReadingOf,Clause.governs,hv]
      cases hx : x.voice <;> simp [controller,remaining,and_comm,hx]
    · simp [Backed,ReadingOf,he]
  · simp [Backed,ReadingOf,hv]

def checkedNoun (s : Bool) (i : Construction.Input Certified.CaseAssignment.Argument)
    (t : Limb) := Evidence.prefixOK Arguments.simple s i t.1 t.2

theorem checked_iff (s : Bool) (i : Construction.Input Certified.CaseAssignment.Argument)
    (t : Limb) : checkedNoun s i t = true ↔ Proper i t :=
  (Evidence.prefix_iff _ _ _ _ _).trans (proper_iff s _ _)

-- connects: Panini.Whole.Agreement | Panini.Whole.Counts | Frame.certified | The controller's original cardinality is tested at the actual verb occurrence, alongside the other participant and the two case histories.
-- connects: Panini.Whole.LocalWitness | Panini.Whole.Sentence | Frame.certified | Validate both nouns before the junction, retaining their distinct case proposals and intermediate suffix decisions.
theorem certified (s : Bool) (x : Counts) (r : Reading) (h : Record) (w : String) :
    (((),r,h),w) ∈ (joined s).run x ↔
      Backed x r h ∧ checkedNoun s (boys r) h.agent = true ∧
      checkedNoun s (fruit r) h.patient = true ∧ w ∈ Clause.spellings r := by
  rw [full,backed_iff,checked_iff,checked_iff,Licensed]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨⟨a,d⟩,b,c,e⟩,fun ⟨⟨a,d⟩,b,c,e⟩ => ⟨a,b,c,d,e⟩⟩

end Frame
end Panini.Whole
