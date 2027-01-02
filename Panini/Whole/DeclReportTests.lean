import Panini.Whole.DeclAdjacent
import Panini.Whole.DeclFixedTests

/-!
# Can a richer yes-or-no test save a fixed question?

A question supplies one linked input. It gets one bit computed from
the entire set of grammatical reports on that input. The computation
may use the input and any additional fixed data. It cannot look at the
hidden setting directly, pool multiple inputs in one question, or use
the enumeration order. Even this larger class needs seven fixed bits.
-/

namespace Panini.Whole.DeclReportTests
open DeclIntervention (Setting Question strict answer)
open DeclChain (Report)
open DeclScopeChoice (key)
open DeclFixedTests (Binary.Split live live_iff)

structure Test where
  input : Question
  bit : List Report → Bool
  congruent : ∀ rs ts, (∀ r, r ∈ rs ↔ r ∈ ts) → bit rs = bit ts

def reports (h : Setting) (w : Question) :=
  DeclIntervention.read h.order h.policy w.input w.scene w.rest

def ask (h : Setting) (t : Test) := t.bit (reports h t.input)

def active (t : Test) := live t.input

theorem separation : DeclFixedTests.Binary.Split ask active := by
  constructor
  · intro t k x y
    apply t.congruent
    intro r
    have impossible (z : DeclOrders.Rank) (m : r ∈ reports ⟨z,strict⟩ t.input) : False :=
      k ((live_iff t.input).mpr ⟨z,(DeclIntervention.yes ..).mpr ⟨r,m⟩⟩)
    exact ⟨fun a => False.elim (impossible x a),fun b => False.elim (impossible y b)⟩
  · intro t k g d
    obtain ⟨x,h⟩ := (live_iff t.input).mp k
    obtain ⟨_,m⟩ := (DeclIntervention.yes ..).mp h
    apply t.congruent
    intro r
    exact ⟨fun a => DeclScopeChoice.move m a,fun b => DeclScopeChoice.move m b⟩

abbrev Identifies := DeclFixedTests.Binary.Identifies ask

-- connects: Panini.Whole.DeclScopeChoice | Panini.Whole.DeclFixedTests | lower | The split between priority and lexical tests persists for every binary property of one set of reports.
theorem lower {ts : List Test} (h : Identifies ts) : 7 ≤ ts.length :=
  DeclFixedTests.Binary.lower ask active separation h

def existsTest (w : Question) (p : Report → Bool) : Test where
  input := w
  bit rs := rs.any p
  congruent rs ts m := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,m]

def plain (w : Question) := existsTest w (fun _ => true)

theorem original (h : Setting) (w : Question) : ask h (plain w) = answer h w := by
  apply Bool.eq_iff_iff.mpr
  simp only [ask,plain,existsTest,reports,List.any_eq_true,and_true,DeclIntervention.yes]

theorem upper : ∃ ts, Identifies ts ∧ ts.length = 7 := by
  refine ⟨DeclFixedTests.fixed.map plain,?_,by rw [List.length_map,DeclFixedTests.length]⟩
  intro h t eq
  apply DeclFixedTests.upper h t
  intro w m
  rw [← original,← original]
  exact eq _ (List.mem_map_of_mem m)

theorem classify (h t : Setting) : (∀ w : Test, ask h w = ask t w) ↔ key h = key t := by
  constructor
  · intro a
    apply (DeclAdaptive.classify h t).mp
    intro w
    rw [← original,← original,a]
  · intro e w
    have same : reports h w.input = reports t w.input := by
      apply List.ext_getElem?
      intro j
      unfold reports
      rw [← (DeclIntervention.correct ..).2,← (DeclIntervention.correct ..).2,
        DeclScopeChoice.identical e w.input]
    exact congrArg w.bit same

def pitch (q : DeclInfer.Input) (s : DeclChain.Scene) (ts : List DeclAdjacent.Step) :=
  existsTest ⟨q,s,ts.map Prod.snd⟩ fun r => DeclAdjacent.check q.vedic s r.1.2.2 ts r.2

theorem catalog (q : DeclInfer.Input) (b : Bool) (s : DeclChain.Scene)
    (ts : List DeclAdjacent.Step) :
    ask (DeclPitchReport.catalog b) (pitch q s ts) =
      ((DeclAdjacent.build q b s ts).1 != 0) := by
  have eq : reports (DeclPitchReport.catalog b) ⟨q,s,ts.map Prod.snd⟩ =
      DeclChain.read q b s (ts.map Prod.snd) := by
    apply List.ext_getElem?
    intro j
    simp only [reports,DeclPitchReport.catalog,← (DeclIntervention.correct ..).2,
      DeclIntervention.original,DeclJointPath.catalog_eq,(DeclChainIndex.correct ..).2]
  apply Bool.eq_iff_iff.mpr
  simp only [ask,pitch,existsTest,eq,List.any_eq_true,bne_iff_ne,
    (DeclAdjacent.correct ..).1,DeclAdjacent.selection,ne_eq,List.length_eq_zero_iff]
  constructor
  · rintro ⟨r,m,h⟩
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨m,h⟩)
  · intro ne
    obtain ⟨r,m⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨r,List.mem_filter.mp m⟩

end Panini.Whole.DeclReportTests
