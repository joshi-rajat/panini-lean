import Panini.Whole.NayaSign
import Panini.Whole.RuFinish

/-!
# ne + a → naya, followed by two distinct histories

Check each proposed replacement at e+a. After the short a, imperative
hi disappears. The other selected ending sva remains.
-/

namespace Panini.Whole.Naya
open Batch Certified
open B018 (Pada)
open Sandhi (basic Letter)

def change (z : List Letter) : Sandhi.Window := ⟨basic .e,basic .a,true,z⟩
def expanded := B126.beforeVowel (.p .e) ++ [.p .a]

theorem junction (z : List Letter) :
    (Sandhi.BeforeVowel Sandhi.ecRows (change z) ↔
       z = expanded.map Letter.ordinary) ∧
    ¬ Sandhi.BeforeVowel Sandhi.yanRows (change z) := by
  rw [← Sandhi.exactExpansion.iff_spec,← Sandhi.exactGlide.iff_spec]
  change ((true && true && [expanded.map Letter.ordinary].contains z) = true ↔ _) ∧ _
  exact ⟨by simp,Bool.false_ne_true⟩

def form (u : List Char) (v : String) :=
  if u.getLast? == some 'e' && v == "a" then
    String.mk u.dropLast ++ Ru.spell expanded
  else String.mk u ++ v

def after (v : String) (p : Pada) : StemElisions.Order :=
  {stem := .other,current := v.toList,following := {
    tag := if p = .parasmai then .hi else .other,
    sounds := (text p).toList,series := .sarva,
    marks := if Retention.fromClass (apit p) then ['N'] else []},out := .luk}

def final (v : String) (p : Pada) :=
  if StemElisions.afterA (after v p) then v else v ++ text p

def core (b : Pre) (p : Pada) :=
  (PastStems.sap (trial b p)).flatMap fun w =>
    if w.slot = .sap then (signs b).map fun s =>
      final (form (grade B175.sap.pit) (B035.body s.sign)) p
    else []

def body : Pada → String
  | .parasmai => "naya"
  | .atmane => "nayasva"

def History (b : Pre) (p : Pada) :=
  RootSteps ∧ AgreementEndings.assignment ⟨cell p,Derivation.Markers.spell (raw p)⟩ ∧
  (if p = .parasmai then Active else Middle) ∧ Signed b p ∧
  Ru.spell nDental.out = "nī" ∧ Grammar.Phonemes.slpToIAST? "nI" = some "nī" ∧
  VerbAlternation.Regular (site B175.sap.pit (grade B175.sap.pit)) ∧
  Sandhi.BeforeVowel Sandhi.ecRows (change (expanded.map Letter.ordinary)) ∧
  form (grade B175.sap.pit) (B035.body .shap) = "naya" ∧
  (StemElisions.AfterA (after "naya" p) ↔ p = .parasmai) ∧
  final "naya" p = body p

-- connects: Panini.Certified.Sandhi | Panini.Certified.StemElisions | stem | The vowel expansion supplies the short a context in which only hi disappears.
theorem stem (b : Pre) (p : Pada) :
    core b p = [body p] ∧ History b p := by
  refine ⟨?_,rootSteps,(assigned _).1,?_,signed ..,rfl,rfl,
    (graded _).1.mpr (graded []).2.1,(junction _).1.mpr rfl,rfl,?_,?_⟩
  · cases b <;> cases p <;> rfl
  · cases p
    · exact active
    · exact middle
  · rw [← StemElisions.exactAfterA.iff_spec]
    cases p <;> decide
  · cases p <;> rfl

end Panini.Whole.Naya
