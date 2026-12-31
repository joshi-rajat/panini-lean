import Panini.Whole.Benefit
import Panini.Whole.Counts
import Panini.Whole.Origin
import Panini.Certified.Sandhi
import Panini.Certified.VerbAlternation
import Panini.Certified.EndingChanges

/-!
# The six present third-person forms of causative pac

Generate the stem and realize the full agreement cell before pause.
Retain a separate table of expected forms. Check the particular
vowel edits and ending replacements used by this derivation.
-/

namespace Panini.Whole.Cooking
open Batch Grammar Derivation Certified
open B012 (Pada)
open B063 (Count)
open SecondaryRoots

def applySign (s : B033.Stem) : List String :=
  if B033.isDhatu s then
    match s with
    | .add (.bare (.verb b)) (.sanadi x) =>
      let xs := verbalBase b.toList x
      (signs xs).flatMap fun sign =>
        if sign = .shap then contacts (B175.regular xs .simple B175.sap) (B035.body sign)
        else []
    | _ => []
  else []

def bases :=
  (B033.derive (.verb "pac") .cause (following .present)).flatMap applySign

open VerbAlternation in
def raiseSite : Site :=
  ⟨['p'],'a',['c'],{cls := .ardha,text := ['i'],marks := [.nn]},
    B170.strengthen (.ordinary .nit) "pac".toList,false,false⟩

open VerbAlternation in
def finalSite : Site :=
  ⟨raiseSite.out,'i',[],{cls := .sarva,text := ['a'],marks := [.p]},
    B175.regular (verbalBase "pac".toList .Ric) .simple B175.sap,false,false⟩

open Sandhi in
def junction : Window := ⟨basic .e,basic .a,true,[basic .a,basic .y,basic .a]⟩

def Edits :=
  VerbAlternation.Penult raiseSite ∧
  verbalBase "pac".toList .Ric = raiseSite.out ++ ['i'] ∧
  VerbAlternation.Regular finalSite ∧ finalSite.out = "pAce".toList ∧
  Sandhi.BeforeVowel Sandhi.ecRows junction ∧
  contacts finalSite.out "a" = ["pācaya"]

-- connects: Panini.Certified.VerbAlternation | Panini.Derivation.SecondaryRoots | edited | Check both vowel sites on the actual inputs and outputs of the inherited stem builder.
theorem edited : Edits ∧ bases = ["pācaya"] := by
  refine ⟨⟨(VerbAlternation.exactPenult.iff_spec _).mp ?_,rfl,
    (VerbAlternation.exactRegular.iff_spec _).mp ?_,rfl,
    (Sandhi.exactExpansion.iff_spec _).mp ?_,rfl⟩,?_⟩
  · rfl
  · rfl
  · rfl
  · rw [bases,(B033.causative_nic _ _).1]
    rfl

def slot (n : Count) : Personal.Agreement := ⟨.prathama,Frame.column n⟩
def material (p : Pada) (n : Count) :=
  Personal.realize .lat (slot n) (Personal.from12 p)

def change (p : Pada) : EndingChanges.Jh :=
  {domain := if p = .atmane then .middle else .active, host := "pAcaya".toList,
   after := (VerbalStem.encode (material p .pl).ending.toList).drop 1,
   output := VerbalStem.expanded (material p .pl)}

def Replacements (p : Pada) (n : Count) :=
  (p = .atmane → AgreementEndings.middleSpec .ti
    ⟨Origin.cell (slot n) .atmane,(material p n).ending⟩) ∧
  (n = .pl → VerbalStem.encode (material p n).ending.toList = 'J' :: (change p).after ∧
    EndingChanges.DefaultChange (change p))

-- connects: Panini.Certified.AgreementEndings | Panini.Certified.EndingChanges | replacements | Test middle ṭi replacement before the plural jh edit on the ending actually used.
theorem replacements (p : Pada) (n : Count) : Replacements p n := by
  constructor
  · rintro rfl
    apply (AgreementEndings.exactTi.iff_spec _).mp
    cases n <;> rfl
  · rintro rfl
    refine ⟨?_,(EndingChanges.exactAnt.iff_spec _).mp ?_⟩ <;> cases p <;> rfl

def marked (p : Pada) (n : Count) :=
  Agreement.make (Personal.from12 p) .prathama (Frame.column n)

theorem person (a : Event) (k : Nat) (p : Pada) (n : Count) :
    Agreement.CertifiedChoice ⟨a.mover,k⟩ none (Personal.from12 p) (marked p n) ↔
      Nominal.Numbered k n := by
  rw [Agreement.controls]
  change Personal.controller _ _ = some ⟨.prathama, Frame.column n⟩ ∧
    marked p n = marked p n ↔ _
  rw [and_iff_left rfl,Personal.controller_iff,and_iff_right (by rfl)]
  cases n <;> rfl

def verb (p : Pada) (n : Count) : List String :=
  bases.map fun b => String.mk b.toList.dropLast ++ VerbalStem.boundary (material p n)

def table : Pada → Count → String
  | .parasmai,.sg => "pācayati"  | .atmane,.sg => "pācayate"
  | .parasmai,.du => "pācayatas" | .atmane,.du => "pācayete"
  | .parasmai,.pl => "pācayanti" | .atmane,.pl => "pācayante"

theorem built (p : Pada) (n : Count) : verb p n = [table p n] := by
  rw [verb,edited.2]
  cases p <;> cases n <;> rfl

def forms (a : Event) (n : Count) :=
  (series a (Frame.column n)).flatMap fun p => verb p n

theorem singular (a : Event) :
    forms a .sg = cause .person .thing (fruit a .eka) := by
  rw [forms,series_eq,cause_forms]
  simp only [Frame.column,built]
  cases fruit a .eka <;> rfl

theorem form_iff (a : Event) (n : Count) (w : String) :
    w ∈ forms a n ↔ ∃ p, Permits a p ∧ w = table p n := by
  simp only [forms,List.mem_flatMap,series_iff,built,List.mem_singleton]

end Panini.Whole.Cooking
