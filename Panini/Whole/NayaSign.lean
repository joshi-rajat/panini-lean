import Panini.Whole.NayaEnding

/-!
# Why guṇa is possible in front of a command ending without p

The two suffixes at different distances must keep their own markers.
Both hi and sva are apit here. The intervening śap is pit.
-/

namespace Panini.Whole.Naya
open Batch Certified Derivation
open B018 (Pada)

def designated (p : Pada) : Absolutives.Designation :=
  {basis := .dhatoh,personal := some (.lot,
    ⟨if p = .parasmai then .parasmai else .atmane,.second,.sg⟩),
   markers := [],out := [.sarvadhatuka]}

def sign : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := ['ś','p'],out := [.sarvadhatuka]}

def assignNg (d : Absolutives.Designation) (first : Sound) (pit : Bool) : Retention.Request :=
  {left := [],suffix := .other,front := .ordinary first,result := .asNg,
   classes := if Absolutives.assigns d .sarvadhatuka then d.out else [],
   markers := if pit then [.p] else []}

def apit (p : Pada) :=
  assignNg (designated p) (if p = .parasmai then .h else .s) (ending p).pit

def trial (b : Pre) (p : Pada) : PastStems.Input :=
  {root := .lex lead.entry,form := .vocalized [.c "n"] .longI [],markers := [.other "ñ"],
   preverbs := [b.text],gana := .bhu,current := none,next := .other (text p),
   sarva := Absolutives.assigns (designated p) .sarvadhatuka}

def signs (b : Pre) :=
  B035.vikarana .bhvadi (Markers.spell [front,longI]) (some b.text) .ordinary (.sarva .kartari)

def Signed (b : Pre) (p : Pada) :=
  Absolutives.SarvaSpec (designated p) ∧ Retention.classSpec (apit p) ∧
  PastStems.Sap (PastStems.trial (trial b p) .sap) ∧
  signs b = [B035.suffixed "nī" .shap] ∧ Nitya.Theme ∧
  Absolutives.SarvaSpec sign ∧ ¬Retention.classSpec (assignNg sign .a B175.sap.pit) ∧
  B175.sap.text = (B035.body .shap).toList

theorem signed (b : Pre) (p : Pada) : Signed b p := by
  refine ⟨(Absolutives.exactSarva.iff_spec _).mp ?_,(Retention.exactClass.iff_spec _).mp ?_,
    (PastStems.exactSap.iff_spec _).mp ?_,?_,Nitya.theme_ok,
    (Absolutives.exactSarva.iff_spec _).mp rfl,mt (Retention.exactClass.iff_spec _).mpr
      Bool.false_ne_true,rfl⟩
  all_goals cases b <;> cases p <;> rfl

def grade (pit : Bool) := B175.regular ['n','I'] .simple {B175.sap with pit}

def site (pit : Bool) (z : List Char) : VerbAlternation.Site :=
  ⟨['n'],'I',[],{cls := .sarva,text := B175.sap.text,marks := if pit then [.p] else [.ng]},
   z,false,false⟩

-- connects: Panini.Certified.VerbAlternation | Panini.Batch.B175 | graded | Substituting the ending's pit status for śap would forbid the verified root grade.
theorem graded (z : List Char) :
    (VerbAlternation.Regular (site B175.sap.pit z) ↔ z = ['n','e']) ∧
    grade B175.sap.pit = ['n','e'] ∧
    (∀ p, ¬ VerbAlternation.Regular (site (ending p).pit z) ∧ grade (ending p).pit = ['n','I']) := by
  refine ⟨?_,rfl,fun p => ?_⟩
  · rw [← VerbAlternation.exactRegular.iff_spec]
    change (true && true && (true && (z == ['n','e']))) = true ↔ _
    simp
  · rw [← VerbAlternation.exactRegular.iff_spec]
    cases p <;> exact ⟨Bool.false_ne_true,rfl⟩

end Panini.Whole.Naya
