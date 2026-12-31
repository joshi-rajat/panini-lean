import Panini.Whole.NityaVoice
import Panini.Batch.B035

/-!
# The finite member before copying

The beneficiary rule selects a series. Realize exactly one occurrence
of the personal ending in that series, then use the resulting word twice.
-/

namespace Panini.Whole.Nitya
open Batch Certified Derivation Grammar
open B018 (Pada)
open B008 (oral Phone)

def endingLog (r : Root) (p : Pada) := Markers.attach Eti.a (analyze r) p
def raw (p : Pada) := Markers.citation p (Personal.slot Eti.a)

def cover (p : Pada) : Absolutives.Designation :=
  {basis := .dhatoh, personal := some (.lat,
    ⟨if p = .parasmai then .parasmai else .atmane,.third,.sg⟩),
   markers := [], out := [.sarvadhatuka]}

def stem (r : Root) (p : Pada) : PastStems.Input :=
  {root := .lex (entry r).entry,
   form := match r with
     | .cook => .vocalized [.c "p"] .a ["c"]
     | .talk => .vocalized [.c "j"] .a ["l","p"]
   gana := .bhu,current := none,next := .other (Markers.spell (raw p)),
   sarva := Absolutives.assigns (cover p) .sarvadhatuka}

def sap : List Phone := [.c .sh,oral .a,pa]
def theme := Markers.parse (.affix false false) sap

def Theme :=
  ItMarkers.startSpec ItMarkers.lashakuSpec {domain := .affix false false,text := sap,pos := 0,span := [.c .sh]} ∧
  ItMarkers.finalSpec {domain := .affix false false,text := sap,pos := 2,span := [pa]} ∧
  ItMarkers.deletionSpec ⟨[.it (.c .sh) [],.sound (oral .a),.it pa []],
    Markers.audible theme⟩ ∧ Markers.source theme = sap ∧
  Markers.spell (Markers.audible theme) = B035.body .shap

theorem theme_ok : Theme :=
  ⟨(ItMarkers.exactLashaku.iff_spec _).mp rfl,(ItMarkers.exactFinal.iff_spec _).mp rfl,
   (ItMarkers.exactDeletion.iff_spec _).mp rfl,rfl,rfl⟩

def Ending (r : Root) (p : Pada) :=
  AgreementEndings.assignment ⟨Origin.cell Eti.a p,Markers.spell (raw p)⟩ ∧
  Markers.spell (raw p) = (Agreement.make p .prathama .eka).citation ∧
  Markers.source (endingLog r p).suffixLog = raw p ∧
  (endingLog r p).rootLog = analyze r ∧
  (endingLog r p).text = (Personal.realize .lat Eti.a p).ending ∧
  match p with
  | .parasmai => ItMarkers.finalSpec Eti.endingMark ∧ ItMarkers.deletionSpec Eti.endingLoss ∧
      (endingLog r .parasmai).suffixLog = Eti.reading.suffixLog
  | .atmane => Markers.audible (endingLog r .atmane).suffixLog = raw .atmane ∧
      AgreementEndings.middleSpec .ti ⟨Origin.cell Eti.a .atmane,(endingLog r .atmane).text⟩

theorem ending_ok (r : Root) (p : Pada) : Ending r p := by
  refine ⟨(AgreementEndings.exactTing.iff_spec _).mp ?_,?_,?_,rfl,
    (Markers.realized Eti.a p).1,?_⟩
  · cases p <;> rfl
  · cases p <;> rfl
  · cases p <;> rfl
  · cases p
    · exact ⟨(ItMarkers.exactFinal.iff_spec _).mp rfl,
        (ItMarkers.exactDeletion.iff_spec _).mp rfl,rfl⟩
    · exact ⟨rfl,(AgreementEndings.exactTi.iff_spec _).mp rfl⟩

def verb (r : Root) (p : Pada) :=
  (PastStems.sap (stem r p)).flatMap fun w =>
    if w.slot = .sap then
      (B035.vikarana .bhvadi (heard r) none .ordinary (.sarva .kartari)).map fun v =>
        v.join ++ (endingLog r p).text
    else []

def word : Root → Pada → String
  | .cook,.parasmai => "pacati"
  | .cook,.atmane => "pacate"
  | .talk,.parasmai => "jalpati"
  | .talk,.atmane => "jalpate"

def Steps (r : Root) (p : Pada) :=
  Parsed r ∧ Ending r p ∧ Theme ∧ Absolutives.SarvaSpec (cover p) ∧
    PastStems.Sap (PastStems.trial (stem r p) .sap) ∧
    B035.vikarana .bhvadi (heard r) none .ordinary (.sarva .kartari) =
      [B035.suffixed (heard r) .shap] ∧
    heard r ++ Markers.spell (Markers.audible theme) ++ (endingLog r p).text = word r p

-- connects: Panini.Batch.B035 | Panini.Certified.PastStems | finite | Match the independent śap selector to the marked stem sign and the two third singular endings.
theorem finite (r : Root) (p : Pada) : verb r p = [word r p] ∧ Steps r p := by
  refine ⟨?_,parsed r,ending_ok r p,theme_ok,(Absolutives.exactSarva.iff_spec _).mp ?_,
    (PastStems.exactSap.iff_spec _).mp ?_,?_,?_⟩
  all_goals cases r <;> cases p <;> rfl

theorem same_cooking :
    verb .cook .parasmai = AffixSurvival.forms (.present .pac false) := by
  rw [(finite ..).1,AffixSurvival.spellings]
  rfl

end Panini.Whole.Nitya
