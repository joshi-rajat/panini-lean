import Panini.Whole.Visible
import Panini.Certified.AgreementEndings
import Panini.Certified.Absolutives
import Panini.Certified.PastStems
import Panini.Certified.ItMarkers
import Panini.Batch.B035

/-!
# Admission to the bhū rewrite experiment

The request designates a lexical entry in a supplied gaṇa list. The root
key in this interface is "bhū". The finite present and agent construal are
fixed, as is membership of this entry in the ordinary bhvādi class. The
request supplies cardinality and a possible pronoun associate. Rejecting a
request means only that this third-plural experiment is inapplicable.
-/

namespace Panini.Whole.Origin
open Batch Grammar Certified Derivation Bhavanti
open ItMarkers (Catalogue)
open Markers (thirdPlural)
open Rewriting (Pieces)

structure Request where
  dictionary : Catalogue
  frame : B011.Frame
  count : Nat
  associate : Option B018.Associate := none

def party (x : Request) : Personal.Party := ⟨x.frame.actor,x.count⟩

def Listed (d : Catalogue) :=
  d.meaning = .action ∧ d.candidate.entry = "bhū" ∧ d.candidate.citation = B008.bhu ∧
    ∃ g ∈ d.ganas, ∃ e ∈ g, e.entry = "bhū" ∧ e.citation = B008.bhu

def listed (d : Catalogue) :=
  ItMarkers.root d && d.candidate.entry == "bhū" && decide (d.candidate.citation = B008.bhu)

-- coverage: 1.3.1 | listed_iff | Require both the named entry and the actual teaching sounds in an action use before admitting bhū to this particular experiment.
theorem listed_iff (d : Catalogue) : listed d = true ↔ Listed d := by
  simp only [listed,Bool.and_eq_true,ItMarkers.exactRoot.iff_spec,ItMarkers.rootSpec,
    beq_iff_eq,decide_eq_true_eq,Listed]
  constructor
  · rintro ⟨⟨⟨g,hg,e,he,a,b,c⟩,u⟩,v⟩
    exact ⟨c,u,v,g,hg,e,he,a.trans u,b.trans v⟩
  · rintro ⟨c,u,v,g,hg,e,he,a,b⟩
    exact ⟨⟨⟨g,hg,e,he,a.trans u.symm,b.trans v.symm,c⟩,u⟩,v⟩

def Domain (x : Request) :=
  Listed x.dictionary ∧ B018.agree x.frame.actor x.associate = .prathama ∧ 3 ≤ x.count

theorem person (x : Request) :
    Personal.controller (party x) x.associate = some thirdPlural ↔
      B018.agree x.frame.actor x.associate = .prathama ∧ 3 ≤ x.count := by
  rw [Markers.thirdPlural,Personal.controller_iff]
  simp [party,Personal.CountFits,eq_comm]

def cell (a : Personal.Agreement) (d : B018.Pada) : AgreementEndings.Cell :=
  ⟨.lat,Personal.to62 d,Personal.person62 a.person,Personal.number62 a.number⟩

def designation : Absolutives.Designation :=
  {basis := .dhatoh, personal := some (.lat,B063.jhi), markers := [],out := [.sarvadhatuka]}

def stem (ending : String) : PastStems.Input :=
  {root := .lex "bhū", form := .vocalized [.c "bh"] .longU [], current := none,
    next := .other ending, sarva := Absolutives.assigns designation .sarvadhatuka}

def log := Markers.attach thirdPlural (Markers.parse .root B008.bhu) .parasmai

-- coverage: 3.4.78 | material | The ending log and arithmetic third-plural assignment agree on jhi before the pending replacement.
-- coverage: 3.4.113 | material | The supplied finite slot under dhātoḥ feeds the ordinary sārvadhātuka test.
-- coverage: 3.1.68 | material | For this vacant agentive slot the resulting śap matches the stem-sign procedure.
-- connects: Panini.Certified.PastStems | Panini.Derivation.Markers | material | Pass the actual retained jhi through the classification and class-sign decisions for bhū.
theorem material :
    AgreementEndings.assignment ⟨cell thirdPlural log.series,log.text⟩ ∧
    Absolutives.SarvaSpec designation ∧
    PastStems.Sap (PastStems.trial (stem log.text) .sap) ∧
    B035.vikarana .bhvadi "bhū" none .ordinary (.sarva .kartari) =
      [B035.suffixed "bhū" .shap] := by
  exact ⟨(AgreementEndings.exactTing.iff_spec _).mp rfl,
    (Absolutives.exactSarva.iff_spec _).mp rfl,(PastStems.exactSap.iff_spec _).mp rfl,rfl⟩

/-- Using the sound logs avoids interpreting bh or jh as two separate
consonants. The character parser by itself offers both segmentations. -/
theorem segmentation :
    Phonemes.iastToSLP (Markers.spell (Markers.audible log.rootLog)) = ["BU","bhU"] ∧
    Phonemes.iastToSLP log.text = ["Ji","jhi"] := by decide +kernel

def prepare (a : Personal.Agreement) (r : Markers.Reading) : Option (Markers.Reading × Stage) := do
  guard (AgreementEndings.test AgreementEndings.assign ⟨cell a r.series,r.text⟩)
  guard (r.series = .parasmai ∧ r.slot = .praPl)
  guard (PastStems.run PastStems.sap (PastStems.trial (stem r.text) .sap))
  let root := Markers.spell (Markers.audible r.rootLog)
  let host ← (B035.vikarana .bhvadi root none .ordinary (.sarva .kartari)).head?
  guard (Markers.audible r.rootLog = B008.bhu ∧
    Markers.audible r.suffixLog = [.c Markers.jh,B008.oral .i])
  guard (host.sign = .shap ∧ ["BU",B035.body host.sign,"Ji"] = pieces .start)
  return (r,.start)

def initial (x : Request) : List (Markers.Reading × Stage) :=
  if listed x.dictionary then
    (Personal.controller (party x) x.associate).toList.flatMap fun a =>
      (Markers.derive .action x.dictionary.candidate.citation x.frame a).filterMap (prepare a)
  else []

theorem agreement (f : B011.Frame) (a : Personal.Agreement) :
    (Markers.derive .action B008.bhu f a).filterMap (prepare a) =
      if a = thirdPlural then [(log,.start)] else [] := by
  rcases a with ⟨p,n⟩
  cases p <;> cases n <;> rfl

theorem start_iff (x : Request) (r : Markers.Reading) (s : Stage) :
    (r,s) ∈ initial x ↔ Domain x ∧ r = log ∧ s = .start := by
  rw [initial,Domain,← listed_iff,← person]
  split
  · rename_i h
    rw [((listed_iff _).mp h).2.2.1]
    cases ha : Personal.controller (party x) x.associate with
    | none => simp
    | some a =>
      by_cases e : a = thirdPlural <;> simp [agreement,h,e]
  · simp_all

def selection : Pass Request Markers.Reading Stage where
  accepts := Domain
  allows x r s := Domain x ∧ r = log ∧ s = .start
  run := initial
  checked := start_iff
  progress x := by simp

end Panini.Whole.Origin
