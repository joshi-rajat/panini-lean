import Panini.Whole.BhujSuffix
import Panini.Certified.AugmentChoices
import Panini.Certified.AugmentBans
import Panini.Certified.Retention

/-!
# Resolve the iṭ proposal before looking for a surviving k

Only -tvā has a val onset. In both entries the lexical veto
beats that proposal. A hypothetical augmented ktvā would lose
its k status at the ordinary 1.2.18 step.
-/

namespace Panini.Whole.Bhuj
open Batch Certified Derivation

def initial : Suffix → Char
  | .ktva => 't'
  | .namul => 'a'
def rest : Suffix → List Char
  | .ktva => ['v','A']
  | .namul => ['m']
def slp (s : Suffix) := initial s :: rest s

def urge (a : Act) (s : Suffix) : AugmentChoices.Query :=
  {root := heard a,onset := initial s,tail := rest s,out := 'i' :: slp s,
   category := if Absolutives.assigns (designation s) .ardhadhatuka then .ardha else .other,
   affix := if s = .ktva then .ktva else .other}

def lexical : List B008.Phone → Option AugmentBans.Citation
  | [.c p,.v .u .anudatta false,.c q] =>
    some ⟨[.c (Markers.letter p)],.u,[Markers.letter q],.low⟩
  | [.c p,.v .aa .anudatta false] => some ⟨[.c (Markers.letter p)],.longA,[],.low⟩
  | _ => none

def ban (a : Act) : AugmentBans.Input :=
  {root := .lex (entry a).entry,host := heard a,affix := .krt "ktvā",
   suffix := suffixText .ktva,kit := (tags .ktva).contains 'k',
   citation := lexical (Markers.audible (log a))}

def insert (a : Act) (s : Suffix) :=
  AugmentChoices.defaultRun (urge a s) &&
    !(s == .ktva && AugmentBans.run AugmentBans.low (AugmentBans.trial (ban a)))

def suppress (b : Bool) : Retention.Request :=
  ⟨[],.ktva,if b then .itAugment else .ordinary .t,.suppressK,[.k],[],none⟩

def kit (a : Act) (s : Suffix) :=
  (tags s).contains 'k' && !Retention.suppress (suppress (insert a s))

theorem hypothetical (b : Bool) :
    Retention.setKtva (suppress b) ↔ b = true := by
  rw [← Retention.exactLoss.iff_spec]
  cases b <;> decide

def Bare (a : Act) (s : Suffix) :=
  Parsed a ∧ Affix s ∧
  (AugmentChoices.DefaultIt (urge a s) ↔ s = .ktva) ∧
  (s = .ktva → AugmentBans.Low (AugmentBans.trial (ban a))) ∧
  insert a s = false ∧
  (s = .ktva → ¬Retention.setKtva (suppress (insert a s))) ∧
  (kit a s = true ↔ s = .ktva)

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.AugmentBans | bare | Compute the default iṭ site from the realized suffix and the veto from root tone.
theorem bare (a : Act) (s : Suffix) : Bare a s := by
  refine ⟨parsed a,affix s,?_,?_,?_,?_,?_⟩
  · rw [← AugmentChoices.exactDefault.iff_spec]
    cases a <;> cases s <;> decide
  · rintro rfl
    apply (AugmentBans.exactLow.iff_spec _).mp
    cases a <;> rfl
  · cases a <;> cases s <;> rfl
  · rw [hypothetical]
    cases a <;> cases s <;> decide
  · cases a <;> cases s <;> decide

end Panini.Whole.Bhuj
