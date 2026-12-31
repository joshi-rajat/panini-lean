import Panini.Whole.BhujAugment
import Panini.Certified.VerbAlternation
import Panini.Certified.GradeLocus
import Panini.Certified.ConsonantChoice

/-!
# bhuj + tvā and bhuj + am

The k marker restricts guṇa even though the actual onset contacting
the stem is t. On that branch check the ordinary velar substitution,
the absence of the special ṣ and the subsequent devoicing.
-/

namespace Panini.Whole.Bhuj
open Batch Certified Grammar

def shape : Act → List Char
  | .eat => ['B','u','j']
  | .drink => ['p','A']

def reprOK (a : Act) (s : Suffix) :=
  Phonemes.slpToIAST? (String.mk (shape a)) = some (heard a) ∧
  Phonemes.slpToIAST? (String.mk (slp s)) = some (suffixText s)

theorem spelling (a : Act) (s : Suffix) : reprOK a s := by
  cases a <;> cases s <;> exact ⟨rfl,rfl⟩

def following (a : Act) (s : Suffix) : VerbAlternation.Suffix :=
  {cls := .ardha,text := slp s,
   marks := (if kit a s then [.k] else []) ++ (if (tags s).contains 'ṇ' then [.nn] else [])}

def u := GradeLocus.sample .regular .u
def obstacle (s : Suffix) : GradeLocus.Query :=
  ⟨{target := u,trigger := 1,ardha := true,
    events := if kit .eat s then [.marker 1 .k .affix] else [.marker 1 .«ṇ» .affix],
    onset := some (if s = .ktva then .t else .a)},.block⟩

def grading (s : Suffix) (out : List Char := ['B','o','j']) : VerbAlternation.Site :=
  {left := ['B'],trial := 'u',right := ['j'],a := following .eat s,out}

def graded (s : Suffix) :=
  B175.regular (shape .eat) .simple
    {kind := .ardha,first := initial s,rest := rest s,mark := if kit .eat s then .kit else .free}

def Grade (s : Suffix) :=
  GradeLocus.licensed u ∧
  (GradeLocus.markerSpec (obstacle s) ↔ s = .ktva) ∧
  (VerbAlternation.Internal (grading s) ↔ s = .namul) ∧
  (∀ out, ¬VerbAlternation.Penult (grading s out)) ∧
  graded s = (if s = .ktva then shape .eat else (grading s).out)

theorem grade (s : Suffix) : Grade s := by
  refine ⟨(GradeLocus.exactLocus.iff_spec _).mp rfl,?_,?_,?_,?_⟩
  · rw [← GradeLocus.exactMarker.iff_spec]
    cases s <;> decide
  · rw [← VerbAlternation.exactInternal.iff_spec]
    cases s <;> decide
  · intro out
    rw [← VerbAlternation.exactPenult.iff_spec]
    cases s <;> exact Bool.false_ne_true
  · cases s <;> rfl

def contact (s : Suffix) (src dest : Sound) : ConsonantChoice.Contact :=
  {x := src, right := if s = .ktva then [.t,.v,.a] else [.a,.m],
   padaEnd := false,root := some (heard .eat),out := dest}

def velar (s : Suffix) :=
  if ConsonantChoice.cu (contact s .j .g) then .g else Sound.j

def jResult (s : Suffix) :=
  let medial := velar s
  if ConsonantChoice.hardContact (contact s medial .k) then Sound.k else medial

def afterJ (s : Suffix) :=
  (graded s).dropLast ++ [B175.code (jResult s)]

def Contact (s : Suffix) :=
  (ConsonantChoice.CuSpec (contact s .j .g) ↔ s = .ktva) ∧
  ¬ConsonantChoice.TurnSpec (contact s .j .«ṣ») ∧
  (ConsonantChoice.HardContactSpec (contact s (velar s) .k) ↔ s = .ktva) ∧
  afterJ s = (if s = .ktva then ['B','u','k'] else ['B','o','j'])

theorem final_j (s : Suffix) : Contact s := by
  unfold Contact
  rw [← ConsonantChoice.exactCu.iff_spec,← ConsonantChoice.exactTurn.iff_spec,
    ← ConsonantChoice.exactHard.iff_spec]
  cases s <;> exact ⟨by decide,by decide,by decide,rfl⟩

end Panini.Whole.Bhuj
