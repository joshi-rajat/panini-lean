import Panini.Whole.AdhyaJoin
import Panini.Whole.VerseContact
import Panini.Whole.PairBoundary

/-!
# Two boundaries after accusative am

Before ā and u keep m. Before s only anusvāra is available.
Before p the new anusvāra can remain or take the labial nasal.
-/

namespace Panini.Whole.Adhya
open Batch Certified
open Nitya (Level)
open Sibilants (lit)

inductive Edge where
  | aa | u | p | s
  deriving DecidableEq, Repr

def Edge.sound : Edge → Sibilants.Letter
  | .aa => Sibilants.aa
  | .u => lit .u
  | .p => lit .p
  | .s => lit .s

def edge (s : String) : Option Edge :=
  match s.data.head? with
  | some 'ā' => some .aa
  | some 'u' => some .u
  | some 'p' => some .p
  | some 's' => some .s
  | _ => none

def openNoun : Quality → Edge
  | .wealthy => .aa
  | .delicate => .s

def openVerb : Naya.Pre → Edge
  | .aa => .aa
  | .upa => .u
  | _ => .p

def contact (e : Edge) := Sibilants.propose (lit .m) e.sound .anusvara

def endList (e : Edge) : List String :=
  if Sibilants.finalM (contact e) then
    if e = .p then
      [("aṃ",B200.Segment.anusvara),("am",.bare .m)].filterMap fun (w,n) =>
        if Pairs.nasalTest n then some w else none
    else if (Consonants.nasalPaths (Verse.nasalSite .anusvara)).isEmpty then ["aṃ"] else []
  else ["am"]

def Final (e : Edge) (w : String) :=
  (¬Sibilants.FinalMSpec (contact e) ∧ w = "am") ∨
  (Sibilants.FinalMSpec (contact e) ∧
    ((e = .s ∧ (∀ z, ¬Consonants.wordNasalSpec (Verse.nasalSite z)) ∧ w = "aṃ") ∨
     (e = .p ∧ ((Consonants.wordNasalSpec (Pairs.nasalSite .anusvara) ∧ w = "aṃ") ∨
      (Consonants.wordNasalSpec (Pairs.nasalSite (.bare .m)) ∧ w = "am")))))

def table : Edge → List String
  | .aa | .u => ["am"]
  | .p => ["aṃ","am"]
  | .s => ["aṃ"]

theorem endings (e : Edge) (w : String) :
    endList e = table e ∧ (w ∈ table e ↔ Final e w) := by
  have j (z : B200.Segment) := (Verse.no_partner z).2
  have n := ((Pairs.nasal_iff .anusvara).mp rfl).2
  have m := ((Pairs.nasal_iff (.bare .m)).mp rfl).2
  have f : Sibilants.finalM (contact e) = (e == .p || e == .s) := by cases e <;> rfl
  refine ⟨by cases e <;> rfl,?_⟩
  simp only [Final,← Sibilants.exactFinalM.iff_spec,f,n,m,j]
  cases e <;> simp [table]

theorem first (q : Quality) (l : Level) :
    edge (String.join (merged (base q l))) = some (openNoun q) := by
  cases q <;> cases l <;> rfl

theorem second (b : Naya.Pre) (p : B018.Pada) :
    edge (Naya.output b p) = some (openVerb b) := by
  cases b <;> cases p <;> rfl

end Panini.Whole.Adhya
