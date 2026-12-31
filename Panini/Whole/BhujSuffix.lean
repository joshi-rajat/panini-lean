import Panini.Whole.BhujRoots
import Panini.Certified.PronounScope
import Panini.Certified.RootChanges

/-!
# Two verbal suffixes, two grounds for indeclinability

Keep the log of deleted sounds available to the grading rules.
The m of -am is a retained final, the l is a marker. In particular
the surface anusvāra at a later boundary is irrelevant to 1.1.39.
-/

namespace Panini.Whole.Bhuj
open Batch Certified Derivation
open B008 (Phone oral)

inductive Suffix where
  | ktva | namul
  deriving DecidableEq, BEq, Repr

def ka : Phone := .c (.stop .velar .voiceless)
def ma : Phone := .c (.stop .labial .nasal)
def nasalU : Phone := .v .u .udatta true
def teaching : Suffix → List Phone
  | .ktva => [ka,Eti.t,.c .v,oral .aa]
  | .namul => [Eti.n,oral .a,ma,nasalU,.c .l]

def marks (s : Suffix) := Markers.parse (.affix false false) (teaching s)
def body (s : Suffix) := Markers.audible (marks s)
def suffixText (s : Suffix) := Markers.spell (body s)

def blocks : Suffix → List ItMarkers.Block
  | .ktva => [.it ka [],.sound Eti.t,.sound (.c .v),.sound (oral .aa)]
  | .namul => [.it Eti.n [],.sound (oral .a),.sound ma,.it nasalU [],.it (.c .l) []]

def key : Markers.Event → Option Char
  | .lasaku (.stop .velar .voiceless) => some 'k'
  | .cutu (.stop .retroflex .nasal) => some 'ṇ'
  | .nasal .u _ => some 'u'
  | .finalIt .l => some 'l'
  | _ => none

def tags (s : Suffix) := (marks s).filterMap key
def designation (s : Suffix) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := tags s,out := [.ardhadhatuka]}

def spot (s : Suffix) (p : Nat) (v : Phone) : ItMarkers.Site :=
  {domain := .affix false false,text := teaching s,pos := p,span := [v]}

def initialN : RemainingVoices.MarkQuery :=
  ⟨.affix .other,true,[.«ṇ»,.a,.m,.u,.l],0,.«ṇ»⟩

def Cuts : Suffix → Prop
  | .ktva => ItMarkers.startSpec ItMarkers.lashakuSpec (spot .ktva 0 ka)
  | .namul => RemainingVoices.markSpec initialN ∧
    ItMarkers.nasalSpec (spot .namul 3 nasalU) ∧ ItMarkers.finalSpec (spot .namul 4 (.c .l))

def Affix (s : Suffix) :=
  Cuts s ∧ Markers.source (marks s) = teaching s ∧
  ItMarkers.deletionSpec ⟨blocks s,body s⟩ ∧
  tags s = (if s = .ktva then ['k'] else ['ṇ','u','l']) ∧
  body s = (if s = .ktva then [Eti.t,.c .v,oral .aa] else [oral .a,ma]) ∧
  suffixText s = (if s = .ktva then "tvā" else "am") ∧
  Absolutives.RemainderSpec (designation s)

theorem affix (s : Suffix) : Affix s := by
  refine ⟨?_,?_,(ItMarkers.exactDeletion.iff_spec _).mp ?_,?_,?_,?_,
    (Absolutives.exactRemainder.iff_spec _).mp ?_⟩
  · cases s
    · exact (ItMarkers.exactLashaku.iff_spec _).mp rfl
    · exact ⟨(RemainingVoices.exactCutu.iff_spec _).mp rfl,
        (ItMarkers.exactNasal.iff_spec _).mp rfl,(ItMarkers.exactFinal.iff_spec _).mp rfl⟩
  all_goals cases s <;> rfl

def layers : Suffix → List PronounScope.Layer
  | .ktva => [.primary .ktva]
  | .namul => [.primary (.other [.a,.m])]

def avyaya (s : Suffix) :=
  PronounScope.via .byIdentity (layers s) || PronounScope.via .byFinal (layers s)

def Indeclinable (s : Suffix) :=
  (PronounScope.identitySpec (layers s) ↔ s = .ktva) ∧
  (PronounScope.finalSpec (layers s) ↔ s = .namul) ∧ avyaya s = true ∧
  ∀ v n, RootChanges.avyayaSpec
    ⟨if avyaya s then .otherAvyaya else .other,false,.sup v n,.luk⟩

-- connects: Panini.Certified.PronounScope | Panini.Certified.RootChanges | stable | Distinguish the two grounds before allowing luk of a following case ending.
theorem stable (s : Suffix) : Indeclinable s := by
  unfold Indeclinable
  rw [← PronounScope.exactKrtIdentity.iff_spec,← PronounScope.exactKrtFinal.iff_spec]
  refine ⟨?_,?_,?_,fun v n => (RootChanges.exactAvyaya.iff_spec _).mp ?_⟩
  all_goals cases s <;> first | rfl | decide

end Panini.Whole.Bhuj
