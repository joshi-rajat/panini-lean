import Panini.Whole.RajanGrant

/-!
# Which final sound does the deletion test see?

The spelling and the bha test use the expansion of cha. Long ī is
represented by the vowel class i in the onset test. We keep the
current base separate from the input name. The penultimate vowel
test examines the final pair of the actual base, before attaching īya.
-/

namespace Panini.Whole.Rajan
open Certified Grammar Batch
open OriginSense (Frame)
open Derivation

def expanded := B159.expandInitial ['C','a']

def expansion (tail : List Char) :=
  EndingChanges.initialRun ⟨.otherAffix,['C','a'],[],tail⟩

theorem expansion_iff (tail : List Char) :
    expansion tail = true ↔ tail = ['I','y','a'] := by
  simp [expansion,EndingChanges.exactInitial.iff_spec,EndingChanges.InitialChange]

def edge (k : String) : Bases.Edge :=
  let ps := (Phonemes.readSLP? k).getD []
  ⟨ps.map B163.Phone.base,some {family := .afterSupThroughKap "cha", onset := if expanded.head? == some 'I' then .i else .ch},.bha⟩

def title (k : String) := Bases.classify Bases.bha (edge k)

theorem title_iff (k : String) : title k = true ↔ Bases.bhaSpec (edge k) :=
  Bases.exactBha.iff_spec _

def candidate (k : String) (result : List Char) : StemElisions.An :=
  let xs := k.toList
  {left := xs.dropLast.dropLast, penult := xs.dropLast.getLast?.getD ' ',
   last := xs.getLast?.getD ' ', bha := title k,
   following := {sounds := expanded},out := result}

def lost (k : String) (y : List Char) := StemElisions.dropA (candidate k y)

theorem loss_iff (k : String) (y : List Char) :
    lost k y = true ↔ Bases.bhaSpec (edge k) ∧ k.toList.dropLast.getLast?.getD ' ' = 'a' ∧
      k.toList.getLast?.getD ' ' = 'n' ∧ y = k.toList.dropLast.dropLast ++ ['n'] := by
  simp [lost,StemElisions.exactDropA.iff_spec,StemElisions.DropA,StemElisions.AnTest,
    candidate,title_iff,and_assoc]

-- connects: Panini.Whole.RajanGrant | Panini.Certified.StemElisions | contrast | The same bha environment admits penultimate loss on the original name and rejects every proposed deletion after the edit to k.
theorem contrast {f : Frame} (h : start f = true) (y : List Char) :
    (lost f.stem y = true ↔ y = "rAjn".toList) ∧
    title (corrected f) = true ∧ lost (corrected f) y = false := by
  have name := ((start_iff f).mp h).2.2
  have ok : corrected f = "rAjak" := by unfold corrected; rw [name]; rfl
  rw [name,ok,loss_iff,← Bool.not_eq_true,loss_iff]
  have before : Bases.bhaSpec (edge "rAjan") := (title_iff _).mp (by decide +kernel)
  simp only [before,true_and]
  exact ⟨⟨fun z => z.2.2,fun z => ⟨rfl,rfl,z⟩⟩,by decide +kernel,fun z => by
    have no : 'k' = 'n' := z.2.2.1
    contradiction⟩

def build (f : Frame) : Option String := do
  let k := corrected f
  guard (start f && expansion expanded && title k &&
    !lost k (k.toList.dropLast.dropLast ++ ['n']))
  let word ← TownForms.spell (k,.Ca)
  return TownForms.iast word

-- connects: Panini.Certified.EndingChanges | Panini.Derivation.TownForms | built | Pass the live base through the cha expansion and the existing regional spelling procedure.
theorem built (f : Frame) (s : String) :
    build f = some s ↔ Domain f ∧ s = "rājakīya" := by
  by_cases h : start f = true
  · have d := (start_iff f).mp h
    have k : corrected f = "rAjak" := by unfold corrected; rw [d.2.2]; rfl
    have m := (contrast h ((corrected f).toList.dropLast.dropLast ++ ['n'])).2
    have t : expansion expanded = true := (expansion_iff _).mpr rfl
    have eq : build f = some "rājakīya" := by
      unfold build
      simp only [h,t,m.1,m.2,k]
      rfl
    simp [eq,d,eq_comm]
  · have nd := mt (start_iff f).mpr h
    simp [build,h,nd,guard]
    exact nofun

end Panini.Whole.Rajan
