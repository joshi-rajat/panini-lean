import Panini.Whole.ThreeNouns
import Panini.Certified.Hiatus
import Panini.Certified.Sibilants
import Panini.Certified.Pause

/-!
# Joining the three nouns and the causative verb

All cook forms begin with b. For final as use the short-a ru
derivation. For ās the path here uses ordinary y followed by loss
before b. This checks the resulting spelling and this specific path,
without enumerating other histories ending in the same spelling.
-/

namespace Panini.Whole.Cooking
open Batch Grammar Certified
open B012 (Pada)
open B063 (Count)

def toRu (b : String) : Pause.RuQuery := ⟨b.toList,'s',true,(b.toList,.ru)⟩

open Hiatus in
def beforeB : RSite :=
  ⟨lit .a,{x := lit .r,y := lit .b,out := .replace [lit .u,lit .b]},.ru⟩

open Sandhi in
def coalesce : Window := ⟨basic .a,basic .u,true,[basic .o]⟩

open Sibilants in
def toY : Glide :=
  {c := {propose (lit .r) (lit .b) (lit .y) with before := [aa]},sourceRu := true}

open Sibilants in
def dropY : Glide :=
  {c := {toY.c with x := lit .y,out := ⟨[],[lit .b]⟩}}

def short := Pause.ruRun (toRu "deva") && Hiatus.substitute Hiatus.hash beforeB &&
  Sandhi.basicGuna coalesce

def long := Pause.ruRun (toRu "devā") && Sibilants.glideY toY && Sibilants.allSchools dropY

def Short := Pause.Ru (toRu "deva") ∧ Hiatus.RuHash beforeB ∧ Sandhi.Guna coalesce
def Long := Pause.Ru (toRu "devā") ∧ Sibilants.GlideYSpec toY ∧ Sibilants.AllSpec dropY

-- connects: Panini.Certified.Pause | Panini.Certified.Hiatus | short_iff | Check that the r used before b has ru origin and participates in the short a branch.
theorem short_iff : short = true ↔ Short := by
  simp only [short,Short,Bool.and_eq_true,Pause.exactRu.iff_spec,
    Hiatus.exactRuHash.iff_spec,Sandhi.exactGuna.iff_spec,and_assoc]

-- connects: Panini.Certified.Pause | Panini.Certified.Sibilants | long_iff | Check the s, ru, y and deletion sites for the plural instigator before b.
theorem long_iff : long = true ↔ Long := by
  simp only [long,Long,Bool.and_eq_true,Pause.exactRu.iff_spec,
    Sibilants.exactGlideY.iff_spec,Sibilants.exactAll.iff_spec,and_assoc]

def withFirst (left right : String) : List String :=
  if right.toList.head? != some 'b' then []
  else if left == "devas" && short then Visarga.pair left right
  else if left == "devās" && long then [String.mk left.toList.dropLast ++ right]
  else if left == "devau" then [left ++ right]
  else []

def join (u v z w : String) :=
  (Frame.join v z w).flatMap (withFirst u)

def initial : Count → String
  | .sg => "devo" | .du => "devau" | .pl => "devā"

def lastWord : Pada → Count → String
  | .parasmai,.sg => "pācayati"  | .atmane,.sg => "pācayate"
  | .parasmai,.du => "pācayataḥ" | .atmane,.du => "pācayete"
  | .parasmai,.pl => "pācayanti" | .atmane,.pl => "pācayante"

structure Reading where
  i : Count
  j : Count
  k : Count
  p : Pada
  deriving DecidableEq

def reference (r : Reading) :=
  (Clause.fruitVariants r.k).flatMap fun food =>
    (Clause.agentVariants .passive r.j).map fun cook =>
      initial r.i ++ cook ++ food ++ lastWord r.p r.i

theorem paths : Short ∧ Long := ⟨short_iff.mp rfl,long_iff.mp rfl⟩

set_option maxHeartbeats 800000 in
theorem surface (r : Reading) :
    join (firstWord r.i) (secondWord r.j) (Clause.patientWord r.k) (table r.p r.i) =
      reference r := by
  rcases r with ⟨i,j,k,p⟩
  cases i <;> cases j <;> cases k <;> cases p <;> rfl

theorem exists_word (r : Reading) : reference r ≠ [] := by
  rcases r with ⟨i,j,k,p⟩
  cases j <;> cases k <;> exact List.cons_ne_nil _ _

theorem reject :
    withFirst "devaḥ" "bālena" = [] ∧
    withFirst "devās" "phalam" = [] ∧
    Sibilants.glideY {toY with sourceRu := false} = false ∧
    Hiatus.substitute Hiatus.hash {beforeB with origin := .lexical} = false := by
  decide +kernel

end Panini.Whole.Cooking
