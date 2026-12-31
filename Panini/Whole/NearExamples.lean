import Panini.Whole.NearMeaning

/-!
# Checks against the examples on 8.1.7

The citation words have conventional IAST while the joined display
omits spaces and the avagraha. The incoming contours are test inputs.
Only the second copy's low pitch is derived here.
-/

namespace Panini.Whole.Near
open Batch Certified
open Repetition (Form Nearness)

namespace Examples

def above : Input :=
  ⟨.above ⟨.urdhva,.loc,.place,none,.ordinary⟩,.spatial,[.udatta,.anudatta,.anudatta]⟩

def on : Input := ⟨.adhi,.spatial,[.udatta,.anudatta]⟩

def below : Input :=
  ⟨.direction ⟨some .adhara,.loc,.place⟩,.spatial,[.udatta,.anudatta]⟩

def village (i : Input) : Context := ⟨i,{},true,.ordinary "grāma" .masc,1⟩
def city : Context := ⟨below,{},true,.ordinary "nagara" .neuter,1⟩

def verse : Manner := {left := some 3,right := some 3}
def across : Manner := {left := some 3,right := some 4}
def yajus : Manner := {yajus := true}

theorem examples :
    (grammar false).outputs (village above) = ["upariuparigrāmam","uparyuparigrāmam"] ∧
    (grammar true).outputs (village on) = ["adhiadhigrāmam","adhyadhigrāmam"] ∧
    (grammar false).outputs city = ["adhodhonagaram"] ∧
    (grammar true).outputs {city with manner := across} = ["adhodhonagaram"] ∧
    (grammar true).outputs {city with manner := verse} = ["adhoadhonagaram"] ∧
    (grammar false).outputs {city with manner := yajus} = ["adhoadhonagaram"] := by
  decide +kernel

theorem denied :
    (grammar false).outputs (village {above with intent := .verticalOnly}) = [] ∧
    (grammar true).outputs (village {above with accents := [.udatta]}) = [] ∧
    (grammar false).outputs (village
      {above with source := .above ⟨.urdhva,.acc,.place,none,.ordinary⟩}) = [] ∧
    (grammar true).outputs {city with supplement := false} = [] ∧
    (grammar false).outputs {city with count := 0} = [] ∧
    (grammar false).outputs {city with noun := .ordinary "phala" .neuter} = [] := by
  decide +kernel

/-- Internal visarga in duḥkha lies outside the current ordinary
noun alphabet. Here the already inflected accusative is supplied. -/
def temporal : Input :=
  {above with intent := .temporal,source := .above ⟨.urdhva,.loc,.time,none,.ordinary⟩}

theorem time :
    let p := Echo.pair (unit temporal .upari)
    (.upari,p) ∈ generate temporal ∧
      (.upGlide,"uparyupariduḥkham") ∈ assemble {} .upari p "duḥkham" ∧
      (grammar false).outputs ⟨temporal,{},true,.ordinary "duḥkha" .neuter,1⟩ = [] := by
  decide +kernel

theorem no_supplement (s : Bool) (x : Context) (a : x.supplement = false) :
    run s x = [] := by
  apply Classical.byContradiction
  exact fun k => Bool.noConfusion (a.symm.trans ((productive s x).mp k).2.1)

end Examples
end Panini.Whole.Near
