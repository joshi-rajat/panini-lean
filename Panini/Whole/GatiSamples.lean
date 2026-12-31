import Panini.Whole.GatiDiv

/-!
# Controlled changes of one feature

The spans below are constructed inputs. The root key stands for the
central position. The examples are not quotations or attestations.
-/

namespace Panini.Whole.Gati
open Batch Certified.Particles

def linkedWord (w : String) : Word := {item := .lexeme w,related := [1]}

def salt : Word := {linkedWord "lavaṇam" with finalState := true}
def actual : Word := {salt with affixes := [.cvi]}
def echo : Word := {item := .imitation "ṭaṭa",related := [1]}
def cover : Word := {linkedWord "tiras" with meaning := .concealment}

def fixture (ws : List Word) : Span := ⟨⟨1,.krn,false⟩,"kṛ",ws,[]⟩

def ordinary (ws : List Word) := enumerate true (left (fixture ws))

theorem options :
    ordinary [cover] = [[.plain],[.gati]] ∧
    ordinary [salt] = [[.plain],[.gati]] ∧
    ordinary [actual] = [[.gati]] ∧
    ordinary [{salt with initial := true}] = [[.plain]] ∧
    ordinary [cover,salt] = [[.plain,.plain],[.gati,.plain],[.gati,.gati]] ∧
    (vedic (left (fixture [cover,salt]))).length = 4 := by
  decide +kernel

theorem order :
    ordinary [echo] = [[.gati]] ∧
    ordinary [echo,linkedWord "iti"] = [[.plain,.plain]] ∧
    ordinary [echo,linkedWord "ca"] = [] ∧
    explain true (left (fixture [echo,linkedWord "ca"])) = some (.interruption 0 1) ∧
    explain false (right {fixture [] with after := [echo]}) = some (.following 0) := by
  decide +kernel

namespace Div

def trial (ws : List Word) : Input :=
  {event := 1,verb := "div",before := ws,after := [],text := .ordinary,
    sense := .trade,argument := ⟨⟨1,2,.object⟩,[]⟩}

def forms (ws : List Word) := test.language false (trial ws) Stake.gold 1

theorem contrast :
    forms [linkedWord "puras"] = ["dhanasya"] ∧
    forms [linkedWord "prati",linkedWord "puras"] = ["dhanam","dhanasya"] ∧
    forms [linkedWord "prati",{linkedWord "puras" with morph := .inflected}] = [] ∧
    forms [linkedWord "prati",{linkedWord "puras" with related := [2]}] = [] ∧
    forms [linkedWord "prati",echo] = ["dhanam","dhanasya"] := by
  decide +kernel

end Div
end Panini.Whole.Gati
