import Panini.Whole.AddressDifference

/-!
# Constructed controls for the address model

Prior entries and their co-reference are externally supplied. The
test with ām puts it just behind an optional vocative, so the restored
word itself supplies the one-word gap.
-/

namespace Panini.Whole.Calls
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour nighata)

def exampleOf (code stem : String) (n : Nat) : Address.Input :=
  ⟨code,stem,n,⟨1,[(.call,1)]⟩⟩

def simple (n : Nat) : Scene :=
  {noun := exampleOf "rAm" "rāma" n,attributes := ["name"]}

def scholars : Scene :=
  {noun := exampleOf "vEyAkaraR" "vaiyākaraṇa" 3,attributes := ["brahmin","grammarian"]}

def invocation (k : String) (n : Number) (i : Nat) (attrs : List String) : Prior :=
  ⟨⟨{key := k,kind := .sup,vocative := true,number := n},i,attrs⟩,.internal⟩

def plural := invocation "brāhmaṇāḥ" .plural 1 ["brahmin"]
def single := invocation "brāhmaṇa" .singular 1 ["brahmin"]
def particle : Prior := ⟨⟨{key := "ām",kind := .nipata},2,[]⟩,.internal⟩
def ordinary : Prior := ⟨⟨{key := "vadati",kind := .tin},3,[]⟩,.internal⟩

def sample (xs : List Prior) (a : Bool := false) : Scene :=
  {scholars with left := xs,away := a}

def showMasks (s : Scene) := (generate s).map fun (r,o) => (r.2,o.2.head?)

def firsts (s : Scene) := (quick s).map fun o => o.2.head?


theorem basic :
    ([0,1,2,3].map fun n => quick (simple n)) =
      [[],[("rāma",[.udatta,.anudatta])],[("rāmau",[.udatta,.anudatta])],
       [("rāmāḥ",[.udatta,.anudatta])]] := by decide

theorem rejected :
    quick {simple 1 with noun := {(simple 1).noun with acts := ⟨2,[(.call,1)]⟩}} = [] ∧
    quick {simple 1 with noun := exampleOf "rAm" "soma" 1} = [] ∧
    Address.decode "rāmaḥ" = [] := by decide

theorem shift :
    showMasks (sample [plural]) =
      [([true],some .anudatta),([false],some .udatta)] ∧
    showMasks (sample [plural,single]) =
      [([true,false],some .anudatta),([false,true],some .anudatta)] ∧
    showMasks (sample [plural,particle] true) =
      [([true,true],some .udatta),([false,true],some .anudatta)] ∧
    showMasks (sample [plural,ordinary,particle] true) =
      [([true,true,true],some .anudatta),([false,true,true],some .udatta)] := by
  decide

theorem controls :
    firsts (sample [plural,particle,particle] true) = [some .udatta,some .udatta] ∧
    firsts (sample [plural,ordinary]) = [some .anudatta,some .anudatta] ∧
    firsts (sample [invocation "brāhmaṇāḥ" .plural 2 ["brahmin"]]) = [some .udatta] ∧
    firsts (sample [invocation "vaiyākaraṇāḥ" .plural 1 scholars.attributes]) =
      [some .udatta] ∧
    firsts {sample [single] with opening := .rc} = [some .udatta] := by decide

def lengths (w : String) := (Address.decode w).map fun (c,s,_) =>
  (c,(Address.high (exampleOf c s 1)).length)

theorem boundaries :
    lengths "maitra" = [("mEtr",2),("maitr",3)] ∧
    lengths "bhāva" = [("BAv",2),("bhAv",2)] := by decide

end Panini.Whole.Calls
