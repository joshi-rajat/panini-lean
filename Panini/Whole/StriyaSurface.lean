import Panini.Whole.StriyaResolved
import Panini.Whole.EkaCopy
import Panini.PluralTrace

/-!
# Four case slots after ṭāp on a short-a nominal

This study starts at AgeStem, retaining its interpretation and scope.
Only a winning ṭāp is followed. Other suffixes have their own treatments.
We work at pause, without address, further lexical overrides or accent.
The dual genitive and locative are separate history labels. They have
one spelling even after adding the ending and applying the pause rule.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.105.htm
-/

namespace Panini.Whole.Striya
open Batch Certified
open B063 (Case Count)

inductive Slot where
  | subject | instrument | genitive | locative
  deriving DecidableEq, Repr

def Slot.caseOf : Slot → Case
  | .subject => .nom
  | .instrument => .instr
  | .genitive => .gen
  | .locative => .loc

def Slot.number : Slot → Count
  | .subject | .instrument => .sg
  | _ => .du

def Slot.tag (k : Slot) := B063.sup k.caseOf k.number

def Slot.tail : Slot → List Char
  | .subject => ['ā']
  | .instrument => ['a','y','ā']
  | .genitive | .locative => ['a','y','o','ḥ']

def gradeSite (dual : Bool) : VowelStrength.Query :=
  {last := .aa, history := .ap, gender := .feminine,
   ending := if dual then .du .os else .sg .ta,
   right := if dual then [.o,.s] else [.a],proposed := VowelStrength.change .e}

def contact (dual : Bool) : Sandhi.Window :=
  let v := if dual then Sandhi.basic .o else Sandhi.aa
  ⟨Sandhi.basic .e,v,true,[Sandhi.basic .a,Sandhi.basic .y,v]⟩

def mergeSite : Sandhi.Window := ⟨Sandhi.basic .a,Sandhi.aa,true,[Sandhi.aa]⟩
def lossSite : LexicalChanges.LossSite := ⟨[],.aa,.aap,.su,false,.p .s,[],[.aa]⟩

def boundary (dual : Bool) :=
  VowelStrength.apE (gradeSite dual) && Sandhi.beforeVowel Sandhi.ec (contact dual)

theorem allowed (dual : Bool) : boundary dual = true := by
  rw [boundary,Bool.and_eq_true,VowelStrength.exactAp.iff_spec,Sandhi.exactExpansion.iff_spec]
  constructor
  · cases dual <;> simp [gradeSite,VowelStrength.apSpec,VowelStrength.Ap,VowelStrength.change]
  · apply (Sandhi.exactExpansion.iff_spec _).mp
    cases dual <;> decide

def realize (b : List Char) (u : String) : Option String :=
  if Sandhi.homogeneous mergeSite then
    match u with
    | "su" =>
      if EkaCopy.residue .nominative == [.c .s] && LexicalChanges.loss68 lossSite
      then some (String.mk (b ++ ['ā'])) else none
    | "ṭā" =>
      if EkaCopy.residue .instrumental == [B008.oral .aa] && boundary false
      then some (String.mk (b ++ ['a','y','ā'])) else none
    | "os" =>
      if boundary true then Conflict.Transfer.Trace.finish (b ++ ['a','y','o']) else none
    | _ => none
  else none

theorem realized (b : List Char) (k : Slot) :
    realize b k.tag = some (String.mk (b ++ k.tail)) := by
  have merge : Sandhi.homogeneous mergeSite = true := by
    rw [Sandhi.exactHomogeneous.iff_spec]
    exact ⟨rfl,Sandhi.aa,Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩,rfl⟩
  have loss : LexicalChanges.loss68 lossSite = true := by
    rw [LexicalChanges.exactEnding.iff_spec]
    simp [LexicalChanges.EndingLoss,lossSite,show (B126.Phone.p .s).hal = true by decide]
  unfold realize
  rw [if_pos merge]
  cases k with
  | subject =>
    change (if (_ && LexicalChanges.loss68 lossSite) = true then _ else _) = _
    rw [loss]
    rfl
  | instrument =>
    change (if (_ && boundary false) = true then _ else _) = _
    rw [allowed]
    rfl
  | genitive | locative =>
    change (if boundary true then Conflict.Transfer.Trace.finish (b ++ ['a','y','o']) else none) = _
    rw [allowed,if_pos rfl,Conflict.Transfer.Trace.final_s]
    simp [Slot.tail]

end Panini.Whole.Striya
