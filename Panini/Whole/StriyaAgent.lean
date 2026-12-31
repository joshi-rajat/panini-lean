import Panini.Whole.StriyaRead

/-!
# From an ṛ-final nominal to the nominative in rī

A simple primary stem with final ṛ is supplied in technical IAST.
The lexical citation is the supplied word itself. Do not let a missing
second copy of the citation circumvent the svasrādi veto.
The supported path has ṅīp and ordinary internal vowel contact.
Absence of this path makes no prediction about the bare declension.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
-/

namespace Panini.Whole.Striya
open Batch Certified Feminines

def agentBase (p : List Char) : Stem :=
  let w := String.mk (p ++ ['ṛ'])
  {word := w,citation := w}

def live (p : List Char) :=
  VanStem.original (agentBase p) .ngip

theorem canContinue (p : List Char) :
    (live p,"su") ∈ casesOf (agentBase p) .nom .sg ↔ ¬ Svasradi (agentBase p) := by
  let s := agentBase p
  have f : Feminine s := ⟨rfl,rfl⟩
  have r : VanStem.RN s := ⟨f,Or.inl ⟨p,rfl⟩⟩
  have u : ¬ VanStem.Van s := by
    rintro ⟨_,_,xs,e⟩
    have l := congrArg List.getLast? e
    simp [s,agentBase] at l
  have q : VanStem.Ban s ↔ Svasradi s := by
    simp [VanStem.Ban,f,show s.sat = false from rfl]
  have z : ¬ VanStem.Block s := by
    rintro ⟨_,⟨xs,e⟩ | a⟩
    · have l := congrArg List.getLast? e
      simp [s,agentBase] at l
    · exact (by decide : Kind.simple ≠ .bahuvrihi) a.1
  rw [resolved]
  change (VanStem.Reading s (VanStem.original s .ngip) ∧ "su" = "su") ↔ ¬ Svasradi s
  constructor
  · rintro ⟨⟨_,_,h⟩ | ⟨n,_⟩,_⟩
    · cases h
    · exact mt q.mpr n
  · exact fun n => ⟨Or.inr ⟨mt q.mp n,Or.inl ⟨r,Or.inl ⟨z,Or.inr ⟨u,rfl⟩⟩⟩⟩,rfl⟩

def ya : Sandhi.Window :=
  ⟨Sandhi.basic .«ṛ»,Sandhi.ii,true,[Sandhi.basic .r,Sandhi.ii]⟩

def deleteS : LexicalChanges.LossSite :=
  ⟨[.p .r],.ii,.ngi,.su,false,.p .s,[],[.p .r,.ii]⟩

def surfaceR (p : List Char) :=
  if (casesOf (agentBase p) .nom .sg).contains (live p,"su") &&
    AgeStem.audible .ngip == [B008.oral .ii] &&
    EkaCopy.residue .nominative == [.c .s] &&
    Sandhi.beforeVowel Sandhi.yan ya && LexicalChanges.loss68 deleteS
  then some (String.mk (p ++ ['r','ī'])) else none

def EvidenceR (p : List Char) (w : String) :=
  ¬ Svasradi (agentBase p) ∧
  AgeStem.Emission .ngip (AgeStem.pieces .ngip) (.ngip,[B008.oral .ii]) ∧
  Sandhi.BeforeVowel Sandhi.yanRows ya ∧ LexicalChanges.EndingLoss deleteS ∧
  w = String.mk (p ++ ['r','ī'])

-- connects: Panini.Whole.VanStem | Panini.Certified.LexicalChanges | deriveR | A surviving occurrence of ṅīp licenses an actual long vowel, allowing the residue of su to disappear after rī.
theorem deriveR (p : List Char) (w : String) : surfaceR p = some w ↔ EvidenceR p w := by
  have e := (AgeStem.emitted .ngip (AgeStem.pieces .ngip)
    (.ngip,[B008.oral .ii])).mpr ⟨rfl,rfl⟩
  have i : (AgeStem.audible .ngip == [B008.oral .ii]) = true := rfl
  have u : (EkaCopy.residue .nominative == [.c .s]) = true := rfl
  simp only [surfaceR,Option.ite_none_right_eq_some,Bool.and_eq_true,List.contains_iff,
    canContinue,i,u,and_true,Sandhi.exactGlide.iff_spec,LexicalChanges.exactEnding.iff_spec,
    Option.some.injEq,EvidenceR,e,true_and,and_assoc,eq_comm (a := w)]

theorem agentWords (p : List Char) (w : String) :
    surfaceR p = some w ↔ ¬ Svasradi (agentBase p) ∧ w = String.mk (p ++ ['r','ī']) := by
  have g := (Sandhi.exactGlide.iff_spec ya).mp rfl
  have h := (LexicalChanges.exactEnding.iff_spec deleteS).mp rfl
  have e := (AgeStem.emitted .ngip (AgeStem.pieces .ngip)
    (.ngip,[B008.oral .ii])).mpr ⟨rfl,rfl⟩
  simp [deriveR,EvidenceR,g,h,e]

theorem familyControls :
    surfaceR "kart".toList = some "kartrī" ∧
    surfaceR "hart".toList = some "hartrī" ∧
    surfaceR "svas".toList = none ∧
    surfaceR "māt".toList = none ∧ surfaceR "duhit".toList = none := by
  decide +kernel

end Panini.Whole.Striya
