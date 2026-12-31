import Panini.Whole.RuRecital
import Panini.Certified.VowelJunctions

/-!
# Two consecutive joint substitutions

The single o of the first merger can be the left position of the
second one. Preserve the contexts and compute the view for each
inspector at each individual merger.
-/

namespace Panini.Whole.Ru
open Batch Certified
open B126 (Phone)
open ConsonantChoice (PlaceInText Seen)

open VowelJunctions

def grade (xs ys : List String) : Fusion :=
  ⟨⟨6,1,87⟩,⟨xs,"a","u",ys⟩,"o",true⟩

def retain (xs ys : List String) : Fusion :=
  ⟨⟨6,1,109⟩,⟨xs,"o","a",ys⟩,"o",true⟩

def fused (f : Fusion) := f.joint.surface f.substitute

def sides (f : Fusion) : Sharing :=
  ⟨f,.constituent,f.joint.before ++ [f.substitute],f.substitute :: f.joint.after,fused f⟩

def combined (f : Fusion) :=
  mergeBoth ⟨f,fused f⟩ && share (sides f) &&
    inspect ⟨f,.ordinary,.satva,f.joint.source⟩ &&
    inspect ⟨f,.ordinary,.tuk,f.joint.source⟩

theorem span (f : Fusion) :
    combined f = true ↔ Scoped f := by
  have j := B127.jointReplacement f.joint f.substitute
  simp only [combined,Bool.and_eq_true,exactJoint.iff_spec,exactShare.iff_spec,
    exactInvisible.iff_spec,Asiddha,Shared,Single,sides,fused,j.1,j.2.1,j.2.2]
  simp

open Sandhi in
def uGrade : Window := ⟨basic .a,basic .u,true,[basic .o]⟩

open Sandhi in
def keepO : Sandhi.Context :=
  {w := ⟨basic .o,basic .a,true,[basic .o]⟩,padaEnd := true}

open Sandhi in
def expandO : Window := ⟨basic .o,basic .a,true,[basic .a,basic .v,basic .a]⟩

def normal (xs ys : List String) :=
  Sandhi.basicGuna uGrade && combined (grade xs ys)

def defaultO (xs ys : List String) :=
  Sandhi.endEng keepO && combined (retain xs ys)

theorem grading (xs ys : List String) : normal xs ys = true := by
  rw [normal,Bool.and_eq_true,Sandhi.exactGuna.iff_spec,span]
  exact ⟨⟨rfl,rfl,.u,rfl,by decide⟩,by simp [Scoped,grade]⟩

theorem retaining (xs ys : List String) : defaultO xs ys = true := by
  rw [defaultO,Bool.and_eq_true,Sandhi.exactEndEng.iff_spec,span]
  exact ⟨⟨rfl,.inr rfl,rfl,rfl,rfl⟩,by simp [Scoped,retain]⟩

theorem overlap :
    Sandhi.BeforeVowel Sandhi.ecRows expandO ∧ Sandhi.EndEng keepO :=
  ⟨(Sandhi.exactExpansion.iff_spec _).mp rfl,(Sandhi.exactEndEng.iff_spec _).mp rfl⟩

theorem feeds (xs ys : List String) :
    fused (grade xs ("a" :: ys)) = (retain xs ys).joint.source ∧
    fused (retain xs ys) = xs ++ "o" :: ys := ⟨rfl,rfl⟩

def vowels (f : Recital) (xs ys : List String) : Option (List String) :=
  if normal xs ("a" :: ys) then
    if !(blockers f).isEmpty then some (fused (grade xs ("a" :: ys)))
    else if defaultO xs ys then some (fused (retain xs ys))
    else none
  else none

theorem final_o (f : Recital) (xs ys : List String) :
    (vowels f xs ys = some (xs ++ "o" :: ys) ↔ ∀ g, ¬Reason f g) ∧
    (vowels f xs ys = some (xs ++ "o" :: "a" :: ys) ↔ ∃ g, Reason f g) := by
  have h : ys ≠ "a" :: ys := by
    intro q
    have k := congrArg List.length q
    simp at k
  simp only [vowels,grading,retaining,if_true,(feeds xs ys).1,(feeds xs ys).2,
    retain,B127.Junction.source,← blocked]
  cases l : blockers f with
  | nil => simp [h,fused,B127.Junction.surface]
  | cons b bs =>
    have k : ∃ g, g ∈ b :: bs := ⟨b,List.mem_cons_self⟩
    have v : ¬∀ g, g ∉ b :: bs := fun z => z b List.mem_cons_self
    simp only [List.isEmpty_cons,Bool.not_false,if_true,Option.some.injEq,
      List.append_cancel_left_eq,List.cons.injEq,true_and,k,v]
    simp [Ne.symm h]

end Panini.Whole.Ru
