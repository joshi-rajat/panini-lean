import Panini.Whole.GenitiveJoin
import Panini.Certified.RootChanges
import Panini.Certified.WordJoins
import Panini.Certified.NominalBases

/-!
# Will the internal genitive ending survive?

Test the four exceptions in 6.3.21–24 at the member junction,
after formation. Each option relaxes the demand in its own pair of
rules. If two unrelated demands overlap, both constraints must allow
deletion. That convention is explicit, including for combinations
whose lexical realizability is not established here.
-/

namespace Panini.Whole.Retention
open Batch Certified WordJoins
open B063 (Count sup)
open B145 (Role)

def number : Count → RootChanges.Number
  | .sg => .sg | .du => .du | .pl => .pl

structure Site where
  left : String
  right : String
  n : Count
  first : Role := .other
  second : Role := .other
  abuse : Bool := false

def Site.ending (s : Site) := some (sup .gen s.n)

def query (s : Site) (out : Option String) : Genitive :=
  ⟨⟨{left := {key := s.left},right := {key := s.right}},.gen,s.n,out⟩,
    s.first,s.second,s.abuse⟩

def inside (s : Site) : RootChanges.Internal :=
  ⟨.sup .sixth (number s.n),.pratipadika,.luk⟩

def heading (n : Nat) := NominalBases.alukHead ⟨n,[],[.aluk,.followingMember]⟩

theorem scope (n : Nat) : heading n = true ↔ 2 ≤ n ∧ n ≤ 24 := by
  simp only [heading,NominalBases.exactAluk.iff_spec,NominalBases.AlukHead,
    List.mem_range'_1]
  simp
  omega

def insult (s : Site) := heading 21 && issue Genitive.abuse .preserve (query s s.ending)
def son (s : Site) := heading 22 && issue sonInsult .optional (query s none)
def pair (s : Site) := heading 23 && issue relation .preserve (query s s.ending)
def family (s : Site) := heading 24 && issue kin .optional (query s none)

def Related (s : Site) := FinalR s.left ∧ Relation s.first ∧ Relation s.second
def Special (s : Site) := (s.right = "svasṛ" ∨ s.right = "pati") ∧ s.second = .kin

theorem at_site (s : Site) (o) : AtGenitive (query s o) := ⟨rfl,_,rfl⟩

theorem ending (s : Site) : CaseRetention.Retained (query s s.ending).cell :=
  ⟨_,rfl,(B063.readSupIff ..).mpr rfl⟩

theorem bare (s : Site) : CaseRetention.EitherForm (query s none).cell := .inr rfl

theorem insult_iff (s : Site) : insult s = true ↔ s.abuse = true := by
  simp [insult,scope,exactInsult.iff_spec,Insult,at_site,ending]
  rfl

theorem son_iff (s : Site) : son s = true ↔ s.abuse = true ∧ s.right = "putra" := by
  simp [son,scope,exactSon.iff_spec,SonInsult,at_site,bare]
  rfl

theorem pair_iff (s : Site) : pair s = true ↔ Related s := by
  simp [pair,scope,exactRelations.iff_spec,Linked,at_site,ending]
  rfl

theorem family_iff (s : Site) : family s = true ↔ Related s ∧ Special s := by
  simp [family,scope,exactKin.iff_spec,Kin,at_site,bare]
  simp only [query,Related,Special,and_assoc]
  unfold Relation
  by_cases k : s.second = .kin <;> simp [k]

theorem luk (s : Site) : RootChanges.internalLuk (inside s) = true :=
  (RootChanges.exactInternal.iff_spec _).mpr ⟨.inr rfl,⟨_,_,rfl⟩,rfl⟩


def keep (s : Site) := insult s || pair s
def drop (s : Site) :=
  RootChanges.internalLuk (inside s) && (!insult s || son s) && (!pair s || family s)

def Keep (s : Site) := s.abuse = true ∨ Related s
def Drop (s : Site) := (s.abuse = true → s.right = "putra") ∧ (Related s → Special s)

theorem keep_iff (s : Site) : keep s = true ↔ Keep s := by
  rw [keep,Bool.or_eq_true,insult_iff,pair_iff,Keep]

theorem drop_iff (s : Site) : drop s = true ↔ Drop s := by
  simp only [drop,luk,Bool.and_eq_true,true_and,Bool.or_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,insult_iff,son_iff,pair_iff,family_iff,Drop]
  by_cases a : s.abuse = true <;> by_cases b : Related s <;> simp [a,b]

def choices (s : Site) :=
  (if keep s then [s.ending] else []) ++ (if drop s then [none] else [])

def Permits (s : Site) (o : Option String) :=
  (Keep s ∧ ∃ a, o = some a ∧ (.gen,s.n) ∈ B063.readSup a) ∨
  (Drop s ∧ o = none)

-- connects: Panini.Certified.RootChanges | Panini.Certified.WordJoins | choices_iff | The general internal luk proposal competes with four scoped retention rules at the same genitive and number.
theorem choices_iff (s : Site) (o : Option String) : o ∈ choices s ↔ Permits s o := by
  have h : (∃ a, o = some a ∧ (.gen,s.n) ∈ B063.readSup a) ↔ o = s.ending := by
    simp [Site.ending,B063.readSupIff]
  unfold choices
  split <;> split <;> simp_all only [Permits,h,← keep_iff,← drop_iff]
  all_goals simp_all

theorem total (s : Site) : choices s ≠ [] := by
  by_cases k : Keep s
  · exact List.ne_nil_of_mem ((choices_iff s s.ending).mpr (.inl ⟨k,_,rfl,(B063.readSupIff ..).mpr rfl⟩))
  · have d : Drop s := ⟨fun a => (k (.inl a)).elim,fun r => (k (.inr r)).elim⟩
    exact List.ne_nil_of_mem ((choices_iff s none).mpr (.inr ⟨d,rfl⟩))

theorem unique (s : Site) : (choices s).Nodup := by
  unfold choices
  split <;> split <;> simp [Site.ending]

theorem only_luk (s : Site) (a : s.abuse = false) (r : ¬Related s) :
    choices s = [none] := by
  have k : keep s = false := by simp [← Bool.not_eq_true,keep_iff,Keep,a,r]
  have d : drop s = true := (drop_iff _).mpr (by simp [Drop,a,r])
  simp [choices,k,d]

theorem either (s : Site) :
    choices s = [s.ending,none] ↔ Keep s ∧ Drop s := by
  simp only [← keep_iff,← drop_iff,choices]
  split <;> split <;> simp_all [Site.ending]

theorem controls (n : Count) :
    choices ⟨"caura","kula",n,.other,.other,true⟩ = [some (sup .gen n)] ∧
    choices ⟨"caura","putra",n,.other,.kin,true⟩ = [some (sup .gen n),none] ∧
    choices ⟨"pitṛ","antevāsin",n,.kin,.learning,false⟩ = [some (sup .gen n)] ∧
    choices ⟨"mātṛ","svasṛ",n,.kin,.kin,false⟩ = [some (sup .gen n),none] ∧
    choices ⟨"pitṛ","dhana",n,.kin,.other,false⟩ = [none] := by
  cases n <;> decide

end Panini.Whole.Retention
