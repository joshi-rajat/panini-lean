import Panini.Whole.HanStem
import Panini.Whole.MoodAugment
import Panini.Whole.DivStem
import Panini.Certified.Mood

/-!
# Two losses of s in first-person han

Only ordinary unprefixed agentive parasmaipada han, adādi, with an empty
class-sign slot and a single resolved pronoun candidate. Project liṅ from
either deliberation or a wish to attain an absent good. Exclude loṭ, Vedic
alternatives, other senses, voice assignment, accent and external contact.
StemReplacements treats third person. Here vas and mas both lose their own
s, but only the deliberative also loses the s of yāsuṭ. The same effective
class determines whether 2.4.42 introduces a new final a for 6.4.48.

Kāśikā on 2.4.35,42 contrasts vadhyāt and hanyāt, specifies the a-final
substitute and its loss, and treats the class as intended. See also 2.4.72.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
The four first-person spellings below are predictions, not examples from
that passage. The semantic inputs are analyses of the predication.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.161.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.173.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.116.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.99.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.104.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.48.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.79.htm
-/

namespace Panini.Whole.HanWish
open Batch Grammar Certified
open B062 (Sense)
open HanStem (Base)

structure Input where
  force : Mood.Sense
  good : Bool
  attained : Bool
  agent : Personal.Party
  pronoun : Option B018.Associate

def query (x : Input) : Mood.Query :=
  {proposed := .ling, sense := x.force, good := x.good, attained := x.attained}

def sense (x : Input) : Option Sense :=
  if Mood.run .direct Mood.blessing (Mood.two .ling .lot) (query x)
    then some .benediction
  else if x.force = .deliberation ∧
    Mood.run .direct Mood.directives (Mood.single .ling) (query x) = true
    then some .potential else none

def Intent (x : Input) : Sense → Prop
  | .benediction => x.force = .desire ∧ x.good = true ∧ x.attained = false
  | .potential => x.force = .deliberation

theorem sense_iff (x : Input) (s : Sense) : sense x = some s ↔ Intent x s := by
  have d : (x.force = .deliberation ∧
      Mood.run .direct Mood.directives (Mood.single .ling) (query x) = true) ↔
      x.force = .deliberation := by
    rw [Mood.exactDirectiveLing.iff_spec]
    exact ⟨And.left,fun h => ⟨h,.inl rfl,.inr (.inr (.inr (.inr (.inl h)))),rfl⟩⟩
  simp only [sense,d]
  by_cases h : x.force = .deliberation <;> cases s <;>
    simp [Mood.exactBenediction.iff_spec,Mood.Benediction,Mood.Verb,
      Mood.Blessing,Intent,query,h]

inductive Count where | pair | many
  deriving DecidableEq

def slot : Count → Personal.Agreement
  | .pair => ⟨.uttama,.dvi⟩
  | .many => ⟨.uttama,.bahu⟩

def pick : Option Personal.Agreement → Option Count
  | some ⟨.uttama,.dvi⟩ => some .pair
  | some ⟨.uttama,.bahu⟩ => some .many
  | _ => none

def count (x : Input) := pick (Personal.controller x.agent x.pronoun)

def Party (x : Input) (n : Count) :=
  B018.agree x.agent.id x.pronoun = .uttama ∧
    (if n = .pair then x.agent.count = 2 else 3 ≤ x.agent.count)

theorem count_iff (x : Input) (n : Count) : count x = some n ↔ Party x n := by
  have p (a : Option Personal.Agreement) : pick a = some n ↔ a = some (slot n) := by
    rcases a with _ | ⟨h,v⟩
    · cases n <;> decide
    · cases h <;> cases v <;> cases n <;> decide
  rw [count,p]
  cases n <;> simp [slot,Personal.controller_iff,Personal.CountFits,Party,eq_comm]

def plan (c : B063.Class) : CompoundGender.Plan :=
  ⟨.strike,.ling,if c = .ardhadhatuka then .ardha else .sarva,.parasmai⟩

def replace (c : B063.Class) :=
  CompoundGender.check (CompoundGender.rootActions .optative)
    ⟨plan c,Base.vadha.name⟩

def current (c : B063.Class) : Base := if replace c then .vadha else .han

def classOf : Sense → B063.Class
  | .benediction => .ardhadhatuka
  | .potential => .sarvadhatuka

theorem designated (s : Sense) (n : Count) :
    MoodAugment.classify s (slot n) = classOf s := by
  rw [MoodAugment.class_iff,MoodAugment.Effective,← Absolutives.exactSarva.iff_spec,
    ← Absolutives.exactBenediction.iff_spec]
  cases s <;> cases n <;> decide

theorem replace_iff (c : B063.Class) : replace c = true ↔ c = .ardhadhatuka := by
  rw [replace,CompoundGender.exactHanLing.iff_spec]
  cases c <;> simp [CompoundGender.rootSpec,CompoundGender.prescription,plan,Base.name]

-- connects: Panini.Whole.MoodAugment | Panini.Certified.CompoundGender | substitution | The effective class of the intended vas or mas determines whether han changes before that very liṅ.
theorem substitution (s : Sense) (n : Count) :
    current (MoodAugment.classify s (slot n)) = .vadha ↔ s = .benediction := by
  rw [designated]
  cases s <;> simp [current,replace_iff,classOf]

/-- The lexeme and class are those of han. Read sounds from the actual
replacement. Only ordinary liṅ offers śap, which adādi immediately loses. -/
def seed (c : B063.Class) (u : String) : PastStems.Input :=
  {root := .lex "han", gana := .ad, current := none, next := .other u,
   sarva := c == .sarvadhatuka,
   form := match current c with
     | .han => .vocalized [.c "h"] .a ["n"]
     | .vadha => .vocalized [.c "v",.v .a,.c "dh"] .a []}

def sap (c : B063.Class) (u : String) :=
  PastStems.run PastStems.sap (PastStems.trial (seed c u) .sap)

def direct (c : B063.Class) (u : String) :=
  let q := PastStems.trial (seed c u) .sap
  if sap c u then RootChanges.sapBy .luk
    ⟨if q.x.gana == .ad then .adadi else .other,
      if q.out.slot == .sap then .sap else .other,.luk⟩
  else c == .ardhadhatuka

-- connects: Panini.Whole.DivStem | Panini.Certified.RootChanges | contact | The offered śap is the actual target of adādi luk. A blessing has no sign to delete.
theorem contact (c : B063.Class) (u : String) :
    (sap c u = true ↔ c = .sarvadhatuka) ∧ direct c u = true := by
  have h : sap c u = true ↔ c = .sarvadhatuka := by
    rw [sap,PastStems.exactSap.iff_spec,PastStems.Sap,DivStem.gives_iff]
    simp [PastStems.trial,PastStems.Stem,PastStems.Vacant,PastStems.Agent,seed]
  refine ⟨h,?_⟩
  simp only [direct,h]
  split
  · rw [RootChanges.exactAd.iff_spec]
    exact ⟨rfl,rfl,rfl⟩
  · rename_i hn
    cases c <;> simp_all

/-- IAST is used only for the final single-letter a/n test and the s scan.
The digraph dh is never queried as two sounds. -/
def edge (c : B063.Class) (b : Base) (u : String) : StemChanges.Final :=
  let w := b.name.toList
  {left := w.dropLast, last := w.getLast?.getD ' ',
   following := {tag := .ling, sounds := u.toList, secondary := c == .ardhadhatuka},
   out := w.dropLast}

def lose (c : B063.Class) (b : Base) (u : String) :=
  StemChanges.lastRun StemChanges.shortA [.omit] (edge c b u)

theorem lose_iff (c : B063.Class) (b : Base) (u : String) :
    lose c b u = true ↔ c = .ardhadhatuka ∧ b = .vadha := by
  rw [lose,StemChanges.exactShortA.iff_spec,StemChanges.ShortA]
  cases b <;> simp [edge,Base.name]

def stem (c : B063.Class) (u : String) :=
  if lose c (current c) u then String.mk (edge c (current c) u).out else (current c).name

-- connects: Panini.Certified.CompoundGender | Panini.Certified.StemChanges | loss | Looking back at han instead of the selected vadha would miss the short vowel.
theorem loss (c : B063.Class) (u : String) :
    stem c u = if c = .ardhadhatuka then "vadh" else "han" := by
  cases c <;> simp only [stem,lose_iff,current,replace_iff,reduceCtorEq,
    eq_self_iff_true,and_self,false_and,if_true,if_false] <;> rfl

def tailWord : Count → String
  | .pair => "va"
  | .many => "ma"

def supply (s : Sense) (n : Count) :=
  let a := slot n
  if AgreementEndings.sharedRun .s ⟨MoodAugment.cell s a,MoodAugment.base a⟩
    then (MoodAugment.insertions s a).map (fun e => AgreementEndings.spell e.1)
    else []

-- connects: Panini.Certified.AgreementEndings | Panini.Whole.MoodAugment | supply_eq | Loss of the s of vas and mas precedes the insertion that supplies a different s.
theorem supply_eq (s : Sense) (n : Count) : supply s n = ["yās" ++ tailWord n] := by
  have body : AgreementEndings.sharedRun .s
      ⟨MoodAugment.cell s (slot n),MoodAugment.base (slot n)⟩ = true := by
    rw [AgreementEndings.exactSecondaryS.iff_spec]
    cases s <;> cases n <;> exact ⟨by decide,rfl,rfl,by decide,rfl⟩
  have i : MoodAugment.Inserted s (slot n) (MoodAugment.marked s (slot n)) := by
    rw [← MoodAugment.insertions_iff,MoodAugment.insertions_eq]
    exact List.mem_singleton.mpr rfl
  simp only [supply,body,if_true,MoodAugment.insertions_eq,List.map_cons,List.map_nil]
  rcases i with ordinary | wish
  · have eq := ordinary.2.2
    dsimp only at eq
    rw [eq]
    cases n <;> rfl
  · have eq := wish.2.2
    dsimp only at eq
    rw [eq]
    cases n <;> rfl

def trim (c : B063.Class) (u : String) :=
  let t := u.toList
  if AugmentChoices.deleteRun
      ⟨if c = .sarvadhatuka then .sarva else .ardha,.ling,
       t.dropLast,t.getLast?.getD ' ',B168.deleteS t⟩
    then String.mk (B168.deleteS t) else u

theorem trim_eq (c : B063.Class) (n : Count) :
    trim c ("yās" ++ tailWord n) =
    (if c = .sarvadhatuka then "yā" else "yās") ++ tailWord n := by
  have d (l : List Char) (z : Char) :
      AugmentChoices.deleteRun
        ⟨if c = .sarvadhatuka then .sarva else .ardha,.ling,l,z,
          B168.deleteS (l ++ [z])⟩ = true ↔ c = .sarvadhatuka := by
    rw [AugmentChoices.exactDelete.iff_spec,AugmentChoices.Delete]
    cases c with
    | ardhadhatuka => simp
    | sarvadhatuka =>
      exact iff_of_true ⟨rfl,rfl,_,AugmentChoices.strip_complete l,by simp [B168.deleteS]⟩ rfl
  have letters : ("yās" ++ tailWord n).toList =
      ['y','ā','s',if n = .pair then 'v' else 'm'] ++ ['a'] := by cases n <;> rfl
  simp only [trim,letters,List.dropLast_concat,List.getLast?_concat,Option.getD_some,d]
  cases c <;> cases n <;> rfl

def forms (s : Sense) (n : Count) : List String :=
  let c := MoodAugment.classify s (slot n)
  ((supply s n).filter (direct c)).map fun u => stem c u ++ trim c u

def word (s : Sense) (n : Count) :=
  (if s = .benediction then "vadhyās" else "hanyā") ++ tailWord n

-- connects: Panini.Certified.StemChanges | Panini.Certified.AugmentChoices | forms_eq | With the same effective class, the loss of the substitute's a and loss of the augment's s are complementary.
theorem forms_eq (s : Sense) (n : Count) : forms s n = [word s n] := by
  simp only [forms,designated,supply_eq,List.filter_cons,(contact _ _).2,
    if_true,List.filter_nil,List.map_cons,List.map_nil,loss,trim_eq]
  cases s <;> cases n <;> rfl

def run (x : Input) : List String :=
  (sense x).toList.flatMap fun s => (count x).toList.flatMap (forms s)

def Derives (x : Input) (w : String) :=
  ∃ s n, Intent x s ∧ Party x n ∧ w = word s n

theorem sound_complete (x : Input) (w : String) : w ∈ run x ↔ Derives x w := by
  simp only [run,List.mem_flatMap,Option.mem_toList,Option.mem_def,sense_iff,count_iff,
    forms_eq,List.mem_singleton,Derives,← exists_and_left]

theorem progress (x : Input) :
    ((∃ s, Intent x s) ∧ (∃ n, Party x n)) ↔ ∃ w, w ∈ run x := by
  simp only [sound_complete,Derives]
  constructor
  · rintro ⟨⟨s,h⟩,n,p⟩
    exact ⟨_,s,n,h,p,rfl⟩
  · rintro ⟨_,s,n,h,p,_⟩
    exact ⟨⟨s,h⟩,n,p⟩

/-- Two option projections, one finite augment list and structural scans
of its sole member. No iteration over the number of participants. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  unfold run
  cases sense x <;> cases count x <;> simp [forms_eq]

private def sample (s : Mood.Sense) (k : Nat) : Input :=
  ⟨s,true,false,⟨9,k⟩,some ⟨.asmad,9,.understood⟩⟩

theorem predictions :
    run (sample .desire 2) = ["vadhyāsva"] ∧ run (sample .desire 4) = ["vadhyāsma"] ∧
    run (sample .deliberation 2) = ["hanyāva"] ∧
    run (sample .deliberation 3) = ["hanyāma"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    run {sample .desire 2 with attained := true} = [] ∧
    run {sample .desire 4 with pronoun := some ⟨.asmad,8,.spoken⟩} = [] ∧
    run (sample .desire 1) = [] ∧
    "hanyāsva" ∉ run (sample .desire 2) ∧ "vadhayāsva" ∉ run (sample .desire 2) ∧
    "vadhyāma" ∉ run (sample .deliberation 3) ∧
    lose .ardhadhatuka .han "yāsva" = false ∧ lose .sarvadhatuka .vadha "yāsva" = false := by
  rw [predictions.1,predictions.2.2.2]
  exact ⟨rfl,rfl,rfl,by decide,by decide,by decide,rfl,rfl⟩

end Panini.Whole.HanWish
