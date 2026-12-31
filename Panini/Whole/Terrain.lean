import Panini.Certified.Fields
import Panini.Certified.Interpretation
import Panini.Certified.RootChanges
import Panini.Whole.Pass

/-!
# When the same particle gives a name, a quality or an indeclinable

One particle in one analysed use supplies the questions for 5.2.27–34.
The two ca extensions keep the earlier prescription of kaṭac. The
alternatives from ni include a change of base *paired* with a suffix.
Direct naming constrains both a bodily feature and a site's relation to
a mountain. The name of a mountain site includes its stipulated feminine
form. The other results are marked attachments, before phonology. We
retain the cited cika in that representation.

The outer suffix then determines the 1.1.38 grant. This controls luk of
an immediately following supplied sup at 2.4.82. Keeping the slot means
only that this grant does not remove it. This is a boundary test, with
no claim that every supplied case and number is independently licensed.
There is no intervening compound or independent ground for avyaya status.
We do not infer interpretations from text or model secondary transfers,
supplementary vārttika suffixes, the nominal bases of 5.2.18–26, verbal
prefix composition, accent or subsequent inflection.

Kāśikā on the inherited choices, order of substitutions and direct names
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
Nyāsa on the participant requirement and Kāśikā on the mountain referent
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.29.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.34.htm
The separate reading of vi and nañ, the Bālamanoramā enumeration used
in Interpretation and the following case ending
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.27.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.38.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.82.htm
-/

namespace Panini.Whole.Terrain

open Certified
open Fields (Product Stipulated Part Ground)
open CompoundGender (check check_iff)
open Interpretation (Layer)
open RootChanges (GrCase Number Host)

inductive Use where
  | apart
  | action (participants : List Nat)
  | bend (part : Part)
  | land (reference : Ground) (position : Fields.Terrain)
  | other
  deriving DecidableEq

structure Input where
  word : String
  meaning : Use
  named : Bool := false

inductive Plan where
  | marked (issuer : Nat) (attachment : Product)
  | name (term : Stipulated)
  deriving DecidableEq

def Plan.source : Plan → Nat
  | .marked n _ => n
  | .name _ => 34

/-- Track the prescription of the affix even when 30 extends its domain. -/
def fromAva (p : Product) : Plan :=
  .marked (if p = .affix "ava" "kaṭac" then 29 else 30) p

def propose (x : Input) : List Plan :=
  match x.meaning with
  | .apart => (Fields.apart ⟨x.word,.separate⟩).map (.marked 27)
  | .action xs =>
    let p : Fields.Particle := ⟨x.word,.action xs⟩
    (Fields.action ["vi"] ["śālac","śaṅkaṭac"] p).map (.marked 28) ++
    (Fields.action ["sam","pra","ud","vi"] ["kaṭac"] p).map (.marked 29) ++
    (Fields.action ["ava"] ["kuṭārac","kaṭac"] p).map fromAva
  | .bend part =>
    let c : Fields.Curve := ⟨x.word,.bend part,x.named⟩
    (Fields.shape "ava" [("ava","ṭīṭac"),("ava","nāṭac"),("ava","bhraṭac")] c).map (.marked 31) ++
    (Fields.shape "ni" [("ni","biḍac"),("ni","birīsac")] c).map (.marked 32) ++
    (Fields.shape "ni" (["cika","ci"].zip ["inac","piṭac"]) c).map (.marked 33)
  | .land g t => (Fields.terrain ⟨g,t,x.word,x.named⟩).map .name
  | .other => []

/-- Independent lexical and semantic evidence. No user supplies a rule
number or a suffix. In particular a simple action reading of ava cannot
inherit the naming alternatives and an empty participant list fails. -/
def Licensed (x : Input) (p : Plan) : Prop :=
  match x.meaning with
  | .apart =>
    (x.word = "vi" ∧ p = .marked 27 (.affix "vi" "nā")) ∨
    (x.word = "nañ" ∧ p = .marked 27 (.affix "nañ" "nāñ"))
  | .action xs =>
    (xs ≠ [] ∧ x.word = "vi" ∧
      (p = .marked 28 (.affix "vi" "śālac") ∨ p = .marked 28 (.affix "vi" "śaṅkaṭac"))) ∨
    (xs ≠ [] ∧ (x.word = "sam" ∨ x.word = "pra" ∨ x.word = "ud" ∨ x.word = "vi") ∧
      p = .marked 29 (.affix x.word "kaṭac")) ∨
    (xs ≠ [] ∧ x.word = "ava" ∧
      (p = .marked 30 (.affix "ava" "kuṭārac") ∨ p = .marked 29 (.affix "ava" "kaṭac")))
  | .bend part =>
    (x.named ∧ part = .nose ∧ x.word = "ava" ∧
      (p = .marked 31 (.affix "ava" "ṭīṭac") ∨ p = .marked 31 (.affix "ava" "nāṭac") ∨
       p = .marked 31 (.affix "ava" "bhraṭac"))) ∨
    (x.named ∧ part = .nose ∧ x.word = "ni" ∧
      (p = .marked 32 (.affix "ni" "biḍac") ∨ p = .marked 32 (.affix "ni" "birīsac"))) ∨
    (x.named ∧ part = .nose ∧ x.word = "ni" ∧
      (p = .marked 33 (.affix "cika" "inac") ∨ p = .marked 33 (.affix "ci" "piṭac")))
  | .land g t =>
    g = .mountain ∧ x.named ∧
      ((t = .near ∧ x.word = "upa" ∧ p = .name ⟨"upa","tyakan","upatyakā"⟩) ∨
       (t = .above ∧ x.word = "adhi" ∧ p = .name ⟨"adhi","tyakan","adhityakā"⟩))
  | .other => False

def Admitted (x : Input) : Prop :=
  match x.meaning with
  | .apart => x.word = "vi" ∨ x.word = "nañ"
  | .action xs => xs ≠ [] ∧
      (x.word = "vi" ∨ x.word = "sam" ∨ x.word = "pra" ∨ x.word = "ud" ∨ x.word = "ava")
  | .bend part => x.named ∧ part = .nose ∧ (x.word = "ava" ∨ x.word = "ni")
  | .land g t => g = .mountain ∧ x.named ∧
      ((t = .near ∧ x.word = "upa") ∨ (t = .above ∧ x.word = "adhi"))
  | .other => False

private theorem mapped {I O : Type} [DecidableEq O] (f : O → Plan)
    (g : I → List O) (i : I) (p : Plan) :
    p ∈ (g i).map f ↔ ∃ y, check g ⟨i,y⟩ = true ∧ p = f y := by
  simp only [List.mem_map,check_iff]
  constructor <;> rintro ⟨y,h,e⟩ <;> exact ⟨y,h,e.symm⟩

private theorem participant (w : String) (xs : List Nat) :
    Fields.WithParticipant ⟨w,.action xs⟩ ↔ xs ≠ [] := by
  cases xs <;> simp [Fields.WithParticipant]

theorem propose_iff (x : Input) (p : Plan) : p ∈ propose x ↔ Licensed x p := by
  cases h : x.meaning with
  | apart =>
    simp only [propose,h,Licensed,mapped,Fields.exactApart.iff_spec,Fields.Apart,
      true_and,or_and_right,and_assoc,exists_or,exists_and_left,exists_eq_left]
  | action xs =>
    simp only [propose,h,Licensed,List.mem_append,mapped,Fields.exactVi.iff_spec,
      Fields.exactKatac.iff_spec,Fields.exactAva.iff_spec,participant,or_and_right,
      and_assoc,exists_or,exists_and_left,exists_eq_left,or_assoc]
    rfl
  | bend part =>
    simp only [propose,h,Licensed,List.mem_append,mapped,Fields.exactBendAva.iff_spec,
      Fields.exactBendNi.iff_spec,Fields.exactBendPairs.iff_spec,Fields.NasalBend,
      Fields.Feature.bend.injEq,or_and_right,and_assoc,exists_or,exists_and_left,
      exists_eq_left,or_assoc]
  | land g t =>
    simp only [propose,h,Licensed,mapped,Fields.exactTerrain.iff_spec,Fields.TerrainName,
      or_and_right,and_assoc,exists_or,exists_and_left,exists_eq_left]
  | other => simp [propose,h,Licensed]

theorem support (x : Input) : Admitted x ↔ ∃ p, Licensed x p := by
  cases h : x.meaning <;>
    simp [Admitted,h,Licensed,exists_or,exists_and_left] <;>
    by_cases hv : x.word = "vi" <;> simp [hv,and_or_left,or_assoc]

theorem provenance {x : Input} {p : Plan} (hp : Licensed x p) :
    p.source = 27 ↔ x.meaning = .apart := by
  cases h : x.meaning <;> simp [Licensed,h] at hp
  · rcases hp with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [Plan.source]
  · rcases hp with ⟨_,_,rfl | rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl | rfl⟩ <;>
      simp [Plan.source]
  · rcases hp with ⟨_,_,_,rfl | rfl | rfl⟩ | ⟨_,_,_,rfl | rfl⟩ | ⟨_,_,_,rfl | rfl⟩ <;>
      simp [Plan.source]
  · rcases hp with ⟨_,_,⟨_,_,rfl⟩ | ⟨_,_,rfl⟩⟩ <;> simp [Plan.source]

def select : Pass Input Unit Plan where
  accepts := Admitted
  allows x _ p := Licensed x p
  run x := (propose x).map (fun p => ((),p))
  checked := by rintro x ⟨⟩ p; simp [propose_iff]
  progress := by intro x; simp [support]

abbrev Slot := GrCase × Number
abbrev Result := Plan × Option Slot

structure Context where
  prior : List Layer
  ending : Slot

def indeclinable (c : Context) (p : Plan) :=
  Interpretation.classify (c.prior ++ [.taddhita ⟨5,2,p.source⟩])

/-- Arbitrary earlier layers can neither force nor veto the decision. -/
theorem outer (c : Context) (p : Plan) : indeclinable c p = true ↔ p.source = 27 := by
  rw [indeclinable,Interpretation.exactIndeclinable.iff_spec]
  constructor
  · rintro ⟨front,r,e,h⟩
    have last := congrArg List.getLast? e
    simp only [List.getLast?_concat,Option.some.injEq,Layer.taddhita.injEq] at last
    subst r
    simpa [Interpretation.listed] using h
  · intro h
    exact ⟨c.prior,⟨5,2,p.source⟩,rfl,by simp [Interpretation.listed,h]⟩

def removeSup (c : Context) (b : Bool) :=
  RootChanges.avyayaBase
    ⟨if b then Host.otherAvyaya else .other,false,.sup c.ending.1 c.ending.2,.luk⟩

theorem removal (c : Context) (b : Bool) : removeSup c b = true ↔ b = true := by
  rw [removeSup,RootChanges.exactAvyaya.iff_spec]
  cases b <;> simp [RootChanges.avyayaSpec]

def finish (c : Context) (p : Plan) : Bool × Result :=
  let b := indeclinable c p
  (b,p,if removeSup c b then none else some c.ending)

def Boundary (c : Context) (p : Plan) (b : Bool) (o : Result) : Prop :=
  (p.source = 27 ∧ b = true ∧ o = (p,none)) ∨
  (p.source ≠ 27 ∧ b = false ∧ o = (p,some c.ending))

-- connects: Panini.Certified.Interpretation | Panini.Certified.RootChanges | finish_iff | The actual outer particle suffix determines whether the supplied sup survives at this boundary.
theorem finish_iff (c : Context) (p : Plan) (b : Bool) (o : Result) :
    (b,o) = finish c p ↔ Boundary c p b o := by
  by_cases h : p.source = 27
  · have yes := (outer c p).mpr h
    simp [Boundary,finish,h,yes,removal]
  · have no : indeclinable c p = false := Bool.eq_false_iff.mpr (mt (outer c p).mp h)
    simp [Boundary,finish,h,no,removal]

def inflect (c : Context) : Pass Plan Bool Result where
  accepts _ := True
  allows := Boundary c
  run p := [finish c p]
  checked := by intro p b o; rw [List.mem_singleton,finish_iff]
  progress := by
    intro p
    exact iff_of_true trivial ⟨(finish c p).1,(finish c p).2,(finish_iff ..).mp rfl⟩

def derive (c : Context) := select.chain (inflect c) (fun _ _ _ _ => trivial)

def Outcome (x : Input) (c : Context) (o : Result) :=
  Licensed x o.1 ∧
  ((x.meaning = .apart ∧ o.2 = none) ∨
   (x.meaning ≠ .apart ∧ o.2 = some c.ending))

-- connects: Panini.Certified.Fields | Panini.Certified.Interpretation | outcomes | From one analysis enumerate all marked suffixes, paired substitutions and mountain names, with the effective fate of the immediately following sup.
theorem outcomes (x : Input) (c : Context) (o : Result) :
    o ∈ (derive c).outputs x ↔ Outcome x c o := by
  rw [Pass.realizes]
  change (∃ t : Unit × Plan × Bool, Licensed x t.2.1 ∧ Boundary c t.2.1 t.2.2 o) ↔ _
  constructor
  · rintro ⟨⟨_,p,b⟩,hp,act⟩
    rcases act with ⟨e,_,rfl⟩ | ⟨e,_,rfl⟩
    · exact ⟨hp,.inl ⟨(provenance hp).mp e,rfl⟩⟩
    · exact ⟨hp,.inr ⟨mt (provenance hp).mpr e,rfl⟩⟩
  · rintro ⟨hp,⟨e,h⟩ | ⟨e,h⟩⟩
    · exact ⟨((),o.1,true),hp,.inl ⟨(provenance hp).mpr e,rfl,Prod.ext rfl h⟩⟩
    · exact ⟨((),o.1,false),hp,.inr ⟨mt (provenance hp).mp e,rfl,Prod.ext rfl h⟩⟩

theorem progress (x : Input) (c : Context) :
    Admitted x ↔ (derive c).outputs x ≠ [] := by
  simpa only [Pass.outputs,ne_eq,List.map_eq_nil_iff] using (derive c).productive x

/-! There are two nonrecursive passes. A selection has at most four
branches and every branch receives precisely one continuation. In
particular the bound does not depend on the number of participants,
the stem's earlier history or the length of the input word. -/

theorem branch_count (x : Input) (c : Context) :
    (derive c).outputs x = (propose x).map (fun p => (finish c p).2) := by
  rw [derive,Pass.outputs_chain]
  simp [Pass.outputs,select,inflect,List.flatMap_map,Function.comp_def]
  induction propose x with
  | nil => rfl
  | cons p ps ih => rw [List.flatMap_cons,List.map_cons,ih]; rfl

theorem bound (x : Input) (c : Context) : ((derive c).outputs x).length ≤ 4 := by
  rw [branch_count,List.length_map]
  cases h : x.meaning with
  | apart =>
    simp only [propose,h,Fields.apart,List.length_map]
    split <;> try split
    all_goals simp
  | action xs =>
    by_cases a : x.word = "ava"
    · simp [propose,h,Fields.action,a,List.contains_iff_mem]
      split <;> simp
    · simp [propose,h,Fields.action,a,List.contains_iff_mem]
      split <;> split <;> simp
  | bend part =>
    by_cases a : x.word = "ava" <;> simp [propose,h,Fields.shape,a]
    all_goals split <;> simp
  | land g t =>
    cases t <;> simp [propose,h,Fields.terrain]
    all_goals split <;> try split
    all_goals simp
  | other => simp [propose,h]

private def test : Context := ⟨[.taddhita ⟨5,2,27⟩],.first,.sg⟩

example : (derive test).outputs ⟨"vi",.apart,false⟩ = [(.marked 27 (.affix "vi" "nā"),none)] ∧
    (derive test).outputs ⟨"nañ",.apart,false⟩ = [(.marked 27 (.affix "nañ" "nāñ"),none)] := by
  decide

example : (derive test).outputs ⟨"vi",.action [5],false⟩ =
    [(.marked 28 (.affix "vi" "śālac"),some test.ending),
     (.marked 28 (.affix "vi" "śaṅkaṭac"),some test.ending),
     (.marked 29 (.affix "vi" "kaṭac"),some test.ending)] ∧
    (derive test).outputs ⟨"vi",.action [],false⟩ = [] := by decide

example : (derive test).outputs ⟨"ava",.action [1,4],false⟩ =
    [(.marked 30 (.affix "ava" "kuṭārac"),some test.ending),
     (.marked 29 (.affix "ava" "kaṭac"),some test.ending)] ∧
    (derive test).outputs ⟨"ava",.bend .nose,false⟩ = [] := by decide

example : (derive test).outputs ⟨"ni",.bend .nose,true⟩ =
    [(.marked 32 (.affix "ni" "biḍac"),some test.ending),
     (.marked 32 (.affix "ni" "birīsac"),some test.ending),
     (.marked 33 (.affix "cika" "inac"),some test.ending),
     (.marked 33 (.affix "ci" "piṭac"),some test.ending)] ∧
    (.marked 33 (.affix "cika" "piṭac"),some test.ending) ∉
      (derive test).outputs ⟨"ni",.bend .nose,true⟩ := by decide

example : (derive test).outputs ⟨"upa",.land .mountain .near,true⟩ =
    [(.name ⟨"upa","tyakan","upatyakā"⟩,some test.ending)] ∧
    (derive test).outputs ⟨"adhi",.land .mountain .above,true⟩ =
    [(.name ⟨"adhi","tyakan","adhityakā"⟩,some test.ending)] ∧
    (derive test).outputs ⟨"upa",.land .mountain .above,true⟩ = [] ∧
    (derive test).outputs ⟨"upa",.land .other .near,true⟩ = [] ∧
    (derive test).outputs ⟨"adhi",.land .mountain .above,false⟩ = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.Terrain
