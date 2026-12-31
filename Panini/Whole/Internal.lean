import Panini.Whole.MemberOrder
import Panini.Whole.Retention
import Panini.Whole.Residual
import Panini.Grammar.Phonemes

/-!
# What survives from the expansion?

Slot 0 contains the internal genitive and slot 1 the nominative head.
A free pair keeps both. A compound receives an external ending later,
so both internal slots have to be accounted for here. The trace records
the two residual technical endings, including a retained genitive.
-/

namespace Panini.Whole.Internal
open Batch Certified Coordination
open B063 (Count sup)
open B028 (Gender)

structure Expansion where
  sounds : MemberOrder.Pair
  site : Retention.Site
  number : Count
  left : Gender
  head : Gender
  content : List CaseOptions.Content := [.stem,.gender,.number]

inductive Mode where
  | free | bare | kept
  deriving DecidableEq, Repr

def Mode.plan : Mode → Plan
  | .free => .separate [0,1]
  | .bare | .kept => .join .tatpurusa [0,1]

def Mode.slots (x : Expansion) : Mode → Option String × Option String
  | .free => (x.site.ending,some (sup .nom x.number))
  | .bare => (none,none)
  | .kept => (x.site.ending,none)

def Aligned (x : Expansion) :=
  Grammar.Phonemes.slpToIAST? x.sounds.left = some x.site.left ∧
  Grammar.Phonemes.slpToIAST? x.sounds.right = some x.site.right

def aligned (x : Expansion) :=
  Grammar.Phonemes.slpToIAST? x.sounds.left == some x.site.left &&
  Grammar.Phonemes.slpToIAST? x.sounds.right == some x.site.right

theorem aligned_iff (x : Expansion) : aligned x = true ↔ Aligned x := by
  simp [aligned,Aligned]

def deleteHead (x : Expansion) : RootChanges.Internal :=
  ⟨.sup .first (Retention.number x.number),.pratipadika,.luk⟩

def formed (x : Expansion) (p : Plan) (ms : List Member) (g : Gender) :=
  Quantity.extended (MemberOrder.shape 2 p) &&
    subordinateFirst (MemberOrder.order x.sounds ms) &&
    CompoundGender.check LexicalNumber.copyLast (MemberOrder.agreement x.left x.head g) &&
    RootChanges.internalLuk (deleteHead x)

theorem formed_iff (x : Expansion) (p : Plan) (ms : List Member) (g : Gender) :
    formed x p ms g = true ↔
    p = .join .tatpurusa [0,1] ∧ ms = MemberOrder.members x.sounds ∧ g = x.head := by
  have d : RootChanges.internalLuk (deleteHead x) = true :=
    (RootChanges.exactInternal.iff_spec _).mpr ⟨.inr rfl,⟨_,_,rfl⟩,rfl⟩
  simp [formed,MemberOrder.whole,MemberOrder.placement,MemberOrder.gender,d,and_assoc]

def applicable (x : Expansion) (ps : List Plan) (m : Mode) :=
  ps.contains m.plan && (match m with
    | .free => true
    | _ => formed x m.plan (MemberOrder.members x.sounds) x.head &&
      (Retention.choices x.site).contains (Mode.slots x m).1)

def Effect (x : Expansion) : Mode → Prop
  | .free => True
  | .bare => Retention.Drop x.site
  | .kept => Retention.Keep x.site

theorem applicable_iff (x : Expansion) (ps : List Plan) (m : Mode) :
    applicable x ps m = true ↔ m.plan ∈ ps ∧ Effect x m := by
  cases m <;> simp [applicable,Effect,formed_iff,Mode.plan,Mode.slots,Retention.choices_iff,
    Retention.Permits,Retention.Site.ending,B063.readSupIff]

def run (x : Expansion) (ps : List Plan) :=
  if aligned x && Residual.plain x.content x.number then
    [Mode.free,.bare,.kept].filter (applicable x ps)
  else []

def Valid (x : Expansion) := Aligned x ∧ Residual.Intrinsic x.content

-- connects: Panini.Whole.MemberOrder | Panini.Whole.Retention | modes | A free pair keeps its own endings. For a compound check the order, agreement, stem status, loss of the inner head ending and permitted treatment of the genitive.
theorem modes (x : Expansion) (ps : List Plan) (m : Mode) :
    m ∈ run x ps ↔ Valid x ∧ m.plan ∈ ps ∧ Effect x m := by
  have h : m ∈ [Mode.free,.bare,.kept] := by cases m <;> decide
  unfold run
  split <;> simp_all [h,Valid,aligned_iff,Residual.plain_iff,applicable_iff]

theorem nodup (x : Expansion) (ps : List Plan) : (run x ps).Nodup := by
  unfold run
  split
  · exact List.Pairwise.filter _ (show [Mode.free,.bare,.kept].Nodup by decide)
  · exact List.nodup_nil

theorem progress (x : Expansion) (ps : List Plan) (v : Valid x) (p : Plan)
    (u : p ∈ ps) (k : p = .separate [0,1] ∨ p = .join .tatpurusa [0,1]) :
    ∃ m ∈ run x ps, m.plan = p := by
  rcases k with rfl|rfl
  · exact ⟨.free,(modes ..).mpr ⟨v,u,trivial⟩,rfl⟩
  · by_cases b : Retention.Keep x.site
    · exact ⟨.kept,(modes ..).mpr ⟨v,u,b⟩,rfl⟩
    · have d : Retention.Drop x.site :=
        ⟨fun a => (b (.inl a)).elim,fun r => (b (.inr r)).elim⟩
      exact ⟨.bare,(modes ..).mpr ⟨v,u,d⟩,rfl⟩

end Panini.Whole.Internal
