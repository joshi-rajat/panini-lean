import Panini.Whole.Residual
import Panini.Certified.Quantity
import Panini.Certified.CompoundScope

/-!
# Nested ordinary genitive compounds

A token stands for a nominal entry with its lexical sense, semantic
unit, referent and grammatical number supplied. IDs identify words,
not referents. A node inherits its right head for further attachment.
Here the stem field records the head key alone. No claim about the
surface form of a multiword stem is made by this structural parser.

At every binary node we require one independently supplied reading
of that span which conveys all and only the facts of the expanded
expression. We tag lexical facts with predicate 0 and the connection
from a dependent head to its governor with predicate 1.
-/

namespace Panini.Whole.Nested
open Batch Certified CompoundScope
open B063 (Count Case)

structure Token where
  id : Nat
  stem : String
  sense : Nat
  unit : Nat
  referent : Nat
  number : Count
  deriving Repr, DecidableEq

inductive Tree where
  | leaf (v : Token)
  | node (a b : Tree)
  deriving Repr, DecidableEq

def Tree.head : Tree → Token
  | .leaf v => v
  | .node _ b => b.head

def Tree.tokens : Tree → List Token
  | .leaf v => [v]
  | .node a b => a.tokens ++ b.tokens

def lexical (v : Token) : Fact := ⟨0,v.id,v.sense,v.referent⟩
def connection (a b : Token) : Fact := ⟨1,a.id,b.id,b.referent⟩

def Tree.facts : Tree → List Fact
  | .leaf v => [lexical v]
  | .node a b => connection a.head b.head :: (a.facts ++ b.facts)

structure Context where
  links : Residual.Edges
  readings : List Nat → List (List Fact)

def interpretation (u : Context) (t : Tree) : MeaningTest :=
  ⟨.word,t.facts,u.readings (t.tokens.map Token.id)⟩

def Meaning (u : Context) (t : Tree) :=
  ∃ r ∈ u.readings (t.tokens.map Token.id), ∀ f, f ∈ r ↔ f ∈ t.facts

theorem meaning_iff (u : Context) (t : Tree) :
    compatible (interpretation u t) = true ↔ Meaning u t := by
  rw [exactMeaning.iff_spec,preserves,interpretation]
  simp [Meaning]

def term (t : Tree) (c : Case) : Term :=
  let v := t.head
  ⟨⟨v.id,v.stem,.sup (Nominal.cellIndex c v.number)⟩,v.unit,v.referent,v.sense,false⟩

def pair (a b : Tree) : Pair := ⟨term a .gen,term b .nom⟩

def supports (a b : Tree) :=
  let p := pair a b
  general ⟨p,.compound .samasa p.members⟩

theorem support_iff (a b : Tree) :
    supports a b = true ↔ a.head.id ≠ b.head.id ∧ a.head.unit = b.head.unit := by
  simp [supports,exactNominals.iff_spec,togetherSpec,Related,pair,term,Subanta,eq_comm]

def source : Position := .two 7

def bothLabels (ws : List B018.Word) :=
  annotate 3 110 .samasa ⟨source,.combine ws,[],ws,[.samasa]⟩ &&
  annotate 22 95 .tatpurusa ⟨source,.combine ws,[.samasa],ws,[.samasa,.tatpurusa]⟩

theorem labels (ws : List B018.Word) : bothLabels ws = true := by
  rw [bothLabels,Bool.and_eq_true,exactGeneral.iff_spec,exactTat.iff_spec]
  exact ⟨⟨.inr ⟨7,rfl,by decide⟩,rfl,rfl⟩,⟨.inr ⟨7,rfl,by decide⟩,rfl,rfl⟩⟩

def defaultOptions (ws : List B018.Word) :=
  choiceRun ⟨source,.combine ws,.tatpurusa,.independent ws⟩ &&
  choiceRun ⟨source,.combine ws,.tatpurusa,.compound .tatpurusa ws⟩

theorem both (ws : List B018.Word) : defaultOptions ws = true := by
  rw [defaultOptions,Bool.and_eq_true,exactChoice.iff_spec,exactChoice.iff_spec]
  exact ⟨⟨.inr ⟨7,rfl,by decide⟩,ws,rfl,.inl rfl⟩,⟨.inr ⟨7,rfl,by decide⟩,ws,rfl,.inr rfl⟩⟩


def proposal (a b : Tree) : CompoundLimits.Gen :=
  let x := a.head
  let y := b.head
  {pair := ⟨⟨x.id,x.stem,some .gen⟩,⟨y.id,y.stem,some .nom⟩,[(y.id,x.id)]⟩
   dependentRef := x.referent,headRef := y.referent}

def creates (a b : Tree) :=
  let g := proposal a b
  (GenitiveJoin.plans g).contains (GenitiveJoin.joined g)

theorem creates_iff (a b : Tree) :
    creates a b = true ↔ a.head.id ≠ b.head.id ∧ a.head.referent ≠ b.head.referent := by
  rw [creates,List.contains_iff,GenitiveJoin.join_iff]
  simp [GenitiveJoin.Barred,GenitiveJoin.Present,GenitiveJoin.Place,GenitiveJoin.Withheld,
    CompoundLimits.Source,CompoundLimits.Restricted,Coordination.Supported,proposal,ne_comm]

def group (t : Tree) : Quantity.Expression :=
  ⟨⟨[],[]⟩,t.head.id,.group (some .tatpurusa)⟩

theorem formed (t : Tree) : Quantity.extended (group t) = true :=
  (Quantity.exactExtendedStem.iff_spec _).mpr (.inr (.inr (.inr ⟨_,rfl⟩)))

def eligible (u : Context) (a b : Tree) :=
  let ws := (pair a b).members
  supports a b && bothLabels ws && defaultOptions ws &&
    Residual.genitive u.links a.head.id b.head.id a.head.number &&
    Residual.plain [.stem,.gender,.number] b.head.number &&
    creates a b && compatible (interpretation u (.node a b)) &&
    Quantity.extended (group (.node a b))

def Permitted (u : Context) (a b : Tree) :=
  a.head.id ≠ b.head.id ∧ a.head.unit = b.head.unit ∧
  a.head.referent ≠ b.head.referent ∧ Residual.Connects u.links a.head.id b.head.id ∧
  Meaning u (.node a b)

-- connects: Panini.Certified.CompoundScope | Panini.Whole.GenitiveJoin | eligible_iff | The two grammatical supports, case dependency, compound headings and an entire paraphrase reading must agree for a nested node.
theorem eligible_iff (u : Context) (a b : Tree) :
    eligible u a b = true ↔ Permitted u a b := by
  have e : Residual.Intrinsic [.stem,.gender,.number] := by simp [Residual.Intrinsic]
  simp only [eligible,Bool.and_eq_true,support_iff,labels,both,Residual.genitive_iff,
    Residual.plain_iff,e,creates_iff,meaning_iff,formed,Permitted,and_true]
  exact ⟨fun ⟨⟨⟨⟨i,t⟩,c⟩,_,j⟩,m⟩ => ⟨i,t,j,c,m⟩,
    fun ⟨i,t,j,c,m⟩ => ⟨⟨⟨⟨i,t⟩,c⟩,i,j⟩,m⟩⟩

inductive Licensed (u : Context) : Tree → Prop where
  | leaf (v : Token) : Licensed u (.leaf v)
  | node {a b : Tree} : Licensed u a → Licensed u b → Permitted u a b → Licensed u (.node a b)

def check (u : Context) : Tree → Bool
  | .leaf _ => true
  | .node a b => check u a && check u b && eligible u a b

theorem check_iff (u : Context) (t : Tree) : check u t = true ↔ Licensed u t := by
  induction t with
  | leaf v => exact iff_of_true rfl (.leaf v)
  | node a b ha hb =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,ha,hb,eligible_iff]
    exact ⟨fun ⟨⟨x,y⟩,m⟩ => .node x y m,fun | .node x y m => ⟨⟨x,y⟩,m⟩⟩

end Panini.Whole.Nested
