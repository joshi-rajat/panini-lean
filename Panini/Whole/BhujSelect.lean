import Panini.Whole.BhujClock

/-!
# Resolve ktvā and ṇamul in their clause

An affirmative proposal from either 21 or 22 is tested by 23
with exactly the same radicals and affix. A second positive ground
for ktvā does not generate an extra copy of that choice.
-/

namespace Panini.Whole.Bhuj
open Certified

def code : Act → Nonfinite.Root
  | .eat => .other 717
  | .drink => .other 1074

def name : Suffix → Nonfinite.Suffix
  | .ktva => .ktva
  | .namul => .namul

def query (x : Main) (b : Block) (s : Suffix) (negative : Bool) : Nonfinite.Sequence :=
  let base : Nonfinite.Input := {root := code b.head.act,out := .defer}
  let phrase := Nonfinite.attach base (name s)
  {i := {base with out := if negative then .block phrase else .build phrase},
   agent := b.head.who,mainAgent := x.party.id,time := endTick b.head b.tail,
   mainTime := x.whenHere.start,upapadas := b.context,recurrent := frequent b,
   unfilled := b.awaiting}

def offered (x : Main) (b : Block) (s : Suffix) :=
  Nonfinite.earlier (query x b s false) || Nonfinite.repeated (query x b s false)

def blocked (x : Main) (b : Block) (s : Suffix) :=
  Nonfinite.veto (query x b s true)

def Eligible (x : Main) (b : Block) :=
  entry b.head.act ∈ row x.book b.head.act ∧ Coherent b ∧ ModeOK b ∧ Before x b ∧
  (∀ p ∈ b.context, p.2 ≠ .actionOrder) ∧
  ((∃ p ∈ b.context, p.1 = "yad") → b.awaiting ≠ [])

def select (x : Main) (b : Block) (s : Suffix) :=
  listed (row x.book b.head.act) (entry b.head.act) && coherent b && shapeOK b &&
    offered x b s && !blocked x b s

def Compatible (b : Block) (s : Suffix) := s = .ktva ∨ Frequent b

def GoodPair (x : Main) (b : Block) :=
  b.head.who = x.party.id ∧ endTick b.head b.tail < x.whenHere.start ∧
    ∀ p ∈ b.context, p.2 ≠ .actionOrder

theorem allows (x : Main) (b : Block) (s : Suffix) :
    offered x b s = true ↔ GoodPair x b ∧ Compatible b s := by
  simp only [offered,Bool.or_eq_true,Nonfinite.exactEarlier.iff_spec,
    Nonfinite.exactRepeated.iff_spec,Nonfinite.EarlierSpec,Nonfinite.RepeatedSpec]
  cases s <;>
    simp [Nonfinite.Prior,Nonfinite.Takes,Nonfinite.Form,Nonfinite.attach,query,
      name,GoodPair,Compatible,repeated_iff,and_assoc]
  exact fun w t c _ => ⟨w,t,c⟩

theorem refuses (x : Main) (b : Block) (s : Suffix) :
    blocked x b s = true ↔
      (∃ p ∈ b.context, p.1 = "yad") ∧ b.awaiting = [] ∧ GoodPair x b ∧ Compatible b s := by
  rw [blocked,Nonfinite.exactVeto.iff_spec,Nonfinite.VetoSpec]
  cases s <;>
    simp [Nonfinite.Prior,Nonfinite.Blocks,Nonfinite.Form,Nonfinite.attach,query,
      name,GoodPair,Compatible,repeated_iff,and_assoc]

-- connects: Panini.Certified.Nonfinite | Panini.Certified.ItMarkers | selection | Require an admitted root, all earlier intervals and the absence of a live veto on the proposal.
theorem selection (x : Main) (b : Block) (s : Suffix) :
    select x b s = true ↔ Eligible x b ∧ Compatible b s := by
  simp only [select,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    root,consistent,mode_iff,allows,refuses]
  constructor
  · rintro ⟨⟨⟨⟨a,c⟩,m⟩,g,z⟩,n⟩
    exact ⟨⟨a,c,m,(compressed x b c).mp ⟨g.1,g.2.1⟩,g.2.2,
      fun y u => n ⟨y,u,g,z⟩⟩,z⟩
  · rintro ⟨⟨a,c,m,k,l,h⟩,z⟩
    have p := (compressed x b c).mpr k
    exact ⟨⟨⟨⟨a,c⟩,m⟩,⟨p.1,p.2,l⟩,z⟩,fun n => h n.1 n.2.1⟩

end Panini.Whole.Bhuj
