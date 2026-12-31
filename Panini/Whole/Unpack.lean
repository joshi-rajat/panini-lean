import Panini.Whole.Chart
import Panini.Whole.Bracketings
import Panini.Whole.Lexical

/-!
# From an unbroken spelling to every licensed compound

First recover ordinary noun analyses, then divide each restored stem
into entries, then reconstruct grammatical trees and check their
external uses. No cut points, ordering, tree, grammatical number,
case, stem or gender have to accompany the query.
-/

namespace Panini.Whole.CompoundText
open Nested Grammar Batch
open B063 (Case Count)
open Paradigm (Gender Cell)

structure Resource where
  bank : Bank
  context : Context
  uses : List Use

def locate (r : Resource) (s : String) (g : Gender) (n : Count) :=
  (divide r.bank s.data).flatMap fun ts =>
    (fast r.context ts).filter fun t =>
      decide (r.bank.lexicon.gender t.head = g ∧ t.head.number = n)

def input (r : Resource) (t : Tree) (u : Use) (k : Nat) : Input :=
  ⟨r.bank.lexicon,r.context,t.tokens,u,k⟩

def Admitted (r : Resource) (t : Tree) :=
  Known r.bank t.tokens ∧ Vocabulary r.bank.lexicon t.tokens ∧
  Domain t.tokens ∧ Licensed r.context t ∧ Compound t

theorem locate_iff (r : Resource) (s : String) (g : Gender) (n : Count) (t : Tree) :
    t ∈ locate r s g n ↔ Admitted r t ∧
      (flat r.bank.lexicon t).stem = s ∧ (flat r.bank.lexicon t).gender = g ∧
      t.head.number = n := by
  have e : letters t.tokens = s.data ↔ (flat r.bank.lexicon t).stem = s :=
    ⟨fun h => String.ext h,fun h => congrArg String.data h⟩
  simp only [locate,List.mem_flatMap,List.mem_filter,divide_iff,
    fast_iff,compounds_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨k,v,y⟩,⟨d,rfl,l,c⟩,a,b⟩
    exact ⟨⟨k,v,d,l,c⟩,e.mp y,a,b⟩
  · rintro ⟨⟨k,v,d,l,c⟩,y,a,b⟩
    exact ⟨t.tokens,⟨k,v,e.mpr y⟩,⟨d,rfl,l,c⟩,a,b⟩

abbrev Reading := Tree × Use × Cell

def options (r : Resource) (t : Tree) (c : Case) (n : Count) :=
  r.uses.filter fun u => accept (Cases.canonical (frame r.context t u) n c)

theorem options_iff (r : Resource) (t : Tree) (u : Use) (c : Case) (n : Count) :
    u ∈ options r t c n ↔ u ∈ r.uses ∧ Admits (frame r.context t u) ∧
      c = row (frame r.context t u) := by
  simp only [options,List.mem_filter,compatible,Law,Cases.reads_iff]
  rfl

def recover (r : Resource) : Unknown.Reading → List Reading
  | (.ordinary s g,c,n) =>
    (locate r s g n).flatMap fun t => (options r t c n).map fun u => (t,u,c,n)
  | (.alternating _,_) => []

def parse (r : Resource) (w : String) :=
  Unknown.unique ((Unknown.identify w).flatMap (recover r))

theorem distinct (r : Resource) (w : String) : (parse r w).Nodup := Unknown.nodup _

def Allows (r : Resource) (w : String) (t : Tree) (u : Use) (c : Case) (n : Count) :=
  let a := flat r.bank.lexicon t
  let f := frame r.context t u
  Admitted r t ∧ u ∈ r.uses ∧ Admits f ∧ n = t.head.number ∧ c = row f ∧
  (c,n) ∈ Paradigm.analyze a.stem a.gender w

theorem parse_iff (r : Resource) (w : String) (t : Tree) (u : Use) (c : Case) (n : Count) :
    (t,u,c,n) ∈ parse r w ↔ Allows r w t u c n := by
  rw [parse,Unknown.mem_unique,List.mem_flatMap]
  constructor
  · rintro ⟨⟨a,p,q⟩,m,h⟩
    cases a with
    | alternating _ => simp [recover] at h
    | ordinary s g =>
      simp only [recover,List.mem_flatMap,List.mem_map,Prod.mk.injEq] at h
      obtain ⟨_,v,_,k,rfl,rfl,rfl,rfl⟩ := h
      obtain ⟨j,rfl,rfl,a⟩ := (locate_iff ..).mp v
      obtain ⟨b,d,e⟩ := (options_iff ..).mp k
      exact ⟨j,b,d,a.symm,e,(Unknown.identify_iff ..).mp m⟩
  · rintro ⟨j,b,d,a,e,m⟩
    let v := flat r.bank.lexicon t
    refine ⟨(.ordinary v.stem v.gender,c,n),(Unknown.identify_iff ..).mpr m,?_⟩
    exact List.mem_flatMap.mpr ⟨t,(locate_iff ..).mpr ⟨j,rfl,rfl,a.symm⟩,
      List.mem_map.mpr ⟨u,(options_iff ..).mpr ⟨b,d,e⟩,rfl⟩⟩


-- connects: Panini.Whole.Segment | Panini.Whole.Bracketings | parse_generate | Reverse lookup of an arbitrary spelling recovers exactly the compound trees and external uses with a completed forward path at any compatible count.
theorem parse_generate (r : Resource) (w : String) (t : Tree) (u : Use) (c : Case) (n : Count)
    (k : Nat) (s : Bool) :
    ((t,u,c,n) ∈ parse r w ∧ Nominal.Numbered k n) ↔
      Known r.bank t.tokens ∧ u ∈ r.uses ∧
      ∃ x h, ((t,(c,n),x,h),w) ∈ shared s (input r t u k) := by
  rw [parse_iff,end_to_end]
  simp only [Allows,Admitted,Eligible,Analysis,target,input]
  constructor
  · rintro ⟨⟨⟨a,b,d,l,f⟩,m,g,rfl,e,j⟩,q⟩
    exact ⟨a,m,⟨⟨d,trivial,l,f⟩,b,q,g⟩,rfl,e,j⟩
  · rintro ⟨a,m,⟨⟨d,_,l,f⟩,b,q,g⟩,rfl,e,j⟩
    exact ⟨⟨⟨a,b,d,l,f⟩,m,g,rfl,e,j⟩,q⟩

theorem parse_check (r : Resource) (w : String) (t : Tree) (u : Use) (c : Case) (n : Count)
    (s : Bool) :
    (t,u,c,n) ∈ parse r w ↔
      Known r.bank t.tokens ∧ u ∈ r.uses ∧
      ∃ x h, check s (input r t u (Lexical.representative n)) t ((c,n),x,h) w = true := by
  simp only [checks,← parse_generate,Lexical.represents,and_true]

theorem recall {r : Resource} {w : String} {t : Tree} {u : Use} {c : Case} {n : Count}
    {ts : List Token} {s : Bool} {k : Nat} {x h}
    (a : Known r.bank ts) (m : u ∈ r.uses)
    (p : ((t,(c,n),x,h),w) ∈ shared s ⟨r.bank.lexicon,r.context,ts,u,k⟩) :
    t.tokens = ts ∧ (t,u,c,n) ∈ parse r w ∧ Nominal.Numbered k n := by
  have eq : t.tokens = ts := ((run_iff ..).mp ((shared_eq ..) ▸ p)).1.1.2.1
  subst ts
  exact ⟨rfl,(parse_generate r w t u c n k s).mpr ⟨a,m,x,h,p⟩⟩

end Panini.Whole.CompoundText
