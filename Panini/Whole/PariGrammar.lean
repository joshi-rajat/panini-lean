import Panini.Whole.PariReading

/-!
# From a dependency graph to a repeated particle and an inflected noun

The observation records doubling and a separately realized noun at
pause. The retained edge and derivation allow affix inspection. The
alternatives in a graph need not be distinct or relevant to this target.
-/

namespace Panini.Whole.Pari
open Batch Certified.CaseAssignment Nouns Particles
open B063 (Case Count)

structure Input where
  edges : Graph Edge
  tones : Pitch
  noun : Entry
  number : Nat

abbrev Trace := Edge × Path
abbrev Output := Bool × String

def targets (g : Graph Edge) :=
  (g.links.filter (·.2 == g.target)).map Prod.fst

@[simp] theorem target (g : Graph Edge) (x : Edge) :
    x ∈ targets g ↔ (x,g.target) ∈ g.links := by
  simp [targets,List.mem_map]

def run (s : Bool) (i : Input) : List (Trace × Output) :=
  (targets i.edges).flatMap fun x =>
    let words := (Nouns.grammar choose.plan s).run ⟨x,i.noun,i.number⟩
    ([false,true].filter (permit x i.tones)).flatMap fun d =>
      words.map fun p => ((x,p.1),(d,p.2))

def Supports (g : Graph Edge) (x : Edge) := (x,g.target) ∈ g.links

def Licenses (i : Input) (t : Trace) (o : Output) :=
  let (x,(c,n),q,h) := t
  Supports i.edges x ∧ Reading x o.1 c ∧ i.noun.Available ∧
    Nominal.Numbered i.number n ∧ q = Request.mk i.noun c i.number ∧ Legal q h o.2

theorem checked (s : Bool) (i : Input) (x : Edge) (p : Path) (d : Bool) (w : String) :
    ((x,p),d,w) ∈ run s i ↔ Supports i.edges x ∧ permit x i.tones d = true ∧
      (p,w) ∈ (Nouns.grammar choose.plan s).run ⟨x,i.noun,i.number⟩ := by
  simp only [run,List.mem_flatMap,List.mem_filter,List.mem_map,target,
    Prod.exists,Prod.mk.injEq,Supports]
  constructor
  · rintro ⟨_,m,_,⟨_,a⟩,_,_,_,_,_,r,⟨rfl,rfl⟩,rfl,rfl⟩
    exact ⟨m,a,r⟩
  · rintro ⟨m,a,r⟩
    obtain ⟨⟨c,n⟩,q,h⟩ := p
    exact ⟨x,m,d,⟨by cases d <;> decide,a⟩,c,n,q,h,w,r,⟨rfl,rfl⟩,rfl,rfl⟩

theorem derivation (s : Bool) (i : Input) (t : Trace) (o : Output) :
    (t,o) ∈ run s i ↔ Licenses i t o := by
  rcases t with ⟨x,⟨c,n⟩,q,h⟩
  rcases o with ⟨d,w⟩
  rw [checked,full]
  simp only [Licenses,Eligible,Context.ask,← joint x i.tones d n]
  exact ⟨fun ⟨v,p,⟨a,k,r,f⟩,y⟩ => ⟨v,⟨p,r⟩,a,k,f,y⟩,
    fun ⟨v,⟨p,r⟩,a,k,f,y⟩ => ⟨v,p,⟨a,k,r,f⟩,y⟩⟩

theorem affix {s i x c n q h d w}
    (r : ((x,(c,n),q,h),d,w) ∈ run s i) :
    choose.accept ⟨x,n,c,citation h⟩ = true :=
  binds choose s ⟨x,i.noun,i.number⟩ c n q h w ((checked ..).mp r).2.2

theorem completes (s : Bool) (i : Input) (x : Edge) (d : Bool) (c : Case) (n : Count) :
    (∃ q h w, ((x,(c,n),q,h),d,w) ∈ run s i) ↔
      Supports i.edges x ∧ Reading x d c ∧ i.noun.Available ∧ Nominal.Numbered i.number n := by
  constructor
  · rintro ⟨q,h,w,y⟩
    obtain ⟨v,r,a,k,_⟩ := (derivation ..).mp y
    exact ⟨v,r,a,k⟩
  · rintro ⟨v,r,a,k⟩
    obtain ⟨p,b⟩ := (joint x i.tones d n c).mpr r
    obtain ⟨h,w,y⟩ := Nouns.continues choose.plan s ⟨x,i.noun,i.number⟩ (c,n)
      ⟨i.noun,c,i.number⟩ ⟨a,k,b,rfl⟩
    exact ⟨_,h,w,(checked ..).mpr ⟨v,p,y⟩⟩

def Valid (i : Input) := i.noun.Available ∧ 0 < i.number ∧
  (Related i.edges Excludes ∨ Related i.edges Refers)

def grammar (s : Bool) : Pass Input Trace Output where
  accepts := Valid
  allows := Licenses
  run := run s
  checked := derivation s
  progress i := by
    simp only [← derivation s]
    constructor
    · rintro ⟨a,k,r⟩
      obtain ⟨n,h⟩ := (Alternating.has_number _).mp k
      have build (x : Edge) (v : Supports i.edges x) (c : Case) (r : Reading x false c) :
          ∃ t o, (t,o) ∈ run s i := by
        obtain ⟨q,j,w,b⟩ := (completes s i x false c n).mpr ⟨v,r,a,h⟩
        exact ⟨_,_,b⟩
      rcases r with ⟨x,v,g⟩ | ⟨x,v,g⟩
      · exact build x v .abl (.inl ⟨g,rfl⟩)
      · exact build x v .acc (.inr ⟨g,rfl,rfl⟩)
    · rintro ⟨⟨x,⟨c,n⟩,q,h⟩,⟨d,w⟩,y⟩
      obtain ⟨v,r,a,k⟩ := (completes ..).mp ⟨q,h,w,y⟩
      refine ⟨a,(Alternating.has_number _).mpr ⟨n,k⟩,?_⟩
      exact r.imp (fun b => ⟨x,v,b.1⟩) (fun b => ⟨x,v,b.1⟩)

end Panini.Whole.Pari
