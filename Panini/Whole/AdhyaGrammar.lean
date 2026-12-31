import Panini.Whole.AdhyaDerive

/-!
# Totality for the command with a distributive object

Both nominal conflict procedures satisfy the same specification.
For every common degree and permitted ending there is a continuation.
-/

namespace Panini.Whole.Adhya
open Batch Certified
open Nitya (Level)
open B018 (Pada)

def leftEnd : Quality → String
  | .wealthy => "am"
  | .delicate => "aṃ"

theorem only (q : Quality) : table (openNoun q) = [leftEnd q] := by
  cases q <;> rfl

def expected (x : Input) (l : Level) (p : Pada) (v : String) : Trace :=
  ⟨l,echo x l,Naya.expected x.command p,Naya.output x.command.pre p,leftEnd x.quality,v⟩

def written (q : Quality) (l : Level) (b : Naya.Pre) (p : Pada) (v : String) :=
  phrase q l (leftEnd q) v (Naya.output b p)

def Ready (x : Input) (l : Level) (p : Pada) (v : String) :=
  Qualified x l ∧ Naya.Eligible x.command ∧ Naya.Permits x.command p ∧
    v ∈ table (openVerb x.command.pre)

theorem normal (x : Input) (t : Trace) :
    Analysis x t ↔ Ready x t.degree t.verb.choice t.right ∧
      t = expected x t.degree t.verb.choice t.right := by
  obtain ⟨l,e,r,w,u,v⟩ := t
  simp only [Analysis,witness,Naya.evidence,← (endings ..).2,only,List.mem_singleton,
    Ready,expected,Trace.mk.injEq,true_and,and_true]
  exact ⟨fun ⟨⟨a,b⟩,⟨c,d,f,g⟩,j,k⟩ => ⟨⟨a,c,d,k⟩,b,f,g,j⟩,
    fun ⟨⟨a,c,d,k⟩,b,f,g,j⟩ => ⟨⟨a,b⟩,⟨c,d,f,g⟩,j,k⟩⟩

def Accepts (x : Input) := Naya.Eligible x.command ∧ ∃ l, Qualified x l

theorem continues (x : Input) (l : Level) (p : Pada) (h : Qualified x l)
    (a : Naya.Eligible x.command) (k : Naya.Permits x.command p) :
    ∃ t w, Derives x t w ∧ t.degree = l ∧ t.verb.choice = p := by
  obtain ⟨v,m⟩ : ∃ v, v ∈ table (openVerb x.command.pre) := by
    cases x.command.pre <;> simp [table,openVerb]
  exact ⟨expected x l p v,_,⟨(normal ..).mpr ⟨⟨h,a,k,m⟩,rfl⟩,rfl⟩,rfl,rfl⟩

def grammar (a : Bool) : Pass Input Trace String where
  accepts := Accepts
  allows := Derives
  run := run a
  checked := exact a
  progress x := by
    constructor
    · rintro ⟨h,l,k⟩
      obtain ⟨t,w,g⟩ := Naya.grammar.progress _ |>.mp h
      obtain ⟨z,u,m,_⟩ := continues x l t.choice k h g.2.1
      exact ⟨z,u,m⟩
    · rintro ⟨t,w,g,j⟩
      have f := ((normal ..).mp g).1
      exact ⟨f.2.1,_,f.1⟩

theorem outputs (a : Bool) (x : Input) (w : String) :
    w ∈ (grammar a).outputs x ↔
      ∃ l p v, Ready x l p v ∧ w = written x.quality l x.command.pre p v := by
  rw [Pass.realizes]
  change (∃ t, Derives x t w) ↔ _
  constructor
  · rintro ⟨t,h,rfl⟩
    obtain ⟨k,e⟩ := (normal ..).mp h
    refine ⟨_,_,_,k,?_⟩
    change spell x t = _
    exact congrArg (spell x) e
  · rintro ⟨l,p,v,h,rfl⟩
    exact ⟨expected x l p v,(normal ..).mpr ⟨h,rfl⟩,rfl⟩

end Panini.Whole.Adhya
