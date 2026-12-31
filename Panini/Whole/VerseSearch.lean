import Panini.Whole.VerseLine

/-!
# Look for the licensed positions in the original verse

Mark candidate particle occurrences by lexical identity. All
other text (including homographs) stays fixed. In this reading
one application must suffice to complete the pāda. Each recursive
step moves past one input token, including in rejected contexts.
-/

namespace Panini.Whole.Verse
open Batch Certified Repetition

inductive Token where
  | fixed (chunk : String)
  | particle (s : Site)

def text : Token → String
  | .fixed k => k
  | .particle s => key s.particle

def words (xs : List Token) := xs.map text

structure Verse where
  tokens : List Token
  metre : Metre
  target : Nat

abbrev Path := Nat × Echo.Pair
abbrev Record := Path × List String

def lineAt (m : Metre) (k : Nat) (l : List String) (s : Site) (r : List Token) : Line :=
  ⟨l,s,words r,m,k⟩

def atHead (m : Metre) (k : Nat) (l : List String) (r : List Token) :
    Token → List Record
  | .fixed _ => []
  | .particle s =>
    (run (lineAt m k l s r)).map fun y => ((l.length,y.1),y.2)

def scan (m : Metre) (k : Nat) (l : List String) : List Token → List Record
  | [] => []
  | x :: xs => atHead m k l xs x ++ scan m k (l ++ [text x]) xs

def Locates (m : Metre) (k : Nat) (l : List String) (xs : List Token)
    (i : Nat) (p : Echo.Pair) (o : List String) :=
  ∃ a s b, xs = a ++ .particle s :: b ∧ i = l.length + a.length ∧
    Reading (lineAt m k (l ++ words a) s b) p o

theorem head_iff (m : Metre) (k : Nat) (l : List String) (r : List Token) (x : Token)
    (i : Nat) (p : Echo.Pair) (o : List String) :
    ((i,p),o) ∈ atHead m k l r x ↔
      ∃ s, x = .particle s ∧ i = l.length ∧ Reading (lineAt m k l s r) p o := by
  cases x with
  | fixed => simp [atHead]
  | particle s =>
    have e := singleSite.checked (lineAt m k l s r)
    simp only [singleSite] at e
    simp [atHead,Prod.exists,e,eq_comm,and_assoc]
    constructor
    · rintro ⟨_,_,a,h,rfl,rfl⟩
      exact ⟨h,a⟩
    · rintro ⟨h,v⟩
      exact ⟨p,o,v,h,rfl,rfl⟩

theorem all (m : Metre) (k : Nat) (l : List String) (xs : List Token) (i : Nat)
    (p : Echo.Pair) (o : List String) :
    ((i,p),o) ∈ scan m k l xs ↔ Locates m k l xs i p o := by
  induction xs generalizing l with
  | nil => simp [scan,Locates]
  | cons x xs ih =>
    rw [scan,List.mem_append,head_iff,ih]
    constructor
    · rintro (⟨s,rfl,rfl,h⟩|⟨a,s,b,e,rfl,j⟩)
      · exact ⟨[],s,xs,rfl,rfl,by simpa [words] using h⟩
      · refine ⟨x :: a,s,b,congrArg (x :: ·) e,by simp; omega,?_⟩
        simpa [words] using j
    · rintro ⟨a,s,b,e,rfl,h⟩
      cases a with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        exact .inl ⟨s,rfl,rfl,by simpa [words] using h⟩
      | cons y ys =>
        obtain ⟨rfl,t⟩ := List.cons.inj e
        exact .inr ⟨ys,s,b,t,by simp; omega,by simpa [words] using h⟩

def Proposal (q : Verse) (h : Path) (o : List String) :=
  ∃ a s b, q.tokens = a ++ .particle s :: b ∧ h.1 = a.length ∧
    Reading (lineAt q.metre q.target (words a) s b) h.2 o

def Possible (q : Verse) :=
  ∃ a s b, q.tokens = a ++ .particle s :: b ∧
    Admitted (lineAt q.metre q.target (words a) s b)

def search : Pass Verse Path (List String) where
  accepts := Possible
  allows := Proposal
  run q := scan q.metre q.target [] q.tokens
  checked q h o := by
    obtain ⟨i,p⟩ := h
    simp [all,Locates,Proposal]
  progress q := by
    constructor
    · rintro ⟨a,s,b,e,v⟩
      exact ⟨(a.length,duplicated s),_,a,s,b,e,rfl,(reading ..).mpr ⟨v,rfl,rfl⟩⟩
    · rintro ⟨_,_,a,s,b,e,_,v⟩
      exact ⟨a,s,b,e,((reading ..).mp v).1⟩

end Panini.Whole.Verse
