import Panini.Whole.Interval

/-!
# Three independent noun forms after selecting the endpoints

Each endpoint and the measured interval have their own lexical entry
and count. Replay all three histories on the same selected role pair.
The ordering of the triple is a data convention, not a word-order rule.
-/

namespace Panini.Whole.Between
open Batch Cases Designation Nouns
open Certified.CaseAssignment (Role Argument Interval)
open B063 (Case Count)
variable {I J : Type} (d : Designator I) (e : Designator J)

def replay (s : Bool) (u : Prepared) (a b c : Path) (v w z : String) :=
  Nouns.replay Arguments.simple s u.1 a v &&
  Nouns.replay test s u.2.1 b w &&
  Nouns.replay Arguments.simple s u.2.2 c z

-- connects: Panini.Whole.Interval | Panini.Whole.Replay | checked | Replay the three inflections only against the prepared contexts of the selected role pair.
theorem checked (s : Bool) (x : Scene I J) (a b : Role) (u : Prepared)
    (p q r : Path) (v w z : String) :
    (((a,b),u,p,q,r),v,w,z) ∈ (derive d e s).run x ↔
      Well x ∧ Pairs d e x a b ∧ u = prepare d e x a b ∧ replay s u p q r v w z = true := by
  rw [derive,Pass.checked]
  simp only [replay,Bool.and_eq_true,Nouns.replay_iff,Pass.checked]
  simp only [Pass.chain,selection,realizations,Pass.both,and_assoc]

def Realized (s : Bool) (x : Scene I J) (a b : Role) (l m r : Grammar.Paradigm.Cell)
    (v w z : String) :=
  ∃ u p p' q q' t t', (((a,b),u,(l,p,p'),(m,q,q'),(r,t,t')),v,w,z) ∈ (derive d e s).run x

def Parsed (entry : Entry) (k : Nat) (cn : Grammar.Paradigm.Cell) (w : String) :=
  Nominal.Numbered k cn.2 ∧ cn ∈ analyze entry w

def Side (x : Input I) (a : Role) (l : Grammar.Paradigm.Cell) (v : String) :=
  Parsed x.entry x.count l v ∧ CaseFor (arg d x a) l.1

theorem inverse (s : Bool) (x : Scene I J) (a b : Role) (l m r : Grammar.Paradigm.Cell)
    (v w z : String) :
    Realized d e s x a b l m r v w z ↔
      Well x ∧ Pairs d e x a b ∧ Side d x.left a l v ∧
      Parsed x.noun x.count m w ∧ (m.1 = .loc ∨ m.1 = .abl) ∧ Side e x.right b r z := by
  have sides {T : Type} (f : Designator T) (i : Input T) (j : Role)
      (c : Grammar.Paradigm.Cell) (word : String) :
      (∃ y h, ((c,y,h),word) ∈ (grammar Arguments.simple.plan s).run (context f i j)) ↔
        Side f i j c word := by
    rcases c with ⟨u,n⟩
    rw [Nouns.inverse,Nouns.read_iff,permits,Side,Parsed,and_assoc]
    rfl
  have middle (k : Proper (interval d e x a b)) :
      (∃ y h, ((m,y,h),w) ∈ (grammar test.plan s).run (prepare d e x a b).2.1) ↔
        Parsed x.noun x.count m w ∧ (m.1 = .loc ∨ m.1 = .abl) := by
    rcases m with ⟨u,n⟩
    rw [Nouns.inverse,Nouns.read_iff,choice,Parsed]
    simp [prepare,k,and_assoc]
  simp only [Realized,checked,replay,Bool.and_eq_true,Nouns.replay_iff]
  constructor
  · rintro ⟨_,p,p',q,q',t,t',h,j,rfl,⟨u,i⟩,f⟩
    obtain ⟨g,m⟩ := (middle j.2.2.2).mp ⟨q,q',i⟩
    exact ⟨h,j,(sides ..).mp ⟨p,p',u⟩,g,m,(sides ..).mp ⟨t,t',f⟩⟩
  · rintro ⟨h,j,u,g,m,f⟩
    obtain ⟨p,p',k⟩ := (sides ..).mpr u
    obtain ⟨q,q',i⟩ := (middle j.2.2.2).mpr ⟨g,m⟩
    obtain ⟨t,t',o⟩ := (sides ..).mpr f
    exact ⟨_,p,p',q,q',t,t',h,j,rfl,⟨k,i⟩,o⟩


theorem side_exists (s : Bool) (x : Input I) (a : Role)
    (h : ready x) (p : d.grants x.facts a) : ∃ l v, Side d x a l v := by
  obtain ⟨⟨⟨c,n⟩,y,t⟩,v,m⟩ := Designation.every d s x a h p
  obtain ⟨_,k,j,b⟩ := (Designation.inverse ..).mp ⟨_,y,t,m⟩
  exact ⟨(c,n),v,⟨j,(Unknown.identify_iff ..).mp b⟩,k⟩

theorem both_cases (s : Bool) (x : Scene I J) (a b : Role)
    (h : Well x) (p : Pairs d e x a b) :
    ∃ l r v z, ∀ c : Case,
      (∃ n w, Realized d e s x a b l (c,n) r v w z) ↔ c = .loc ∨ c = .abl := by
  obtain ⟨l,v,k⟩ := side_exists d s x.left a h.1 p.1
  obtain ⟨r,z,f⟩ := side_exists e s x.right b h.2.1 p.2.1
  refine ⟨l,r,v,z,?_⟩
  intro c
  constructor
  · rintro ⟨n,w,m⟩
    exact ((inverse ..).mp m).2.2.2.2.1
  · intro j
    have v' : (inflect s).accepts ⟨x.noun,c,x.count⟩ := h.2.2
    obtain ⟨y,w,o⟩ := ((inflect s).progress _).mp v'
    obtain ⟨n,g,i⟩ := (Nouns.reverse s ⟨x.noun,c,x.count⟩ w).mp
      (((inflect s).realizes _ _).mpr ⟨y,o⟩)
    exact ⟨n,w,(inverse ..).mpr ⟨h,p,k,⟨g,i⟩,j,f⟩⟩

def read (w : String) : Option Case :=
  if (CaseSets.labels w).contains .loc then some .loc else
  if (CaseSets.labels w).contains .abl then some .abl else none

-- connects: Panini.Whole.Interval | Panini.Whole.Ambiguity | decode | Even with the interval noun and number unknown, the middle spelling decides between the two case choices.
theorem decode {s : Bool} {x : Scene I J} {a b l m r v w z}
    (p : Realized d e s x a b l m r v w z) : read w = some m.1 := by
  obtain ⟨_,_,_,⟨_,i⟩,j,_⟩ := (inverse ..).mp p
  have g : CaseSets.possible w m.1 :=
    ⟨x.noun,m.2,(Unknown.identify_iff ..).mpr i⟩
  rcases j with h|h <;> rw [h] at g ⊢
  · simp [read,CaseSets.labels_iff,g]
  · have k : ¬ CaseSets.possible w .loc :=
      fun f => ((CaseSets.excluded .abl .loc).mpr (by decide)) ⟨w,g,f⟩
    simp [read,CaseSets.labels_iff,k,g]

end Panini.Whole.Between
