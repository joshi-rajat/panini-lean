import Panini.Whole.NityaSize

/-!
# Constructing a reading for any list of positive lengths

A natural number n in the list codes an episode lasting n+1 ticks.
The start of the first episode and the speech time are independent.
The constructed readings supply a principal beneficiary exactly
for the middle and never an additional explicit cue.
-/

namespace Panini.Whole.Nitya
open Batch Certified
open B018 (Pada)

def episodes (r : Root) (actor : Nat) : Nat → List Nat → List Episode
  | _,[] => []
  | t,i :: l => ⟨r,actor,t,i,true⟩ :: episodes r actor (t+(i+1)) l

theorem schedule (e : Event) (t : Nat) (l : List Nat) :
    let xs := episodes e.root e.actor t l
    (∀ x ∈ xs, x.primary = true) ∧ Aligned e t xs ∧
      xs.length = l.length ∧ duration xs = l.sum + l.length ∧ xs.map Episode.extra = l := by
  induction l generalizing t with
  | nil => simp [episodes,← clock,scan,duration]
  | cons i l ih =>
    obtain ⟨a,b,c,d,f⟩ := ih (t+(i+1))
    rw [← clock] at b
    simp only [episodes,List.mem_cons,or_imp,forall_and,forall_eq,true_and,← clock,
      scan,beq_self_eq_true,width,b,List.length_cons,c,advance,d,List.sum_cons,
      List.map_cons,f,a]
    exact ⟨a,rfl,by omega,trivial⟩

def event (c : Code) : Event :=
  {root := c.root,actor := 0,id := 1,
   facts := if c.pada = .atmane then [(1,.principal 4 0)] else []}

def scale : Level → Option Scale
  | .bare => none
  | .more => some ⟨2,1,.pair⟩
  | .most => some ⟨2,1,.unmarked⟩

def exampleFor (c : Code) (t now : Nat) (l : List Nat) : Request :=
  {story := ⟨event c,t,episodes c.root 0 t l,now⟩,
   bhvadi := [entry c.root],count := 1,scale := scale c.degree,
   contour := [.udatta,.anudatta,.anudatta]}

theorem one_series (c : Code) (h : c ∈ codes) :
    series (event c) = [c.pada] := by
  rw [valid] at h
  obtain ⟨r,p,d⟩ := c
  cases r <;> cases p <;> first | rfl | simp at h

theorem when (c : Code) (t now : Nat) (l : List Nat) :
    Applicable (exampleFor c t now l) ↔
      2 ≤ l.length ∧ t ≤ now ∧ now < t + (l.sum + l.length) := by
  obtain ⟨a,b,d,j,_⟩ := schedule (event c) t l
  have u := (range _ _ _ now b)
  rw [j] at u
  have s : Above (scale c.degree) := by cases c.degree <;> simp [scale,Above]
  have k : Agreement.CertifiedChoice (party (exampleFor c t now l)) none .parasmai
      (Agreement.make .parasmai .prathama .eka) :=
    (Agreement.controls ..).mpr ⟨rfl,rfl⟩
  constructor
  · rintro ⟨⟨_,m,_⟩,⟨_,z,_⟩,_⟩
    exact ⟨d ▸ (show 2 ≤ (episodes (event c).root (event c).actor t l).length from m),
      u.mp z⟩
  · rintro ⟨m,z⟩
    exact ⟨⟨a,by rw [← d] at m; exact m,b⟩,⟨List.mem_singleton.mpr rfl,u.mpr z,k,rfl⟩,s⟩

theorem witness (c : Code) (t now : Nat) (l : List Nat)
    (h : c ∈ codes) (n : 2 ≤ l.length) (a : t ≤ now) (b : now < t + (l.sum + l.length)) :
    grammar.outputs (exampleFor c t now l) = [spell c] := by
  rw [listed_outputs _ ((when ..).mpr ⟨n,a,b⟩)]
  change (series (event c)).map _ = _
  rw [one_series _ h,List.map_singleton,← value]
  have e : level (scale c.degree) = c.degree := by cases c.degree <;> rfl
  simp [code,exampleFor,event,e]

end Panini.Whole.Nitya
