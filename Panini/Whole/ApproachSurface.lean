import Panini.Whole.ApproachEvidence

/-!
# Three real contacts, in the order of the four words

Read the two tails before pause and the actual initial segment
of the prefixed verb. The independent account asks about three
witness endings in a continuous spelling with no word separators.
-/

namespace Panini.Whole.Approach

def speak (x : Query) (t : Words) :=
  if t.left.text = "as" ∧ t.right.text = "am" then
    prepend t.left.base (endings x.subject)
      (prepend t.left.base (endings x.patient)
        (prepend t.right.base (finalM t.verb) [t.verb]))
  else []

def sentence (t : Words) (p q r : String) :=
  (t.left.base ++ p) ++ ((t.left.base ++ q) ++ ((t.right.base ++ r) ++ t.verb))

def Says (x : Query) (t : Words) (w : String) :=
  ∃ p ∈ table x.subject, ∃ q ∈ table x.patient, ∃ r,
    Last t.verb r ∧ w = sentence t p q r

theorem surface (x : Query) (t : Words) (h : Evidence x t) (w : String) :
    w ∈ speak x t ↔ Says x t w := by
  obtain ⟨⟨_,_,_,_,_,_,c,d⟩,rfl⟩ := (evidence ..).mp h
  rw [speak,if_pos ⟨rfl,rfl⟩,endings_eq c,endings_eq d]
  simp [Says,prepend,sentence,List.mem_flatMap,List.mem_map,mRule,eq_comm]
  constructor
  · rintro ⟨p,h,_,⟨q,k,_,⟨r,j,rfl⟩,rfl⟩,rfl⟩
    exact ⟨p,h,q,k,r,j,rfl⟩
  · rintro ⟨p,h,q,k,r,j,rfl⟩
    exact ⟨p,h,_,⟨q,k,_,⟨r,j,rfl⟩,rfl⟩,rfl⟩

def texts (x : Query) := language x.subject x.patient x.pre

theorem computed (x : Query) (h : Valid x) :
    speak x (expected x) = texts x := by
  obtain ⟨_,_,_,_,p,_,c,d⟩ := h
  have j : (expected x).verb = Eti.output x.pre := rfl
  rw [speak,if_pos ⟨rfl,rfl⟩,endings_eq c,endings_eq d,j,lastWord _ p]
  rfl

def run (a : Bool) (x : Query) : List (Words × String) :=
  (start a x).flatMap fun t => (speak x t).map (t,·)

def Permits (x : Query) (t : Words) (w : String) := Evidence x t ∧ Says x t w

theorem exact (a : Bool) (x : Query) (t : Words) (w : String) :
    (t,w) ∈ run a x ↔ Permits x t w := by
  simp only [run,List.mem_flatMap,List.mem_map,Prod.mk.injEq,Permits,audit]
  constructor
  · rintro ⟨_,j,_,k,rfl,rfl⟩
    exact ⟨j,(surface _ _ j _).mp k⟩
  · exact fun ⟨e,s⟩ => ⟨_,e,_,(surface _ _ e _).mpr s,rfl,rfl⟩

end Panini.Whole.Approach
