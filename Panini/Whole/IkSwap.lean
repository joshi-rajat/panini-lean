import Panini.Whole.IkPhases

/-!
# Interchanging a glide followed by a contraction

Use exactly the two local edits of IkPhases, with the same ordinary
phones, the same priority within a pair and the same local retiming.
The glide consonant cannot participate in a contraction. If the surviving
right vowel is the first member of that contraction, its long replacement
has the same family representative. This includes ḷ contracting to ṝ.

The claim is directional. It preserves the endpoints and the causes
in reverse order, without asserting confluence or equality of histories.
-/

namespace Panini.Whole.IkSwap
open Batch.B126 TimedIk
open Initial (Vowel)
open IkPhases (Edit Glide Contract)

/-! ## From the timed proposals to contextual replacements -/

private theorem proposed (x : Left) (z : Vowel) :
    IkChain.Proposal (actual x.vowel) (actual z)
      ⟨winning x,(selected x z).1,(selected x z).2⟩ := by
  refine ⟨x,z,IkChain.clockFor x,rfl,rfl,?_⟩
  rw [← replay_iff,replay,result,if_pos (by simp [IkChain.clockFor,ticks])]
  rfl

private theorem edit_iff (d : Cause) (w u : Form) :
    Edit d w u ↔ ∃ (p q : Form) (x : Left) (z : Vowel),
      w = p ++ actual x.vowel :: actual z :: q ∧
      d = (selected x z).1 ∧ u = p ++ ((selected x z).2 ++ q) := by
  constructor
  · rintro ⟨⟨⟨p,a,b,q⟩,h⟩,⟨e,x,z,t,l,r,k⟩,c,f⟩
    have s := (license ..).mpr k.2.1.2
    change a = actual x.vowel at l
    change b = actual z at r
    refine ⟨p,q,x,z,?_,?_,?_⟩
    · simpa only [IkChain.Move.source,l,r] using e
    · exact c.symm.trans (congrArg Prod.fst s).symm
    · rw [← f,IkChain.Move.target,s]
      exact List.append_assoc ..
  · rintro ⟨p,q,x,z,rfl,rfl,rfl⟩
    exact ⟨⟨⟨p,actual x.vowel,actual z,q⟩,_⟩,⟨rfl,proposed x z⟩,rfl,List.append_assoc ..⟩

private theorem glide_iff (w u : Form) :
    Glide w u ↔ ∃ (p q : Form) (x : Left) (z : Vowel),
      w = p ++ actual x.vowel :: actual z :: q ∧ together x z = false ∧
      u = p ++ Phone.p (winning x) :: actual z :: q := by
  rw [Glide,edit_iff]
  refine exists_congr fun p => exists_congr fun q =>
    exists_congr fun x => exists_congr fun z => ?_
  cases h : together x z <;> simp [selected,h,slide]

private theorem contract_iff (w u : Form) :
    Contract w u ↔ ∃ (p q : Form) (x : Left) (z : Vowel),
      w = p ++ actual x.vowel :: actual z :: q ∧ together x z = true ∧
      u = p ++ stretch x :: q := by
  rw [Contract,edit_iff]
  refine exists_congr fun p => exists_congr fun q =>
    exists_congr fun x => exists_congr fun z => ?_
  cases h : together x z <;> simp [selected,h]

private theorem glide_at (p q : Form) (x : Left) (z : Vowel) (h : together x z = false) :
    Glide (p ++ actual x.vowel :: actual z :: q)
      (p ++ Phone.p (winning x) :: actual z :: q) :=
  (glide_iff ..).mpr ⟨p,q,x,z,rfl,h,rfl⟩

private theorem contract_at (p q : Form) (x : Left) (z : Vowel) (h : together x z = true) :
    Contract (p ++ actual x.vowel :: actual z :: q) (p ++ stretch x :: q) :=
  (contract_iff ..).mpr ⟨p,q,x,z,rfl,h,rfl⟩

private theorem consonant (x : Left) (z : Vowel) : Phone.p (winning x) ≠ actual z := by
  have h : (Phone.p (winning x)).vowel = false := by
    rw [picked]
    cases x <;> decide
  intro e
  rw [e,IkChain.vowel] at h
  contradiction

private theorem long_member (y : Left) :
    ∃ z : Vowel, actual z = stretch y ∧ Recital.rep z.base = Recital.rep y.vowel.base := by
  cases y <;> first
    | exact ⟨.«ī»,rfl,rfl⟩
    | exact ⟨.«ū»,rfl,rfl⟩
    | exact ⟨.«ṝ»,rfl,rfl⟩

private theorem still_different {x y : Left} {z : Vowel}
    (g : together x z = false) (e : actual z = actual y.vowel) :
    ∃ t, actual t = stretch y ∧ together x t = false := by
  obtain ⟨t,f,h⟩ := long_member y
  have b : z.base = y.vowel.base := by rw [← sound z,e,sound]
  refine ⟨t,f,?_⟩
  rwa [together,h,← b]

/-! ## All positions of the second pair

The first pair has become g,b. A second pair a,c can lie wholly
to the right, start on b, or lie wholly to the left. Both remaining
alignments would use g as one of the vowels. -/

private theorem positions {p q r s : Form} {g b a c : Phone}
    (ga : g ≠ a) (gc : g ≠ c) (e : p ++ g :: b :: q = r ++ a :: c :: s) :
    (∃ m, r = p ++ g :: b :: m ∧ q = m ++ a :: c :: s) ∨
    (r = p ++ [g] ∧ b = a ∧ q = c :: s) ∨
    (∃ m, p = r ++ a :: c :: m ∧ s = m ++ g :: b :: q) := by
  rcases List.append_eq_append_iff.mp e with ⟨m,rfl,h⟩|⟨m,rfl,h⟩
  · match m with
    | [] => exact (ga (List.cons.inj h).1).elim
    | [x] =>
      simp only [List.cons_append,List.nil_append,List.cons.injEq] at h
      obtain ⟨rfl,t,u⟩ := h
      exact .inr (.inl ⟨rfl,t,u⟩)
    | x :: y :: t =>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,rfl,u⟩ := h
      exact .inl ⟨t,rfl,u⟩
  · match m with
    | [] => exact (ga (List.cons.inj h).1.symm).elim
    | [_] => exact (gc (List.cons.inj (List.cons.inj h).2).1.symm).elim
    | x :: y :: t =>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,rfl,u⟩ := h
      exact .inr (.inr ⟨t,rfl,u⟩)

-- connects: Panini.Whole.IkPhases | Panini.Whole.TimedIkChoice | swap | Moving one contraction before a glide preserves the original glide even when both use the same right vowel.
theorem swap {w u v} (a : IkPhases.Glide w u) (b : IkPhases.Contract u v) :
    ∃ t, IkPhases.Contract w t ∧ IkPhases.Glide t v := by
  obtain ⟨p,q,x,z,rfl,h,rfl⟩ := (glide_iff ..).mp a
  obtain ⟨r,s,y,k,e,f,rfl⟩ := (contract_iff ..).mp b
  rcases positions (consonant x _) (consonant x _) e with
    ⟨m,rfl,rfl⟩ | ⟨rfl,j,rfl⟩ | ⟨m,rfl,rfl⟩
  · refine ⟨p ++ actual x.vowel :: actual z :: (m ++ stretch y :: s),?_,?_⟩
    · simpa only [List.append_assoc,List.cons_append] using
        contract_at (p ++ actual x.vowel :: actual z :: m) s y k f
    · simpa only [List.append_assoc,List.cons_append] using
        glide_at p (m ++ stretch y :: s) x z h
  · obtain ⟨t,new,g⟩ := still_different h j
    refine ⟨p ++ actual x.vowel :: stretch y :: s,?_,?_⟩
    · rw [j]
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        contract_at (p ++ [actual x.vowel]) s y k f
    · simpa only [List.append_assoc,List.cons_append,List.nil_append,new] using
        glide_at p s x t g
  · refine ⟨r ++ stretch y :: (m ++ actual x.vowel :: actual z :: q),?_,?_⟩
    · simpa only [List.append_assoc,List.cons_append] using
        contract_at r (m ++ actual x.vowel :: actual z :: q) y k f
    · simpa only [List.append_assoc,List.cons_append] using
        glide_at (r ++ stretch y :: m) q x z h

/-- The second pair ḷ,ṛ contracts to ṝ and cannot itself take the
glide route. The first i still gives y before the new ṝ. -/
example :
    (∃ t, Contract [.p .i,.p .«ḷ»,.p .«ṛ»] t ∧ Glide t [.p .y,.rr]) ∧
    ¬ Glide [.p .«ḷ»,.p .«ṛ»] [.p .l,.p .«ṛ»] := by
  constructor
  · apply swap (u := [.p .y,.p .«ḷ»,.p .«ṛ»])
    · have h := glide_at [] [.p .«ṛ»] .i .«ḷ» rfl
      rw [picked] at h
      exact h
    · exact contract_at [.p .y] [] .vocalicL .«ṛ» rfl
  · intro h
    obtain ⟨p,q,x,z,e,g,_⟩ := (glide_iff ..).mp h
    have len := congrArg List.length e
    simp at len
    obtain rfl : p = [] := by apply List.length_eq_zero_iff.mp; omega
    simp only [List.nil_append,List.cons.injEq] at e
    have l := (IkChain.left_iff ..).mpr e.1
    have r := (IkChain.vowel_iff ..).mpr e.2.1
    obtain rfl : Left.vocalicL = x := Option.some.inj l
    obtain rfl : Vowel.«ṛ» = z := Option.some.inj r
    exact Bool.noConfusion (show true = false from g)

end Panini.Whole.IkSwap
