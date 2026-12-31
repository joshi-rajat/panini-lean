import Panini.Whole.Visibility

/-!
# Can one historical state explain a client's view?

Edits replace the same whole span in chronological order. At each
edit, 8.2.1–3 decide whether the client requires the old or new side.
We ask whether a single cut in the history satisfies every such choice.
We do not prescribe a cut if an earlier edit is hidden and a subsequent
one is visible. This is a check on a representation of histories.
-/

namespace Panini.Whole.Snapshot
open Visibility
open Certified.ConsonantChoice (Seen)

abbrev Span := List Sound
abbrev View := Nat × Span

def Chain : Span → List Edit → Prop
  | _,[] => True
  | x,e::es => e.old = x ∧ Chain e.new es

def Continues (c : Client) (es : List Edit) :=
  es.Pairwise (fun a b => Hidden a c → Hidden b c)

def concealed (c : Client) (e : Edit) := test e c (.old,e.old)

theorem local_iff (c : Client) (e : Edit) : concealed c e = true ↔ Hidden e c := by
  simp [concealed,test_iff]

def check : Span → List Edit → Bool
  | _,[] => true
  | x,e::es => e.old == x && check e.new es

theorem chain_iff (x : Span) (es : List Edit) : check x es = true ↔ Chain x es := by
  induction es generalizing x <;> simp_all [Chain,check]

def scan (c : Client) : Span → List Edit → Option View
  | x,[] => some (0,x)
  | x,e::es =>
    if concealed c e then
      if es.all (concealed c) then some (0,x) else none
    else (scan c e.new es).map (fun v => (v.1+1,v.2))

def inspect (c : Client) (x : Span) (es : List Edit) : Option View :=
  if check x es then scan c x es else none

theorem step (c : Client) (e : Edit) (es : List Edit) :
    Continues c (e::es) ↔ if concealed c e then ∀ t ∈ es, Hidden t c else Continues c es := by
  rw [Continues,List.pairwise_cons]
  split
  · rename_i k
    constructor
    · exact fun h t a => h.1 t a ((local_iff ..).mp k)
    · intro d
      exact ⟨fun t a _ => d t a,List.pairwise_iff_getElem.mpr (fun _ _ _ hj _ _ => d _ (List.getElem_mem hj))⟩
  · rename_i k
    have g := mt (local_iff c e).mpr k
    simp [g,Continues]

theorem exists_iff (c : Client) (x : Span) (es : List Edit) :
    (scan c x es).isSome = true ↔ Continues c es := by
  induction es generalizing x with
  | nil => simp [scan,Continues]
  | cons e es ih =>
    rw [step,scan]
    split
    · simp [Option.isSome_ite,List.all_eq_true,local_iff]
    · simp [ih]

theorem possible (c : Client) (x : Span) (es : List Edit) :
    (inspect c x es).isSome = true ↔ Chain x es ∧ Continues c es := by
  rw [inspect]
  split <;> simp_all [chain_iff,exists_iff]

def atCut : Span → List Edit → Span
  | x,[] => x
  | _,e::es => atCut e.new es

def Describes (c : Client) (x : Span) (es : List Edit) (v : View) :=
  ∃ l r : List Edit, es = l ++ r ∧ (∀ e ∈ l, ¬ Hidden e c) ∧
    (∀ e ∈ r, Hidden e c) ∧ v = (l.length,atCut x l)

theorem zero (c : Client) (x : Span) (e : Edit) (es : List Edit) (v : View)
    (h : Hidden e c) :
    Describes c x (e::es) v ↔ (∀ t ∈ es, Hidden t c) ∧ v = (0,x) := by
  constructor
  · rintro ⟨_|⟨a,l⟩,r,f,d,g,rfl⟩
    · simp only [List.nil_append] at f
      rw [← f,List.forall_mem_cons] at g
      exact ⟨g.2,rfl⟩
    · have q := (List.cons.inj f).1
      exact (d _ List.mem_cons_self (q ▸ h)).elim
  · rintro ⟨k,rfl⟩
    exact ⟨[],e::es,rfl,by simp,List.forall_mem_cons.mpr ⟨h,k⟩,rfl⟩

theorem succ (c : Client) (x : Span) (e : Edit) (es : List Edit) (v : View)
    (h : ¬Hidden e c) :
    Describes c x (e::es) v ↔
      ∃ u, Describes c e.new es u ∧ (u.1+1,u.2) = v := by
  constructor
  · rintro ⟨_|⟨a,l⟩,r,f,d,g,rfl⟩
    · simp only [List.nil_append] at f
      rw [← f] at g
      exact (h (g _ List.mem_cons_self)).elim
    · obtain ⟨rfl,rfl⟩ := List.cons.inj f
      exact ⟨_,⟨l,r,rfl,(List.forall_mem_cons.mp d).2,g,rfl⟩,rfl⟩
  · rintro ⟨_,⟨l,r,rfl,d,g,rfl⟩,rfl⟩
    exact ⟨e::l,r,rfl,List.forall_mem_cons.mpr ⟨h,d⟩,g,rfl⟩

theorem scan_iff (c : Client) (x : Span) (es : List Edit) (v : View) :
    scan c x es = some v ↔ Describes c x es v := by
  induction es generalizing x v with
  | nil =>
    constructor
    · intro h
      exact ⟨[],[],rfl,by simp,by simp,(Option.some.inj h).symm⟩
    · rintro ⟨l,r,k,_,_,rfl⟩
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp k.symm
      rfl
  | cons e es ih =>
    rw [scan]
    split
    · rename_i h
      rw [zero _ _ _ _ _ ((local_iff ..).mp h)]
      rw [Option.ite_none_right_eq_some,List.all_eq_true,Option.some.injEq]
      simp only [local_iff,eq_comm (a := v)]
    · rename_i h
      rw [succ _ _ _ _ _ (mt (local_iff ..).mpr h)]
      cases a : scan c e.new es <;> simp [← ih,a]

-- connects: Panini.Whole.Visibility | Panini.Certified.ConsonantChoice | exact | A physical chain admits precisely the prefixes that preserve all individual side requirements.
theorem exact (c : Client) (x : Span) (es : List Edit) (v : View) :
    inspect c x es = some v ↔ Chain x es ∧ Describes c x es v := by
  simp only [inspect,Option.ite_none_right_eq_some,chain_iff,scan_iff]

end Panini.Whole.Snapshot
