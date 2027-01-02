import Panini.Whole.VowelReader
import Panini.Whole.Ranked

/-!
# Resolving overlapping ordinary vowel boundaries

One state contains a list of sound blocks. Initially each division is
an open external boundary. At each step pick any adjacent blocks which
currently touch at two ordinary vowels. Resolve their contact as in
VowelReader. The replacement is spoken once, and the whole result is
one block. The remaining divisions stay open. A consonant can block a
neighbor, while shrinking a singleton can change a neighboring vowel.

There is no pass inside a resolved block, including across a shortened
hiatus. Empty blocks are inert separators. This is a scheduling experiment
with the ordinary untagged inputs of VowelReader, at the same stopping
point before further consonant changes. No lexical or syntactic account
of a division or historical priority between distinct sites is assumed.
-/

namespace Panini.Whole.VowelChain
open Batch.B126 (Form Phone)
open Integration
open Initial (Vowel)
open WordContact (oral)
open VowelReader (table request)

abbrev State := List Form
abbrev History := Engine.Trace State Nat

def Adjacent (l r : Form) (x z : Vowel) :=
  l.getLast? = some (TimedIk.actual x) ∧ r.head? = some (TimedIk.actual z)

def Can (l r : Form) := ∃ x z, Adjacent l r x z

def License (l r v : Form) :=
  ∃ x z, Adjacent l r x z ∧ ∃ mid : Form, ∃ h,
    VowelEdge.Allows (request (x,z)) h (mid.map oral) ∧ v = l.dropLast ++ mid ++ r.tail

def edge (l r : Form) : List Form :=
  match l.getLast?.bind IkChain.vowel?,r.head?.bind IkChain.vowel? with
  | some x,some z => (table (x,z)).map fun mid => l.dropLast ++ mid ++ r.tail
  | _,_ => []

theorem spell (x z : Vowel) (mid : Form) :
    mid ∈ table (x,z) ↔ ∃ h, VowelEdge.Allows (request (x,z)) h (mid.map oral) := by
  rw [← VowelReader.inverse,VowelReader.interpret,List.mem_filter,
    and_iff_right (VowelReader.exhausts _),List.contains_iff_mem,List.mem_map]
  constructor
  · exact fun m => ⟨mid,m,rfl⟩
  · rintro ⟨u,m,k⟩
    have f (p : Form) : (p.map oral).filterMap (·.value) = p := by
      induction p <;> simp_all [oral]
    have e := congrArg (fun ys => ys.filterMap (·.value)) k
    simp only [f] at e
    exact e ▸ m

theorem expose (s : Option Phone) (x : Vowel) :
    s.bind IkChain.vowel? = some x ↔ s = some (TimedIk.actual x) := by
  cases s <;> simp [IkChain.vowel_iff]

theorem edge_iff (l r v : Form) : v ∈ edge l r ↔ License l r v := by
  constructor
  · unfold edge
    split
    · rename_i x z a b
      intro h
      obtain ⟨mid,m,rfl⟩ := List.mem_map.mp h
      obtain ⟨t,g⟩ := (spell ..).mp m
      exact ⟨x,z,⟨(expose ..).mp a,(expose ..).mp b⟩,mid,t,g,rfl⟩
    · simp
  · rintro ⟨x,z,⟨a,b⟩,mid,t,g,rfl⟩
    rw [edge,(expose ..).mpr a,(expose ..).mpr b]
    exact List.mem_map.mpr ⟨mid,(spell ..).mpr ⟨t,g⟩,rfl⟩

theorem available (l r : Form) : Can l r ↔ ∃ v, License l r v := by
  constructor
  · rintro ⟨x,z,h⟩
    obtain ⟨t,g⟩ := (spell x z (VowelReader.regular x z)).mp List.mem_cons_self
    exact ⟨_,x,z,h,_,t,g,rfl⟩
  · rintro ⟨_,x,z,h,_⟩
    exact ⟨x,z,h⟩

def Step (s : State) (k : Nat) (t : State) :=
  ∃ p l r q v, s = p ++ l :: r :: q ∧ k = p.length ∧
    t = p ++ v :: q ∧ License l r v

def Finished (s : State) := ∀ p l r q, s = p ++ l :: r :: q → ¬Can l r

def rules : Rules State Nat := ⟨Step,Finished⟩

def moves : State → List (Nat × State)
  | [] | [_] => []
  | l :: r :: q =>
    ((edge l r).map fun v => (0,v :: q)) ++
    (moves (r :: q)).map fun e => (e.1+1,l :: e.2)

theorem moves_iff (s : State) (k : Nat) (t : State) :
    (k,t) ∈ moves s ↔ Step s k t := by
  constructor
  · induction s generalizing k t with
    | nil => simp [moves]
    | cons l s ih =>
      cases s with
      | nil => simp [moves]
      | cons r q =>
        rw [moves,List.mem_append,List.mem_map,List.mem_map]
        rintro (⟨v,h,e⟩|⟨⟨j,u⟩,h,e⟩)
        · cases e
          exact ⟨[],l,r,q,v,rfl,rfl,rfl,(edge_iff ..).mp h⟩
        · cases e
          obtain ⟨p,x,y,b,v,a,c,d,g⟩ := (ih j u) h
          exact ⟨l :: p,x,y,b,v,congrArg (l :: ·) a,congrArg Nat.succ c,
            congrArg (l :: ·) d,g⟩
  · rintro ⟨p,l,r,q,v,rfl,rfl,rfl,h⟩
    induction p with
    | nil =>
      rw [List.nil_append,moves,List.mem_append]
      exact .inl (List.mem_map.mpr ⟨v,(edge_iff ..).mpr h,rfl⟩)
    | cons x p ih =>
      rw [List.cons_append]
      generalize a : p ++ l :: r :: q = tail at *
      cases tail with
      | nil => simp at a
      | cons y ys =>
        rw [moves,List.mem_append]
        exact .inr (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem stopped (s : State) : moves s = [] ↔ Finished s := by
  constructor
  · intro e p l r q h a
    obtain ⟨v,f⟩ := (available l r).mp a
    exact List.ne_nil_of_mem ((moves_iff s p.length (p ++ v :: q)).mpr
      ⟨p,l,r,q,v,h,rfl,rfl,f⟩) e
  · intro g
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨k,t⟩ a
    obtain ⟨p,l,r,q,v,h,_,_,f⟩ := (moves_iff s k t).mp a
    exact g p l r q h ((available ..).mpr ⟨v,f⟩)

theorem removes_one {s k t} (h : Step s k t) : t.length + 1 = s.length ∧ 0 < t.length := by
  obtain ⟨p,l,r,q,v,rfl,rfl,rfl,_⟩ := h
  simp
  omega

def system : Engine.System State Nat where
  next := moves
  rank s := s.length - 1
  decreases s k t h := by
    have := removes_one ((moves_iff ..).mp h)
    omega

def checked : Implements system rules := ⟨moves_iff,stopped⟩

def run (s : State) := Engine.runs system s

-- connects: Panini.Whole.VowelReader | Panini.Whole.Ranked | exact | Terminal histories use the current exposed vowels and resolve any open eligible contact without a fuel cutoff.
theorem exact (s : State) (h : History) (t : State) :
    (h,t) ∈ run s ↔ rules.Complete s h t := checked.exact_runs ..

theorem terminates (s : Nat → State) : ¬∀ k, ∃ i, Step (s k) i (s (k+1)) :=
  checked.no_infinite_path s

theorem progress {s t h} (p : rules.Prefix s h t) :
    ∃ k u, (h ++ k,u) ∈ run s ∧ Finished u ∧ (h ++ k).length ≤ s.length - 1 := by
  obtain ⟨k,u,d,m⟩ := checked.extend p
  have a := checked.bound (p.append d).ends.1
  exact ⟨k,u,m,d.ends.2,Nat.le_of_add_right_le a⟩

end Panini.Whole.VowelChain
