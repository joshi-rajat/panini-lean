import Panini.Whole.EchoIntent

/-!
# Inverting the doubled call

The two unaccented citation forms and two tracks are observations.
The reader infers the SLP1 spelling, the stem, the number category
and the set of compatible attitudes. No numeral above two can be
recovered exactly. It is enough to test one witness for the plural.
-/

namespace Panini.Whole.Echo
open Batch Certified
open B063 (Count)
open Repetition (Attitude)
open Genitives (Addressee)

abbrev Candidate := String × String × Count × Attitude

def size : Count → Nat
  | .sg => 1 | .du => 2 | .pl => 3

theorem number (n : Count) : Nominal.Numbered (size n) n := by
  cases n <;> simp [Nominal.Numbered,size]

def witness (c s : String) (n : Count) (u : Attitude) : Request :=
  {noun := ⟨c,s,size n,⟨1,[(.call,1)]⟩⟩,use := u}

def Fits (c : String) (n : Count) (u : Attitude) (o : Output) :=
  let q := witness c "" n u
  let h := Address.history q.noun "" n
  ∃ t, Aligned q h (pair (expression q h o.1)) t ∧ o.2 ∈ options (u == .threat) t

theorem factor (q : Request) (o : Output) :
    o ∈ calls.outputs q ↔
    q.preceding = [] ∧ Expressive q.use ∧ Addressee q.noun.acts ∧
    ∃ n, Nominal.Numbered q.noun.count n ∧
      (q.noun.code,q.noun.stem,n) ∈ Address.decode o.1 ∧ Fits q.noun.code n q.use o := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨h,p,t⟩,a,b,d⟩
    have v := (precise a b _).mp d
    obtain ⟨⟨l,n,⟨k,m,y⟩,z,f⟩,⟨r,u⟩,e⟩ := (shape ..).mp a
    change h = Address.history q.noun l n at z
    change p = pair (expression q h o.1) at e
    subst p h
    exact ⟨r,u,y,n,m,(Address.analyze ..).mpr ⟨l,k,f⟩,t,b,v⟩
  · rintro ⟨r,u,y,n,m,k,t,b,v⟩
    obtain ⟨l,d,f⟩ := (Address.analyze ..).mp k
    let h := Address.history q.noun l n
    have a := (shape q h o.1 _).mpr ⟨⟨l,n,⟨d,m,y⟩,rfl,f⟩,⟨r,u⟩,rfl⟩
    have j : Aligned q h (pair (expression q h o.1)) t := b
    exact ⟨(h,_,t),a,j,(precise a j _).mpr v⟩

theorem canonical (c s : String) (n : Count) (u : Attitude) (o : Output) :
    o ∈ calls.outputs (witness c s n u) ↔
    Expressive u ∧ (c,s,n) ∈ Address.decode o.1 ∧ Fits c n u o := by
  rw [factor]
  constructor
  · rintro ⟨_,e,_,m,k,a,b⟩
    have y := (Nominal.column (size n) m).mpr k
    have z := (Nominal.column (size n) n).mpr (number n)
    obtain rfl := Option.some.inj (y.symm.trans z)
    exact ⟨e,a,b⟩
  · rintro ⟨e,a,b⟩
    exact ⟨rfl,e,List.mem_cons_self,n,number n,a,b⟩

def decode (w v : String) (s : Spoken) : List Candidate :=
  if w == v then
    (Address.decode w).flatMap fun (c,b,n) =>
      ((attitudes s).filter fun u =>
        (calls.outputs (witness c b n u)).contains (w,s)).map fun u => (c,b,n,u)
  else []

theorem decoded (w v : String) (s : Spoken) (c b : String) (n : Count) (u : Attitude) :
    (c,b,n,u) ∈ decode w v s ↔ w = v ∧ (w,s) ∈ calls.outputs (witness c b n u) := by
  by_cases h : w = v
  · rw [decode,if_pos (beq_iff_eq.mpr h),List.mem_flatMap,and_iff_right h]
    constructor
    · rintro ⟨⟨_,_,_⟩,_,k⟩
      obtain ⟨_,p,e⟩ := List.mem_map.mp k
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := e
      exact List.contains_iff_mem.mp (List.mem_filter.mp p).2
    · intro m
      have a := ((canonical ..).mp m).2.1
      have d : u ∈ attitudes s := (possibilities m u).mp m
      exact ⟨(c,b,n),a,List.mem_map.mpr ⟨u,List.mem_filter.mpr
        ⟨d,List.contains_iff_mem.mpr m⟩,rfl⟩⟩
  · simp [decode,h]

theorem inverse (q : Request) (w v : String) (s : Spoken) :
    w = v ∧ (w,s) ∈ calls.outputs q ↔
    q.preceding = [] ∧ Addressee q.noun.acts ∧
      ∃ n, Nominal.Numbered q.noun.count n ∧
        (q.noun.code,q.noun.stem,n,q.use) ∈ decode w v s := by
  simp only [factor q,decoded,canonical]
  constructor
  · rintro ⟨e,k,u,a,n,j,r⟩
    exact ⟨k,a,n,j,e,u,r⟩
  · rintro ⟨k,a,n,j,e,u,r⟩
    exact ⟨e,k,u,a,n,j,r⟩

end Panini.Whole.Echo
