import Panini.Whole.EchoInventory

/-!
# Which spelling ambiguities can the two tracks resolve?

Conditional on one successful reading, all others can be found
without generating the pronunciations again. This condition is
important when the observed pair itself could be ill-formed.
-/

namespace Panini.Whole.Echo
open Batch Certified WordEndings
open B063 (Count)
open Genitives (Addressee)

theorem prepare {w c s : String} {n : Count} {u : Repetition.Attitude}
    (a : (c,s,n) ∈ Address.decode w) (e : Expressive u) :
    ∃ (h : WordPath) (p : Pair) (t : Tracks), h.affix.num = n ∧ Double (witness c s n u) h w p ∧
      Aligned (witness c s n u) h p t := by
  obtain ⟨l,y,z⟩ := (Address.analyze ..).mp a
  let q := witness c s n u
  let h := Address.history q.noun l n
  have d := (shape q h w _).mpr
    ⟨⟨l,n,⟨y,number n,List.mem_cons_self⟩,rfl,z⟩,⟨rfl,e⟩,rfl⟩
  obtain ⟨t,b⟩ := tracks _ _ _ _ d
  exact ⟨h,_,t,rfl,d,b⟩

theorem necessary {w c s : String} {n : Count} {u : Repetition.Attitude} {o : Spoken}
    (m : (w,o) ∈ calls.outputs (witness c s n u)) :
    (c,s,n) ∈ Address.decode w ∧ u ∈ attitudes o ∧
      stock c n = o.1.map Nucleus.vowel := by
  obtain ⟨e,a,_⟩ := (canonical ..).mp m
  obtain ⟨h,p,t,d,b,k⟩ := prepare a e
  have v := (kept k ((readings b k _).mp m).2).1
  rw [d] at v
  exact ⟨a,(possibilities m u).mp m,v.symm⟩

theorem remaining {w : String} {o : Spoken} (ok : ∃ c s n u,
    (w,o) ∈ calls.outputs (witness c s n u)) (c s : String) (n : Count)
    (u : Repetition.Attitude) :
    (c,s,n,u) ∈ decode w w o ↔
    (c,s,n) ∈ Address.decode w ∧ u ∈ attitudes o ∧ stock c n = o.1.map Nucleus.vowel := by
  rw [decoded,and_iff_right rfl]
  refine ⟨necessary,?_⟩
  rintro ⟨a,k,v⟩
  obtain ⟨x,y,b,f,m⟩ := ok
  obtain ⟨aa,kk,vv⟩ := necessary m
  obtain ⟨e,i⟩ := (selected ..).mp k
  obtain ⟨ee,ii⟩ := (selected ..).mp kk
  obtain ⟨h,p,t,j,d,l⟩ := prepare a e
  obtain ⟨g,r,z,jj,dd,ll⟩ := prepare aa ee
  have q := same_options d l dd ll (by rw [j,jj]; exact v.trans vv.symm) (i.trans ii.symm)
  rw [readings d l,q]
  exact (readings dd ll _).mp m

def narrow (w : String) (o : Spoken) : List Candidate :=
  (Address.decode w).flatMap fun (c,s,n) =>
    if stock c n == o.1.map Nucleus.vowel then
      (attitudes o).map fun u => (c,s,n,u)
    else []

theorem narrowed (w : String) (o : Spoken) (ok : decode w w o ≠ []) (a : Candidate) :
    a ∈ narrow w o ↔ a ∈ decode w w o := by
  obtain ⟨⟨x,y,b,f⟩,m⟩ := List.exists_mem_of_ne_nil _ ok
  obtain ⟨c,s,n,u⟩ := a
  rw [remaining ⟨x,y,b,f,((decoded ..).mp m).2⟩,narrow,List.mem_flatMap]
  constructor
  · rintro ⟨⟨x,y,z⟩,v,j⟩
    dsimp only at j
    split at j
    · rename_i h
      obtain ⟨r,k,g⟩ := List.mem_map.mp j
      simp only [Prod.mk.injEq] at g
      obtain ⟨rfl,rfl,rfl,rfl⟩ := g
      exact ⟨v,k,beq_iff_eq.mp h⟩
    · contradiction
  · rintro ⟨v,k,h⟩
    exact ⟨(c,s,n),v,by simp [h,k]⟩


def replay (w : String) (o : Spoken) (x : Candidate) :=
  (calls.outputs (witness x.1 x.2.1 x.2.2.1 x.2.2.2)).contains (w,o)

def read (w v : String) (o : Spoken) :=
  if w == v then
    let xs := narrow w o
    if xs.head?.any (replay w o) then xs else []
  else []

theorem one_replay (w v : String) (o : Spoken) (a : Candidate) :
    a ∈ read w v o ↔ a ∈ decode w v o := by
  by_cases k : w = v
  · subst v
    simp only [read,beq_self_eq_true,if_true]
    by_cases t : decode w w o = []
    · have no (x : Candidate) : replay w o x = false := by
        obtain ⟨c,s,n,u⟩ := x
        have j : (c,s,n,u) ∉ decode w w o := by simp [t]
        simpa [decoded,replay,← Bool.not_eq_true] using j
      cases e : (narrow w o).head? <;> simp [no,t]
    · have p : (narrow w o).head?.any (replay w o) = true := by
        obtain ⟨x,j⟩ := List.exists_mem_of_ne_nil _ t
        have u := (narrowed w o t x).mpr j
        cases k : narrow w o with
        | nil => simp [k] at u
        | cons y ys =>
          have m := (narrowed w o t y).mp (by rw [k]; exact List.mem_cons_self)
          obtain ⟨c,s,n,u⟩ := y
          exact List.contains_iff_mem.mpr ((decoded ..).mp m).2
      rw [if_pos p]
      exact narrowed w o t _
  · simp [read,decode,k]

theorem complete_reader (q : Request) (w v : String) (o : Spoken) :
    w = v ∧ (w,o) ∈ calls.outputs q ↔
    q.preceding = [] ∧ Addressee q.noun.acts ∧
      ∃ n, Nominal.Numbered q.noun.count n ∧
        (q.noun.code,q.noun.stem,n,q.use) ∈ read w v o := by
  simp only [one_replay,inverse]

end Panini.Whole.Echo
