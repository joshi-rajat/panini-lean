import Panini.Whole.EchoLength

/-!
# From the speech act to the two pronounced copies

A shared spelling is stored once, as a citation form at pause.
The tracks give length and tone at each vowel of each copy.
No cross-word sandhi is applied between copies.
-/

namespace Panini.Whole.Echo
open Certified

abbrev History := WordPath × Pair × Tracks
abbrev Output := String × Spoken

def fromWord (q : Request) (h : WordPath) (w : String) : List (History × Output) :=
  let p := pair (expression q h w)
  if license q h w p then
    (scans q h p).toList.flatMap fun t =>
      (speak q h p t).map (fun o => ((h,p,t),w,o))
  else []

def run (q : Request) :=
  (Address.run q.noun).flatMap fun (h,w) => fromWord q h w

def Derives (q : Request) (k : History) (o : Output) :=
  Double q k.1 o.1 k.2.1 ∧ Aligned q k.1 k.2.1 k.2.2 ∧
    Licensed q k.1 k.2.1 k.2.2 o.2

def Domain (q : Request) := Address.Domain q.noun ∧ Ready q

theorem derivation (q : Request) (k : History) (o : Output) :
    (k,o) ∈ run q ↔ Derives q k o := by
  obtain ⟨h,p,t⟩ := k
  obtain ⟨w,y⟩ := o
  change _ ↔ Double q h w p ∧ Aligned q h p t ∧ Licensed q h p t y
  rw [run,List.mem_flatMap]
  constructor
  · rintro ⟨⟨u,x⟩,j,m⟩
    change _ ∈ fromWord q u x at m
    simp only [fromWord] at m
    split at m
    · rename_i e
      have a := (split ..).mp ⟨j,e⟩
      obtain ⟨b,s,r⟩ := List.mem_flatMap.mp m
      have c := (alignment ..).mp (Option.mem_toList.mp s)
      obtain ⟨z,d,l⟩ := List.mem_map.mp r
      simp only [Prod.mk.injEq] at l
      obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩ := l
      exact ⟨a,c,(tests ..).mp (List.mem_filter.mp d).2⟩
    · contradiction
  · rintro ⟨a,b,c⟩
    obtain ⟨_,_,rfl⟩ := (shape ..).mp a
    obtain ⟨j,v⟩ := (split ..).mpr a
    refine ⟨(h,w),j,?_⟩
    change _ ∈ fromWord q h w
    simp only [fromWord,if_pos v]
    exact List.mem_flatMap.mpr ⟨t,Option.mem_toList.mpr ((alignment ..).mpr b),
      List.mem_map.mpr ⟨y,by rw [complete a b]; exact (precise a b y).mp c,rfl⟩⟩

theorem continues {q : Request} {h : WordPath} {w : String}
    (k : (h,w) ∈ Address.run q.noun) (v : Ready q) :
    ∃ p t, ∀ o, ((h,p,t),w,o) ∈ run q ↔ o ∈ options (threatens q) t := by
  have a := (shape q h w _).mpr ⟨(Address.complete ..).mp k,v,rfl⟩
  obtain ⟨t,b⟩ := tracks _ _ _ _ a
  refine ⟨pair (expression q h w),t,fun o => ?_⟩
  rw [derivation]
  exact (and_iff_right a).trans ((and_iff_right b).trans (precise a b o))

def calls : Pass Request History Output where
  accepts := Domain
  allows := Derives
  run := run
  checked := derivation
  progress q := by
    constructor
    · rintro ⟨g,v⟩
      obtain ⟨h,w,j⟩ := (Address.grammar.progress _).mp g
      obtain ⟨p,t,u⟩ := continues (q := q) ((Address.complete ..).mpr j) v
      obtain ⟨o,k⟩ := List.exists_mem_of_ne_nil (options (threatens q) t)
        (by unfold options; split <;> simp)
      exact ⟨_,_,(derivation ..).mp ((u o).mpr k)⟩
    · rintro ⟨k,o,h⟩
      obtain ⟨a,b,_⟩ := (shape ..).mp h.1
      exact ⟨(Address.grammar.progress _).mpr ⟨_,_,a⟩,b⟩

end Panini.Whole.Echo
