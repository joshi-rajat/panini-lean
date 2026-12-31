import Panini.Whole.EchoCalls
import Panini.Whole.PlutaDuration

/-! Recover the two possible length patterns and their timings. -/

namespace Panini.Whole.Echo
open Certified WordEndings
open Pluta (Beat line note prolonged)

theorem readings {q : Request} {h : WordPath} {w : String} {p : Pair} {t : Tracks}
    (a : Double q h w p) (b : Aligned q h p t) (o : Output) :
    o ∈ calls.outputs q ↔ o.1 = w ∧ o.2 ∈ options (threatens q) t := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨j,r,u⟩,e,f,v⟩
    obtain ⟨d,_,z⟩ := (shape ..).mp e
    obtain ⟨k,_,y⟩ := (shape ..).mp a
    obtain ⟨eq,word⟩ := Calls.unique_word d k
    change j = h at eq
    subst j
    have rp : r = p := by
      change r = pair (expression q h o.1) at z
      rw [z,y,word]
    subst r
    have ut : u = t := Option.some.inj
      (((alignment ..).mpr f).symm.trans ((alignment ..).mpr b))
    subst u
    exact ⟨word,(precise e f _).mp v⟩
  · obtain ⟨x,y⟩ := o
    rintro ⟨rfl,m⟩
    exact ⟨(h,p,t),a,b,(precise a b _).mpr m⟩

def counts (o : Spoken) := (prolonged o.1,prolonged o.2)

def rise (s : Tone) (x : Beat) := prolong s (note x)

theorem at_end (s : Tone) (xs : List Beat) (x : Beat) :
    raised s (xs ++ [x]) = line xs ++ [rise s x] := by
  simp [raised,rise,line,changeLast,changeFirst]

theorem count (s : Tone) (xs : List Beat) (k : xs ≠ []) :
    prolonged (raised s xs) = 1 := by
  obtain ⟨a,x,rfl⟩ := Pluta.terminal k
  rw [at_end]
  simp only [prolonged,List.filter_append,List.length_append]
  change prolonged (line a) + 1 = 1
  rw [Pluta.original]

theorem lengths (t : Tracks) (u : t.1 ≠ []) (v : t.2 ≠ []) (b : Bool) :
    (options b t).map counts =
    if b then [(1,0),(0,1)] else [(1,0),(0,0)] := by
  cases b <;> simp [options,counts,firstHigh,otherHigh,firstFall,unchanged,
    count _ _ u,count _ _ v,Pluta.original]

theorem exactly_two (q : Request) (d : Domain q) :
    ∃ x y, x ≠ y ∧ ∀ z, z ∈ calls.outputs q ↔ z = x ∨ z = y := by
  obtain ⟨⟨h,p,t⟩,⟨w,o⟩,a,b,_⟩ := (calls.progress q).mp d
  obtain ⟨_,u,v⟩ := common b
  have e := lengths t u v (threatens q)
  have r : ∃ x y, options (threatens q) t = [x,y] ∧ x ≠ y := by
    cases k : threatens q
    · rw [k] at e
      refine ⟨_,_,rfl,?_⟩
      intro g
      simp [options,g] at e
      have c := e.1.symm.trans e.2
      contradiction
    · rw [k] at e
      refine ⟨_,_,rfl,?_⟩
      intro g
      simp [options,g] at e
      have c := e.1.symm.trans e.2
      contradiction
  obtain ⟨x,y,k,f⟩ := r
  refine ⟨(w,x),(w,y),by simp [f],?_⟩
  rintro ⟨s,l⟩
  rw [readings a b]
  simp [k,and_or_left]

theorem duration {q : Request} {o : Output} (a : o ∈ calls.outputs q) :
    (Pluta.stamps o.2).length ≤ 1 ∧
    (threatens q = true → (Pluta.stamps o.2).length = 1) ∧
    ∀ s ∈ Pluta.stamps o.2, ∃ n ∈ o.2.1 ++ o.2.2,
      Pluta.clock n s = true ∧ (s.components.map Prod.snd).sum = 3 := by
  obtain ⟨⟨h,p,t⟩,x,y,z⟩ := (calls.realizes ..).mp a
  obtain ⟨_,u,v⟩ := common y
  have r := List.mem_map_of_mem (f := counts) ((precise x y _).mp z)
  rw [lengths t u v] at r
  have k : (Pluta.stamps o.2).length = (counts o.2).1 + (counts o.2).2 := by
    simp [Pluta.stamps,Pluta.timings,counts,prolonged]
  rw [k]
  refine ⟨?_,?_,?_⟩
  · split at r <;> simp at r <;> rcases r with e|e <;> rw [e] <;> decide
  · intro g
    simp [g] at r
    rcases r with e|e <;> rw [e] <;> rfl
  · intro s j
    obtain ⟨n,e,c⟩ := (Pluta.located ..).mp j
    exact ⟨n,e,c,by rw [((Pluta.duration_iff ..).mp c).2]; exact (Pluta.three _).2⟩

end Panini.Whole.Echo
