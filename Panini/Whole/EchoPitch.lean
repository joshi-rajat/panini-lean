import Panini.Whole.EchoDuration

/-!
# What can a listener tell from length or pitch?

The same lexical input and speech-act graph are used in both
comparisons. Only the attitude changes. An observation of pitch
forgets duration, and an observation of duration forgets pitch.
-/

namespace Panini.Whole.Echo
open Batch Certified WordEndings
open Pluta (Beat line note pitches)

def melody (o : Spoken) := (pitches o.1,pitches o.2)

def markLast (s : Tone) (p : List Tone) := p.dropLast ++ [s]

theorem original (xs : List Beat) : pitches (line xs) = xs.map Beat.pitch := by
  simp [pitches,line,Function.comp_def,note]

theorem changed (s : Tone) (xs : List Beat) (h : xs ≠ []) :
    pitches (raised s xs) = markLast s (xs.map Beat.pitch) := by
  obtain ⟨a,x,rfl⟩ := Pluta.terminal h
  rw [at_end]
  simp [pitches,line,Function.comp_def,note,rise,prolong,markLast]

def firstPitch (n : Nat) := Tone.high :: List.replicate n Tone.low
def otherPitch (n : Nat) := List.replicate (n+1) Tone.low

theorem drops (s : Tone) (n : Nat) :
    markLast s (otherPitch n) = List.replicate n Tone.low ++ [s] := by
  simp [markLast,otherPitch]

theorem first_same (n : Nat) :
    markLast .high (firstPitch n) = firstPitch n ↔ n = 0 := by
  cases n with
  | zero => decide
  | succ n =>
    have h : List.replicate (n+1) Tone.low = List.replicate n Tone.low ++ [.low] :=
      List.replicate_succ' ..
    simp [markLast,firstPitch,h,List.dropLast_cons_of_ne_nil]

theorem other_different (n : Nat) :
    markLast .high (otherPitch n) ≠ otherPitch n := by
  rw [drops,otherPitch,List.replicate_succ']
  simp

theorem never (xs : List Tone) :
    markLast .high xs ≠ markLast .svarita xs := by simp [markLast]

def SamePitch (t : Tracks) :=
  ∃ x ∈ options true t, ∃ y ∈ options false t, melody x = melody y

theorem pitch_iff {q : Request} {h : WordPath} {w : String} {p : Pair} {t : Tracks}
    (a : Double q h w p) (b : Aligned q h p t) :
    SamePitch t ↔ B132.nuclei q.noun.code = 0 := by
  obtain ⟨_,u,v⟩ := common b
  obtain ⟨e,f⟩ := parallel a b
  change t.1.map Beat.pitch = firstPitch _ at e
  change t.2.map Beat.pitch = otherPitch _ at f
  simp [SamePitch,options,firstHigh,otherHigh,firstFall,unchanged,melody,original,
    changed _ _ u,changed _ _ v,e,f,first_same,other_different,never]


theorem count_iff (t : Tracks) (u : t.1 ≠ []) (v : t.2 ≠ []) (n : Nat × Nat) :
    ((∃ x ∈ options true t, counts x = n) ∧
      (∃ y ∈ options false t, counts y = n)) ↔ n = (1,0) := by
  rw [← List.mem_map,← List.mem_map,lengths t u v,lengths t u v]
  simp only [if_true,Bool.false_eq_true,if_false,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨e|e,g|g⟩
    · exact e
    · exact e
    · exact g
    · have k := e.symm.trans g
      contradiction
  · exact fun e => ⟨.inl e,.inl e⟩

theorem separates (t : Tracks) (u : t.1 ≠ []) (v : t.2 ≠ []) (o : Spoken)
    (x : o ∈ options true t) : o ∉ options false t := by
  have y : raised .high t.1 ≠ raised .svarita t.1 := by
    intro h
    have k := congrArg pitches h
    rw [changed _ _ u,changed _ _ u] at k
    exact never _ k
  have z : raised .high t.1 ≠ line t.1 := by
    intro h
    have k := count .high t.1 u
    rw [h,Pluta.original] at k
    contradiction
  have d : raised .high t.2 ≠ line t.2 := by
    intro h
    have k := count .high t.2 v
    rw [h,Pluta.original] at k
    contradiction
  simp [options] at x
  rcases x with rfl|rfl <;> simp [options,firstHigh,otherHigh,firstFall,unchanged,y,z,d]

def SameNoun (q r : Request) :=
  Domain q ∧ Domain r ∧ q.noun = r.noun ∧ threatens q = true ∧ threatens r = false

def Heard {α : Type} (q : Request) (f : Spoken → α) (x : α) :=
  ∃ o ∈ calls.outputs q, f o.2 = x

theorem observe {q : Request} {h : WordPath} {w : String} {p : Pair} {t : Tracks}
    (a : Double q h w p) (b : Aligned q h p t) {α : Type} (f : Spoken → α) (x : α) :
    Heard q f x ↔ ∃ o ∈ options (threatens q) t, f o = x := by
  constructor
  · rintro ⟨o,m,e⟩
    exact ⟨_,((readings a b _).mp m).2,e⟩
  · rintro ⟨o,m,e⟩
    exact ⟨(w,o),(readings a b _).mpr ⟨rfl,m⟩,e⟩

theorem compare {q r : Request} (e : SameNoun q r) :
    (∀ x, Heard q counts x ∧ Heard r counts x ↔ x = (1,0)) ∧
    ((∃ x, Heard q melody x ∧ Heard r melody x) ↔ B132.nuclei q.noun.code = 0) ∧
    (∀ o, o ∈ calls.outputs q → o ∉ calls.outputs r) := by
  obtain ⟨d,g,n,u,v⟩ := e
  obtain ⟨h,w,j⟩ := (Address.grammar.progress _).mp d.1
  have a := (shape q h w _).mpr ⟨j,d.2,rfl⟩
  obtain ⟨t,b⟩ := tracks _ _ _ _ a
  have k : Double r h w (pair (expression q h w)) := by
    apply (shape ..).mpr
    exact ⟨by rw [← n]; exact j,g.2,by simp [expression,n]⟩
  have z : Aligned r h (pair (expression q h w)) t := by
    unfold Aligned at b ⊢
    rw [← n]
    exact b
  obtain ⟨_,l,m⟩ := common b
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [observe a b,observe k z,u,v,count_iff t l m]
  · rw [← pitch_iff a b]
    simp only [observe a b,observe k z,u,v,SamePitch]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,y,hy,j⟩
      exact ⟨x,hx,y,hy,j.symm⟩
    · rintro ⟨x,hx,y,hy,j⟩
      exact ⟨_,⟨x,hx,rfl⟩,y,hy,j.symm⟩
  · intro o
    rw [readings a b,readings k z,u,v]
    exact fun h j => separates t l m _ h.2 j.2

end Panini.Whole.Echo
