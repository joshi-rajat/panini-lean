import Panini.Whole.StreamCutIndex

/-!
# A fixed object can determine the breaks

Allow arbitrary bases including words that can themselves conceal
a join. Compare two divisions at their first differing cut. The longer
piece reconstructs a strictly longer object base. This also applies
to a dictionary whose longest and shortest bases differ by at most 18.
-/

namespace Panini.Whole.StreamCut
open Liquid

def Width (n : Nat) (s : Text) :=
  ∃ r : Reading, parse (String.mk s) = some r ∧ n ≤ r.base.data.length ∧ r.base.data.length < n + 19

theorem grows {n : Nat} {u v : Text} (a : Width n u) (b : Licensed v) :
    ¬ Width n (u ++ v) := by
  obtain ⟨r,k,f,_⟩ := a
  obtain ⟨t,h⟩ := (licensed_iff ..).mp b
  rintro ⟨x,p,_,e⟩
  have suf : 12 ≤ (span r.cue r.labial r.glide).data.length := by
    cases r.cue <;> cases r.labial <;> cases r.glide <;> decide
  have pre : 6 ≤ t.item.expected.data.length := by cases t.item <;> decide
  have l := minimum _ ((parse_iff ..).mp h).1
  rw [recover_merge k h p] at e
  simp only [fuse,String.data_append,List.length_append] at e
  omega

def Fixed (n : Nat) (s : Text) (i : Nat) (js : List Nat) :=
  ∀ v ∈ pieces s i js, Width n v

theorem possible {n : Nat} {s : Text} {i : Nat} {js : List Nat} (d : Fixed n s i js) :
    Good s i js := by
  intro v m
  obtain ⟨r,h,_⟩ := d v m
  exact (licensed_iff ..).mpr ⟨r,h⟩

theorem cannot_skip {n i j : Nat} {s : Text} {l : List Nat}
    (d : Fixed n s i (j::l)) : ¬ Fixed n s i [] := by
  obtain ⟨a,b⟩ := (step ..).mp (possible d)
  have e := grows (d _ List.mem_cons_self) (closed b)
  rw [after (Nat.le_of_lt (later a))] at e
  exact fun f => e (f _ List.mem_cons_self)

theorem no_later {n i j k : Nat} {s : Text} {l r : List Nat}
    (d : Fixed n s i (j::l)) (e : Fixed n s i (k::r)) : ¬ j < k := by
  intro u
  obtain ⟨a,b⟩ := (step ..).mp (possible d)
  obtain ⟨c,f⟩ := (step ..).mp (possible e)
  have q := Nat.le_of_lt (later a)
  have z := Nat.le_of_lt u
  have h : Licensed (sectionAt s j k) := by
    have g := last_pos (closed f)
    have w : sectionAt s j k ≠ [] := by
      intro t
      have m := congrArg List.length t
      simp [sectionAt] at m
      omega
    exact middle (x := sectionAt s i j) (z := s.drop k)
      (by rwa [← split_at s q z]) (by rw [after z]; exact closed b) w
  have p := grows (d _ List.mem_cons_self) h
  rw [← split_at s q z] at p
  exact p (e _ List.mem_cons_self)

-- connects: Panini.Whole.StreamCutFinest | Panini.Whole.StreamCutMerge | forced | All divisions using a common band of nineteen consecutive base lengths have identical breaks, including words that conceal joins.
theorem forced {n : Nat} {s : Text} {i : Nat} {l r : List Nat}
    (d : Fixed n s i l) (e : Fixed n s i r) : l = r := by
  induction l generalizing i r with
  | nil =>
    cases r with
    | nil => rfl
    | cons => exact (cannot_skip e d).elim
  | cons j js ih =>
    cases r with
    | nil => exact (cannot_skip d e).elim
    | cons k ks =>
      have a := no_later d e
      have b := no_later e d
      obtain rfl : j = k := by omega
      rw [Fixed,pieces,List.forall_mem_cons] at d e
      exact congrArg (j :: ·) (ih d.2 e.2)

theorem band {b : Book} {s : Text} {js : List Nat} {n : Nat}
    (d : ∀ t ∈ b, n ≤ t.data.length ∧ t.data.length < n+19)
    (h : Division b s js) : Fixed n s 0 js := by
  intro v m
  obtain ⟨x,z,p⟩ := h v m
  obtain ⟨_,r,k,_,t,_⟩ := (Liquid.recover ..).mp p
  exact ⟨r,k,by rw [t]; exact d _ z⟩

theorem fixed_base {b : String} {s : Text} {js : List Nat}
    (h : Division [b] s js) : Fixed b.data.length s 0 js :=
  band (by simp) h

theorem band_limit : (∀ t ∈ counter, 1 ≤ t.data.length ∧ t.data.length ≤ 1+19) ∧
    ∃ s, Division counter s [] ∧ Division counter s [19] := by
  refine ⟨?_,limit.2⟩
  simp only [counter,List.forall_mem_cons,sharp.1]
  decide +kernel

theorem singleton (b : String) (s : Text) (js : List Nat) :
    atIndex [b] s 0 = some js ↔ Division [b] s js := by
  rw [index]
  constructor
  · exact fun h => (listed ..).mp (List.mem_iff_getElem?.mpr ⟨0,h⟩)
  · intro h
    have w := (listed ..).mpr h
    cases f : divisions [b] s with
    | nil => rw [f] at w; contradiction
    | cons k ks =>
      have m : k ∈ divisions [b] s := by rw [f]; exact List.mem_cons_self
      rw [forced (fixed_base ((listed ..).mp m)) (fixed_base h)]
      rfl

end Panini.Whole.StreamCut
