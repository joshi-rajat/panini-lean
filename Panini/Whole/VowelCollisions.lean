import Panini.Whole.VowelChain

/-!
# Left-first and right-first readings of three ordinary vowels

Use VowelChain's three singleton words, with no lexical tags or
additional material. Retain both the regular and the licensed shortened
readings of VowelReader. A previously resolved boundary stays closed.
In particular a new consonant can block the one remaining boundary.
A finished reading is compared by its flattened phones, with vowel
quantity retained, forgetting the sites, divisions and multiplicities.

The classification concerns these two schedules in this model only.
It makes no claim that every triple is attested, that later consonant
operations have occurred, or that either order is historically preferred.
-/

namespace Panini.Whole.VowelCollisions
open Batch.B126 (Form)
open Initial (Vowel)
open VowelChain (State History Step Finished edge moves rules run)
open VowelReader (vowels table family)

def one (x : Vowel) : Form := [TimedIk.actual x]

def start (x y z : Vowel) : State := [one x,one y,one z]

/-- An actual run whose first selected boundary was k. -/
def Heard (x y z : Vowel) (k : Nat) (w : Form) :=
  ∃ (s : State) (h : History) (t : State),
    ((k,s) :: h,t) ∈ run (start x y z) ∧ t.flatten = w

def finish (l r : Form) : List Form :=
  match edge l r with
  | [] => [l ++ r]
  | xs => xs

def left (x y z : Vowel) : List Form :=
  Unknown.unique ((table (x,y)).flatMap fun v => finish v (one z))

def right (x y z : Vowel) : List Form :=
  Unknown.unique ((table (y,z)).flatMap fun v => finish (one x) v)

private theorem edge_pair (x y : Vowel) : edge (one x) (one y) = table (x,y) := by
  have e (t : Vowel) : IkChain.vowel? (TimedIk.actual t) = some t :=
    (IkChain.vowel_iff ..).mpr rfl
  simp [edge,one,e]

private theorem pair_moves (l r : Form) :
    moves [l,r] = (edge l r).map fun v => (0,[v]) := by simp [moves]

private theorem single_end {v : Form} {h : History} {t : State}
    (d : rules.Complete [v] h t) : t = [v] := by
  cases d with
  | done => rfl
  | cons e _ => exact (List.not_mem_nil ((VowelChain.moves_iff ..).mpr e)).elim

private theorem finish_iff (l r w : Form) :
    w ∈ finish l r ↔ ∃ h t, rules.Complete [l,r] h t ∧ t.flatten = w := by
  have terminal : Finished [l,r] ↔ edge l r = [] := by
    rw [← VowelChain.stopped,pair_moves,List.map_eq_nil_iff]
  constructor
  · unfold finish
    split
    · rename_i e
      intro m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨[],_,.done (terminal.mpr e),by simp⟩
    · intro m
      have a : Step [l,r] 0 [w] := by
        rw [← VowelChain.moves_iff,pair_moves]
        exact List.mem_map.mpr ⟨w,m,rfl⟩
      exact ⟨_,_,.cons a (.done ((VowelChain.stopped [w]).mp rfl)),by simp⟩
  · rintro ⟨h,t,d,rfl⟩
    cases d with
    | done k => simp [finish,terminal.mp k]
    | cons a b =>
      have m := (VowelChain.moves_iff ..).mpr a
      rw [pair_moves] at m
      obtain ⟨v,h,e⟩ := List.mem_map.mp m
      cases e
      rw [single_end b]
      have n := List.ne_nil_of_mem h
      cases e : edge l r with
      | nil => exact (n e).elim
      | cons => simpa [finish,e] using h

private theorem begin_iff (x y z : Vowel) (k : Nat) (w : Form) :
    Heard x y z k w ↔
    ∃ s, Step (start x y z) k s ∧ ∃ h t, rules.Complete s h t ∧ t.flatten = w := by
  simp only [Heard,VowelChain.exact]
  constructor
  · rintro ⟨s,h,t,d,e⟩
    cases d with
    | cons a b => exact ⟨_,a,_,_,b,e⟩
  · rintro ⟨s,a,h,t,b,e⟩
    exact ⟨_,_,_,.cons a b,e⟩

private theorem first_left (x y z : Vowel) (s : State) :
    Step (start x y z) 0 s ↔ ∃ v ∈ table (x,y), [v,one z] = s := by
  rw [← VowelChain.moves_iff,start,moves,pair_moves,edge_pair,edge_pair]
  simp [List.mem_map]

private theorem first_right (x y z : Vowel) (s : State) :
    Step (start x y z) 1 s ↔ ∃ v ∈ table (y,z), [one x,v] = s := by
  rw [← VowelChain.moves_iff,start,moves,pair_moves,edge_pair,edge_pair]
  simp [List.mem_map]

theorem left_iff (x y z : Vowel) (w : Form) :
    w ∈ left x y z ↔ Heard x y z 0 w := by
  simp only [left,Unknown.mem_unique,List.mem_flatMap,finish_iff,begin_iff,first_left]
  exact ⟨fun ⟨v,m,h⟩ => ⟨_,⟨v,m,rfl⟩,h⟩,by rintro ⟨_,⟨v,m,rfl⟩,h⟩; exact ⟨v,m,h⟩⟩

theorem right_iff (x y z : Vowel) (w : Form) :
    w ∈ right x y z ↔ Heard x y z 1 w := by
  simp only [right,Unknown.mem_unique,List.mem_flatMap,finish_iff,begin_iff,first_right]
  exact ⟨fun ⟨v,m,h⟩ => ⟨_,⟨v,m,rfl⟩,h⟩,by rintro ⟨_,⟨v,m,rfl⟩,h⟩; exact ⟨v,m,h⟩⟩

/-! ## Inclusion and overlap of the two sets of readings -/

inductive Kind where
  | same | leftSmaller | rightSmaller | crossing | apart
  deriving DecidableEq, Repr

/-- Crossing means there is a common reading and each schedule also
has a reading unavailable to the other. The implications in the first
two equivalences ask for inclusion of the entire corresponding set. -/
def Profile (x y z : Vowel) (d : Kind) :=
  ((∀ w, Heard x y z 0 w → Heard x y z 1 w) ↔ d = .same ∨ d = .leftSmaller) ∧
  ((∀ w, Heard x y z 1 w → Heard x y z 0 w) ↔ d = .same ∨ d = .rightSmaller) ∧
  ((∃ w, Heard x y z 0 w ∧ Heard x y z 1 w) ↔ d ≠ .apart)

def label (lr rl common : Bool) : Kind :=
  if lr then (if rl then .same else .leftSmaller)
  else if rl then .rightSmaller
  else if common then .crossing else .apart

def classify (x y z : Vowel) :=
  let l := left x y z
  let r := right x y z
  label (l.all r.contains) (r.all l.contains) (l.any r.contains)

private theorem exists_finish (l r : Form) : ∃ w, w ∈ finish l r := by
  cases e : edge l r with
  | nil => exact ⟨l ++ r,by simp [finish,e]⟩
  | cons v vs => exact ⟨v,by simp [finish,e]⟩

theorem nonempty (x y z : Vowel) :
    (∃ w, w ∈ left x y z) ∧ (∃ w, w ∈ right x y z) := by
  simp only [left,right,Unknown.mem_unique,List.mem_flatMap]
  obtain ⟨a,h⟩ := exists_finish (VowelReader.regular x y) (one z)
  obtain ⟨b,k⟩ := exists_finish (one x) (VowelReader.regular y z)
  exact ⟨⟨a,_,List.mem_cons_self,h⟩,⟨b,_,List.mem_cons_self,k⟩⟩

private theorem tests (l r : List Form) (hl : ∃ a, a ∈ l) (hr : ∃ a, a ∈ r) :
    let d := label (l.all r.contains) (r.all l.contains) (l.any r.contains)
    ((∀ w ∈ l, w ∈ r) ↔ d = .same ∨ d = .leftSmaller) ∧
    ((∀ w ∈ r, w ∈ l) ↔ d = .same ∨ d = .rightSmaller) ∧
    ((∃ w ∈ l, w ∈ r) ↔ d ≠ .apart) := by
  have all (u v : List Form) : u.all v.contains = true ↔ ∀ w ∈ u, w ∈ v := by
    simp only [List.all_eq_true,List.contains_iff_mem]
  have any : l.any r.contains = true ↔ ∃ w ∈ l, w ∈ r := by
    simp only [List.any_eq_true,List.contains_iff_mem]
  have p : l.all r.contains = true → l.any r.contains = true := by
    obtain ⟨a,m⟩ := hl
    exact fun e => any.mpr ⟨a,m,(all ..).mp e a m⟩
  have q : r.all l.contains = true → l.any r.contains = true := by
    obtain ⟨a,m⟩ := hr
    exact fun e => any.mpr ⟨a,(all ..).mp e a m,m⟩
  simp only [← all,← any]
  generalize l.all r.contains = a at *
  generalize r.all l.contains = b at *
  generalize l.any r.contains = c at *
  cases a <;> cases b <;> cases c <;> simp_all [label]

theorem profile (x y z : Vowel) : Profile x y z (classify x y z) := by
  simp only [Profile,← left_iff,← right_iff]
  exact tests _ _ (nonempty ..).1 (nonempty ..).2

private theorem unique {x y z : Vowel} {a b : Kind}
    (p : Profile x y z a) (q : Profile x y z b) : a = b := by
  have i := p.1.symm.trans q.1
  have j := p.2.1.symm.trans q.2.1
  have k := p.2.2.symm.trans q.2.2
  cases a <;> cases b <;> simp_all

/-! ## A prediction using only the three input vowels

The family indices of VowelReader are 0 for a, 1 for i, 2 for u,
3 for the liquids, with 4 collecting the remaining e, o, ai and au.
Once the middle ik has a family different from the initial non-a
vowel, the same test covers high vowels and liquids alike. A short
initial ik gives strict right inclusion instead of mere overlap.
-/

def shortIk (x : Vowel) : Bool := [.i,.u,.«ṛ»,.«ḷ»].contains x

def unlike (x y z : Vowel) : Kind :=
  if family y = family z then .same
  else if shortIk x then .rightSmaller else .crossing

def liquid (x y z : Vowel) : Kind :=
  if family x = 0 then
    if z = .«ṝ» then .apart
    else if y = .«ṝ» then .leftSmaller
    else if family z = 3 then .crossing
    else if x = .a then .same else .leftSmaller
  else if family x = 3 then
    if z = .«ṝ» then (if y = .«ṝ» then .same else .rightSmaller)
    else if y = .«ṝ» ∧ family z ≠ 3 then .apart else .crossing
  else unlike x y z

def predict (x y z : Vowel) : Kind :=
  match y with
  | .ai | .au => .same
  | .e | .o =>
    if (family x = 0 ∧ z = .a) ∨ ((x = .e ∨ x = .o) ∧ z ≠ .a)
    then .apart else .same
  | .a | .«ā» =>
    if family x = 0 then
      if 0 < family z ∧ family z < 4 then .apart else .same
    else if (x = .e ∨ x = .o) ∧
      (family z = 3 ∨ (y = .a ∧ z ≠ .«ā» ∧ z ≠ .ai ∧ z ≠ .au))
    then .apart else .same
  | .i | .«ī» | .u | .«ū» =>
    if family x = 0 then
      if x = .a ∧ z ≠ .a ∧ family y ≠ family z then .leftSmaller else .apart
    else if family x = family y then
      if family y = family z then .same else .apart
    else unlike x y z
  | .«ṛ» | .«ṝ» | .«ḷ» => liquid x y z

set_option maxHeartbeats 4000000 in
private theorem row (x : Vowel) :
    vowels.all (fun y => vowels.all fun z => decide (predict x y z = classify x y z)) = true := by
  cases x <;> decide +kernel

theorem agreement (x y z : Vowel) : predict x y z = classify x y z := by
  have m (v : Vowel) : v ∈ vowels := by cases v <;> decide
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp (row x) y (m y)) z (m z))

-- connects: Panini.Whole.VowelReader | Panini.Whole.VowelChain | classification | Characterize both inclusions and the existence of a common spelling for the two first-site choices.
theorem classification (x y z : Vowel) (d : Kind) :
    Profile x y z d ↔ predict x y z = d := by
  rw [agreement]
  exact ⟨unique (profile ..),fun e => e ▸ profile x y z⟩

theorem equal_iff (x y z : Vowel) :
    (∀ w, Heard x y z 0 w ↔ Heard x y z 1 w) ↔ predict x y z = .same := by
  have h := (classification x y z _).mpr rfl
  constructor
  · intro e
    have a := h.1.mp fun w => (e w).mp
    have b := h.2.1.mp fun w => (e w).mpr
    exact a.elim id (fun s => b.elim id (fun t => Kind.noConfusion (s.symm.trans t)))
  · intro e
    exact fun w => ⟨h.1.mpr (.inl e) w,h.2.1.mpr (.inl e) w⟩

theorem middle_diphthong (x z : Vowel) :
    (∀ w, Heard x .ai z 0 w ↔ Heard x .ai z 1 w) ∧
    (∀ w, Heard x .au z 0 w ↔ Heard x .au z 1 w) :=
  ⟨(equal_iff ..).mpr rfl,(equal_iff ..).mpr rfl⟩

/-- A middle ik differing in family from a non-a initial vowel
admits a common spelling in every case. If the second and third
families differ, the initial vowel decides which kind of overlap. -/
theorem middle_ik (x y z : Vowel) (hx : family x ≠ 0)
    (hy : family y ∈ [1,2,3]) (h : family x ≠ family y) :
    Profile x y z (unlike x y z) := by
  rw [classification]
  cases y <;> simp [family] at hy h hx <;> simp [predict,liquid,hx,h,family]

/-- Count each triple once by its input-based prediction, already
identified with its unique profile by classification. -/
def tally (d : Kind) :=
  (vowels.map fun x => (vowels.map fun y =>
    (vowels.filter fun z => decide (predict x y z = d)).length).sum).sum

set_option maxHeartbeats 4000000 in
theorem census :
    vowels.Nodup ∧ vowels.length ^ 3 = 2197 ∧
    tally .same = 1091 ∧ tally .leftSmaller = 84 ∧ tally .rightSmaller = 198 ∧
    tally .crossing = 530 ∧ tally .apart = 294 := by
  decide +kernel

theorem examples :
    left .a .i .u = [[.p .a,.p .y,.p .u]] ∧
    right .a .i .u = [[.p .a,.p .y,.p .u],[.p .e,.p .u]] ∧
    left .«ā» .i .u = [[.p .a,.p .y,.p .u]] ∧
    right .«ā» .i .u = [[.aa,.p .y,.p .u],[.p .e,.p .u]] ∧
    left .i .i .a = [[.p .y,.p .a],[.p .i,.p .a]] ∧
    right .i .i .a = [[.p .i,.p .y,.p .a],[.ii,.p .a]] ∧
    classify .u .a .i = .same ∧ classify .a .i .u = .leftSmaller ∧
    classify .i .u .a = .rightSmaller ∧ classify .«ī» .u .a = .crossing ∧
    classify .«ā» .i .u = .apart := by
  decide +kernel

end Panini.Whole.VowelCollisions
