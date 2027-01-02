import Panini.Whole.DeclLine

/-!
# Resolve nominal contacts in any order

Keep DeclLine's fixed frame, body convention and final adverb remainder.
Each slot corresponds to one supplied mention. The short a at the start
of every noninitial noun, and at the start of the adverb, belongs to
the junction immediately to its left. As in DeclLine, a false first
flag means that even the first stored body omits this initial a.

**Modeling assumption.** While a junction is pending its contribution
to the right context of earlier operations is the stored body followed
by the raw thematic a. This is a temporary spelling, with no claim
about a licensed inflection at that point. The initial a which an
earlier operation needs is fixed throughout. Only the remainder varies.
A move actually decodes the entire current remainder via DeclLine.add.
Only the local contribution is saved, leaving the other slots live.

This models scheduling of the ordinary contacts covered by DeclOpen,
including all their alternatives. It concerns the set of obtainable
texts. Enumeration order may vary. No further edits, reinterpretation
of word onsets, or ordering principle for unrestricted rules is assumed.
-/

namespace Panini.Whole.DeclAgenda
open DeclLine (Frame Item Good Segment Pieces Valid)
open DrinkGrade (Cue)

abbrev Slot := Item × Option String
abbrev State := List Slot

def initial (xs : List Item) : State := xs.map (·,none)
def items (z : State) := z.map Prod.fst

def text (q : Cue) : State → String
  | [] => DrinkGrade.tail q
  | (x,o) :: z => o.getD (x.body ++ "a") ++ text q z

/-- Zero-based positions in the unchanged list of slots. -/
def pending : State → List Nat
  | [] => []
  | (_,none) :: z => 0 :: (pending z).map Nat.succ
  | (_,some _) :: z => (pending z).map Nat.succ

theorem positions (xs : List Item) : pending (initial xs) = List.range xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 0 :: (pending (initial xs)).map Nat.succ = _
    rw [ih,List.length_cons,List.range_succ_eq_map]

variable (f : Frame) (q : Cue)

def Local (first : Bool) (x : Item) (b : String) :=
  ∃ s, Segment f first x s ∧ b = x.body ++ s

def Compatible (o : Option String) (b : String) := o = none ∨ o = some b

/-- The possible complete strings of a partially resolved line. Each
stored decision fixes its own contribution to the concatenation. -/
def Completes : Bool → State → String → Prop
  | _,[],w => w = DrinkGrade.tail q
  | first,(x,o) :: z,w => ∃ b t, Local f first x b ∧ Compatible o b ∧
      Completes false z t ∧ w = b ++ t

def Ready (first : Bool) (z : State) := ∃ w, Completes f q first z w

/-- A weaker invariant for arbitrary input. Pending slots have not
yet been checked. A finished slot must have a licensed realization. -/
def Sound : Bool → State → Prop
  | _,[] => True
  | first,(x,o) :: z => (∀ b, o = some b → Local f first x b) ∧ Sound false z

theorem empty (first : Bool) (xs : List Item) (w : String) :
    Completes f q first (initial xs) w ↔ Pieces f q first xs w := by
  induction xs generalizing first w with
  | nil => rfl
  | cons x xs ih =>
    change Completes f q first ((x,none) :: initial xs) w ↔ _
    rw [Completes,DeclLine.Pieces]
    constructor
    · rintro ⟨_,t,⟨s,m,rfl⟩,_,k,h⟩
      exact ⟨s,t,m,(ih ..).mp k,h⟩
    · rintro ⟨s,t,m,k,h⟩
      exact ⟨_,t,⟨s,m,rfl⟩,.inl rfl,(ih ..).mpr k,h⟩

theorem ready (first : Bool) (xs : List Item) :
    Ready f q first (initial xs) ↔ Valid f first xs := by
  rw [← DeclLine.progress f q first xs]
  simp only [Ready,empty,← DeclLine.exact]
  exact ⟨fun ⟨_,m⟩ => List.ne_nil_of_mem m,List.exists_mem_of_ne_nil _⟩

theorem start (first : Bool) (xs : List Item) : Sound f first (initial xs) := by
  induction xs generalizing first with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨fun _ h => by contradiction,ih false⟩

/-- Interior text is a legitimate source for the phone decoder even
if some of its slots have yet to be inflected. -/
theorem known {z : State} (h : Ready f q false z) :
    BodyCount.known (text q z) = true := by
  induction z with
  | nil => exact DeclPhones.tail_known q
  | cons a z ih =>
    rcases a with ⟨x,o⟩
    obtain ⟨_,_,t,⟨s,⟨⟨_,_,_,_,m⟩,g⟩,rfl⟩,e,k,_⟩ := h
    have tail := ih ⟨t,k⟩
    have a : BodyCount.known "a" = true := by decide
    rcases e with rfl | rfl <;>
      simp [text,DeclPhones.known_append,g rfl,tail,DeclPhones.core_known m,a]

theorem phones {z : State} (h : Ready f q false z) :
    ∃ t, DeclPhones.choose (text q z) = some t ∧ Ru.spell t = text q z := by
  obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp ((DeclPhones.exists_iff ..).mpr (known f q h))
  exact ⟨t,e,DeclPhones.spell e⟩

/-- Strip just the unchanged current continuation. -/
def settle (first : Bool) (x : Item) (t : String) : List String :=
  (DeclLine.add f first x t).filterMap fun w => VowelWritten.strip w t

theorem settle_iff (first : Bool) (x : Item) (t b : String) :
    b ∈ settle f first x t ↔ BodyCount.known t = true ∧ Local f first x b := by
  simp only [settle,List.mem_filterMap,DeclLine.item,VowelWritten.strip_iff]
  constructor
  · rintro ⟨_,⟨k,s,m,rfl⟩,e⟩
    have p := congrArg String.data e
    simp only [String.data_append] at p
    exact ⟨k,s,m,String.ext (List.append_cancel_right p)⟩
  · rintro ⟨k,s,m,rfl⟩
    exact ⟨_,⟨k,s,m,rfl⟩,rfl⟩

/-- The suffix passed to settle includes pending and finished slots. -/
def move : Bool → Nat → State → List State
  | _,_,[] => []
  | _,0,(_,some _) :: _ => []
  | first,0,(x,none) :: z =>
    (settle f first x (text q z)).map fun b => (x,some b) :: z
  | _,i+1,a :: z => (move false i z).map (a :: ·)

variable {f q} {first : Bool} {z u : State} {i : Nat} {w : String}

theorem change (h : u ∈ move f q first i z) :
    (pending z).Perm (i :: pending u) ∧ items u = items z ∧
    (Sound f first z → Sound f first u) ∧
    (Ready f q first z → Ready f q first u) ∧
    (∀ w, Completes f q first u w → Completes f q first z w) := by
  induction z generalizing first i u with
  | nil => simp [move] at h
  | cons a z ih =>
    rcases a with ⟨x,o⟩
    cases i with
    | zero =>
      cases o with
      | some => simp [move] at h
      | none =>
        rw [move,List.mem_map] at h
        obtain ⟨b,k,rfl⟩ := h
        have m := ((settle_iff ..).mp k).2
        refine ⟨.refl _,rfl,?_,?_,?_⟩
        · rintro ⟨_,s⟩
          exact ⟨by rintro _ h; cases h; exact m,s⟩
        · rintro ⟨_,_,t,_,_,j,_⟩
          exact ⟨_,b,t,m,.inr rfl,j,rfl⟩
        · rintro _ ⟨c,t,p,_,j,e⟩
          exact ⟨c,t,p,.inl rfl,j,e⟩
    | succ i =>
      rw [move,List.mem_map] at h
      obtain ⟨v,k,rfl⟩ := h
      obtain ⟨r,a,b,c,d⟩ := ih k
      refine ⟨?_,?_,fun g => ⟨g.1,b g.2⟩,?_,?_⟩
      · have j := r.map Nat.succ
        cases o with
        | some => exact j
        | none => exact (j.cons 0).trans (.swap ..)
      · simp only [items,List.map_cons] at a ⊢
        rw [a]
      · rintro ⟨_,y,t,m,e,l,_⟩
        obtain ⟨r,g⟩ := c ⟨t,l⟩
        exact ⟨_,y,r,m,e,g,rfl⟩
      · rintro _ ⟨y,t,m,e,l,p⟩
        exact ⟨y,t,m,e,d t l,p⟩


/-- The next index may be chosen freely. For any target string
compatible with the current decisions, a move keeps it possible. -/
theorem keep (h : Completes f q first z w) (e : i ∈ pending z) :
    ∃ u ∈ move f q first i z, Completes f q first u w := by
  induction z generalizing first i w with
  | nil => simp [pending] at e
  | cons a z ih =>
    rcases a with ⟨x,o⟩
    obtain ⟨b,t,m,k,r,eq⟩ := h
    cases i with
    | zero =>
      cases o with
      | some => simp [pending] at e
      | none =>
        have j := (settle_iff f first x (text q z) b).mpr ⟨known f q ⟨t,r⟩,m⟩
        exact ⟨(x,some b) :: z,List.mem_map.mpr ⟨b,j,rfl⟩,b,t,m,.inr rfl,r,eq⟩
    | succ i =>
      have a : i ∈ pending z := by cases o <;> simpa [pending] using e
      obtain ⟨u,j,g⟩ := ih r a
      exact ⟨(x,o) :: u,List.mem_map.mpr ⟨u,j,rfl⟩,b,t,m,k,g,eq⟩

theorem enabled (h : Ready f q first z) :
    move f q first i z ≠ [] ↔ i ∈ pending z := by
  constructor
  · intro m
    obtain ⟨u,j⟩ := List.exists_mem_of_ne_nil _ m
    exact (change j).1.mem_iff.mpr List.mem_cons_self
  · intro e
    obtain ⟨_,k⟩ := h
    obtain ⟨_,j,_⟩ := keep k e
    exact List.ne_nil_of_mem j

theorem no_stuck (h : Ready f q first z) :
    (∀ i, move f q first i z = []) ↔ pending z = [] := by
  constructor
  · intro none
    exact List.eq_nil_iff_forall_not_mem.mpr fun i e => (enabled h).mpr e (none i)
  · intro none i
    apply Decidable.byContradiction
    intro e
    exact List.eq_nil_iff_forall_not_mem.mp none i ((enabled h).mp e)

theorem terminal (a : Sound f first z) (e : pending z = []) :
    Completes f q first z w ↔ w = text q z := by
  induction z generalizing first w with
  | nil => rfl
  | cons s z ih =>
    rcases s with ⟨x,_|b⟩
    · simp [pending] at e
    simp only [pending,List.map_eq_nil_iff] at e
    rw [Completes,text]
    constructor
    · rintro ⟨_,t,_,h,k,rfl⟩
      have eq := (ih a.2 e).mp k
      simp only [Compatible,reduceCtorEq,false_or,Option.some.injEq] at h
      rw [← h,eq]; rfl
    · rintro rfl
      exact ⟨b,_,a.1 b rfl,.inr rfl,(ih a.2 e).mpr rfl,rfl⟩

variable (f q first)

/-- Enumerate all choices for one proposed sequence of indices,
including partial histories. An inapplicable move yields no state. -/
def visit : List Nat → State → List State
  | [],z => [z]
  | i :: order,z => (move f q first i z).flatMap (visit order)

def execute (z : State) (order : List Nat) : List String :=
  (visit f q first order z).filterMap fun u =>
    if pending u = [] then some (text q u) else none

def run (xs : List Item) (order : List Nat) := execute f q first (initial xs) order

variable {f q first} {order : List Nat}

theorem history (h : u ∈ visit f q first order z) :
    (pending z).Perm (order ++ pending u) ∧ items u = items z ∧
    (Sound f first z → Sound f first u) ∧
    (Ready f q first z → Ready f q first u) ∧
    (∀ w, Completes f q first u w → Completes f q first z w) := by
  induction order generalizing z with
  | nil =>
    rw [visit,List.mem_singleton] at h
    subst u
    exact ⟨.refl _,rfl,id,id,fun _ => id⟩
  | cons i order ih =>
    rw [visit,List.mem_flatMap] at h
    obtain ⟨v,k,r⟩ := h
    obtain ⟨a,b,c,d,e⟩ := change k
    obtain ⟨l,m,n,o,p⟩ := ih r
    exact ⟨a.trans (l.cons i),m.trans b,n ∘ c,o ∘ d,fun w => e w ∘ p w⟩

/-- Each successful move consumes one of the finitely many slots.
Consequently even a history whose indices are chosen adaptively is
bounded by the initial number of pending positions. -/
theorem length (h : u ∈ visit f q first order z) :
    order.length + (pending u).length = (pending z).length := by
  simpa using (history h).1.length_eq.symm

theorem build (h : Completes f q first z w) (a : Sound f first z)
    (e : order.Perm (pending z)) :
    ∃ u ∈ visit f q first order z, pending u = [] ∧ text q u = w := by
  induction order generalizing z with
  | nil =>
    have p := e.symm.eq_nil
    exact ⟨z,List.mem_cons_self,p,((terminal a p).mp h).symm⟩
  | cons i order ih =>
    obtain ⟨v,m,g⟩ := keep h (e.mem_iff.mp List.mem_cons_self)
    obtain ⟨r,_,s,_⟩ := change m
    obtain ⟨u,j,p,k⟩ := ih g (s a) (e.trans r).cons_inv
    exact ⟨u,List.mem_flatMap.mpr ⟨v,m,j⟩,p,k⟩

theorem execute_iff (a : Sound f first z) :
    w ∈ execute f q first z order ↔ order.Perm (pending z) ∧ Completes f q first z w := by
  simp only [execute,List.mem_filterMap,Option.ite_none_right_eq_some,Option.some.injEq]
  constructor
  · rintro ⟨u,j,p,rfl⟩
    obtain ⟨r,_,s,_,g⟩ := history j
    rw [p,List.append_nil] at r
    exact ⟨r.symm,g _ ((terminal (s a) p).mpr rfl)⟩
  · rintro ⟨e,h⟩
    exact build h a e

-- connects: Panini.Whole.DeclLine | Panini.Whole.DeclPhones | exact | Visiting any permutation with the current right contexts realizes precisely the independent list of pieces.
theorem exact (f : Frame) (q : Cue) (first : Bool) (xs : List Item) (order : List Nat)
    (w : String) :
    w ∈ run f q first xs order ↔
      order.Perm (List.range xs.length) ∧ Pieces f q first xs w := by
  rw [run,execute_iff (start ..),positions,empty]


theorem scheduled (f : Frame) (q : Cue) (first : Bool) (xs : List Item) (order : List Nat)
    (e : order.Perm (List.range xs.length)) (w : String) :
    w ∈ run f q first xs order ↔ w ∈ DeclLine.join f q first xs := by
  rw [exact,and_iff_right e,DeclLine.exact]

/-- Maximal histories finish all slots. In particular every proper
partial history from a valid input can continue. -/
theorem maximal {xs : List Item} (v : Valid f first xs)
    (h : u ∈ visit f q first order (initial xs)) :
    items u = xs ∧ Ready f q first u ∧
    order.length + (pending u).length = xs.length ∧
    ((∀ i, move f q first i u = []) ↔
      order.Perm (List.range xs.length) ∧ Pieces f q first xs (text q u)) := by
  obtain ⟨a,b,c,d,e⟩ := history h
  have r := d ((ready f q first xs).mpr v)
  have n := length h
  rw [positions,List.length_range] at n
  have l : items (initial xs) = xs := by simp [items,initial,Function.comp_def]
  refine ⟨b.trans l,r,n,?_⟩
  rw [no_stuck r]
  constructor
  · intro j
    rw [j,List.append_nil,positions] at a
    exact ⟨a.symm,(empty ..).mp (e _ ((terminal (c (start ..)) j).mpr rfl))⟩
  · rintro ⟨k,_⟩
    rw [k.length_eq,List.length_range] at n
    exact List.length_eq_zero_iff.mp (by omega)

/-- Preserve every already fixed slot while using any permutation
of the remaining positions. -/
theorem continue_at {xs : List Item} (v : Valid f first xs)
    (h : u ∈ visit f q first order (initial xs)) (rest : List Nat)
    (k : rest.Perm (pending u)) :
    execute f q first u rest ≠ [] ∧
      ∀ w ∈ execute f q first u rest, Pieces f q first xs w := by
  obtain ⟨_,_,s,r,b⟩ := history h
  obtain ⟨w,m⟩ := r ((ready f q first xs).mpr v)
  have a := s (start f first xs)
  exact ⟨List.ne_nil_of_mem ((execute_iff a).mpr ⟨k,m⟩),
    fun w j => (empty ..).mp (b w ((execute_iff a).mp j).2)⟩

private def exampleFrame : Frame := ⟨9,⟨1,3⟩⟩
private def mentions : List Item :=
  [⟨⟨1,3⟩,.agent,"phal",.neuter⟩,⟨⟨2,1⟩,.object,"śv",.masc⟩,
    ⟨⟨3,1⟩,.locus,"śram",.masc⟩]

theorem examples :
    let r := run exampleFrame .place true mentions
    let results := ["phalānyaśvamaśrametra","phalāniaśvamaśrametra"]
    text .place (initial mentions) = "phalaśvaśramatra" ∧
    (move exampleFrame .place true 0 (initial mentions)).map (text .place) =
      ["phalānyaśvaśramatra","phalāniaśvaśramatra"] ∧
    r [0,1,2] = results ∧ r [2,1,0] = results ∧ r [1,0,2] = results := by decide +kernel

theorem controls :
    let r := run exampleFrame .place true mentions
    r [2,0] = [] ∧ r [0,1,1] = [] ∧ r [3,2,1] = [] ∧ r [0,1,2,0] = [] ∧
    run exampleFrame .place false [] [] = ["tra"] ∧
    run exampleFrame .time true [⟨⟨1,2⟩,.agent,"phal",.neuter⟩] [0] = [] := by
  decide +kernel

end Panini.Whole.DeclAgenda
