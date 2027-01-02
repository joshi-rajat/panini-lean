import Panini.Whole.IkPhases

/-!
# Enumerating the glide phase without enumerating schedules

Use the locally retimed block of IkChainSites. Test the original
right neighbour once per position. The independently checked family
comparison excludes contacts reserved for 6.1.101, including the
combined ṛ and ḷ class. On other eligible contacts 6.1.77 supplies
the glide. A new consonant can suppress a choice to its left. It
cannot create a choice or change its result. Thus a left-to-right
schedule can realize every subset of the original glide sites.

We include the unedited input and all intermediate forms. No
contraction, finality test or claim about other sandhi rules is made.
For the two local prescriptions and the timing convention see
TimedIkLaws, TimedIkReplay and IkChainSites.
-/

namespace Panini.Whole.IkSlideScan
open Batch.B126 TimedIk IkPhases

/-- Reading the next phone never consumes it. -/
def glide? (a : Phone) : Form → Option Phone
  | [] => none
  | b :: _ => do
    let x ← IkChain.left? a
    let z ← IkChain.vowel? b
    if sameFamily x z then none else some (.p (glide x.vowel.base))

theorem pair_iff (a b c : Phone) (q : Form) :
    glide? a (b :: q) = some c ↔
    ∃ x z, a = actual (Left.vowel x) ∧ b = actual z ∧
      together x z = false ∧ c = .p (winning x) := by
  rw [glide?]
  constructor
  · cases ha : IkChain.left? a with
    | none => simp
    | some x =>
      cases hb : IkChain.vowel? b with
      | none => simp
      | some z =>
        cases e : together x z
        · have h : sameFamily x z = false := by
            rw [← Bool.not_eq_true,family_iff,e]; decide
          intro k
          simp [h] at k
          exact ⟨x,z,(IkChain.left_iff ..).mp ha,(IkChain.vowel_iff ..).mp hb,
            e,by rw [picked,k]⟩
        · simp [(family_iff ..).mpr e]
  · rintro ⟨x,z,ha,hb,e,rfl⟩
    rw [(IkChain.left_iff ..).mpr ha,(IkChain.vowel_iff ..).mpr hb]
    simp [family_iff,e,picked]

private theorem at_pair {a b c : Phone} {q : Form} (h : glide? a (b :: q) = some c)
    (p : Form) : Glide (p ++ a :: b :: q) (p ++ c :: b :: q) := by
  obtain ⟨x,z,rfl,rfl,apart,rfl⟩ := (pair_iff ..).mp h
  let hist : History := ⟨winning x,.glide,slide x z⟩
  have valid : Valid (IkChain.clockFor x) x z hist := by
    rw [← replay_iff,replay,result]
    simp [IkChain.clockFor,ticks,selected,apart,hist]
  exact ⟨⟨(p,actual x.vowel,actual z,q),hist⟩,
    ⟨rfl,x,z,_,rfl,rfl,valid⟩,rfl,by simp [IkChain.Move.target,hist,slide]⟩

theorem edit_iff (w v : Form) :
    Glide w v ↔ ∃ p a b q c, w = p ++ a :: b :: q ∧
      v = p ++ c :: b :: q ∧ glide? a (b :: q) = some c := by
  constructor
  · rintro ⟨⟨⟨p,a,b,q⟩,h⟩,⟨rfl,x,z,t,ha,hb,hist⟩,cause,rfl⟩
    change h.cause = .glide at cause
    have eq := (license x z h.cause h.emitted).mpr hist.2.1.2
    rw [cause,selected] at eq
    cases e : together x z with
    | true => simp [e] at eq
    | false =>
      have out : h.emitted = slide x z := by simpa [e,eq_comm] using eq
      refine ⟨p,a,b,q,.p (winning x),rfl,?_,
        (pair_iff ..).mpr ⟨x,z,ha,hb,e,rfl⟩⟩
      change b = actual z at hb
      simp [IkChain.Move.target,out,slide,hb]
  · rintro ⟨p,a,b,q,c,rfl,rfl,h⟩
    exact at_pair h p

private theorem changes {a c : Phone} {w : Form} (h : glide? a w = some c) :
    a.vowel = true ∧ c.vowel = false := by
  cases w with
  | nil => contradiction
  | cons b q =>
    obtain ⟨x,_,rfl,_,_,rfl⟩ := (pair_iff ..).mp h
    exact ⟨IkChain.vowel _,by rw [picked]; cases x <;> decide⟩

/-- Every head decision still possible after a suffix edit was
already possible before that edit. -/
theorem blocking {w v : Form} (e : Glide w v) (a c : Phone)
    (h : glide? a v = some c) : glide? a w = some c := by
  obtain ⟨p,u,b,q,d,rfl,rfl,k⟩ := (edit_iff ..).mp e
  cases p with
  | cons => exact h
  | nil =>
    obtain ⟨_,z,_,rfl,_,_⟩ := (pair_iff a d c (b :: q)).mp h
    exact Bool.noConfusion ((changes k).2.symm.trans (IkChain.vowel z))

/-- Offer the original head first, and only then its possible replacement.
Compute the continuation once for both choices. -/
def scan : Form → List Form
  | [] => [[]]
  | a :: w =>
    let starts := a :: (glide? a w).toList
    let rest := scan w
    starts.flatMap fun c => rest.map (c :: ·)

theorem cons_iff (a : Phone) (w u : Form) :
    u ∈ scan (a :: w) ↔
      ∃ c t, (c = a ∨ glide? a w = some c) ∧ t ∈ scan w ∧ u = c :: t := by
  rw [scan]
  simp only [List.mem_flatMap,List.mem_cons,Option.mem_toList,Option.mem_def,List.mem_map]
  constructor
  · rintro ⟨c,h,t,g,rfl⟩
    exact ⟨c,t,h,g,rfl⟩
  · rintro ⟨c,t,h,g,rfl⟩
    exact ⟨c,h,t,g,rfl⟩

private theorem lift {w v : Form} (a : Phone) (h : Steps .glide w v) :
    Steps .glide (a :: w) (a :: v) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih =>
    obtain ⟨p,x,y,q,c,rfl,rfl,k⟩ := (edit_iff ..).mp e
    exact .cons (at_pair k (a :: p)) ih

theorem sound {w u : Form} (h : u ∈ scan w) : Steps .glide w u := by
  induction w generalizing u with
  | nil =>
    obtain rfl := List.mem_singleton.mp h
    exact .nil _
  | cons a w ih =>
    obtain ⟨c,t,hc,ht,rfl⟩ := (cons_iff ..).mp h
    have suffix := lift c (ih ht)
    rcases hc with rfl | hg
    · exact suffix
    cases w with
    | nil => contradiction
    | cons b q => exact .cons (at_pair hg []) suffix

theorem shrink {w v : Form} (e : Glide w v) : scan v ⊆ scan w := by
  obtain ⟨p,a,b,q,c,rfl,rfl,k⟩ := (edit_iff ..).mp e
  clear e
  induction p with
  | nil =>
    intro u hu
    obtain ⟨d,t,hd,ht,rfl⟩ := (cons_iff c (b :: q) u).mp hu
    rcases hd with rfl | hd
    · exact (cons_iff ..).mpr ⟨_,_,.inr k,ht,rfl⟩
    exact Bool.noConfusion ((changes k).2.symm.trans (changes hd).1)
  | cons v p ih =>
    intro u hu
    obtain ⟨d,t,hd,ht,rfl⟩ := (cons_iff v (p ++ c :: b :: q) u).mp hu
    exact (cons_iff v (p ++ a :: b :: q) _).mpr
      ⟨d,t,hd.imp_right (blocking (at_pair k p) v d),ih ht,rfl⟩

theorem stays (w : Form) : w ∈ scan w := by
  induction w with
  | nil => exact List.mem_singleton_self _
  | cons a w ih => exact (cons_iff ..).mpr ⟨a,w,.inl rfl,ih,rfl⟩

-- connects: Panini.Whole.IkChainSites | Panini.Whole.TimedIkReplay | scan_iff | One local family comparison at the original right neighbour suffices for every reachable glide result.
theorem scan_iff (w u : Form) : u ∈ scan w ↔ IkPhases.Steps .glide w u := by
  refine ⟨sound,?_⟩
  intro h
  induction h with
  | nil => exact stays _
  | cons e _ ih => exact shrink e ih

theorem no_duplicates (w : Form) : (scan w).Nodup := by
  induction w with
  | nil => simp [scan]
  | cons a w ih =>
    rw [scan,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro c _
      rw [List.pairwise_map]
      exact ih.imp fun ne same => ne (List.cons.inj same).2
    · have disjoint : (a :: (glide? a w).toList).Nodup := by
        rw [List.nodup_cons]
        constructor
        · intro h
          have g : glide? a w = some a := Option.mem_toList.mp h
          exact Bool.noConfusion ((changes g).1.symm.trans (changes g).2)
        · cases glide? a w <;> simp
      refine disjoint.imp ?_
      intro c d ne u hu v hv eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      exact ne (List.cons.inj eq).1

def eligible : Form → Nat
  | [] => 0
  | a :: w => if (glide? a w).isSome then eligible w + 1 else eligible w

theorem size (w : Form) : (scan w).length = 2 ^ eligible w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases h : glide? a w <;> simp [scan,h,eligible,ih,Nat.pow_succ,Nat.mul_two]

/-- Both glides can be realized only by starting on the left.
A right-first edit blocks the first contact. -/
example :
    scan [.p .i,.p .u,.p .a] =
      [[.p .i,.p .u,.p .a],[.p .i,.p .v,.p .a],
       [.p .y,.p .u,.p .a],[.p .y,.p .v,.p .a]] ∧
    scan [.p .i,.p .v,.p .a] = [[.p .i,.p .v,.p .a]] := by decide

example :
    scan [.p .i,.ii,.p .a] = [[.p .i,.ii,.p .a],[.p .i,.p .y,.p .a]] ∧
    scan [.rr,.p .«ḷ»,.p .k] = [[.rr,.p .«ḷ»,.p .k]] ∧
    scan [.p .u,.p .k,.p .i] = [[.p .u,.p .k,.p .i]] ∧
    scan [] = [[]] := by decide

end Panini.Whole.IkSlideScan
