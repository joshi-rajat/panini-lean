import Panini.Whole.DeclLine

/-!
# One cardinality per participant in a joined clause

Keep the event and the ordinary conditions of DeclLine. Add one
condition on the supplied interpretation. Each identity has a single
cardinality at every occurrence, including the agent expressed by
the verb. Distinct identities may have the same cardinality. A
repeated identity does not have to keep its stem, gender or role.
The independent role and agent checks of DeclParty still apply.

Slot zero is the agent record. Slots one onward are the overt mentions
in input order. Report the first slot that disagrees with any prior
record of its identity and the earliest such prior slot. This is a
diagnostic for the supplied analysis. Morphological well-formedness
and the connected pronunciation are checked by DeclLine separately.
-/

namespace Panini.Whole.DeclIdentity
open Grammar Certified
open Personal (Party)
open DeclLine (Frame Item)
open FordAdverb (Request)

def parties (f : Frame) (x : Item) (xs : List Item) : List Party :=
  f.actor :: (x :: xs).map Item.focus

def Coherent (f : Frame) (x : Item) (xs : List Item) :=
  ∃ count : Nat → Nat, count f.actor.id = f.actor.count ∧
    ∀ y ∈ x :: xs, count y.focus.id = y.focus.count

def Mismatch (ps : List Party) (i j : Nat) :=
  ∃ a b, ps[i]? = some a ∧ ps[j]? = some b ∧ a.id = b.id ∧ a.count ≠ b.count

def First (ps : List Party) (i j : Nat) :=
  i < j ∧ Mismatch ps i j ∧
    (∀ k < j, ∀ l < k, ¬ Mismatch ps l k) ∧
    (∀ l < i, ¬ Mismatch ps l j)

/-- The scanner uses indexed lookups into one array. Neither the
lexical key nor the role is consulted when comparing two records. -/
def differs (ps : Array Party) (j i : Nat) :=
  ps[i]?.any fun a => ps[j]?.any fun b => a.id == b.id && a.count != b.count

def prior (ps : Array Party) (j : Nat) :=
  (List.range j).find? (differs ps j)

def locate (ps : List Party) : Option (Nat × Nat) :=
  let entries := ps.toArray
  let later := (List.range ps.length).find? fun j => (prior entries j).isSome
  later.bind fun j => (prior entries j).map (·,j)

def diagnose (f : Frame) (x : Item) (xs : List Item) :=
  locate (parties f x xs)

private theorem differs_iff (ps : List Party) (j i : Nat) :
    differs ps.toArray j i = true ↔ Mismatch ps i j := by
  simp only [differs,List.getElem?_toArray,Mismatch]
  cases ps[i]? <;> cases ps[j]? <;> simp

private theorem prior_iff (ps : List Party) (j i : Nat) :
    prior ps.toArray j = some i ↔
      Mismatch ps i j ∧ i < j ∧ ∀ l < i, ¬ Mismatch ps l j := by
  simp only [prior,List.find?_range_eq_some,List.mem_range,Bool.not_eq_true',
    ← Bool.not_eq_true,differs_iff]

private theorem prior_some (ps : List Party) (j : Nat) :
    (prior ps.toArray j).isSome = true ↔ ∃ i < j, Mismatch ps i j := by
  simp only [prior,List.find?_isSome,List.mem_range,differs_iff]

theorem locate_iff (ps : List Party) (i j : Nat) :
    locate ps = some (i,j) ↔ First ps i j := by
  simp only [locate,Option.bind_eq_some,Option.map_eq_some',Prod.mk.injEq,
    List.find?_range_eq_some,List.mem_range,Bool.not_eq_true',← Bool.not_eq_true,
    prior_some,prior_iff]
  constructor
  · rintro ⟨_,⟨_,_,earlier⟩,_,⟨m,p,f⟩,rfl,rfl⟩
    exact ⟨p,m,fun k r l s h => earlier k r ⟨l,s,h⟩,f⟩
  · rintro ⟨p,m,e,f⟩
    have bound : j < ps.length := by
      obtain ⟨_,_,_,s,_⟩ := m
      exact (List.getElem?_eq_some_iff.mp s).choose
    exact ⟨j,⟨⟨i,p,m⟩,bound,fun k h ⟨l,s,r⟩ => e k h l s r⟩,
      i,⟨m,p,f⟩,rfl,rfl⟩

private theorem clean (ps : List Party) :
    locate ps = none ↔ ∀ j < ps.length, ∀ i < j, ¬ Mismatch ps i j := by
  let check (j : Nat) := (prior ps.toArray j).isSome
  have no : locate ps = none ↔ (List.range ps.length).find? check = none := by
    change (((List.range ps.length).find? check).bind
      fun j => (prior ps.toArray j).map (·,j)) = none ↔ _
    cases a : (List.range ps.length).find? check with
    | none => simp
    | some j =>
      have h : (prior ps.toArray j).isSome = true := List.find?_some (p := check) a
      obtain ⟨i,k⟩ := Option.isSome_iff_exists.mp h
      simp [k]
  rw [no,List.find?_range_eq_none]
  simp only [check,Bool.not_eq_true',← Bool.not_eq_true,prior_some,not_exists,not_and]

def Assigned (ps : List Party) (count : Nat → Nat) :=
  ∀ p ∈ ps, count p.id = p.count

/-- The first recorded count extends to a total assignment by using
zero for absent identities. The default is never consulted for a
party actually present. -/
def values (ps : List Party) (id : Nat) :=
  ((ps.find? (fun p => p.id == id)).map Party.count).getD 0

private theorem agree {ps : List Party} (ok : locate ps = none)
    {p q : Party} (a : p ∈ ps) (b : q ∈ ps) (eq : p.id = q.id) :
    p.count = q.count := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp a
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp b
  have free := (clean ps).mp ok
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · exact Decidable.byContradiction fun ne =>
      free j (List.getElem?_eq_some_iff.mp hj).choose i h ⟨p,q,hi,hj,eq,ne⟩
  · exact congrArg Party.count (Option.some.inj (hi.symm.trans hj))
  · exact Decidable.byContradiction fun ne =>
      free i (List.getElem?_eq_some_iff.mp hi).choose j h ⟨q,p,hj,hi,eq.symm,Ne.symm ne⟩

theorem assigned (ps : List Party) (ok : locate ps = none) : Assigned ps (values ps) := by
  intro p a
  have found : (ps.find? (fun q => q.id == p.id)).isSome = true :=
    List.find?_isSome.mpr ⟨p,a,by simp⟩
  obtain ⟨q,h⟩ := Option.isSome_iff_exists.mp found
  rw [values,h]
  exact agree ok (List.mem_of_find?_eq_some h) a (eq_of_beq (List.find?_some (p := fun r : Party => r.id == p.id) h))

theorem locate_none (ps : List Party) :
    locate ps = none ↔ ∃ count, Assigned ps count := by
  constructor
  · exact fun h => ⟨_,assigned ps h⟩
  · rintro ⟨count,ok⟩
    rw [clean]
    rintro _ _ _ _ ⟨a,b,ha,hb,e,ne⟩
    apply ne
    rw [← ok a (List.mem_of_getElem? ha),← ok b (List.mem_of_getElem? hb),e]

theorem diagnose_iff (f : Frame) (x : Item) (xs : List Item) (i j : Nat) :
    diagnose f x xs = some (i,j) ↔ First (parties f x xs) i j :=
  locate_iff ..

theorem consistent (f : Frame) (x : Item) (xs : List Item) :
    diagnose f x xs = none ↔ Coherent f x xs := by
  simp [diagnose,locate_none,Assigned,parties,Coherent]

theorem failure (f : Frame) (x : Item) (xs : List Item) :
    (diagnose f x xs).isSome = true ↔ ¬ Coherent f x xs := by
  rw [Option.isSome_iff_ne_none,ne_eq,consistent]

/-! ## Checking the entire clause -/

def run (f : Frame) (x : Item) (xs : List Item) (a : Request)
    (e : Sight.Event) (t : Tense.Calendar) : List String :=
  if diagnose f x xs = none then DeclLine.run f x xs a e t else []

theorem recover (f : Frame) (x : Item) (xs : List Item) (a : Request)
    (e : Sight.Event) (t : Tense.Calendar) (h : Coherent f x xs) :
    run f x xs a e t = DeclLine.run f x xs a e t := by
  rw [run,if_pos ((consistent ..).mpr h)]

def Domain (f : Frame) (x : Item) (xs : List Item) (a : Request) (t : Tense.Calendar) :=
  Coherent f x xs ∧ FordAdverb.Suitable a ∧ Tense.Present t ∧
    DeclLine.Valid f true (x :: xs)

-- connects: Panini.Whole.DeclLine | Panini.Whole.VerbTail | complete | Constrain every overt occurrence and the understood agent by the same identity assignment before accepting the entire clause.
theorem complete (f : Frame) (x : Item) (xs : List Item) (a : Request)
    (e : Sight.Event) (t : Tense.Calendar) (w : String) :
    w ∈ run f x xs a e t ↔ Coherent f x xs ∧ FordAdverb.Suitable a ∧ Tense.Present t ∧
      ∃ p m, Nominal.Numbered f.actor.count m ∧ VerbTail.read w = some (p,e,m) ∧
        DeclLine.Pieces f a.cue true (x :: xs) p := by
  rw [run,List.mem_ite_nil_right,consistent,DeclLine.complete]

theorem progress (f : Frame) (x : Item) (xs : List Item) (a : Request)
    (e : Sight.Event) (t : Tense.Calendar) :
    run f x xs a e t ≠ [] ↔ Domain f x xs a t := by
  constructor
  · intro h
    obtain ⟨w,k⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨g,r,s,p,_,_,_,j⟩ := (complete ..).mp k
    exact ⟨g,r,s,(DeclLine.progress f a.cue ..).mp
      (List.ne_nil_of_mem ((DeclLine.exact ..).mpr j))⟩
  · rintro ⟨g,r,s,j⟩
    obtain ⟨p,k⟩ := List.exists_mem_of_ne_nil _ ((DeclLine.progress f a.cue ..).mpr j)
    have pos : 0 < f.actor.count := j.1.1.1
    have number : ∃ m, Nominal.Numbered f.actor.count m := by
      by_cases h : f.actor.count = 1
      · exact ⟨.sg,h⟩
      by_cases u : f.actor.count = 2
      · exact ⟨.du,u⟩
      exact ⟨.pl,show 3 ≤ f.actor.count by omega⟩
    obtain ⟨m,h⟩ := number
    exact List.ne_nil_of_mem ((complete f x xs a e t (p ++ Sight.finite e m)).mpr
      ⟨g,r,s,p,m,h,(VerbTail.read_iff ..).mpr rfl,(DeclLine.exact ..).mp k⟩)

private theorem actor_count {f : Frame} {xs : List Item} {first : Bool}
    (v : DeclLine.Valid f first xs) {y : Item} (a : y ∈ xs) (id : y.focus.id = f.actor.id) :
    y.focus.count = f.actor.count := by
  induction xs generalizing first with
  | nil => contradiction
  | cons z zs ih =>
    rw [DeclLine.Valid] at v
    rcases List.mem_cons.mp a with rfl | j
    · have localRole := v.1.1.2.2
      cases h : y.role <;> simp [DeclLine.view,h,id] at localRole
      exact congrArg Party.count localRole
    · exact ih v.2 j

/-- In a clause that already passes DeclLine, a conflict cannot
involve the actor. The remaining obstruction lies between overt
mentions of a different participant. -/
theorem nonactor {f : Frame} {x : Item} {xs : List Item} {a : Request}
    {e : Sight.Event} {t : Tense.Calendar} {w : String} {i j : Nat}
    (raw : w ∈ DeclLine.run f x xs a e t) (d : diagnose f x xs = some (i,j)) :
    0 < i ∧ i < j ∧ ∃ p q, (parties f x xs)[i]? = some p ∧
      (parties f x xs)[j]? = some q ∧ p.id = q.id ∧ p.id ≠ f.actor.id ∧
      p.count ≠ q.count := by
  obtain ⟨_,_,_,_,_,_,k⟩ := (DeclLine.complete ..).mp raw
  have valid := (DeclLine.progress f a.cue ..).mp (List.ne_nil_of_mem ((DeclLine.exact ..).mpr k))
  have same (b : Party) (m : b ∈ parties f x xs) (u : b.id = f.actor.id) :
      b.count = f.actor.count := by
    rcases List.mem_cons.mp m with rfl | h
    · rfl
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact actor_count valid hy u
  obtain ⟨ord,⟨p,q,r,s,z,ne⟩,_⟩ := (diagnose_iff ..).mp d
  have other : p.id ≠ f.actor.id := by
    intro u
    exact ne ((same p (List.mem_of_getElem? r) u).trans
      (same q (List.mem_of_getElem? s) (z.symm.trans u)).symm)
  refine ⟨?_,ord,p,q,r,s,z,other,ne⟩
  cases i with
  | zero =>
    have eq : f.actor = p := Option.some.inj r
    exact False.elim (other (congrArg Party.id eq.symm))
  | succ i => exact Nat.zero_lt_succ i

/-! ## Cardinal disagreement hidden by the plural

Both object mentions can refer to the same group. Use deva and
amara as different descriptions, with the initial a of amara
handled by the preceding nominal. The numeral is not pronounced.
Only one of the two descriptions will be assigned a new count. -/

def scene : Frame := ⟨9,⟨1,1⟩⟩
def deva : Item := ⟨⟨2,3⟩,.object,"dev",.masc⟩
def amara (k : Nat) : Item := ⟨⟨2,k⟩,.object,"mar",.masc⟩
def now : Tense.Calendar := ⟨7,4,2,⟨4,some 3⟩,[]⟩

private theorem same_plural (k : Nat) (hk : 3 ≤ k) (s : String) :
    DeclLine.Segment scene false (amara k) s ↔
      DeclLine.Segment scene false (amara 3) s := by
  have number (r : Nat) (h : 3 ≤ r) (n : Batch.B063.Count) :
      Nominal.Numbered r n ↔ n = .pl := by
    cases n <;> simp [Nominal.Numbered] <;> omega
  have ok (r : Nat) (h : 3 ≤ r) : DeclParty.Coherent (DeclLine.view scene (amara r)) :=
    ⟨show 0 < 1 by decide,show 0 < r by omega,show (2 : Nat) ≠ 1 by decide⟩
  simp only [DeclLine.Segment,DeclOpen.Piece,ok _ hk,ok 3 (by decide),true_and]
  simp only [DeclLine.view,amara,DeclLine.base,number k hk,number 3 (by decide)]

/-- A change to any other plural count leaves all local case,
contact and agreement conditions unchanged. -/
theorem plural (k : Nat) (hk : 3 ≤ k) (a : Request) (e : Sight.Event)
    (t : Tense.Calendar) (w : String) :
    w ∈ DeclLine.run scene deva [amara k] a e t ↔
    w ∈ DeclLine.run scene deva [amara 3] a e t := by
  simp only [DeclLine.complete,DeclLine.Pieces,same_plural k hk]
  rfl

theorem checked_plural (k : Nat) (hk : 3 ≤ k) (a : Request) (e : Sight.Event)
    (t : Tense.Calendar) (w : String) :
    w ∈ run scene deva [amara k] a e t ↔
      k = 3 ∧ w ∈ DeclLine.run scene deva [amara 3] a e t := by
  rw [run,List.mem_ite_nil_right,consistent,plural k hk]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨count,_,agree⟩
    have m := agree deva (by simp)
    have n := agree (amara k) (by simp)
    exact n.symm.trans m
  · rintro rfl
    exact (consistent ..).mp (by decide)

theorem heard :
    DeclLine.run scene deva [amara 3] FordAdverb.here .see now =
      ["devānamarānatrapaśyati"] ∧
    DeclLine.run scene deva [amara 4] FordAdverb.here .see now =
      ["devānamarānatrapaśyati"] ∧
    diagnose scene deva [amara 3] = none ∧
    diagnose scene deva [amara 4] = some (1,2) := by decide +kernel

theorem contrast :
    run scene deva [amara 3] FordAdverb.here .see now = ["devānamarānatrapaśyati"] ∧
    run scene deva [amara 4] FordAdverb.here .see now = [] := by
  obtain ⟨a,_,b,c⟩ := heard
  simp [run,b,c,a]

/-- Even access to the entire collection of pronunciations cannot
implement this filter on clauses passing the original grammar. -/
theorem no_surface_filter :
    ¬ ∃ test : List String → Bool, ∀ f x xs a e t,
      DeclLine.run f x xs a e t ≠ [] →
      (test (DeclLine.run f x xs a e t) = true ↔ Coherent f x xs) := by
  rintro ⟨test,p⟩
  obtain ⟨a,b,c,d⟩ := heard
  have good := p scene deva [amara 3] FordAdverb.here .see now (by rw [a]; simp)
  have bad := p scene deva [amara 4] FordAdverb.here .see now (by rw [b]; simp)
  rw [a,← consistent,c] at good
  rw [b,← consistent,d] at bad
  exact Option.noConfusion (bad.mp (good.mpr rfl))

theorem priority :
    diagnose scene deva [amara 3,amara 4,amara 5] = some (1,3) ∧
    diagnose scene deva [{amara 1 with focus := ⟨3,1⟩},
      {amara 2 with focus := ⟨3,2⟩},amara 4] = some (2,3) ∧
    diagnose scene {deva with focus := ⟨1,2⟩} [] = some (0,1) ∧
    diagnose scene deva [{amara 3 with role := .locus}] = none := by decide

end Panini.Whole.DeclIdentity
