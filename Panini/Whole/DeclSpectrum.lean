import Panini.Whole.DeclClause
import Panini.Whole.DeclMultiplicity

/-!
# How many nominal readings survive the last verb?

Retain the unspaced short-a clauses of DeclClause. Count distinct
answers, including gender, case and the two numbers. The comparisons
use the actual nominal prefix recovered by VerbTail. There is one
finite word at pause and no further contact across its left edge.

Genitives drop out in pairs because their spelling hides gender.
Only a nominative can fail agreement. At ebhyo this is the singular
of the longer base. The instrumental, dative and ablative dual remain
independent of agreement in both genders.
-/

namespace Panini.Whole.DeclSpectrum
open Batch Grammar Certified
open B063 (Case Count)
open Paradigm (Gender)
open Sight (Event)
open DrinkGrade (Cue tail)
open DeclParse (Reading)
open DeclClause (Fits Possible read)
open DeclMultiplicity (width hasShift)
open DeclAmbiguity (group)

def keep (p : String) (m : Count) :=
  (DeclParse.read p).filter fun r => decide (Fits r m)

variable {w p : String} {m : Count} {e : Event} {r : Reading}

theorem at_cut (h : VerbTail.read w = some (p,e,m)) :
    (read w).length = (keep p m).length := by
  simp [DeclClause.read,h,keep]

private theorem le_size {α : Type} [DecidableEq α] {xs ys : List α}
    (a : xs.Nodup) (h : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx,d⟩ := List.nodup_cons.mp a
    have k : x ∈ ys := h List.mem_cons_self
    have b : xs ⊆ ys.erase x := by
      intro y j
      have ne : y ≠ x := by rintro rfl; exact hx j
      exact (List.mem_erase_of_ne ne).mpr (h (List.mem_cons_of_mem _ j))
    have t := ih d b
    rw [List.length_erase_of_mem k] at t
    have := List.length_pos_of_mem k
    rw [List.length_cons]
    omega

private theorem same_size {α : Type} [DecidableEq α] {xs ys : List α} (a : xs.Nodup) (b : ys.Nodup)
    (h : ∀ r, r ∈ xs ↔ r ∈ ys) : xs.length = ys.length :=
  Nat.le_antisymm (le_size a (fun r => (h r).mp)) (le_size b (fun r => (h r).mpr))

/-- Number retained in the class of one base, before adding any
analysis across the second cut. -/
def remaining (g : Gender) (c : Case) (n m : Count) : Nat :=
  match n, group g c n with
  | .du,.oblique .gen => 2
  | _,.oblique .gen => 0
  | .sg,.acc | _,.nom _ => width g c n - (if n = m then 0 else 1)
  | _,_ => width g c n

private def slots : List (Gender × Case) :=
  [Gender.masc,.neuter].flatMap fun g =>
    [Case.nom,.acc,.instr,.dat,.abl,.gen,.loc].map (g,·)

private def usable (g : Gender) (c : Case) (n m : Count) :=
  slots.filter fun x => decide (group g c n = group x.1 x.2 n ∧
    x.2 ≠ .gen ∧ (x.2 = .nom → n = m))

private theorem table (g : Gender) (c : Case) (n m : Count) :
    (usable g c n m).length = remaining g c n m := by
  cases g <;> cases c <;> cases n <;> cases m <;> decide +kernel

private def atBase (p b : String) (m : Count) :=
  (keep p m).filter fun t => t.base == b

private theorem mem_atBase (p b : String) (m : Count) (s : Reading) :
    s ∈ atBase p b m ↔ s ∈ keep p m ∧ s.base = b := by
  rw [atBase,List.mem_filter,beq_iff_eq]

private theorem keep_iff (p : String) (m : Count) (s : Reading) :
    s ∈ keep p m ↔ s ∈ DeclParse.read p ∧ Fits s m := by
  rw [keep,List.mem_filter,decide_eq_true_eq]

private def row (r : Reading) (x : Gender × Case) : Reading :=
  ⟨r.base,x.1,x.2,r.num,r.cue⟩

private theorem local_size (h : r ∈ DeclParse.read p) (m : Count) :
    (atBase p r.base m).length = remaining r.gender r.cas r.num m := by
  let rows := (usable r.gender r.cas r.num m).map (row r)
  have d : rows.Nodup := by
    have k : (usable r.gender r.cas r.num m).Nodup := (show slots.Nodup by decide).filter _
    refine List.pairwise_map.mpr (k.imp ?_)
    rintro ⟨g,c⟩ ⟨j,f⟩ ne e
    exact ne (by simpa [row] using e)
  have a : (atBase p r.base m).Nodup := ((DeclParse.nodup _).filter _).filter _
  have size : rows.length = remaining r.gender r.cas r.num m := by
    simp only [rows,List.length_map,table]
  rw [← size]
  apply same_size a d
  intro t
  obtain ⟨v,f⟩ := (DeclParse.exact ..).mp h
  rw [mem_atBase,keep_iff]
  unfold rows
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨k,u⟩,b⟩
    obtain ⟨q,x⟩ := DeclAmbiguity.classify f ((DeclParse.exact ..).mp k).2
    have y : r.num = t.num ∧ group r.gender r.cas r.num = group t.gender t.cas t.num := by
      rcases x with l|l|l
      · exact l.2
      · exact (DeclAmbiguity.longer _ (l.1.trans b).symm).elim
      · exact (DeclAmbiguity.longer _ (l.1.trans b.symm).symm).elim
    refine ⟨(t.gender,t.cas),List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩,?_⟩
    · cases t.gender <;> cases t.cas <;> decide
    · rw [y.1]
      exact ⟨by simpa only [y.1] using y.2,u⟩
    · simp [row,y.1,q,← b]
  · rintro ⟨⟨g,c⟩,k,rfl⟩
    obtain ⟨z,u⟩ := of_decide_eq_true (List.mem_filter.mp k).2
    exact ⟨⟨(DeclParse.exact ..).mpr
      ⟨v,(DeclAmbiguity.alternative_iff f ..).mpr ⟨rfl,.inl ⟨rfl,rfl,z⟩⟩⟩,u⟩,rfl⟩

theorem shifted (a : hasShift p = true) (m : Count) :
    (keep p m).length = if m = .sg then 5 else 4 := by
  obtain ⟨b,q,v,z⟩ := (DeclMultiplicity.hasShift_iff ..).mp a
  have cover := (DeclMultiplicity.shifted v z).1
  obtain ⟨v',ne,f,g⟩ := DeclAmbiguity.collision (c := .dat) v .masc q (.inl rfl)
  have h : Reading.mk b .masc .dat .pl q ∈ DeclParse.read p := by
    apply (DeclParse.exact ..).mpr
    exact ⟨v,by simpa only [f,List.mem_singleton] using z⟩
  have k : Reading.mk (b ++ "ebhy") .masc .nom .sg q ∈ DeclParse.read p := by
    apply (DeclParse.exact ..).mpr
    exact ⟨v',by simpa only [g,List.mem_singleton] using z⟩
  have d : (keep p m).Nodup := (DeclParse.nodup _).filter _
  have disjoint : (atBase p b m ++ atBase p (b ++ "ebhy") m).Nodup := by
    refine List.pairwise_append.mpr ⟨d.filter _,d.filter _,?_⟩
    rintro u i t j rfl
    exact ne (((mem_atBase ..).mp i).2.symm.trans ((mem_atBase ..).mp j).2)
  have each (s : Reading) : s ∈ keep p m ↔ s ∈ atBase p b m ++ atBase p (b ++ "ebhy") m := by
    rw [List.mem_append,mem_atBase,mem_atBase]
    constructor
    · intro i
      have t := (cover s.base).mp ((DeclMultiplicity.mem_bases ..).mpr
        ⟨s,((keep_iff ..).mp i).1,rfl⟩)
      exact t.imp (And.intro i) (And.intro i)
    · exact fun t => t.elim And.left And.left
  have short : (atBase p b m).length = 4 := local_size h m
  have extra : (atBase p (b ++ "ebhy") m).length = remaining .masc .nom .sg m := local_size k m
  rw [same_size d disjoint each,List.length_append,short,extra]
  cases m <;> decide

-- connects: Panini.Whole.DeclMultiplicity | Panini.Whole.DeclClause | size | One nominal analysis suffices to count every retained role and gender after agreement, including a possible second stem.
theorem size (h : VerbTail.read w = some (p,e,m)) (k : r ∈ DeclParse.read p) :
    (read w).length = if hasShift p then (if m = .sg then 5 else 4)
      else remaining r.gender r.cas r.num m := by
  rw [at_cut h]
  split
  · exact shifted ‹_› m
  · rename_i a
    have only := (DeclMultiplicity.single k (Bool.eq_false_iff.mpr a)).1
    rw [← local_size k m]
    symm
    apply List.length_filter_eq_length_iff.mpr
    intro s u
    have i := (DeclMultiplicity.mem_bases p s.base).mpr ⟨s,((keep_iff ..).mp u).1,rfl⟩
    rw [only,List.mem_singleton] at i
    exact beq_iff_eq.mpr i

/-- Pairs of counts before and after the role and agreement tests. -/
def transitions (m : Count) : List (Nat × Nat) :=
  [(0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(3,if m = .sg then 3 else 2),
   (4,2),(5,if m = .sg then 5 else 4),(6,6)]

private theorem unshifted (g : Gender) (c : Case) (n m : Count) :
    ((c = .dat ∨ c = .abl) ∧ n = .pl) ∨
      (width g c n,remaining g c n m) ∈ transitions m := by
  cases g <;> cases c <;> cases n <;> cases m <;> decide

theorem measured (h : VerbTail.read w = some (p,e,m)) :
    ((DeclParse.read p).length,(read w).length) ∈ transitions m := by
  by_cases k : DeclParse.read p = []
  · rw [at_cut h,keep,k]
    exact List.mem_cons_self
  obtain ⟨r,t⟩ := List.exists_mem_of_ne_nil _ k
  rw [(DeclMultiplicity.size t).1,size h t]
  cases a : hasShift p with
  | false =>
    rcases unshifted r.gender r.cas r.num m with ⟨d,n⟩|j
    · obtain ⟨v,f⟩ := (DeclParse.exact ..).mp t
      have eq := (DeclAmbiguity.collision v r.gender r.cue d).2.2.1
      rw [n,eq,List.mem_singleton] at f
      have := (DeclMultiplicity.hasShift_iff _).mpr ⟨_,_,v,f⟩
      rw [a] at this
      contradiction
    · exact j
  | true => simp only [if_true]; cases m <;> decide

theorem limits (h : VerbTail.read w = some (p,e,m)) :
    let x := (DeclParse.read p).length
    let y := (read w).length
    y ≤ 6 ∧ x ≤ y + 2 ∧ (y = 6 ↔ x = 6) ∧ (y = 5 ↔ x = 5 ∧ m = .sg) := by
  have all : ∀ t ∈ transitions m, t.2 ≤ 6 ∧ t.1 ≤ t.2 + 2 ∧
      (t.2 = 6 ↔ t.1 = 6) ∧ (t.2 = 5 ↔ t.1 = 5 ∧ m = .sg) := by
    cases m <;> decide
  exact all _ (measured h)

theorem bound (w : String) : (read w).length ≤ 6 := by
  cases h : VerbTail.read w with
  | none => simp [DeclClause.read,h]
  | some t => exact (limits (p := t.1) (e := t.2.1) (m := t.2.2) h).1

theorem six_iff (w : String) : (read w).length = 6 ↔
    ∃ b q e m, Nominal.BaseOf (b ++ "a") b ∧
      w = b ++ "ābhyāma" ++ tail q ++ Sight.finite e m := by
  constructor
  · intro k
    cases h : VerbTail.read w with
    | none => simp [DeclClause.read,h] at k
    | some t =>
      rcases t with ⟨p,e,m⟩
      obtain ⟨b,q,v,rfl⟩ := (DeclMultiplicity.maximal_iff _).mp ((limits h).2.2.1.mp k)
      exact ⟨b,q,e,m,v,(VerbTail.read_iff ..).mp h⟩
  · rintro ⟨b,q,e,m,v,rfl⟩
    have h := (VerbTail.read_iff _ (b ++ "ābhyāma" ++ tail q) e m).mpr rfl
    exact (limits h).2.2.1.mpr ((DeclMultiplicity.maximal_iff _).mpr ⟨b,q,v,rfl⟩)

theorem five_iff (w : String) : (read w).length = 5 ↔
    ∃ b q e, Nominal.BaseOf (b ++ "a") b ∧
      w = b ++ "ebhyo" ++ tail q ++ Sight.finite e .sg := by
  constructor
  · intro k
    cases h : VerbTail.read w with
    | none => simp [DeclClause.read,h] at k
    | some t =>
      rcases t with ⟨p,e,m⟩
      obtain ⟨a,rfl⟩ := (limits h).2.2.2.mp k
      obtain ⟨b,q,v,rfl⟩ := (DeclMultiplicity.hasShift_iff _).mp
        ((DeclMultiplicity.five_iff _).mp a)
      exact ⟨b,q,e,v,(VerbTail.read_iff ..).mp h⟩
  · rintro ⟨b,q,e,v,rfl⟩
    have h := (VerbTail.read_iff _ (b ++ "ebhyo" ++ tail q) e .sg).mpr rfl
    exact (limits h).2.2.2.mpr ⟨(DeclMultiplicity.shifted v rfl).2.2.2.1,rfl⟩

private theorem loses_two (g : Gender) (c : Case) (n m : Count) :
    width g c n = remaining g c n m + 2 ↔ group g c n = group g .gen n := by
  cases g <;> cases c <;> cases n <;> cases m <;> decide

private theorem genitive_cut (k : r ∈ DeclParse.read p) (gen : r.cas = .gen) :
    hasShift p = false := by
  cases a : hasShift p with
  | false => rfl
  | true =>
    obtain ⟨b,q,v,z⟩ := (DeclMultiplicity.hasShift_iff ..).mp a
    have f := (DeclAmbiguity.collision (c := .dat) v .masc q (.inl rfl)).2.2.1
    have y : p ∈ DeclCode.forms b .masc .dat .pl q := by rw [f,List.mem_singleton]; exact z
    have x := ((DeclParse.exact ..).mp k).2
    rw [gen] at x
    rcases (DeclAmbiguity.classify x y).2 with ⟨_,n,d⟩|u|u
    · rw [n] at d
      simp [group] at d
    · rcases u.2.1 with g|g <;> contradiction
    · have := u.2.2.2.2.1
      contradiction

/-- Losing two readings is equivalent to suppressing the genitive.
With a dual ending both locative readings remain. -/
theorem genitive_iff (h : VerbTail.read w = some (p,e,m)) :
    (DeclParse.read p).length = (read w).length + 2 ↔
      ∃ r ∈ DeclParse.read p, r.cas = .gen := by
  constructor
  · intro d
    obtain ⟨r,k⟩ := List.length_pos_iff_exists_mem.mp
      (show 0 < (DeclParse.read p).length by omega)
    rw [(DeclMultiplicity.size k).1,size h k] at d
    cases a : hasShift p with
    | true => rw [a,if_pos rfl,if_pos rfl] at d; split at d <;> omega
    | false =>
      rw [a,if_neg (by decide),if_neg (by decide)] at d
      have eq := (loses_two ..).mp d
      obtain ⟨v,x⟩ := (DeclParse.exact ..).mp k
      exact ⟨{r with cas := .gen},(DeclParse.exact ..).mpr
        ⟨v,(DeclAmbiguity.alternative_iff x ..).mpr ⟨rfl,.inl ⟨rfl,rfl,eq⟩⟩⟩,rfl⟩
  · rintro ⟨r,k,g⟩
    rw [(DeclMultiplicity.size k).1,size h k,genitive_cut k g,if_neg (by decide),
      if_neg (by decide),loses_two,g]

/-- One prefix per row of the transition table. Changing the finite
event leaves these counts unchanged. -/
def samples (m : Count) : List String :=
  ["etra",if m = .pl then "devotra" else "devāyatra","devānatra","devasyātra",
   if m = .du then "phalānyatra" else "phaleatra","phaletra","phalamatra",
   "phalayoratra","devebhyotra","phalābhyāmatra"]

theorem witnesses (m : Count) :
    (samples m).map (fun p => ((DeclParse.read p).length,(keep p m).length)) = transitions m := by
  cases m <;> decide +kernel

theorem joint_iff (e : Event) (m : Count) (i j : Nat) :
    (∃ w p, VerbTail.read w = some (p,e,m) ∧
      (DeclParse.read p).length = i ∧ (read w).length = j) ↔ (i,j) ∈ transitions m := by
  constructor
  · rintro ⟨w,p,h,rfl,rfl⟩
    exact measured h
  · rw [← witnesses,List.mem_map]
    rintro ⟨p,_,k⟩
    have h := (VerbTail.read_iff _ p e m).mpr rfl
    exact ⟨_,p,h,(Prod.mk.inj k).1,(at_cut h).trans (Prod.mk.inj k).2⟩

def totals : Count → List Nat
  | .sg => [0,1,2,3,5,6]
  | .du | .pl => [0,1,2,4,6]

theorem spectrum (e : Event) (m : Count) (j : Nat) :
    (∃ w p, VerbTail.read w = some (p,e,m) ∧ (read w).length = j) ↔ j ∈ totals m := by
  have y : j ∈ (transitions m).map Prod.snd ↔ j ∈ totals m := by
    cases m <;> simp [transitions,totals] <;> omega
  rw [← y,List.mem_map]
  constructor
  · rintro ⟨w,p,h,rfl⟩
    exact ⟨_,measured h,rfl⟩
  · rintro ⟨⟨i,k⟩,a,rfl⟩
    obtain ⟨w,p,h,_,d⟩ := (joint_iff e m i k).mpr a
    exact ⟨w,p,h,d⟩

/-- Count the possible answer tuples under the independent forward
semantics. Distinct choices of unspoken participants witnessing one
answer are outside this count. -/
def Counted (t : Tense.Calendar) (w : String) (j : Nat) :=
  ∃ xs : List DeclClause.Answer, xs.Nodup ∧ xs.length = j ∧
    ∀ r e m, (r,e,m) ∈ xs ↔ Possible t w r e m

-- connects: Panini.Whole.DeclClause | Panini.Whole.VerbTail | counted_iff | Count each possible tuple once even when several scenes witness it, with no readings at a nonpresent time.
theorem counted_iff (t : Tense.Calendar) (w : String) (j : Nat) :
    Counted t w j ↔ (Tense.Present t ∧ (read w).length = j) ∨
      (¬Tense.Present t ∧ j = 0) := by
  constructor
  · rintro ⟨xs,d,rfl,a⟩
    by_cases h : Tense.Present t
    · refine .inl ⟨h,same_size (DeclClause.distinct w) d ?_⟩
      rintro ⟨r,e,m⟩
      rw [a,DeclClause.inverse,and_iff_right h]
    · refine .inr ⟨h,List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr ?_)⟩
      rintro ⟨r,e,m⟩ k
      exact h ((DeclClause.inverse ..).mp ((a r e m).mp k)).1
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
    · exact ⟨read w,DeclClause.distinct w,rfl,fun r e m => by simp [DeclClause.inverse,h]⟩
    · exact ⟨[],List.nodup_nil,rfl,fun r e m => by simp [DeclClause.inverse,h]⟩

-- connects: Panini.Whole.DeclClause | Panini.Whole.DeclMultiplicity | possible_spectrum | For each event and present agreement count, exactly these multiplicities of licensed answer tuples are attainable.
theorem possible_spectrum (t : Tense.Calendar) (h : Tense.Present t)
    (e : Event) (m : Count) (j : Nat) :
    (∃ w p, VerbTail.read w = some (p,e,m) ∧ Counted t w j) ↔ j ∈ totals m := by
  simpa only [counted_iff,h,true_and,not_true_eq_false,false_and,or_false] using
    (spectrum e m j)

end Panini.Whole.DeclSpectrum
