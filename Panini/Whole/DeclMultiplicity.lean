import Panini.Whole.DeclAmbiguity
import Panini.Whole.DeclParse

/-!
# How many short-a readings can survive before one adverb?

Count the distinct written analyses of DeclParse, allowing both genders,
all seven cases, all three numbers and both adverbs. A base is the
spelling before the thematic a. Grouping uses that spelling alone.
No lexical, accent or phoneme segmentation constraints are imposed.

Within one base, the classes of DeclAmbiguity determine the count.
Across bases, the only possible second cut moves ebhy. We check the
shorter base for validity separately, since an apparent ebhyo may
leave no stem at all. The two cuts contribute four readings and one
reading respectively. The maximum instead occurs at a single cut.
-/

namespace Panini.Whole.DeclMultiplicity
open Batch Grammar
open B063 (Case Count)
open Paradigm (Gender Cell)
open DrinkGrade (Cue tail)
open DeclParse (Reading read)
open DeclAmbiguity (group)

def bases (w : String) := Unknown.unique ((read w).map Reading.base)
def byBase (w b : String) := (read w).filter (fun r => r.base == b)

theorem mem_bases (w b : String) : b ∈ bases w ↔ ∃ r ∈ read w, r.base = b := by
  rw [bases,Unknown.mem_unique,List.mem_map]

theorem mem_byBase (w b : String) (r : Reading) :
    r ∈ byBase w b ↔ r ∈ read w ∧ r.base = b := by
  rw [byBase,List.mem_filter,beq_iff_eq]

private theorem occurrences {α : Type} [DecidableEq α] {l : List α}
    (d : l.Nodup) (x : α) : l.count x = if x ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp d
    by_cases h : x = y
    · subst y
      simp [ih q,p]
    · simp [List.count_cons,h,Ne.symm h,ih q]

private theorem same_size {α : Type} [DecidableEq α] {xs ys : List α}
    (a : xs.Nodup) (b : ys.Nodup) (h : ∀ r, r ∈ xs ↔ r ∈ ys) : xs.length = ys.length := by
  have e : xs.Perm ys := by
    rw [List.perm_iff_count]
    intro x
    simp only [occurrences a,occurrences b,h]
  exact e.length_eq

/-- The local multiplicity includes all genders compatible with the
same case ending, plus any other cases in the same class. -/
def width (g : Gender) (c : Case) (n : Count) : Nat :=
  match n, group g c n with
  | .sg,.nom _ => 1
  | .sg,.acc => 3
  | .du,.oblique .instr => 6
  | .du,.oblique .gen => 4
  | .pl,.oblique .dat => 4
  | .pl,.nom .masc | .pl,.acc => 1
  | _,_ => 2

private def cells (g : Gender) (c : Case) (n : Count) :=
  DeclParse.slots.filter fun s =>
    decide (n = s.2.2 ∧ group g c n = group s.1 s.2.1 s.2.2)

private theorem cells_size (g : Gender) (c : Case) (n : Count) :
    (cells g c n).length = width g c n := by
  cases g <;> cases c <;> cases n <;> decide +kernel

private def put (r : Reading) (x : Gender × Cell) : Reading :=
  ⟨r.base,x.1,x.2.1,x.2.2,r.cue⟩

private theorem local_distinct (r : Reading) :
    ((cells r.gender r.cas r.num).map (put r)).Nodup := by
  have h : (cells r.gender r.cas r.num).Nodup :=
    (show DeclParse.slots.Nodup by decide).filter _
  refine List.pairwise_map.mpr (h.imp ?_)
  rintro ⟨g,c,n⟩ ⟨j,d,m⟩ p e
  exact p (by simpa [put] using e)

variable {w b : String} {r : Reading}

private theorem local_iff (h : r ∈ read w) (t : Reading) :
    t ∈ byBase w r.base ↔ t ∈ (cells r.gender r.cas r.num).map (put r) := by
  rcases r with ⟨b,g,c,n,q⟩
  rcases t with ⟨d,j,f,m,u⟩
  obtain ⟨v,p⟩ := (DeclParse.exact ..).mp h
  have all : (j,f,m) ∈ DeclParse.slots := by cases j <;> cases f <;> cases m <;> decide
  rw [mem_byBase,List.mem_map]
  constructor
  · rintro ⟨k,hb⟩
    change d = b at hb
    subst d
    have x := ((DeclParse.exact ..).mp k).2
    obtain ⟨e,a⟩ := DeclAmbiguity.classify p x
    refine ⟨(j,f,m),List.mem_filter.mpr ⟨all,decide_eq_true ?_⟩,?_⟩
    · rcases a with y|y|y
      · exact y.2
      · exact (DeclAmbiguity.longer _ y.1.symm).elim
      · exact (DeclAmbiguity.longer _ y.1.symm).elim
    · change q = u at e
      subst u
      rfl
  · rintro ⟨⟨j',f',m'⟩,k,e⟩
    have y := of_decide_eq_true (List.mem_filter.mp k).2
    cases e
    exact ⟨(DeclParse.exact ..).mpr
      ⟨v,(DeclAmbiguity.alternative_iff p ..).mpr ⟨rfl,.inl ⟨rfl,y⟩⟩⟩,rfl⟩

-- connects: Panini.Whole.DeclAmbiguity | Panini.Whole.DeclParse | local_size | Any one accepted cell fixes the number of readings at its own base.
theorem local_size (h : r ∈ read w) :
    (byBase w r.base).length = width r.gender r.cas r.num := by
  have d : (byBase w r.base).Nodup := (DeclParse.nodup w).filter _
  rw [same_size d (local_distinct r) (local_iff h),
    List.length_map,cells_size]

/-- Test the longer ending and validate the remaining shorter base
without building the list of readings. -/
def hasShift (w : String) :=
  [Cue.place,.time].any fun q =>
    (VowelWritten.strip w ("ebhyo" ++ tail q)).toList.any fun b =>
      Integration.Retroflex.base? (b ++ "a") == some b

theorem hasShift_iff (w : String) : hasShift w = true ↔
    ∃ b q, Nominal.BaseOf (b ++ "a") b ∧ w = b ++ "ebhyo" ++ tail q := by
  have all (q : Cue) : q ∈ [Cue.place,.time] := by cases q <;> decide
  simp only [hasShift,List.any_eq_true,all,true_and,Option.mem_toList,Option.mem_def,
    VowelWritten.strip_iff,beq_iff_eq,Nominal.parse_iff,String.append_assoc]
  constructor
  · rintro ⟨q,b,e,v⟩
    exact ⟨b,q,v,e.symm⟩
  · rintro ⟨b,q,v,e⟩
    exact ⟨q,b,e.symm,v⟩

private theorem divide {x y : String} (ne : x ≠ y)
    (h : ∀ a, a ∈ bases w ↔ a = x ∨ a = y) :
    (read w).length = (byBase w x).length + (byBase w y).length ∧
    (bases w).length = 2 := by
  have d : (byBase w x ++ byBase w y).Nodup := by
    refine List.pairwise_append.mpr
      ⟨(DeclParse.nodup w).filter _,(DeclParse.nodup w).filter _,?_⟩
    rintro u a v b rfl
    exact ne (((mem_byBase ..).mp a).2.symm.trans ((mem_byBase ..).mp b).2)
  constructor
  · rw [← List.length_append]
    apply same_size (DeclParse.nodup w) d
    intro s
    rw [List.mem_append,mem_byBase,mem_byBase]
    constructor
    · intro m
      have e := (h _).mp ((mem_bases ..).mpr ⟨s,m,rfl⟩)
      exact e.imp (And.intro m) (And.intro m)
    · exact fun k => k.elim And.left And.left
  · have z : (bases w).Nodup := Unknown.nodup _
    exact same_size z (show [x,y].Nodup by simp [ne]) (by intro a; simp [h])

theorem shifted {q : Cue} (v : Nominal.BaseOf (b ++ "a") b)
    (e : w = b ++ "ebhyo" ++ tail q) :
    (∀ a, a ∈ bases w ↔ a = b ∨ a = b ++ "ebhy") ∧
    (byBase w b).length = 4 ∧ (byBase w (b ++ "ebhy")).length = 1 ∧
    (read w).length = 5 ∧ (bases w).length = 2 := by
  obtain ⟨v',ne,f,g⟩ := DeclAmbiguity.collision (c := .dat) v .masc q (.inl rfl)
  have x : w ∈ DeclCode.forms b .masc .dat .pl q := by rw [f,List.mem_singleton]; exact e
  have y : w ∈ DeclCode.forms (b ++ "ebhy") .masc .nom .sg q := by
    rw [g,List.mem_singleton]; exact e
  have k : Reading.mk b .masc .dat .pl q ∈ read w := (DeclParse.exact ..).mpr ⟨v,x⟩
  have l : Reading.mk (b ++ "ebhy") .masc .nom .sg q ∈ read w :=
    (DeclParse.exact ..).mpr ⟨v',y⟩
  have h (a : String) : a ∈ bases w ↔ a = b ∨ a = b ++ "ebhy" := by
    rw [mem_bases]
    constructor
    · rintro ⟨t,m,rfl⟩
      rcases (DeclAmbiguity.classify x ((DeclParse.exact ..).mp m).2).2 with p|p|p
      · exact .inl p.1.symm
      · exact .inr p.1.symm
      · exact ((by decide : Count.pl ≠ .sg) p.2.2.2.2.2).elim
    · rintro (rfl|rfl)
      · exact ⟨_,k,rfl⟩
      · exact ⟨_,l,rfl⟩
  have j : (byBase w b).length = 4 := local_size k
  have i : (byBase w (b ++ "ebhy")).length = 1 := local_size l
  obtain ⟨u,p⟩ := divide ne h
  exact ⟨h,j,i,by rw [u,j,i],p⟩

theorem single (h : r ∈ read w) (a : hasShift w = false) :
    bases w = [r.base] ∧ (read w).length = width r.gender r.cas r.num := by
  have only (s : Reading) (m : s ∈ read w) : s.base = r.base := by
    by_cases ne : s.base = r.base
    · exact ne
    obtain ⟨u,x⟩ := (DeclParse.exact ..).mp m
    obtain ⟨v,y⟩ := (DeclParse.exact ..).mp h
    have impossible : hasShift w = true := by
      rcases (DeclAmbiguity.different (.inl ne)).mp ⟨x,y⟩ with ⟨_,⟨_,e⟩|⟨_,e⟩⟩
      · exact (hasShift_iff _).mpr ⟨_,_,u,e⟩
      · exact (hasShift_iff _).mpr ⟨_,_,v,e⟩
    rw [a] at impossible
    contradiction
  constructor
  · have z : (bases w).Nodup := Unknown.nodup _
    have d (s : String) : s ∈ bases w ↔ s ∈ [r.base] := by
      rw [mem_bases,List.mem_singleton]
      constructor
      · rintro ⟨t,m,rfl⟩
        exact only _ m
      · rintro rfl
        exact ⟨_,h,rfl⟩
    obtain ⟨t,e⟩ := List.length_eq_one_iff.mp (same_size z (by simp) d)
    have k := (d r.base).mpr List.mem_cons_self
    rw [e,List.mem_singleton] at k
    exact k.symm ▸ e
  · rw [← local_size h]
    exact (List.length_filter_eq_length_iff.mpr (fun s m => beq_iff_eq.mpr (only s m))).symm

-- connects: Panini.Whole.DeclParse | Panini.Whole.DeclAmbiguity | size | A successful reading and the independent check for a second cut determine the total number of readings and distinct bases.
theorem size (h : r ∈ read w) :
    (read w).length = (if hasShift w then 5 else width r.gender r.cas r.num) ∧
    (bases w).length = (if hasShift w then 2 else 1) := by
  cases a : hasShift w with
  | false =>
    obtain ⟨k,t⟩ := single h a
    exact ⟨t,by rw [k]; rfl⟩
  | true =>
    obtain ⟨_,_,v,e⟩ := (hasShift_iff w).mp a
    exact (shifted v e).2.2.2

theorem width_range (g : Gender) (c : Case) (n : Count) :
    width g c n ≤ 6 ∧ width g c n ≠ 5 ∧
    (width g c n = 6 ↔ n = .du ∧ (c = .instr ∨ c = .dat ∨ c = .abl)) := by
  cases g <;> cases c <;> cases n <;> decide

theorem bound (w : String) : (read w).length ≤ 6 := by
  by_cases k : read w = []
  · simp [k]
  obtain ⟨r,h⟩ := List.exists_mem_of_ne_nil _ k
  rw [(size h).1]
  split
  · decide
  · exact (width_range ..).1

theorem five_iff (w : String) : (read w).length = 5 ↔ hasShift w = true := by
  constructor
  · intro e
    obtain ⟨r,h⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (read w).length by omega)
    rw [(size h).1] at e
    split at e
    · assumption
    · exact ((width_range ..).2.1 e).elim
  · intro h
    obtain ⟨_,_,v,e⟩ := (hasShift_iff w).mp h
    exact (shifted v e).2.2.2.1

/-- The six readings are exactly the instrumental, dative and ablative
dual of one base in both genders. -/
theorem maximal_iff (w : String) : (read w).length = 6 ↔
    ∃ b q, Nominal.BaseOf (b ++ "a") b ∧ w = b ++ "ābhyāma" ++ tail q := by
  constructor
  · intro e
    obtain ⟨r,h⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (read w).length by omega)
    have eq := (size h).1
    rw [e] at eq
    split at eq
    · contradiction
    obtain ⟨n,c⟩ := (width_range ..).2.2.mp eq.symm
    obtain ⟨v,f⟩ := (DeclParse.exact ..).mp h
    refine ⟨r.base,r.cue,v,?_⟩
    rcases c with k|k|k <;> rw [n,k] at f <;> exact List.mem_singleton.mp f
  · rintro ⟨b,q,v,e⟩
    have h : Reading.mk b .masc .instr .du q ∈ read w :=
      (DeclParse.exact ..).mpr ⟨v,List.mem_singleton.mpr e⟩
    have k : (byBase w b).length = 6 := local_size h
    exact Nat.le_antisymm (bound w) (k ▸ (show (byBase w b).length ≤ (read w).length from
      List.length_filter_le ..))

/-- Count each distinct written base once. The only successful input
size with two such groups is five. -/
theorem base_count (w : String) :
    (bases w).length = if (read w).length = 0 then 0 else if (read w).length = 5 then 2 else 1 := by
  by_cases k : read w = []
  · simp [bases,k,Unknown.unique]
  obtain ⟨_,h⟩ := List.exists_mem_of_ne_nil _ k
  simp only [if_neg (mt List.length_eq_zero_iff.mp k),five_iff]
  exact (size h).2

theorem base_bound (w : String) : (bases w).length ≤ 2 := by
  rw [base_count]
  split <;> first | decide | split <;> decide

theorem two_iff (w : String) : (bases w).length = 2 ↔ (read w).length = 5 := by
  rw [base_count]
  split <;> first | omega | split <;> omega

/-- Include rejection at zero. The five-reading witness allows the
synthetic stem devebhya in addition to deva. -/
def exampleWord : Nat → String
  | 1 => "devotra"
  | 2 => "phaletra"
  | 3 => "phalamatra"
  | 4 => "phalayoratra"
  | 5 => "devebhyotra"
  | 6 => "phalābhyāmatra"
  | _ => "etra"

theorem attained (n : Nat) (h : n ≤ 6) : (read (exampleWord n)).length = n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +kernel
  | _ + 7 => omega

/-- The longer ending of ebhyotra would leave the empty base.
Adding dev before it licenses both cuts with either adverb. -/
theorem cut_controls :
    read "ebhyotra" = [⟨"ebhy",.masc,.nom,.sg,.place⟩] ∧
    hasShift "ebhyotra" = false ∧ hasShift "devebhyotra" = true ∧
    hasShift "devebhyodhunā" = true := by
  decide +kernel

theorem spectrum (n k : Nat) :
    (∃ w, (read w).length = n ∧ (bases w).length = k) ↔
      n ≤ 6 ∧ k = (if n = 0 then 0 else if n = 5 then 2 else 1) := by
  constructor
  · rintro ⟨w,rfl,rfl⟩
    exact ⟨bound w,base_count w⟩
  · rintro ⟨h,rfl⟩
    exact ⟨exampleWord n,attained n h,by rw [base_count,attained n h]⟩

/-- Restricting to one base leaves six attainable but excludes five.
Zero allows a base that has no reading. -/
theorem group_spectrum (n : Nat) :
    (∃ w b, (byBase w b).length = n) ↔ n ≤ 6 ∧ n ≠ 5 := by
  constructor
  · rintro ⟨w,b,rfl⟩
    by_cases h : byBase w b = []
    · simp [h]
    obtain ⟨r,k⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨p,rfl⟩ := (mem_byBase ..).mp k
    rw [local_size p]
    exact ⟨(width_range ..).1,(width_range ..).2.1⟩
  · rintro ⟨h,k⟩
    have e := attained n h
    by_cases z : n = 0
    · subst n
      exact ⟨exampleWord 0,"dev",by rw [byBase,List.length_eq_zero_iff.mp e]; rfl⟩
    obtain ⟨r,p⟩ := List.length_pos_iff_exists_mem.mp
      (show 0 < (read (exampleWord n)).length by omega)
    have a : hasShift (exampleWord n) = false := by
      cases q : hasShift (exampleWord n) with
      | false => rfl
      | true => exact (k (e.symm.trans ((five_iff _).mpr q))).elim
    exact ⟨_,_,(local_size p).trans ((single p a).2.symm.trans e)⟩

end Panini.Whole.DeclMultiplicity
