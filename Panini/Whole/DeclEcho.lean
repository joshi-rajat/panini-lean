import Panini.Whole.DeclListen

/-!
# Exact ambiguity in a string of e's

Stress-test the unsegmented reader with t followed by a nonempty run
of e and the printed remainder of an adverb and verb. These artificial
bases test the alphabets in DeclLine, without lexical claims.

Only a singular locative in DeclCode.core can end in e. Both genders
work and the verbal number is immaterial. At each internal e there are
two choices to close a span and one to keep it open. Count the actual
list of readings from DeclListen, whose chart preserves every cut.
-/
namespace Panini.Whole.DeclEcho

open Batch Grammar
open B063 (Case Count)
open Paradigm (Gender)
open DeclChunk (Tag)
open DrinkGrade (Cue)
open Sight (Event)

private theorem endings (live : Bool) (g : Gender) (d : Case) (n : Count) :
    ∀ s ∈ DeclCode.core live g d n, 0 < s.data.length ∧
      (['e'] <:+ s.data → s = "e" ∧ d = .loc ∧ n = .sg) := by
  cases live <;> cases g <;> cases d <;> cases n <;> decide +kernel

/-- For every base, the last character e rules out all other cells. -/
theorem locative {m : Count} {first : Bool} {b : String} {z : Tag}
    (h : z ∈ DeclChunk.read m first (b ++ "e")) :
    z.body = b ∧ z.role = .locus ∧ z.num = .sg := by
  obtain ⟨s,⟨⟨_,_,n,k,r⟩,_⟩,e⟩ := (DeclChunk.exact _ _ _ _ 0).mp h
  obtain rfl : n = z.num := Construction.number_unique k (DeclChunk.number _)
  have a := congrArg String.data e
  simp only [String.data_append] at a
  obtain ⟨p,c⟩ := endings _ _ _ _ _ r
  have h₁ : ['e'] <:+ b.data ++ "e".data := ⟨_,rfl⟩
  have h₂ : s.data <:+ b.data ++ "e".data := ⟨_,a.symm⟩
  obtain ⟨rfl,d,j⟩ := c (List.suffix_of_suffix_length_le h₁ h₂ p)
  exact ⟨String.ext (List.append_cancel_right a.symm),DeclParty.row_injective d,j⟩

theorem two {xs : List Tag} {a b : Tag} (d : xs.Nodup) (ne : a ≠ b)
    (h : ∀ z, z ∈ xs ↔ z = a ∨ z = b) : xs.length = 2 := by
  have p := (h a).mpr (.inl rfl)
  have q : b ∈ xs.erase a := d.mem_erase_iff.mpr ⟨Ne.symm ne,(h b).mpr (.inr rfl)⟩
  have nil : (xs.erase a).erase b = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨k,r⟩ := (d.erase a).mem_erase_iff.mp hz
    obtain ⟨l,v⟩ := d.mem_erase_iff.mp r
    exact ((h z).mp v).elim l k
  have l := List.length_erase_of_mem q
  rw [nil,List.length_nil,List.length_erase_of_mem p] at l
  have j := List.length_pos_of_mem q
  rw [List.length_erase_of_mem p] at j
  omega

private def body (first : Bool) (k : Nat) :=
  String.mk ((if first then ['t'] else []) ++ List.replicate k 'e')

theorem base_ok (c : Char) (hc : c ∈ Integration.Retroflex.alphabet) (k : Nat) :
    let b := String.mk (c :: List.replicate k 'e')
    Nominal.BaseOf (b ++ "a") b := by
  refine ⟨String.data_append ..,List.cons_ne_nil _ _,?_⟩
  intro x h
  rcases List.mem_cons.mp h with rfl|h
  · exact hc
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    decide

private theorem both (m : Count) (first : Bool) (k : Nat) (g : Gender) :
    ⟨body first k,g,.locus,.sg⟩ ∈ DeclChunk.read m first (body first k ++ "e") := by
  apply (DeclChunk.exact _ _ _ _ 0).mpr
  refine ⟨"e",⟨⟨(DeclChunk.coherent ..).mpr (by simp),?_,.sg,DeclChunk.number .sg,?_⟩,?_⟩,rfl⟩
  · cases first
    · exact base_ok 'a' (by decide) k
    · exact base_ok 't' (by decide) k
  · exact List.mem_cons_self
  · rintro rfl
    apply List.all_eq_true.mpr
    intro x h
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    decide

private theorem pair (m : Count) (first : Bool) (k : Nat) :
    (DeclChunk.read m first (body first k ++ "e")).length = 2 := by
  apply two (DeclChunk.nodup ..)
    (a := ⟨body first k,.masc,.locus,.sg⟩)
    (b := ⟨body first k,.neuter,.locus,.sg⟩) (by simp)
  rintro ⟨b,g,r,n⟩
  constructor
  · intro h
    obtain ⟨hb,hr,hn⟩ := locative h
    simp only at hb hr hn
    subst_vars
    cases g <;> simp
  · rintro (h|h) <;> rw [h] <;> exact both ..

private def lead (first : Bool) : Char := if first then 't' else 'e'

private theorem more (m : Count) (first : Bool) (n : Nat) :
    (DeclChunk.read m first (String.mk (lead first :: 'e' :: List.replicate n 'e'))).length =
      2 := by
  have e (k : Nat) : 'e' :: List.replicate k 'e' = List.replicate k 'e' ++ ['e'] :=
    List.replicate_succ.symm.trans List.replicate_succ'
  cases first
  · rw [show lead false = 'e' by rfl,← List.replicate_succ,e]
    exact pair m false (n+1)
  · rw [e]
    exact pair m true n

private theorem combinations (zs : List Tag) (rest : List (List Tag)) :
    (zs.flatMap fun z => rest.map (z :: ·)).length = zs.length * rest.length := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

/-- Contribution of the cut after c and the next i characters. -/
def cut (m : Count) (first : Bool) (c : Char) (cs : List Char) (i : Nat) :=
  (DeclChunk.read m first (String.mk (c :: cs.take i))).length *
    (((DeclChart.chart (DeclChunk.read m) cs)[i]?).getD []).length

theorem sum (m : Count) (first : Bool) (c : Char) (cs : List Char) :
    (DeclChart.read (DeclChunk.read m) first (c :: cs)).length =
      ((List.range (cs.length + 1)).map (cut m first c cs)).sum := by
  rw [DeclChart.read,DeclChart.step,List.length_flatMap]
  simp only [combinations]
  rfl

private def paths (m : Count) (n : Nat) :=
  (DeclChart.read (DeclChunk.read m) false (List.replicate n 'e')).length

/-- A one-character t has no readings. A one-character medial e
has two, since its missing initial a is restored. Every longer
first span admits both genders exactly as if the lead were absent. -/
private theorem peel (m : Count) (first : Bool) (n : Nat) :
    (DeclChart.read (DeclChunk.read m) first
      (lead first :: 'e' :: List.replicate n 'e')).length =
      (if first then 1 else 3) * paths m (n+1) := by
  let cs := List.replicate n 'e'
  have one : (DeclChunk.read m first (String.mk [lead first])).length =
      (if first then 0 else 2) := by
    cases first <;> cases m <;> decide +kernel
  have zero : cut m first (lead first) ('e' :: cs) 0 =
      (if first then 0 else 2) * paths m (n+1) := by
    unfold cut
    rw [List.take_zero,one,DeclChart.entry _ _ _ (Nat.zero_le _)]
    simp only [Option.getD_some,List.drop_zero,paths,List.replicate_succ,cs]
  have next (i : Nat) : cut m first (lead first) ('e' :: cs) (i+1) =
      cut m false 'e' cs i := by
    unfold cut
    rw [List.take_succ_cons]
    have two' : (DeclChunk.read m false (String.mk ('e' :: cs.take i))).length = 2 := by
      rw [show cs = List.replicate n 'e' by rfl,List.take_replicate,
        ← List.replicate_succ,List.replicate_succ']
      exact pair m false _
    rw [two',show cs = List.replicate n 'e' by rfl,List.take_replicate,more]
    rfl
  change (DeclChart.read _ _ (_ :: 'e' :: cs)).length = _
  rw [sum,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons,zero]
  simp only [Function.comp_def,next,← sum]
  have a : (DeclChart.read (DeclChunk.read m) false ('e' :: cs)).length =
      paths m (n+1) := by rw [paths,List.replicate_succ]
  rw [a]
  cases first <;> simp <;> omega

private theorem suffixes (m : Count) (n : Nat) : paths m (n+1) = 2 * 3^n := by
  induction n with
  | zero => cases m <;> decide +kernel
  | succ n ih =>
    have e : paths m (n+1+1) = 3 * paths m (n+1) := by
      unfold paths
      rw [List.replicate_succ,List.replicate_succ]
      exact peel m false n
    rw [e,ih,Nat.pow_succ,← Nat.mul_assoc 2,Nat.mul_comm 3]

def echo (n : Nat) := String.mk ('t' :: List.replicate (n+1) 'e')

theorem blocks (m : Count) (n : Nat) :
    (DeclListen.blocks m true (echo n)).length = 2 * 3^n := by
  change (DeclChart.read (DeclChunk.read m) true (lead true :: List.replicate (n+1) 'e')).length = _
  rw [List.replicate_succ,peel,suffixes]
  simp

def printed (n : Nat) (q : Cue) (e : Event) (m : Count) :=
  echo n ++ DrinkGrade.tail q ++ Sight.finite e m

theorem length (n : Nat) (q : Cue) (e : Event) (m : Count) :
    (printed n q e m).data.length =
      n + 2 + (DrinkGrade.tail q).data.length + (Sight.finite e m).data.length := by
  simp only [printed,echo,String.data_append,List.length_append,List.length_cons,
    List.length_replicate]

/-- Exact number of distinct analyses for either adverb and any
of the finite predicates and numbers recognized at the right edge. -/
-- connects: Panini.Whole.DeclListen | Panini.Whole.DeclChunk | ambiguity | Repeated e gives exactly twice a power of three distinct recovered argument lists with any recognized adverb and finite word.
theorem ambiguity (n : Nat) (q : Cue) (e : Event) (m : Count) :
    (DeclListen.read (printed n q e m)).Nodup ∧
    (DeclListen.read (printed n q e m)).length = 2 * 3^n := by
  have h : DeclListen.header (printed n q e m) = some (echo n,q,e,m) :=
    (DeclListen.header_iff ..).mpr ((VerbTail.read_iff ..).mpr rfl)
  have ne : echo n ≠ "" := fun eq => List.cons_ne_nil _ _ (congrArg String.data eq)
  refine ⟨DeclListen.distinct _,?_⟩
  rw [DeclListen.read,h,Option.toList_some,List.flatMap_singleton,if_neg ne,
    List.length_map,blocks]

theorem example_family (n : Nat) :
    (DeclListen.read ("t" ++ String.mk (List.replicate (n+1) 'e') ++ "trapaśyati")).length =
      2 * 3^n := by
  rw [show "trapaśyati" = DrinkGrade.tail .place ++ Sight.finite .see .sg by rfl,
    ← String.append_assoc]
  exact (ambiguity n .place .see .sg).2

example :
    (DeclListen.read "tetrapaśyati").length = 2 ∧
    (DeclListen.read "teetrapaśyati").length = 6 ∧
    (DeclListen.read "teeetrapaśyati").length = 18 ∧
    DeclListen.read "ttrapaśyati" = [] := by decide +kernel

end Panini.Whole.DeclEcho
