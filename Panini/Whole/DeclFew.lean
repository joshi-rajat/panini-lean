import Panini.Whole.DeclGrid

/-!
# One agent and one object without sources or recipients

Use the fixed cuts and masculine alternatives of DeclGrid. Of the
three shared masculine contact spellings in DeclRoles, ābhyāma keeps
only the instrument and ebhyo loses both options. Only āva under dual
verbal agreement can still support a choice. With the core requirement
of DeclLexicon, exactly two such positions can exchange their roles.

The row bound concerns any proposed grid. To identify actual dual
nominal occurrences we separately require a licensed segmentation.
Omission of the two roles is an input restriction on interpretations.
-/
namespace Panini.Whole.DeclFew
open Batch Certified
open B063 (Count)
open CaseAssignment (Role)
open DeclChunk (Tag)
open DeclSpans (Line)
open DeclGrid (grid)
open DeclCore (Choices Takes Regular offers weight selected)

private def keep (z : Tag) := z.role != .source && z.role != .recipient

def reduced (m : Count) (xs : Line) : Choices :=
  (grid m xs).map fun row => row.filter keep

private theorem filter_iff (cs : Choices) (zs : List Tag) :
    Takes (cs.map fun row => row.filter keep) zs ↔
      Takes cs zs ∧ ∀ z ∈ zs, z.role ≠ .source ∧ z.role ≠ .recipient := by
  induction cs generalizing zs with
  | nil => cases zs <;> simp [Takes]
  | cons r rs ih =>
    cases zs with
    | nil => simp [Takes]
    | cons z zs =>
      simp only [List.map_cons,Takes,List.mem_filter,keep,Bool.and_eq_true,bne_iff_ne,
        ih,List.forall_mem_cons]
      exact ⟨fun ⟨⟨h,g⟩,k,l⟩ => ⟨⟨h,k⟩,g,l⟩,fun ⟨⟨h,k⟩,g,l⟩ => ⟨⟨h,g⟩,k,l⟩⟩

theorem takes_iff (m : Count) (xs : Line) (zs : List Tag) :
    Takes (reduced m xs) zs ↔ Takes (grid m xs) zs ∧
      ∀ z ∈ zs, z.role ≠ .source ∧ z.role ≠ .recipient :=
  filter_iff _ _

variable {m : Count} {xs : Line} {zs : List Tag}

theorem restrict (h : Takes (grid m xs) zs)
    (g : ∀ z ∈ zs, z.role ≠ .source ∧ z.role ≠ .recipient) :
    Takes (reduced m xs) zs := (takes_iff ..).mpr ⟨h,g⟩

theorem selected_iff (m : Count) (xs : Line) (zs : List Tag) :
    zs ∈ selected (reduced m xs) ↔ zs ∈ selected (grid m xs) ∧
      ∀ z ∈ zs, z.role ≠ .source ∧ z.role ≠ .recipient := by
  rw [DeclCore.selected_iff,DeclCore.selected_iff,takes_iff]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem distinct (m : Count) (xs : Line) : (selected (reduced m xs)).Nodup := by
  apply DeclCore.distinct
  intro r h
  obtain ⟨s,k,rfl⟩ := List.mem_map.mp h
  exact (DeclGrid.distinct m xs s k).filter _

private def row (m : Count) (z : Tag) (s : String) :=
  (DeclRoles.choices m z s).filter keep

private theorem shape (m : Count) (z : Tag) (s : String) :
    let r := row m z s
    Regular r ∧ (offers r = (false,false) → r.length ≤ 1) ∧
      (offers r = (true,true) ↔ s = "āva" ∧ m = .du) := by
  simp only [row,DeclRoles.choices,DeclRoles.roles]
  split
  · rename_i h
    subst s
    simp [keep,Regular,offers]
  split
  · rename_i h
    subst s
    simp [keep,Regular,offers]
  split
  · rename_i h
    simp [keep,Regular,offers,h]
  · rename_i h
    cases k : z.role <;> simp [keep,Regular,offers,k,h]

theorem regular (m : Count) (xs : Line) : ∀ r ∈ reduced m xs, Regular r := by
  intro r h
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp h
  obtain ⟨⟨z,s⟩,_,rfl⟩ := List.mem_map.mp k
  exact (shape m z s).1

private theorem cons (m : Count) (xs : Line) (z : Tag) (s : String) :
    reduced m ((z,s) :: xs) = row m z s :: reduced m xs := rfl

theorem weight_le (m : Count) (xs : Line) : weight (reduced m xs) ≤ 1 := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨z,s⟩ := x
    rw [cons,(DeclCore.add_row ..).2.2.2]
    split
    · rename_i e
      exact Nat.mul_le_mul ((shape m z s).2.1 e) ih
    · simpa using ih

theorem duals (m : Count) (xs : Line) :
    DeclCore.duals (reduced m xs) = if m = .du then (xs.map Prod.snd).count "āva" else 0 := by
  induction xs with
  | nil => simp [reduced,grid,DeclCore.duals]
  | cons x xs ih =>
    obtain ⟨z,s⟩ := x
    rw [cons,(DeclCore.add_row ..).2.2.1,ih,List.map_cons,List.count_cons]
    simp only [(shape m z s).2.2,beq_iff_eq]
    by_cases h : m = .du <;> simp [h]

theorem bound (m : Count) (xs : Line) :
    (selected (reduced m xs)).length ≤ if m = .du then 2 else 1 := by
  have k := weight_le m xs
  rw [DeclCore.exact _ (regular m xs),DeclCore.count,duals]
  split <;> repeat' first | omega | split

/-- The weight test excludes an empty row. Any other positions
outside the two flexible rows must avoid the distinguished roles. -/
theorem two_iff (m : Count) (xs : Line) :
    (selected (reduced m xs)).length = 2 ↔
      m = .du ∧ (xs.map Prod.snd).count "āva" = 2 ∧
      DeclCore.agents (reduced m xs) = 0 ∧ DeclCore.objects (reduced m xs) = 0 ∧
      weight (reduced m xs) = 1 := by
  by_cases h : m = .du
  · subst m
    have k := weight_le .du xs
    rw [DeclCore.exact _ (regular .du xs),DeclCore.count,duals]
    simp only [if_true,true_and]
    split <;> repeat' first | omega | split
  · have k := bound m xs
    rw [if_neg h] at k
    simp only [h,false_and,iff_false]
    omega

def direct (z : Tag) := z.num == .du && (z.role == .agent || z.role == .object)

private theorem cell (live : Bool) (r : Role) (n : Count) :
    ∀ s ∈ DeclCode.core live .masc (DeclParty.row r) n,
      (s == "āva") = (n == .du && (r == .agent || r == .object)) := by
  cases live <;> cases r <;> cases n <;> decide +kernel

theorem occurrences {first : Bool} {u : String} (h : DeclSpans.Fits m first u xs) :
    (xs.map Prod.snd).count "āva" = (DeclSpans.tags xs).countP direct := by
  induction xs generalizing first u with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨z,s⟩ := x
    obtain ⟨a,b,t,_,k⟩ := h
    obtain ⟨v,g⟩ := DeclSpans.unfold_one b
    rw [DeclSpans.masculine a] at g
    have e := cell _ _ _ _ g
    change (_ :: _).count _ = (z :: DeclSpans.tags xs).countP direct
    rw [List.count_cons,List.countP_cons,ih k]
    simp only [e,direct]

theorem dual_positions {first : Bool} {u : String} (h : DeclSpans.Fits m first u xs)
    (k : (selected (reduced m xs)).length = 2) :
    m = .du ∧ (DeclSpans.tags xs).countP direct = 2 := by
  obtain ⟨a,b,_⟩ := (two_iff m xs).mp k
  exact ⟨a,(occurrences h).symm.trans b⟩

/-- The conclusion holds for every retained assignment, including
one obtained by changing the original direct cases. -/
theorem two_direct {first : Bool} {u : String} (h : DeclSpans.Fits m first u xs)
    (k : (selected (reduced m xs)).length = 2) (a : zs ∈ selected (reduced m xs)) :
    zs.countP direct = 2 := by
  have g := ((DeclCore.selected_iff ..).mp ((selected_iff ..).mp a).1).1
  obtain ⟨ys,d,rfl⟩ := DeclGrid.enough h g
  rw [← occurrences d,← (DeclRecover.unique h d).2.2]
  exact ((two_iff m xs).mp k).2.1

private def pair : Line :=
  [(⟨"rām",.masc,.agent,.du⟩,"āva"),(⟨"vatār",.masc,.object,.du⟩,"āva")]

private def singular : Line :=
  [(⟨"rām",.masc,.agent,.sg⟩,"o"),(⟨"vatār",.masc,.object,.sg⟩,"ama")]

theorem examples :
    let withInstrument := pair ++ [(⟨"dhyāy",.masc,.instrument,.du⟩,"ābhyāma")]
    let withSource := pair ++ [(⟨"dhyāy",.masc,.source,.pl⟩,"ebhyo")]
    (selected (grid .du withInstrument)).length = 6 ∧
    (selected (reduced .du withInstrument)).length = 2 ∧
    (selected (reduced .sg singular)).length = 1 ∧
    selected (reduced .du withSource) = [] ∧ selected (reduced .du []) = [] := by
  decide +kernel

end Panini.Whole.DeclFew
