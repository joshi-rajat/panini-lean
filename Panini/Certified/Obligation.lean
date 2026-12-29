import Panini.RuleExact
import Panini.Catalog

/-!
# The dhātu heading, kṛt and kṛtya in 3.1

The readings below follow the [Kāśikā](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/)
in the numbering of the pinned recitation. Each query asks for the local
contribution of one instruction. The three headings govern the choice
of basis and the designations of the affixes introduced in their scope.
An affix retains its individual source of prescription even when another
rule subsequently invokes the same affix.
-/

namespace Panini.Certified.Obligation

/-! ## Headings

The second dhātu heading has its own range, even where a previous
requirement that a base be verbal would give the same result. The
inputs to this step are analyses of actual base slots in instructions.
The next step consumes analyses of *affixes prescribed* at the indicated
source, as distinguished from augments and words merely mentioned there.
The tiṅ analysis is supplied by the separate designation of 1.4.99.
-/

def inScope (r : Catalog.Ref) :=
  decide (Catalog.valid r) && r.a == 3 && (r.p != 1 || decide (91 < r.n))

def AfterHeading (r : Catalog.Ref) : Prop :=
  Catalog.valid r ∧ r.a = 3 ∧ (r.p = 1 → 92 ≤ r.n)

theorem inScope_iff (r : Catalog.Ref) : inScope r = true ↔ AfterHeading r := by
  by_cases h : r.p = 1 <;> simp [inScope,AfterHeading,h,and_assoc]
  omega

inductive Basis where
  | verbal (id : String)
  | nominal (id : String)
  | other (id : String)
  deriving DecidableEq

structure Slot where
  rule : Catalog.Ref
  candidates : List Basis
  after : List Basis

def retain : List Basis → List Basis
  | [] => []
  | .verbal s :: rest => .verbal s :: retain rest
  | _ :: rest => retain rest

def selectBases (s : Slot) := inScope s.rule && s.after == retain s.candidates

def IsVerbal (b : Basis) := ∃ r, b = .verbal r

inductive Selected : List Basis → List Basis → Prop where
  | nil : Selected [] []
  | keep {x xs ys} : IsVerbal x → Selected xs ys → Selected (x :: xs) (x :: ys)
  | skip {x xs ys} : ¬ IsVerbal x → Selected xs ys → Selected (x :: xs) ys

theorem selected_iff (xs ys : List Basis) : Selected xs ys ↔ ys = retain xs := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | keep hv _ ih =>
      obtain ⟨r,rfl⟩ := hv
      rw [ih]
      rfl
    | @skip x _ _ hv _ ih =>
      cases x with
      | verbal r => exact False.elim (hv ⟨r,rfl⟩)
      | nominal r | other r => exact ih
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      cases x with
      | verbal r => exact .keep ⟨r,rfl⟩ ih
      | nominal r | other r => exact .skip (by simp [IsVerbal]) ih

private def bases : Slot :=
  ⟨⟨3,1,96⟩,[.nominal "kaṭa",.verbal "kṛñ"],[.verbal "kṛñ"]⟩

-- coverage: 3.1.91 | exactBases | Retain the verbal bases in order in each base slot after the heading to the end of chapter three.
-- reading: 3.1.91 | exactBases | Kāśikā on the second dhātu heading and the boundary distinguishing the following designations | Source of the slot, independently classified base candidates and resulting list | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactBases : RuleExact "3.1.91" selectBases
    (fun s => AfterHeading s.rule ∧ Selected s.candidates s.after) := by
  refine ⟨?_,⟨bases,by decide⟩,⟨{bases with rule := ⟨3,1,22⟩},by decide⟩⟩
  intro s
  simp [selectBases,inScope_iff,selected_iff]

inductive Term where
  | krt | krtya | other (id : String)
  deriving DecidableEq

structure Affix where
  name : String
  source : Catalog.Ref
  ting : Bool
  deriving DecidableEq

structure Assignment where
  item : Affix
  result : Term × Affix

def isKrt (a : Affix) := inScope a.source && !a.ting

def classify (s : Assignment) := isKrt s.item && s.result == (.krt,s.item)

def Krt (a : Affix) := AfterHeading a.source ∧ a.ting = false

theorem isKrt_iff (a : Affix) : isKrt a = true ↔ Krt a := by
  simp [isKrt,Krt,inScope_iff]

private def initial : Affix := ⟨"tavyat",⟨3,1,96⟩,false⟩
private def finite : Affix := ⟨"tip",⟨3,4,78⟩,true⟩
private def next : Affix := ⟨"ṇvul",⟨3,1,133⟩,false⟩

-- coverage: 3.1.93 | exactKrt | Apply the kṛt designation to each non-tiṅ affix prescribed under the second dhātu heading.
-- reading: 3.1.93 | exactKrt | Kāśikā taking tatra in the scope of 3.1.91 and excluding the tiṅ series | Affix, source of its prescription, tiṅ status and proposed designation with its bearer | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactKrt : RuleExact "3.1.93" classify
    (fun s => Krt s.item ∧ s.result.1 = .krt ∧ s.result.2 = s.item) := by
  refine ⟨?_,⟨⟨initial,.krt,initial⟩,by decide⟩,⟨⟨finite,.krt,finite⟩,by decide⟩⟩
  rintro ⟨a,t,b⟩
  simp [classify,isKrt_iff]

def classifySpecial (s : Assignment) :=
  let r := s.item.source
  isKrt s.item && r.p == 1 && decide (95 < r.n ∧ r.n < 133) &&
    s.result == (.krtya,s.item)

def Special (s : Assignment) :=
  let r := s.item.source
  Krt s.item ∧ r.p = 1 ∧ 96 ≤ r.n ∧ r.n ≤ 132 ∧
    s.result.1 = .krtya ∧ s.result.2 = s.item

-- coverage: 3.1.95 | exactKrtya | Give the additional kṛtya designation to the kṛt affixes from the next rule through 3.1.132.
-- reading: 3.1.95 | exactKrtya | Kāśikā identifying the first following ṇvul prescription as the exclusive endpoint | Actual affix, source and tiṅ analysis and proposed bearer of the designation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactKrtya : RuleExact "3.1.95" classifySpecial Special := by
  refine ⟨?_,⟨⟨initial,.krtya,initial⟩,by decide⟩,⟨⟨next,.krtya,next⟩,by decide⟩⟩
  rintro ⟨a,t,b⟩
  have h : (95 < a.source.n ∧ a.source.n < 133) ↔
      (96 ≤ a.source.n ∧ a.source.n ≤ 132) := by omega
  simp [classifySpecial,Special,isKrt_iff,h,and_assoc]

end Panini.Certified.Obligation
