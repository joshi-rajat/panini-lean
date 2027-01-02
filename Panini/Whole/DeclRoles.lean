import Panini.Whole.DeclDigits

/-!
# Role ambiguity at a fixed masculine cut

Assume one successful analysis of a short-a nominal before the next
initial a. Keep its body and the entire contact spelling fixed. This
excludes the alternative cut between o and ebhyo. The genitive lies
outside the six roles of DeclParty.

Three endings can leave a role choice. The dual āva admits an agent
only with dual verbal agreement. The other two shared endings involve
only nonagents. Neither internal retroflexion nor the restoration of an
initial a on a later word changes these choices.
-/

namespace Panini.Whole.DeclRoles
open Batch Grammar Certified
open B063 (Count)
open CaseAssignment (Role)
open DeclChunk (Tag read)
open DeclCode (core)
open DeclParty (row)
open DeclDigits (Allowed)

/-- Number on the inventory of masculine endings, allowing both nasal contexts. -/
private def number (s : String) : Count :=
  if s ∈ ["o","ama","eṇā","enā","āyā","āda","e"] then .sg
  else if s ∈ ["āva","ābhyāma","ayora"] then .du
  else .pl

private theorem recovered (live : Bool) (r : Role) (n : Count) :
    ∀ s ∈ core live .masc (row r) n, number s = n := by
  cases live <;> cases r <;> cases n <;> decide +kernel

variable {m : Count} {first : Bool} {z y : Tag} {s : String}

theorem same_number (gz : z.gender = .masc) (gy : y.gender = .masc)
    (hz : Allowed z s) (hy : Allowed y s) : z.num = y.num := by
  obtain ⟨a,h⟩ := hz
  obtain ⟨b,k⟩ := hy
  rw [gz] at h
  rw [gy] at k
  exact (recovered a _ _ s h).symm.trans (recovered b _ _ s k)

/-- Start with any licensed role r. The only enlargement involving
agreement is the agent and object pair. -/
def roles (m : Count) (s : String) (r : Role) : List Role :=
  if s = "ābhyāma" then [.instrument,.recipient,.source]
  else if s = "ebhyo" then [.recipient,.source]
  else if s = "āva" ∧ m = .du then [.agent,.object]
  else [r]

def choices (m : Count) (z : Tag) (s : String) : List Tag :=
  (roles m s z.role).map fun r => {z with role := r}

def width (m : Count) (s : String) : Nat :=
  if s = "ābhyāma" then 3
  else if s = "ebhyo" ∨ (s = "āva" ∧ m = .du) then 2
  else 1

theorem nodup (m : Count) (z : Tag) (s : String) : (choices m z s).Nodup := by
  apply List.pairwise_map.mpr
  have d : (roles m s z.role).Nodup := by
    unfold roles
    split
    · decide
    split
    · decide
    split <;> simp
  exact d.imp fun h eq => h (congrArg Tag.role eq)

theorem length (m : Count) (z : Tag) (s : String) : (choices m z s).length = width m s := by
  rw [choices,List.length_map]
  by_cases a : s = "ābhyāma"
  · simp [roles,width,a]
  by_cases b : s = "ebhyo"
  · simp [roles,width,a,b]
  by_cases c : s = "āva" ∧ m = .du <;> simp [roles,width,a,b,c]

theorem mem (m : Count) (z : Tag) (s : String) (y : Tag) :
    y ∈ choices m z s ↔ y.body = z.body ∧ y.gender = z.gender ∧ y.num = z.num ∧
      y.role ∈ roles m s z.role := by
  rw [choices,List.mem_map]
  constructor
  · rintro ⟨r,h,rfl⟩
    exact ⟨rfl,rfl,rfl,h⟩
  · rintro ⟨b,g,n,h⟩
    exact ⟨_,h,by cases y; simp_all⟩

private def allRoles : List Role :=
  [.agent,.object,.instrument,.recipient,.source,.locus]

private theorem shared (live : Bool) (m : Count) (r : Role) (n : Count) :
    ∀ s ∈ core live .masc (row r) n, (r = .agent → n = m) →
      ∀ t ∈ allRoles, t ∈ roles m s r ↔
        s ∈ core live .masc (row t) n ∧ (t = .agent → n = m) := by
  cases live <;> cases m <;> cases r <;> cases n <;> decide +kernel

private def base (first : Bool) (b : String) := if first then b else "a" ++ b

private theorem fixed (m : Count) (first : Bool) (z : Tag) (s : String) :
    z ∈ read m first (z.body ++ s) ↔
      (Nominal.BaseOf (base first z.body ++ "a") (base first z.body) ∧
        (first = false → BodyCount.known z.body = true)) ∧
      s ∈ core (Nominal.scan (base first z.body)) z.gender (row z.role) z.num ∧
      (z.role = .agent → z.num = m) := by
  rw [DeclChunk.exact _ _ _ _ 0]
  constructor
  · rintro ⟨t,⟨⟨a,b,n,k,h⟩,w⟩,e⟩
    have a' := congrArg String.data e
    simp only [String.data_append] at a'
    have eq : s = t := String.ext (List.append_cancel_left a')
    have f : n = z.num := Construction.number_unique k (DeclChunk.number _)
    subst t n
    exact ⟨⟨b,w⟩,h,(DeclChunk.coherent ..).mp a⟩
  · rintro ⟨⟨b,w⟩,h,a⟩
    exact ⟨s,⟨⟨(DeclChunk.coherent ..).mpr a,b,z.num,DeclChunk.number _,h⟩,w⟩,rfl⟩

theorem exact (g : z.gender = .masc) (h : z ∈ read m first (z.body ++ s)) (y : Tag) :
    y ∈ choices m z s ↔ y.body = z.body ∧ y.gender = .masc ∧
      y ∈ read m first (z.body ++ s) := by
  obtain ⟨valid,hz,agree⟩ := (fixed ..).mp h
  have az : Allowed z s := ⟨_,hz⟩
  rw [g] at hz
  have options := shared _ _ _ _ _ hz agree y.role (by cases y.role <;> decide)
  rw [mem,options]
  constructor
  · rintro ⟨b,c,n,k⟩
    refine ⟨b,c.trans g,?_⟩
    rw [← b,fixed,b,c,g,n]
    exact ⟨valid,k⟩
  · rintro ⟨b,c,k⟩
    rw [← b,fixed] at k
    have same := same_number g c az ⟨_,k.2.1⟩
    refine ⟨b,c.trans g.symm,same.symm,?_⟩
    rw [b,c,← same] at k
    exact k.2

/-- The same alternatives work with the actual right context, including
when the stored body has lost its initial a. -/
-- connects: Panini.Whole.DeclChunk | Panini.Whole.DeclLine | continuation | The role list at a fixed masculine cut gives exactly the tags preserved by the full contact with any encodable remainder.
theorem continuation (g : z.gender = .masc) (h : z ∈ read m first (z.body ++ s))
    (y : Tag) (i : Nat) {t : String} (k : BodyCount.known t = true) :
    y ∈ choices m z s ↔ y.body = z.body ∧ y.gender = .masc ∧
      z.body ++ s ++ t ∈ DeclLine.add (DeclChunk.frame m) first (y.item i) t := by
  rw [exact g h,DeclChunk.continuation _ _ _ _ i k]

end Panini.Whole.DeclRoles
