import Panini.Whole.FordSight
import Panini.Whole.FordContact

/-!
# Which disputed names are audible in continuous speech?

Compose the object derivation with both junctions. We restrict the
continuous spelling to objects beginning with short a. This is an
additional input condition for *each* lexical analysis. In contrast,
FordSight covers every object from the naming pass at separate pauses.

Compare sets of spellings, forgetting provenance only after the joins.
The reference is FordContact's union of recitation alternatives. The
six spellings are different within that union. No claim is made that
one school accepts the entire union or that six distinct utterances
are required to distinguish the two readings.
-/

namespace Panini.Whole.FordJoined
open ToolRivals (Input)
open FordSight (Event Good spell)

def run (b : Bool) (xs : List Input) (e : Event) :=
  (FordSight.run b xs e).flatMap FordContact.join

def Reading (b : Bool) (xs : List Input) (e : Event) (z : String) :=
  Good e ∧ ∃ x ∈ xs, ∃ s p, FordScene.Licenses b x s ∧ Nominal.BaseOf s p ∧
    FordContact.Derives (spell e p) z

-- connects: Panini.Whole.FordSight | Panini.Whole.FordContact | exact | The spoken object participates in both junctions after the case and number checks.
theorem exact (b : Bool) (xs : List Input) (e : Event) (z : String) :
    z ∈ run b xs e ↔ Reading b xs e z := by
  simp only [run,List.mem_flatMap,FordSight.exact,FordContact.join_iff,Reading]
  exact ⟨fun ⟨_,⟨g,x,h,s,p,t,n,rfl⟩,j⟩ => ⟨g,x,h,s,p,t,n,j⟩,
    fun ⟨g,x,h,s,p,t,n,j⟩ => ⟨_,⟨g,x,h,s,p,t,n,rfl⟩,j⟩⟩

/-- A reader need only recover one object base. It must still be licensed
by an actual input analysis. No final spelling appears in that input. -/
def Recover (b : Bool) (xs : List Input) (e : Event) (z : String) :=
  Good e ∧ ∃ p, FordContact.read z = some (e.evidence.item,p) ∧
    (p ++ "a") ∈ FordScene.stems b xs

theorem recovered (b : Bool) (xs : List Input) (e : Event) (z : String) :
    z ∈ run b xs e ↔ Recover b xs e z := by
  constructor
  · intro h
    obtain ⟨g,x,r,s,p,t,n,j⟩ := (exact ..).mp h
    have f : s = p ++ "a" := String.ext n.1
    exact ⟨g,p,(FordContact.reader ..).mpr ((FordContact.join_iff ..).mpr j),
      f ▸ (FordScene.selection ..).mpr ⟨x,r,t⟩⟩
  · rintro ⟨g,p,j,k⟩
    obtain ⟨q,hq⟩ := FordScene.ready k
    have eq : p = q := String.ext (List.append_cancel_right
      (show p.data ++ ['a'] = q.data ++ ['a'] from hq.1))
    obtain ⟨x,r,t⟩ := (FordScene.selection ..).mp k
    exact (exact ..).mpr ⟨g,x,r,_,p,t,eq.symm ▸ hq,
      (FordContact.join_iff ..).mp ((FordContact.reader ..).mp j)⟩

theorem progress {b xs e} (g : Good e) {x} (h : x ∈ xs) {s p}
    (a : FordScene.Licenses b x s) (n : Nominal.BaseOf s p)
    (ini : (p ++ "am").data.head? = some 'a') :
    ∃ z, z ∈ run b xs e ∧ FordContact.read z = some (e.evidence.item,p) := by
  obtain ⟨z,j⟩ := (FordContact.accepts e.evidence.item p).mpr ini
  exact ⟨z,(exact ..).mpr ⟨g,x,h,s,p,a,n,(FordContact.join_iff ..).mp j⟩,
    (FordContact.reader ..).mpr j⟩

theorem included (xs : List Input) (e : Event) :
    run false xs e ⊆ run true xs e := by
  intro z h
  obtain ⟨g,p,k,t⟩ := (recovered ..).mp h
  exact (recovered ..).mpr ⟨g,p,k,(NamePool.extra ..).mpr (.inl t)⟩

theorem extra_iff (xs : List Input) (e : Event) (z : String) :
    (z ∈ run true xs e ∧ z ∉ run false xs e) ↔
      (Good e ∧ FordScene.Visible xs) ∧ FordContact.Surface e.evidence.item z := by
  rw [recovered,recovered]
  constructor
  · rintro ⟨⟨g,p,k,h⟩,n⟩
    obtain ⟨v,q⟩ := (FordScene.missing ..).mp ⟨h,fun r => n ⟨g,p,k,r⟩⟩
    have eq : p = "avatār" := by
      change p ++ "a" = "avatār" ++ "a" at q
      have a := congrArg String.data q
      simp only [String.data_append] at a
      exact String.ext (List.append_cancel_right a)
    subst p
    exact ⟨⟨g,v⟩,(FordContact.joined ..).mp ((FordContact.reader ..).mp k)⟩
  · rintro ⟨⟨g,v⟩,j⟩
    obtain ⟨h,n⟩ := (FordScene.missing xs "avatāra").mpr ⟨v,rfl⟩
    have k : FordContact.read z = some (e.evidence.item,"avatār") :=
      (FordContact.reader ..).mpr ((FordContact.joined ..).mpr j)
    refine ⟨⟨g,"avatār",k,h⟩,?_⟩
    rintro ⟨_,p,q,t⟩
    obtain rfl := (Prod.mk.inj (Option.some.inj (q.symm.trans k))).2
    exact n t

def extras (xs : List Input) (e : Event) :=
  Unknown.unique ((run true xs e).filter fun z => !(run false xs e).contains z)

theorem visible_iff (xs : List Input) (e : Event) (z : String) :
    z ∈ extras xs e ↔ (Good e ∧ FordScene.Visible xs) ∧
      z ∈ FordContact.join (e.evidence.item.expected,"avatāram","paśyati") := by
  simp only [extras,Unknown.mem_unique,List.mem_filter,Bool.not_eq_true',
    ← Bool.not_eq_true,List.contains_iff_mem,extra_iff,FordContact.joined]

private theorem once (xs : List String) (h : xs.Nodup) (s : String) :
    xs.count s = if s ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp h
    by_cases u : a = s
    · subst a
      simp [List.count_cons,ih t,n]
    · simp [List.count_cons,ih t,u,Ne.symm u]

/-- Compare independently produced duplicate-free lists of spellings. -/
theorem same_spellings {xs ys : List String} (a : xs.Nodup) (b : ys.Nodup)
    (h : ∀ z, z ∈ xs ↔ z ∈ ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro z
  rw [once _ a,once _ b]
  simp only [h]

theorem six_or_zero (xs : List Input) (e : Event) :
    ((Good e ∧ FordScene.Visible xs) ∧ (extras xs e).length = 6) ∨
    (¬ (Good e ∧ FordScene.Visible xs) ∧ extras xs e = []) := by
  by_cases h : Good e ∧ FordScene.Visible xs
  · have p : (extras xs e).Perm
        (FordContact.join (e.evidence.item.expected,"avatāram","paśyati")) := by
      refine same_spellings (xs := extras xs e) (Unknown.nodup _) (FordContact.six _).1 ?_
      intro z
      rw [visible_iff,and_iff_right h]
    exact .inl ⟨h,p.length_eq.trans (FordContact.six _).2⟩
  · exact .inr ⟨h,List.eq_nil_iff_forall_not_mem.mpr
      (fun z t => h ((visible_iff ..).mp t).1)⟩

end Panini.Whole.FordJoined
