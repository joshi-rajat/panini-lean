import Panini.Whole.FordPlural
import Panini.Whole.FordNumberJoin
import Panini.Whole.FordLanguage

/-!
# Recovering the number of the object from a connected utterance

Fix the analyzed event and a list of possible meanings, but do not
supply a word division, a morphological history or a grammatical number
to the reader. Use FordPlural for inflection and FordNumberJoin for
the two contacts. The latter takes the product of the two local unions
of pronunciations. A single linked recitation policy can be stricter.
Every initial a used by the join in this vocabulary is followed by d
or v. Only such initial vowels are within the scope of this construction.
-/

namespace Panini.Whole.FordCounted
open Batch.B063 (Count)
open FordSight (Event)
open FordPlural (Good spell)
open ToolRivals (Input)

/-- Recover the accusative column from the actual object of the
citation triple before applying either external sound change. -/
def attach (i : Gomati.Item) (w : Sight.Sentence) :=
  if w.1 == i.expected && w.2.2 == "paśyati" then
    match FordPlural.decode true w.2.1 with
    | some (_,p,n) => FordNumberJoin.run i p n
    | none => []
  else []

theorem attach_spell {s p : String} (e : Event) (n : Count) (a : Nominal.BaseOf s p) :
    attach e.evidence.item (spell e p n) = FordNumberJoin.run e.evidence.item p n := by
  have d := (FordPlural.object_decode (p ++ FordPlural.ending n) s p n).mpr ⟨a,rfl⟩
  simp [attach,spell,d]

def run (b : Bool) (xs : List Input) (e : Event) :=
  (FordPlural.run b xs e).flatMap (attach e.evidence.item)

def Reading (b : Bool) (xs : List Input) (e : Event) (z : String) :=
  Good e ∧ ∃ x ∈ xs, ∃ s p n, FordScene.Licenses b x s ∧
    Nominal.BaseOf s p ∧ Nominal.Numbered e.patient.count n ∧
    FordNumberJoin.Reading e.evidence.item p n z

-- connects: Panini.Whole.FordPlural | Panini.Whole.FordNumberJoin | exact | The count selected during case assignment constrains the final sounds of the object at its second contact.
theorem exact (b : Bool) (xs : List Input) (e : Event) (z : String) :
    z ∈ run b xs e ↔ Reading b xs e z := by
  simp only [run,List.mem_flatMap,FordPlural.exact,Reading]
  constructor
  · rintro ⟨_,⟨g,x,h,s,p,n,k,a,j,rfl⟩,r⟩
    rw [attach_spell e n a,FordNumberJoin.run_iff] at r
    exact ⟨g,x,h,s,p,n,k,a,j,r⟩
  · rintro ⟨g,x,h,s,p,n,k,a,j,r⟩
    refine ⟨_,⟨g,x,h,s,p,n,k,a,j,rfl⟩,?_⟩
    rwa [attach_spell e n a,FordNumberJoin.run_iff]

def Recover (b : Bool) (xs : List Input) (e : Event) (z : String) :=
  Good e ∧ ∃ p n, FordNumberJoin.read z = some (e.evidence.item,p,n) ∧
    Nominal.Numbered e.patient.count n ∧ (p ++ "a") ∈ FordScene.stems b xs

theorem recovered (b : Bool) (xs : List Input) (e : Event) (z : String) :
    z ∈ run b xs e ↔ Recover b xs e z := by
  rw [exact]
  constructor
  · rintro ⟨g,x,h,s,p,n,k,a,j,r⟩
    have f : s = p ++ "a" := String.ext a.1
    exact ⟨g,p,n,(FordNumberJoin.reader ..).mpr ((FordNumberJoin.run_iff ..).mpr r),j,
      f ▸ (FordScene.selection ..).mpr ⟨x,h,k⟩⟩
  · rintro ⟨g,p,n,r,j,m⟩
    obtain ⟨q,t⟩ := FordScene.ready m
    have eq : p = q := String.ext (List.append_cancel_right
      (show p.data ++ ['a'] = q.data ++ ['a'] from t.1))
    obtain ⟨x,h,k⟩ := (FordScene.selection ..).mp m
    exact ⟨g,x,h,_,p,n,k,eq.symm ▸ t,j,(FordNumberJoin.run_iff ..).mp
      ((FordNumberJoin.reader ..).mp r)⟩

/-- The two characters after the first junction suffice to rule out a
diphthong for every reachable analysis, including adversarial inputs. -/
theorem onset {b xs e z} (h : z ∈ run b xs e) :
    ∃ p n, FordNumberJoin.read z = some (e.evidence.item,p,n) ∧
      (p.data.take 2 = ['a','d'] ∨ p.data.take 2 = ['a','v']) := by
  obtain ⟨_,p,n,d,_,m⟩ := (recovered ..).mp h
  obtain ⟨x,_,k⟩ := (FordScene.selection ..).mp m
  have a := (FordNumberJoin.accepted ..).mp ⟨z,(FordNumberJoin.reader ..).mp d⟩
  refine ⟨p,n,d,FordLanguage.onset ((FordLanguage.initial _).mp
    ⟨(FordCatalog.image_iff b _).mpr ⟨x,k⟩,?_⟩)⟩
  cases p with
  | mk cs => cases cs <;> first | exact a | contradiction

theorem continues {b xs e p n} (g : Good e) (a : p ++ "a" ∈ FordScene.stems b xs)
    (k : Nominal.Numbered e.patient.count n) (d : p.data.head? = some 'a') :
    ∃ z, z ∈ run b xs e ∧ FordNumberJoin.read z = some (e.evidence.item,p,n) := by
  obtain ⟨z,r⟩ := (FordNumberJoin.accepted e.evidence.item p n).mpr d
  have t := (FordNumberJoin.reader ..).mpr r
  exact ⟨z,(recovered ..).mpr ⟨g,p,n,t,k,a⟩,t⟩

/-- Replaying a given surface recovers exactly the number column.
A plural spelling can never determine the exact count above two. -/
theorem recount {b xs e z} (h : z ∈ run b xs e) (k : Nat) :
    z ∈ run b xs (FordPlural.recount e k) ↔
      ∃ n, Nominal.Numbered e.patient.count n ∧ Nominal.Numbered k n := by
  constructor
  · intro t
    obtain ⟨_,_,n,d,j,_⟩ := (recovered ..).mp h
    obtain ⟨_,_,m,r,u,_⟩ := (recovered ..).mp t
    have f : n = m := congrArg (fun a => a.2.2) (Option.some.inj (d.symm.trans r))
    subst m
    exact ⟨n,j,u⟩
  · rintro ⟨_,j,u⟩
    rw [run,FordPlural.same_column b xs e j u]
    exact h

theorem singular (b : Bool) (xs : List Input) (e : Event) (k : e.patient.count = 1) :
    run b xs e = FordJoined.run b xs e := by
  rw [run,FordPlural.singular b xs e k,FordJoined.run]
  have eq (w : Sight.Sentence) (m : w ∈ FordSight.run b xs e) :
      attach e.evidence.item w = FordContact.join w := by
    obtain ⟨_,_,_,_,p,_,a,rfl⟩ := (FordSight.exact ..).mp m
    exact (attach_spell e .sg a).trans (FordNumberJoin.singular _ p a.2.1)
  simp only [List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left eq)

def extras (xs : List Input) (e : Event) :=
  Unknown.unique ((run true xs e).filter fun z => !(run false xs e).contains z)

theorem difference (xs : List Input) (e : Event) (z : String) :
    z ∈ extras xs e ↔ (Good e ∧ FordScene.Visible xs) ∧
      ∃ n, Nominal.Numbered e.patient.count n ∧
        z ∈ FordNumberJoin.run e.evidence.item "avatār" n := by
  simp only [extras,Unknown.mem_unique,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,
    List.contains_iff_mem,recovered,Recover]
  constructor
  · rintro ⟨⟨g,p,n,d,j,m⟩,a⟩
    obtain ⟨v,t⟩ := (FordScene.missing ..).mp ⟨m,fun h => a ⟨g,p,n,d,j,h⟩⟩
    change p ++ "a" = "avatār" ++ "a" at t
    have s := congrArg String.data t
    simp only [String.data_append] at s
    have u : p = "avatār" := String.ext (List.append_cancel_right s)
    subst p
    exact ⟨⟨g,v⟩,n,j,(FordNumberJoin.reader ..).mp d⟩
  · rintro ⟨⟨g,v⟩,n,j,r⟩
    have d := (FordNumberJoin.reader ..).mpr r
    obtain ⟨m,a⟩ := (FordScene.missing xs "avatāra").mpr ⟨v,rfl⟩
    refine ⟨⟨g,"avatār",n,d,j,m⟩,?_⟩
    rintro ⟨_,p,_,q,_,h⟩
    have u : p = "avatār" := congrArg (fun l => l.2.1) (Option.some.inj (q.symm.trans d))
    subst p
    exact a h

/-- The comparison is between sets. Repeating constraints, retaining
many derivations of a word and admitting unrelated stems have no
effect on this count once the visibility condition is fixed. -/
-- connects: Panini.Whole.FordScene | Panini.Whole.FordNumberJoin | contrast | Determine exactly how many new continuous spellings a river interpretation adds to the same lexical pool.
theorem contrast (xs : List Input) (e : Event) :
    ((Good e ∧ FordScene.Visible xs) ∧
      (extras xs e).length = if e.patient.count = 2 then 3 else 6) ∨
    (¬ (Good e ∧ FordScene.Visible xs) ∧ extras xs e = []) := by
  by_cases h : Good e ∧ FordScene.Visible xs
  · obtain ⟨n,j⟩ := (Alternating.has_number _).mp h.1.2.2.2.1
    have perm : (extras xs e).Perm (FordNumberJoin.run e.evidence.item "avatār" n) := by
      refine FordJoined.same_spellings (xs := extras xs e) (Unknown.nodup _)
        (FordNumberJoin.nodup ..) ?_
      intro z
      rw [difference,and_iff_right h]
      constructor
      · rintro ⟨m,k,t⟩
        have eq := Option.some.inj (((Nominal.column ..).mpr k).symm.trans
          ((Nominal.column ..).mpr j))
        exact eq ▸ t
      · exact fun t => ⟨n,j,t⟩
    refine .inl ⟨h,?_⟩
    rw [perm.length_eq,FordNumberJoin.length _ _ _ (by rfl)]
    cases n <;> simp [Nominal.Numbered] at j ⊢ <;> split <;> omega
  · exact .inr ⟨h,List.eq_nil_iff_forall_not_mem.mpr
      (fun z t => h ((difference ..).mp t).1)⟩

open FordScene (river conventional) in
open FordPlural (sample) in
theorem controls :
    (extras [river] (sample 1)).length = 6 ∧
    (extras [river] (sample 2)).length = 3 ∧
    (extras [river,river] (sample 100)).length = 6 ∧
    extras [river] (sample 0) = [] ∧
    extras [river,conventional] (sample 3) = [] ∧
    "gomatyavatāraupaśyati" ∈ run true [river] (sample 2) ∧
    "gomatyavatāraupaśyati" ∉ run true [river] (sample 3) ∧
    "gomatyavatārāṇpaśyati" ∉ run true [river] (sample 3) := by
  decide +kernel

end Panini.Whole.FordCounted
