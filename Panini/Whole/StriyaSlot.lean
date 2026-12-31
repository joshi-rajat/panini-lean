import Panini.Whole.StriyaGround

/-!
# Hand an actual feminine proposal to the case and number recital

Offer selection is an input here. This is a morphological record before
changes of the body, the ending and the phonological boundary. Its base
part still carries the original word and its separate feminine suffix.
In particular the case ending does not attach to an arbitrary supplied
string with the right-looking last vowel.
-/

namespace Panini.Whole.Striya
open Catalog Batch Certified Feminines
open B063 (Case Count)

structure Base where
  body : String
  source : Basis
  deriving DecidableEq, Repr

def Base.stem (b : Base) : Stem := { word := b.body, basis := b.source }

def place (b : Base) (c : Case) (n : Count) :=
  if applies ⟨4,1,2⟩ b.stem then
    recital.filter fun u => inflect ⟨b.source,b.body,c,n,b.body,u⟩
  else []

theorem scope (b : Base) : applies ⟨4,1,2⟩ b.stem = true ↔ Nominal b.source := by
  rw [site_iff]
  have v : valid ⟨4,1,2⟩ := by decide
  simp [Required,v,Inside,From,Base.stem]

theorem present (c : Case) (n : Count) : B063.sup c n ∈ recital :=
  List.mem_of_getElem? (slot c n)

theorem place_iff (b : Base) (c : Case) (n : Count) (u : String) :
    u ∈ place b c n ↔ Nominal b.source ∧ u = B063.sup c n := by
  simp only [place,List.mem_ite_nil_right,scope,List.mem_filter,exactSup.iff_spec,
    isInflection,Prod.mk.injEq,true_and]
  exact ⟨fun h => h.2.2, fun h => ⟨h.1,h.2.symm ▸ present c n,h⟩⟩

/-- Two slots can share a name. Scanning the recital must not multiply
a derivation merely because another slot also uses bhyām. -/
def ending (b : Base) (c : Case) (n : Count) := (place b c n).head?.toList

theorem once (b : Base) (c : Case) (n : Count) (h : Nominal b.source) :
    ending b c n = [B063.sup c n] := by
  have p := (place_iff b c n _).mpr ⟨h,rfl⟩
  unfold ending
  cases e : place b c n with
  | nil => simp [e] at p
  | cons u us =>
    have a := ((place_iff b c n u).mp (by simp [e])).2
    subst u
    rfl

theorem ending_iff (b : Base) (c : Case) (n : Count) (u : String) :
    u ∈ ending b c n ↔ Nominal b.source ∧ u = B063.sup c n := by
  by_cases h : Nominal b.source
  · simp [once b c n h,h]
  · simp [ending,place,scope,h]

def base (s : Stem) (g : Ground) : Base := ⟨s.word,g.basis⟩

theorem basis (s : Stem) (g : Ground) : Nominal (base s g).source := by
  cases g <;> simp [base,Ground.basis,Nominal]

def candidates (s : Stem) (c : Case) (n : Count) :=
  (grounds s).flatMap fun g =>
    (ending (base s g) c n).map fun u => (g,base s g,u)

-- connects: Panini.Catalog | Panini.Certified.Feminines | exact | Validate the actual heading range and the effective nominal support of each source before choosing its underlying suP slot.
theorem exact (s : Stem) (c : Case) (n : Count) (g : Ground) (b : Base) (u : String) :
    (g,b,u) ∈ candidates s c n ↔ Grounded s g ∧ b = ⟨s.word,g.basis⟩ ∧ u = B063.sup c n := by
  simp only [candidates,List.mem_flatMap,offered,List.mem_map,Prod.mk.injEq,ending_iff,basis,
    true_and]
  constructor
  · rintro ⟨_,h,_,f,rfl,rfl,rfl⟩
    exact ⟨h,rfl,f⟩
  · rintro ⟨h,rfl,rfl⟩
    exact ⟨_,h,_,rfl,rfl,rfl,rfl⟩

end Panini.Whole.Striya
