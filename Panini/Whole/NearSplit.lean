import Panini.Whole.NearGrammar

/-!
# Recover the adverb and its internal contact without a noun lexicon
-/

namespace Panini.Whole.Near
open Batch Certified
open Repetition (Form Nearness)

def allModes : List Mode := [.upKeep,.upGlide,.onKeep,.onGlide,.downKeep,.downMerge]

theorem incomparable {v u : Mode} (q : v.text.data <+: u.text.data) : v = u := by
  have k (x y : Mode) : x.text.data.isPrefixOf y.text.data = true → x = y := by
    cases x <;> cases y <;> decide
  exact k _ _ (List.isPrefixOf_iff_prefix.mpr q)

def locate (z : String) := allModes.find? (fun v => v.text.data.isPrefixOf z.data)

theorem locate_iff (z : String) (v : Mode) :
    locate z = some v ↔ v.text.data <+: z.data := by
  constructor
  · intro h
    exact List.isPrefixOf_iff_prefix.mp (List.find?_some (p := fun v : Mode => v.text.data.isPrefixOf z.data) h)
  · intro h
    have b : (locate z).isSome = true :=
      List.find?_isSome.mpr ⟨v,by cases v <;> decide,List.isPrefixOf_iff_prefix.mpr h⟩
    obtain ⟨u,r⟩ := Option.isSome_iff_exists.mp b
    have q : u.text.data <+: z.data := List.isPrefixOf_iff_prefix.mp (List.find?_some (p := fun v : Mode => v.text.data.isPrefixOf z.data) r)
    have eq := (List.prefix_or_prefix_of_prefix q h).elim incomparable
      (fun k => (incomparable k).symm)
    exact r.trans (congrArg some eq)

def splitAt (z : String) :=
  (locate z).map fun v => (v,String.mk (z.data.drop v.text.data.length))

theorem splits (z : String) (v : Mode) (w : String) :
    splitAt z = some (v,w) ↔ z = v.text ++ w := by
  constructor
  · intro a
    simp only [splitAt,Option.map_eq_some'] at a
    obtain ⟨u,j,k⟩ := a
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    have r := List.prefix_iff_eq_take.mp ((locate_iff ..).mp j)
    have q := List.take_append_drop u.text.data.length z.data
    rw [← r] at q
    exact congrArg String.mk q.symm
  · rintro rfl
    have h : locate (v.text ++ w) = some v :=
      (locate_iff ..).mpr (by rw [String.data_append]; exact List.prefix_append ..)
    simp [splitAt,h,String.data_append,List.drop_left]

theorem split_history {s x q z} (h : (q,z) ∈ run s x) :
    splitAt z = some (q.mode,q.noun) ∧ q.mode.head = q.head := by
  obtain ⟨_,_,_,_,_,v,k⟩ := (exact ..).mp h
  exact ⟨(splits ..).mpr k,source v⟩

theorem collision {s t x y q r z} (a : (q,z) ∈ run s x) (b : (r,z) ∈ run t y) :
    q.head = r.head ∧ q.mode = r.mode ∧ q.noun = r.noun := by
  obtain ⟨v,h⟩ := split_history a
  obtain ⟨u,j⟩ := split_history b
  obtain ⟨m,n⟩ := Prod.mk.inj (Option.some.inj (v.symm.trans u))
  exact ⟨by rw [← h,← j,m],m,n⟩

end Panini.Whole.Near
