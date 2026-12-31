import Panini.Whole.KharIdentify

/-!
# Positive evidence alone

Each observation is an actual edge character at a known contact.
An unattested alternative need not be impossible. Accordingly a
competing grammar only has to license the observed characters.
-/

namespace Panini.Whole.Khar

abbrev Data := List (Window × Char)

def Fits (p : Rank) (xs : Data) :=
  ∀ i z, (i,z) ∈ xs → z ∈ (grammar p).outputs i

def Forces (p : Rank) (xs : Data) :=
  Fits p xs ∧ ∀ q, Fits q xs → Equivalent p q

def Maximal (o : Overlap) := o = .hiss ∨ o = .bothHiss

def extend (o : Overlap) :=
  match o with
  | .neither | .hiss => Overlap.hiss
  | _ => .bothHiss

def larger (s : Behavior) : Behavior := ⟨extend s.overlap,s.special⟩

theorem absorbs (s : Behavior) (c : Class) (q : Bool) :
    (forecast s c q).2 ⊆ (forecast (larger s) c q).2 := by
  obtain ⟨o,b⟩ := s
  cases o <;> cases b <;> cases c <;> cases q <;>
    simp [larger,extend,forecast,atBoth,atCluster,atHiss,ordinary,protect,optional]

theorem includes (p : Rank) (i : Window) :
    (grammar p).outputs i ⊆ (grammar (representative (larger (behavior p)))).outputs i := by
  rw [writes,writes,realized]
  exact List.map_subset _ (absorbs ..)

theorem ceiling {p xs} (a : Forces p xs) : Maximal (behavior p).overlap := by
  have h := a.2 (representative (larger (behavior p)))
    (fun i z k => includes p i (a.1 i z k))
  rw [equivalence,realized] at h
  have q := congrArg Behavior.overlap h
  change (behavior p).overlap = extend (behavior p).overlap at q
  generalize (behavior p).overlap = o at q ⊢
  cases o <;> simp [Maximal,extend] at q ⊢

end Panini.Whole.Khar
