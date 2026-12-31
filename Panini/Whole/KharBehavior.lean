import Panini.Whole.KharContinue

/-!
# The combined ranking experiment

Two early visibility bits and ten late behaviors give forty
distinct languages of contacts, including counterfactual settings.
-/

namespace Panini.Whole.Khar.Edge
open Batch

def site (b : String) (i : Window) : Ru.Site :=
  {body := b,right := i.right :: i.next.toList}

theorem enters (b : String) (i : Window) (h : Ru.zone (some i.right) = .hard) :
    next (site b i) = some i := by
  obtain ⟨r,f⟩ := i
  cases f <;> simp [next,site,Ru.Site.onset,h]

def aTest : Ru.Site := {body := "dev",right := [.p .a]}
def hashTest : Ru.Site := {body := "dev",right := [.p .bh]}

def signature (p : Policy) := (Ru.effective p.early,behavior p.late)
def Equivalent (p q : Policy) := ∀ i, (grammar p).outputs i = (grammar q).outputs i

theorem before (p q : Policy) {i : Ru.Site} (h : next i = none) :
    (grammar p).outputs i = (grammar q).outputs i ↔
      Ru.usesO (Ru.effective p.early) (Ru.zone i.onset) =
      Ru.usesO (Ru.effective q.early) (Ru.zone i.onset) := by
  rw [ordinary p h,ordinary q h,← Ru.all_or_nothing,Ru.common]

theorem after (p q : Policy) {i : Ru.Site} {u : Window} (h : next i = some u) :
    (grammar p).outputs i = (grammar q).outputs i ↔
      (Khar.grammar p.late).outputs u = (Khar.grammar q.late).outputs u := by
  rw [hard p h,hard q h,same_marks]

theorem early (p q : Policy) :
    ((grammar p).outputs aTest = (grammar q).outputs aTest ∧
      (grammar p).outputs hashTest = (grammar q).outputs hashTest) ↔
      Ru.effective p.early = Ru.effective q.early := by
  rw [before p q (i := aTest) rfl,before p q (i := hashTest) rfl]
  obtain ⟨a,b⟩ := Ru.effective p.early
  obtain ⟨u,v⟩ := Ru.effective q.early
  exact Ru.Access.mk.injEq _ _ _ _ |>.symm.to_iff

theorem equivalence (p q : Policy) : Equivalent p q ↔ signature p = signature q := by
  rw [signature,signature,Prod.mk.injEq,← Khar.equivalence]
  constructor
  · intro h
    refine ⟨(early ..).mp ⟨h _,h _⟩,fun i => ?_⟩
    by_cases f : Ru.zone (some i.right) = .hard
    · exact (after p q (enters "" i f)).mp (h _)
    · have e : i.cls = .other := by
        apply Classical.byContradiction
        intro k
        exact f ((inventory i.right).1.mpr k)
      simp [writes,e,forecast]
  · rintro ⟨j,f⟩ i
    cases h : next i with
    | none => rw [before p q h,j]
    | some u => exact (after p q h).mpr (f u)


abbrev Signature := Ru.Access × Behavior

def forty : List Signature :=
  [Ru.strict,⟨true,false⟩,⟨false,true⟩,Ru.named].flatMap fun a => ten.map (a,·)

def realize (s : Signature) : Policy := ⟨⟨s.1,true⟩,representative s.2⟩

theorem represented (s : Signature) : signature (realize s) = s := by
  simp [signature,realize,Ru.effective,realized]

theorem complete (s : Signature) : s ∈ forty := by
  obtain ⟨⟨u,v⟩,o,b⟩ := s
  simp only [forty,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  refine ⟨⟨u,v⟩,?_,⟨o,b⟩,?_,rfl,rfl⟩
  · cases u <;> cases v <;> decide
  · cases o <;> cases b <;> decide

theorem classes :
    forty.length = 40 ∧ forty.Nodup ∧
    (∀ p, ∃ s ∈ forty, Equivalent p (realize s)) ∧
    (∀ s t, Equivalent (realize s) (realize t) ↔ s = t) := by
  refine ⟨rfl,by decide +kernel,fun p => ⟨_,complete (signature p),?_⟩,?_⟩
  · rw [equivalence,represented]
  · intro s t
    rw [equivalence,represented,represented]

end Panini.Whole.Khar.Edge
