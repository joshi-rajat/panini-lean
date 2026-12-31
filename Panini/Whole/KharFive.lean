import Panini.Whole.KharPartition

/-!
# Exactly when five positive observations suffice
-/

namespace Panini.Whole.Khar.Edge

def package (i : Window) (z : Char) :=
  let j := site "vṛkṣ" i
  (j,render j z)

def lift (xs : Khar.Data) : Ru.Data := xs.map fun t => package t.1 t.2

theorem embedded {p : Rank} {xs} (h : Khar.Fits p xs) (q : Policy) :
    Fits q (lift xs) ↔ Khar.Fits q.late xs := by
  have j (i z) (k : (i,z) ∈ xs) :
      render (site "vṛkṣ" i) z ∈ (grammar q).outputs (site "vṛkṣ" i) ↔
        z ∈ (Khar.grammar q.late).outputs i := by
    have v := h i z k
    have a : Ru.zone (some i.right) = .hard := (Khar.productive p i).mp (by
      intro e
      change z ∈ (Khar.run p i).map Prod.snd at v
      rw [e] at v
      contradiction)
    exact recover q (enters _ _ a) z
  constructor
  · intro f i z k
    exact (j i z k).mp (f _ _ (List.mem_map.mpr ⟨(i,z),k,rfl⟩))
  · intro f r w k
    obtain ⟨⟨i,z⟩,v,e⟩ := List.mem_map.mp k
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (j i z v).mpr (f i z v)

theorem two {p : Policy} :
    ∃ a b, a ∈ (grammar p).outputs aTest ∧ b ∈ (grammar p).outputs hashTest := by
  obtain ⟨t,w,f⟩ := ((grammar p).progress aTest).mp trivial
  obtain ⟨u,y,g⟩ := ((grammar p).progress hashTest).mp trivial
  exact ⟨w,y,((grammar p).realizes ..).mpr ⟨t,f⟩,((grammar p).realizes ..).mpr ⟨u,g⟩⟩

theorem complete_early {p q : Policy} {a b}
    (j : a ∈ (grammar p).outputs aTest) (f : b ∈ (grammar p).outputs hashTest)
    (l : a ∈ (grammar q).outputs aTest) (g : b ∈ (grammar q).outputs hashTest) :
    Ru.effective p.early = Ru.effective q.early := by
  rw [← early,ordinary p (i := aTest) rfl,ordinary q (i := aTest) rfl,
    ordinary p (i := hashTest) rfl,ordinary q (i := hashTest) rfl]
  rw [ordinary p (i := aTest) rfl] at j
  rw [ordinary q (i := aTest) rfl] at l
  rw [ordinary p (i := hashTest) rfl] at f
  rw [ordinary q (i := hashTest) rfl] at g
  exact ⟨(Ru.all_or_nothing ..).mp ⟨a,j,l⟩,(Ru.all_or_nothing ..).mp ⟨b,f,g⟩⟩

def Observable (p : Policy) := Maximal (behavior p.late).overlap

theorem attainable (p : Policy) (h : Observable p) :
    ∃ ys, Forces p ys ∧ ys.length = 5 := by
  obtain ⟨a,b,j,f⟩ := two (p := p)
  obtain ⟨m,n,_⟩ := Khar.sharp p.late h
  let xs := examples (behavior p.late)
  let ys := (aTest,a) :: (hashTest,b) :: lift xs
  have test (q : Policy) : Fits q ys ↔
      a ∈ (grammar q).outputs aTest ∧ b ∈ (grammar q).outputs hashTest ∧ Khar.Fits q.late xs := by
    rw [← embedded m.1 q]
    constructor
    · intro g
      exact ⟨g _ _ List.mem_cons_self,g _ _ (List.mem_cons_of_mem _ List.mem_cons_self),
        fun _ _ k => g _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ k))⟩
    · rintro ⟨u,v,z⟩ i w k
      simp only [ys,List.mem_cons,Prod.mk.injEq] at k
      rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|k
      · exact u
      · exact v
      · exact z _ _ k
  refine ⟨ys,⟨(test p).mpr ⟨j,f,m.1⟩,fun q d => ?_⟩,rfl⟩
  obtain ⟨u,v,t⟩ := (test q).mp d
  exact (equivalence ..).mpr (Prod.ext (complete_early j f u v)
    ((Khar.equivalence ..).mp (m.2 _ t)))


theorem identifiable (p : Policy) :
    (∃ xs, Forces p xs) ↔ Observable p :=
  ⟨fun ⟨_,k⟩ => ceiling ((product k.1).mp k).2,
   fun h => let ⟨_,j,_⟩ := attainable p h; ⟨_,j⟩⟩

theorem sixteen :
    (forty.filter fun s => s.2.overlap == .hiss || s.2.overlap == .bothHiss).length = 16 := by
  decide +kernel


def identifiableClasses :=
  forty.filter fun s => s.2.overlap == .hiss || s.2.overlap == .bothHiss

theorem exact_count (s : Signature) :
    identifiableClasses.length = 16 ∧
      (s ∈ identifiableClasses ↔ ∃ xs, Forces (realize s) xs) := by
  refine ⟨sixteen,?_⟩
  rw [identifiable,identifiableClasses,List.mem_filter,and_iff_right (complete s)]
  simp [Observable,realize,realized,Maximal]

end Panini.Whole.Khar.Edge
