import Panini.Whole.RegionStable

/-!
# What does plurality hide in a territorial derivative?

For a territorial use, an ordinary descent reading cannot compete.
If 2.4.62 applies, every grant loses its suffix. For nonfeminine
territorial Kuru this condition is also necessary for stability.
A high count on the wrong participant does not suffice.
-/

namespace Panini.Whole.RegionOrder
open RegionClan Certified

theorem distinct {x : Request} {g : Route} (t : Territorial x) (f : Fits x g) :
    g ≠ .ordinary := by
  intro h
  subst g
  have o : Ordinary x := f
  rcases t.1.2 with ⟨_, yes⟩ | ⟨king,_⟩
  · have e : x.site.ksatriya = true := yes
    simp [o.2.1] at e
  · have e : x.site.frame.sense = .possession := king
    simp [o.2.2.2.2.2.2] at e

theorem collapses {x : Request} (t : Territorial x) (p : OwnPlural x) : Stable x := by
  rw [stable_iff]
  intro _ a b ha hb
  exact .inl ⟨.inr ⟨distinct t ha,p⟩,.inr ⟨distinct t hb,p⟩⟩

-- connects: Panini.Whole.RegionOrder | Panini.Whole.RegionClan | erased | Every ordering returns exactly the bare sequence if the counted head itself triggers territorial plural loss.
theorem erased {x : Request} (t : Territorial x) (p : OwnPlural x)
    {l : List Route} (h : l.Perm order) : observe x l = some (bare x) := by
  have d : Domain x := ⟨by have := p.1; omega,.inr t⟩
  obtain ⟨a,f⟩ := Option.isSome_iff_exists.mp ((same_domain x h).mpr d)
  have u := (valid f).2
  have loss : Drop x a := .inr ⟨distinct t u,p⟩
  rw [observe,f]
  change some (edit x a).2 = _
  simp [edit,(erase_iff u).mpr loss]

theorem kuru_iff {x : Request} (t : Territorial x) (k : x.stem = "kuru")
    (n : 0 < x.number) (sex : x.gender ≠ .fem) : Stable x ↔ OwnPlural x := by
  refine ⟨fun s => ?_,collapses t⟩
  have h := (stable_iff x).mp s n .country .kuru
    ⟨t.1,t.2,rfl,rfl,rfl⟩ (kuru_wins k n t).2.1
  rcases h with ⟨_,a⟩ | ⟨_,_,e⟩
  · simpa [Drop,LocalLoss,authority,sex] using a
  · contradiction

def kurus (count target : Nat) : Request :=
  {site := {frame := {stem := "kuru"}, ksatriya := true,
            sounds := [.consonant "k",.vowel "u",.consonant "r",.vowel "u"]},
   landNames := ["kuru"], number := count, counted := target, following := ["jas"]}

def first (g : Route) := g :: order.erase g

theorem priority (g : Route) : (first g).Perm order :=
  (List.perm_cons_erase (member g)).symm

def readings (target : Nat) :=
  [.country,.magadha,.kuru].map fun g => observe (kurus 3 target) (first g)

theorem control :
    options (kurus 3 2) = [.kuru,.magadha,.country] ∧
    readings 2 = List.replicate 3 (some ["kuru","jas"]) ∧
    readings 5 = [some ["kuru","añ","jas"],some ["kuru","aṇ","jas"],
      some ["kuru","ṇya","jas"]] ∧
    constant (kurus 3 2) = true ∧ constant (kurus 3 5) = false := by decide +kernel

end Panini.Whole.RegionOrder
