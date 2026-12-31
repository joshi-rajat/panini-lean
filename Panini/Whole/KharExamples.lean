import Panini.Whole.KharSix

/-!
# The unresolved 35/36 overlap as a pair of explicit readings

Default to retaining visarga at a hard sound followed by a
sibilant, even if the first sound is itself a sibilant. Compare
the interpretation that instead allows the options of 36 at that
overlap. Neither ranking claims to settle the Sanskrit question.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.36.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.37.htm
-/

namespace Panini.Whole.Khar.Edge
open Batch

def standard : Policy := ⟨Ru.chosen,tie⟩
def alternate : Policy := ⟨Ru.chosen,representative ⟨.bothHiss,true⟩⟩

def DoubleHiss (i : Ru.Site) := ∃ j, next i = some j ∧ j.cls = .hiss ∧ j.cluster = true


theorem contrast (i : Ru.Site) :
    (grammar standard).outputs i ≠ (grammar alternate).outputs i ↔ DoubleHiss i := by
  cases h : next i with
  | none => simp [ordinary _ h,DoubleHiss,h,standard,alternate]
  | some j =>
    rw [ne_eq,after _ _ h,tests]
    have d : DoubleHiss i ↔ j.cls = .hiss ∧ j.cluster = true := by
      constructor
      · rintro ⟨v,k,t⟩
        obtain rfl := Option.some.inj (h.symm.trans k)
        exact t
      · exact fun q => ⟨j,h,q⟩
    simp only [d,question,
      show behavior standard.late = ⟨.bothCluster,true⟩ from rfl,
      show behavior alternate.late = ⟨.bothHiss,true⟩ from rfl]
    cases j.cls <;> cases j.cluster <;> decide

theorem contained (i : Ru.Site) :
    (grammar standard).outputs i ⊆ (grammar alternate).outputs i := by
  cases h : next i with
  | none =>
    rw [ordinary _ h,ordinary _ h]
    exact List.Subset.refl _
  | some j =>
    rw [hard _ h,hard _ h]
    exact List.map_subset _ (includes standard.late j)

theorem never (xs : Ru.Data) (h : Fits standard xs) : Fits alternate xs ∧ ¬ Forces standard xs := by
  refine ⟨fun i w k => contained i (h _ _ k),?_⟩
  intro f
  have m := ceiling ((product f.1).mp f).2
  change Overlap.bothCluster = .hiss ∨ Overlap.bothCluster = .bothHiss at m
  rcases m with v|v <;> contradiction

def say (b : String) (xs : B126.Form) :=
  (grammar standard).outputs {body := b,right := xs}

theorem examples :
    say "vṛkṣ" [.p .k,.p .a,.p .r,.p .o,.p .t,.p .i] = ["vṛkṣaḥkaroti","vṛkṣaẖkaroti"] ∧
    say "vṛkṣ" [.p .p,.p .a,.p .c,.p .a,.p .t,.p .i] = ["vṛkṣaḥpacati","vṛkṣaḫpacati"] ∧
    say "vṛkṣ" [.p .«ś»,.p .e,.p .t,.p .e] = ["vṛkṣaḥśete","vṛkṣaśśete"] ∧
    say "vṛkṣ" [.p .«ṣ»,.p .a,.p .«ṇ»,.p .«ḍ»,.p .e] = ["vṛkṣaḥṣaṇḍe","vṛkṣaṣṣaṇḍe"] ∧
    say "puruṣ" [.p .k,.p .«ṣ»,.p .u,.p .r,.p .a,.p .m] = ["puruṣaḥkṣuram"] ∧
    say "vṛkṣ" [.p .t,.p .a,.p .r,.p .a,.p .t,.p .i] = ["vṛkṣastarati"] := by
  decide +kernel

end Panini.Whole.Khar.Edge
