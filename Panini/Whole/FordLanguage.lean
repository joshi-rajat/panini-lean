import Panini.Whole.FordJoined
import Panini.Whole.FordCatalog
import Panini.Whole.FordSchools

/-!
# Observing all the spellings without their intended meanings

The setting of 3.3.120 is fixed throughout an observation. We compare
what a listener could infer when the lexical analyses are not fixed
in advance. The same finite list of strict witnesses suffices under
both readings, for every admissible event. A separate parameter sets
the two recitation choices of FordSchools.

We stay inside the three matup subjects and short-a-initial objects of
FordJoined. The observation records the entire connected spelling.
The initial short vowel assumption is checked against *all* candidates
in the restricted inventory. Arbitrary IAST strings require a different
parser. No prosodic inference or attestation is intended.
-/

namespace Panini.Whole.FordLanguage
open FordCatalog (Origin catalog)
open FordSchools (Policy)
open ToolRivals (Input)
open FordSight (Good Event)

def license (b : Bool) (xs : List Input) (e : Event) (p : Policy) :=
  (FordJoined.run b xs e).filter fun z => FordSchools.check p (FordSchools.observe e.evidence.item z)

-- connects: Panini.Whole.FordJoined | Panini.Whole.FordSchools | exact | Fix a single availability of shortened hiatus and doubling throughout a continuous reading.
theorem exact (b : Bool) (xs : List Input) (e : Event) (p : Policy) (z : String) :
    z ∈ license b xs e p ↔ Good e ∧
      ∃ q, q ++ "a" ∈ FordScene.stems b xs ∧ FordSchools.Derives p e.evidence.item q z := by
  rw [license,List.mem_filter,FordJoined.recovered]
  simp only [FordJoined.Recover,FordContact.reader,← FordSchools.run_iff,
    FordSchools.run,List.mem_filter]
  exact ⟨fun ⟨⟨g,q,j,k⟩,d⟩ => ⟨g,q,k,j,d⟩,fun ⟨g,q,k,j,d⟩ => ⟨⟨g,q,j,k⟩,d⟩⟩

def witnesses := FordCatalog.fixed.map fun e => FordCatalog.witness e.2

theorem supports (b : Bool) (s : String) : s ∈ FordScene.stems b witnesses ↔ s ∈ catalog := by
  rw [FordScene.selection]
  constructor
  · rintro ⟨x,_,h⟩
    exact (FordCatalog.image_iff b s).mpr ⟨x,h⟩
  · intro h
    obtain ⟨⟨t,o⟩,m,r⟩ := List.mem_map.mp ((Unknown.mem_unique ..).mp h)
    change t = s at r
    subst t
    have j : (s,o) ∈ FordCatalog.rows b := List.mem_append_right _ m
    have k := List.all_eq_true.mp (FordCatalog.checked b) (s,o) j
    simp only [FordCatalog.verified,Bool.and_eq_true,FordCatalog.tests_iff] at k
    exact ⟨_,List.mem_map.mpr ⟨(s,o),m,rfl⟩,(FordCatalog.licenses_iff ..).mpr ⟨_,k.2⟩⟩

/-- Even the *same* list of analyses can cover all possible outputs
when those analyses can be chosen after hearing the words. -/
theorem closure (b c : Bool) (e : Event) (p : Policy) (z : String) :
    (∃ xs, z ∈ license b xs e p) ↔ z ∈ license c witnesses e p := by
  simp only [exact,supports]
  constructor
  · rintro ⟨xs,g,q,m,d⟩
    obtain ⟨x,_,k⟩ := (FordScene.selection ..).mp m
    exact ⟨g,q,(FordCatalog.image_iff b _).mpr ⟨x,k⟩,d⟩
  · rintro ⟨g,q,m,d⟩
    exact ⟨witnesses,g,q,(supports ..).mpr m,d⟩

def bases := ["adhyāy","avatār","avastār"]

theorem initial (q : String) :
    (q ++ "a" ∈ catalog ∧ (q ++ "am").data.head? = some 'a') ↔ q ∈ bases := by
  have ends : ∀ s ∈ catalog, s.data.head? = some 'a' →
      s ∈ bases.map (· ++ "a") := by
    rw [FordCatalog.inventory.1]
    decide +kernel
  constructor
  · rintro ⟨m,h⟩
    have t : (q ++ "a").data.head? = some 'a' := by
      cases q with
      | mk cs => cases cs <;> exact h
    obtain ⟨r,k,a⟩ := List.mem_map.mp (ends _ m t)
    have e := congrArg String.data a
    simp only [String.data_append] at e
    exact (String.ext (List.append_cancel_right e)) ▸ k
  · have c : ∀ b ∈ bases, b ++ "a" ∈ catalog ∧ (b ++ "am").data.head? = some 'a' := by
      rw [FordCatalog.inventory.1]
      decide +kernel
    exact c q

theorem onset {q : String} (h : q ∈ bases) :
    q.data.take 2 = ['a','d'] ∨ q.data.take 2 = ['a','v'] := by
  simp [bases] at h
  rcases h with rfl|rfl|rfl <;> decide +kernel

def words (p : Policy) (i : Gomati.Item) :=
  bases.flatMap fun q => FordSchools.run p i q

theorem fixed (b : Bool) (p : Policy) (e : Event) (z : String) :
    z ∈ license b witnesses e p ↔ Good e ∧ z ∈ words p e.evidence.item := by
  simp only [exact,supports,words,List.mem_flatMap,FordSchools.run_iff]
  apply and_congr_right
  intro _
  exact ⟨fun ⟨q,h,d⟩ => ⟨q,(initial _).mp ⟨h,d.1⟩,d⟩,
    fun ⟨q,h,d⟩ => ⟨q,((initial _).mpr h).1,d⟩⟩

def language (p : Policy) :=
  [Gomati.Item.cow,.tree,.barley].flatMap (words p)

theorem language_iff (b : Bool) (p : Policy) (z : String) :
    z ∈ language p ↔ ∃ e xs, z ∈ license b xs e p := by
  simp only [language,List.mem_flatMap,closure b false,fixed]
  constructor
  · rintro ⟨i,_,m⟩
    have g : Good (FordSight.sample i) := by
      cases i <;> simp [Good,FordSight.sample,Gomati.Holds,Gomati.sample,Certified.Tense.Present,
        PresentGrade.sample] <;> decide +kernel
    exact ⟨_,g,m⟩
  · rintro ⟨e,_,m⟩
    exact ⟨e.evidence.item,by cases e.evidence.item <;> decide,m⟩

def pooled : Policy := ⟨true,.unrestricted⟩

theorem observations : (language pooled).Nodup ∧ (language pooled).length = 54 := by
  decide +kernel

theorem linked (d : Batch.B200.Doubling) :
    (language (FordSchools.linked d)).Nodup ∧
      (language (FordSchools.linked d)).length = 36 := by
  cases d <;> decide +kernel

end Panini.Whole.FordLanguage
