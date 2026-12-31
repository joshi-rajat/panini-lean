import Panini.Whole.Object
import Panini.Whole.AccGen
import Panini.Certified.Genitives

/-!
# Three competing prescriptions for div

For an unexpressed object of transactional div the genitive has two
qualifications. A preverb opens the accusative. A Brāhmaṇa analysis
without a preverb instead requires it. This concerns case selection.
All subsequent spellings use the project's ordinary unaccented noun
paradigms, even when testing a register-sensitive selection rule.
-/

namespace Panini.Whole.Cases.Test
open Batch
open B063 (Case Count)
variable {I : Type}

theorem priority (p q : Test I) (v : I) (n : Count) (c : Case) :
    (p.overrides q).allows (canonical v n c) ↔
      p.allows (canonical v n c) ∨
      ((∀ i, ¬p.allows (canonical v n i)) ∧ q.allows (canonical v n c)) := by
  exact ⟨fun h => h.imp And.right id,fun h => h.imp (fun a => ⟨⟨c,a⟩,a⟩) id⟩

end Panini.Whole.Cases.Test

namespace Panini.Whole.Stake
open Batch Cases Certified Genitives
open B063 (Case Count)

def ordinary := localRule exactStake
def optional := localRule exactPrefixed
def required := localRule exactBrahmana

def test := required.overrides (optional.overrides ordinary)

def Opens (f : Frame) := f.preverbs ≠ [] ∨ f.text = .brahmana
def Keeps (f : Frame) := f.preverbs ≠ [] ∨ f.text ≠ .brahmana

def Choice (f : Frame) (c : Case) :=
  DivObject f ∧ ((c = .gen ∧ Keeps f) ∨ (c = .acc ∧ Opens f))

theorem plain (f : Frame) (n : Count) (c : Case) :
    ordinary.allows (canonical f n c) ↔ DivObject f ∧ c = .gen := by
  simp only [ordinary,localRule,stakeSpec,reads_iff]
  rfl

theorem option (f : Frame) (n : Count) (c : Case) :
    optional.allows (canonical f n c) ↔
      DivObject f ∧ f.preverbs ≠ [] ∧ (c = .gen ∨ c = .acc) := by
  simp only [optional,localRule,prefixedSpec,reads_iff]
  change (DivObject f ∧ (∃ x, x ∈ f.preverbs) ∧ _) ↔ _
  cases f.preverbs <;> simp

theorem instead (f : Frame) (n : Count) (c : Case) :
    required.allows (canonical f n c) ↔
      DivObject f ∧ f.preverbs = [] ∧ f.text = .brahmana ∧ c = .acc := by
  simp only [required,localRule,brahmanaSpec,reads_iff]
  rfl

theorem preverb (f : Frame) (n : Count) (c : Case) :
    (optional.overrides ordinary).allows (canonical f n c) ↔
      DivObject f ∧ (c = .gen ∨ (c = .acc ∧ f.preverbs ≠ [])) := by
  simp only [Test.priority,plain,option]
  by_cases a : DivObject f <;> by_cases b : f.preverbs = [] <;> simp [a,b]
  exact fun h => ((h .acc).2 rfl).elim

-- coverage: 2.3.58 | choice | Transactional div still requires the object construal when an exception is available.
-- coverage: 2.3.59 | choice | Every nonempty preverb list permits both rows even with the Brāhmaṇa flag.
-- coverage: 2.3.60 | choice | Without a preverb the Brāhmaṇa condition removes the entire genitive choice.
theorem choice (f : Frame) (n : Count) (c : Case) :
    test.allows (canonical f n c) ↔ Choice f c := by
  rw [test,Test.priority]
  simp only [instead,preverb,Choice,Keeps,Opens]
  by_cases a : DivObject f <;> by_cases b : f.preverbs = [] <;>
    by_cases k : f.text = .brahmana <;> simp [a,b,k]

theorem possible (f : Frame) (n : Count) :
    (∃ c, test.allows (canonical f n c)) ↔ DivObject f := by
  simp only [choice,Choice]
  constructor
  · exact fun ⟨_,a,_⟩ => a
  · intro a
    by_cases e : f.text = .brahmana
    · exact ⟨.acc,a,.inr ⟨rfl,.inr e⟩⟩
    · exact ⟨.gen,a,.inl ⟨rfl,.inr e⟩⟩


open Nouns

theorem permits (f : Frame) (n : Count) (c : Case) :
    test.plan.permits f n c ↔ Choice f c := choice ..

theorem ready (s : Bool) (i : Context Frame) :
    (grammar test.plan s).run i ≠ [] ↔
      i.noun.Available ∧ 0 < i.count ∧ DivObject i.facts := by
  rw [total,Valid,Alternating.has_number]
  apply and_congr_right'
  constructor
  · rintro ⟨n,c,h,m⟩
    exact ⟨⟨n,h⟩,(possible i.facts n).mp ⟨c,m⟩⟩
  · rintro ⟨⟨n,h⟩,k⟩
    obtain ⟨c,e⟩ := (possible i.facts n).mpr k
    exact ⟨n,c,h,e⟩

def Realized (s : Bool) (f : Frame) (e : Entry) (k : Nat) (c : Case) (w : String) :=
  ∃ n x h, (((c,n),x,h),w) ∈ (grammar test.plan s).run ⟨f,e,k⟩

-- connects: Panini.Whole.Object | Panini.Whole.Context | surface | Settle the mandatory and optional exceptions before deriving all noun spellings at the given count.
theorem surface (s : Bool) (f : Frame) (e : Entry) (k : Nat) (c : Case) (w : String) :
    Realized s f e k c w ↔ Choice f c ∧ w ∈ (inflect s).outputs ⟨e,c,k⟩ := by
  simp only [Realized,inverse,read_iff,permits,Nouns.reverse]
  exact ⟨fun ⟨n,h,p,q⟩ => ⟨q,n,h,p⟩,fun ⟨q,n,h,p⟩ => ⟨n,h,p,q⟩⟩

theorem outputs (s : Bool) (f : Frame) (e : Entry) (k : Nat) (w : String) :
    w ∈ (grammar test.plan s).outputs ⟨f,e,k⟩ ↔
      ∃ c, Choice f c ∧ w ∈ (inflect s).outputs ⟨e,c,k⟩ := by
  simp only [← surface]
  simp only [Realized,Pass.outputs,List.mem_map]
  constructor
  · rintro ⟨⟨⟨⟨c,n⟩,x,h⟩,_⟩,m,rfl⟩
    exact ⟨c,n,x,h,m⟩
  · rintro ⟨c,n,x,h,m⟩
    exact ⟨(((c,n),x,h),w),m,rfl⟩

theorem genitive (f : Frame) : Choice f .gen ↔ DivObject f ∧ Keeps f := by simp [Choice]
theorem accusative (f : Frame) : Choice f .acc ↔ DivObject f ∧ Opens f := by simp [Choice]

theorem both (f : Frame) :
    Choice f .gen ∧ Choice f .acc ↔ DivObject f ∧ f.preverbs ≠ [] := by
  rw [genitive,accusative]
  by_cases k : f.preverbs = [] <;> by_cases a : f.text = .brahmana <;> simp [Keeps,Opens,k,a]

end Panini.Whole.Stake
