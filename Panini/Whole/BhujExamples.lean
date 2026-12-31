import Panini.Whole.BhujRead

/-!
# Cited readings and a family of sharp witnesses

The contrived chains realize the product bound and exercise the reader.
They do not supply evidence for naturalness of long strings.
-/

namespace Panini.Whole.Bhuj

def journey (t : Nat) : Main :=
  {book := ⟨[entry .eat],[entry .drink,vraj]⟩,party := ⟨7,1⟩,
   whenHere := ⟨t,none⟩,now := t}

def episode (a : Act) (t : Nat) : Episode := ⟨a,7,t,t,true⟩

def prior (a : Act) (t : Nat) (d : Bool) : Block :=
  {head := episode a t,tail := if d then [episode a (t+1)] else [],
   tones := [.udatta,.anudatta]}

def exampleOf (a : Act) (d : Bool) : Scene := ⟨journey 2,[prior a 0 d]⟩

theorem examples :
    grammar.outputs (exampleOf .eat false) = ["bhuktvāvrajati"] ∧
    grammar.outputs (exampleOf .drink false) = ["pītvāvrajati"] ∧
    grammar.outputs (exampleOf .eat true) =
      ["bhuktvābhuktvāvrajati","bhojaṃbhojaṃvrajati","bhojaṃbhojav̐vrajati",
       "bhojambhojaṃvrajati","bhojambhojav̐vrajati"] ∧
    grammar.outputs (exampleOf .drink true) =
      ["pītvāpītvāvrajati","pāyaṃpāyaṃvrajati","pāyaṃpāyav̐vrajati",
       "pāyampāyaṃvrajati","pāyampāyav̐vrajati"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem valid_journey (t : Nat) : Going (journey t) := by
  rw [← moving_iff]
  simp only [admit,Bool.and_eq_true,Certified.Tense.exactPresent.iff_spec]
  exact ⟨⟨⟨rfl,by simp [Certified.Tense.OngoingLaw,Certified.Tense.Present,Certified.Tense.times,
    Certified.Tense.finish,present,journey]⟩,rfl⟩,rfl⟩

theorem valid_prior (a : Act) (t n : Nat) (d : Bool) (h : t + 1 < n) :
    Eligible (journey n) (prior a t d) := by
  have g : entry a ∈ row (journey n).book a := by cases a <;> simp [row,journey]
  have c : Coherent (prior a t d) := by
    cases d <;> simp [Coherent,Linked,events,matchesHead,prior,episode]
  have m : ModeOK (prior a t d) := by
    cases d <;> simp [ModeOK,prior,episode,events]
  refine ⟨g,c,m,?_,?_,?_⟩
  · cases d <;> simp [Before,prior,events,episode,journey] <;> omega
  · simp [prior]
  · simp [prior]

def series (n : Nat) : Scene :=
  ⟨journey (2*n),(List.range n).map fun i => prior .eat (2*i) true⟩

theorem sharp (n : Nat) :
    (grammar.outputs (series n)).Nodup ∧ (grammar.outputs (series n)).length = 5 ^ n := by
  refine ⟨distinct _,(number _).2.trans ?_⟩
  have v : Accepts (series n).main (series n).blocks := by
    refine ⟨valid_journey _,?_⟩
    intro b m
    obtain ⟨i,j,rfl⟩ := List.mem_map.mp m
    have hi := List.mem_range.mp j
    exact valid_prior _ _ _ _ (by omega)
  rw [count,if_pos ((preflight_iff _).mpr v),repetitions,List.filter_eq_self.mpr]
  · simp [series]
  · intro b m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    rfl

end Panini.Whole.Bhuj
