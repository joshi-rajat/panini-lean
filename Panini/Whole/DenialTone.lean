import Panini.Whole.BenefitName
import Panini.Whole.Residence
import Panini.Whole.Lyap
import Panini.Certified.CompoundSuffixes
import Panini.Certified.Coordination
import Panini.Certified.FirstAccent
import Panini.Certified.FinalAccent
import Panini.Certified.PitchExceptions

/-!
# A nañ compound with a secondary derivative as its second member

The input gives a paraphrase for the derivative, two outer case slots,
the semantic link(s) and the scope of negation. We follow just the joined
branch of 2.2.6, and only the derivative branch of the inner construction.
The grammatical particle has one accented vowel. Its ordinary 6.2.2
retention loses to the property-denial prescriptions 6.2.155–156.
The two prescriptions can agree. Both grounds are then recorded and
there is still only one contour. The negative boundary uses the existing
6.3.73–74 operation from Lyap. Deletion and augment preserve vowel count.

The lexical interface gives the two transcriptions of each right stem
and its unadjusted base and marked suffix. These are lexical data, not a
productive derivation of the segmental changes. We compare benefit from
vatsa, danta or apūpa, anatomical location from danta or karṇa, and
purpose from pāda. All other lexical routes, including homophones, are
outside this fragment. The benefit paraphrase is already connected as in
BenefitName. The anatomical and purpose branches check their own links.
No inference of sense from spelling, other pitch exceptions, inflection,
or dependent recitation tones. The output gives IAST boundary pieces
and the primary contour in vowel order.

Kāśikā on 2.2.6 and 6.2.2, 155–156, especially avatsīya, adantya,
akarṇya, the 'other than' reading and the purpose counterexample apādya.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
Nyāsa on 6.2.156 explicitly traces the water for the feet to 5.4.25.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.156.htm
See 4.3.53,55 for anatomical location, 5.1.4–6,20 for apūpya,
apūpīya and dantya, and 6.3.73–74 for the left and right edits.
The paired negative apūpa tests are constructed from these readings.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
-/

namespace Panini.Whole.DenialTone

open Certified Batch
open Exchange (EarlyAffix)
open FirstAccent (Contour high Preserved AtEnd)

/-- These are possible lexical realizations, never part of a request. -/
inductive Stem where
  | vatsiya | dantya | karnya | padya | apupya | apupiya
  deriving DecidableEq

def Stem.base : Stem → String
  | .vatsiya => "vatsa"
  | .dantya => "danta"
  | .karnya => "karṇa"
  | .padya => "pāda"
  | .apupya | .apupiya => "apūpa"

def Stem.mark : Stem → EarlyAffix
  | .vatsiya | .apupiya => .cha
  | _ => .yat

def Stem.key : Stem → String
  | .vatsiya => "vatsīya"
  | .dantya => "dantya"
  | .karnya => "karṇya"
  | .padya => "pādya"
  | .apupya => "apūpya"
  | .apupiya => "apūpīya"

def Stem.slp : Stem → String
  | .vatsiya => "vatsIya"
  | .dantya => "dantya"
  | .karnya => "karRya"
  | .padya => "pAdya"
  | .apupya => "apUpya"
  | .apupiya => "apUpIya"

def Stem.size (w : Stem) := B143.vowels w.slp

theorem nonempty (w : Stem) : 0 < w.size := by cases w <;> decide

inductive Sense where
  | benefit | location | purpose
  deriving DecidableEq

inductive Scope where
  | property | difference
  deriving DecidableEq

inductive Source where
  | benefit (key : String) (role : B097.Vibhakti)
  | location (site : Residence.Input)
  | purpose (key : String) (target thing : Nat) (role : PrefixMeanings.CaseRole)
      (facts : List PrefixMeanings.Fact)

def Source.key : Source → String
  | .benefit k _ | .purpose k .. => k
  | .location x => x.site.stem

def Source.sense : Source → Sense
  | .benefit .. => .benefit
  | .location .. => .location
  | .purpose .. => .purpose

structure Input where
  source : Source
  scope : Scope
  first : Coordination.Word
  rightId : Nat
  rightCase : Option B023.Vibhakti
  edges : List (Nat × Nat)

def pair (x : Input) (w : Stem) : Coordination.Pair :=
  ⟨x.first,⟨x.rightId,w.key,x.rightCase⟩,x.edges⟩

def joinable (x : Input) (w : Stem) :=
  Coordination.negateStep ⟨pair x w,.join .tatpurusa [x.first.id,x.rightId]⟩

def Linked (x : Input) : Prop :=
  x.first.id ≠ x.rightId ∧ (∃ c, x.first.vibhakti = some c) ∧
    (∃ c, x.rightCase = some c) ∧
    ((x.first.id,x.rightId) ∈ x.edges ∨ (x.rightId,x.first.id) ∈ x.edges) ∧
    x.first.key = "nañ"

theorem joinable_iff (x : Input) (w : Stem) : joinable x w = true ↔ Linked x := by
  simp [joinable, Coordination.exactNegative.iff_spec, Coordination.negativeSpec,
    Coordination.Supported, Coordination.Choice, Coordination.Pair.ids, pair, Linked, and_assoc]

/-- The outer case belongs to the *derived* word. The inner source case
and any referent identifiers belong to the paraphrase of that word. -/
def earlier (s : Source) (w : Stem) : Bool :=
  w.base == s.key && match s with
  | .benefit k c =>
    ["vatsa","danta","apūpa"].contains k &&
    (BenefitName.derive.outputs {key := k, source := c, sense := .benefit}).contains
      ((k,false),w.mark)
  | .location x =>
    ["danta","karṇa"].contains x.site.stem && x.site.body == .part &&
    x.site.sense == .presence && w.mark == .yat &&
    (Residence.grammar.outputs x).contains (RegionalSense.attach x.site .yat)
  | .purpose k t b c fs =>
    k == "pāda" && w.mark == .yat &&
    CompoundSuffixes.purpose ⟨k,t,b,c,fs,.add k "yat"⟩

def Licensed (s : Source) (w : Stem) : Prop :=
  w.base = s.key ∧ match s with
  | .benefit k c =>
    (k = "vatsa" ∨ k = "danta" ∨ k = "apūpa") ∧
    BenefitName.Derives {key := k,source := c,sense := .benefit} ((k,false),w.mark)
  | .location x =>
    (x.site.stem = "danta" ∨ x.site.stem = "karṇa") ∧ x.site.body = .part ∧
    x.site.sense = .presence ∧ w.mark = .yat ∧
    Residence.Licensed x (RegionalSense.attach x.site .yat)
  | .purpose k t b c fs =>
    k = "pāda" ∧ w.mark = .yat ∧ c = .dative ∧ .forUseOf b t ∈ fs

theorem earlier_iff (s : Source) (w : Stem) : earlier s w = true ↔ Licensed s w := by
  cases s with
  | benefit k c =>
    simp [earlier, Licensed, BenefitName.complete, and_assoc]
  | location x =>
    simp [earlier, Licensed, Residence.complete, and_assoc]
  | purpose k t b c fs =>
    by_cases h : k = "pāda" <;>
      simp [earlier, Licensed, CompoundSuffixes.exactPurpose.iff_spec,
        CompoundSuffixes.purposeSpec, h, and_assoc]

/-- The index is only a search optimization. No membership assumption
about it occurs in the independent derivation relation. -/
def candidates (k : String) : List Stem :=
  if k = "apūpa" then [.apupya,.apupiya]
  else if k = "vatsa" then [.vatsiya]
  else if k = "danta" then [.dantya]
  else if k = "karṇa" then [.karnya]
  else if k = "pāda" then [.padya]
  else []

private theorem covered (s : Source) (w : Stem) (h : Licensed s w) :
    w ∈ candidates s.key := by
  rw [← h.1]
  cases w <;> decide

def members (x : Input) :=
  (candidates x.source.key).filter fun w => earlier x.source w && joinable x w

theorem members_iff (x : Input) (w : Stem) :
    w ∈ members x ↔ Licensed x.source w ∧ Linked x := by
  simp only [members,List.mem_filter,Bool.and_eq_true,earlier_iff,joinable_iff]
  exact ⟨And.right, fun h => ⟨covered _ _ h.1,h⟩⟩

structure Middle where
  sense : Sense
  scope : Scope
  stem : Stem
  deriving DecidableEq

def handoff (x : Input) (w : Stem) : Middle := ⟨x.source.sense,x.scope,w⟩

def Domain (x : Input) := Linked x ∧ ∃ w, Licensed x.source w

def compound : Pass Input Stem Middle where
  accepts := Domain
  allows x w m := Licensed x.source w ∧ Linked x ∧ m = handoff x w
  run x := (members x).map fun w => (w,handoff x w)
  checked := by
    intro x w m
    simp only [List.mem_map,Prod.mk.injEq,members_iff]
    constructor
    · rintro ⟨_,⟨g,p⟩,rfl,rfl⟩
      exact ⟨g,p,rfl⟩
    · rintro ⟨g,p,rfl⟩
      exact ⟨w,⟨g,p⟩,rfl,rfl⟩
  progress := by
    intro x
    exact ⟨fun ⟨p,w,h⟩ => ⟨w,_,h,p,rfl⟩,fun ⟨w,_,h,p,_⟩ => ⟨p,w,h⟩⟩

/-! ## Competition on the same vowel tier

The proposed final peak is projected into both local representations.
The first-member proposal is tested separately and loses exactly when
one of the later prescriptions applies. -/

def initial (w : Stem) : Contour := high :: List.replicate w.size none
def finalPeak (w : Stem) : Contour := List.replicate w.size none ++ [high]

def firstTrial (w : Stem) : FirstAccent.Query :=
  ⟨{first := "nañ", second := w.key},[high],w.size,initial w⟩

def retain (w : Stem) := FirstAccent.run FirstAccent.firstClasses .retain (firstTrial w)

theorem retain_ok (w : Stem) : retain w = true := by
  rw [retain,FirstAccent.exactFirstClasses.iff_spec]
  simp [FirstAccent.FirstClasses,FirstAccent.Tat,firstTrial,FirstAccent.Event,
    FirstAccent.Realizes,Preserved,FirstAccent.low_iff,high,initial]

def pitch : Option B134.Pitch → FinalAccent.Pitch
  | none => .low
  | some .udatta => .high
  | some .svarita => .svarita

def tone : Option B134.Pitch → B132.Tone
  | none => .low
  | some .udatta => .udatta
  | some .svarita => .svarita

/-- The right lexical contour is immaterial to this instruction. Its
slot count, reconstructed from the actual spelling, is essential. -/
def benefitTrial (m : Middle) : FinalAccent.Query :=
  ⟨{left := ⟨"nañ",{lexical := .high},[]⟩,
    right := ⟨m.stem.key,{lexical := .low},
      List.replicate (m.stem.size - 1) {lexical := .low}⟩,
    kind := .tatpurusa,
    taddhita := some (if m.sense = .benefit then .beneficial else .other),
    negation := if m.scope = .property then .property else .distinctness},
    (finalPeak m.stem).map pitch⟩

def suffixTrial (m : Middle) : PitchExceptions.Ask :=
  ⟨{left := "naY", first := "a", right := m.stem.slp,
    formation := if m.stem.mark = .yat then .secondaryYat else .other,
    negation := if m.scope = .property then .property else .difference,
    purpose := m.sense == .purpose},
    (finalPeak m.stem).map tone⟩

def benefitHigh (m : Middle) :=
  FinalAccent.run .rightLast FinalAccent.denial (benefitTrial m)

def suffixHigh (m : Middle) := PitchExceptions.negativeYa (suffixTrial m)

def BenefitGround (m : Middle) := m.scope = .property ∧ m.sense = .benefit
def YatGround (m : Middle) :=
  m.scope = .property ∧ m.sense ≠ .purpose ∧ m.stem.mark = .yat

private theorem final_slots (m : Middle) :
    FinalAccent.Pattern .rightLast (benefitTrial m).b (benefitTrial m).tones := by
  rw [FinalAccent.pattern_iff]
  rcases m with ⟨s,n,w⟩
  cases w <;> rfl

private theorem end_slots (m : Middle) : PitchExceptions.EndMember (suffixTrial m) := by
  rcases m with ⟨s,n,w⟩
  have h := nonempty w
  refine ⟨Nat.ne_of_gt h,?_,?_,?_⟩
  · change 0 < 1 + w.size
    omega
  · exact Nat.le_refl _
  · cases w <;> rfl

theorem benefit_iff (m : Middle) : benefitHigh m = true ↔ BenefitGround m := by
  rw [benefitHigh,FinalAccent.exactDenial.iff_spec,FinalAccent.Assign]
  simp only [final_slots,and_true]
  by_cases p : m.scope = .property <;> by_cases b : m.sense = .benefit <;>
    simp [benefitTrial,p,b,BenefitGround]

theorem suffix_iff (m : Middle) : suffixHigh m = true ↔ YatGround m := by
  rw [suffixHigh,PitchExceptions.exactYa.iff_spec,PitchExceptions.NegativeYa]
  simp only [end_slots,and_true]
  by_cases p : m.scope = .property <;> by_cases b : m.stem.mark = .yat <;>
    simp [suffixTrial,p,b,PitchExceptions.Neg,PitchExceptions.Joined,YatGround]

def Shift (m : Middle) := BenefitGround m ∨ YatGround m

def Accent (m : Middle) (z : Contour) :=
  (Shift m ∧ AtEnd [high] m.stem.size z) ∨
  (¬Shift m ∧ Preserved [high] m.stem.size z)

def choose (m : Middle) :=
  if benefitHigh m || suffixHigh m then finalPeak m.stem else initial m.stem

theorem initial_iff (w : Stem) (z : Contour) :
    Preserved [high] w.size z ↔ z = initial w := by
  simp [Preserved,FirstAccent.low_iff,initial]

theorem final_iff (w : Stem) (z : Contour) :
    AtEnd [high] w.size z ↔ z = finalPeak w := by
  simp [AtEnd,FirstAccent.low_iff,finalPeak,Nat.add_comm 1]

theorem choose_iff (m : Middle) (z : Contour) :
    choose m = z ↔ Accent m z := by
  have v : (benefitHigh m || suffixHigh m) = true ↔ Shift m := by
    rw [Bool.or_eq_true,benefit_iff,suffix_iff,Shift]
  simp only [choose,Accent,initial_iff,final_iff]
  split
  · rename_i fired
    rw [and_iff_right (v.mp fired),or_iff_left (fun u => u.1 (v.mp fired))]
    exact eq_comm
  · rename_i absent
    have no := mt v.mpr absent
    rw [or_iff_right (fun u => no u.1),and_iff_right no]
    exact eq_comm

/-- Neither the right-hand element nor the decision bits are supplied
by the request. They are produced after licensing the actual suffix. -/
abbrev Reasons := Bool × Bool
abbrev Output := (String × String) × Contour

def evidence (m : Middle) (t : Reasons) :=
  (t.1 = true ↔ BenefitGround m) ∧ (t.2 = true ↔ YatGround m)

def result (m : Middle) : Output :=
  (Lyap.attach .negative m.stem.key, choose m)

def Recorded (m : Middle) (o : Output) :=
  Lyap.Attached .negative m.stem.key o.1 ∧ Accent m o.2

theorem result_iff (m : Middle) (o : Output) :
    result m = o ↔ Recorded m o := by
  rcases o with ⟨a,z⟩
  simp only [result,Prod.mk.injEq,Lyap.attached_iff,choose_iff,Recorded]

def reasons (m : Middle) : Reasons := (benefitHigh m,suffixHigh m)

theorem reasons_iff (m : Middle) (t : Reasons) : reasons m = t ↔ evidence m t := by
  rcases t with ⟨a,b⟩
  simp only [reasons,Prod.mk.injEq,evidence,← benefit_iff,← suffix_iff]
  have k (l r : Bool) : l = r ↔ (r = true ↔ l = true) := by
    cases l <;> cases r <;> decide
  exact and_congr (k _ _) (k _ _)

def accentuate : Pass Middle Reasons Output where
  accepts _ := True
  allows m t o := evidence m t ∧ Recorded m o
  run m := if retain m.stem then [(reasons m,result m)] else []
  checked := by
    intro m t o
    simp only [retain_ok,if_true,List.mem_singleton,Prod.mk.injEq,
      ← reasons_iff,← result_iff]
    exact and_congr eq_comm eq_comm
  progress := by
    intro m
    exact ⟨fun _ => ⟨_,_,(reasons_iff m _).mp rfl,(result_iff m _).mp rfl⟩,fun _ => trivial⟩

theorem safe : compound.Feeds accentuate := fun _ _ _ _ => trivial

def derive := compound.chain accentuate safe

def Derives (x : Input) (o : Output) :=
  Linked x ∧ ∃ w, Licensed x.source w ∧ Recorded (handoff x w) o

-- connects: Panini.Whole.BenefitName | Panini.Certified.FinalAccent | trace_iff | Track the actual marked benefit derivative into both accent tests on the admitted nañ compound.
-- connects: Panini.Whole.Residence | Panini.Certified.PitchExceptions | trace_iff | Carry a winning anatomical yat into the test for final accent, retaining the distinction from purpose.
theorem trace_iff (x : Input) (w : Stem) (m : Middle) (t : Reasons) (o : Output) :
    ((w,m,t),o) ∈ derive.run x ↔
    Licensed x.source w ∧ Linked x ∧ m = handoff x w ∧ evidence m t ∧ Recorded m o := by
  rw [derive.checked]
  change ((Licensed x.source w ∧ Linked x ∧ m = handoff x w) ∧
    evidence m t ∧ Recorded m o) ↔ _
  simp only [and_assoc]

-- connects: Panini.Certified.Coordination | Panini.Certified.FirstAccent | complete | From compatible case-bearing occurrences to all and only the surviving negative contours and boundary pieces.
-- connects: Panini.Certified.CompoundSuffixes | Panini.Certified.PitchExceptions | complete | Exclude the purpose reading of marked yat when choosing the winning pitch for the realized compound.
theorem complete (x : Input) (o : Output) :
    o ∈ derive.outputs x ↔ Derives x o := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨w,m,t⟩,h⟩
    obtain ⟨g,l,rfl,_,u⟩ := (trace_iff _ _ _ _ _).mp ((derive.checked _ _ _).mpr h)
    exact ⟨l,w,g,u⟩
  · rintro ⟨l,w,g,u⟩
    exact ⟨(w,handoff x w,reasons (handoff x w)),(derive.checked _ _ _).mp
      ((trace_iff _ _ _ _ _).mpr ⟨g,l,rfl,(reasons_iff _ _).mp rfl,u⟩)⟩

/-- For every accepted marked form give its particular continuation,
including the two alternatives for apūpa. -/
theorem continues (x : Input) (w : Stem) (l : Linked x) (g : Licensed x.source w) :
    result (handoff x w) ∈ derive.outputs x :=
  (complete _ _).mpr ⟨l,w,g,(result_iff _ _).mp rfl⟩

theorem progress (x : Input) : derive.outputs x ≠ [] ↔ Domain x := by
  simp only [Pass.outputs,ne_eq,List.map_eq_nil_iff]
  exact (derive.productive x).symm

/-- In the licensed anatomical branch the accent test cannot be
evaded by substituting a homophonous suffix. The proof uses the
mark of the winner, not a fact about the letters of the derivative. -/
theorem shift_iff (x : Input) (w : Stem) (g : Licensed x.source w) :
    Shift (handoff x w) ↔ x.scope = .property ∧ x.source.sense ≠ .purpose := by
  simp only [Shift,BenefitGround,YatGround,handoff]
  cases e : x.source with
  | benefit k c => simp [Source.sense]; exact fun p _ => p
  | purpose k t b c fs => simp [Source.sense]
  | location y =>
    rw [e] at g
    have mark : w.mark = .yat := g.2.2.2.2.1
    simp [Source.sense,mark]

/-- This characterization has no reference to either trial or the
winning history. In particular it holds of *each* output when the
licensed affixes yield stems of different syllable counts. -/
-- connects: Panini.Certified.FirstAccent | Panini.Certified.PitchExceptions | final_survives | Resolve first-member retention versus the two later grounds on all licensed histories, including the purpose veto.
theorem final_survives (x : Input) (o : Output) (h : o ∈ derive.outputs x) :
    o.2.getLast? = some high ↔ x.scope = .property ∧ x.source.sense ≠ .purpose := by
  obtain ⟨_,w,g,_,a⟩ := (complete _ _).mp h
  rw [← shift_iff x w g]
  rcases a with ⟨p,v⟩ | ⟨p,v⟩
  · rw [(final_iff _ _).mp v]
    exact iff_of_true (by change (finalPeak w).getLast? = some high; cases w <;> decide) p
  · rw [(initial_iff _ _).mp v]
    exact iff_of_false (by change (initial w).getLast? ≠ some high; cases w <;> decide) p

/-! Acyclic execution. The search index has at most two entries.
Both embedded grammars are total finite passes. For each surviving
member we do three pitch tests and one boundary operation. -/
theorem bound (x : Input) : (derive.outputs x).length ≤ 2 := by
  rw [derive,Pass.outputs_chain]
  have one (xs : List Middle) :
      (xs.flatMap accentuate.outputs).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      simp [Pass.outputs,accentuate,retain_ok,Nat.add_comm]
  rw [one,Pass.outputs,List.length_map]
  change ((members x).map _).length ≤ 2
  rw [List.length_map]
  refine Nat.le_trans (List.length_filter_le _ (candidates x.source.key)) ?_
  unfold candidates
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  split <;> decide

private def sample (s : Source) (n : Scope := .property) : Input :=
  ⟨s,n,⟨9,"nañ",some .nom⟩,5,some .nom,[(5,9)]⟩

private def tooth : Source := .location {site := {stem := "danta",body := .part}}

theorem distinct_readings :
    derive.outputs (sample tooth) = [(("a","dantya"),[none,none,high])] ∧
    derive.outputs (sample tooth .difference) = [(("a","dantya"),[high,none,none])] ∧
    derive.outputs (sample (.purpose "pāda" 7 3 .dative [.forUseOf 3 7])) =
      [(("a","pādya"),[high,none,none])] ∧
    derive.outputs (sample (.purpose "pāda" 7 3 .dative [.forUseOf 7 3])) = [] := by
  decide

theorem benefit_witness :
    derive.outputs (sample (.benefit "vatsa" .dat)) =
      [(("a","vatsīya"),[none,none,none,high])] ∧
    derive.outputs (sample (.benefit "vatsa" .gen)) = [] ∧
    derive.outputs {sample (.benefit "vatsa" .dat) with edges := []} = [] ∧
    derive.outputs {sample (.benefit "vatsa" .dat) with rightCase := none} = [] := by
  decide

/-- The same surface dantya can retain two different histories. There
is no duplicated pronunciation when both grounds grant the final peak. -/
theorem converging :
    derive.run (sample (.benefit "danta" .dat)) =
      [((.dantya,⟨.benefit,.property,.dantya⟩,(true,true)),
        (("a","dantya"),[none,none,high]))] ∧
    derive.run (sample tooth) =
      [((.dantya,⟨.location,.property,.dantya⟩,(false,true)),
        (("a","dantya"),[none,none,high]))] := by
  constructor <;> rfl

theorem both_alternatives :
    derive.outputs (sample (.benefit "apūpa" .dat)) =
      [(("a","napūpya"),[none,none,none,high]),
       (("a","napūpīya"),[none,none,none,none,high])] ∧
    derive.outputs (sample (.benefit "apūpa" .dat) .difference) =
      [(("a","napūpya"),[high,none,none,none]),
       (("a","napūpīya"),[high,none,none,none,none])] := by
  decide

end Panini.Whole.DenialTone
