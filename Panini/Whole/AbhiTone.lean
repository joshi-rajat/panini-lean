import Panini.Whole.Pass
import Panini.Whole.PrefixStack
import Panini.Certified.Coordination
import Panini.Certified.FirstAccent
import Panini.Certified.PitchExceptions
import Panini.Derivation.RecitedAccent

/-!
# The split after mukha and the two readings of hala

Use the **prādi tatpuruṣa** analysis only. In particular, apa indicating
exclusion is a negative control here. Its separate avyayībhāva route is
studied in Derivation.SecondMemberAccent. Whole.PrefixTone deals with
other particles and vowel junctions, Whole.FaceTone with bahuvrīhis.

The Kāśikā, Puṣpā edition, 6.2.185–187 gives abhimukhaḥ, apamukhaḥ,
apakukṣiḥ, apasīraḥ and apahalam. Read off the stems and their sole
primary peaks. The commentary names prādi as an analysis at 185 and
187. Nyāsa at 186 gives apagatam mukham on that analysis and explains
why the extension in 187 carries only apa, although both particles
precede mukha in the first pair of rules.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.186.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.187.htm

Monier-Williams s.v. hala includes both a plough and a hindrance.
We read sīranāman extensionally. A hindrance is outside the plough
class even though it has the identical key. The shifted sense of
apahala and non-mukha abhi combinations are conditional predictions.
We do not claim those compounds are attested.
* https://sanskrit.uohyd.ac.in/SKT/MW/314.html

For the relational veto see Kāśikā 1.4.88, 91 and 2.2.18. The
participating nipāta keeps its own pitch by 6.2.2 unless displaced.
We use lexical ápa and abhí, following 6.2.33 and Svaramañjarī,
first pariccheda, under sandhisvara at 8.2.4 (Phiṭ 80–81).
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.90.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.33.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/svaraH/narasimhasUri_svaramanjarI/01_pariccheda1/

Supply the intended nominal sense, token identities and dependencies,
finite occurrences and interpretation of the particle. Assume admissible
lexical combinations apart from the checks below, unchanged consonant
contact, no samāsānta, independent competing accent or further change of
vowel tier. There is no verbal gati route. The result gives the SLP1 stem
and a predicted distinct recitation of its four vowels in one isolated
domain under RecitedAccent's common reading. No outer inflection, phrase
accent or following word. The scan applies 8.4.66 then 1.2.39–40.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.39.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.40.htm
-/

namespace Panini.Whole.AbhiTone

open Batch Certified
open B132 (Pattern Tone)
open Derivation.RecitedAccent (Line)

inductive Prep where
  | abhi | apa
  deriving DecidableEq

def Prep.item : Prep → B017.Particle
  | .abhi => .abhi
  | .apa => .apa

def Prep.slp : Prep → String
  | .abhi => "aBi"
  | .apa => "apa"

inductive Noun where
  | mukha | kuksi | sira | halaTool | halaHindrance
  deriving DecidableEq

def Noun.slp : Noun → String
  | .mukha => "muKa"
  | .kuksi => "kukzi"
  | .sira => "sIra"
  | .halaTool | .halaHindrance => "hala"

def Noun.iast : Noun → String
  | .mukha => "mukha"
  | .kuksi => "kukṣi"
  | .sira => "sīra"
  | .halaTool | .halaHindrance => "hala"

def Noun.plough : Noun → Bool
  | .sira | .halaTool => true
  | _ => false

structure Input where
  pre : Prep
  noun : Noun
  first : Nat
  second : Nat
  links : List (Nat × Nat)
  finite : List Nat := []
  sense : B017.Frame := .other
  reference : Certified.Particles.Reference := .nonSubstantial

def Relational (x : Input) : Prop :=
  (x.pre = .apa ∧ x.sense = .exclusion) ∨
  (x.pre = .abhi ∧ (x.sense = .reference .landmark ∨
    x.sense = .reference .characterization ∨ x.sense = .reference .distribution))

def Domain (x : Input) : Prop :=
  x.first ≠ x.second ∧
  ((x.first,x.second) ∈ x.links ∨ (x.second,x.first) ∈ x.links) ∧
  x.first ∉ x.finite ∧ x.second ∉ x.finite ∧
  x.reference = .nonSubstantial ∧ ¬ Relational x

def governs (x : Input) :=
  let q : Person.Use := ⟨some x.pre.item,x.sense,[.nipata,.kp]⟩
  Person.recognizes .excluding q || Person.recognizes .three q

theorem governs_iff (x : Input) : governs x = true ↔ Relational x := by
  simp only [governs,Bool.or_eq_true,Person.exactExclusion.iff_spec,
    Person.exactAbhi.iff_spec,Person.exclusionSpec,Person.threeSpec,
    Person.dualName,Person.commonReference,Relational]
  cases e : x.pre <;> simp [Prep.item]

/-- No relation to an overt action is required for 1.4.58. -/
def nipata (x : Input) :=
  Stack.registered ⟨0,.other "",false⟩
    {word := Stack.key x.pre.item,reference := x.reference,sense := x.sense}

theorem nipata_iff (x : Input) : nipata x = true ↔ x.reference = .nonSubstantial := by
  rw [nipata,Stack.registered_iff]
  exact and_iff_right (Stack.listed x.pre.item)

def pair (x : Input) : Coordination.Particle :=
  let first : Coordination.Word := ⟨x.first,Stack.key x.pre.item,none⟩
  let second : Coordination.Word := ⟨x.second,x.noun.iast,none⟩
  {context := ⟨⟨first,second,x.links⟩,x.finite⟩
   indeclinables := [], gati := []
   pradi := if nipata x then B015.pradi else []
   karmapravacaniya := if governs x then [x.first] else []}

def joined (x : Input) := Coordination.Plan.join .tatpurusa [x.first,x.second]

theorem form_iff (x : Input) (p : Coordination.Plan) :
    Coordination.particleRun ⟨pair x,p⟩ = true ↔ Domain x ∧ p = joined x := by
  rw [Coordination.exactParticles.iff_spec,Domain,← nipata_iff,← governs_iff]
  cases a : nipata x <;> cases b : governs x <;>
    simp [Coordination.particleSpec,Coordination.Compatible,Coordination.Pair.ids,
      pair,joined,a,b,Stack.listed,and_assoc]

/-! ## Retention and the narrower, later alternatives -/

def original : Prep → Pattern
  | .abhi => [.low,.udatta]
  | .apa => [.udatta,.low]

def kept (f : Prep) : Pattern := original f ++ [.low,.low]
def finalPitch : Pattern := [.low,.low,.low,.udatta]

def translate : Tone → Option B134.Pitch
  | .low => none
  | .udatta => some .udatta
  | .svarita => some .svarita

def ordinary (x : Input) : FirstAccent.Query :=
  ⟨{first := Stack.key x.pre.item,second := x.noun.iast,nipata := nipata x},
   (original x.pre).map translate, B143.vowels x.noun.slp, (kept x.pre).map translate⟩

def retain (x : Input) := FirstAccent.run FirstAccent.firstClasses .retain (ordinary x)

theorem retention (x : Input) (h : Domain x) : retain x = true := by
  rw [retain,FirstAccent.exactFirstClasses.iff_spec]
  have hp := (nipata_iff x).mpr h.2.2.2.2.1
  refine ⟨.inl rfl,?_,?_,?_⟩
  · simp [ordinary,hp]
  · refine ⟨.udatta,?_⟩
    change some B134.Pitch.udatta ∈ (original x.pre).map translate
    cases x.pre <;> decide
  · have hn : B143.vowels x.noun.slp = 2 := by cases x.noun <;> rfl
    exact ⟨[none,none],⟨hn.symm,by simp⟩,List.map_append⟩

def enter (x : Input) := Coordination.particleRun ⟨pair x,joined x⟩ && retain x

theorem enter_iff (x : Input) : enter x = true ↔ Domain x := by
  rw [enter,Bool.and_eq_true,form_iff]
  exact ⟨fun h => h.1.1,fun h => ⟨⟨h,rfl⟩,retention x h⟩⟩

def query (f : Prep) (n : Noun) (t : Pattern) : PitchExceptions.Ask :=
  ⟨{left := f.slp,right := n.slp,kind := .tat,plough := n.plough},t⟩

def special (f : Prep) (n : Noun) (t : Pattern) :=
  let q := query f n t
  PitchExceptions.pair "aBi" "muKa" q || PitchExceptions.pair "apa" "muKa" q ||
    PitchExceptions.moreApa q

def Promoted (f : Prep) (n : Noun) : Prop :=
  n = .mukha ∨ (f = .apa ∧ (n = .kuksi ∨ n = .sira ∨ n = .halaTool))

theorem head_iff (f : Prep) (n : Noun) (t : Pattern) :
    PitchExceptions.EndMember (query f n t) ↔ t = finalPitch := by
  have m : PitchExceptions.middle (query f n t).f = 2 := by cases n <;> rfl
  have s : PitchExceptions.stem (query f n t).f = 4 := by cases f <;> cases n <;> rfl
  have a : PitchExceptions.total (query f n t).f = 4 := by cases f <;> cases n <;> rfl
  simp only [PitchExceptions.EndMember,PitchExceptions.High,m,s,a]
  exact ⟨fun h => h.2.2.2,fun h => ⟨by decide,by decide,by decide,h⟩⟩

theorem special_iff (f : Prep) (n : Noun) (t : Pattern) :
    special f n t = true ↔ Promoted f n ∧ t = finalPitch := by
  simp only [special,Bool.or_eq_true,PitchExceptions.exactAbhi.iff_spec,
    PitchExceptions.exactApa.iff_spec,PitchExceptions.exactMoreApa.iff_spec,
    PitchExceptions.AbhiFace,PitchExceptions.ApaFace,PitchExceptions.MoreApa,head_iff]
  by_cases h : t = finalPitch
  · subst t
    unfold PitchExceptions.At PitchExceptions.Joined Promoted
    cases f <;> cases n <;> decide
  · simp [h]

def choose (f : Prep) (n : Noun) :=
  if special f n finalPitch then finalPitch else kept f

def Primary (f : Prep) (n : Noun) (t : Pattern) : Prop :=
  (Promoted f n ∧ t = finalPitch) ∨ (¬ Promoted f n ∧ t = kept f)

theorem priority (f : Prep) (n : Noun) (t : Pattern) :
    Primary f n t ↔ t = choose f n := by
  by_cases h : Promoted f n <;> simp [Primary,choose,special_iff,h]

theorem conflict (x : Input) (h : Domain x) (p : Promoted x.pre x.noun) :
    retain x = true ∧ choose x.pre x.noun ≠ kept x.pre := by
  refine ⟨retention x h,?_⟩
  rw [choose,if_pos ((special_iff ..).mpr ⟨p,rfl⟩)]
  cases x.pre <;> decide

/-! ## Realization using the vowels of the joined spelling -/

def spell (f : Prep) (n : Noun) := f.slp ++ n.slp

def hear (f : Prep) (n : Noun) (t : Pattern) :=
  (Derivation.RecitedAccent.parse .other (spell f n) t).map
    (Derivation.RecitedAccent.spoken .common)

def finalLine : Line :=
  .distinct [.keep .anudatta,.keep .anudatta,.sannatara,.keep .udatta]

def oldLine : Prep → Line
  | .apa => .distinct [.keep .udatta,.keep .svarita,.level,.level]
  | .abhi => .distinct [.sannatara,.keep .udatta,.keep .svarita,.level]

theorem final_heard (f : Prep) (n : Noun) :
    hear f n finalPitch = some finalLine := by
  cases f <;> cases n <;> decide

theorem retained_heard (f : Prep) (n : Noun) :
    hear f n (kept f) = some (oldLine f) := by
  cases f <;> cases n <;> decide

def Audible (f : Prep) (n : Noun) (l : Line) :=
  (Promoted f n ∧ l = finalLine) ∨ (¬ Promoted f n ∧ l = oldLine f)

theorem transfer (f : Prep) (n : Noun) (l : Line) :
    hear f n (choose f n) = some l ↔ Audible f n l := by
  by_cases h : Promoted f n
  · rw [choose,if_pos ((special_iff ..).mpr ⟨h,rfl⟩),final_heard,Option.some.injEq,eq_comm]
    simp [Audible,h]
  · have b : special f n finalPitch ≠ true := fun k => h ((special_iff ..).mp k).1
    rw [choose,if_neg b,retained_heard,Option.some.injEq,eq_comm]
    simp [Audible,h]

abbrev Trace := Coordination.Plan × Pattern
abbrev Result := String × Line

def Evidence (x : Input) (o : Result) :=
  Domain x ∧ o.1 = x.pre.slp ++ x.noun.slp ∧ Audible x.pre x.noun o.2

def History (x : Input) (t : Trace) (o : Result) :=
  Evidence x o ∧ t.1 = joined x ∧ Primary x.pre x.noun t.2

def run (x : Input) : List (Trace × Result) :=
  if enter x then
    let t := choose x.pre x.noun
    (hear x.pre x.noun t).toList.map fun l => ((joined x,t),(spell x.pre x.noun,l))
  else []

-- connects: Panini.Certified.Person | Panini.Certified.Coordination | complete | The exclusion and reference readings veto the same particle occurrence before its obligatory prādi compound could acquire a pitch.
-- connects: Panini.Whole.PrefixStack | Panini.Certified.FirstAccent | complete | Carry the actual nipāta designation to the retention proposal for the joined nominal pair.
-- connects: Panini.Certified.FirstAccent | Panini.Certified.PitchExceptions | complete | The mukha rules override both lexical peaks but the extension to the plough meaning defeats retention only after apa.
-- connects: Panini.Certified.PitchExceptions | Panini.Derivation.RecitedAccent | complete | The winning primary vowel on the joined stem determines whether a dependent fall and level tail remain in its distinct recitation.
theorem complete (x : Input) (t : Trace) (o : Result) :
    (t,o) ∈ run x ↔ History x t o := by
  rcases t with ⟨p,u⟩
  rcases o with ⟨s,l⟩
  by_cases d : Domain x
  · rw [run,if_pos ((enter_iff x).mpr d)]
    simp [List.mem_map,History,Evidence,d,priority,← transfer,spell,
      and_assoc,and_comm,and_left_comm,eq_comm]
  · simp [run,mt (enter_iff x).mp d,History,Evidence,d]

theorem progress (x : Input) : Domain x ↔ ∃ t o, History x t o := by
  constructor
  · intro h
    by_cases p : Promoted x.pre x.noun
    · exact ⟨(joined x,finalPitch),(spell x.pre x.noun,finalLine),
        ⟨h,rfl,.inl ⟨p,rfl⟩⟩,rfl,.inl ⟨p,rfl⟩⟩
    · exact ⟨(joined x,kept x.pre),(spell x.pre x.noun,oldLine x.pre),
        ⟨h,rfl,.inr ⟨p,rfl⟩⟩,rfl,.inr ⟨p,rfl⟩⟩
  · rintro ⟨_,_,h⟩
    exact h.1.1

def grammar : Pass Input Trace Result := ⟨Domain,History,run,complete,progress⟩

theorem sound_complete (x : Input) (o : Result) :
    o ∈ grammar.outputs x ↔ Evidence x o := by
  rw [Pass.realizes]
  exact ⟨fun ⟨_,h⟩ => h.1,
    fun h => ⟨(joined x,choose x.pre x.noun),h,rfl,(priority ..).mpr rfl⟩⟩

/-- One finite scan of the dependencies and finite tags, a fixed set
of pitch tests, then parsing and structural recitation of a finite word. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  unfold run
  split
  · simp only [List.length_map]
    cases hear x.pre x.noun (choose x.pre x.noun) <;> simp
  · decide

theorem witness (x : Input) (h : Domain x) :
    ∃ t o, run x = [(t,o)] ∧ Evidence x o := by
  obtain ⟨t,o,k⟩ := (progress x).mp h
  have m := (complete x t o).mpr k
  have l := bound x
  refine ⟨t,o,?_,k.1⟩
  cases e : run x with
  | nil => simp [e] at m
  | cons a rest =>
    rw [e,List.length_cons] at l
    have z : rest = [] := List.length_eq_zero_iff.mp (by omega)
    simp [e,z] at m
    rw [z,m]

/-- Changing the referent of the same word hala changes the audible
contour exactly with apa. The spelling alone cannot detect that split. -/
theorem homonym (x : Input) (h : Domain x) :
    let a := grammar.outputs {x with noun := .halaTool}
    let b := grammar.outputs {x with noun := .halaHindrance}
    a.map Prod.fst = b.map Prod.fst ∧ (a ≠ b ↔ x.pre = .apa) := by
  have a := (enter_iff {x with noun := .halaTool}).mpr h
  have b := (enter_iff {x with noun := .halaHindrance}).mpr h
  simp only [Pass.outputs,grammar,run,a,b,if_true,List.map_map,Function.comp_def]
  cases x.pre <;> decide

def sample (f : Prep) (n : Noun) : Input :=
  {pre := f,noun := n,first := 3,second := 8,links := [(8,3)]}

theorem cited :
    grammar.outputs (sample .abhi .mukha) = [("aBimuKa",finalLine)] ∧
    grammar.outputs (sample .apa .mukha) = [("apamuKa",finalLine)] ∧
    grammar.outputs (sample .apa .kuksi) = [("apakukzi",finalLine)] ∧
    grammar.outputs (sample .apa .sira) = [("apasIra",finalLine)] ∧
    grammar.outputs (sample .apa .halaTool) = [("apahala",finalLine)] := by decide

theorem predictions :
    grammar.outputs (sample .apa .halaHindrance) = [("apahala",oldLine .apa)] ∧
    grammar.outputs (sample .abhi .halaTool) = [("aBihala",oldLine .abhi)] ∧
    ("aBikukzi",finalLine) ∉ grammar.outputs (sample .abhi .kuksi) := by decide

theorem controls :
    grammar.outputs {sample .apa .mukha with sense := .exclusion} = [] ∧
    grammar.outputs {sample .abhi .mukha with sense := .reference .landmark} = [] ∧
    grammar.outputs {sample .apa .sira with finite := [8]} = [] ∧
    grammar.outputs {sample .abhi .mukha with reference := .substance} = [] ∧
    grammar.outputs {sample .apa .halaTool with links := [(3,7)]} = [] ∧
    ("apahala",oldLine .apa) ∉ grammar.outputs (sample .apa .halaTool) := by decide

end Panini.Whole.AbhiTone
