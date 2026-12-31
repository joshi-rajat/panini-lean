import Panini.Whole.Pass
import Panini.Certified.Coordination
import Panini.Certified.Quantity
import Panini.Certified.WordIdentity
import Panini.Certified.CaseOptions
import Panini.Batch.B015

/-!
# A fixed second member in a prādi compound

Take ati in the sense of going beyond, or nis in the sense of leaving.
The dependent in the paraphrase is accusative or ablative respectively.
The primary paraphrase has a nominative participle. Additional paraphrases
are supplied as technical suP pairs, dependent first. We take the full
inverse image of each pair, so a genuinely ambiguous dependent ending
cannot on its own certify fixed government. A malformed pair fails the
analysis. These are the alternatives on one reading, supplied exhaustively
up to repetition of cases. They need not list every grammatical number.

* Kāśikā on 2.2.18 gives the two readings and the karmapravacanīya veto.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.18.htm
* Kāśikā and Nyāsa on 1.2.44 connect the invariant ablative to shortening
  of Kauśāmbī. This designation cannot put the dependent first.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.44.htm
* Only the joined group is a stem. The final member must bear a feminine
  formative for shortening here. Compare atikhaṭva and atilakṣmī.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.46.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.48.htm
* Plain nominative content, the technical triplets and khaṭvā under ṭāp.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.46.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.2.htm

Scope is the prādi route alone, masculine external reference, no internal
case endings carried over, no alternative compound analysis, samāsānta or
other competing stem operation. The right key, pre-final segments, long
vowel and derivational analysis are a single supplied lexical reading.
We do not derive strī affixes, disambiguate surface forms or infer case
variation beyond the given paradigm. Rejection includes insufficient
evidence for 1.2.44. The result keeps the unassimilated first member, the
edited stem in half-mātrās and the external suP before sound changes.
-/

namespace Panini.Whole.StemEligibility

open Batch Certified
open B006 (Vibhakti)
open B063 (sup readSup Count)
open WordIdentity (Segment Feminine)

inductive Motion where
  | beyond | away
  deriving DecidableEq

def particle : Motion → String
  | .beyond => "ati"
  | .away => "nis"

def initial : Motion → List Segment
  | .beyond => [⟨.a,2⟩,⟨.t,1⟩,⟨.i,2⟩]
  | .away => [⟨.n,1⟩,⟨.i,2⟩,⟨.s,1⟩]

def governed : Motion → Vibhakti
  | .beyond => .acc
  | .away => .abl

inductive Long where
  | aa | ii
  deriving DecidableEq

def vowel : Long → Sound
  | .aa => .a
  | .ii => .i

abbrev Probe := String × String
abbrev Row := Vibhakti × Vibhakti

structure Input where
  motion : Motion
  left : Nat
  right : Nat
  links : List (Nat × Nat)
  finite : List Nat := []
  kp : List Nat := []
  name : String
  front : List Segment
  last : Long
  formative : Option Feminine
  probes : List Probe
  demands : List CaseOptions.Content
  number : Count

def request (x : Input) : Coordination.Query Coordination.Particle :=
  let p : Coordination.Pair :=
    ⟨⟨x.left,particle x.motion,none⟩,⟨x.right,x.name,none⟩,x.links⟩
  ⟨⟨⟨p,x.finite⟩,[],[],B015.pradi,x.kp⟩,.join .tatpurusa [x.left,x.right]⟩

def Joined (x : Input) :=
  x.left ≠ x.right ∧ ((x.left,x.right) ∈ x.links ∨ (x.right,x.left) ∈ x.links) ∧
  x.left ∉ x.finite ∧ x.right ∉ x.finite ∧ x.left ∉ x.kp

def group (x : Input) : Quantity.Expression :=
  ⟨⟨[],[]⟩,x.right,.group
    (if Coordination.particleRun (request x) then some .tatpurusa else none)⟩

-- connects: Panini.Certified.Coordination | Panini.Certified.Quantity | stem_iff | Only the linked nonfinite prādi pair surviving the veto supplies a compound stem.
theorem stem_iff (x : Input) : Quantity.extended (group x) = true ↔ Joined x := by
  have mem : particle x.motion ∈ B015.pradi := by cases x.motion <;> decide
  have join : Coordination.particleRun (request x) = true ↔ Joined x := by
    rw [Coordination.exactParticles.iff_spec]
    simp [Coordination.particleSpec,Coordination.Compatible,Coordination.Pair.ids,
      request,mem,Joined,and_assoc]
  rw [Quantity.exactExtendedStem.iff_spec]
  by_cases h : Joined x <;> simp [Quantity.stem,group,join,h]

/-! Decode both columns including syncretic readings. The independent
evidence below quantifies over *forward* triplet assignments. -/

def project : B063.Case → Vibhakti
  | .nom => .nom | .acc => .acc | .instr => .instr | .dat => .dat
  | .abl => .abl | .gen => .gen | .loc => .loc

def Cell (s : String) (k : Vibhakti) :=
  ∃ c n, sup c n = s ∧ project c = k

def readings (s : String) := (readSup s).map fun cn => project cn.1

theorem readings_iff (s : String) (k : Vibhakti) : k ∈ readings s ↔ Cell s k := by
  simp [readings,List.mem_map,Prod.exists,B063.readSupIff,Cell]

def interpretations (p : Probe) : List Row :=
  (readings p.1).flatMap fun a => (readings p.2).map fun b => (a,b)

def Fits (p : Probe) (r : Row) := Cell p.1 r.1 ∧ Cell p.2 r.2

theorem interpretations_iff (p : Probe) (r : Row) : r ∈ interpretations p ↔ Fits p r := by
  obtain ⟨a,b⟩ := r
  simp [interpretations,readings_iff,Fits]

def decoded (x : Input) := x.probes.all fun p => !(interpretations p).isEmpty
def Known (x : Input) := ∀ p ∈ x.probes, ∃ r, Fits p r

theorem decoded_iff (x : Input) : decoded x = true ↔ Known x := by
  simp only [decoded,List.all_eq_true,Known,← interpretations_iff]
  apply forall_congr' fun p => forall_congr' fun _ => ?_
  cases interpretations p <;> simp

def extra (x : Input) := x.probes.flatMap interpretations
def anchor (x : Input) : Row := (governed x.motion,.nom)

def useOf (x : Input) (purpose : B006.Purpose) : Quantity.MemberUse :=
  ⟨if Quantity.extended (group x) && decoded x then .compound else .other,
    [],x.right,anchor x :: extra x,purpose⟩

def Fixed (x : Input) :=
  (∀ p ∈ x.probes, ∀ r, Fits p r → r.1 = governed x.motion) ∧
  ∃ p ∈ x.probes, ∃ r, Fits p r ∧ r.2 ≠ .nom

private theorem anchored (a : Row) (rs : List Row) :
    ((∀ u ∈ a :: rs, ∀ v ∈ a :: rs, u.1 = v.1) ∧
      ∃ u ∈ a :: rs, ∃ v ∈ a :: rs, u.2 ≠ v.2) ↔
    ((∀ r ∈ rs, r.1 = a.1) ∧ ∃ r ∈ rs, r.2 ≠ a.2) := by
  constructor
  · rintro ⟨eq,u,hu,v,hv,ne⟩
    refine ⟨fun r hr => eq r (List.mem_cons_of_mem _ hr) a List.mem_cons_self,?_⟩
    by_cases h : u.2 = a.2
    · have n : v.2 ≠ a.2 := fun e => ne (h.trans e.symm)
      exact ⟨v,(List.mem_cons.mp hv).resolve_left (fun e => n (congrArg Prod.snd e)),n⟩
    · exact ⟨u,(List.mem_cons.mp hu).resolve_left (fun e => h (congrArg Prod.snd e)),h⟩
  · rintro ⟨eq,r,hr,ne⟩
    have head : ∀ t ∈ a :: rs, t.1 = a.1 := by
      intro t h
      rcases List.mem_cons.mp h with rfl | m
      · rfl
      · exact eq t m
    exact ⟨fun u hu v hv => (head u hu).trans (head v hv).symm,
      r,List.mem_cons_of_mem _ hr,a,List.mem_cons_self,ne⟩

private theorem varying (x : Input) :
    ((∀ r ∈ extra x, r.1 = (anchor x).1) ∧
      ∃ r ∈ extra x, r.2 ≠ (anchor x).2) ↔ Fixed x := by
  simp only [extra,List.mem_flatMap,interpretations_iff,anchor,Fixed]
  constructor
  · rintro ⟨h,r,⟨p,m,f⟩,n⟩
    exact ⟨fun q mq s fs => h s ⟨q,mq,fs⟩,p,m,r,f,n⟩
  · rintro ⟨h,p,m,r,f,n⟩
    refine ⟨?_,r,⟨p,m,f⟩,n⟩
    rintro s ⟨q,mq,fs⟩
    exact h q mq s fs

def Eligible (x : Input) := Joined x ∧ Known x ∧ Fixed x

-- connects: Panini.Batch.B063 | Panini.Certified.Quantity | eligible_iff | Every reading of each supplied suP pair must preserve the dependent case while some partner varies.
theorem eligible_iff (x : Input) :
    Quantity.fixedMember (useOf x .other) = true ↔ Eligible x := by
  rw [Quantity.exactFixed.iff_spec]
  simp only [Quantity.invariantCase,useOf,anchored,varying,stem_iff,
    Bool.and_eq_true,decoded_iff,Eligible,true_and]
  by_cases h : Joined x ∧ Known x <;> simp [stem_iff,decoded_iff,h,← and_assoc]

theorem no_first (x : Input) :
    Quantity.fixedMember (useOf x .priorPlacement) = false := by
  simp [← Bool.not_eq_true,Quantity.exactFixed.iff_spec,Quantity.invariantCase,useOf]

/-! The edit sees the actual final sound of this stem. -/

def before (x : Input) := initial x.motion ++ x.front
def form (x : Input) (d : Nat) := before x ++ [Segment.mk (vowel x.last) d]

def site (x : Input) : WordIdentity.Stem :=
  {stage := if Quantity.extended (group x) then .stem else .other,
   gender := .masc, front := before x, last := ⟨vowel x.last,4⟩,
   subordinate := Quantity.fixedMember (useOf x .other), feminine := x.formative}

def shorten (x : Input) :=
  WordIdentity.shortenWhen WordIdentity.minor ⟨site x,.short (form x 2)⟩

-- connects: Panini.Certified.Quantity | Panini.Certified.WordIdentity | shorten_iff | The fixed noninitial member controls shortening of the whole prātipadika only in the strī-affix analysis.
theorem shorten_iff (x : Input) :
    shorten x = true ↔ Eligible x ∧ ∃ f, x.formative = some f := by
  have near : WordIdentity.Nearest (vowel x.last) (vowel x.last) := by
    cases x.last <;> simp [vowel,WordIdentity.Nearest]
  have edit : WordIdentity.Shortened ⟨site x,.short (form x 2)⟩ := ⟨_,near,rfl⟩
  rw [shorten,WordIdentity.exactMinor.iff_spec,WordIdentity.minorSpec]
  simp only [site,eligible_iff,reduceCtorEq,false_or]
  constructor
  · exact fun h => ⟨h.2.1,h.2.2.1⟩
  · exact fun h => ⟨by rw [if_pos ((stem_iff _).mpr h.1.1)],h.1,h.2,edit⟩

def Plain (x : Input) :=
  ∀ a ∈ x.demands, a = .stem ∨ a = .gender ∨ a = .measure ∨ a = .number

def Domain (x : Input) := Eligible x ∧ Plain x

def enter (x : Input) :=
  (site x).subordinate &&
    CaseOptions.plain ⟨x.demands,x.number,.nom,sup .nom x.number⟩

theorem enter_iff (x : Input) : enter x = true ↔ Domain x := by
  simp [enter,site,eligible_iff,CaseOptions.exactPlain.iff_spec,CaseOptions.plainSpec,
    CaseAssignment.Reads,B063.readSupIff,Domain,Plain]

inductive Change where
  | shortened | unchanged
  deriving DecidableEq

abbrev Output := List Segment × String

def run (x : Input) : List (Change × Output) :=
  if enter x then
    if shorten x then [(.shortened,form x 2,sup .nom x.number)]
    else [(.unchanged,form x 4,sup .nom x.number)]
  else []

def Licit (x : Input) (t : Change) (o : Output) :=
  Domain x ∧ (.nom,x.number) ∈ readSup o.2 ∧
  (((∃ f, x.formative = some f) ∧ t = .shortened ∧ o.1 = form x 2) ∨
   (x.formative = none ∧ t = .unchanged ∧ o.1 = form x 4))

-- connects: Panini.Certified.WordIdentity | Panini.Certified.CaseOptions | run_iff | Derive the length of the nominative compound stem and exactly the suP licensed at this external number.
theorem run_iff (x : Input) (t : Change) (o : Output) :
    (t,o) ∈ run x ↔ Licit x t o := by
  obtain ⟨s,e⟩ := o
  by_cases h : Domain x
  · have se : sup .nom x.number = e ↔ e = sup .nom x.number := eq_comm
    cases k : x.formative <;>
      simp [run,enter_iff,h,shorten_iff,h.1,k,Licit,B063.readSupIff,se,
        and_comm,and_left_comm,and_assoc]
  · simp [run,enter_iff,h,Licit]

theorem progress (x : Input) : Domain x ↔ ∃ t o, Licit x t o := by
  constructor
  · intro h
    cases k : x.formative with
    | none =>
      exact ⟨.unchanged,(form x 4,sup .nom x.number),h,(B063.readSupIff ..).mpr rfl,
        .inr ⟨k,rfl,rfl⟩⟩
    | some f =>
      exact ⟨.shortened,(form x 2,sup .nom x.number),h,(B063.readSupIff ..).mpr rfl,
        .inl ⟨⟨f,k⟩,rfl,rfl⟩⟩
  · rintro ⟨_,_,h,_⟩
    exact h

def pass : Pass Input Change Output :=
  ⟨Domain,Licit,run,run_iff,progress⟩

/-- Each probe expands two finite 21-cell paradigms. All remaining scans
are structural list operations and there is a single final branch. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  unfold run
  split
  · split <;> simp
  · decide

theorem rejects (x : Input) : run x = [] ↔ ¬ Domain x := by
  have h : Domain x ↔ run x ≠ [] := pass.productive x
  simp [h]

/-! Worked forms and controls. The Kauśāmbī example works for every
record of its feminine formative, without selecting a subtype of ṅī. -/

def cot : Input :=
  {motion := .beyond,left := 1,right := 2,links := [(2,1)],name := "khaṭvā",
   front := [⟨.kh,1⟩,⟨.a,2⟩,⟨.«ṭ»,1⟩,⟨.v,1⟩],last := .aa,
   formative := some ⟨"ṭāp",[⟨.kh,1⟩,⟨.a,2⟩,⟨.«ṭ»,1⟩,⟨.v,1⟩,⟨.a,2⟩],true⟩,
   probes := [("am","am"),("am","ṭā")],demands := [.stem,.gender,.number],number := .sg}

def city (f : Feminine) : Input :=
  {cot with
   motion := .away,name := "Kauśāmbī",last := .ii,formative := some f,
   front := [⟨.k,1⟩,⟨.au,4⟩,⟨.«ś»,1⟩,⟨.a,4⟩,⟨.m,1⟩,⟨.b,1⟩],
   probes := [("ṅasi","am"),("ṅasi","ṭā"),("ṅasi","ṅe"),("ṅasi","ṅasi"),
     ("ṅasi","ṅas"),("ṅasi","ṅi")]}

def fortune : Input :=
  {cot with
   name := "lakṣmī",front := [⟨.l,1⟩,⟨.a,2⟩,⟨.k,1⟩,⟨.«ṣ»,1⟩,⟨.m,1⟩],
   last := .ii,formative := none}

theorem examples (f : Feminine) :
    run cot = [(.shortened,form cot 2,"su")] ∧
    run (city f) = [(.shortened,form (city f) 2,"su")] ∧
    run fortune = [(.unchanged,form fortune 4,"su")] := by
  exact ⟨rfl,rfl,rfl⟩

theorem controls (f : Feminine) :
    run {cot with probes := [("am","au")]} = [] ∧
    run {cot with probes := [("am","am"),("ṅasi","ṭā")]} = [] ∧
    run {city f with probes := [("bhyām","am")]} = [] ∧
    run {cot with probes := [("am","am"),("am","?")]} = [] ∧
    run {cot with kp := [1]} = [] ∧ run {cot with links := []} = [] ∧
    run {cot with demands := [.stem,.address]} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.StemEligibility
