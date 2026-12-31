import Panini.Whole.Dependent
import Panini.Whole.Retention
import Panini.Certified.AttestedLimits
import Panini.Certified.Quantity

/-!
# Which dependent of a kta head can become its first member?

Start with an analysed object, agent or instrument, the channels already
expressing roles, and a kta head. The present and locus readings can
restore the genitive normally barred by niṣṭhā. Otherwise try the two
ordinary kāraka prescriptions. Only after this competition do we have
an actual numbered suP for testing the tatpuruṣa proposals. The free
phrase survives failure to compound. A successful compound loses both
internal endings and takes a new nominative on the combined stem.

Scope is descriptive, with one specified dependency and no additional
case overrides. Occurrence IDs are the two ends of its edge. Equality
of the two meaning units supplies the extra grouping for a compound.
The lexical inputs are ordinary masculine or neuter short-a stems.
The head is supplied in the nominative singular reading, also used
for the whole. Its source prescription, locus meaning and preceding
constituents are upstream analyses. We check spelling admission and
require a consonant onset for simple concatenation. Assume no internal
changes, aluk, samāsānta, or special inflection. Words are returned
separately at pause, before sentence sandhi. No other compound family,
name reading, pitch, or lexical derivation of kta is claimed here.

Sources follow the readings of the imported certificates.
* Kāśikā / Laghu-Siddhāntakaumudī on 2.1.24 (whole bases, without
  the gāmin supplement) and the kṛṣṇa example, and Bālamanoramā on
  2.1.32 (kta and permitted extensions) with nakha + nirbhinna.
  The pages use a different sūtra count from the Kāśikā text.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.23.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.31.htm
* Kāśikā on the cases, including present mata and the niṣṭhā veto.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.2.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.18.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.67.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.68.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.69.htm
* Nyāsa on including suP in the stem under 1.2.46 before 2.4.71.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
-/

namespace Panini.Whole.PartJoin
open Batch Certified Grammar
open B063 (Case Count)
open CaseAssignment (Role Argument Unexpressed)
open Paradigm (Gender)

structure Input where
  arg : Argument
  left : String
  gender : Gender
  num : Count
  head : String
  headGender : Gender := .masc
  leftUnit : Nat := 0
  headUnit : Nat := 0
  present : Bool := false
  locus : Bool := false
  prior : List AttestedLimits.Prior := []

def facts (x : Input) : Dependent.Facts :=
  { g := { head := { affix := .kta, reversed := ['a','t'], root := "" },
           argument := x.arg }
    source := if x.present then .present else .other
    locus := x.locus }

def history (x : Input) :=
  x.prior.foldr AttestedLimits.HeadHistory.before (.base .kta)

def Actor (x : Input) :=
  x.arg.target.role = .agent ∨ x.arg.target.role = .instrument

def Restore (x : Input) :=
  (x.arg.target.role = .agent ∨ x.arg.target.role = .object) ∧
  (x.present = true ∨ x.locus = true)

def Eligible (x : Input) :=
  Unexpressed x.arg ∧ (x.arg.target.role = .object ∨ Actor x)

def Admitted (s : String) := ∃ b, Nominal.BaseOf s b

def Base (x : Input) :=
  x.arg.target.nominal ≠ x.arg.target.predicate ∧ Admitted x.left ∧ Admitted x.head

def Domain (x : Input) := Base x ∧ Eligible x

def Selected (x : Input) (c : Case) :=
  Domain x ∧ ((Restore x ∧ c = .gen) ∨ (¬ Restore x ∧
    ((x.arg.target.role = .object ∧ c = .acc) ∨ (Actor x ∧ c = .instr))))

def ready (x : Input) :=
  x.arg.target.nominal != x.arg.target.predicate &&
  (Integration.Retroflex.base? x.left).isSome && (Integration.Retroflex.base? x.head).isSome

theorem ready_iff (x : Input) : ready x = true ↔ Base x := by
  simp [ready, Base, Admitted, Option.isSome_iff_exists, Nominal.parse_iff, and_assoc]

theorem restored_iff (x : Input) :
    Dependent.gen (facts x) x.num = true ↔ Unexpressed x.arg ∧ Restore x := by
  rw [Dependent.gen_iff]
  cases hp : x.present <;>
    simp [Dependent.Genitive, Dependent.Eligible, CaseOptions.Participant, Dependent.Restored,
      Dependent.Survives, CaseOptions.Prohibited, CaseOptions.Varies, Dependent.coarse,
      facts, Restore, hp, and_assoc]

def object (x : Input) :=
  CaseAssignment.assign [.object] .acc (Cases.canonical x.arg x.num .acc)

def means (x : Input) :=
  CaseAssignment.assign [.agent,.instrument] .instr (Cases.canonical x.arg x.num .instr)

def select (x : Input) : Option Case :=
  if !ready x then none
  else if Dependent.gen (facts x) x.num then some .gen
  else if object x then some .acc
  else if means x then some .instr
  else none

-- connects: Panini.Whole.Dependent | Panini.Certified.CaseAssignment | select_iff | A restored participant genitive preempts accusative or instrumental assignment on the same marked role.
theorem select_iff (x : Input) (c : Case) : select x = some c ↔ Selected x c := by
  have ho : object x = true ↔ Unexpressed x.arg ∧ x.arg.target.role = .object := by
    rw [object, CaseAssignment.exactObject.iff_spec, CaseAssignment.objectSpec,
        Cases.reads_iff, and_iff_left rfl]
    rfl
  have hm : means x = true ↔ Unexpressed x.arg ∧ Actor x := by
    rw [means, CaseAssignment.exactMeans.iff_spec, CaseAssignment.meansSpec,
        Cases.reads_iff, and_iff_left rfl]
    rfl
  by_cases h : Base x
  · have r := (ready_iff x).mpr h
    by_cases u : Unexpressed x.arg
    · by_cases g : Restore x
      · have a : x.arg.target.role = .object ∨ Actor x :=
          g.1.elim (fun ha => .inr (.inl ha)) Or.inl
        simp [select,r,restored_iff,u,g,Selected,Domain,h,Eligible,a,eq_comm (a := c)]
      · cases k : x.arg.target.role <;>
          simp [select,r,restored_iff,u,g,ho,hm,Selected,Domain,h,Eligible,Actor,k,eq_comm (a := c)]
    · simp [select,r,restored_iff,u,ho,hm,Selected,Domain,Eligible]
  · have r := Bool.eq_false_iff.mpr (mt (ready_iff x).mp h)
    simp [select,r,Selected,Domain,h]

theorem exists_case (x : Input) : (∃ c, Selected x c) ↔ Domain x := by
  constructor
  · exact fun ⟨_, h⟩ => h.1
  · intro h
    by_cases g : Restore x
    · exact ⟨.gen, h, .inl ⟨g,rfl⟩⟩
    rcases h.2.2 with obj|act
    · exact ⟨.acc,h,.inr ⟨g,.inl ⟨obj,rfl⟩⟩⟩
    · exact ⟨.instr,h,.inr ⟨g,.inr ⟨act,rfl⟩⟩⟩

def pair (x : Input) (c : Case) : CompoundScope.Pair :=
  ⟨⟨⟨x.arg.target.nominal,x.left,.sup (Nominal.cellIndex c x.num)⟩,
     x.leftUnit,x.arg.target.nominal,0,false⟩,
   ⟨⟨x.arg.target.predicate,x.head,.sup (Nominal.cellIndex .nom .sg)⟩,
     x.headUnit,x.arg.target.predicate,0,false⟩⟩

def proposal (x : Input) (c : Case) : CompoundScope.Outcome :=
  .compound .tatpurusa (pair x c).members

def viaMeans (x : Input) (c : Case) : AttestedLimits.Instrumental :=
  ⟨⟨pair x c,.description,proposal x c⟩,history x,[x.arg.target]⟩

def Listed (s : String) :=
  s = "śrita" ∨ s = "atīta" ∨ s = "patita" ∨ s = "gata" ∨
  s = "atyasta" ∨ s = "prāpta" ∨ s = "āpanna"

def consonants := "kgṅcjñṭḍṇtdnpbmyrlvśṣsh".toList

def Contact (x : Input) := ∃ a ∈ consonants, x.head.data.head? = some a

def Joint (x : Input) (c : Case) :=
  Contact x ∧ x.arg.target.nominal ≠ x.arg.target.predicate ∧ x.leftUnit = x.headUnit ∧
    ((c = .acc ∧ Listed x.head) ∨
     (c = .instr ∧ Actor x ∧ AttestedLimits.Participial (history x)))

def joinable (x : Input) (c : Case) :=
  consonants.any (fun a => x.head.data.head? == some a) &&
    (CompoundScope.dependent ⟨pair x c, proposal x c⟩ ||
     AttestedLimits.instrument (viaMeans x c))

private theorem index_iff (c : Case) (n : Count) :
    (3 ≤ (Nominal.cellIndex c n).val ∧ (Nominal.cellIndex c n).val < 6 ↔ c = .acc) ∧
    (6 ≤ (Nominal.cellIndex c n).val ∧ (Nominal.cellIndex c n).val < 9 ↔ c = .instr) := by
  cases c <;> cases n <;> decide

private theorem acc_cell (x : Input) (c : Case) :
    CompoundScope.HasCase (pair x c).x 1 ↔ c = .acc := by
  simp only [CompoundScope.HasCase,pair,B018.Affix.sup.injEq,exists_eq_left']
  exact (index_iff c x.num).1

private theorem ins_cell (x : Input) (c : Case) :
    CompoundScope.HasCase (pair x c).x 2 ↔ c = .instr := by
  simp only [CompoundScope.HasCase,pair,B018.Affix.sup.injEq,exists_eq_left']
  exact (index_iff c x.num).2

private theorem linked (x : Input) (c : Case) :
    CompoundScope.Related (pair x c) ↔
      x.arg.target.nominal ≠ x.arg.target.predicate ∧ x.leftUnit = x.headUnit := by
  simp [CompoundScope.Related, CompoundScope.Subanta, pair, eq_comm]

-- connects: Panini.Certified.CompoundScope | Panini.Certified.AttestedLimits | join_iff | Both tests see the identical inflected pair and the latter reads the very edge used for case.
theorem join_iff (x : Input) (c : Case) : joinable x c = true ↔ Joint x c := by
  rw [joinable,Bool.and_eq_true,List.any_eq_true,Bool.or_eq_true,
    CompoundScope.exactAccusative.iff_spec,AttestedLimits.exactInstrument.iff_spec]
  have edge (r : Role) :
      (⟨x.arg.target.predicate,x.arg.target.nominal,r⟩ : CaseAssignment.Slot) = x.arg.target ↔
      x.arg.target.role = r := by
    cases x.arg.target
    simp [eq_comm]
  simp only [beq_iff_eq,CompoundScope.accSpec,AttestedLimits.instrumentSpec,
    AttestedLimits.Construction,viaMeans,acc_cell,ins_cell,linked,proposal,
    CompoundScope.Pair.members, List.mem_singleton, eq_self, true_or, or_true,
    and_true,reduceCtorEq,false_and,or_false]
  change Contact x ∧ ((c = .acc ∧ Listed x.head ∧ _) ∨
    (((⟨x.arg.target.predicate,x.arg.target.nominal,.agent⟩ : CaseAssignment.Slot) = x.arg.target ∨
      (⟨x.arg.target.predicate,x.arg.target.nominal,.instrument⟩ : CaseAssignment.Slot) = x.arg.target)
     ∧ _ ∧ _ ∧ _)) ↔ _
  rw [edge,edge]
  simp only [Joint,Actor,and_or_left,and_assoc,and_left_comm,and_comm]

/- Both supports are inside the same new stem or both are external. -/
def internalCase : Case → RootChanges.GrCase
  | .nom => .first | .acc => .second | .instr => .third | .dat => .fourth
  | .abl => .fifth | .gen => .sixth | .loc => .seventh

def shape (b : Bool) : Quantity.Expression :=
  ⟨⟨[],[]⟩,0,.group (if b then some .tatpurusa else none)⟩

def lose (x : Input) (c : Case) (b : Bool) :=
  let site := if Quantity.extended (shape b) then RootChanges.Container.pratipadika else .external
  RootChanges.internalLuk ⟨.sup (internalCase c) (Retention.number x.num),site,.luk⟩ &&
    RootChanges.internalLuk ⟨.sup .first .sg,site,.luk⟩

-- connects: Panini.Certified.Quantity | Panini.Certified.RootChanges | lose_iff | Word aggregation supplies a stem containing both numbered suPs exactly for the compound branch.
theorem lose_iff (x : Input) (c : Case) (b : Bool) : lose x c b = true ↔ b = true := by
  cases b <;>
    simp [lose,RootChanges.exactInternal.iff_spec,RootChanges.internalSpec,
      Quantity.exactExtendedStem.iff_spec,Quantity.stem,shape]

/-- Representatives of the grammatical numbers, for the cardinal interface. -/
def size : Count → Nat
  | .sg => 1 | .du => 2 | .pl => 3

theorem size_iff (n m : Count) : Nominal.Numbered (size n) m ↔ n = m := by
  cases n <;> cases m <;> simp [size,Nominal.Numbered]

def spell (s : String) (g : Gender) (c : Case) (n : Count) :=
  (Nominal.grammar false).outputs ⟨s,g,c,size n⟩

theorem spell_iff (s : String) (g : Gender) (c : Case) (n : Count) (w : String) :
    w ∈ spell s g c n ↔ (c,n) ∈ Paradigm.analyze s g w := by
  rw [spell, Nominal.words, Nominal.inverse]
  simp [size_iff]

theorem spell_one {s : String} (h : Admitted s) (g : Gender) (c : Case) (n : Count)
    (ne : c ≠ .abl) : ∃ w, spell s g c n = [w] := by
  obtain ⟨b,hb⟩ := h
  apply List.length_eq_one_iff.mp
  rw [spell,Pass.outputs,List.length_map,
    Nominal.multiplicity false _ b n hb ((size_iff n n).mpr rfl)]
  simp [ne]

private theorem append_base {s t : String} (hs : Admitted s) (ht : Admitted t) :
    Admitted (s ++ t) := by
  obtain ⟨a,ha,_,alph⟩ := hs
  obtain ⟨b,hb,hne,beta⟩ := ht
  refine ⟨s ++ b, ?_, ?_, ?_⟩
  · simp [String.data_append,hb]
  · simp [String.data_append,hne]
  · intro ch h
    rw [String.data_append,ha] at h
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · exact alph ch h
      · obtain rfl := List.mem_singleton.mp h
        decide
    · exact beta ch h

/-- A single new nominative, or two separately declined members. -/
def realize (x : Input) (c : Case) (b : Bool) : List (List String) :=
  if lose x c b then
    (spell (x.left ++ x.head) x.headGender .nom .sg).map fun w => [w]
  else
    (spell x.left x.gender c x.num).flatMap fun l =>
      (spell x.head x.headGender .nom .sg).map fun r => [l,r]

def Reading (x : Input) (c : Case) (b : Bool) (ws : List String) :=
  if b then
    ∃ w, (.nom,.sg) ∈ Paradigm.analyze (x.left ++ x.head) x.headGender w ∧ [w] = ws
  else
    ∃ l, (c,x.num) ∈ Paradigm.analyze x.left x.gender l ∧
      ∃ r, (.nom,.sg) ∈ Paradigm.analyze x.head x.headGender r ∧ [l,r] = ws

theorem realize_iff (x : Input) (c : Case) (b : Bool) (ws : List String) :
    ws ∈ realize x c b ↔ Reading x c b ws := by
  cases b <;> simp [realize,lose_iff,Reading,List.mem_map,List.mem_flatMap,spell_iff]

theorem realize_one (x : Input) (c : Case) (b : Bool) (h : Selected x c) :
    ∃ ws, realize x c b = [ws] := by
  have hl := h.1.1.2.1
  have hr := h.1.1.2.2
  have nc : c ≠ .abl := by
    rcases h.2 with ⟨_,rfl⟩|⟨_,⟨_,rfl⟩|⟨_,rfl⟩⟩ <;> decide
  obtain ⟨l,el⟩ := spell_one hl x.gender c x.num nc
  obtain ⟨r,er⟩ := spell_one hr x.headGender .nom .sg (by decide)
  obtain ⟨w,ew⟩ := spell_one (append_base hl hr) x.headGender .nom .sg (by decide)
  cases b <;> simp [realize,lose_iff,el,er,ew]

abbrev Trace := Case × Bool

def branches (x : Input) (c : Case) : List Bool :=
  if joinable x c then [false,true] else [false]

def run (x : Input) : List (Trace × List String) :=
  (select x).toList.flatMap fun c =>
    (branches x c).flatMap fun b =>
      (realize x c b).map fun ws => ((c,b),ws)

def Allows (x : Input) (t : Trace) (ws : List String) :=
  Selected x t.1 ∧ (t.2 = true → Joint x t.1) ∧ Reading x t.1 t.2 ws

private theorem branch_iff (x : Input) (c : Case) (b : Bool) :
    b ∈ branches x c ↔ (b = true → Joint x c) := by
  cases b <;> by_cases h : Joint x c <;> simp [branches,join_iff,h]

-- connects: Panini.Certified.AttestedLimits | Panini.Whole.Nominal | sound_complete | The matched edge and kta history constrain the one-word reading while the separate words recover the selected case and number.
theorem sound_complete (x : Input) (t : Trace) (ws : List String) :
    (t,ws) ∈ run x ↔ Allows x t ws := by
  rcases t with ⟨c,b⟩
  simp only [run,Allows,List.mem_flatMap,List.mem_map,Option.mem_toList,Option.mem_def,
    select_iff,branch_iff,realize_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨i,h,j,k,z,l,⟨rfl,rfl⟩,rfl⟩
    exact ⟨h,k,l⟩
  · rintro ⟨h,k,l⟩
    exact ⟨c,h,b,k,ws,l,⟨rfl,rfl⟩,rfl⟩

theorem continues (x : Input) (c : Case) (b : Bool) :
    (∃ ws, ((c,b),ws) ∈ run x) ↔ Selected x c ∧ (b = true → Joint x c) := by
  constructor
  · rintro ⟨w,h⟩
    have p := (sound_complete _ _ _).mp h
    exact ⟨p.1,p.2.1⟩
  · rintro ⟨h,k⟩
    obtain ⟨w,e⟩ := realize_one x c b h
    exact ⟨w,(sound_complete _ _ _).mpr ⟨h,k,(realize_iff ..).mp (by simp [e])⟩⟩

theorem progress (x : Input) : Domain x ↔ ∃ t ws, Allows x t ws := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := (exists_case x).mpr h
    obtain ⟨w,hw⟩ := (continues x c false).mpr ⟨hc,by simp⟩
    exact ⟨_,w,(sound_complete ..).mp hw⟩
  · exact fun ⟨_,_,h⟩ => h.1.1

def grammar : Pass Input Trace (List String) :=
  ⟨Domain,Allows,run,sound_complete,progress⟩

/-- Total structural scans over markers, constituent history and spellings.
One optional case, at most two formations, one spelling per formation. -/
theorem bounded (x : Input) : (run x).length ≤ 2 := by
  cases e : select x with
  | none => simp [run,e]
  | some c =>
    have h := (select_iff x c).mp e
    obtain ⟨u,hu⟩ := realize_one x c false h
    obtain ⟨v,hv⟩ := realize_one x c true h
    cases j : joinable x c <;> simp [run,e,branches,j,hu,hv]

theorem restored_phrase (x : Input) (h : Domain x) (g : Restore x) :
    ∃ l r, run x = [((.gen,false),[l,r])] := by
  have s : Selected x .gen := ⟨h,.inl ⟨g,rfl⟩⟩
  have e := (select_iff x .gen).mpr s
  have j : ¬ Joint x .gen := by simp [Joint]
  obtain ⟨l,hl⟩ := spell_one h.1.2.1 x.gender .gen x.num (by decide)
  obtain ⟨r,hr⟩ := spell_one h.1.2.2 x.headGender .nom .sg (by decide)
  exact ⟨l,r,by simp [run,e,branches,join_iff,j,realize,lose_iff,hl,hr]⟩

private def refuge : Input :=
  { arg := ⟨⟨8,4,.object⟩,[]⟩, left := "kṛṣṇa", gender := .masc, num := .sg, head := "śrita" }

private def nails : Input :=
  { arg := ⟨⟨8,4,.instrument⟩,[]⟩, left := "nakha", gender := .masc, num := .pl,
    head := "nirbhinna", prior := [.gati] }

private def regard : Input :=
  { arg := ⟨⟨8,4,.agent⟩,[]⟩, left := "deva", gender := .masc, num := .sg,
    head := "mata" }

theorem object_control :
    run refuge = [((.acc,false),["kṛṣṇam","śritaḥ"]),((.acc,true),["kṛṣṇaśritaḥ"])] ∧
    run { refuge with headUnit := 1 } = [((.acc,false),["kṛṣṇam","śritaḥ"])] := by
  decide +kernel

theorem means_control :
    run nails = [((.instr,false),["nakhaiḥ","nirbhinnaḥ"]),((.instr,true),["nakhanirbhinnaḥ"])] ∧
    run { nails with prior := [.other] } = [((.instr,false),["nakhaiḥ","nirbhinnaḥ"])] := by
  decide +kernel

theorem priority_control :
    run regard = [((.instr,false),["devena","mataḥ"]),((.instr,true),["devamataḥ"])] ∧
    run { regard with present := true } = [((.gen,false),["devasya","mataḥ"])] ∧
    run { regard with arg := ⟨regard.arg.target,[⟨regard.arg.target,some .krt⟩]⟩ } = [] := by
  decide +kernel

end Panini.Whole.PartJoin
