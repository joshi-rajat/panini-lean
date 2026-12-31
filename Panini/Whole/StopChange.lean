import Panini.Whole.Pass
import Panini.Derivation.Krtya
import Panini.Derivation.Markers
import Panini.Certified.AffixCompetition
import Panini.Certified.KrtFormation
import Panini.Certified.RemainingVoices
import Panini.Certified.RootGrades
import Panini.Certified.Sibilants
import Panini.Certified.Consonants

/-!
# The two places of the nasal in vañc derivatives

Compare just ṇyat and anīyar in ordinary kṛtya predication. The input
identifies one event and the resolved reading of unprefixed vañc, either
motion or bending. Its object links and necessity judgments are supplied
for potentially many events. An object outside the intended predication
does not count. No extension to agent senses, to deception, to a causative
or to other roots is intended. No other suffixes (including tavya), outer
avaśya compound, optional doubling, accents, case endings or external
sandhi are generated. Output is the unaccented IAST stem on this reading.

Kāśikā 3.1.94,96,124 and 3.4.70. The general proposal and the narrower
one have different marker-free residues. We use the comparison with the
further restrictions in Certified.AffixCompetition.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/

Kāśikā 7.3.52,63,65. For the non-motion ṇyat example we specifically
follow Siddhāntakaumudī 2879 (vaṅkyaṃ kāṣṭham). The Puṣpā Kāśikā prints
vaṅkam with a different affix. Anīyar and necessity are consequences
of the general prescriptions here, not additional cited examples.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
https://www.premabase.com/siddhanta-kaumudi/p66/textbook/index.html

Distinguish the conventional lexical spelling vañc (SLP1 vaYc in
RootGrades.motionRun) from the teaching form वन्चुँ with dental n.
Only the last stop is edited at 7.3. A retained dental n before that
stop goes through internal anusvāra and compulsory parasavarṇa.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/dhAtu-prakriyA/la/articles/nIleshaH/vanchayati/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
-/

namespace Panini.Whole.StopChange
open Batch Certified Derivation
open B008 (Phone oral)
open B200 (Segment)

inductive Sense where
  | motion | bending
  deriving DecidableEq

structure Frame where
  event : Nat
  sense : Sense
  role : KrtFormation.Role
  objects : List (Nat × Nat)
  obligations : List Nat := []

def HasObject (x : Frame) := ∃ o, (x.event,o) ∈ x.objects

def Domain (x : Frame) : Prop :=
  (HasObject x ∧ x.role = .object) ∨ (¬HasObject x ∧ x.role = .action)

def transitive (x : Frame) := x.objects.any (fun p => p.1 == x.event)

theorem transitive_iff (x : Frame) : transitive x = true ↔ HasObject x := by
  simp only [transitive,HasObject,List.any_eq_true,Prod.exists,beq_iff_eq]
  exact ⟨by rintro ⟨_,o,h,rfl⟩; exact ⟨o,h⟩,fun ⟨o,h⟩ => ⟨_,o,h,rfl⟩⟩

inductive Ending where
  | nyat | aniyar
  deriving DecidableEq

def dentalN : Phone := .c (.stop .dental .nasal)
def dentalT : Phone := .c (.stop .dental .voiceless)
def retroN : Phone := .c (.stop .retroflex .nasal)

def teaching : Ending → List Phone
  | .nyat => Krtya.taught .nyat
  | .aniyar => [oral .a,dentalN,oral .ii,.c .y,oral .a,.c .r]

def partition : Ending → List ItMarkers.Block
  | .nyat => [.it retroN [],.sound (.c .y),.sound (oral .a),.it dentalT []]
  | .aniyar => [.sound (oral .a),.sound dentalN,.sound (oral .ii),
      .sound (.c .y),.sound (oral .a),.it (.c .r) []]

def history (a : Ending) := Markers.parse (.affix false false) (teaching a)
def residue (a : Ending) := Markers.audible (history a)
def trigger (a : Ending) : RootGrades.Suffix :=
  if Markers.deleted (history a) == [retroN,dentalT] &&
     residue a == [.c .y,oral .a] then .nyat else .other

def tailText : Ending → String
  | .nyat => "ya"
  | .aniyar => "anīya"

def markerSite (a : Ending) : ItMarkers.Site :=
  {domain := .affix false false,text := teaching a,
   pos := (teaching a).length - 1,span := [if a = .nyat then dentalT else .c .r]}

def initial : RemainingVoices.MarkQuery :=
  ⟨.affix .other,true,[.«ṇ»,.y,.a,.t],0,.«ṇ»⟩

def History (a : Ending) :=
  (a = .nyat → RemainingVoices.markSpec initial) ∧
  ItMarkers.finalSpec (markerSite a) ∧
  Markers.source (history a) = teaching a ∧
  ItMarkers.deletionSpec ⟨partition a,residue a⟩ ∧
  AffixCompetition.retained (partition a) = residue a ∧
  Markers.spell (residue a) = tailText a ∧
  trigger a = (if a = .nyat then .nyat else .other)

theorem marked (a : Ending) : History a := by
  refine ⟨fun _ => (RemainingVoices.exactCutu.iff_spec _).mp rfl,
    (ItMarkers.exactFinal.iff_spec _).mp ?_,(Markers.accounting _ _).1,
    (ItMarkers.exactDeletion.iff_spec _).mp ?_,?_,?_,?_⟩
  all_goals cases a <;> rfl

/-! Normalize both domains on the shared verbal site. The common
ordinary role is checked by each full marked proposal below. Here the
extra condition for ṇyat is consonant-final or ṛ-final. -/

def instruction (a : Ending) : AffixCompetition.Prescription :=
  let ref := if a = .nyat then 124 else 96
  let conditions : AffixCompetition.Conditions :=
    if a = .nyat then [[.rootClass "hal"],[.rootClass "ṛ"]] else [[]]
  ⟨⟨⟨Markers.spell (teaching a),⟨3,1,ref⟩,false⟩,partition a,.direct⟩,conditions⟩

def site : AffixCompetition.Site :=
  ⟨[],.verbal "vañc",[.rootClass "hal"]⟩

def contest (a : Ending) : AffixCompetition.Contest :=
  ⟨.withParibhasas,site,instruction .nyat,instruction .aniyar,
   AffixCompetition.adjoin site (instruction a).suffix⟩

theorem distinct_forms :
    AffixCompetition.Freedom .withParibhasas
      (instruction .nyat).suffix (instruction .aniyar).suffix :=
  (AffixCompetition.relax_iff _ _ _).mp rfl

theorem survives (a : Ending) : AffixCompetition.resolve (contest a) = true := by
  apply (AffixCompetition.exactCompetition.iff_spec _).mpr
  refine Or.inl ⟨(AffixCompetition.conflict_iff _ _ _).mp ?_,?_⟩
  · rfl
  · cases a
    · exact Or.inl ((AffixCompetition.bears_iff _ _ _).mpr rfl)
    · exact Or.inr ⟨distinct_forms,(AffixCompetition.bears_iff _ _ _).mpr rfl⟩

def base (x : Frame) : KrtFormation.Input :=
  {key := "vañc",sounds := [.c "v",.a,.c "n",.c "c"],transitive := transitive x,
   features := if x.obligations.contains x.event then [.necessary] else []}

def proposed (x : Frame) (a : Ending) : KrtFormation.Query :=
  ⟨base x,KrtFormation.assemble (base x) x.role (instruction a).suffix.item.name⟩

def grant (x : Frame) (a : Ending) : Bool :=
  let p := match a with
    | .nyat => KrtFormation.basicNyat
    | .aniyar => KrtFormation.general
  KrtFormation.run p (proposed x a) && AffixCompetition.resolve (contest a)

theorem grant_iff (x : Frame) (a : Ending) : grant x a = true ↔ Domain x := by
  have endOk : KrtFormation.NyatEnd (base x).sounds :=
    Or.inr (Or.inr ⟨"c",[.c "v",.a,.c "n"],rfl⟩)
  have reg (s : String) : KrtFormation.Regular (proposed x a) s ↔
      Domain x ∧ (instruction a).suffix.item.name = s := by
    rw [← KrtFormation.regular_iff]
    have ht := transitive_iff x
    cases h : transitive x <;>
      simp [h] at ht <;>
      simp [proposed,KrtFormation.assemble,KrtFormation.ordinary,base,h,Domain,ht]
  cases a with
  | nyat =>
    simp only [grant,survives,Bool.and_true,KrtFormation.exactBasicNyat.iff_spec,
      proposed, endOk,true_and]
    change KrtFormation.Regular (proposed x .nyat) "ṇyat" ↔ _
    rw [reg]
    exact and_iff_left rfl
  | aniyar =>
    simp [grant,survives,KrtFormation.exactGeneral.iff_spec,reg,
      show (instruction .aniyar).suffix.item.name = "anīyar" from rfl]

/-! The attachment keeps the same event's two readings until the stop
is resolved. We do not pass the semantic features to nasal assimilation. -/

structure Attachment where
  affix : Ending
  sense : Sense
  necessary : Bool

def attach (x : Frame) (a : Ending) : Attachment :=
  ⟨a,x.sense,(base x).features.contains .necessary⟩

theorem attached_need (x : Frame) (a : Ending) :
    (attach x a).necessary = true ↔ x.event ∈ x.obligations := by
  by_cases h : x.event ∈ x.obligations <;> simp [attach,base,h]

def select : Pass Frame Ending Attachment where
  accepts := Domain
  allows x a m := Domain x ∧ m = attach x a
  run x := ([Ending.nyat,.aniyar].filter (grant x)).map fun a => (a,attach x a)
  checked := by
    intro x a m
    have all : a ∈ [Ending.nyat,.aniyar] := by cases a <;> simp
    simp only [List.mem_map,Prod.mk.injEq,List.mem_filter,grant_iff]
    exact ⟨by rintro ⟨_,⟨_,d⟩,rfl,rfl⟩; exact ⟨d,rfl⟩,
      fun ⟨d,h⟩ => ⟨a,⟨all,d⟩,rfl,h.symm⟩⟩
  progress x := ⟨fun h => ⟨.nyat,_,h,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

inductive Stop where
  | c | k
  deriving DecidableEq

def Stop.sound : Stop → Sound
  | .c => .c
  | .k => .k

def Stop.code : Stop → Char
  | .c => 'c'
  | .k => 'k'

def edge (a : Ending) (z : Stop) : RootGrades.Edge :=
  ⟨['v','a','Y'],'c',trigger a,['v','a','Y',z.code]⟩

def preserveMotion (m : Attachment) :=
  RootGrades.motionRun (edge m.affix .c) (m.sense == .motion)

def preserveNeed (m : Attachment) :=
  RootGrades.necessaryRun (edge m.affix .c,m.necessary)

def stop (m : Attachment) : Stop :=
  if preserveMotion m || preserveNeed m then .c
  else if RootGrades.velarRun (edge m.affix .k) then .k else .c

theorem velar_iff (a : Ending) :
    RootGrades.velarRun (edge a .k) = true ↔ a = .nyat := by
  rw [RootGrades.exactVelar.iff_spec]
  cases a <;> simp [RootGrades.Velar,RootGrades.Trigger,edge,Stop.code,
    (marked _).2.2.2.2.2.2]

theorem motion_iff (m : Attachment) :
    preserveMotion m = true ↔ m.sense = .motion ∧ m.affix = .nyat := by
  unfold preserveMotion
  rw [RootGrades.exactMotion.iff_spec (edge m.affix .c,m.sense == .motion)]
  rcases m with ⟨a,s,n⟩
  cases a <;> simp [RootGrades.Motion,RootGrades.Trigger,edge,Stop.code,
    (marked _).2.2.2.2.2.2]

theorem need_iff (m : Attachment) :
    preserveNeed m = true ↔ m.necessary = true ∧ m.affix = .nyat := by
  rw [preserveNeed,RootGrades.exactNecessary.iff_spec]
  rcases m with ⟨a,s,n⟩
  cases a with
  | nyat =>
    exact ⟨fun h => ⟨h.1,rfl⟩,fun h => ⟨h.1,rfl,Or.inl rfl,rfl⟩⟩
  | aniyar =>
    exact ⟨fun h => False.elim (by cases h.2.1),fun h => False.elim (by cases h.2)⟩

def Change (m : Attachment) (z : Stop) :=
  (z = .k ∧ m.affix = .nyat ∧ m.sense = .bending ∧ m.necessary = false) ∨
  (z = .c ∧ (m.affix = .aniyar ∨ m.sense = .motion ∨ m.necessary = true))

theorem stop_iff (m : Attachment) (z : Stop) : z = stop m ↔ Change m z := by
  simp only [stop,Bool.or_eq_true,motion_iff,need_iff,velar_iff]
  rcases m with ⟨a,s,b⟩
  cases a <;> cases s <;> cases b <;> simp [Change]

structure Junction where
  affix : Ending
  finalStop : Stop

def substitute : Pass Attachment Unit Junction where
  accepts _ := True
  allows m _ j := j.affix = m.affix ∧ Change m j.finalStop
  run m := [((),⟨m.affix,stop m⟩)]
  checked := by
    rintro m ⟨⟩ ⟨a,z⟩
    simp [stop_iff]
  progress m := ⟨fun _ => ⟨(),⟨m.affix,stop m⟩,rfl,(stop_iff _ _).mp rfl⟩,fun _ => trivial⟩

/-! The very same stop conditions both internal nasal operations. -/

def contact (z : Stop) : Sibilants.Contact :=
  {Sibilants.propose (Sibilants.lit .n) (Sibilants.lit z.sound) .anusvara with
    endPada := false, startPada := false, before := [Sibilants.lit .v,Sibilants.lit .a]}

def medial (z : Stop) : Segment :=
  if Sibilants.internal (contact z) then .anusvara else .bare .n

theorem medial_eq (z : Stop) : medial z = .anusvara := by
  have good : Sibilants.InternalSpec (contact z) := by
    refine ⟨rfl,rfl,Or.inl rfl,⟨z.sound,rfl,?_⟩,rfl⟩
    cases z <;> decide
  exact if_pos ((Sibilants.exactInternal.iff_spec _).mpr good)

def window (z : Stop) (n : Segment) : Consonants.NasalSite :=
  ⟨medial z,z.sound,true,false,n⟩

def nasals (z : Stop) := Consonants.nasalPaths (window z .anusvara)

def Homorganic (z : Stop) (n : Segment) :=
  (z = .c ∧ n = .bare .«ñ») ∨ (z = .k ∧ n = .bare .«ṅ»)

theorem nasals_iff (z : Stop) (n : Segment) : n ∈ nasals z ↔ Homorganic z n := by
  have path : n ∈ nasals z ↔ Consonants.nasalRun (window z n) = true :=
    List.contains_iff_mem.symm
  rw [path,Consonants.exactAnusvara.iff_spec]
  cases z <;> simp [Consonants.nasalSpec,window,medial_eq,Stop.sound,
    Consonants.NasalPartner,Homorganic]

def nasalText : Segment → String
  | .bare .«ṅ» => "ṅ"
  | .bare .«ñ» => "ñ"
  | _ => ""

def spell (j : Junction) (n : Segment) :=
  "va" ++ nasalText n ++ String.singleton j.finalStop.code ++ Markers.spell (residue j.affix)

def finish : Pass Junction Segment (Ending × String) where
  accepts _ := True
  allows j n r := Homorganic j.finalStop n ∧ r = (j.affix,spell j n)
  run j := (nasals j.finalStop).map fun n => (n,(j.affix,spell j n))
  checked := by
    intro j n r
    simp only [List.mem_map,Prod.mk.injEq,nasals_iff]
    exact ⟨by rintro ⟨_,h,rfl,rfl⟩; exact ⟨h,rfl⟩,
      fun ⟨h,k⟩ => ⟨n,h,rfl,k.symm⟩⟩
  progress := by
    rintro ⟨a,z⟩
    cases z with
    | c => exact ⟨fun _ => ⟨_,_,Or.inl ⟨rfl,rfl⟩,rfl⟩,fun _ => trivial⟩
    | k => exact ⟨fun _ => ⟨_,_,Or.inr ⟨rfl,rfl⟩,rfl⟩,fun _ => trivial⟩

theorem feeds : substitute.Feeds finish := fun _ _ _ _ => trivial
def realize := substitute.chain finish feeds
theorem ready : select.Feeds realize := fun _ _ _ _ => trivial
def pipeline := select.chain realize ready
def derive (x : Frame) := pipeline.outputs x

theorem realize_iff (m : Attachment) (a : Ending) (w : String) :
    (a,w) ∈ realize.outputs m ↔
    a = m.affix ∧ ((Change m .k ∧ w = "vaṅk" ++ tailText a) ∨
                   (Change m .c ∧ w = "vañc" ++ tailText a)) := by
  rw [Pass.realizes]
  change (∃ p : Unit × Junction × Segment,
    (p.2.1.affix = m.affix ∧ Change m p.2.1.finalStop) ∧
    Homorganic p.2.1.finalStop p.2.2 ∧ (a,w) = (p.2.1.affix,spell p.2.1 p.2.2)) ↔ _
  have hk (b : Ending) : spell ⟨b,.k⟩ (.bare .«ṅ») = "vaṅk" ++ tailText b := by
    cases b <;> rfl
  have hc (b : Ending) : spell ⟨b,.c⟩ (.bare .«ñ») = "vañc" ++ tailText b := by
    cases b <;> rfl
  constructor
  · rintro ⟨⟨_,⟨b,z⟩,n⟩,⟨h,f⟩,d,e⟩
    change b = m.affix at h
    change Change m z at f
    change Homorganic z n at d
    change (a,w) = (b,spell ⟨b,z⟩ n) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨h,Or.inr ⟨f,hc _⟩⟩
    · exact ⟨h,Or.inl ⟨f,hk _⟩⟩
  · rintro ⟨h,⟨f,rfl⟩|⟨f,rfl⟩⟩
    · exact ⟨((),⟨a,.k⟩,.bare .«ṅ»),⟨h,f⟩,Or.inr ⟨rfl,rfl⟩,
        congrArg (Prod.mk a) (hk a).symm⟩
    · exact ⟨((),⟨a,.c⟩,.bare .«ñ»),⟨h,f⟩,Or.inl ⟨rfl,rfl⟩,
        congrArg (Prod.mk a) (hc a).symm⟩

/-- Criterion on the input evidence and the observed stem only. -/
def Licensed (x : Frame) (a : Ending) (w : String) :=
  Domain x ∧
  ((a = .nyat ∧ x.sense = .bending ∧ x.event ∉ x.obligations) ∧
    w = "vaṅk" ++ tailText a ∨
   (a = .aniyar ∨ x.sense = .motion ∨ x.event ∈ x.obligations) ∧
    w = "vañc" ++ tailText a)

-- connects: Panini.Certified.KrtFormation | Panini.Certified.RootGrades | complete | Only a surviving ṇyat can change vañc to the velar series, with motion and necessity independently protecting the palatal.
-- connects: Panini.Certified.AffixCompetition | Panini.Certified.RootGrades | complete | Different marker-free shapes leave both offers alive but only one carries the relevant marker history.
-- connects: Panini.Certified.RootGrades | Panini.Certified.Sibilants | complete | The stop actually chosen by the affix and sense supplies the right member of the internal n contact.
-- connects: Panini.Certified.Sibilants | Panini.Certified.Consonants | complete | The resulting anusvāra takes the compulsory place of that same stop before the selected residue.
theorem complete (x : Frame) (a : Ending) (w : String) :
    (a,w) ∈ derive x ↔ Licensed x a w := by
  rw [derive,pipeline,Pass.outputs_chain,List.mem_flatMap]
  have sel (m : Attachment) : m ∈ select.outputs x ↔ ∃ b, Domain x ∧ m = attach x b :=
    select.realizes _ _
  have step (b : Ending) : (a,w) ∈ realize.outputs (attach x b) ↔
      a = b ∧ ((b = .nyat ∧ x.sense = .bending ∧ x.event ∉ x.obligations) ∧
          w = "vaṅk" ++ tailText a ∨
        (b = .aniyar ∨ x.sense = .motion ∨ x.event ∈ x.obligations) ∧
          w = "vañc" ++ tailText a) := by
    rw [realize_iff]
    have need := attached_need x b
    simp only [Change,← Bool.not_eq_true,need]
    simp [attach]
  constructor
  · rintro ⟨m,h,k⟩
    obtain ⟨b,d,rfl⟩ := (sel m).mp h
    obtain ⟨rfl,e⟩ := (step b).mp k
    exact ⟨d,e⟩
  · rintro ⟨d,e⟩
    exact ⟨attach x a,(sel _).mpr ⟨a,d,rfl⟩,(step a).mpr ⟨rfl,e⟩⟩

/-- The velar nasal diagnoses the conjunction of both negative conditions
on the marked branch. Failure on either condition restores the palatal. -/
theorem velar_exact (x : Frame) :
    (.nyat,"vaṅkya") ∈ derive x ↔
      Domain x ∧ x.sense = .bending ∧ x.event ∉ x.obligations := by
  simp [complete,Licensed,tailText]

/-- Each successful attachment has a continuation, even if the competing
one also has one. The non-triggering anīyar branch supplies a witness. -/
theorem progress (x : Frame) (h : Domain x) :
    (.aniyar,"vañcanīya") ∈ derive x ∧ ∀ a, ∃ w, (a,w) ∈ derive x := by
  refine ⟨(complete _ _ _).mpr ⟨h,Or.inr ⟨Or.inl rfl,rfl⟩⟩,?_⟩
  intro a
  obtain ⟨_,⟨b,w⟩,good⟩ := (realize.progress (attach x a)).mp trivial
  have hw := (realize.realizes _ _).mpr ⟨_,good⟩
  have hb : b = a := ((realize_iff _ _ _).mp hw).1
  subst b
  refine ⟨w,?_⟩
  rw [derive,pipeline,Pass.outputs_chain,List.mem_flatMap]
  exact ⟨attach x a,(select.realizes _ _).mpr ⟨a,h,rfl⟩,hw⟩

/-- All searches are structural on the supplied lists. Three passes
consider two endings and make one stop and one nasal per admitted ending. -/
theorem bound (x : Frame) :
    (Domain x ∧ (derive x).length = 2) ∨ (¬ Domain x ∧ derive x = []) := by
  have single (m : Attachment) : (realize.outputs m).length = 1 := by
    rw [realize,Pass.outputs_chain]
    change (finish.outputs ⟨m.affix,stop m⟩ ++ []).length = 1
    simp only [List.append_nil,Pass.outputs,finish,List.length_map]
    cases stop m <;> rfl
  rw [derive,pipeline,Pass.outputs_chain]
  by_cases d : Domain x
  · left
    refine ⟨d,?_⟩
    have both : select.outputs x = [attach x .nyat,attach x .aniyar] := by
      simp [Pass.outputs,select,grant_iff,d]
    simp [both,single]
  · right
    refine ⟨d,?_⟩
    have none : select.outputs x = [] := by simp [Pass.outputs,select,grant_iff,d]
    simp [none]

def wood : Frame := ⟨7,.bending,.object,[(7,3)],[8]⟩

theorem controls :
    derive wood = [(.nyat,"vaṅkya"),(.aniyar,"vañcanīya")] ∧
    derive {wood with sense := .motion} = [(.nyat,"vañcya"),(.aniyar,"vañcanīya")] ∧
    derive {wood with obligations := [7]} = [(.nyat,"vañcya"),(.aniyar,"vañcanīya")] ∧
    derive {wood with objects := [(8,3)]} = [] ∧
    derive {wood with role := .agent} = [] ∧
    derive {wood with role := .action, objects := [(8,3)]} =
      [(.nyat,"vaṅkya"),(.aniyar,"vañcanīya")] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem near_misses :
    (.nyat,"vañkya") ∉ derive wood ∧
    (.nyat,"vaṅcya") ∉ derive wood ∧
    (.aniyar,"vaṅkanīya") ∉ derive wood ∧
    (.nyat,"vaṅkya") ∉ derive {wood with sense := .motion} := by
  simp [complete,Licensed,wood,tailText]

end Panini.Whole.StopChange
