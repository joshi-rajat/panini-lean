import Panini.Whole.SchoolStudy
import Panini.Whole.GodsTone
import Panini.Whole.Nominal
import Panini.Certified.RegionalSense
import Panini.Certified.CompoundGender
import Panini.Certified.FirstAccent

/-!
# A title and its readers have the same stem. Which accent survives?

* Kāśikā and Nyāsa on 6.2.36 distinguish āpiśalapāṇinīyāḥ (pupils)
  from āpiśalapāṇinīye śāstre (the two works). They also give the
  pupils pāṇinīyarauḍhīyāḥ, with a medial high in pāṇinīya. Nyāsa
  gives both the lexical pitches and the route by way of a text.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.36.htm
* Kāśikā on 4.3.101 takes promulgation, distinct from authorship.
  The accusative and the loss of the new study suffix are 4.2.59,64
  in the project's Kāśikā numbering (58,63 in the Nyāsa references).
  Nyāsa on proktāl luk points out the effect on the accent of pāṇinīya.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.101.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.59.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.64.htm
* Take the joined enumerative reading of ca. Exclude the collective
  imposed on closely linked study names by 2.4.5. The proximity facts
  are contextual inputs. Only the coordinate route is tested here.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.29.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.5.htm
* The final high predicted for the works is the 6.1.223 background.
  The named pairs are outside the separate list in 6.2.37. GodsTone
  already handles that list. SchoolStudy stops at the outer suffix.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.223.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.37.htm

Assume the cited title lexicon (inner suffix realization and pitch),
member order, distinct populations, internal suP loss and unchanged
junction. Only two individual neuter works or two masculine plural
groups of readers, nominative at pause. Excludes direct disciples,
Vedic branch names, other senses and intervening rules. The second
pair as two works is a prediction. The pitch tier is at compound
stem level, before dependent pitches and any external accent rules.
The accompanying unaccented word is inflected separately on the
same analysis. No inference of source histories from bare spelling.
-/
namespace Panini.Whole.SchoolTone

open Batch Certified
open GodsTone (Tier)

inductive Title where
  | apisala | paniniya | raudhiya

def Title.teacher : Title → String
  | .apisala => "āpiśali"
  | .paniniya => "pāṇini"
  | .raudhiya => "rauḍhi"

def Title.slp : Title → String
  | .apisala => "ApiSala"
  | .paniniya => "pARinIya"
  | .raudhiya => "rOQIya"

def Title.key (t : Title) := SchoolStudy.citation t.slp

/-- The initial slot is low in each of these three titles. -/
def Title.tail : Title → Tier
  | .apisala => [.low,.low,.high]
  | .paniniya => [.low,.high,.low]
  | .raudhiya => [.high,.low]

inductive Pairing where
  | first | second

def Pairing.left : Pairing → Title
  | .first => .apisala
  | .second => .paniniya

def Pairing.right : Pairing → Title
  | .first => .paniniya
  | .second => .raudhiya

/-- The optional relation is an actual accusative dependency for
studying the work. For the books only the instrumental frame occurs. -/
structure Side where
  speaker : RegionalSense.Site
  study : Option Associations.Frame
  slot : B018.Sup
  quantity : Nat

def Side.id (a : Side) := match a.study with
  | none => a.speaker.head
  | some f => f.focus

def lesson (a : Side) (f : Associations.Frame) : SchoolStudy.Input :=
  {frame := f, sense := .reads, origin := .prokta a.speaker.stem 101 .other}

def named (t : Title) (a : Side) :=
  RegionalSense.expounded a.speaker && a.speaker.stem == t.teacher

def Named (t : Title) (a : Side) :=
  RegionalSense.Expounded a.speaker ∧ a.speaker.stem = t.teacher

theorem named_iff (t : Title) (a : Side) : named t a = true ↔ Named t a := by
  rw [named, Bool.and_eq_true, RegionalSense.exactExpounded.iff_spec, beq_iff_eq]
  rfl

/-- The result has to identify the very work in the preceding frame
and the lexical stem to be used as the next member. -/
def reads (t : Title) (a : Side) (f : Associations.Frame) :=
  (SchoolStudy.pipeline.outputs (lesson a f)).contains (.silent a.speaker.head t.slp "aṇ")

def Studies (t : Title) (a : Side) (f : Associations.Frame) :=
  SchoolStudy.Eligible (lesson a f) ∧ f.source.token = a.speaker.head ∧
  f.source.stem = t.slp ∧ ∃ g, SchoolStudy.Wins (lesson a f) g ∧ g.mark = "aṇ"

theorem reads_iff (t : Title) (a : Side) (f : Associations.Frame) :
    reads t a f = true ↔ Studies t a f := by
  have loss : SchoolStudy.Loss (lesson a f) := .inl ⟨a.speaker.stem,rfl⟩
  rw [reads,List.contains_iff_mem,SchoolStudy.effect_iff]
  simp only [SchoolStudy.Licensed,SchoolStudy.Derivative,loss,true_and,not_true_eq_false,
    false_and,or_false,SchoolStudy.Output.silent.injEq,Studies]
  apply and_congr_right
  intro _
  constructor
  · rintro (⟨g,h,e,k,v⟩ | ⟨_,_,bad⟩)
    · exact ⟨e.symm,k.symm,g,h,v.symm⟩
    · contradiction
  · rintro ⟨e,k,g,h,v⟩
    exact .inl ⟨g,h,e.symm,k.symm,v.symm⟩

def pupil (t : Title) (a : Side) := a.study.any (reads t a)

def available (t : Title) (a : Side) :=
  named t a && match a.study with
    | none => B018.numberAt a.slot.val == .eka && Nominal.acceptsNumber .nom a.quantity .sg
    | some f => B018.numberAt a.slot.val == .bahu && Nominal.acceptsNumber .nom a.quantity .pl &&
        reads t a f

def Source (t : Title) (a : Side) :=
  Named t a ∧ match a.study with
    | none => B018.numberAt a.slot.val = .eka ∧ a.quantity = 1
    | some f => B018.numberAt a.slot.val = .bahu ∧ 3 ≤ a.quantity ∧ Studies t a f

-- connects: Panini.Certified.RegionalSense | Panini.Whole.SchoolStudy | available_iff | The head of the promulgation must be the actual accusative whose study derivative loses aṇ before joining.
theorem available_iff (t : Title) (a : Side) : available t a = true ↔ Source t a := by
  cases h : a.study <;>
    simp [available,Source,h,named_iff,Nominal.number_iff,Nominal.Numbered,reads_iff,and_assoc]

theorem transfer {t : Title} {a : Side} (h : Source t a) :
    pupil t a = a.study.isSome := by
  cases e : a.study with
  | none => simp [pupil,e]
  | some f =>
    have s := h.2
    rw [e] at s
    exact (show pupil t a = true by simp [pupil,e,reads_iff,s.2.2]).trans
      (by simp [e])

structure Input where
  pair : Pairing
  a : Side
  b : Side
  ca : B023.Ca
  practiceClose : Bool := false
  textClose : Bool := false

def part (t : Title) (a : Side) : GodsTone.Part :=
  ⟨⟨⟨a.id,t.key,.sup a.slot⟩,1,a.id,a.id,false⟩,t.slp,⟨.low,.low⟩,
    t.tail.map fun p => ⟨p,.low⟩⟩

def pair (i : Input) : GodsTone.Pair := ⟨part i.pair.left i.a, part i.pair.right i.b⟩
def total (i : Input) := i.a.quantity + i.b.quantity
def joint (i : Input) : GodsTone.Input := ⟨pair i,.conjunct i.ca (total i)⟩

/-- Check disjointness against every number column of 6.2.37. -/
theorem outside_list (i : Input) : ¬ GodsTone.Listed (pair i) (total i) := by
  rintro ⟨n,_,listed⟩
  have absent (p : Pairing) (c : FurtherPitch.Number) :
      (p.left.key,p.right.key) ∉ FurtherPitch.listedPairs c := by
    cases p <;> cases c <;> decide
  exact absent i.pair _ ((FurtherPitch.listedPairs_iff ..).mpr listed)

def background (i : Input) :=
  (GodsTone.run (joint i)).contains (.final,GodsTone.last (pair i))

theorem background_iff (i : Input) : background i = true ↔ GodsTone.Domain (joint i) := by
  rw [background,List.contains_iff_mem,GodsTone.run_iff]
  refine ⟨And.left, fun h => ⟨h,.inl ?_,(FurtherPitch.ordinary_iff _).mpr rfl⟩⟩
  exact fun p => outside_list i p.2

def Both (i : Input) := i.a.study.isSome = true ∧ i.b.study.isSome = true

def Sources (i : Input) :=
  Source i.pair.left i.a ∧ Source i.pair.right i.b ∧ i.a.study.isSome = i.b.study.isSome

def sources (i : Input) :=
  available i.pair.left i.a && available i.pair.right i.b &&
    i.a.study.isSome == i.b.study.isSome

theorem sources_iff (i : Input) : sources i = true ↔ Sources i := by
  simp [sources,Sources,available_iff,and_assoc]

def together (i : Input) : CompoundGender.Series :=
  {kind := .dvandva, left := {namedByStudy := pupil i.pair.left i.a},
    right := {namedByStudy := pupil i.pair.right i.b},
    practiceClose := i.practiceClose, textClose := i.textClose}

def collective (i : Input) :=
  CompoundGender.check (CompoundGender.numberActions .study) ⟨together i,.collective⟩

def Near (i : Input) := Both i ∧ (i.practiceClose = true ∨ i.textClose = true)

-- connects: Panini.Whole.SchoolStudy | Panini.Certified.CompoundGender | collective_iff | Study provenance on both sides is necessary before proximity can displace enumeration.
theorem collective_iff (i : Input) (h : Sources i) : collective i = true ↔ Near i := by
  rw [collective,CompoundGender.exactStudy.iff_spec]
  simp [CompoundGender.numberSpec,CompoundGender.applicability,CompoundGender.Series.words,
    together,transfer h.1,transfer h.2.1,Near,Both]

def Domain (i : Input) := Sources i ∧ GodsTone.Domain (joint i) ∧ ¬ Near i
def admitPair (i : Input) := sources i && (background i && !collective i)

theorem admit_iff (i : Input) : admitPair i = true ↔ Domain i := by
  rw [admitPair,Bool.and_eq_true,sources_iff,Domain]
  apply and_congr_right
  intro h
  simp only [Bool.and_eq_true,background_iff,← collective_iff i h]
  cases collective i <;> simp

/-! The retained contour must pass the independent all-members test.
   Even a perfectly good 6.1.223 reading then loses priority. -/

def member (t : Title) (a : Side) : FirstAccent.Member :=
  {key := t.key, tones := ((part t a).member.all.map CompoundPitch.Beat.lexical).map GodsTone.mark,
   number := if B018.numberAt a.slot.val = .bahu then .pl else .sg,
   students := pupil t a, teacherSubordinate := named t a}

def series (i : Input) : FirstAccent.Series :=
  {first := member i.pair.left i.a, last := member i.pair.right i.b,
   out := (GodsTone.keep (pair i)).map GodsTone.mark}

def wins (i : Input) := FirstAccent.keepSeries FirstAccent.pupils (series i)

theorem lexical_event (i : Input) : FirstAccent.SeriesEvent (series i) := by
  have m : GodsTone.Marked (pair i) := by
    apply (GodsTone.noticed_iff _).mp
    rcases i with ⟨p,_,_,_,_,_⟩
    cases p <;> rfl
  have r := (GodsTone.event (pair i) .other .none []).mpr m
  simp only [FirstAccent.SeriesEvent,FirstAccent.Series.earlier,List.mem_singleton,
    exists_eq_left,List.flatMap_cons,List.flatMap_nil,List.append_nil,series,member,
    List.length_map]
  exact r

-- connects: Panini.Whole.SchoolStudy | Panini.Certified.FirstAccent | wins_iff | Silent aṇ on the two linked study objects yields the student denotations for 6.2.36. Titles alone do not suffice.
theorem wins_iff (i : Input) (h : Sources i) : wins i = true ↔ Both i := by
  rw [wins,FirstAccent.exactPupils.iff_spec,FirstAccent.Pupils,
    and_iff_left (lexical_event i)]
  simp [series,FirstAccent.Series.allMembers,FirstAccent.Series.earlier,member,
    transfer h.1,transfer h.2.1,named_iff,h.1.1,h.2.1.1,Both]

def request (i : Input) : Nominal.Request :=
  ⟨i.pair.left.key ++ i.pair.right.key,if i.a.study.isSome then .masc else .neuter,
    .nom,total i⟩

theorem ready (i : Input) (h : Domain i) : Nominal.Domain (request i) := by
  constructor
  · have parses (p : Pairing) : ∃ b, Nominal.BaseOf (p.left.key ++ p.right.key) b := by
      cases p
      · exact ⟨"āpiśalapāṇinīy",(Nominal.parse_iff ..).mp (by decide)⟩
      · exact ⟨"pāṇinīyarauḍhīy",(Nominal.parse_iff ..).mp (by decide)⟩
    exact parses i.pair
  · have joined : GodsTone.Joint (pair i) i.ca (total i) := h.2.1.2.2
    change 0 < total i
    rcases joined.2 with ⟨_,h⟩ | ⟨_,h⟩ <;> omega

abbrev Result := String × Tier

def run (i : Input) : List (GodsTone.Choice × Result) :=
  if admitPair i then
    let words := (Nominal.grammar false).outputs (request i)
    if wins i then words.map fun w => (.retained,w,GodsTone.keep (pair i))
    else words.map fun w => (.final,w,GodsTone.last (pair i))
  else []

def Tone (i : Input) (t : Tier) : GodsTone.Choice → Prop
  | .retained => Both i ∧ CompoundPitch.Realizes .lexical (pair i).site t
  | .final => ¬ Both i ∧ FurtherPitch.Ordinary (GodsTone.readAt (pair i) t)

def Licenses (i : Input) (c : GodsTone.Choice) (o : Result) :=
  Domain i ∧ (∃ h, Nominal.Licenses (request i) h o.1) ∧ Tone i o.2 c

-- connects: Panini.Whole.GodsTone | Panini.Certified.FirstAccent | complete | A valid coordinated final high survives exactly when the two title histories do not jointly force pupil retention.
-- connects: Panini.Certified.CompoundGender | Panini.Whole.Nominal | complete | The noncollective construction gives the nominative grammar the sum of the referents of both supported members.
theorem complete (i : Input) (c : GodsTone.Choice) (o : Result) :
    (c,o) ∈ run i ↔ Licenses i c o := by
  rcases o with ⟨w,t⟩
  unfold run
  split
  · rename_i e
    have d := (admit_iff i).mp e
    have final : FurtherPitch.Ordinary (GodsTone.readAt (pair i) t) ↔
        t = GodsTone.last (pair i) := FurtherPitch.ordinary_iff _
    have mapped (ws : List String) (d k : GodsTone.Choice) (u : Tier) :
        (d,w,t) ∈ ws.map (fun z => (k,z,u)) ↔ d = k ∧ w ∈ ws ∧ t = u := by
      rw [List.mem_map]
      constructor
      · rintro ⟨_,m,e⟩
        cases e
        exact ⟨rfl,m,rfl⟩
      · rintro ⟨rfl,m,rfl⟩
        exact ⟨w,m,rfl⟩
    simp only [Licenses,d,true_and,← Nominal.words false,← wins_iff i d.1]
    cases hv : wins i <;> cases c <;>
      simp only [Bool.false_eq_true,if_false,if_true,mapped] <;>
      simp [Tone,final,CompoundPitch.realizes_iff,GodsTone.keep,← wins_iff i d.1,hv]
  · rename_i no
    have bad : ¬ Domain i := fun h => no ((admit_iff i).mpr h)
    simp [Licenses,bad]

theorem progress (i : Input) : Domain i ↔ ∃ c o, Licenses i c o := by
  constructor
  · intro h
    have valid := (Nominal.total_iff false (request i)).mpr (ready i h)
    obtain ⟨path,w,proof⟩ := ((Nominal.grammar false).progress (request i)).mp
      (((Nominal.grammar false).productive (request i)).mpr valid)
    have ok : Nominal.Licenses (request i) path w :=
      (Nominal.sound_complete ..).mp (((Nominal.grammar false).checked ..).mpr proof)
    by_cases both : Both i
    · exact ⟨.retained,(w,GodsTone.keep (pair i)),h,⟨path,ok⟩,
        both,(CompoundPitch.realizes_iff ..).mpr rfl⟩
    · exact ⟨.final,(w,GodsTone.last (pair i)),h,⟨path,ok⟩,
        both,(FurtherPitch.ordinary_iff _).mpr rfl⟩
  · rintro ⟨_,_,h,_,_⟩
    exact h

def pass : Pass Input GodsTone.Choice Result :=
  ⟨Domain,Licenses,run,complete,progress⟩

/-- All subroutines traverse finite evidence. Two study lookups feed
one compound check and a single nominative with no ablative option. -/
theorem bound (i : Input) : (run i).length = if admitPair i then 1 else 0 := by
  unfold run
  split
  · rename_i h
    have legal := ready i ((admit_iff i).mp h)
    obtain ⟨b,hb⟩ := legal.1
    have num : ∃ n, Nominal.Numbered (request i).count n := by
      by_cases a : (request i).count = 1
      · exact ⟨.sg,a⟩
      by_cases b : (request i).count = 2
      · exact ⟨.du,b⟩
      have pos := legal.2
      exact ⟨.pl,show 3 ≤ (request i).count by omega⟩
    obtain ⟨n,hn⟩ := num
    have size := Nominal.multiplicity false (request i) b n hb hn
    have nom : (request i).cas ≠ .abl := by exact B063.Case.noConfusion
    simp only [nom,false_and,if_false] at size
    split <;> rw [List.length_map,show ((Nominal.grammar false).outputs (request i)).length = 1
      from (List.length_map ..).trans size]
  · rfl

theorem priority (i : Input) (h : Domain i) (s : Both i) :
    background i = true ∧ ∀ w, (w,GodsTone.last (pair i)) ∉ pass.outputs i := by
  refine ⟨(background_iff i).mpr h.2.1,?_⟩
  intro w
  rw [Pass.realizes]
  rintro ⟨c,_,_,r⟩
  cases c with
  | retained => exact GodsTone.distinct _ ((CompoundPitch.realizes_iff ..).mp r.2)
  | final => exact r.1 s

private def side (name key : String) (n : Nat) (learn : Bool) : Side :=
  {speaker :=
     {stem := name,role := .ins,sense := .expounded,
      source := n,head := n+1,order := [n,n+1],links := [(n,n+1)]}
   study := if learn then some ⟨⟨n+1,key,.sup 3⟩,n+2,[n+1,n+2],[(n+1,n+2)]⟩ else none
   slot := if learn then 2 else 0
   quantity := if learn then n+2 else 1}

private def test (learn : Bool) : Input :=
  ⟨.first,side "āpiśali" "ApiSala" 1 learn,side "pāṇini" "pARinIya" 4 learn,
    .itaretara,false,false⟩

private def nextPair : Input :=
  ⟨.second,side "pāṇini" "pARinIya" 1 true,side "rauḍhi" "rOQIya" 4 true,
    .itaretara,false,false⟩

set_option maxRecDepth 4096 in
theorem contrast :
    run (test true) =
      [(.retained,"āpiśalapāṇinīyāḥ",[.low,.low,.low,.high,.low,.low,.low,.low])] ∧
    run (test false) =
      [(.final,"āpiśalapāṇinīye",[.low,.low,.low,.low,.low,.low,.low,.high])] ∧
    run nextPair = [(.retained,"pāṇinīyarauḍhīyāḥ",[.low,.low,.high,.low,.low,.low,.low])] := by
  decide +kernel

private def switched : Input :=
  {test true with b := {(test true).b with
    study := some ⟨⟨15,"pARinIya",.sup 3⟩,6,[15,6],[(15,6)]⟩}}

set_option maxRecDepth 4096 in
theorem controls :
    run switched = [] ∧ run {test true with ca := .anvacaya} = [] ∧
    run {test true with practiceClose := true} = [] ∧
    run {test true with a := {(test true).a with slot := 5}} = [] ∧
    run {test false with b := {(test false).b with
      speaker := {(test false).b.speaker with sense := .authored}}} = [] := by
  decide +kernel

end Panini.Whole.SchoolTone
