import Panini.Whole.FinalCluster
import Panini.Whole.CopyStem
import Panini.Whole.StrideVoice
import Panini.Whole.DivStem
import Panini.Certified.RootFormation
import Panini.Certified.GradeLocus
import Panini.Certified.EndingChanges
import Panini.Certified.ConsonantChoice

/-!
# The two audible ya's of ni + gṝ in swallowing

Kāśikā at 8.2.20 actually contrasts nijegilyate with nigīryate. Nyāsa
there identifies the passive yak, names 7.1.100 before copying and
invokes 8.2.77 on the passive. Follow the narrower tudādi reading.
Nyāsa at 3.1.24 explicitly loses r and y from the first occurrence,
grades the copy and changes the radical r to l.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.20.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.62.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.77.htm

IntenseBase lacks gṝ. VoiceSense takes vowel-initial śa, FinalR takes
niṣṭhā and the kṛp future in VedicAugment has a different root and sign.
Here the marker erasure that hides the contrast also leaves the evidence
for blocking guṇa. Later, the actual result of 8.2.20 feeds 8.2.77.

Fixed ordinary third singular present with attached ni, middle ending
entitlement and direct attachment. The analysis supplies a transitive
swallowing event, two distinct participants, the participant expressed
by the ending, and contextual targets of censure. We ask only for the
agentive intensive or the simple patient passive. Contextual censure
does not require an intensive on the latter reading. We assume the
ordinary surviving sanādi layer when granted, regular implicit guṇa as
the only competing root grade, and no extra audible class sign. Exclude
ordinary agent forms, passive of an intensive, yaṅ-luk, other gṝ,
Vedic alternatives, accent and external contacts. Both positive forms
are cited. Rejections and the reversed-order spelling are model tests.
-/

namespace Panini.Whole.EndKrp

open Certified Batch Derivation
open B126 (Phone Form)

inductive Sign where
  | yan | yak
  deriving DecidableEq

structure Input where
  event : Nat
  actor : Nat
  patient : Nat
  expressed : Nat
  disapproved : List RootFormation.Target
  occupied : Option PastStems.Marker := none

def scene (x : Input) : RootFormation.Reproach := ⟨"gṝ",x.event,x.disapproved⟩

def passive (x : Input) : PastStems.Input :=
  {root := .lex "gṝ-girati", gana := .tud, preverbs := ["ni"],
   form := .vocalized [.c "g"] .longR [], current := x.occupied,
   meaning := if x.expressed = x.patient then .object else .agent,
   next := .other (Markers.spell (Nitya.raw .atmane)),
   sarva := Absolutives.assigns (Nitya.cover .atmane) .sarvadhatuka}

def permit (x : Input) : Sign → Bool
  | .yan => x.actor != x.patient && x.occupied.isNone && x.expressed == x.actor &&
      RootFormation.run RootFormation.censured ⟨scene x,.add "gṝ" .yan⟩
  | .yak => x.actor != x.patient &&
      PastStems.run PastStems.yak (PastStems.trial (passive x) .yak)

def offers (x : Input) := [Sign.yan,.yak].filter (permit x)

def Common (x : Input) := x.actor ≠ x.patient ∧ x.occupied = none

def Censured (x : Input) :=
  x.expressed = x.actor ∧ RootFormation.Target.event x.event ∈ x.disapproved

def Domain (x : Input) := Common x ∧ (Censured x ∨ x.expressed = x.patient)

def Grant (x : Input) (s : Sign) :=
  Common x ∧ match s with
    | .yan => Censured x
    | .yak => x.expressed = x.patient

theorem permit_iff (x : Input) (s : Sign) : permit x s = true ↔ Grant x s := by
  cases s with
  | yan =>
    rw [permit,Bool.and_eq_true,RootFormation.exactCensure.iff_spec]
    simp [RootFormation.censureSpec,scene,Grant,Common,Censured,and_assoc]
  | yak =>
    have sv : Absolutives.assigns (Nitya.cover .atmane) .sarvadhatuka = true :=
      (Absolutives.exactSarva.iff_spec _).mpr ⟨rfl,.inl ⟨_,_,rfl⟩,rfl⟩
    rw [permit,Bool.and_eq_true,PastStems.exactYak.iff_spec,PastStems.Yak,
      DivStem.gives_iff]
    by_cases h : x.expressed = x.patient <;>
      simp [PastStems.Vacant,PastStems.ActionOrObject,PastStems.trial,passive,sv,
        h,Grant,Common,and_assoc]

theorem offers_iff (x : Input) (s : Sign) : s ∈ offers x ↔ Grant x s := by
  rw [offers,List.mem_filter,permit_iff]
  exact and_iff_right (by cases s <;> simp)

theorem exclusive (x : Input) (a : Grant x .yan) (b : Grant x .yak) : False :=
  a.1.1 (a.2.1.symm.trans b.2)

/-! Track the two deleted markers and the single audible body separately. -/

def log : Sign → Markers.Log
  | .yan => Markers.parse (.affix false false)
      [.c .y,B008.oral .a,.c (.stop .velar .nasal)]
  | .yak => StrideVoice.log .yak

def marks (s : Sign) : List Sound :=
  (Markers.deleted (log s)).filterMap fun
    | .c (.stop .velar .voiceless) => some .k
    | .c (.stop .velar .nasal) => some .«ṅ»
    | _ => none

def audible (s : Sign) : Form :=
  (Markers.audible (log s)).filterMap fun
    | .c .y => some (.p .y)
    | .v .a _ false => some (.p .a)
    | _ => none

theorem logs :
    audible .yan = [.p .y,.p .a] ∧ audible .yak = audible .yan ∧
    marks .yan = [.«ṅ»] ∧ marks .yak = [.k] := ⟨rfl,rfl,rfl,rfl⟩

def block (s : Sign) : GradeLocus.Query :=
  let p : GradeLocus.Position := ⟨1,.«ṛ»,.regular⟩
  ⟨{target := ⟨⟨.grade .guna,false,[p]⟩,p,.guna⟩,
    trigger := 1, ardha := true, onset := (audible s).head?.map Phone.radical,
    events := (marks s).map fun mark => .marker 1 mark .affix},.block⟩

theorem blocked (s : Sign) : GradeLocus.issue GradeLocus.afterMarker (block s) = true := by
  apply (GradeLocus.exactMarker.iff_spec _).mpr
  refine ⟨⟨rfl,rfl,List.mem_singleton.mpr rfl,.inr (.inr (.inl rfl))⟩,?_,.inl rfl⟩
  rw [← GradeLocus.cause_test]
  cases s <;> rfl

def site (s : Sign) : EndingChanges.Liquid :=
  {kind := .root, before := ['g'], focus := 'F',
   grade := if GradeLocus.issue GradeLocus.afterMarker (block s) then none else some .guna,
   result := ['g','i','r']}

def gir : Form := [.p .g,.p .i,.p .r]
def gil : Form := [.p .g,.p .i,.p .l]
def girLong : Form := [.p .g,.ii,.p .r]
def je : Form := [.p .j,.p .e]

def radical (s : Sign) : Option Form :=
  let q := site s
  if EndingChanges.liquidRun false q then
    q.result.mapM fun
      | 'g' => some (.p .g)
      | 'i' => some (.p .i)
      | 'r' => some (.p .r)
      | _ => none
  else none

-- connects: Panini.Certified.GradeLocus | Panini.Certified.EndingChanges | radical_eq | A marker from the granted affix suppresses the competing root grade so that the nonlabial ṝ site yields gir.
theorem radical_eq (s : Sign) : radical s = some gir := by
  have accepted : EndingChanges.liquidRun false (site s) = true := by
    rw [EndingChanges.exactIr.iff_spec]
    refine ⟨⟨rfl,rfl,?_⟩,rfl,?_,rfl⟩
    · simp [site,blocked]
    · rintro ⟨xs,c,e,h⟩
      have k := congrArg List.getLast? e
      simp [site] at k
      subst c
      simp at h
  unfold radical
  dsimp only
  rw [if_pos accepted]
  rfl

/-! The yaṅ branch alone passes the entire recovered gir + ya to
CopyStem. Keep both occurrences separate when applying the two edits. -/

structure Frame where
  sign : Sign
  copy : Form
  root : Form
  tail : Form
  deriving DecidableEq

def host : B123.Host := .two [.g] .i [.r,.y] .a []
def context : CopyStem.Context := {inside := .yang}
abbrev History := CopyStem.Trace × Form
def brief (h : History) := h.1.2.2.2
def rest (h : History) := h.2.drop (brief h).length

def front (h : History) : RepeatedBase.Site :=
  {trigger := h.1.2.1.why, root := "gṝ", focus := (brief h).headD (.p .a),
   rest := (brief h).drop 1, out := (brief h).set 0 (.p .j)}

def grade (h : History) : RepeatedBase.Copy :=
  {trigger := h.1.2.1.why, root := "gṝ", form := (front h).out,
   base := rest h, out := (front h).out.set 1 (.p .e)}

def adjust (h : History) : Option Frame :=
  if RepeatedBase.toPalatal (front h) && RepeatedBase.intensiveGrade (grade h)
  then some ⟨.yan,(grade h).out,(rest h).take 3,(rest h).drop 3⟩
  else none

def prepare (s : Sign) (r : Form) : List Frame :=
  match s with
  | .yan =>
    if CopyStem.render host.text == r ++ audible s then
      (CopyStem.pipeline.run (context,.root 0 host)).filterMap adjust
    else []
  | .yak => [⟨s,[],r,audible s⟩]

def frames (s : Sign) := (radical s).toList.flatMap (prepare s)
def before (s : Sign) : Frame := ⟨s,if s = .yan then je else [],gir,[.p .y,.p .a]⟩

theorem edited : adjust (CopyStem.witness context host) = some (before .yan) := by
  let h := CopyStem.witness context host
  have pal : RepeatedBase.toPalatal (front h) = true := by
    apply (RepeatedBase.exactPalatal.iff_spec _).mpr
    exact ⟨⟨by decide,by decide⟩,.p .j,.inr (.inr (.inl ⟨rfl,rfl⟩)),rfl⟩
  have gu : RepeatedBase.intensiveGrade (grade h) = true := by
    apply (RepeatedBase.exactGrade.iff_spec _).mpr
    exact ⟨.inl rfl,.p .i,[.p .e],.inl ⟨rfl,rfl⟩,[.p .j],rfl,rfl⟩
  change adjust h = _
  rw [adjust,pal,gu]
  rfl

-- connects: Panini.Whole.CopyStem | Panini.Certified.RepeatedBase | frames_eq | The actual reduced gi copy feeds palatalization and guṇa. The following radical and ya are read back from that same run.
theorem frames_eq (s : Sign) : frames s = [before s] := by
  rw [frames,radical_eq]
  cases s with
  | yak => rfl
  | yan =>
    change prepare .yan gir = _
    have host_ok : (CopyStem.render host.text == gir ++ audible .yan) = true := by decide
    rw [prepare,if_pos host_ok,CopyStem.progress context 0 host (.inl ⟨rfl,.inr rfl⟩)]
    simp [edited]

/-! Recover suffix identity from the marker history. The initial for
8.2.21 comes from the audible tail. Neither ya has a vowel onset. -/

def key (s : Sign) := if (marks s).contains .«ṅ» then "yaṅ" else "yak"

def question (f : Frame) : WordEndings.Liquid :=
  {key := "gṝ-girati", affixedToRoot := true, next := key f.sign,
   initial := f.tail.head?, left := f.root.dropLast,
   focus := f.root.getLast?.getD (.p .a), out := f.root.dropLast ++ [.p .l]}

def applyLiquid (f : Frame) :=
  let q := question f
  if WordEndings.intensive q then q.out else f.root

theorem liquid_iff (s : Sign) :
    WordEndings.intensive (question (before s)) = true ↔ s = .yan := by
  rw [WordEndings.exactIntensive.iff_spec]
  have k : key s = "yaṅ" ↔ s = .yan := by cases s <;> decide
  change (WordEndings.GiratiSpec _ ∧ key s = "yaṅ" ∧ _ ∧ _) ↔ _
  rw [k]
  exact ⟨fun h => h.2.1,fun h => ⟨⟨rfl,rfl,rfl,rfl⟩,h,rfl,rfl⟩⟩

theorem no_variation (s : Sign) (w : Form) :
    WordEndings.vowelAffix {question (before s) with out := w} = false := by
  rw [Bool.eq_false_iff,Ne,WordEndings.exactVowelAffix.iff_spec]
  rintro ⟨_,⟨p,e,v⟩,_⟩
  change some (Phone.p .y) = some p at e
  cases Option.some.inj e
  exact (show ¬ WordEndings.Vowel (.p .y) from by unfold WordEndings.Vowel; decide) v

/-! The zero-based offsets in tools/sutras.tsv are 3707 and 3764.
Only the liquid was edited. The earlier vowel quantity is still present. -/

def reading (f : Frame) : ConsonantChoice.Inspection :=
  {observer := ⟨3764,by decide⟩, producer := ⟨3707,by decide⟩,
   old := f.root.map Phone.radical, new := (applyLiquid f).map Phone.radical,
   out := (.new,(applyLiquid f).map Phone.radical)}

def visible (f : Frame) :=
  if ConsonantChoice.inspect (reading f) then applyLiquid f else f.root

theorem read_new (f : Frame) : visible f = applyLiquid f := by
  have ok : ConsonantChoice.inspect (reading f) = true := by
    rw [ConsonantChoice.exactPrior.iff_spec]
    refine .inr ⟨fun bad => ?_,rfl⟩
    have lt : 3764 < 3707 := bad.2.1
    exact (by decide : ¬ 3764 < 3707) lt
  rw [visible,if_pos ok]

def after (s : Sign) := if s = .yan then gil else gir

-- connects: Panini.Certified.WordEndings | Panini.Certified.ConsonantChoice | seen | The marker licenses a change in only one history. At the later contact the new l is already visible.
theorem seen (s : Sign) : visible (before s) = after s := by
  rw [read_new]
  change (if WordEndings.intensive (question (before s)) then (question (before s)).out
    else (before s).root) = after s
  cases s with
  | yan => exact if_pos ((liquid_iff .yan).mpr rfl)
  | yak => exact if_neg (mt (liquid_iff .yak).mp (by decide))

def lengthSite (r tail : Form) : ConsonantChoice.LengthSite :=
  {earlier := (r.take 1).map Phone.radical, focus := .i,
   remaining := (r.drop 2).map Phone.radical, right := tail.map Phone.radical, out := .ii}

def lengthen (r tail : Form) : Form :=
  if ConsonantChoice.longContact (lengthSite r tail) then r.set 1 .ii else r

theorem long_iff (last : Sound) :
    ConsonantChoice.longContact
      (lengthSite [.p .g,.p .i,.p last] [.p .y,.p .a]) = true ↔ last = .r ∨ last = .v := by
  rw [ConsonantChoice.exactLongContact.iff_spec]
  constructor
  · rintro ⟨⟨⟨_,e⟩,_⟩,_⟩
    change [last] = [Sound.r] ∨ [last] = [Sound.v] at e
    simpa using e
  · intro h
    have k : [last] = [Sound.r] ∨ [last] = [Sound.v] := by simpa using h
    exact ⟨⟨⟨rfl,k⟩,.y,[.a],rfl,(ConsonantChoice.hal_iff _).mp rfl⟩,
      .inl ⟨.inl rfl,rfl⟩⟩

def finalRoot (s : Sign) := if s = .yan then gil else girLong

-- connects: Panini.Certified.WordEndings | Panini.Certified.ConsonantChoice | priority | Applying lengthening to the pre-edit root would always give gīr, but after the mandatory lateral only yak retains the required r.
theorem priority (s : Sign) :
    lengthen (before s).root (before s).tail = girLong ∧
    lengthen (visible (before s)) (before s).tail = finalRoot s := by
  rw [seen]
  have yes := (long_iff .r).mpr (.inl rfl)
  have no := mt (long_iff .l).mp (by decide)
  constructor
  · unfold lengthen
    exact if_pos yes
  · cases s with
    | yan => exact if_neg no
    | yak => exact if_pos yes

/-- Even a function of both the pre-edit radical and the audible
affix cannot recover the correct quantity and liquid on both paths.
This is a local window claim. The copy lies outside that window. -/
theorem history_needed :
    ¬ ∃ predict : Form → Form → Form, ∀ s : Sign,
      predict (before s).root (before s).tail =
        lengthen (visible (before s)) (before s).tail := by
  rintro ⟨predict,agree⟩
  have a := (agree .yan).trans (priority .yan).2
  have b := (agree .yak).trans (priority .yak).2
  exact (show gil ≠ girLong from by decide) (a.symm.trans b)

structure Trace where
  formation : Frame
  atContact : Form
  result : Form
  deriving DecidableEq

def word (f : Frame) (root : Form) :=
  "ni" ++ FinalCluster.spell (f.copy ++ root ++ f.tail) ++ Markers.endingText .atmane .praSg

def finish (f : Frame) : Trace × String :=
  let r := visible f
  let u := lengthen r f.tail
  (⟨f,r,u⟩,word f u)

def run (x : Input) : List (Trace × String) :=
  (offers x).flatMap fun s => (frames s).map finish

def witness (s : Sign) : Trace := ⟨before s,after s,finalRoot s⟩
def surface : Sign → String
  | .yan => "nijegilyate"
  | .yak => "nigīryate"

theorem continues (s : Sign) :
    (frames s).map finish = [(witness s,surface s)] := by
  have eq : finish (before s) = (witness s,surface s) := by
    unfold finish
    dsimp only
    rw [(priority s).2,seen]
    cases s <;> rfl
  rw [frames_eq,List.map_singleton,eq]

/-- Independent participant, segment and citation criterion. Neither the
marker test, the selected copy site nor an ordering flag is input. -/
def Derives (x : Input) (t : Trace) (w : String) : Prop :=
  Common x ∧
    ((Censured x ∧ t = ⟨⟨.yan,je,gir,[.p .y,.p .a]⟩,gil,gil⟩ ∧ w = "nijegilyate") ∨
     (x.expressed = x.patient ∧ t = ⟨⟨.yak,[],gir,[.p .y,.p .a]⟩,gir,girLong⟩ ∧
       w = "nigīryate"))

theorem histories (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ ∃ s, Grant x s ∧ t = witness s ∧ w = surface s := by
  simp only [run,List.mem_flatMap,offers_iff,continues,List.mem_singleton,Prod.mk.injEq]

-- connects: Panini.Certified.RootFormation | Panini.Certified.WordEndings | sound_complete | Censure of the selected event licenses the intensive whose marker forces l, preventing lengthening of the root.
-- connects: Panini.Certified.PastStems | Panini.Certified.ConsonantChoice | sound_complete | Patient yak preserves r before the same visible y, yielding the long ī of nigīryate.
theorem sound_complete (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Derives x t w := by
  rw [histories]
  constructor
  · rintro ⟨s,h,rfl,rfl⟩
    cases s with
    | yan => exact ⟨h.1,.inl ⟨h.2,rfl,rfl⟩⟩
    | yak => exact ⟨h.1,.inr ⟨h.2,rfl,rfl⟩⟩
  · rintro ⟨h,⟨c,rfl,rfl⟩|⟨p,rfl,rfl⟩⟩
    · exact ⟨.yan,⟨h,c⟩,rfl,rfl⟩
    · exact ⟨.yak,⟨h,p⟩,rfl,rfl⟩

theorem progress (x : Input) : Domain x ↔ ∃ t w, Derives x t w := by
  constructor
  · rintro ⟨c,a|p⟩
    · exact ⟨witness .yan,surface .yan,c,.inl ⟨a,rfl,rfl⟩⟩
    · exact ⟨witness .yak,surface .yak,c,.inr ⟨p,rfl,rfl⟩⟩
  · rintro ⟨_,_,c,⟨a,_⟩|⟨p,_⟩⟩
    · exact ⟨c,.inl a⟩
    · exact ⟨c,.inr p⟩

def pipeline : Pass Input Trace String := ⟨Domain,Derives,run,sound_complete,progress⟩

theorem outputs_iff (x : Input) (w : String) :
    w ∈ pipeline.outputs x ↔ Common x ∧
      ((Censured x ∧ w = "nijegilyate") ∨ (x.expressed = x.patient ∧ w = "nigīryate")) := by
  rw [pipeline.realizes]
  change (∃ t, Derives x t w) ↔ _
  constructor
  · rintro ⟨_,c,⟨a,_,rfl⟩|⟨p,_,rfl⟩⟩
    · exact ⟨c,.inl ⟨a,rfl⟩⟩
    · exact ⟨c,.inr ⟨p,rfl⟩⟩
  · rintro ⟨c,⟨a,rfl⟩|⟨p,rfl⟩⟩
    · exact ⟨witness .yan,c,.inl ⟨a,rfl,rfl⟩⟩
    · exact ⟨witness .yak,c,.inr ⟨p,rfl,rfl⟩⟩

/-- Two finite grant tests with disjoint subjects, at most one fixed
copy run, one liquid decision and one length decision. The only
unbounded data traversal searches the finite censure list. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  have no : ¬ (permit x .yan = true ∧ permit x .yak = true) := by
    rw [permit_iff,permit_iff]
    exact fun h => exclusive x h.1 h.2
  cases a : permit x .yan <;> cases b : permit x .yak <;>
    simp [run,offers,a,b,continues] at no ⊢

def exampleEvent : Input := ⟨8,1,2,1,[.event 8],none⟩
def examplePatient : Input := {exampleEvent with expressed := 2}

theorem examples :
    pipeline.outputs exampleEvent = ["nijegilyate"] ∧
    pipeline.outputs examplePatient = ["nigīryate"] := ⟨rfl,rfl⟩

/-- What would happen if the vowel were lengthened first and the
earlier liquid decision still applied afterwards? -/
theorem reversed :
    let f := before .yan
    let early := {f with root := lengthen f.root f.tail}
    word early (applyLiquid early) = "nijegīlyate" ∧
      word early (applyLiquid early) ∉ pipeline.outputs exampleEvent := by
  dsimp only
  rw [examples.1]
  exact ⟨rfl,by decide⟩

theorem controls :
    run {exampleEvent with disapproved := [.participant 1,.event 7]} = [] ∧
    run {examplePatient with occupied := some .sap} = [] ∧
    run {exampleEvent with expressed := 3} = [] ∧
    run {exampleEvent with patient := 1} = [] ∧
    "nijegiryate" ∉ pipeline.outputs exampleEvent ∧
    "nigilyate" ∉ pipeline.outputs examplePatient ∧
    "nigiryate" ∉ pipeline.outputs examplePatient := by
  rw [examples.1,examples.2]
  exact ⟨rfl,rfl,rfl,rfl,by decide,by decide,by decide⟩

end Panini.Whole.EndKrp
