import Panini.Whole.Directive
import Panini.Whole.Pass
import Panini.Certified.PastStems
import Panini.Certified.Augments
import Panini.Certified.Retention
import Panini.Certified.VerbAlternation
import Panini.Certified.ClusterChanges

/-!
# Plural directives with śnu and six technical readings of ta

The active, agent, unprefixed loṭ branch of 3.3.162 for śru ‘hear’ and
svādi ṣuñ ‘press’. Use ordinary agreement with a single expressed role
as in Whole.Directive. The count, association (overt or understood),
force, register and possible prior occupation of the vikaraṇa slot are
inputs. Assume the ordinary sārvadhātuka classification of this tiṅ,
with no separate Vedic reclassification or lexical override. Śnu takes
priority over the generic śap here. These two roots have a live śnu,
so the vikaraṇa-luk condition of 7.3.89 is absent.

The competing options of 7.1.44–45 apply to the *same* ta. Count
nonapplication once. Interpret the options as structural permissions
at the site, following Certified.Augments. These are not claims that
every combination occurs in a text. The Kāśikā on
[44](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.44.htm)
restricts the source to madhyama plural loṭ. The Kāśikā and Nyāsa on
[45](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.45.htm)
contrast śṛṇota and sunota with śṛṇuta and sunuta, explaining p,
the absence of ṅit behaviour and guṇa. See also
[3.1.74](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.74.htm),
[1.2.4](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.4.htm)
and [7.3.84](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm).

Output is SLP1 after grading and local 8.4.1 at the n of śnu. Leave
word-final stop treatment, external sandhi and accent open. No other
verbal endings, moods, classes or Vedic replacements are enumerated.
Termination is by a single filter and map over six proposals, each
using total, nonrecursive stages and finite scans. No output is fed
back into the replacement pool.
-/

namespace Panini.Whole.VedicEnd

open Batch Certified Grammar
open Certified.Augments (Act Result)
open B163 (Phone)
open Sound (s u t a n th «ṛ» «ś»)
local instance : Coe Sound Phone := ⟨Phone.listed⟩

inductive Root where
  | hear | press
  deriving DecidableEq

structure Input where
  speech : Directive.Speech
  root : Root
  occupied : Option PastStems.Marker := none

def tha := Agreement.make .parasmai .madhyama .bahu

def cell (i : Directive.Speech) : AgreementEndings.Cell :=
  ⟨if i.metrical then .lotV else .lot,.para,
    Personal.person62 tha.person,Personal.number62 tha.number⟩

def Plural (i : Directive.Speech) :=
  3 ≤ i.actor.count ∧
  ∃ z, i.associate = some z ∧ z.stem = .yusmad ∧ z.participant = i.actor.id

theorem agreement (i : Directive.Speech) :
    Personal.controller i.actor i.associate = some ⟨tha.person,tha.number⟩ ↔ Plural i := by
  rw [Personal.controller_iff]
  change B018.Person.madhyama = B018.agree _ _ ∧ 3 ≤ i.actor.count ↔ _
  unfold Plural
  cases i.associate with
  | none => simp [B018.agree]
  | some z =>
    cases h : z.stem <;> by_cases e : z.participant = i.actor.id <;>
      simp [B018.agree,h,e]

def addressed (i : Directive.Speech) :=
  Mood.run .direct Mood.directives (Mood.single .lot) (Directive.query i .lot) &&
    (Personal.controller i.actor i.associate == some ⟨tha.person,tha.number⟩) &&
    AgreementEndings.test AgreementEndings.assign ⟨cell i,tha.citation⟩ &&
    AgreementEndings.sharedRun .analogy ⟨cell i,[.t,.a]⟩

theorem allot (i : Directive.Speech) :
    AgreementEndings.assignment ⟨cell i,tha.citation⟩ ∧
    AgreementEndings.sharedSpec .analogy ⟨cell i,[.t,.a]⟩ := by
  cases h : i.metrical <;>
    simp [cell,h,AgreementEndings.assignment,AgreementEndings.sharedSpec,
      AgreementEndings.IsLot,tha,Agreement.make,Personal.person62,Personal.number62] <;>
    exact ⟨rfl,rfl⟩

-- connects: Panini.Whole.Directive | Panini.Certified.AgreementEndings | addressed_iff | The plural controller selects tha and the loṭ analogy gives ta in the same directive.
theorem addressed_iff (i : Directive.Speech) :
    addressed i = true ↔ Mood.Directive (Directive.query i .lot) ∧ Plural i := by
  simp only [addressed,Bool.and_eq_true,Mood.exactDirectiveLot.iff_spec,beq_iff_eq,
    AgreementEndings.exactTing.iff_spec,AgreementEndings.exactAnalogy.iff_spec,
    (allot i).1,(allot i).2,and_true,agreement,Mood.DirectiveLot]
  simp [Mood.Verb,Directive.query]

def start (x : Input) : PastStems.Input :=
  let common : PastStems.Input :=
    {root := .lex "ṣuñ",form := .vocalized [.c "s"] .u [],gana := .su,
     current := x.occupied,next := .other "ta",sarva := true,vedic := x.speech.metrical}
  match x.root with
  | .press => common
  | .hear => {PastStems.ear with current := x.occupied,next := common.next,vedic := common.vedic}

def built (x : Input) : PastStems.Word :=
  match x.root with
  | .hear => PastStems.shape (start x) [.c "ś",.v .rv] [] .snu
  | .press => PastStems.execute (start x) (.put .snu)

def formation (x : Input) :=
  let q : PastStems.Query := ⟨start x,built x⟩
  match x.root with
  | .hear => PastStems.run PastStems.hear q
  | .press => PastStems.run (PastStems.forClass .su .snu) q

theorem formation_iff (x : Input) : formation x = true ↔ x.occupied = none := by
  cases h : x.root <;>
    simp [formation,h,PastStems.exactHear.iff_spec,PastStems.exactSvadi.iff_spec,
      PastStems.Hear,PastStems.Svadi,PastStems.Stem,PastStems.Vacant,PastStems.Agent,
      PastStems.Gives,PastStems.StringAt,built,start,PastStems.ear,PastStems.finiteExample,
      PastStems.execute,PastStems.shape]

/-- The projection only occurs on the two licensed left members.
The next equality checks that all their segments survive. -/
def left (x : Input) : List Sound :=
  (built x).left.filterMap fun
    | .c "s" => some .s
    | .c "ś" => some .«ś»
    | .v .rv => some .«ṛ»
    | .v .u => some .u
    | _ => none

theorem spelling (x : Input) :
    (built x).slot = .snu ∧ (built x).right = [] ∧
    (left x).length = (built x).left.length ∧
    left x = (match x.root with | .hear => [«ś»,«ṛ»] | .press => [s,u]) := by
  rcases x with ⟨i,(_|_),m⟩ <;> exact ⟨rfl,rfl,rfl,rfl⟩

def Domain (x : Input) :=
  Mood.Directive (Directive.query x.speech .lot) ∧ Plural x.speech ∧ x.occupied = none

def ready (x : Input) := addressed x.speech && formation x

theorem ready_iff (x : Input) : ready x = true ↔ Domain x := by
  simp only [ready,Domain,Bool.and_eq_true,addressed_iff,formation_iff,and_assoc]

/-! ## One source, two groups of alternatives -/

def keep : Result := (.retain,[t,a])
def tat : Result := (.substitute "tāt",[t,Phone.aa,t])
def tap : Result := (.substitute "tap",[t,a])
def tanap : Result := (.substitute "tanap",[t,a,n,a])
def tana : Result := (.substitute "tana",[t,a,n,a])
def thana : Result := (.substitute "thana",[th,a,n,a])

def pool : List Result :=
  let body := Augments.Affix.taLotSecondPlural.sounds
  (.retain,body) :: (Augments.offers .tat ++ Augments.offers .taps).map
    (Augments.realize body)

def offer (x : Input) (r : Result) : Augments.AffixSite :=
  ⟨if x.speech.metrical then .vedic else .ordinary,
    (left x ++ [n,u]).map Phone.listed,.taLotSecondPlural,r⟩

def license (x : Input) (r : Result) :=
  r == keep || Augments.vedicRun .tat (offer x r) || Augments.vedicRun .taps (offer x r)

def Choice (x : Input) (r : Result) :=
  r = keep ∨ (x.speech.metrical = true ∧
    (r = tat ∨ r = tap ∨ r = tanap ∨ r = tana ∨ r = thana))

theorem license_iff (x : Input) (r : Result) : license x r = true ↔ Choice x r := by
  simp only [license,Bool.or_eq_true,beq_iff_eq,Augments.exactTat.iff_spec,
    Augments.exactExtraTa.iff_spec,Augments.Tat,Augments.ExtraTa,Augments.VedicSite,
    Augments.Chosen,offer,Choice,keep,tat,tap,tanap,tana,thana]
  cases h : x.speech.metrical <;> simp [or_assoc,or_comm,or_left_comm]

theorem in_pool {x : Input} {r : Result} (h : Choice x r) : r ∈ pool := by
  rcases h with rfl|⟨_,(rfl|rfl|rfl|rfl|rfl)⟩ <;> decide

def options (x : Input) := if ready x then pool.filter (license x) else []

-- connects: Panini.Certified.AgreementEndings | Panini.Certified.Augments | options_iff | The six readings share a single active plural ta with śnu and ordinary retention survives outside chandas.
theorem options_iff (x : Input) (r : Result) :
    r ∈ options x ↔ Domain x ∧ Choice x r := by
  simp only [options,List.mem_ite_nil_right,List.mem_filter,ready_iff,license_iff]
  exact ⟨fun ⟨h,_,c⟩ => ⟨h,c⟩,fun ⟨h,c⟩ => ⟨h,in_pool c,c⟩⟩

/-! ## The inaudible p changes the preceding vowel -/

/-- Recover the indicator from a technical instruction matching both
the operation and the audible result. Neither ta nor tana alone can
decide whether the affix has p. -/
def pit (r : Result) :=
  (Augments.offers .taps).any fun inst =>
    Augments.realize Augments.Affix.taLotSecondPlural.sounds inst == r &&
      inst.hasFinalIt && inst.spelling.getLast? == some (.listed .p)

def Strong (r : Result) := r = tap ∨ r = tanap

theorem pit_iff (r : Result) : pit r = true ↔ Strong r := by
  simp [pit,Augments.offers,Augments.realize,Strong,tap,tanap]
  exact or_congr eq_comm eq_comm

def behavior (r : Result) : Retention.Request :=
  {left := [none],suffix := .other,
   front := (r.2.head?.map (fun z => Retention.Initial.ordinary z.base)).getD .absent,
   result := .asNg,markers := if pit r then [.p] else [],classes := [.sarvadhatuka]}

theorem ng_iff (r : Result) : Retention.fromClass (behavior r) = true ↔ ¬Strong r := by
  rw [Retention.exactClass.iff_spec,← pit_iff]
  cases h : pit r <;> simp [Retention.classSpec,behavior,h]

def code : Phone → Char
  | .listed sym => B175.code sym
  | .aa => 'A' | .ii => 'I' | .uu => 'U' | .rr => 'F'

def following (r : Result) : VerbAlternation.Suffix :=
  {cls := .sarva,text := r.2.map code,tin := true,
   marks := if Retention.fromClass (behavior r) then [.ng] else [.p]}

def grading (l : List Sound) (r : Result) (z : List Char) : VerbAlternation.Site :=
  {left := (l ++ [n]).map B175.code,trial := 'u',right := [],a := following r,out := z}

-- connects: Panini.Certified.Retention | Panini.Certified.VerbAlternation | grade_iff | The actual p indicator prevents ṅit transfer and permits exactly the o grade of śnu.
theorem grade_iff (l : List Sound) (r : Result) (z : List Char) :
    VerbAlternation.regularRun (grading l r z) = true ↔
      Strong r ∧ z = (l ++ [n]).map B175.code ++ ['o'] := by
  rw [VerbAlternation.exactRegular.iff_spec]
  by_cases h : Strong r <;>
    simp [VerbAlternation.Regular,VerbAlternation.Free,VerbAlternation.Verbal,
      VerbAlternation.Graded,VerbAlternation.Guna,grading,following,ng_iff,h]

theorem veto {r : Result} (h : ¬Strong r) (l : List Sound) (z : List Char) :
    ¬ VerbAlternation.Regular (grading l r z) := by
  rw [← VerbAlternation.exactRegular.iff_spec,grade_iff]
  exact fun e => h e.1

def vowel (l : List Sound) (r : Result) :=
  let z := (l ++ [n]).map B175.code ++ ['o']
  if VerbAlternation.regularRun (grading l r z) then 'o' else 'u'

theorem vowel_eq (l : List Sound) (r : Result) :
    vowel l r = (if pit r then 'o' else 'u') := by
  let z := (l ++ [n]).map B175.code ++ ['o']
  have eq : VerbAlternation.regularRun (grading l r z) = pit r := by
    apply Bool.eq_iff_iff.mpr
    rw [grade_iff,pit_iff]
    exact and_iff_left rfl
  change (if VerbAlternation.regularRun (grading l r z) then 'o' else 'u') = _
  rw [eq]

def retroflex (l : List Sound) :=
  match l.getLast? with
  | some sym => ClusterChanges.adjacent ⟨ClusterChanges.propose (ClusterChanges.lit sym) [],0,0⟩
  | none => false

theorem retroflex_iff (x : Input) : retroflex (left x) = true ↔ x.root = .hear := by
  rw [(spelling x).2.2.2]
  cases x.root <;>
    simp [retroflex,ClusterChanges.exactAdjacent.iff_spec,ClusterChanges.AdjacentSpec,
      ClusterChanges.Cause,ClusterChanges.propose,ClusterChanges.lit,ClusterChanges.base,
      Batch.B126.Phone.radical]

def finish (l : List Sound) (r : Result) : List Char :=
  l.map B175.code ++ [if retroflex l then 'R' else 'n',vowel l r] ++ r.2.map code

def front : Root → List Char
  | .hear => ['S','f','R']
  | .press => ['s','u','n']

def Surface (x : Input) (r : Result) (w : List Char) :=
  (Strong r ∧ w = front x.root ++ ['o'] ++ r.2.map code) ∨
  (¬Strong r ∧ w = front x.root ++ ['u'] ++ r.2.map code)

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.ClusterChanges | finish_iff | Keep the selected audible ending through guṇa and the adjacent ṛ-triggered change to ṇ.
theorem finish_iff (x : Input) (r : Result) (w : List Char) :
    finish (left x) r = w ↔ Surface x r w := by
  simp only [finish,vowel_eq,retroflex_iff,Surface,← pit_iff]
  rw [(spelling x).2.2.2]
  cases x.root <;> cases pit r <;>
    simp [front,B175.code] <;> exact eq_comm

def run (x : Input) := (options x).map fun r => (r,finish (left x) r)

def Evidence (x : Input) (r : Result) (w : List Char) :=
  Domain x ∧ Choice x r ∧ Surface x r w

-- connects: Panini.Certified.Augments | Panini.Certified.VerbAlternation | exact_run | Recover precisely the licensed ta replacements and graded words from the original counted directive.
theorem exact_run (x : Input) (r : Result) (w : List Char) :
    (r,w) ∈ run x ↔ Evidence x r w := by
  simp only [run,List.mem_map,Prod.mk.injEq,options_iff,finish_iff,Evidence]
  constructor
  · rintro ⟨_,⟨d,c⟩,rfl,wf⟩
    exact ⟨d,c,wf⟩
  · exact fun ⟨d,c,wf⟩ => ⟨r,⟨d,c⟩,rfl,wf⟩

theorem witness {x : Input} (h : Domain x) :
    (keep,front x.root ++ ['u'] ++ [ 't','a' ]) ∈ run x := by
  rw [exact_run]
  exact ⟨h,.inl rfl,.inr ⟨by simp [Strong,keep,tap,tanap],rfl⟩⟩

def derive : Pass Input Result (List Char) where
  accepts := Domain
  allows := Evidence
  run := run
  checked := exact_run
  progress x := by
    constructor
    · intro d
      exact ⟨_,_,(exact_run ..).mp (witness d)⟩
    · exact fun ⟨_,_,h⟩ => h.1

theorem bound (x : Input) : (run x).length ≤ 6 := by
  simp only [run,List.length_map,options]
  split
  · exact Nat.le_trans (List.length_filter_le _ _) (show pool.length ≤ 6 by decide)
  · decide

def exampleInput (r : Root) (v : Bool) : Input :=
  ⟨⟨0,.injunction,⟨1,3⟩,some ⟨.yusmad,1,.spoken⟩,v⟩,r,none⟩

theorem examples :
    (derive.outputs (exampleInput .hear true)).map String.mk =
      ["SfRuta","SfRutAt","SfRota","SfRotana","SfRutana","SfRuTana"] ∧
    (derive.outputs (exampleInput .press true)).map String.mk =
      ["sunuta","sunutAt","sunota","sunotana","sunutana","sunuTana"] ∧
    (derive.outputs (exampleInput .press false)).map String.mk = ["sunuta"] := by
  decide +kernel

theorem controls :
    let x := exampleInput .hear true
    let i := x.speech
    run {x with speech := {i with actor := ⟨1,2⟩}} = [] ∧
    run {x with speech := {i with actor := ⟨2,3⟩}} = [] ∧
    run {x with speech := {i with force := .question}} = [] ∧
    run {x with occupied := some .sap} = [] ∧
    (keep,"SfRota".toList) ∉ run x ∧
    (tap,"SfRuta".toList) ∉ run x ∧
    (tanap,"SfRotanap".toList) ∉ run x := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_⟩ <;>
    simp [exact_run,Evidence,Surface,Strong,keep,tap,tanap,front,exampleInput,code,
      B175.code,String.toList]

end Panini.Whole.VedicEnd
