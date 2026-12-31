import Panini.Whole.FirstTone
import Panini.Whole.Retention
import Panini.Certified.CaseOptions
import Panini.Certified.CaseCompounds
import Panini.Certified.PitchConditions

/-!
# Why mention sadṛśa if the instrumental already keeps its accent?

Kāśikā and Nyāsa on 6.2.11 give pitṛsadṛśa and mātṛsadṛśa with *two*
source cases. The third case already has 6.2.2. The sixth needs 6.2.11,
most visibly in the invective examples dāsyāḥ-sadṛśa and vṛṣalyāḥ-sadṛśa.
The same Kāśikā contrasts parama-sadṛśa and uttama-sadṛśa as commendation.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.2.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/03/ (72)
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/ (31, 55–56, 61, 68)
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/ (8, 11)
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/ (21)
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/ (174–175, 223)

The standard governed by an independent word of likeness differs from
2.1.55's transferred standard with a shared quality and 2.1.56's compared
subject with a vyāghrādi standard. Neither structure is forced onto these
examples. The genitive follows the Nyāsa's admitted relational reading of
sadṛśa, outside the restricted quality sense of 2.2.11. Commendation uses
the contextual non-equivalence reading, with no tulya designation inviting
the contrary order of 2.1.68. A mere indicator is outside both readings.

Scope is singular, joined readings only. The analysis supplies occurrence
and reference IDs, dependency and demand records, grounds of predication,
contextual senses and invective force. For the two feminine bases assume
the usual genitive analyses dāsy + ās, vṛṣaly + ās including nominal yaṇ.
Derive whether that ending survives and whether it bears the high vowel.
Output gives IAST members before tripādī, so final s is still s. Pitch
counts vowel slots, excluding dependent svarita and sentence operations.
No claim about general declension, comparison by cause, pratirūpa, or other
compounds. FirstTone supplies the default but omits 6.2.11. The earlier
CaseCompounds.comparison_exact stops at the instrumental formation.
-/

namespace Panini.Whole.KinMeasure

open Batch Certified Grammar.Phonemes
open FirstAccent (Contour high)
open Integration.Nasal (spell)

inductive Base where
  | father | mother | dasi | vrsali | parama | uttama
  deriving DecidableEq

section Phones
open Sound
local instance : Coe Sound B163.Phone := ⟨B163.Phone.listed⟩

def stem : Base → B163.Stem
  | .father => [p,i,t,«ṛ»]
  | .mother => [m,.aa,t,«ṛ»]
  | .dasi => [d,.aa,s,.ii]
  | .vrsali => [v,«ṛ»,«ṣ»,a,l,.ii]
  | .parama => [p,a,r,a,m,a]
  | .uttama => [u,t,t,a,m,a]

def head : B163.Stem := [s,a,d,«ṛ»,«ś»,a]
def glideStem (b : Base) : B163.Stem := (stem b).dropLast ++ [B163.Phone.listed y]
def genEnding : B163.Stem := [.aa,s]
end Phones

def key (b : Base) := spell (stem b)

inductive Row where
  | ins | gen | nom
  deriving DecidableEq

inductive Position where
  | early | middle | late
  deriving DecidableEq

structure Input where
  base : Base
  firstId : Nat
  headId : Nat
  firstRef : Nat
  headRef : Nat
  links : List (Nat × Nat)
  force : CaseOptions.Comparison
  demands : List CaseOptions.Content
  abuse : Bool := false
  firstGround : Nat := 0
  headGround : Nat := 1
  praises : List Nat := []
  prior : Position := .early

def Feminine (b : Base) := b = .dasi ∨ b = .vrsali

def Standard (x : Input) :=
  ((x.base = .father ∨ x.base = .mother) ∧ x.abuse = false) ∨ Feminine x.base

def Comparison (x : Input) :=
  Standard x ∧ x.firstId ≠ x.headId ∧ x.headRef ≠ x.firstRef ∧
  (x.headId,x.firstId) ∈ x.links ∧ x.force = .denotesLikeness ∧
  .connection ∈ x.demands ∧
    ∀ d ∈ x.demands, d = .stem ∨ d = .gender ∨ d = .measure ∨
      d = .number ∨ d = .connection

def Commendation (x : Input) :=
  x.firstId ≠ x.headId ∧ (x.headId,x.firstId) ∈ x.links ∧
  x.abuse = false ∧ x.force = .other ∧ x.firstRef = x.headRef ∧
  x.firstGround ≠ x.headGround ∧ (x.base = .parama ∨ x.base = .uttama) ∧
  x.headGround ∈ x.praises

def Formed (x : Input) : Row → Prop
  | .ins | .gen => Comparison x
  | .nom => Commendation x

def Domain (x : Input) := Comparison x ∨ Commendation x

/-! One edge list feeds both the directed case test and the two nominal
supports. Only edges out of the actual sadṛśa occurrence are relevant. -/

def dependency (x : Input) : CaseOptions.Dependency CaseOptions.CompareWord :=
  ⟨⟨spell head,x.force⟩,x.demands⟩

def graph (x : Input) : CaseAssignment.Graph (CaseOptions.Dependency CaseOptions.CompareWord) :=
  ⟨x.firstId,(x.links.filter (fun e => e.1 == x.headId)).map
    (fun e => (dependency x,e.2))⟩

def govern (x : Input) (c : B063.Case) :=
  CaseOptions.compareCase ⟨graph x,.sg,c,B063.sup c .sg⟩

theorem govern_iff (x : Input) (c : B063.Case) :
    govern x c = true ↔ (x.headId,x.firstId) ∈ x.links ∧
      x.force = .denotesLikeness ∧ CaseOptions.Relational (dependency x) ∧
      (c = .instr ∨ c = .gen) := by
  have keyEq : spell head = "sadṛśa" := rfl
  have link (P : CaseOptions.Dependency CaseOptions.CompareWord → Prop) :
      CaseAssignment.Related (graph x) P ↔
        (x.headId,x.firstId) ∈ x.links ∧ P (dependency x) := by
    simp only [CaseAssignment.Related,graph,List.mem_map,List.mem_filter,
      Prod.mk.injEq,beq_iff_eq]
    constructor
    · rintro ⟨_,⟨⟨j,i⟩,⟨u,hj⟩,hd,hi⟩,q⟩
      change j = x.headId at hj
      change i = x.firstId at hi
      subst j i
      exact ⟨u,hd.symm ▸ q⟩
    · rintro ⟨u,v⟩
      exact ⟨_,⟨_,⟨u,rfl⟩,rfl,rfl⟩,v⟩
  cases c <;> simp [govern,CaseOptions.exactCompare.iff_spec,CaseOptions.compareSpec,
    link,CaseAssignment.Reads,B063.readSupIff,dependency,keyEq,and_assoc,and_left_comm,and_comm]

def instrumental (x : Input) : CompoundClass.Analysis :=
  {x := ⟨x.firstId,key x.base,.sup 6⟩, y := ⟨x.headId,spell head,.sup 0⟩,
   links := x.links}

def third (x : Input) :=
  let q := instrumental x
  CompoundClass.run .freeTat CompoundClass.comparison ⟨q,.joined .tatpurusa q.x q.y⟩

def genitive (x : Input) : CompoundLimits.Gen :=
  {pair := ⟨⟨x.firstId,key x.base,some .gen⟩,⟨x.headId,spell head,some .nom⟩,x.links⟩,
   dependentRef := x.firstRef, headRef := x.headRef}

def sixth (x : Input) :=
  (GenitiveJoin.plans (genitive x)).contains (GenitiveJoin.joined (genitive x))

theorem third_iff (x : Input) :
    third x = true ↔ x.firstId ≠ x.headId ∧
      ((x.headId,x.firstId) ∈ x.links ∨ (x.firstId,x.headId) ∈ x.links) := by
  have row : CompoundClass.triplet (instrumental x).x 2 :=
    ⟨6,rfl,by decide,by decide⟩
  have keyEq : (instrumental x).y.stem = "sadṛśa" := rfl
  simp only [third,CompoundClass.exactComparison.iff_spec,CompoundClass.spec,
    CompoundClass.comparisonSpec,row,keyEq]
  simp [CompoundClass.outcome,CompoundClass.supported,instrumental]

theorem sixth_iff (x : Input) :
    sixth x = true ↔ x.firstId ≠ x.headId ∧
      ((x.firstId,x.headId) ∈ x.links ∨ (x.headId,x.firstId) ∈ x.links) ∧
      x.headRef ≠ x.firstRef := by
  simp [sixth,GenitiveJoin.join_iff,CompoundLimits.Source,Coordination.Supported,
    GenitiveJoin.Barred,CompoundLimits.Restricted,GenitiveJoin.Place,
    GenitiveJoin.Present,GenitiveJoin.Withheld,genitive,and_assoc]

def suitable (x : Input) :=
  ([Base.father,.mother].contains x.base && !x.abuse) ||
    [Base.dasi,.vrsali].contains x.base

theorem suitable_iff (x : Input) : suitable x = true ↔ Standard x := by
  simp [suitable,Standard,Feminine]

def praise (x : Input) : CaseCompounds.Query :=
  {left := {key := key x.base,unitId := 0,vibhakti := .nom,object := x.firstRef,
            ground := x.firstGround,senses := x.praises.map CaseCompounds.Sense.praise}
   right := {key := spell head,unitId := 0,vibhakti := .nom,object := x.headRef,
             ground := x.headGround,
             senses := if x.force = .denotesLikeness then [.like] else []}
   result := .tatpurusa .left .right}

def praised (x : Input) :=
  x.firstId != x.headId && x.links.contains (x.headId,x.firstId) &&
  !x.abuse && x.force != .indicatesLikeness &&
    CaseCompounds.run .shared CaseCompounds.praiseFirst (praise x)

private theorem slots (p : CaseCompounds.Slot → Prop) :
    (∃ s, p s) ↔ p .left ∨ p .right := by
  constructor
  · rintro ⟨s,h⟩
    cases s <;> simp [h]
  · rintro (h|h)
    · exact ⟨.left,h⟩
    · exact ⟨.right,h⟩

private theorem titles (b : Base) :
    (key b = "sat" ∨ key b = "mahat" ∨ key b = "parama" ∨
      key b = "uttama" ∨ key b = "utkṛṣṭa") ↔ b = .parama ∨ b = .uttama := by
  cases b <;> decide

theorem praised_iff (x : Input) : praised x = true ↔ Commendation x := by
  cases f : x.force <;>
    simp [praised,CaseCompounds.exactPraiseFirst.iff_spec,CaseCompounds.Licenses,
      slots,CaseCompounds.Query.get,CaseCompounds.InFrame,CaseCompounds.PraiseFirst,
      CaseCompounds.Named,CaseCompounds.Praises,CaseCompounds.NonClass,praise,
      Commendation,f,titles,and_assoc,eq_comm (a := x.headRef)]

def form (x : Input) : Row → Bool
  | .ins => suitable x && govern x .instr && x.headRef != x.firstRef && third x
  | .gen => suitable x && govern x .gen && sixth x
  | .nom => praised x

-- connects: Panini.Certified.CaseOptions | Panini.Certified.CompoundClass | form_iff | Use the governed third case on the actual linked first support of sadṛśa.
-- connects: Panini.Certified.CaseOptions | Panini.Whole.GenitiveJoin | form_iff | The other supplied case must pass the genitive restrictions with the same referents.
theorem form_iff (x : Input) (c : Row) : form x c = true ↔ Formed x c := by
  cases c with
  | nom => exact praised_iff x
  | ins =>
    simp only [form,Bool.and_eq_true,bne_iff_ne,govern_iff,third_iff,suitable_iff,
      Formed,Comparison,dependency,CaseOptions.Relational]
    constructor
    · rintro ⟨⟨⟨s,l,f,⟨d,e⟩,_⟩,r⟩,a,_⟩
      exact ⟨s,a,r,l,f,d,e⟩
    · rintro ⟨s,a,r,l,f,d,e⟩
      exact ⟨⟨⟨s,l,f,⟨d,e⟩,.inl trivial⟩,r⟩,a,.inl l⟩
  | gen =>
    simp only [form,Bool.and_eq_true,govern_iff,sixth_iff,suitable_iff,
      Formed,Comparison,dependency,CaseOptions.Relational]
    constructor
    · rintro ⟨⟨s,l,f,⟨d,e⟩,_⟩,a,_,r⟩
      exact ⟨s,a,r,l,f,d,e⟩
    · rintro ⟨s,a,r,l,f,d,e⟩
      exact ⟨⟨s,l,f,⟨d,e⟩,.inr trivial⟩,a,.inr l,r⟩

/-! Retention can only concern the genitive route. sadṛśa is neither
putra nor a member of a learning/kinship pair. -/

def junction (x : Input) : Retention.Site :=
  {left := key x.base, right := spell head, n := .sg, abuse := x.abuse}

theorem gen_options (x : Input) (o : Option String) :
    o ∈ Retention.choices (junction x) ↔ o = if x.abuse then some "ṅas" else none := by
  have e : spell head = "sadṛśa" := rfl
  have aff : B063.sup .gen .sg = "ṅas" := rfl
  cases h : x.abuse <;>
    simp [Retention.choices_iff,Retention.Permits,Retention.Keep,Retention.Drop,
      Retention.Related,WordJoins.Relation,B063.readSupIff,junction,h,e,aff]

def retained (x : Input) (c : Row) :=
  c == .gen && (Retention.choices (junction x)).contains (some (B063.sup .gen .sg))

def Aluk (x : Input) (c : Row) := c = .gen ∧ x.abuse = true

theorem retained_iff (x : Input) (c : Row) :
    retained x c = true ↔ Aluk x c := by
  have aff : B063.sup .gen .sg = "ṅas" := rfl
  cases h : x.abuse <;> simp [retained,gen_options,Aluk,h,aff]

-- connects: Panini.Whole.GenitiveJoin | Panini.Whole.Retention | retained_feminine | On surviving genitives only the feminine inventory can pass a retained ṅas into the pitch calculation.
theorem retained_feminine {x : Input} {c : Row} (f : form x c = true)
    (r : retained x c = true) : Feminine x.base := by
  obtain ⟨rfl,h⟩ := (retained_iff ..).mp r
  have a : Comparison x := (form_iff ..).mp f
  exact a.1.resolve_left (by simp [h])

/-- The supplied final acute is explicit in the commentary for the
four comparison bases. For commendation allow any one high vowel.
The output will be independent of that choice. -/
def lexical : Base → Position → Contour
  | .father,_ | .mother,_ | .dasi,_ => [none,high]
  | .vrsali,_ => [none,none,high]
  | _,.early => [high,none,none]
  | _,.middle => [none,high,none]
  | _,.late => [none,none,high]

def promoted (b : Base) : Contour :=
  List.replicate (B132.nuclei (slp (glideStem b))) none ++ [high]

def trial (b : Base) (p : Position) (z : B132.Pattern) : PitchConditions.Glide :=
  ⟨⟨{base := slp (glideStem b),ending := slp genEnding,caseNo := 6},z⟩,
    .yan,FirstTone.encode ((lexical b p).getLast?.getD none),false,.nominal⟩

def shift (b : Base) (p : Position) (z : B132.Pattern) :=
  let a := trial b p z
  PitchConditions.promote a && !PitchConditions.prevent ⟨a,z.map AccentRemainders.clearAcute⟩

theorem shift_iff (b : Base) (p : Position) (h : Feminine b) (z : B132.Pattern) :
    shift b p z = true ↔ z = (promoted b).map FirstTone.encode := by
  have granted : PitchConditions.promote (trial b p ((promoted b).map FirstTone.encode)) =
      true := by rcases h with rfl | rfl <;> cases p <;> rfl
  have yes := (PitchConditions.exactPromotion.iff_spec _).mp granted
  have no : ¬ PitchConditions.Prevent
      ⟨trial b p z,z.map AccentRemainders.clearAcute⟩ := by
    intro a
    cases a.2.2.2.1 with
    | inl u => cases u
    | inr u => cases u
  simp only [shift,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    PitchConditions.exactPromotion.iff_spec,PitchConditions.exactPrevention.iff_spec,
    no,not_false_eq_true,and_true]
  constructor
  · intro a
    exact a.2.2.2.2.2.trans yes.2.2.2.2.2.symm
  · rintro rfl
    exact yes

def actualStem (b : Base) (k : Bool) :=
  if k then glideStem b ++ genEnding else stem b

def actualPitch (b : Base) (p : Position) (k : Bool) : Contour :=
  if k then
    if shift b p ((promoted b).map FirstTone.encode) then promoted b else []
  else lexical b p

/-- Final ī loses its seat. The ending gains a seat at the same index.
Pointwise equality of the two contours hides the change of bearer. -/
theorem same_index (b : Base) (p : Position) (k : Bool)
    (h : k = true → Feminine b) :
    actualPitch b p k = lexical b p := by
  cases k with
  | false => rfl
  | true =>
    have f := h rfl
    have e := (shift_iff b p f _).mpr rfl
    rw [actualPitch,if_pos rfl,if_pos e]
    rcases f with rfl | rfl <;> cases p <;> rfl

def cell : Row → B018.Sup
  | .nom => 0 | .ins => 6 | .gen => 15

def pitchInput (b : Base) (p : Position) (k : Bool) (c : Row) : FirstTone.Input :=
  {a := {id := 1,stem := actualStem b k,sup := cell c,tones := actualPitch b p k}
   b := {id := 2,stem := head,sup := 0,tones := [none,high,none]}}

private theorem ready (b : Base) (p : Position) (k : Bool) (c : Row)
    (h : k = true → Feminine b) : FirstTone.Ready (pitchInput b p k c) := by
  simp only [FirstTone.Ready,FirstTone.Aligned,pitchInput,FirstTone.Member.count,
    same_index b p k h]
  cases b <;> cases k <;> cases p <;> decide

def frame (b : Base) : Row → FirstAccent.Compound
  | .ins => {first := key b,second := spell head,sourceCase := .instrumental,
             senses := [.resemblance]}
  | .gen => {first := key b,second := spell head,sourceCase := .genitive,
             senses := [.resemblance]}
  | .nom => {first := key b,second := spell head,kind := .apposition,
             formation := .sanMahat,sourceCase := .nominative}

def claim (b : Base) (p : Position) (k : Bool) (c : Row) (z : Contour) :
    FirstAccent.Query :=
  let i := pitchInput b p k c
  ⟨frame b c,i.a.tones,i.b.count,z⟩

def inherited (q : FirstAccent.Query) :=
  FirstAccent.run FirstAccent.firstClasses .retain q

def resembles (q : FirstAccent.Query) :=
  FirstAccent.run FirstAccent.similarity .retain q

private theorem marked (b : Base) (p : Position) :
    ∃ t : B134.Pitch, some t ∈ lexical b p := by
  refine ⟨.udatta,?_⟩
  cases b <;> cases p <;> decide

private theorem regular (b : Base) : key b ≠ "nañ" ∧ key b ≠ "ku" := by
  cases b <;> decide

theorem grounds (b : Base) (p : Position) (k : Bool) (c : Row) (z : Contour)
    (h : k = true → Feminine b) :
    (inherited (claim b p k c z) = true ↔
      c = .ins ∧ FirstAccent.Preserved (lexical b p) 3 z) ∧
    (resembles (claim b p k c z) = true ↔
      c ≠ .nom ∧ FirstAccent.Preserved (lexical b p) 3 z) := by
  have count : B132.nuclei (slp head) = 3 := rfl
  have name : spell head = "sadṛśa" := rfl
  cases c <;>
    simp [inherited,resembles,FirstAccent.exactFirstClasses.iff_spec,
      FirstAccent.exactSimilarity.iff_spec,FirstAccent.FirstClasses,FirstAccent.Similarity,
      FirstAccent.Tat,FirstAccent.Event,FirstAccent.Realizes,claim,frame,pitchInput,
      FirstTone.Member.count,count,name,same_index b p k h,marked,(regular b).1,(regular b).2]

def resolve (b : Base) (p : Position) (k : Bool) (c : Row) : Contour :=
  let i := pitchInput b p k c
  let q := claim b p k c (FirstTone.saved i)
  if inherited q || resembles q then FirstTone.saved i
  else if AccentRemainders.compound (FirstTone.general i (FirstTone.normal i))
       then FirstTone.normal i else []

def Reading (b : Base) (p : Position) (c : Row) (z : Contour) :=
  if c = .nom then FirstAccent.AtEnd (lexical b p) 3 z
  else FirstAccent.Preserved (lexical b p) 3 z

-- connects: Panini.Certified.PitchConditions | Panini.Certified.FirstAccent | resolve_iff | When ṅas survives, the precompound acute is established on the vowel after yaṇ before preservation.
-- connects: Panini.Whole.FirstTone | Panini.Certified.FirstAccent | resolve_iff | Compete with the actual last vowel of the realized pair after the two grounds for retention have been tested.
theorem resolve_iff (b : Base) (p : Position) (k : Bool) (c : Row)
    (h : k = true → Feminine b) (z : Contour) :
    resolve b p k c = z ↔ Reading b p c z := by
  let i := pitchInput b p k c
  have rh := ready b p k c h
  have tones : i.a.tones = lexical b p := same_index b p k h
  have cnt : i.b.count = 3 := rfl
  have first (t : Contour) : FirstAccent.Preserved (lexical b p) 3 t ↔
      t = FirstTone.saved i := by rw [← tones,← cnt,FirstTone.saved_iff]
  have last (t : Contour) : FirstAccent.AtEnd (lexical b p) 3 t ↔
      t = FirstTone.normal i := by rw [← tones,← cnt,FirstTone.last_iff i rh]
  have defaultOK : AccentRemainders.compound (FirstTone.general i (FirstTone.normal i)) =
      true := (FirstTone.general_iff i rh _).mpr ((FirstTone.last_iff i rh _).mpr rfl)
  have probe := grounds b p k c (FirstTone.saved i) h
  have yes : (inherited (claim b p k c (FirstTone.saved i)) ||
      resembles (claim b p k c (FirstTone.saved i))) = true ↔ c ≠ .nom := by
    rw [Bool.or_eq_true,probe.1,probe.2,first]
    cases c <;> simp
  unfold resolve
  dsimp only
  rw [if_pos defaultOK,Reading,first,last]
  by_cases n : c = .nom
  · rw [if_neg (fun a => yes.mp a n),if_pos n]
    exact eq_comm
  · rw [if_pos (yes.mpr n),if_neg n]
    exact eq_comm

abbrev Trace := Row × Bool
abbrev Output := String × Contour

def written (b : Base) (k : Bool) :=
  spell (actualStem b k) ++ spell head

def letters (b : Base) (k : Bool) :=
  (if k then match b with
    | .dasi => "dāsyās"
    | .vrsali => "vṛṣalyās"
    | _ => ""
   else key b) ++ "sadṛśa"

theorem spelling (b : Base) (k : Bool) (h : k = true → Feminine b) :
    written b k = letters b k := by
  cases k with
  | false => rfl
  | true => rcases h rfl with rfl | rfl <;> rfl

def Allows (x : Input) (t : Trace) (o : Output) :=
  Formed x t.1 ∧ (t.2 = true ↔ Aluk x t.1) ∧
    o.1 = letters x.base t.2 ∧ Reading x.base x.prior t.1 o.2

def record (x : Input) (c : Row) : Trace × Output :=
  let k := retained x c
  ((c,k),written x.base k,resolve x.base x.prior k c)

def rows := [Row.ins,.gen,.nom]
def run (x : Input) := (rows.filter (form x)).map (record x)

theorem continues (x : Input) (c : Row) (a : Formed x c) :
    record x c ∈ run x ∧ Allows x (record x c).1 (record x c).2 := by
  have f := (form_iff x c).mpr a
  have h := retained_feminine f
  have m : c ∈ rows := by cases c <;> decide
  exact ⟨List.mem_map_of_mem (List.mem_filter.mpr ⟨m,f⟩),a,
    retained_iff ..,spelling _ _ h,(resolve_iff _ _ _ _ h _).mp rfl⟩

-- connects: Panini.Certified.CaseCompounds | Panini.Certified.FirstAccent | run_iff | The commendatory order results in a final high even with a second member spelled sadṛśa.
-- connects: Panini.Whole.Retention | Panini.Certified.PitchConditions | run_iff | Genitive invective changes the actual first member and supplies the following weak ending for promotion.
-- connects: Panini.Certified.CaseOptions | Panini.Certified.FirstAccent | run_iff | Both independently governed cases reach the same high index even when the retained segments differ.
theorem run_iff (x : Input) (t : Trace) (o : Output) :
    (t,o) ∈ run x ↔ Allows x t o := by
  constructor
  · intro m
    obtain ⟨c,h,e⟩ := List.mem_map.mp m
    have a := (form_iff x c).mp (List.mem_filter.mp h).2
    have s := (continues x c a).2
    rw [e] at s
    exact s
  · rintro ⟨a,k,w,r⟩
    have h := retained_feminine ((form_iff x t.1).mpr a)
    have eq : retained x t.1 = t.2 := by
      have v := (retained_iff x t.1).trans k.symm
      have eqb : ∀ a b : Bool, (a = true ↔ b = true) → a = b := by decide
      exact eqb _ _ v
    have e : record x t.1 = (t,o) := by
      exact Prod.ext (Prod.ext rfl eq) (Prod.ext
        ((spelling _ _ h).trans ((congrArg (letters x.base) eq).trans w.symm))
        ((resolve_iff _ _ _ _ h _).mpr r))
    exact e ▸ (continues x t.1 a).1

theorem progress (x : Input) : Domain x ↔ ∃ t o, Allows x t o := by
  constructor
  · rintro (h|h)
    · exact ⟨_,_,(continues x .gen h).2⟩
    · exact ⟨_,_,(continues x .nom h).2⟩
  · rintro ⟨⟨c,k⟩,o,a,_⟩
    cases c with
    | ins | gen => exact .inl a
    | nom => exact .inr a

def pass : Pass Input Trace Output := ⟨Domain,Allows,run,run_iff,progress⟩

/-- Exactly the genitive outputs lose their preservation warrant if
one tests 6.2.2 alone. In particular this is true even under aluk. -/
theorem indispensable {x : Input} {t : Trace} {o : Output} (h : (t,o) ∈ run x) :
    let q := claim x.base x.prior t.2 t.1 o.2
    (resembles q = true ∧ inherited q ≠ true) ↔ t.1 = .gen := by
  obtain ⟨a,k,_,r⟩ := (run_iff ..).mp h
  have f : t.2 = true → Feminine x.base :=
    fun b => retained_feminine ((form_iff ..).mpr a) ((retained_iff ..).mpr (k.mp b))
  have g := grounds x.base x.prior t.2 t.1 o.2 f
  simp only [Ne,g.1,g.2]
  cases e : t.1 <;> simp [Reading,e] at r ⊢ <;> exact r

theorem displaces {x : Input} {t : Trace} {o : Output}
    (h : (t,o) ∈ run x) (a : t.1 ≠ .nom) :
    ¬ FirstAccent.AtEnd (lexical x.base x.prior) 3 o.2 := by
  have r := ((run_iff ..).mp h).2.2.2
  rw [Reading,if_neg a] at r
  exact FirstAccent.distinct_sites _ _ _ (by decide) r

/-- Three formation tests, at most two continuations. Each continuation
uses a fixed number of certificates and finite list traversals. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  by_cases a : Comparison x
  · have b : ¬ Commendation x := by
      intro h
      exact a.2.2.1 h.2.2.2.2.1.symm
    simp [run,rows,List.filter_cons,form_iff,Formed,a,b]
  · by_cases b : Commendation x <;>
      simp [run,rows,List.filter_cons,form_iff,Formed,a,b]

private def kin (b : Base) : Input :=
  {base := b,firstId := 1,headId := 2,firstRef := 3,headRef := 4,
   links := [(2,1)],force := .denotesLikeness,demands := [.connection]}

private def excellent (b : Base) : Input :=
  {kin b with firstRef := 4,force := .other,demands := [],praises := [1]}

private def two : Contour := [none,high,none,none,none]
private def three : Contour := [none,none,high,none,none,none]
private def last : Contour := [none,none,none,none,none,high]

/-- The commentary's two case histories coincide for each parent.
In the commendatory contrasts the sixth vowel is high. -/
theorem examples :
    run (kin .father) = [((.ins,false),"pitṛsadṛśa",two),
      ((.gen,false),"pitṛsadṛśa",two)] ∧
    run (kin .mother) = [((.ins,false),"mātṛsadṛśa",two),
      ((.gen,false),"mātṛsadṛśa",two)] ∧
    run (excellent .parama) = [((.nom,false),"paramasadṛśa",last)] ∧
    run (excellent .uttama) = [((.nom,false),"uttamasadṛśa",last)] := by
  repeat' apply And.intro
  all_goals rfl

/-- The retained genitives are the Kāśikā's examples. Their ordinary
instrumental alternatives and the neutral dāsī branch are predictions
of this fragment. Double s is the unjoined s + s at this stage. -/
theorem invective :
    run {kin .dasi with abuse := true} =
      [((.ins,false),"dāsīsadṛśa",two),((.gen,true),"dāsyāssadṛśa",two)] ∧
    run {kin .vrsali with abuse := true} =
      [((.ins,false),"vṛṣalīsadṛśa",three),((.gen,true),"vṛṣalyāssadṛśa",three)] ∧
    run (kin .dasi) =
      [((.ins,false),"dāsīsadṛśa",two),((.gen,false),"dāsīsadṛśa",two)] := by
  repeat' apply And.intro
  all_goals rfl

theorem controls :
    run {kin .father with links := [(1,2)]} = [] ∧
    run {kin .mother with demands := [.connection,.address]} = [] ∧
    run {kin .mother with firstRef := 4} = [] ∧
    run {excellent .parama with force := .denotesLikeness} = [] ∧
    run {excellent .uttama with praises := [7]} = [] ∧
    run {excellent .parama with prior := .late} =
      [((.nom,false),"paramasadṛśa",last)] := by
  repeat' apply And.intro
  all_goals rfl

end Panini.Whole.KinMeasure
