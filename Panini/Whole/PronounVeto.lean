import Panini.Whole.Pass
import Panini.Integration.NumberCase
import Panini.Certified.PronounScope
import Panini.Certified.CompoundClass
import Panini.Certified.CompoundLimits
import Panini.Certified.Coordination
import Panini.Certified.Declension
import Panini.Certified.Augments

/-!
# The same lexical analysis can license śī and forbid suṭ

Ordinary cardinal plural, external case already assigned, with a live
ending. The masculine short-a family has nominative and genitive cells.
For the compass interval we take the feminine āp stem as given and ask
only about genitive plural. Endpoints are the surviving or replaced
technical jas and the entire augmented ām, before marker loss on śī,
junction, lengthening, ṣatva or ṇatva. Only the final vowel is projected
to rules testing the aṅga. Internal word order, loss of internal suP,
semantic analysis, selected roles and grammatical gender are upstream.

The supported constructions are simplex, the two-member external
predication of 2.2.24, mutual coordination (including a nested external
predication as final member), instrumental comparison with relative
pūrva in either expression, and the uttara-pūrva interval. The supplied
cardinality is that of the complete expression. The two coordinates
can each denote more than one thing. No collective, ekaśeṣa, Vedic
option, competing stem edit, unattested extension of the free lexical
jas options to compounds, or claim of recovering a parse from letters.
For the lexical jas options we take the named simplex itself, excluding
tayap and the supplementary -tīya rule. A rejection concerns this route.

Kāśikā on 1.1.27–36, especially katarakatama, relative names, sva
and antara. The Nyāsa on 1.1.29 and 32 preserves an inner prohibition
and limits the relaxation to the operation on jas.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.29.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.32.htm
Instrumental and direction readings, mutual ca and the narrow
coreferential reading for the external predication in Bālamanoramā
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.24.htm
Kāśikā on 7.1.17, 52, 54, using the suṭ exception to nuṭ
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
-/

namespace Panini.Whole.PronounVeto

open Panini.Batch Panini.Certified
open PronounScope (Role Meaning Construction Expression)
open Panini.Integration.NumberCase (number? count_iff)

/-- For pūrva the reference point witnesses delimitation. -/
inductive Head where
  | sarva | visva | katama | vrksa | prathama | nema
  | purva (point : Option Nat)
  | sva (sense : Meaning)
  | antara (sense : Meaning)

def Head.title : Head → String
  | .sarva => "sarva" | .visva => "viśva" | .katama => "katama"
  | .vrksa => "vṛkṣa" | .prathama => "prathama" | .nema => "nema"
  | .purva _ => "pūrva" | .sva _ => "sva" | .antara _ => "antara"

def Head.sense : Head → Meaning
  | .purva (some p) => .relative p
  | .sva s | .antara s => s
  | _ => .other

def Head.key (h : Head) : String :=
  match h with
  | .katama => "ḍatamac"
  | .purva (some _) => "pūrva/relative"
  | .sva .denotesKin | .sva .denotesProperty => "sva"
  | .sva _ => "sva/own"
  | .antara .exterior => "antara/exterior"
  | .antara .lowerGarment => "antara/lowerGarment"
  | _ => h.title

/-- Token numbers are local to each binary construction, independently
of the numbers used for internal and external referents. -/
structure External where
  first : String
  a : Nat
  b : Nat
  target : Nat
  links : List (Nat × Nat × B023.Vibhakti)
  prior : Coordination.Record := []

def group (h : Head) (e : External) : CompoundLimits.Group :=
  ⟨[(⟨1,e.first,some .nom⟩,e.a),(⟨2,h.title,some .nom⟩,e.b)],
   e.target,e.links,e.prior⟩

def external (h : Head) (e : External) :=
  CompoundLimits.manyToOne ⟨group h e,.join .bahuvrihi [1,2]⟩

def Linked (e : External) : Prop :=
  e.a ≠ e.target ∧ e.b = e.a ∧
  (∃ c, (e.a,e.target,c) ∈ e.links ∧ c ≠ .nom) ∧
  ∀ k, (k,[1,2]) ∉ e.prior

theorem external_iff (h : Head) (e : External) :
    external h e = true ↔ Linked e := by
  rw [external,CompoundLimits.exactExternal.iff_spec]
  simp [CompoundLimits.ManyToOne,CompoundLimits.Internal,CompoundLimits.OtherCase,
    CompoundLimits.Group.ids,Coordination.Choice,Coordination.Residual,group,
    Linked,and_assoc]
  constructor
  · rintro ⟨⟨_,ha,rfl,hb,hc⟩,hr⟩
    exact ⟨ha,hb,hc,hr⟩
  · rintro ⟨ha,hb,hc,hr⟩
    exact ⟨⟨e.a,ha,rfl,hb,hc⟩,hr⟩

structure Pairing where
  first : Coordination.Word
  sense : Option B023.Ca
  lastCase : Option B023.Vibhakti := some .nom

def inner (h : Head) : Option External → Bool
  | none => true
  | some e => external h e

def Built : Option External → Prop
  | none => True
  | some e => Linked e

def together (h : Head) (e : Option External) (p : Pairing) :=
  let key := (e.map External.first).getD "" ++ h.title
  let last : Coordination.Word := ⟨2,key,p.lastCase⟩
  inner h e && p.first.id != last.id &&
    Coordination.coordinate ⟨⟨[p.first,last],p.sense⟩,.join .dvandva [p.first.id,last.id]⟩ &&
    p.sense != some .samahara

def Joint (p : Pairing) : Prop :=
  p.first.id ≠ 2 ∧ (∃ c, p.first.vibhakti = some c) ∧
    (∃ c, p.lastCase = some c) ∧ p.sense = some .itaretara

theorem together_iff (h : Head) (e : Option External) (p : Pairing) :
    together h e p = true ↔ Built e ∧ Joint p := by
  have he : inner h e = true ↔ Built e := by cases e <;> simp [inner,Built,external_iff]
  have hc : ((p.sense = some .itaretara ∨ p.sense = some .samahara) ∧
      p.sense ≠ some .samahara) ↔ p.sense = some .itaretara := by
    cases p.sense with
    | none => simp
    | some c => cases c <;> simp
  simp [together,he,Coordination.exactCoordination.iff_spec,Coordination.coordinateSpec,
    Coordination.Many,Coordination.Choice,Joint,and_assoc,hc]

structure Offset where
  first : B018.Word
  links : B018.Dependencies
  style : Expression

inductive Row where
  | nom | gen
  deriving DecidableEq

/-- In the expanded expression the inflected pūrva bears the requested
case. The relation to the first member fixes its reference point. -/
def comparison (o : Offset) (r : Row) : CompoundClass.Query :=
  let a : CompoundClass.Analysis :=
    {x := o.first, y := ⟨2,"pūrva",.sup (if r == .nom then 2 else 17)⟩, links := o.links}
  ⟨a,match o.style with
    | .compounded => .joined .tatpurusa a.x a.y
    | .expanded => .free a.x a.y⟩

def Offset.Valid (o : Offset) :=
  o.first.token ≠ 2 ∧ ((2,o.first.token) ∈ o.links ∨ (o.first.token,2) ∈ o.links) ∧
    CompoundClass.triplet o.first 2

theorem comparison_iff (o : Offset) (r : Row) :
    CompoundClass.run .freeTat CompoundClass.comparison (comparison o r) = true ↔ o.Valid := by
  rw [CompoundClass.exactComparison.iff_spec]
  have hh : CompoundClass.triplet o.first 2 → ∃ i, o.first.ending = .sup i := by
    rintro ⟨i,h,_⟩
    exact ⟨i,h⟩
  cases hs : o.style <;>
    simp [CompoundClass.spec,CompoundClass.outcome,CompoundClass.supported,
      CompoundClass.comparisonSpec,comparison,hs,Offset.Valid,and_assoc]
  all_goals exact fun _ _ => hh

def compass (d : Coordination.Interval) : Coordination.Query
    (Coordination.Description Coordination.Interval) :=
  ⟨⟨⟨⟨1,"uttara",some .nom⟩,⟨2,"pūrva",some .nom⟩,[(1,2)]⟩,[],d⟩,
    .join .bahuvrihi [1,2]⟩

theorem compass_iff (d : Coordination.Interval) :
    Coordination.describe Coordination.intermediate (compass d) = true ↔
      Coordination.Between d := by
  simp [Coordination.exactInterval.iff_spec,Coordination.intervalSpec,
    Coordination.Contextual,Coordination.Supported,Coordination.Residual,
    Coordination.Choice,Coordination.Pair.ids,compass]

inductive Form where
  | simple (h : Head)
  | possessive (h : Head) (e : External)
  | paired (h : Head) (nested : Option External) (p : Pairing)
  | earlier (o : Offset)
  | interval (d : Coordination.Interval)

structure Input where
  form : Form
  row : Row
  count : Nat
  role : Role := .direct

def Form.head : Form → Head
  | .simple h | .possessive h _ | .paired h _ _ => h
  | .earlier o => .purva (some o.first.token)
  | .interval _ => .purva (some 1)

def Form.before : Form → List String
  | .simple _ => []
  | .possessive _ e => [e.first]
  | .paired _ e p => p.first.key :: (e.map External.first).toList
  | .earlier o => if o.style == .expanded then [] else [o.first.stem]
  | .interval _ => ["uttara/relative"]

def Form.kind : Form → Construction
  | .simple _ => .other
  | .possessive .. => .otherBahu
  | .paired .. => .dvandva
  | .earlier o => .instrumental 31 o.style
  | .interval _ => .directions226

def Form.history : Form → List Construction
  | .paired _ (some _) _ => [.otherBahu]
  | _ => []

def accepted (x : Input) :=
  number? x.count == some .pl &&
  match x.form with
  | .simple _ => true
  | .possessive h e => external h e
  | .paired h e p => together h e p
  | .earlier o => CompoundClass.run .freeTat CompoundClass.comparison (comparison o x.row)
  | .interval d => Coordination.describe Coordination.intermediate (compass d) && x.row == .gen

def Domain (x : Input) : Prop :=
  3 ≤ x.count ∧
  match x.form with
  | .simple _ => True
  | .possessive _ e => Linked e
  | .paired _ e p => Built e ∧ Joint p
  | .earlier o => o.Valid
  | .interval d => Coordination.Between d ∧ x.row = .gen

theorem accepted_iff (x : Input) : accepted x = true ↔ Domain x := by
  cases hf : x.form <;> simp [accepted,Domain,hf,(count_iff x.count).2.2.2,
    external_iff,together_iff,comparison_iff,compass_iff]

/-! The history follows the very right constituent passed through
the earlier checks. In particular a coordinated pair is not itself
a bahuvrīhi. A previous external predication has an independent veto. -/

def carrier (x : Input) : PronounScope.Carrier :=
  ⟨x.form.before ++ [x.form.head.key],x.role⟩

def Listed (x : Input) := x.role = .direct ∧ x.form.head.key ∈ PronounScope.sarvadi

private theorem member_iff (x : Input) : PronounScope.memberEnd (carrier x) ↔ Listed x := by
  unfold PronounScope.memberEnd carrier Listed
  cases x.role <;> simp [← List.getLast?_eq_some_iff]

def task (r : Row) : PronounScope.Task :=
  if r == .nom then .changeJas else .other

def site (x : Input) : PronounScope.Site :=
  ⟨carrier x,x.form.kind,x.form.history,task x.row⟩

private theorem task_iff (r : Row) : task r = .changeJas ↔ r = .nom := by
  cases r <;> simp [task]

open PronounScope in
def veto (x : Input) :=
  let q : Claim Site := ⟨site x,[false]⟩
  responds bahuBlock [false] q || responds thirdBlock [false] q ||
    responds coordBlock [false] q

def Barred (x : Input) : Prop :=
  (x.form.kind = .otherBahu ∨ .directions226 ∈ x.form.history ∨
    .otherBahu ∈ x.form.history) ∨
  (x.form.kind = .instrumental 31 .compounded ∨ x.form.kind = .instrumental 31 .expanded) ∨
  (x.form.kind = .dvandva ∧ x.row ≠ .nom)

open PronounScope in
theorem veto_iff (x : Input) : veto x = true ↔ Listed x ∧ Barred x := by
  simp only [veto,Bool.or_eq_true,exactBahuBlock.iff_spec,exactThirdBlock.iff_spec,
    exactDvandva.iff_spec,bahuSpec,thirdSpec,coordSpec,site,Barred,member_iff,
    ne_eq,task_iff,and_true,← and_or_left,or_assoc]

open PronounScope in
def compoundOption (x : Input) :=
  let q : Claim Site := ⟨site x,[false,true]⟩
  responds directional (Indeclinables.vibhasa true false) q ||
    responds coordOption (Indeclinables.vibhasa true false) q

def CompoundChoice (x : Input) : Prop :=
  Listed x ∧ (x.form.kind = .directions226 ∨
    (x.form.kind = .dvandva ∧ x.row = .nom ∧
      .directions226 ∉ x.form.history ∧ .otherBahu ∉ x.form.history))

open PronounScope in
theorem compound_iff (x : Input) : compoundOption x = true ↔ CompoundChoice x := by
  simp only [compoundOption,Bool.or_eq_true,exactDirections.iff_spec,exactJasDvandva.iff_spec,
    directionSpec,coordOptionSpec,site,member_iff,task_iff,and_true,← and_or_left,
    CompoundChoice]

def Form.single : Form → Bool
  | .simple _ => true
  | .earlier o => o.style == .expanded
  | _ => false

open PronounScope in
def lexicalOption (x : Input) :=
  let q : Claim Reading :=
    ⟨⟨.stem x.form.head.title,x.form.head.sense,.common,task x.row⟩,[false,true]⟩
  x.form.single && x.role == .direct &&
    (vary firstGroup (fun r => r.base == .stem "nema") q ||
     vary ordered (fun _ => true) q || vary ownUse (fun _ => true) q ||
     vary antaraUse (fun _ => true) q)

/-- The supplied lexical identity disambiguates a principal use of
sva from one naming kin or a possession. This is separate from the
test for a proper name of any of the words. -/
def LexicalChoice (x : Input) : Prop :=
  let k := x.form.head.title
  let s := x.form.head.sense
  x.form.single = true ∧ x.role = .direct ∧ x.row = .nom ∧
    (k ∈ ["prathama","carama","alpa","ardha","katipaya","nema"] ∨
     ((∃ point, s = .relative point) ∧
        k ∈ ["pūrva","para","avara","dakṣiṇa","uttara","apara","adhara"]) ∨
     (k = "sva" ∧ s ≠ .denotesKin ∧ s ≠ .denotesProperty) ∨
     (k = "antara" ∧ (s = .exterior ∨ s = .lowerGarment)))

open PronounScope in
theorem lexical_iff (x : Input) : lexicalOption x = true ↔ LexicalChoice x := by
  simp [lexicalOption,exactFirstGroup.iff_spec,exactRelative.iff_spec,exactSva.iff_spec,
    exactAntara.iff_spec,firstSpec,orderedSpec,ownSpec,antaraSpec,task_iff,
    LexicalChoice,and_assoc,← and_or_left,or_assoc]

def Varying (x : Input) := CompoundChoice x ∨ LexicalChoice x

/-- Prohibitions have priority. Where the gaṇa is silent a lexical
option can still add the positive path (prathama). Where the gaṇa
speaks a lexical option can also add the negative path (nema). -/
def statuses (x : Input) :=
  if veto x then [false]
  else if compoundOption x || lexicalOption x then [false,true]
  else [PronounScope.byGana (carrier x)]

def Permitted (x : Input) : Bool → Prop
  | true => ¬(Listed x ∧ Barred x) ∧ (Listed x ∨ Varying x)
  | false => ¬Listed x ∨ Barred x ∨ Varying x

theorem statuses_iff (x : Input) (b : Bool) :
    b ∈ statuses x ↔ Permitted x b := by
  have listed : PronounScope.byGana (carrier x) = true ↔ Listed x :=
    (PronounScope.exactSarvadi.iff_spec _).trans (member_iff x)
  have opt : (compoundOption x || lexicalOption x) = true ↔ Varying x := by
    rw [Bool.or_eq_true,compound_iff,lexical_iff,Varying]
  unfold statuses
  by_cases h : veto x = true
  · rw [if_pos h]
    obtain ⟨m,k⟩ := (veto_iff x).mp h
    cases b <;> simp [Permitted,m,k]
  rw [if_neg h]
  have clear := mt (veto_iff x).mpr h
  by_cases v : (compoundOption x || lexicalOption x) = true
  · rw [if_pos v]
    cases b <;> simp [Permitted,clear,opt.mp v]
  rw [if_neg v]
  have fixed := mt opt.mpr v
  by_cases m : Listed x
  · have k : ¬Barred x := fun p => clear ⟨m,p⟩
    cases b <;> simp [Permitted,fixed,m,k,listed.mpr m]
  · have absent := Bool.eq_false_iff.mpr (mt listed.mp m)
    cases b <;> simp [Permitted,m,fixed,absent]

theorem has_status (x : Input) : ∃ b, Permitted x b := by
  by_cases h : Listed x
  · by_cases k : Barred x
    · exact ⟨false,.inr (.inl k)⟩
    · exact ⟨true,fun h' => k h'.2,.inl h⟩
  · exact ⟨false,.inl h⟩

/-! The two continuations use different projections. Genitive retains
the feminine āp feature. The nominative is always masculine short a
by the domain restriction above. -/

inductive Cell where
  | jas | am (ap : Bool)
  deriving DecidableEq

def cell (x : Input) : Cell :=
  match x.row with
  | .nom => .jas
  | .gen => .am (x.form.kind == .directions226)

def Cell.row : Cell → Row
  | .jas => .nom
  | .am _ => .gen

theorem row_eq (x : Input) : (cell x).row = x.row := by
  cases h : x.row <;> simp [cell,h,Cell.row]

def designate : Pass Input Unit (Cell × Bool) where
  accepts := Domain
  allows x _ q := Domain x ∧ q.1 = cell x ∧ Permitted x q.2
  run x := if accepted x then (statuses x).map (fun b => ((),cell x,b)) else []
  checked := by
    rintro x ⟨⟩ ⟨c,b⟩
    cases b <;> cases h : accepted x <;>
      simp [h,List.mem_map,statuses_iff,← accepted_iff,eq_comm (a := c),and_comm]
  progress := by
    intro x
    constructor
    · intro h
      obtain ⟨b,hb⟩ := has_status x
      exact ⟨(),(cell x,b),h,rfl,hb⟩
    · rintro ⟨_,_,h,_⟩
      exact h

inductive Ending where
  | nominal (affix : B160.Ending)
  | genitive (sounds : B163.Stem)
  deriving DecidableEq, Repr

def retained := Ending.nominal (.keep (.direct .nom .pl))
def shi := Ending.nominal (.replace "śī")
def sam : B163.Stem := [.listed .s,.aa,.listed .m]
def nam : B163.Stem := [.listed .n,.aa,.listed .m]

def plural (b : Bool) : Declension.Request Declension.Plural :=
  ⟨⟨['a'],if b then .sarvanaman else .other,.masculine⟩,.nom,.pl,.replace "śī"⟩

def augment (ap b : Bool) (z : B163.Stem) : Augments.Nominal :=
  {slot := some (.gen,.pl),body := [if ap then .aa else .listed .a],
   sarvanaman := b,ap := ap,result := z}

def resolve (c : Cell) (b : Bool) : Ending :=
  match c with
  | .jas =>
    if Declension.run .nominativePlural Declension.jas (plural b)
    then .nominal (plural b).proposed else retained
  | .am ap =>
    if Augments.sutRun (augment ap b sam) then .genitive sam
    else if Augments.basicRun (augment ap b nam) then .genitive nam
    else .genitive [.aa,.listed .m]

/-- Independent normal forms, with no bare ām case. -/
def required : Row → Bool → Ending
  | .nom,false => retained
  | .nom,true => shi
  | .gen,false => .genitive nam
  | .gen,true => .genitive sam

theorem resolve_eq (c : Cell) (b : Bool) : resolve c b = required c.row b := by
  cases c with
  | jas =>
    have h : Declension.run .nominativePlural Declension.jas (plural b) = true ↔
        b = true := by
      rw [Declension.longShi.iff_spec]
      cases b <;> simp [Declension.pronounJas,Declension.Slot,plural,
        ← List.getLast?_eq_some_iff]
    cases b with
    | false =>
      rw [resolve,if_neg (mt h.mp Bool.false_ne_true)]
      rfl
    | true =>
      rw [resolve,if_pos (h.mpr rfl)]
      rfl
  | am ap =>
    have vowel : Augments.AFinal (augment ap b sam).body := by
      cases ap <;> simp [Augments.AFinal,augment]
    have hv : Augments.AFinal (augment ap b nam).body := vowel
    have available : Augments.Hrasva (augment ap b nam).body ∨
        (augment ap b nam).nadi = true ∨ (augment ap b nam).ap = true := by
      cases ap
      · exact .inl ⟨[],.a,rfl,by simp⟩
      · exact .inr (.inr rfl)
    have hs : Augments.sutRun (augment ap b sam) = true ↔ b = true := by
      rw [Augments.exactSut.iff_spec,Augments.SutAm]
      simp only [vowel,and_true]
      simp [Augments.GenPl,augment,sam]
    have hn : Augments.basicRun (augment ap b nam) = true ↔ b = false := by
      rw [Augments.exactBasicNut.iff_spec,Augments.BasicNut]
      simp only [hv,available,and_true,true_and]
      simp [Augments.GenPl,augment,nam]
    cases b <;> simp [resolve,hs,hn,required,Cell.row]

def inflect : Pass (Cell × Bool) Unit Ending where
  accepts _ := True
  allows q _ z := z = required q.1.row q.2
  run q := [((),resolve q.1 q.2)]
  checked := by
    rintro ⟨c,b⟩ ⟨⟩ z
    simp [resolve_eq]
  progress := by
    intro q
    exact iff_of_true trivial ⟨(),_,rfl⟩

theorem feeds : designate.Feeds inflect := fun _ _ _ _ => trivial

def grammar := designate.chain inflect feeds

def Derives (x : Input) (z : Ending) :=
  Domain x ∧ ∃ b, Permitted x b ∧ z = required x.row b

-- connects: Panini.Certified.PronounScope | Panini.Certified.Declension | complete | The compound history and lexical reading decide whether a masculine plural may replace jas with long śī.
theorem complete (x : Input) (z : Ending) :
    z ∈ grammar.outputs x ↔ Derives x z := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨_,⟨c,b⟩,_⟩,⟨h,hc,hb⟩,hz⟩
    change c = cell x at hc
    change z = required c.row b at hz
    rw [hc,row_eq] at hz
    exact ⟨h,b,hb,hz⟩
  · rintro ⟨h,b,hb,hz⟩
    refine ⟨((),(cell x,b),()),⟨h,rfl,hb⟩,?_⟩
    change z = required (cell x).row b
    rw [row_eq,hz]

theorem progress (x : Input) : Domain x ↔ grammar.outputs x ≠ [] := by
  change grammar.accepts x ↔ _
  rw [Pass.productive]
  simp [Pass.outputs]

/-- Every granted status has a continuation in the actual run. -/
theorem witness (x : Input) (b : Bool) (hd : Domain x) (hb : Permitted x b) :
    (((),(cell x,b),()),required x.row b) ∈ grammar.run x := by
  rw [grammar.checked]
  refine ⟨⟨hd,rfl,hb⟩,?_⟩
  change required x.row b = required (cell x).row b
  rw [row_eq]

/-- The chain has two total, acyclic passes. All input scans are
structural on finite lists. There is exactly one ending per branch. -/
theorem bound (x : Input) : (grammar.outputs x).length ≤ 2 := by
  rw [grammar,Pass.outputs_chain]
  have singleton (qs : List (Cell × Bool)) :
      (qs.flatMap inflect.outputs).length = qs.length := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      simp [inflect,Pass.outputs,Nat.add_comm]
  rw [singleton]
  have h : (statuses x).length ≤ 2 := by
    unfold statuses
    split
    · decide
    · split <;> simp
  cases hp : accepted x <;> simp [Pass.outputs,designate,hp,h]

/-- Recover the status from either actual ending. -/
theorem output_iff (x : Input) (b : Bool) :
    required x.row b ∈ grammar.outputs x ↔ Domain x ∧ Permitted x b := by
  have inj (a : Bool) : required x.row b = required x.row a ↔ a = b := by
    cases x.row <;> cases a <;> cases b <;> decide
  simp [complete,Derives,inj]

def pairInput (h : Head) (e : Option External) (p : Pairing) (n : Nat) (r : Row) :
    Input := ⟨.paired h e p,r,n,.direct⟩

-- connects: Panini.Certified.Coordination | Panini.Certified.PronounScope | pair_shi_iff | Recover the mutual reading and the absence of an inner external predication from the actual jas replacement.
theorem pair_shi_iff (h : Head) (e : Option External) (p : Pairing) (n : Nat) :
    shi ∈ grammar.outputs (pairInput h e p n .nom) ↔
      3 ≤ n ∧ Joint p ∧ e = none ∧ h.key ∈ PronounScope.sarvadi := by
  rw [show shi = required (pairInput h e p n .nom).row true from rfl,output_iff]
  cases e <;> by_cases l : h.key ∈ PronounScope.sarvadi <;>
    simp [pairInput,Domain,Built,Permitted,Listed,Barred,Varying,CompoundChoice,
      LexicalChoice,Form.single,Form.head,Form.history,Form.kind,l]

-- connects: Panini.Certified.CompoundLimits | Panini.Certified.PronounScope | nested_iff | A co-referential nominative group linked externally remains a veto when its output becomes the last member of a mutual coordination.
theorem nested_iff (h : Head) (e : External) (p : Pairing) (n : Nat) (z : Ending) :
    z ∈ grammar.outputs (pairInput h (some e) p n .nom) ↔
      3 ≤ n ∧ Linked e ∧ Joint p ∧ z = retained := by
  by_cases l : h.key ∈ PronounScope.sarvadi <;>
    simp [complete,Derives,pairInput,Domain,Built,Permitted,Listed,Barred,Varying,
      CompoundChoice,LexicalChoice,Form.single,Form.head,Form.history,Form.kind,
      l,required,and_assoc]

-- connects: Panini.Certified.PronounScope | Panini.Certified.Augments | pair_genitive | For the very same pair the jas-only option cannot introduce suṭ, and the live genitive instead gains nuṭ.
theorem pair_genitive (h : Head) (e : Option External) (p : Pairing) (n : Nat) :
    let x := pairInput h e p n .gen
    (.genitive nam ∈ grammar.outputs x ↔ 3 ≤ n ∧ Built e ∧ Joint p) ∧
      .genitive sam ∉ grammar.outputs x := by
  dsimp only
  rw [show Ending.genitive nam = required (pairInput h e p n .gen).row false from rfl,
    show Ending.genitive sam = required (pairInput h e p n .gen).row true from rfl,
    output_iff,output_iff]
  by_cases l : h.key ∈ PronounScope.sarvadi <;>
    simp [pairInput,Domain,Permitted,Listed,Barred,Varying,CompoundChoice,
      LexicalChoice,Form.single,Form.head,Form.kind,l]

-- connects: Panini.Certified.CompoundClass | Panini.Certified.PronounScope | comparison_veto | Both the joined and expanded instrumental comparison veto relative pūrva's positive branch.
theorem comparison_veto (o : Offset) (r : Row) (n : Nat) :
    let x : Input := ⟨.earlier o,r,n,.direct⟩
    (required r false ∈ grammar.outputs x ↔ 3 ≤ n ∧ o.Valid) ∧
      required r true ∉ grammar.outputs x := by
  dsimp only
  rw [show r = (Input.mk (.earlier o) r n .direct).row from rfl]
  have listed : (Head.purva (some o.first.token)).key ∈ PronounScope.sarvadi := by
    change "pūrva/relative" ∈ PronounScope.sarvadi
    decide
  have result := output_iff (Input.mk (.earlier o) r n .direct)
  rw [result,result]
  cases hs : o.style <;> simp [Domain,Permitted,Barred,Listed,Form.kind,Form.head,hs,listed]

-- connects: Panini.Certified.Coordination | Panini.Certified.Augments | interval_iff | The two matching conventional bearings license both genitive augments under the directional exception.
theorem interval_iff (d : Coordination.Interval) (n : Nat) (b : Bool) :
    required .gen b ∈ grammar.outputs ⟨.interval d,.gen,n,.direct⟩ ↔
      3 ≤ n ∧ Coordination.Between d := by
  have listed : (Head.purva (some 1)).key ∈ PronounScope.sarvadi := by decide
  rw [output_iff (Input.mk (.interval d) .gen n .direct) b]
  cases b <;> simp [Domain,Permitted,Barred,Listed,Form.kind,Form.head,Form.history,
    listed,Varying,CompoundChoice]

/-! Worked paths and nearby failures. -/

private def katara : Pairing := ⟨⟨1,"katara",some .nom⟩,some .itaretara,some .nom⟩
private def nested : External := ⟨"vasana",4,4,9,[(4,9,.gen)],[]⟩
private def cloth : Pairing := {katara with first := ⟨1,"vastrāntara",some .nom⟩}

example : grammar.outputs (pairInput .katama none katara 4 .nom) = [retained,shi] ∧
    grammar.outputs (pairInput .katama none katara 4 .gen) = [.genitive nam] := by decide

example : grammar.outputs (pairInput .katama none {katara with sense := some .samuccaya}
    4 .nom) = [] ∧ grammar.outputs (pairInput .katama none katara 2 .nom) = [] := by decide

example : grammar.outputs (pairInput (.antara .exterior) (some nested) cloth 5 .nom) =
    [retained] ∧ grammar.outputs (pairInput (.antara .exterior)
      (some {nested with b := 8}) cloth 5 .nom) = [] := by decide

example : grammar.outputs ⟨.simple .prathama,.nom,4,.direct⟩ = [retained,shi] ∧
    grammar.outputs ⟨.simple .prathama,.gen,4,.direct⟩ = [.genitive nam] ∧
    grammar.outputs ⟨.simple .nema,.nom,4,.direct⟩ = [retained,shi] ∧
    grammar.outputs ⟨.simple .nema,.gen,4,.direct⟩ = [.genitive sam] := by decide

example : grammar.outputs ⟨.simple (.sva .other),.nom,3,.direct⟩ = [retained,shi] ∧
    grammar.outputs ⟨.simple (.sva .denotesKin),.nom,3,.direct⟩ = [retained] ∧
    grammar.outputs ⟨.simple .sarva,.nom,3,.name⟩ = [retained] ∧
    grammar.outputs ⟨.simple .sarva,.nom,3,.direct⟩ = [shi] := by decide

private def month (s : Expression) : Offset := ⟨⟨1,"māsa",.sup 6⟩,[(1,2)],s⟩

example : grammar.outputs ⟨.simple (.purva (some 1)),.nom,3,.direct⟩ = [retained,shi] ∧
    grammar.outputs ⟨.earlier (month .expanded),.nom,3,.direct⟩ = [retained] ∧
    grammar.outputs ⟨.earlier (month .compounded),.nom,3,.direct⟩ = [retained] ∧
    grammar.outputs ⟨.earlier ⟨⟨1,"māsa",.sup 3⟩,[(1,2)],.compounded⟩,
      .nom,3,.direct⟩ = [] := by decide

example : grammar.outputs
    ⟨.interval ⟨.conventional 1,.conventional 2,some (2,1)⟩,.gen,4,.direct⟩ =
      [.genitive nam,.genitive sam] ∧ grammar.outputs
    ⟨.interval ⟨.conventional 1,.epithet 2,some (2,1)⟩,.gen,4,.direct⟩ = [] := by decide

end Panini.Whole.PronounVeto
