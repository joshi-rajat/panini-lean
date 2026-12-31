import Panini.Whole.PitchControl
import Panini.Whole.Pass
import Panini.Certified.Absolutives
import Panini.Certified.Tense
import Panini.Certified.GradeLocus
import Panini.Certified.Opening
import Panini.Certified.Interpretation
import Panini.Certified.VerbAlternation
import Panini.Certified.Bases

/-!
# Which ṛ can become ar, and where does the cluster come from?

Use the two transitive roots of PitchControl's primary branch, kṛ 'make'
and hṛ 'take'. We derive its assumed kar/har bases. Consider just tṛc
for an agent noun and the two ordinary niṣṭhā stems for past reference.
A past agent has two paths in this fragment. Only the first of the two
ṛ occurrences in kṛ+tṛ or hṛ+tṛ can undergo the grade. With kta or
ktavatu the deleted k prevents it. The same parsed affix supplies both
the marker evidence and the segment sequence after the root vowel.
Grade is tested at any index with any proposed replacement nucleus
and duration. The surviving r joins the actual t to change the weight.

Limits: simple lexical entries, intended object, ordinary past usage
without the inception or motion extensions, direct aniṭ attachment,
no prefix, intervening augment, independent prohibition or reassignment
of markers. The gap is checked, its origin is upstream. The calendar
qualifies only the niṣṭhā reading. Other agent formations including
ṇvul and tṛn are outside. Output is a stem with the grammatical weight
of its first vowel, before inflection, external sandhi or accent.

Sources, Kāśikā and accompanying notes:
* Agent examples kartā, hartā and the ordinary past participles
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.133.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.102.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.70.htm
* Implicit ik, causal kit, the ar continuation and the grade prescription
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.3.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.5.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.51.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* Immediate consonants and the exception to lightness
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.7.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.11.htm
-/

namespace Panini.Whole.VowelScope
open Certified Batch
open B008 (Phone Piece oral)
open PitchControl (Root)

inductive Ending where | trc | kta | ktavatu
  deriving DecidableEq

structure Input where
  root : Root
  role : Absolutives.Denoted
  time : Tense.Calendar
  gap : List Sound := []

def onset : Root → Sound
  | .make => .k
  | .take => .h

def role : Absolutives.Denoted → KrtFormation.Role
  | .agent => .agent
  | .object => .object
  | _ => .action

def past (q : Input) (s : Tense.Sign) : Tense.Base :=
  {time := q.time, root := if q.root = .make then .krn else .other 1, result := .give s}

def assignment (q : Input) (a : Absolutives.Affix) : Absolutives.Assignment :=
  {affix := a, result := q.role, valency := .objectIntended,
   root := if q.root = .make then .krny else .other}

def grant (q : Input) (e : Ending) :=
  q.gap.isEmpty && match e with
  | .trc => PitchControl.grant (.primary q.root (role q.role))
  | .kta => Tense.nistha (past q .kta) && Absolutives.exclusive (assignment q .kta)
  | .ktavatu => Tense.nistha (past q .ktavatu) &&
      Absolutives.fills (assignment q (.otherKrt 1))

def Permits (q : Input) (e : Ending) :=
  q.gap = [] ∧ match e with
  | .trc => q.role = .agent
  | .kta => Tense.Past q.time ∧ q.role = .object
  | .ktavatu => Tense.Past q.time ∧ q.role = .agent

-- connects: Panini.Certified.Tense | Panini.Certified.Absolutives | grant_iff | The same past reading supplies the two k-marked candidates whose roles separate their continuations.
theorem grant_iff (q : Input) (e : Ending) : grant q e = true ↔ Permits q e := by
  cases e with
  | trc =>
    have a : role q.role = .agent ↔ q.role = .agent := by
      cases q.role <;> decide
    simp [grant,Permits,PitchControl.grant_iff,PitchControl.Qualified,a]
  | kta =>
    simp [grant,Permits,Tense.exactNistha.iff_spec,Tense.NisthaLaw,past,
      Absolutives.exactExclusive.iff_spec,Absolutives.ExclusiveSpec,
      Absolutives.Passive,assignment]
  | ktavatu =>
    simp [grant,Permits,Tense.exactNistha.iff_spec,Tense.NisthaLaw,past,
      Absolutives.exactDefault.iff_spec,Absolutives.FillsSpec,Absolutives.Krt,assignment]

def Domain (q : Input) :=
  q.gap = [] ∧ (q.role = .agent ∨ (Tense.Past q.time ∧ q.role = .object))

theorem license (q : Input) : Domain q ↔ ∃ e, Permits q e := by
  constructor
  · rintro ⟨d,a|p⟩
    · exact ⟨.trc,d,a⟩
    · exact ⟨.kta,d,p⟩
  · rintro ⟨e,d,p⟩
    refine ⟨d,?_⟩
    cases e with
    | trc => exact .inl p
    | kta => exact .inr p
    | ktavatu => exact .inl p.2

/-! Read the two projections of each marked suffix once. The alphabet
below covers all phones occurring in these three recitations. -/
def dental : Phone := .c (.stop .dental .voiceless)
def velar : Phone := .c (.stop .velar .voiceless)

def pieces : Ending → List Piece
  | .trc => PitchControl.pieces .trc
  | .kta => B008.analyse (.affix false false) [velar,dental,oral .a]
  | .ktavatu => B008.analyse (.affix false false)
      [velar,dental,oral .a,.c .v,oral .a,dental,.v .u .unspecified true]

def letter : Phone → Option Sound
  | .c (.stop .dental .voiceless) => some .t
  | .c (.stop .velar .voiceless) => some .k
  | .c (.stop .palatal .voiceless) => some .c
  | .c .v => some .v
  | .v .vocalicR .. => some .«ṛ»
  | .v .u .. => some .u
  | .v .a .. => some .a
  | _ => none

def body (e : Ending) := ((pieces e).flatMap Piece.overt).filterMap letter
def marks (e : Ending) := ((pieces e).flatMap Piece.lost).filterMap letter

theorem parsed (e : Ending) :
    (body e,marks e) = match e with
      | .trc => ([.t,.«ṛ»],[.c])
      | .kta => ([.t,.a],[.k])
      | .ktavatu => ([.t,.a,.v,.a,.t],[.k,.u]) := by
  cases e <;> rfl

def designation (e : Ending) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := (marks e).map B175.code,
   out := [.ardhadhatuka]}

def suffix (e : Ending) : VerbAlternation.Suffix :=
  {cls := if Absolutives.assigns (designation e) .ardhadhatuka then .ardha else .other,
   text := (body e).map B175.code, marks := if (marks e).contains .k then [.k] else []}

def tape (r : Root) (e : Ending) := onset r :: Sound.«ṛ» :: body e

/-- The operand range is the final segment of the aṅga, before applying
the ik restriction. Indices on the entire ungraded form start at zero. -/
def trial (r : Root) (e : Ending) (n : Nat) : GradeLocus.Target :=
  ⟨⟨.grade .guna,false,[⟨1,.«ṛ»,.regular⟩]⟩,
   ⟨n,((tape r e)[n]?).getD .a,.regular⟩,.guna⟩

def obstacle (r : Root) (e : Ending) (n : Nat) : GradeLocus.Query :=
  ⟨{target := trial r e n,trigger := 1,ardha := true,onset := (body e).head?,
    events := (marks e).map fun mark => .marker 1 mark .affix},.block⟩

theorem locus (r : Root) (e : Ending) (n : Nat) :
    GradeLocus.supplies (trial r e n) = true ↔ n = 1 := by
  rw [GradeLocus.exactLocus.iff_spec]
  constructor
  · intro h
    have here := h.2.2.1
    simpa [trial] using congrArg GradeLocus.Position.index (List.mem_singleton.mp here)
  · rintro rfl
    exact ⟨rfl,rfl,List.mem_singleton.mpr rfl,.inr (.inr (.inl rfl))⟩

theorem veto (r : Root) (e : Ending) (n : Nat) :
    GradeLocus.issue GradeLocus.afterMarker (obstacle r e n) = true ↔
      n = 1 ∧ e ≠ .trc := by
  have causes : GradeLocus.hasCause (obstacle r e n).data ↔ e ≠ .trc := by
    rw [← GradeLocus.cause_test]
    change ((marks e).map fun mark => GradeLocus.Event.marker 1 mark .affix).any
      (GradeLocus.marked 1) = true ↔ _
    cases e <;> decide
  rw [GradeLocus.exactMarker.iff_spec,GradeLocus.markerSpec,causes]
  change GradeLocus.licensed (trial r e n) ∧ _ ∧ (.block = GradeLocus.Response.block ∨ _) ↔ _
  rw [← GradeLocus.exactLocus.iff_spec,locus]
  simp

def liquid (nucleus : Sound) (t : Nat) : Interpretation.Change :=
  let a : Interpretation.Phone := {base := nucleus,time := t}
  ⟨{base := .«ṛ»,time := 1},[a],[a,Interpretation.trill]⟩

def proposal (r : Root) (e : Ending) (nucleus : Sound) : VerbAlternation.Site :=
  {left := [B175.code (onset r)],trial := 'f',right := [],a := suffix e,
   out := [B175.code (onset r),B175.code nucleus,'r']}

def candidate (r : Root) (e : Ending) (n : Nat) (nucleus : Sound) (t : Nat) :=
  GradeLocus.supplies (trial r e n) &&
  !GradeLocus.issue GradeLocus.afterMarker (obstacle r e n) &&
  Opening.grade .guna ⟨nucleus,t,.udatta,false,true⟩ &&
  Interpretation.withLiquid (liquid nucleus t) &&
  VerbAlternation.regularRun (proposal r e nucleus)

private theorem free (e : Ending) : VerbAlternation.Free (suffix e) ↔ e = .trc := by
  have ardha : Absolutives.assigns (designation e) .ardhadhatuka = true := by
    apply (Absolutives.exactRemainder.iff_spec _).mpr
    exact ⟨rfl,rfl,by cases e <;> decide,rfl⟩
  simp only [suffix,ardha,if_true,VerbAlternation.Free,VerbAlternation.Verbal]
  cases e <;> decide

/-- The vocalic ṛ of tṛc cannot compete at index 3. The single winning
replacement is proved against arbitrary sound, duration and position. -/
-- connects: Panini.Certified.GradeLocus | Panini.Certified.VerbAlternation | candidate_iff | Evaluate the deleted marker on the affix causing the final-ik grade, preserving the second ṛ.
-- connects: Panini.Certified.Opening | Panini.Certified.Interpretation | candidate_iff | The grade name constrains the replacement duration and r follows the short a replacing ṛ.
theorem candidate_iff (r : Root) (e : Ending) (n : Nat) (nucleus : Sound) (t : Nat) :
    candidate r e n nucleus t = true ↔ n = 1 ∧ e = .trc ∧ nucleus = .a ∧ t = 1 := by
  have g : Opening.gu ⟨nucleus,t,.udatta,false,true⟩ ∧ Interpretation.liquid (liquid nucleus t) ↔
      nucleus = .a ∧ t = 1 := by
    simp only [Opening.gu,Interpretation.liquid,liquid]
    constructor
    · rintro ⟨a,⟨y,h,b,_⟩⟩
      simp only [List.cons.injEq,and_true] at h
      subst y
      rcases a with a|⟨_,h|h⟩
      · exact a
      · simp [h] at b
      · simp [h] at b
    · rintro ⟨rfl,rfl⟩
      simp
  have ban : (!GradeLocus.issue GradeLocus.afterMarker (obstacle r e n)) = true ↔
      ¬ (n = 1 ∧ e ≠ .trc) := by
    rw [← veto]
    cases GradeLocus.issue GradeLocus.afterMarker (obstacle r e n) <;> decide
  simp only [candidate,Bool.and_eq_true,locus,ban,
    Opening.exactGu.iff_spec,Interpretation.exactLiquid.iff_spec,
    VerbAlternation.exactRegular.iff_spec,VerbAlternation.Regular]
  constructor
  · rintro ⟨⟨⟨⟨i,no⟩,a⟩,b⟩,_⟩
    exact ⟨i,by simpa [i] using no,g.mp ⟨a,b⟩⟩
  · rintro ⟨rfl,rfl,h⟩
    obtain ⟨a,b⟩ := g.mpr h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨⟨⟨⟨rfl,by simp⟩,a⟩,b⟩,(free _).mpr rfl,rfl,
      ['a','r'],.inr (.inr (.inl ⟨.inl rfl,rfl⟩)),rfl⟩

/-! The first pass can now try the only possible replacement. No
information about the chosen suffix or its markers survives in Edge. -/
structure Edge where
  first : Sound
  vowel : Sound
  rest : List Sound
  deriving DecidableEq

def edge (r : Root) (e : Ending) : Edge :=
  if candidate r e 1 .a 1 then ⟨onset r,.a,.r :: body e⟩
  else ⟨onset r,.«ṛ»,body e⟩

def boundary (r : Root) : Ending → Edge
  | .trc => ⟨onset r,.a,[.r,.t,.«ṛ»]⟩
  | .kta => ⟨onset r,.«ṛ»,[.t,.a]⟩
  | .ktavatu => ⟨onset r,.«ṛ»,[.t,.a,.v,.a,.t]⟩

theorem contact (r : Root) (e : Ending) : edge r e = boundary r e := by
  unfold edge
  cases e <;> simp only [candidate_iff,true_and,reduceCtorEq,if_true,if_false] <;> rfl

def menu (q : Input) := [Ending.trc,.kta,.ktavatu].filter (grant q)

theorem menu_iff (q : Input) (e : Ending) : e ∈ menu q ↔ Permits q e := by
  rw [menu,List.mem_filter,grant_iff]
  exact and_iff_right (by cases e <;> decide)

def initial : Pass Input Ending Edge where
  accepts := Domain
  allows q e x := Permits q e ∧ x = boundary q.root e
  run q := (menu q).map fun e => (e,edge q.root e)
  checked := by
    intro q e x
    simp only [List.mem_map,Prod.mk.injEq,menu_iff,contact]
    constructor
    · rintro ⟨_,a,rfl,rfl⟩
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨e,a,rfl,rfl⟩
  progress := by
    intro q
    simp [license]

/-! The weight pass can take any segment sequence after a short a or ṛ.
Only the first two following segments matter. A more distant cluster
cannot displace laghu here. -/

abbrev Result := List Sound × B013.Weight

def Edge.word (x : Edge) := x.first :: x.vowel :: x.rest

def Ready (x : Edge) := x.vowel = .a ∨ x.vowel = .«ṛ»

def weight (x : Edge) : B013.Weight :=
  if Initial.cluster (x.rest.take 2) then .guru else .laghu

def weigh (x : Edge) : Bool :=
  let s : Bases.Syllable := ⟨x.vowel,1,x.rest,weight x⟩
  (x.vowel == .a || x.vowel == .«ṛ») &&
    (Bases.lighter s || Bases.heavyAtCluster s)

def Reading (x : Edge) (o : Result) :=
  Ready x ∧ o.1 = x.word ∧
    ((Bases.cluster x.rest ∧ o.2 = .guru) ∨
     (¬ Bases.cluster x.rest ∧ o.2 = .laghu))

private theorem joined (xs : List Sound) :
    Opening.conjoined (xs.take 2) ↔ Bases.cluster xs := by
  rw [← Opening.exactCluster.iff_spec,Initial.cluster_iff]
  match xs with
  | [] | [_] | _ :: _ :: _ => simp [Bases.cluster,and_assoc]

theorem heavy (x : Edge) : weight x = .guru ↔ Bases.cluster x.rest := by
  simp [weight,Opening.exactCluster.iff_spec,joined]

theorem light (x : Edge) : weight x = .laghu ↔ ¬ Bases.cluster x.rest := by
  simp [weight,Opening.exactCluster.iff_spec,joined]

-- connects: Panini.Certified.Opening | Panini.Certified.Bases | weigh_iff | The two immediately following phones form precisely the cluster displacing laghu for a short nucleus.
theorem weigh_iff (x : Edge) : weigh x = true ↔ Ready x := by
  simp only [weigh,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Ready,
    Bases.exactLight.iff_spec,Bases.exactHeavyCluster.iff_spec,
    Bases.lightSpec,Bases.clusterSpec,Bases.short,light,heavy]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  have v : x.vowel ∉ decode .h 14 := by rcases h with h|h <;> rw [h] <;> decide
  by_cases c : Bases.cluster x.rest <;> simp [v,c]

theorem reading_iff (x : Edge) (o : Result) :
    Reading x o ↔ Ready x ∧ o = (x.word,weight x) := by
  unfold Reading
  rw [← light,← heavy]
  cases h : weight x <;> simp [Prod.ext_iff]

def terminal : Pass Edge Unit Result where
  accepts := Ready
  allows x _ o := Reading x o
  run x := if weigh x then [((),(x.word,weight x))] else []
  checked := by
    rintro x ⟨⟩ o
    rw [reading_iff]
    simp [List.mem_ite_nil_right,weigh_iff]
  progress := by
    intro x
    simp [reading_iff]

theorem ready (r : Root) (e : Ending) : Ready (boundary r e) := by
  cases e <;> simp [Ready,boundary]

theorem safe : initial.Feeds terminal := by
  intro q e x h
  change Permits q e ∧ x = boundary q.root e at h
  rw [h.2]
  exact ready _ _

def grammar := initial.chain terminal safe
def run (q : Input) := grammar.outputs q

/-- An endpoint criterion stated directly in terms of reference time,
participant, segments and weight. Neither a trial site nor a grade
decision is an input to this relation. -/
def Surface (q : Input) (o : Result) :=
  q.gap = [] ∧
  ((q.role = .agent ∧ o = ([onset q.root,.a,.r,.t,.«ṛ»],.guru)) ∨
   (Tense.Past q.time ∧ q.role = .object ∧ o = ([onset q.root,.«ṛ»,.t,.a],.laghu)) ∨
   (Tense.Past q.time ∧ q.role = .agent ∧
     o = ([onset q.root,.«ṛ»,.t,.a,.v,.a,.t],.laghu)))

theorem through (q : Input) (o : Result) :
    o ∈ run q ↔ ∃ e, Permits q e ∧
      o = ((boundary q.root e).word,weight (boundary q.root e)) := by
  rw [run,Pass.realizes]
  change (∃ path : Ending × Edge × Unit,
    (Permits q path.1 ∧ path.2.1 = boundary q.root path.1) ∧
      Reading path.2.1 o) ↔ _
  constructor
  · rintro ⟨⟨e,x,_⟩,⟨a,h⟩,m⟩
    change x = boundary q.root e at h
    subst x
    exact ⟨e,a,((reading_iff ..).mp m).2⟩
  · rintro ⟨e,a,h⟩
    exact ⟨(e,boundary q.root e,()),⟨a,rfl⟩,(reading_iff ..).mpr ⟨ready ..,h⟩⟩

-- connects: Panini.Certified.GradeLocus | Panini.Certified.Bases | complete | Blocking the final ṛ grade prevents the r+t cluster, giving light ṛ in the past participles and heavy short a in the agent noun.
theorem complete (q : Input) (o : Result) : o ∈ run q ↔ Surface q o := by
  rw [through]
  constructor
  · rintro ⟨e,⟨d,a⟩,h⟩
    refine ⟨d,?_⟩
    cases e with
    | trc => exact .inl ⟨a,h⟩
    | kta => exact .inr (.inl ⟨a.1,a.2,h⟩)
    | ktavatu => exact .inr (.inr ⟨a.1,a.2,h⟩)
  · rintro ⟨d,⟨a,h⟩|⟨p,b,h⟩|⟨p,a,h⟩⟩
    · exact ⟨.trc,⟨d,a⟩,h⟩
    · exact ⟨.kta,⟨d,p,b⟩,h⟩
    · exact ⟨.ktavatu,⟨d,p,a⟩,h⟩

theorem progress (q : Input) : Domain q ↔ ∃ o, o ∈ run q := by
  rw [license]
  constructor
  · rintro ⟨e,h⟩
    exact ⟨_,(through ..).mpr ⟨e,h,rfl⟩⟩
  · rintro ⟨o,h⟩
    obtain ⟨e,a,_⟩ := (through ..).mp h
    exact ⟨e,a⟩

/-- Connect the exact SLP1 stem assumed at entry to the instrumental
calculation. Among our outputs only the heavy one can fill this slot. -/
-- connects: Panini.Whole.PitchControl | Panini.Certified.GradeLocus | pitchInput | Supply the kar or har grade assumed at the primary tṛc edge and distinguish it from the past agent participle.
theorem pitchInput (q : Input) (o : Result) (h : o ∈ run q) :
    String.mk (o.1.map B175.code) =
      PitchControl.stem (PitchControl.before (.primary q.root .agent)) .trc ↔
      o.2 = .guru := by
  obtain ⟨_,⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩⟩ := (complete ..).mp h <;>
    cases q.root <;> decide

/-! Termination uses two acyclic passes. Checking a calendar scans the
finite alternatives, the citation has at most seven phones, and the
second pass returns exactly one result for every licensed edge. -/
theorem normal (q : Input) :
    run q = (menu q).map (fun e => ((boundary q.root e).word,weight (boundary q.root e))) := by
  have one (e : Ending) : terminal.outputs (boundary q.root e) =
      [((boundary q.root e).word,weight (boundary q.root e))] := by
    simp [Pass.outputs,terminal,weigh_iff,ready]
  have first : initial.outputs q = (menu q).map (boundary q.root) := by
    simp [Pass.outputs,initial,Function.comp_def,contact]
  rw [run,grammar,Pass.outputs_chain,first,List.flatMap_map]
  induction menu q with
  | nil => rfl
  | cons e es ih => rw [List.flatMap_cons,ih,one,List.singleton_append,List.map_cons]

theorem bound (q : Input) : (run q).length ≤ 2 := by
  have exclusion : grant q .trc = true → ¬ grant q .kta = true := by
    intro a b
    have ha : q.role = .agent := ((grant_iff ..).mp a).2
    have hb : q.role = .object := ((grant_iff ..).mp b).2.2
    rw [ha] at hb
    contradiction
  rw [normal,List.length_map]
  cases a : grant q .trc <;> cases b : grant q .kta <;> cases c : grant q .ktavatu <;>
    simp [menu,a,b,c] at exclusion ⊢

def clock : Tense.Calendar := ⟨10,5,3,⟨4,some 1⟩,[]⟩
def maker : Input := ⟨.make,.agent,clock,[]⟩
def taken : Input := ⟨.take,.object,clock,[]⟩
def mixed : Tense.Calendar := {clock with more := [⟨7,none⟩]}

theorem contrasts :
    run maker = [([.k,.a,.r,.t,.«ṛ»],.guru),([.k,.«ṛ»,.t,.a,.v,.a,.t],.laghu)] ∧
    run taken = [([.h,.«ṛ»,.t,.a],.laghu)] ∧
    run {maker with root := .take,time := mixed} = [([.h,.a,.r,.t,.«ṛ»],.guru)] ∧
    run {maker with role := .object} = [([.k,.«ṛ»,.t,.a],.laghu)] := by decide

theorem controls :
    candidate .make .trc 3 .a 1 = false ∧
    candidate .make .trc 1 .a 2 = false ∧
    candidate .take .kta 1 .a 1 = false ∧
    ([.k,.a,.r,.t,.«ṛ»],.laghu) ∉ run maker ∧
    ([.h,.a,.r,.t,.a],.guru) ∉ run taken ∧
    run {taken with time := mixed} = [] ∧
    run {maker with gap := [.i]} = [] ∧
    run {maker with role := .instrument} = [] := by decide

end Panini.Whole.VowelScope
