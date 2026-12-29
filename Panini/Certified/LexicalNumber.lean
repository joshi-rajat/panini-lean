import Panini.Certified.CompoundGender

/-!
# Number and gender at a compound node

The order is the project's sūtrapāṭha. Sources are the Kāśikā and
Nyāsa at the cited numbers, except where specified. A question concerns
the local contribution of one prescription. The first pair of decisions
precedes the independent listed combinations and counting provisions.
This distinction matters. A contribution of 6 can be superseded by the
option of 12. A material kind here is a category of physical things,
not a quality or an action. A term for a kind used to pick out particular
entities lacks the required intention even if it has the right lexical
classification.

A genuine dvandva analysis supplies distinct, jointly usable designations
after any relevant single-survivor operation. A list of synonyms with
no distinct referents, a repeated identical term, and a class plus its own
subtype without separate reference do not constitute such an analysis
(Nyāsa on 12). This is an upstream condition on coordination. The
inhabitants of the individual lexical and semantic classes need not
form a finite lexicon.
-/

namespace Panini.Certified.LexicalNumber
open Batch
open B028 (Reading Gender)
open CompoundGender (Query check check_iff)

inductive Denotation where
  | living | inanimate | quality | action | other
  deriving DecidableEq

inductive Nomination where
  | name | kind | other
  deriving DecidableEq

/-- In the livestock class a horse and a mare form a restricted lexical
pair. A generic term for cattle used specifically for cows can still
denote a distinct variety beside a word for bulls. -/
inductive Family where
  | tree | game | grass | grain | condiment | livestock | bird | other
  deriving DecidableEq

inductive Lexeme where
  | ashva | vadava | purva | apara | adhara | uttara | other (key : String)
  deriving DecidableEq

inductive Animal where
  | horse | mare | other
  deriving DecidableEq

structure Term where
  key : Lexeme
  domain : Denotation := .inanimate
  use : Nomination := .kind
  individuals : Bool := false
  family : Family := .other
  specific : Bool := true
  animal : Animal := .other
  population : Bool := false
  pluralForm : Bool := false

structure Group where
  kind : CompoundGender.Kind
  first : Term
  second : Term
  more : List Term := []

def terms (g : Group) := g.first :: g.second :: g.more

def general (g : Group) : List Reading :=
  if g.kind == .dvandva && (terms g).all fun x =>
      x.use == .kind && !x.individuals && x.domain == .inanimate
  then B028.Policy.required.readings else []

def KindOnly (q : Query Group Reading) : Prop :=
  q.site.kind = .dvandva ∧
  (∀ t ∈ terms q.site, t.use = .kind ∧ t.domain = .inanimate) ∧
  ¬ (∃ t ∈ terms q.site, t.individuals = true) ∧ q.out = .collective

private def tools : Group :=
  ⟨.dvandva,{key := .other "ārā"},
    {key := .other "śastrī"},[]⟩

-- coverage: 2.4.6 | exactKinds | Take a dvandva of inanimate substance kinds as one collective only under the generic intention, before the later restrictions.
-- reading: 2.4.6 | exactKinds | Kāśikā and Nyāsa on the primacy of jāti and the exclusion of qualities and actions. Default before 2.4.12 and the supplementary limits on populations. | Analysed formation with at least two constituents, denotation, kind status and intended reference for each. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.6.htm
theorem exactKinds : RuleExact "2.4.6" (check general) KindOnly := by
  refine ⟨?_,⟨⟨tools,.collective⟩,by decide⟩,⟨⟨tools,.coordinate⟩,by decide⟩⟩
  intro q
  rw [check_iff]
  simp only [general,KindOnly,B028.Policy.readings,Bool.and_eq_true,
    List.all_eq_true,beq_iff_eq,Bool.not_eq_true']
  split
  · rename_i h
    have basic (t) (ht : t ∈ terms q.site) := h.2 t ht
    simp only [List.mem_singleton]
    exact ⟨fun e => ⟨h.1,fun t ht => ⟨(basic t ht).1.1,(basic t ht).2⟩,
      fun ⟨t,ht,hx⟩ => Bool.false_ne_true ((basic t ht).1.2.symm.trans hx),e⟩,
      fun a => a.2.2.2⟩
  · rename_i h
    refine ⟨fun bad => False.elim (List.not_mem_nil bad),?_⟩
    rintro ⟨hk,f,none,_⟩
    exact False.elim (h ⟨hk,fun t ht => ⟨⟨(f t ht).1,
      Bool.eq_false_iff.mpr (fun e => none ⟨t,ht,e⟩)⟩,(f t ht).2⟩⟩)

/-!
For the seven ordinary classes the Nyāsa requires specific designations
belonging to one class. Wild animals, birds and other livestock have
separate classifications here. For the five population classes use
plural denotation or an underlying plural form on each member. Fruits,
armies and small creatures also occur in the population restriction
of the commentary, but 12 does not add them to the seven classes that
receive its option. The remaining three citations are whole pairs.
The restriction for the horse and mare excludes synonyms from the
general livestock path. The cited names have their cited senses.
-/

def pair (g : Group) := (terms g).map Term.key

def fixed (g : Group) : Bool :=
  [[Lexeme.ashva,.vadava],[.purva,.apara],[.adhara,.uttara]].contains (pair g)

def horsePair (g : Group) :=
  let xs := (terms g).map Term.animal
  xs == [.horse,.mare] || xs == [.mare,.horse]

def available (t : Term) : Bool :=
  t.specific && match t.family with
  | .tree | .game | .grass | .grain | .bird => t.population || t.pluralForm
  | .condiment | .livestock => true
  | .other => false

def related (g : Group) :=
  !horsePair g && (terms g).all (fun x => x.family == g.first.family && available x)

def option (g : Group) : List Reading :=
  if g.kind == .dvandva && (fixed g || related g)
  then B028.Policy.optional.readings else []

def Named (g : Group) : Prop :=
  pair g = [.ashva,.vadava] ∨ pair g = [.purva,.apara] ∨ pair g = [.adhara,.uttara]

def Pop (f : Family) := f = .tree ∨ f = .game ∨ f = .grass ∨ f = .grain ∨ f = .bird

def Usable (t : Term) :=
  t.family ≠ .other ∧ t.specific = true ∧
    (Pop t.family → t.population = true ∨ t.pluralForm = true)

def RelatedGroup (g : Group) : Prop :=
  (terms g).map Term.animal ≠ [.horse,.mare] ∧
  (terms g).map Term.animal ≠ [.mare,.horse] ∧
  ∃ f, ∀ x ∈ terms g, x.family = f ∧ Usable x

def Options (q : Query Group Reading) : Prop :=
  q.site.kind = .dvandva ∧ (Named q.site ∨ RelatedGroup q.site) ∧
    (q.out = .collective ∨ q.out = .coordinate)

private theorem usable_iff (t : Term) : available t = true ↔ Usable t := by
  cases h : t.family <;> simp [available,Usable,Pop,h]

private theorem related_iff (g : Group) : related g = true ↔ RelatedGroup g := by
  have neg (x : Bool) : (!x) = true ↔ ¬ x = true := by cases x <;> decide
  simp only [related,RelatedGroup,horsePair,Bool.and_eq_true,neg,
    Bool.or_eq_true,not_or,beq_iff_eq,List.all_eq_true,usable_iff]
  constructor
  · rintro ⟨⟨h,k⟩,a⟩
    exact ⟨h,k,g.first.family,a⟩
  · rintro ⟨h,k,f,all⟩
    have hf := (all g.first (by simp [terms])).1
    exact ⟨⟨h,k⟩,hf.symm ▸ all⟩

private def trees : Group :=
  {kind := .dvandva, first := {key := .other "plakṣa",family := .tree,population := true},
   second := {key := .other "nyagrodha",family := .tree,pluralForm := true}}

-- coverage: 2.4.12 | exactChoices | The two readings for homogeneous groups and the three named pairs, including the population and horse synonym restrictions.
-- reading: 2.4.12 | exactChoices | Kāśikā with bahuprakṛti and Nyāsa on shared class, distinct subtypes and niyama, before independent lists and explicit amounts. | Licensed dvandva or other formation, identity, class, intended subtype and number of every member, animal senses separately from names. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.12.htm
theorem exactChoices : RuleExact "2.4.12" (check option) Options := by
  refine ⟨?_,⟨⟨trees,.coordinate⟩,by decide⟩,⟨⟨tools,.collective⟩,by decide⟩⟩
  intro q
  rw [check_iff]
  have keys (g : Group) : fixed g = true ↔ Named g := by simp [fixed,Named]
  have cond : (q.site.kind == .dvandva && (fixed q.site || related q.site)) = true ↔
      q.site.kind = .dvandva ∧ (Named q.site ∨ RelatedGroup q.site) := by
    rw [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,keys,related_iff]
  simp only [option,Options,B028.Policy.readings]
  split
  · rename_i h
    simp [(cond.mp h).1,(cond.mp h).2]
  · rename_i h
    exact ⟨fun e => False.elim (List.not_mem_nil e),
      fun t => False.elim (h (cond.mpr ⟨t.1,t.2.1⟩))⟩

theorem overlap :
    general trees = [.collective] ∧ option trees = [.collective,.coordinate] ∧
    option {trees with more := [{key := .other "kāśa",family := .grass,population := true}]} = [] ∧
    option {trees with first.population := false} = [] ∧
    general {tools with second.individuals := true} = [] := by decide

/-!
A prātipadika in a dvigu is inspected before the formation's feminine
suffix. Keep the origin in āp distinct from a stem already ending in
short a. A pātrādi designation is a lexical input, independent of the
final sound. It excludes the feminine supplement. For a stem in an, both
outcomes require special loss of n. Bālamanoramā 811 explicitly
restricts the option to gender, explaining pañcatakṣam and pañcatakṣī
with the same deletion. Nyāsa gives ṅīp only as an option *after*
deletion. The feminine suffix itself belongs to 4.1.21.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.21.htm
-/

inductive Tail where
  | shortA | ap | an | other
  deriving DecidableEq

inductive Construction where
  | aggregate | enumerate | counted (sense : CompoundGender.DviguSense)
  | tat | other
  deriving DecidableEq

structure Whole where
  structureOf : Construction
  tail : Tail := .other
  patradi : Bool := false

structure Result where
  gender : Gender
  specialLoss : Bool
  deriving DecidableEq

def neuter : Result := ⟨.neuter,false⟩
def feminine : Result := ⟨.fem,false⟩
def shortenedNeuter : Result := ⟨.neuter,true⟩
def shortened : Result := ⟨.fem,true⟩

def genderChoices (w : Whole) : List Result :=
  match w.structureOf with
  | .aggregate => [neuter]
  | .counted .aggregate =>
    if w.patradi then [⟨.neuter, w.tail == .an⟩] else
      match w.tail with
      | .shortA => [feminine]
      | .ap => [neuter,feminine]
      | .an => [shortenedNeuter,shortened]
      | .other => [neuter]
  | _ => []

def GenderChoices (q : Query Whole Result) :=
  let d := q.site.structureOf = .counted .aggregate
  let c := q.site.structureOf = .aggregate
  let dropN := d ∧ q.site.tail = .an
  (q.out.specialLoss = true ↔ dropN) ∧
    ((q.out.gender = .neuter ∧ (c ∨ (d ∧ (q.site.patradi = true ∨ q.site.tail ≠ .shortA)))) ∨
      (q.out.gender = .fem ∧ d ∧ q.site.patradi = false ∧
       (q.site.tail = .shortA ∨ q.site.tail = .ap ∨ q.site.tail = .an)))

-- coverage: 2.4.17 | exactAggregate | Collective dvandvas are neuter. For collective dvigus, apply the feminine supplements by the history of the last member.
-- reading: 2.4.17 | exactAggregate | Kāśikā and Nyāsa with Bālamanoramā 811. Obligatory short-a and optional āp and an feminine branches with the pātrādi exclusion. Both an outcomes lose n. | Type and intended sense of the compound, prātipadika ending before feminine formation and independent lexical group. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.17.htm
theorem exactAggregate : RuleExact "2.4.17" (check genderChoices) GenderChoices := by
  refine ⟨?_,⟨⟨⟨.aggregate,.other,false⟩,neuter⟩,rfl⟩,
    ⟨⟨⟨.counted .aggregate,.shortA,true⟩,feminine⟩,by decide⟩⟩
  rintro ⟨⟨k,t,p⟩,⟨g,b⟩⟩
  rw [check_iff]
  cases k with
  | counted sense =>
    cases sense <;> cases p <;> cases t <;> simp [genderChoices,GenderChoices,neuter,feminine,shortened,shortenedNeuter] <;> cases g <;> cases b <;> simp
  | _ => cases g <;> cases b <;>
      simp [genderChoices,GenderChoices,neuter]

/-- On the pañcatakṣan analysis the neuter must lose n just as the
feminine does. The old neuter reading without this loss is rejected. -/
theorem bothLoseN :
    let site : Whole := ⟨.counted .aggregate,.an,false⟩
    check genderChoices ⟨site,neuter⟩ = false ∧
    check genderChoices ⟨site,shortenedNeuter⟩ = true ∧
    check genderChoices ⟨site,shortened⟩ = true := by decide

/-- In the aggregate reading, gender is attached to the construction.
Pluralizing the number of such groups in 2.4.1 does not remove this
choice. In particular two collections can require dual agreement. -/
theorem two_groups (xs ys : List Nat) :
    CompoundGender.check CompoundGender.groupActions
      ⟨⟨.dvigu .aggregate,[xs,ys]⟩,.dual⟩ = true ∧
    genderChoices ⟨.counted .aggregate,.an,false⟩ = [shortenedNeuter,shortened] := by
  rw [CompoundGender.exactDvigu.iff_spec]
  exact ⟨⟨rfl,rfl⟩,rfl⟩

/-!
The agreement of the entire compound is the output of 26. The first
member itself is left alone even in a mixed-gender compound. We take
the five exclusions discussed in the Nyāsa and ask for the proposal
before the special gender prescriptions. No restrictions from the
heading at 19 are added to this new mention of tatpuruṣa.
-/

inductive Initial where
  | prapta | apanna | alam | other
  deriving DecidableEq

structure Agreement where
  shape : Construction
  start : Initial
  gati : Bool
  constituents : List Gender
  deriving DecidableEq

def usesLast (a : Agreement) :=
  a.shape == .enumerate ||
    (a.shape == .tat && a.start == .other && !a.gati)

def copyLast (a : Agreement) : List Gender :=
  if usesLast a && 2 ≤ a.constituents.length
  then a.constituents.getLast?.toList else []

def Copies (q : Query Agreement Gender) :=
  (q.site.shape = .enumerate ∨
    (q.site.shape = .tat ∧ q.site.start ≠ .prapta ∧ q.site.start ≠ .apanna ∧
     q.site.start ≠ .alam ∧ q.site.gati = false)) ∧
  ∃ x xs, q.site.constituents = (x :: xs) ++ [q.out]

-- coverage: 2.4.26 | exactFinal | Copy the last constituent's gender to the whole enumerative dvandva or tatpuruṣa, excluding dvigu, prāpta, āpanna, alam and gati formations.
-- reading: 2.4.26 | exactFinal | Kāśikā with Nyāsa's five exclusions and agreement of the whole, prior to more specific gender prescriptions. | Formation class, gati analysis, first member and a list of genders in constituent order. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.26.htm
theorem exactFinal : RuleExact "2.4.26" (check copyLast) Copies := by
  refine ⟨?_,⟨⟨⟨.enumerate,.other,false,[.masc,.fem]⟩,.fem⟩,by decide⟩,
    ⟨⟨⟨.tat,.prapta,false,[.masc,.fem]⟩,.fem⟩,by decide⟩⟩
  intro q
  have gates : usesLast q.site = true ↔ (q.site.shape = .enumerate ∨
      (q.site.shape = .tat ∧ q.site.start ≠ .prapta ∧ q.site.start ≠ .apanna ∧
       q.site.start ≠ .alam ∧ q.site.gati = false)) := by
    cases h : q.site.start <;> simp [usesLast,h]
  rw [check_iff]
  simp only [Copies,← gates,copyLast]
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [h.1,true_and,Option.mem_toList]
    change q.site.constituents.getLast? = some q.out ↔ _
    rw [List.getLast?_eq_some_iff]
    constructor
    · rintro ⟨_ | ⟨x,xs⟩,e⟩
      · have size := h.2
        simp [e] at size
      · exact ⟨x,xs,e⟩
    · rintro ⟨x,xs,hx⟩
      exact ⟨x :: xs,hx⟩
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨fun e => False.elim (List.not_mem_nil e),?_⟩
    rintro ⟨a,x,xs,hs⟩
    exact False.elim (h ⟨a,by simp [hs]⟩)

/-!
Kāśikā and Nyāsa take the three derived final members literally.
Nyāsa's dvirātra and dvyaha are both collective dvigus. Under this
reading the gender of these specific forms overrides the aggregate
default. The Laghu-Siddhāntakaumudī's neuter numeral-rātra is a
distinct account. The separate supplement on anuvāka is outside 29.
A Vedic coordinate ahorātra gets its first member's gender under 28.
-/

inductive Shape where
  | coordinate (n : B029.CoordNumber)
  | tatpurusha | dvigu | collectiveDvandva | other
  deriving DecidableEq

structure Day where
  shape : Shape
  register : B029.Register
  left : B029.Left
  last : B029.Right
  longer : Bool := false

def dayRule (d : Day) : List B029.Gender :=
  let state := match d.shape with
    | .coordinate n => some (B029.Construction.coordinate n)
    | .tatpurusha | .dvigu => some .tatpurusha
    | _ => none
  let first := if d.longer then B029.Left.other else d.left
  match state, d.last with
  | some c, .ratra | some c, .ahna | some c, .aha =>
    if B029.compoundGender d.register c first d.last == .masc then [.masc] else []
  | _,_ => []

def DaySpec (q : Query Day B029.Gender) :=
  let d := q.site
  (d.shape = .tatpurusha ∨ d.shape = .dvigu ∨
    (∃ n, d.shape = .coordinate n ∧
      ¬ (d.register = .vedic ∧ d.left = .ahan ∧ d.last = .ratra ∧ d.longer = false))) ∧
  (d.last = .ratra ∨ d.last = .ahna ∨ d.last = .aha) ∧ q.out = .masc

-- coverage: 2.4.29 | exactDay | Masculine for the three derived day and night finals, including dvirātra, subject to the Vedic ahorātra exception.
-- reading: 2.4.29 | exactDay | Kāśikā with the Nyāsa's numeral examples, taking 2.4.28 as a specific Vedic displacement. | Compound class, two or more members, edge identities after samāsānta, register and number of an enumerative dvandva. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.29.htm
theorem exactDay : RuleExact "2.4.29" (check dayRule) DaySpec := by
  refine ⟨?_,⟨⟨⟨.dvigu,.ordinary,.other,.ratra,false⟩,.masc⟩,by decide⟩,
    ⟨⟨⟨.coordinate .dual,.vedic,.ahan,.ratra,false⟩,.masc⟩,by decide⟩⟩
  rintro ⟨⟨k,r,a,b,l⟩,g⟩
  rw [check_iff]
  cases k with
  | coordinate n =>
    cases b <;> simp [dayRule,DaySpec,B029.compoundGender] <;>
      cases l <;> cases a <;> cases r <;> simp [B029.firstAgreement,B029.finalAgreement]
  | _ => cases b <;> simp [dayRule,DaySpec,B029.compoundGender,B029.finalAgreement]

/-!
The lexical input to 31 is an entry in the gaṇapāṭha or another
lexeme. We classify the entry, not its spelling. In particular all
uses singled out by the Kāśikā have their own constructors. Other
ardharcādi members, such as ardharca and gomaya, use the index of
the entry in the analyst's lexicon. No finite sample stands in for
this class. As with pātrādi above, the caller is responsible for
lexical identification.

In the two agreement uses the output records the gender of the
referent even when it is feminine. Retain this separate route instead
of interpreting agreement as a free choice of two genders.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
-/

inductive WaterWord where | padma | shankha
  deriving DecidableEq

inductive Entry where
  | generalMember (id : Nat)
  | aquatic (w : WaterWord)
  | treasure (w : WaterWord)
  | bhutaSpirit | bhutaVerbal (referent : Gender)
  | saindhavaSalt | saindhavaDerivative (referent : Gender)
  | saraExcellence | saraJust
  | dharmaApurva | dharmaMeans
  | outside (id : Nat)
  deriving DecidableEq

inductive Source where
  | pair | masculine | neuter | agreement (withNoun : Gender) | silent
  deriving DecidableEq

def source : Entry → Source
  | .outside _ => .silent
  | .treasure _ | .saraExcellence | .dharmaApurva => .masculine
  | .saraJust | .dharmaMeans => .neuter
  | .bhutaVerbal g | .saindhavaDerivative g => .agreement g
  | _ => .pair

def choices (e : Entry) : List Gender :=
  match source e with
  | .pair => [.masc,.neuter]
  | .masculine => [.masc]
  | .neuter => [.neuter]
  | .agreement g => [g]
  | .silent => []

def Double (x : Entry) :=
  (∃ i, x = .generalMember i) ∨ (∃ w, x = .aquatic w) ∨
  x = .bhutaSpirit ∨ x = .saindhavaSalt

def Sense (q : Query Entry Gender) :=
  let x := q.site
  (q.out = .masc ∧ (Double x ∨ (∃ w, x = .treasure w) ∨ x = .saraExcellence ∨ x = .dharmaApurva)) ∨
  (q.out = .neuter ∧ (Double x ∨ x = .saraJust ∨ x = .dharmaMeans)) ∨
  x = .bhutaVerbal q.out ∨ x = .saindhavaDerivative q.out

-- coverage: 2.4.31 | exactSenses | Assign the masculine and neuter alternatives, the single-gender readings and the two kinds of referent agreement in ardharcādi.
-- reading: 2.4.31 | exactSenses | Kāśikā, distinguishing every sense restriction listed for padma, śaṅkha, bhūta, saindhava, sāra and dharma. | Lexical entry and gaṇa membership supplied upstream, sense and referent gender when relevant. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.31.htm
theorem exactSenses : RuleExact "2.4.31" (check choices) Sense := by
  refine ⟨?_,⟨⟨.aquatic .shankha,.neuter⟩,by decide⟩,
    ⟨⟨.treasure .shankha,.neuter⟩,by decide⟩⟩
  rintro ⟨e,g⟩
  rw [check_iff]
  cases e <;> simp [Sense,Double,choices,source] <;> exact eq_comm

theorem female_referent :
    choices (.bhutaVerbal .fem) = [.fem] ∧
    choices (.saindhavaDerivative .fem) = [.fem] ∧
    .fem ∉ choices .bhutaSpirit ∧ .fem ∉ choices .saindhavaSalt := by decide

end Panini.Certified.LexicalNumber
