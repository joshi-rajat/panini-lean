import Panini.Whole.GenderJoin
import Panini.Whole.Nominal
import Panini.Certified.Quantity
import Panini.Certified.WordIdentity
import Panini.Certified.CaseOptions

/-!
# From a woman's body-part adjective to the nominative of a bahuvrīhi

GenderJoin stops at two members. In the possessive construction
"one whose wife is ..." the ī of the adjective and the ā of bhāryā
are *different* sites. A protected ī survives inside the compound.
The rightmost strī formative shortens on the newly designated stem.
Merely concatenating the pair never enters the short-a paradigm.

Kāśikā and Nyāsa on the contrast ślakṣṇakeśībhāryaḥ, akeśabhāryaḥ
and the underlying nañ of the latter
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.40.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.54.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.57.htm
The nominatively cited collection anekam, its subordination and
the final member restriction on the shortening of a compound stem
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.24.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.43.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.46.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.48.htm
The lexical bhārya + ṭāp reading and ordinary nominative content
https://jainqq.org/explore/020130/367
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.46.htm
https://learnsanskrit.org/guide/nominals/a-stems/

Scope follows ClassStem's analysed short-a compounds and GenderJoin's
ordinary body-part reading, with feminine intent at the inner stage.
The supplied spouse analysis has the two nominatives in that order,
ordinary internal suP loss, one genitive link to the masculine external
referent and an unaltered contact before bh. The input count is the
cardinality of that external referent. Assume the ordinary direct
masculine endings, no competing stem edit, samāsānta, accent, special
number, name or external sandhi. The second member is the lexical
strī-affix analysis just cited. Its root derivation is outside scope.
Only the nominative tails of the short-a engine are used. Their full
prefix independence is proved below. Rejection concerns this reading.
-/

namespace Panini.Whole.WomanStem

open Certified Integration Batch
open WordIdentity (Segment)

structure Input where
  stem : FeminineAffixes.Stem
  bearer : Nat
  spouse : GenderJoin.Spouse
  sense : Nat
  lexicon : List (Nat × String)
  count : Nat
  demands : List CaseOptions.Content

def request (x : Input) : GenderJoin.Request :=
  ⟨.body x.stem x.bearer,.wife x.spouse,x.sense,x.lexicon⟩

def Inner (x : Input) := GenderJoin.Body x.stem ∧ ClassStem.Scope x.stem

def Entry (x : Input) :=
  Inner x ∧ GenderJoin.Related x.bearer (.wife x.spouse) ∧
    (x.sense,x.stem.word) ∈ x.lexicon

def core (x : Input) := GenderJoin.drop x.stem.word

/-- The Boolean indexes observations in proofs. The caller never
chooses the affix or the puṃvat decision. -/
def Permitted (x : Input) (long : Bool) :=
  long = true → ClassStem.Live x.stem

def original (x : Input) (long : Bool) : GenderJoin.Shape :=
  ⟨core x,if long then .bodyI else .bodyA⟩

def track (x : Input) (long : Bool) : GenderJoin.Trace :=
  (original x long, if long then .preserve else .replace)

def left (x : Input) (long : Bool) :=
  core x ++ (if long then "ī" else "a")

private theorem exclusive {x : Input} (h : Inner x) :
    ¬ ClassStem.Obligatory x.stem ∧ ¬ ClassStem.Flexible x.stem := by
  have k : x.stem.kta = false ∧ x.stem.instrumentFirst = false := by
    rcases h.2.2.2.2.2 with a | b
    · exact False.elim (Bool.noConfusion (a.2.1.symm.trans h.1.1))
    · exact ⟨b.1,b.2.2.2⟩
  have no : ¬ FeminineAffixes.HighKta x.stem :=
    fun u => Bool.noConfusion (k.1.symm.trans u.2.1)
  simp [ClassStem.Obligatory,ClassStem.Flexible,no,k.2,h.1.2.1]

private theorem sources (x : Input) (p : GenderJoin.Shape) :
    GenderJoin.From (request x).source p ↔
      Inner x ∧ ∃ i, Permitted x i ∧ p = original x i := by
  constructor
  · rintro ⟨b,xs,a,e,l,rfl⟩
    have h : Inner x := ⟨b,l.1⟩
    have k : core x = String.mk xs := by
      rw [core,GenderJoin.drop,e,List.dropLast_concat]
    have t := l.2.resolve_left (fun z => (exclusive h).1 z.1)
    refine ⟨h,?_⟩
    rcases t.2 with rfl | ⟨rfl,v⟩ | ⟨rfl,v,_⟩
    · exact ⟨false,by simp [Permitted],by rw [original,k]; rfl⟩
    · exact ⟨true,fun _ => (v.resolve_left (exclusive h).2).1,by rw [original,k]; rfl⟩
    · exact ⟨true,fun _ => v,by rw [original,k]; rfl⟩
  · rintro ⟨h,i,v,rfl⟩
    obtain ⟨xs,e⟩ := h.2.2.1
    have k : core x = String.mk xs := by
      rw [core,GenderJoin.drop,e,List.dropLast_concat]
    refine ⟨h.1,xs,?_⟩
    cases i with
    | false =>
      exact ⟨.tap,e,⟨h.2,.inr ⟨(exclusive h).1,.inl rfl⟩⟩,by rw [original,k]; rfl⟩
    | true =>
      cases d : x.stem.directionFirst with
      | false =>
        exact ⟨.ngis,e,⟨h.2,.inr ⟨(exclusive h).1,.inr (.inl ⟨rfl,.inr ⟨v rfl,d⟩⟩)⟩⟩,
          by rw [original,k]; rfl⟩
      | true =>
        exact ⟨.ngip,e,⟨h.2,.inr ⟨(exclusive h).1,.inr (.inr ⟨rfl,v rfl,d⟩)⟩⟩,
          by rw [original,k]; rfl⟩

/-- Recover the actual feminine with its affix pitch even when the
audible first member has lost the feminine ending. -/
-- connects: Panini.Whole.ClassStem | Panini.Whole.GenderJoin | feminine | The re-analysed first member comes from a realised feminine, with identical stem text before the boundary operation.
theorem feminine {x : Input} {t : GenderJoin.Trace} {y : GenderJoin.Output}
    (h : (t,y) ∈ GenderJoin.run (request x)) :
    ∃ f ∈ ClassStem.grammar.outputs x.stem,
      GenderJoin.decodeBody f = t.1 ∧ f.word = t.1.fem := by
  obtain ⟨_,xs,a,e,l,k⟩ := ((GenderJoin.sound_complete ..).mp h).1
  have app := (ClassStem.appearance_iff xs a _).mpr rfl
  refine ⟨_,(ClassStem.complete ..).mpr ⟨xs,a,e,l,app⟩,(GenderJoin.decode app).trans k.symm,?_⟩
  rw [k]
  cases a <;> rfl

private theorem treatment (x : Input) (i : Bool) (a : GenderJoin.Action) :
    GenderJoin.Treatment (request x).use (original x i).origin a ↔
      a = (track x i).2 := by
  cases i <;> cases a <;>
    simp [request,original,track,GenderJoin.Treatment,GenderJoin.comparative]

private theorem outcome (x : Input) (i : Bool) :
    GenderJoin.member (original x i) (track x i).2 = left x i := by
  cases i <;> rfl

theorem pair_iff (x : Input) (t : GenderJoin.Trace) (y : GenderJoin.Output) :
    (t,y) ∈ GenderJoin.run (request x) ↔
      Entry x ∧ ∃ i, Permitted x i ∧ t = track x i ∧ y = (left x i,"bhāryā") := by
  rcases t with ⟨p,a⟩
  rcases y with ⟨l,r⟩
  rw [GenderJoin.sound_complete]
  constructor
  · rintro ⟨f,d,t,h,k⟩
    obtain ⟨_,i,v,rfl⟩ := (sources x p).mp f
    obtain rfl := (treatment x i a).mp t
    exact ⟨d,i,v,rfl,Prod.ext (h.trans (outcome x i)) k⟩
  · rintro ⟨d,i,v,eq,eq'⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq'
    exact ⟨(sources ..).mpr ⟨d.1,i,v,rfl⟩,d,(treatment ..).mpr rfl,(outcome x i).symm,rfl⟩

/-! The last member is subordinate by the nominative citation of
the group. Keep the actual occurrence IDs of the selected pair. -/

def expression (x : Input) (p : GenderJoin.Shape) : Quantity.Expression :=
  ⟨⟨[],[]⟩,x.spouse.target,.group
    (if GenderJoin.connect x.bearer p (.wife x.spouse) then some .bahuvrihi else none)⟩

def cite (x : Input) (p : GenderJoin.Shape) : Quantity.MemberUse :=
  ⟨if Quantity.extended (expression x p) then .compound else .other,
   [(.nom,(GenderJoin.group x.bearer p x.spouse).ids)],x.spouse.rightId,[],.other⟩

def bhary : List Segment := [⟨.bh,1⟩,⟨.a,4⟩,⟨.r,1⟩,⟨.y,1⟩]

def site (x : Input) (p : GenderJoin.Shape) (flank : List Segment) : WordIdentity.Stem :=
  {stage := if Quantity.extended (expression x p) then .stem else .other,
   gender := .masc, front := flank ++ bhary, last := ⟨.a,4⟩,
   subordinate := Quantity.nominated (cite x p),
   feminine := some ⟨"ṭāp",bhary ++ [⟨.a,2⟩],true⟩}

def shorten (x : Input) (p : GenderJoin.Shape) (flank : List Segment) :=
  WordIdentity.shortenWhen WordIdentity.minor
    ⟨site x p flank,.short ((flank ++ bhary) ++ [⟨.a,2⟩])⟩

/-- The empty flank in the executable window suffices. Even a full
transcription of the left member would be preserved segment for segment. -/
-- connects: Panini.Certified.Quantity | Panini.Certified.WordIdentity | shorten_iff | Nominative citation of the joined group makes its final feminine member eligible for shortening, leaving the complete first member intact.
theorem shorten_iff (x : Input) (p : GenderJoin.Shape) (flank : List Segment) :
    shorten x p flank = true ↔ GenderJoin.Related x.bearer (.wife x.spouse) := by
  have st : Quantity.extended (expression x p) = true ↔
      GenderJoin.Related x.bearer (.wife x.spouse) := by
    rw [Quantity.exactExtendedStem.iff_spec]
    by_cases h : GenderJoin.Related x.bearer (.wife x.spouse) <;>
      simp [Quantity.stem,expression,GenderJoin.connect_iff,h]
  have sub : Quantity.nominated (cite x p) = true ↔
      GenderJoin.Related x.bearer (.wife x.spouse) := by
    rw [Quantity.exactCitation.iff_spec]
    simp [Quantity.cited,cite,st,CompoundLimits.Group.ids,GenderJoin.group]
  have edit : WordIdentity.Shortened
      ⟨site x p flank,.short ((flank ++ bhary) ++ [⟨.a,2⟩])⟩ :=
    ⟨.a,.inl ⟨by simp [site],rfl⟩,rfl⟩
  rw [shorten,WordIdentity.exactMinor.iff_spec,WordIdentity.minorSpec]
  exact ⟨fun h => sub.mp h.2.1,fun h =>
    ⟨by simp [site,st,h],sub.mpr h,.inr ⟨_,rfl⟩,edit⟩⟩

/-- Feeding the unedited pair to the short-a engine is impossible,
irrespective of which feminine was produced or how many are counted. -/
theorem unedited_stuck (l : String) (k : Nat) :
    (Nominal.grammar false).outputs ⟨l ++ "bhāryā",.masc,.nom,k⟩ = [] := by
  have bad : Retroflex.base? (l ++ "bhāryā") = none := by
    simp [Retroflex.base?,String.data_append,show "bhāryā".data = ['b','h','ā','r','y','ā'] from rfl]
  rw [Nominal.agreement]
  simp [Grammar.Paradigm.derive?,bad]

def Plain (x : Input) :=
  ∀ d ∈ x.demands, d = .stem ∨ d = .gender ∨ d = .measure ∨ d = .number

def Extra (x : Input) :=
  (x.bearer,x.spouse.target,B023.Vibhakti.gen) ∈ x.spouse.links ∧
  (∀ c ∈ (core x).data, c ∈ Retroflex.alphabet) ∧ Plain x ∧ 0 < x.count

def Domain (x : Input) := Entry x ∧ Extra x

def nominative (x : Input) (n : B063.Count) :=
  CaseOptions.plain ⟨x.demands,n,.nom,Nominal.notationOf (Nominal.recorded .nom n)⟩

def checkExtra (x : Input) :=
  x.spouse.links.contains (x.bearer,x.spouse.target,.gen) &&
    Retroflex.supported (core x) && (NumberCase.number? x.count).any (nominative x)

theorem extra_iff (x : Input) : checkExtra x = true ↔ Extra x := by
  have ok (n : B063.Count) : nominative x n = true ↔ Plain x := by
    simp [nominative,(Nominal.recitations .nom n).2.1,CaseOptions.exactPlain.iff_spec,
      CaseOptions.plainSpec,CaseAssignment.Reads,B063.readSupIff,Plain]
  have count : (NumberCase.number? x.count).any (nominative x) = true ↔ Plain x ∧ 0 < x.count := by
    cases h : NumberCase.number? x.count with
    | none => simp [(NumberCase.count_iff _).1.mp h]
    | some n =>
      have pos : 0 < x.count := Nat.pos_of_ne_zero fun z => by
        rw [((NumberCase.count_iff _).1.mpr z)] at h
        contradiction
      simpa [pos] using ok n
  simp only [checkExtra,Bool.and_eq_true,count,List.contains_iff_mem,
    Retroflex.supported,List.all_eq_true,Retroflex.iast,Extra,and_assoc]

/-- Keep the observed left text. Only the final character of the
actual right text changes after the shortening check. -/
def inflect (x : Input) (y : GenderJoin.Output) : Nominal.Request :=
  ⟨(y.1 ++ GenderJoin.drop y.2) ++ "a",.masc,.nom,x.count⟩

def emit (x : Input) (ty : GenderJoin.Trace × GenderJoin.Output) :
    Option (GenderJoin.Trace × Nominal.Request) :=
  if ty.2.2 = "bhāryā" ∧ shorten x ty.1.1 [] = true then
    some (ty.1,inflect x ty.2)
  else none

def produce (x : Input) : List (GenderJoin.Trace × Nominal.Request) :=
  if checkExtra x then (GenderJoin.run (request x)).filterMap (emit x) else []

def base (x : Input) (i : Bool) := left x i ++ "bhāry"

def stemFor (x : Input) (i : Bool) : Nominal.Request :=
  ⟨base x i ++ "a",.masc,.nom,x.count⟩

def Formed (x : Input) (t : GenderJoin.Trace) (m : Nominal.Request) :=
  Domain x ∧ ∃ i, Permitted x i ∧ t = track x i ∧ m = stemFor x i

-- connects: Panini.Whole.GenderJoin | Panini.Certified.WordIdentity | formed_iff | Every permitted inner feminine reaches an external short-a stem with exactly the licensed first-member edit.
theorem formed_iff (x : Input) (t : GenderJoin.Trace) (m : Nominal.Request) :
    (t,m) ∈ produce x ↔ Formed x t m := by
  by_cases e : Extra x
  · rw [produce,if_pos ((extra_iff _).mpr e),List.mem_filterMap]
    constructor
    · rintro ⟨⟨u,y⟩,h,k⟩
      obtain ⟨d,i,v,rfl,rfl⟩ := (pair_iff ..).mp h
      have z : shorten x (track x i).1 [] = true := (shorten_iff ..).mpr d.2.1
      have eq : (track x i,stemFor x i) = (t,m) := by
        apply Option.some.inj
        rw [← k,emit,if_pos ⟨rfl,z⟩]
        rfl
      cases eq
      exact ⟨⟨d,e⟩,i,v,rfl,rfl⟩
    · rintro ⟨d,i,v,rfl,rfl⟩
      refine ⟨(track x i,left x i,"bhāryā"),(pair_iff ..).mpr ⟨d.1,i,v,rfl,rfl⟩,?_⟩
      rw [emit,if_pos ⟨rfl,(shorten_iff ..).mpr d.1.2.1⟩]
      rfl
  · simp [produce,extra_iff,e,Formed,Domain]

def formation : Pass Input GenderJoin.Trace Nominal.Request where
  accepts := Domain
  allows := Formed
  run := produce
  checked := formed_iff
  progress x := by
    constructor
    · exact fun h => ⟨_,_,h,false,by simp [Permitted],rfl,rfl⟩
    · exact fun ⟨_,_,h,_⟩ => h

theorem spelling {x : Input} (d : Domain x) (i : Bool) :
    Nominal.BaseOf (stemFor x i).stem (base x i) := by
  have ending : ∀ c ∈ "bhāry".data, c ∈ Retroflex.alphabet := by
    have h : Retroflex.supported "bhāry" = true := by decide
    simpa [Retroflex.supported,Retroflex.iast] using h
  have vowel : ∀ c ∈ (if i then "ī" else "a").data, c ∈ Retroflex.alphabet := by
    have h : Retroflex.supported (if i then "ī" else "a") = true := by cases i <;> decide
    simpa [Retroflex.supported,Retroflex.iast] using h
  refine ⟨rfl,?_,?_⟩
  · simp [base,String.data_append,show "bhāry".data ≠ [] by decide]
  · simp only [base,left,String.data_append,List.forall_mem_append]
    exact ⟨⟨d.2.2.1,vowel⟩,ending⟩

theorem feeds : formation.Feeds (Nominal.grammar false) := by
  rintro x t m ⟨d,i,_,_,rfl⟩
  exact ⟨⟨_,spelling d i⟩,d.2.2.2.2⟩

abbrev History := GenderJoin.Trace × Nominal.Request × Nominal.History

def grammar : Pass Input History String := formation.chain (Nominal.grammar false) feeds

def Evidence (x : Input) (h : History) (w : String) :=
  Formed x h.1 h.2.1 ∧ Nominal.Licenses h.2.1 h.2.2 w

-- connects: Panini.Whole.GenderJoin | Panini.Whole.Nominal | sound_complete | Retain the initial feminine and its treatment, the shortened outer stem, and the actual number-dependent affix history up to pause.
theorem sound_complete (x : Input) (h : History) (w : String) :
    (h,w) ∈ grammar.run x ↔ Evidence x h w := grammar.checked x h w

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem continues {x : Input} (e : Extra x) {t : GenderJoin.Trace} {y : GenderJoin.Output}
    (h : (t,y) ∈ GenderJoin.run (request x)) :
    ∃ u w, ((t,inflect x y,u),w) ∈ grammar.run x := by
  obtain ⟨d,i,v,rfl,rfl⟩ := (pair_iff ..).mp h
  exact formation.continues _ feeds ((formed_iff ..).mpr ⟨⟨d,e⟩,i,v,rfl,rfl⟩)

def ending : B063.Count → String
  | .sg => "aḥ"
  | .du => "au"
  | .pl => "āḥ"

/-- The new nominal needs only three direct cells. None can introduce
an internal nasal, hence the proof works across an arbitrary flank. -/
theorem tails (b : String) (n : B063.Count) :
    Grammar.Paradigm.forms b .masc .nom n = [b ++ ending n] := by
  rw [Grammar.Paradigm.forms]
  cases (Retroflex.nasalAfter b == 'R') <;> cases n <;> rfl

theorem realized {x : Input} (d : Domain x) (i : Bool) {n : B063.Count}
    (hn : Nominal.Numbered x.count n) :
    (Nominal.grammar false).outputs (stemFor x i) = [base x i ++ ending n] := by
  rw [Nominal.agreement]
  have q := (Nominal.parse_iff _ _).mpr (spelling d i)
  have r : NumberCase.number? (stemFor x i).count = some n := (Nominal.column ..).mpr hn
  simp only [Grammar.Paradigm.derive?,q,r,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def,Option.getD_some]
  exact tails _ _

private theorem counted {x : Input} (d : Domain x) : ∃ n, Nominal.Numbered x.count n := by
  cases h : NumberCase.number? x.count with
  | none => exact False.elim ((Nat.ne_of_gt d.2.2.2.2) ((NumberCase.count_iff _).1.mp h))
  | some n => exact ⟨n,(Nominal.column ..).mp h⟩

/-- Spelling test on original evidence alone. The two words differ
at the inner boundary exactly when the optional body-part grant is live. -/
def Reading (x : Input) (w : String) :=
  Domain x ∧ ∃ i n, Permitted x i ∧ Nominal.Numbered x.count n ∧
    w = base x i ++ ending n

-- connects: Panini.Whole.ClassStem | Panini.Whole.Nominal | words | The surviving optional ī and the cardinality of the external owner characterize every final nominative spelling.
theorem words (x : Input) (w : String) : w ∈ grammar.outputs x ↔ Reading x w := by
  rw [grammar,Pass.outputs_chain,List.mem_flatMap]
  constructor
  · rintro ⟨m,h,k⟩
    obtain ⟨_,d,i,v,_,rfl⟩ := (formation.realizes ..).mp h
    obtain ⟨n,r⟩ := counted d
    rw [realized d i r,List.mem_singleton] at k
    exact ⟨d,i,n,v,r,k⟩
  · rintro ⟨d,i,n,v,r,rfl⟩
    refine ⟨stemFor x i,(formation.realizes ..).mpr ⟨track x i,d,i,v,rfl,rfl⟩,?_⟩
    rw [realized d i r]
    exact List.mem_singleton.mpr rfl

theorem long_iff (x : Input) (n : B063.Count) (hn : Nominal.Numbered x.count n) :
    base x true ++ ending n ∈ grammar.outputs x ↔ Domain x ∧ ClassStem.Live x.stem := by
  rw [words]
  constructor
  · rintro ⟨d,i,m,v,h,e⟩
    have eq : n = m := Option.some.inj
      (((Nominal.column ..).mpr hn).symm.trans ((Nominal.column ..).mpr h))
    subst m
    cases i with
    | true => exact ⟨d,v rfl⟩
    | false =>
      have k := congrArg String.data e
      simp only [base,left,if_true,Bool.false_eq_true,if_false,String.data_append,
        List.append_cancel_right_eq,List.append_cancel_left_eq] at k
      exact False.elim ((by decide : "ī".data ≠ "a".data) k)
  · exact fun ⟨d,v⟩ => ⟨d,true,n,fun _ => v,hn,rfl⟩

/-- There is no further branching. Finite lexical scans, the bounded
GenderJoin list, a filter and a fixed chain of three nominal stages
terminate without any restart or fuel limit. -/
theorem bounded (x : Input) : (grammar.run x).length ≤ 2 := by
  let step := fun (tm : GenderJoin.Trace × Nominal.Request) =>
    ((Nominal.grammar false).run tm.2).map fun uw => ((tm.1,tm.2,uw.1),uw.2)
  change ((produce x).flatMap step).length ≤ 2
  have each : ∀ tm ∈ produce x, (step tm).length = 1 := by
    rintro ⟨t,m⟩ h
    obtain ⟨d,i,_,_,rfl⟩ := (formed_iff ..).mp h
    obtain ⟨n,r⟩ := counted d
    simp only [step,List.length_map,Nominal.multiplicity false _ _ n (spelling d i) r]
    simp [stemFor]
  have eq : ((produce x).flatMap step).length = (produce x).length := by
    generalize produce x = xs at each ⊢
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.flatMap_cons,List.length_append,each a (by simp),
        ih (fun z h => each z (List.mem_cons_of_mem _ h))]
      simp [Nat.add_comm]
  rw [eq,produce]
  split
  · exact Nat.le_trans (List.length_filterMap_le _ _) (GenderJoin.bounded _)
  · decide

namespace Examples

def smooth : Input :=
  {stem := {word := "ślakṣṇakeśa",first := "ślakṣṇa",last := "keśa",
            bahuvrihi := true,lastPart := true,dependentLast := true,lastVowels := 2},
   bearer := 5,spouse := {wife := 5,target := 8,links := [(5,8,.gen)]},
   sense := 1,lexicon := [(1,"ślakṣṇakeśa"),(2,"akeśa")],
   count := 1,demands := [.stem,.gender,.number]}

def bare : Input :=
  {smooth with stem := {smooth.stem with word := "akeśa",first := "nañ"},sense := 2}

/-- The cited forms occur among the outputs. The second smooth-hair
spelling and the nonsingular examples exercise the general rules. -/
theorem attested :
    grammar.outputs smooth = ["ślakṣṇakeśībhāryaḥ","ślakṣṇakeśabhāryaḥ"] ∧
    grammar.outputs bare = ["akeśabhāryaḥ"] ∧
    grammar.outputs {bare with count := 2} = ["akeśabhāryau"] ∧
    grammar.outputs {smooth with count := 4} =
      ["ślakṣṇakeśībhāryāḥ","ślakṣṇakeśabhāryāḥ"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    "akeśībhāryaḥ" ∉ grammar.outputs bare ∧
    "ślakṣṇakeśābhāryaḥ" ∉ grammar.outputs smooth ∧
    grammar.outputs {smooth with spouse := {smooth.spouse with links := [(5,8,.acc)]}} = [] ∧
    grammar.outputs {smooth with stem := {smooth.stem with dependentLast := false}} = [] ∧
    grammar.outputs {bare with demands := [.address]} = [] ∧
    grammar.outputs {bare with count := 0} = [] ∧
    grammar.outputs {bare with sense := 1} = [] := by
  refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · rw [attested.2.1]
    decide
  · rw [attested.1]
    decide

end Examples
end Panini.Whole.WomanStem
