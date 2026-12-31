import Panini.Whole.Source
import Panini.Whole.Retention
import Panini.Whole.Resolution
import Panini.Certified.AttestedLimits
import Panini.Certified.CaseCompounds
import Panini.Certified.CaseRetention
import Panini.Certified.Quantity

/-!
# Which ablative survives a departure compound?

An interpreted loss of contact supplies the source of an action. Require
an outstanding role at that occurrence and an actual numbered ablative.
Try both 2.1.38 and 2.1.39 on this pair. Overlap gives one tatpuruṣa,
with 6.3.2 blocking internal luk. With dual or plural stoka-group inputs
the Kāśikā admits only the two words, even though a local formation test
succeeds. A failed aluk test here must never produce a bare compound.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.28.htm
* https://sanskritvidya.com/panini/2/1/38
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.37.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.2.htm

For 38 follow Vasu's gradual reading as in AttestedLimits. The Nyāsa
uses a restricted inventory of ablative bases instead. For 39 and the
number restriction follow the Kāśikā, including meanings for the first
three and the literal lexeme kṛcchra. The lexical analysis, affix history,
event contour, dependency and semantic unit ids are supplied. Both keys
are ordinary positive short-a stems, the head masculine nominative
singular. The track describes separation relevant to this head. No
proper name, role competition, exceptional morphology, other aluk grant
or alternative compounding basis. A free pair is the descriptive option
of a licensed formation at this event. Rejection here says nothing about
free syntax in general. The two output pieces are before junction sandhi,
pause, accent and any new outer inflection of the compound.
-/

namespace Panini.Whole.SourceJoin
open Batch Certified
open B063 (Count sup)
open Nominal (Affixed BaseOf Numbered)

inductive Sense where
  | small | near | far | other
  deriving DecidableEq

structure Input where
  focus : Designations.Focus
  tracks : List Designations.Track
  marks : List CaseAssignment.Expression := []
  stem : String
  gender : Grammar.Paradigm.Gender
  count : Nat
  sense : Sense
  head : String
  history : List CaseCompounds.Affix
  contour : AttestedLimits.Change
  sourceUnit : Nat
  headUnit : Nat

def slot (x : Input) : CaseAssignment.Argument :=
  ⟨⟨x.focus.action,x.focus.participant,.source⟩,x.marks⟩

def Separated (x : Input) :=
  (x.focus.participant, Designations.Head.action x.focus.action) ∈ x.focus.links ∧
  (∃ t ∈ x.tracks, t.action = x.focus.action ∧ x.focus.participant ≠ t.mover ∧
    x.focus.participant ∈ t.before ∧ x.focus.participant ∉ t.afterStage) ∧
  CaseAssignment.Unexpressed (slot x)

def assign (x : Input) (a : Affixed) :=
  Source.test ⟨x.focus,.breakContact x.tracks⟩ &&
  CaseAssignment.assign [.source] .abl ⟨slot x,a.num,a.cas,a.suffix⟩

-- connects: Panini.Whole.Source | Panini.Certified.CaseAssignment | assign_iff | The detached participant must still need expression at this event, and the actual attachment must read as its numbered ablative.
theorem assign_iff (x : Input) (a : Affixed) :
    assign x a = true ↔ Separated x ∧ a.cas = .abl ∧ (.abl,a.num) ∈ B063.readSup a.suffix := by
  simp [assign, Source.supports, Source.Supports, Source.InScope,
    CaseAssignment.exactSource.iff_spec, CaseAssignment.sourceSpec, CaseAssignment.Reads,
    slot, Separated, and_assoc]

def Special (x : Input) := x.sense ≠ .other ∨ x.stem = "kṛcchra"

def Gradual (x : Input) :=
  x.contour = .bySmallDegrees ∧ (x.head = "apeta" ∨ x.head = "apoḍha" ∨
    x.head = "mukta" ∨ x.head = "patita" ∨ x.head = "apatrasta")

def Matches (x : Input) :=
  x.sourceUnit = x.headUnit ∧
    (Gradual x ∨ ((∃ pre, x.history = pre ++ [.kta]) ∧ Special x))

def pair (x : Input) (n : Count) : CompoundScope.Pair :=
  ⟨⟨⟨0,x.stem,.sup (Nominal.cellIndex .abl n)⟩,x.sourceUnit,x.focus.participant,0,false⟩,
   ⟨⟨1,x.head,.sup (Nominal.cellIndex .nom .sg)⟩,x.headUnit,x.focus.action,1,false⟩⟩

def departure (x : Input) (n : Count) (join : Bool) :=
  let p := pair x n
  let o := if join then CompoundScope.Outcome.compound .tatpurusa p.members
    else .independent p.members
  AttestedLimits.departure ⟨⟨p,.description,o⟩,x.contour⟩

theorem departure_iff (x : Input) (n : Count) (join : Bool) :
    departure x n join = true ↔ x.sourceUnit = x.headUnit ∧ Gradual x := by
  have row : CompoundScope.HasCase (pair x n).x 4 := by
    refine ⟨Nominal.cellIndex .abl n,rfl,?_⟩
    cases n <;> decide
  have related : CompoundScope.Related (pair x n) ↔ x.sourceUnit = x.headUnit := by
    simp [CompoundScope.Related,CompoundScope.Subanta,pair,eq_comm]
  cases join <;>
    simp [departure,AttestedLimits.exactDeparture.iff_spec,AttestedLimits.departureSpec,
      AttestedLimits.Construction,row,related,CompoundScope.Pair.members,Gradual,
      show (pair x n).y.word.stem = x.head from rfl,and_assoc,and_comm,and_left_comm]

def senses : Sense → List CaseCompounds.Sense
  | .small => [.small] | .near => [.near] | .far => [.distant] | .other => []

def query (x : Input) (join : Bool) : CaseCompounds.Query :=
  { left := {key := x.stem,unitId := x.sourceUnit,vibhakti := .abl,
             object := x.focus.participant,ground := 0,senses := senses x.sense}
    right := {key := x.head,unitId := x.headUnit,vibhakti := .nom,
              object := x.focus.action,ground := 1,affixes := x.history}
    result := if join then .tatpurusa .left .right else .separate }

def withKta (x : Input) (join : Bool) :=
  CaseCompounds.run .ablative CaseCompounds.fromSource (query x join)

theorem kta_iff (x : Input) (join : Bool) :
    withKta x join = true ↔ x.sourceUnit = x.headUnit ∧
      (∃ pre, x.history = pre ++ [.kta]) ∧ Special x := by
  let q := query x join
  have grounds : CaseCompounds.Source q.context q.left q.right ↔
      (∃ pre, x.history = pre ++ [.kta]) ∧ Special x := by
    cases h : x.sense <;>
      simp [q,query,CaseCompounds.Source,CaseCompounds.KtaFinal,CaseCompounds.Named,
        Special,h,senses]
  rw [withKta,CaseCompounds.exactSource.iff_spec]
  constructor
  · rintro ⟨i,j,ne,u,c,p,_⟩
    cases i <;> cases j <;>
      simp [CaseCompounds.Query.get,CaseCompounds.InFrame,query] at ne c
    exact ⟨u,grounds.mp p⟩
  · rintro ⟨u,k⟩
    refine ⟨.left,.right,by decide,u,rfl,grounds.mpr k,?_⟩
    cases join <;> simp [query]

def form (x : Input) (n : Count) (join : Bool) :=
  departure x n join || withKta x join

-- connects: Panini.Certified.AttestedLimits | Panini.Certified.CaseCompounds | form_iff | Both origins of the descriptive option on this pair yield a single decision per proposed grouping even when they overlap.
theorem form_iff (x : Input) (n : Count) (join : Bool) :
    form x n join = true ↔ Matches x := by
  rw [form,Bool.or_eq_true,departure_iff,kta_iff,Matches,and_or_left]

def request (x : Input) : Nominal.Request := ⟨x.stem,x.gender,.abl,x.count⟩

def left (x : Input) (b : String) (n : Count) := Nominal.attachAt (request x) b n

def right (x : Input) (c : String) :=
  Nominal.attachAt ⟨x.head,.masc,.nom,1⟩ c .sg

def Ready (x : Input) (b c : String) (n : Count) :=
  Separated x ∧ Matches x ∧ BaseOf x.stem b ∧ BaseOf x.head c ∧ Numbered x.count n

def prepare (x : Input) : Option (Affixed × Affixed) :=
  (Nominal.produce (request x)).bind fun p =>
    (Integration.Retroflex.base? x.head).bind fun c =>
      if assign x p.2 && form x p.2.num true then some (p.2,right x c) else none

theorem grounds_iff (x : Input) (b : String) (n : Count) :
    (assign x (left x b n) && form x (left x b n).num true) = true ↔
      Separated x ∧ Matches x := by
  simp [assign_iff,form_iff,left,Nominal.attachAt,request,B063.readSupIff]

-- connects: Panini.Whole.Attachment | Panini.Certified.AttestedLimits | prepare_iff | The actual column of the source provides the case index of the dependent in the departure proposal, with a kta alternative on the same pair.
theorem prepare_iff (x : Input) (a d : Affixed) :
    prepare x = some (a,d) ↔
      ∃ b c n, Ready x b c n ∧ a = left x b n ∧ d = right x c := by
  simp only [prepare,Nominal.selected,Option.bind_eq_some,Option.map_eq_some']
  constructor
  · rintro ⟨p,⟨b,hb,n,hn,rfl⟩,c,hc,e⟩
    change (if assign x (left x b n) && form x (left x b n).num true then
      some (left x b n,right x c) else none) = some (a,d) at e
    split at e
    · rename_i u
      obtain ⟨s,m⟩ := (grounds_iff ..).mp u
      cases e
      exact ⟨b,c,n,⟨s,m,(Nominal.parse_iff ..).mp hb,(Nominal.parse_iff ..).mp hc,
        (Nominal.column ..).mp hn⟩,rfl,rfl⟩
    · contradiction
  · rintro ⟨b,c,n,⟨s,m,hb,hc,hn⟩,rfl,rfl⟩
    refine ⟨_,⟨b,(Nominal.parse_iff ..).mpr hb,n,(Nominal.column ..).mpr hn,rfl⟩,
      c,(Nominal.parse_iff ..).mpr hc,?_⟩
    exact if_pos ((grounds_iff ..).mpr ⟨s,m⟩)

def shape (join : Bool) : Quantity.Expression :=
  ⟨⟨[],[]⟩,0,.group (if join then some .tatpurusa else none)⟩

def drop (join : Bool) (row : RootChanges.GrCase) (n : Count) :=
  RootChanges.internalLuk ⟨.sup row (Retention.number n),
    if Quantity.extended (shape join) then .pratipadika else .external,.luk⟩

-- connects: Panini.Certified.Quantity | Panini.Certified.RootChanges | drop_iff | Internal luk reaches both sup slots only on the new tatpuruṣa stem, before the 6.3.2 exception.
theorem drop_iff (join : Bool) (row : RootChanges.GrCase) (n : Count) :
    drop join row n = true ↔ join = true := by
  rw [drop,RootChanges.exactInternal.iff_spec]
  cases join <;>
    simp [RootChanges.internalSpec,Quantity.exactExtendedStem.iff_spec,Quantity.stem,shape]

def member (x : Input) : CaseRetention.Member :=
  {key := x.stem, sense := match x.sense with
    | .small => .little | .near => .near | .far => .far | .other => .other}

def site (x : Input) (a : Affixed) : CaseRetention.Query :=
  ⟨{left := member x,right := {key := x.head}},a.cas,a.num,some a.suffix⟩

def protect (x : Input) (a : Affixed) :=
  Retention.heading 2 && CaseRetention.source (site x a)

theorem special_iff (x : Input) : CaseRetention.stoka (member x) = true ↔ Special x := by
  cases h : x.sense <;> simp [CaseRetention.stoka,member,h,Special]

-- connects: Panini.Whole.Retention | Panini.Certified.CaseRetention | protect_iff | The singular exception tests the very ablative citation that entered the compound.
theorem protect_iff (x : Input) (b : String) (n : Count) :
    protect x (left x b n) = true ↔ n = .sg ∧ Special x := by
  have st : CaseRetention.Stoka (member x) ↔ Special x := by
    cases h : x.sense <;> simp [CaseRetention.Stoka,member,h,Special]
  simp [protect,Retention.scope,CaseRetention.exactSource.iff_spec,
    CaseRetention.Source,CaseRetention.At,CaseRetention.Internal,CaseRetention.Retained,
    site,left,Nominal.attachAt,request,B063.readSupIff,st]

structure Trace where
  number : Count
  dependent : Option String
  principal : Option String
  deriving DecidableEq, Repr

abbrev Pieces := String × String
abbrev Result := Trace × Pieces

def spell (key : String) (a : Affixed) (delete : Bool) : List (Option String × String) :=
  if delete then [(none,key)] else
    (Nominal.compute false a).map fun (_,t) => (some a.suffix,t.base ++ t.text)

def render (x : Input) (a d : Affixed) (join keep : Bool) : List Result :=
  (spell x.stem a (drop join .fifth a.num && !keep)).flatMap fun (u,l) =>
    (spell x.head d (drop join .first d.num)).map fun (v,r) =>
      (⟨a.num,u,v⟩,l,r)

/-- Only an internal junction can invoke aluk. If the construction
requires a retained slot, do not substitute a bare form on failure. -/
def finish (x : Input) (a d : Affixed) : List Result :=
  (if form x a.num false then render x a d false false else []) ++
  (if protect x a then render x a d true true
   else if CaseRetention.stoka (member x) then [] else render x a d true false)

def run (x : Input) : List Result :=
  match prepare x with
  | some (a,d) => finish x a d
  | none => []

def tail : Count → String
  | .sg => "āt" | .du => "ābhyām" | .pl => "ebhyas"

theorem underlying (x : Input) (n : Count) :
    Nominal.underlying x.gender .abl n = tail n := by cases n <;> rfl

theorem drop_eq (join : Bool) (row : RootChanges.GrCase) (n : Count) :
    drop join row n = join := Bool.eq_iff_iff.mpr (drop_iff ..)

theorem free_eq (x : Input) (b c : String) (n : Count) :
    render x (left x b n) (right x c) false false =
      [(⟨n,some (sup .abl n),some "su"⟩,b ++ tail n,c ++ "as")] := by
  simp [render,spell,drop_eq,Nominal.computed,left,right,Nominal.attachAt,request,underlying]
  exact ⟨rfl,rfl⟩

theorem kept_eq (x : Input) (b c : String) :
    render x (left x b .sg) (right x c) true true =
      [(⟨.sg,some "ṅasi",none⟩,b ++ "āt",x.head)] := by
  simp [render,spell,drop_eq,Nominal.computed,left,right,Nominal.attachAt,request,underlying]
  exact ⟨rfl,rfl⟩

theorem bare_eq (x : Input) (b c : String) (n : Count) :
    render x (left x b n) (right x c) true false =
      [(⟨n,none,none⟩,x.stem,x.head)] := by
  simp [render,spell,drop_eq,left,Nominal.attachAt,request]

instance (x : Input) : Decidable (Special x) := by unfold Special; infer_instance

-- connects: Panini.Certified.CaseRetention | Panini.Whole.Resolution | finish_eq | The 6.3.2 exception sends the internal singular to ordinary nominal resolution, while a nonsingular stoka member can continue only outside the compound.
theorem finish_eq {x : Input} {b c : String} {n : Count} (r : Ready x b c n) :
    finish x (left x b n) (right x c) =
      [(⟨n,some (sup .abl n),some "su"⟩,b ++ tail n,c ++ "as")] ++
      (if Special x then
        if n = .sg then [(⟨.sg,some "ṅasi",none⟩,b ++ "āt",x.head)] else []
       else [(⟨n,none,none⟩,x.stem,x.head)]) := by
  have f := (form_iff x (left x b n).num false).mpr r.2.1
  simp only [finish,f,if_true,free_eq,protect_iff,special_iff,bare_eq]
  by_cases g : Special x <;> cases n <;> simp [g,kept_eq]

/-- The evidence states the three admissible layouts independently of any
producer. The visible internal singular must be the same citation as
the one from which the initial ablative reading was reconstructed. -/
def Layout (x : Input) (b c : String) (n : Count) (z : String) (t : Trace) (w : Pieces) :=
  (t = ⟨n,some z,some "su"⟩ ∧ w = (b ++ tail n,c ++ "as")) ∨
  (Special x ∧ n = .sg ∧ t = ⟨n,some z,none⟩ ∧ w = (b ++ "āt",x.head)) ∨
  (¬Special x ∧ t = ⟨n,none,none⟩ ∧ w = (x.stem,x.head))

def Reading (x : Input) (t : Trace) (w : Pieces) :=
  ∃ b c n z, Ready x b c n ∧ (.abl,n) ∈ B063.readSup z ∧ Layout x b c n z t w

theorem finish_iff {x : Input} {b c : String} {n : Count} (r : Ready x b c n)
    (t : Trace) (w : Pieces) :
    (t,w) ∈ finish x (left x b n) (right x c) ↔ Layout x b c n (sup .abl n) t w := by
  rw [finish_eq r]
  by_cases g : Special x <;> cases n <;> simp [Layout,g,sup]

-- connects: Panini.Certified.CaseCompounds | Panini.Certified.CaseRetention | run_iff | Recover the departure evidence, numbered source, lexical formation grounds, surviving slots and both spellings in both directions.
theorem run_iff (x : Input) (t : Trace) (w : Pieces) :
    (t,w) ∈ run x ↔ Reading x t w := by
  constructor
  · unfold run
    cases h : prepare x with
    | none => simp
    | some p =>
      obtain ⟨a,d⟩ := p
      obtain ⟨b,c,n,r,rfl,rfl⟩ := (prepare_iff ..).mp h
      exact fun m => ⟨b,c,n,_,r,(B063.readSupIff ..).mpr rfl,(finish_iff r ..).mp m⟩
  · rintro ⟨b,c,n,z,r,h,e⟩
    obtain rfl := (B063.readSupIff ..).mp h
    have q := (prepare_iff x (left x b n) (right x c)).mpr ⟨b,c,n,r,rfl,rfl⟩
    rw [run,q]
    exact (finish_iff r ..).mpr e

def Domain (x : Input) :=
  Separated x ∧ Matches x ∧ (∃ b, BaseOf x.stem b) ∧ (∃ c, BaseOf x.head c) ∧
    0 < x.count

theorem ready_iff (x : Input) :
    Domain x ↔ ∃ b c n, Ready x b c n := by
  rw [Domain,Alternating.has_number]
  constructor
  · rintro ⟨s,m,⟨b,hb⟩,⟨c,hc⟩,⟨n,hn⟩⟩
    exact ⟨b,c,n,s,m,hb,hc,hn⟩
  · rintro ⟨b,c,n,s,m,hb,hc,hn⟩
    exact ⟨s,m,⟨b,hb⟩,⟨c,hc⟩,⟨n,hn⟩⟩

/-- A working continuation is available even at a rejected compound. -/
theorem progress (x : Input) :
    Domain x ↔ ∃ t w, (t,w) ∈ run x ∧ t.principal = some "su" := by
  rw [ready_iff]
  constructor
  · rintro ⟨b,c,n,r⟩
    refine ⟨⟨n,some (sup .abl n),some "su"⟩,(b ++ tail n,c ++ "as"),?_,rfl⟩
    exact (run_iff ..).mpr ⟨b,c,n,_,r,(B063.readSupIff ..).mpr rfl,.inl ⟨rfl,rfl⟩⟩
  · rintro ⟨t,w,h,_⟩
    obtain ⟨b,c,n,_,r,_⟩ := (run_iff ..).mp h
    exact ⟨b,c,n,r⟩

def grammar : Pass Input Trace Pieces where
  accepts := Domain
  allows := Reading
  run := run
  checked := run_iff
  progress x := by
    constructor
    · intro d
      obtain ⟨t,w,h,_⟩ := (progress x).mp d
      exact ⟨t,w,(run_iff ..).mp h⟩
    · rintro ⟨_,_,b,c,n,_,r,_⟩
      exact (ready_iff ..).mpr ⟨b,c,n,r⟩

theorem rejects (x : Input) : run x = [] ↔ ¬Domain x := by
  have p : Domain x ↔ run x ≠ [] := grammar.productive x
  simp [p]

/-- Knowing only that the principal lost its ending already recovers
the number restriction. -/
theorem compound_iff (x : Input) :
    (∃ t w, (t,w) ∈ run x ∧ t.principal = none) ↔ Domain x ∧ (Special x → x.count = 1) := by
  rw [ready_iff]
  constructor
  · rintro ⟨t,w,h,p⟩
    obtain ⟨b,c,n,z,r,_,l⟩ := (run_iff ..).mp h
    refine ⟨⟨b,c,n,r⟩,?_⟩
    rcases l with ⟨rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨g,_⟩
    · contradiction
    · exact fun _ => r.2.2.2.2
    · exact fun k => (g k).elim
  · rintro ⟨⟨b,c,n,r⟩,u⟩
    by_cases g : Special x
    · have e : n = .sg := by
        have one := u g
        have num := r.2.2.2.2
        cases n <;> simp [Numbered,one] at num ⊢
      subst n
      refine ⟨⟨.sg,some "ṅasi",none⟩,(b ++ "āt",x.head),?_,rfl⟩
      exact (run_iff ..).mpr ⟨b,c,.sg,"ṅasi",r,(B063.readSupIff ..).mpr rfl,
        .inr (.inl ⟨g,rfl,rfl,rfl⟩)⟩
    · refine ⟨⟨n,none,none⟩,(x.stem,x.head),?_,rfl⟩
      exact (run_iff ..).mpr ⟨b,c,n,_,r,(B063.readSupIff ..).mpr rfl,
        .inr (.inr ⟨g,rfl,rfl⟩)⟩

/-- Within compounds the visible dependent slot recovers the special
class exactly, even if the gradual analysis was also available. -/
theorem retained_iff {x : Input} {t : Trace} {w : Pieces} (h : (t,w) ∈ run x)
    (p : t.principal = none) : t.dependent = some "ṅasi" ↔ Special x := by
  obtain ⟨b,c,n,z,_,q,l⟩ := (run_iff ..).mp h
  obtain rfl := (B063.readSupIff ..).mp q
  rcases l with ⟨rfl,_⟩ | ⟨g,rfl,rfl,_⟩ | ⟨g,rfl,_⟩
  · contradiction
  · exact iff_of_true rfl g
  · simp [g]

/-- Total scans over finite tracks, affixes, marks and spellings, a
single attachment per member, then at most two distinct continuations.
The two formation grounds do not multiply the results. -/
theorem bound (x : Input) : (run x).length ≤ 2 ∧ (run x).Nodup := by
  unfold run
  cases h : prepare x with
  | none => simp
  | some p =>
    obtain ⟨a,d⟩ := p
    obtain ⟨b,c,n,r,rfl,rfl⟩ := (prepare_iff ..).mp h
    change (finish x (left x b n) (right x c)).length ≤ 2 ∧
      (finish x (left x b n) (right x c)).Nodup
    rw [finish_eq r]
    by_cases g : Special x <;> cases n <;> simp [g]

def release : Input :=
  { focus := ⟨5,[(2,.action 5)],2⟩, tracks := [⟨5,1,[2,3],[3]⟩]
    stem := "stoka", gender := .neuter, count := 1, sense := .small
    head := "mukta", history := [.kta], contour := .bySmallDegrees
    sourceUnit := 8, headUnit := 8 }

/-- The overlap at stoka-mukta does not license a second, bare result. -/
theorem overlap :
    departure release .sg true = true ∧ withKta release true = true ∧
    run release = [(⟨.sg,some "ṅasi",some "su"⟩,"stokāt","muktas"),
                   (⟨.sg,some "ṅasi",none⟩,"stokāt","mukta")] := by decide

theorem number_controls :
    run {release with count := 2} = [(⟨.du,some "bhyām",some "su"⟩,"stokābhyām","muktas")] ∧
    run {release with count := 3} = [(⟨.pl,some "bhyas",some "su"⟩,"stokebhyas","muktas")] := by
  decide

def fall : Input :=
  {release with stem := "svarga", sense := .other, gender := .masc, head := "patita"}

theorem gradual_control :
    run fall = [(⟨.sg,some "ṅasi",some "su"⟩,"svargāt","patitas"),
                (⟨.sg,none,none⟩,"svarga","patita")] ∧
    run {fall with contour := .abrupt} = [] := by decide

def arrival : Input :=
  {release with stem := "dūra", sense := .far, head := "āgata", contour := .other}

theorem kta_controls :
    run arrival = [(⟨.sg,some "ṅasi",some "su"⟩,"dūrāt","āgatas"),
                   (⟨.sg,some "ṅasi",none⟩,"dūrāt","āgata")] ∧
    run {arrival with history := [.kta,.other 4]} = [] ∧
    run {arrival with headUnit := 7} = [] ∧
    run {arrival with tracks := [⟨5,1,[2,3],[2,3]⟩]} = [] ∧
    run {arrival with marks := [⟨⟨5,2,.source⟩,some .krt⟩]} = [] := by decide

end Panini.Whole.SourceJoin
