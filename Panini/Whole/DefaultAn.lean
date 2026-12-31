import Panini.Certified.CaseCompounds
import Panini.Certified.FamilyNames
import Panini.Certified.FeminineDerivations
import Panini.Whole.Pass

/-!
# The first taddhita choices and two different sites of luk

Scope of 4.1.82–91. The input instantiates a genuine meaning prescription,
with the case and sense already analysed in grammatical order. Numbers
encode the chapter, pāda and three-digit rule. The citation for an apatya
reading here is 41092. The gate checks the nominal support, distinctness
from each dependent, semantic unit and heading interval. A counted source
also has to pass 2.1.51–52 for its actual pair of subantas. The occasion
identifies the taddhita event that motivated that compound, which may
precede the current request.

On choosing derivation, one prior family layer may be affected before
suffix choice. Its two lexical analyses, intended onset (after relevant
substitutions), grade, mark, earlier history and any prior request for
gotra luk are input facts. The intention precedes re-selection. A fresh
dvigu and a pending family operation are separate input classes here.
The calculator then resolves the default against 4.1.84–87 only, and
uses the resulting affix's own effective onset for 4.1.88. Output pieces
are pre-sandhi citations with the marked affix even at a silent slot.
No other special grants, supplementary vārttikas, sat with matup and
num, independent compound alternatives, inflection or accent are computed.
In particular a phrase alone beyond 4.4.1 can mean that a later affix
rule is needed. Conclusions concern this competition, before later rules.

Sources for the connected readings and examples:
* Kāśikā 2.1.51–52, including the explicit link to 4.2.16 and 4.1.88
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
* Kāśikā 4.1.82–92, especially the priority in 84, range of 87,
  anticipation in 90 and alternation in 91
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
* Bālamanoramā on the causal genitive, the vowel condition and the
  second formation from pañcakapāla
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.88.htm
* For initial ṇ as it in ṇya see 1.3.7
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.7.htm
-/

namespace Panini.Whole.DefaultAn

open Certified Certified.FeminineDerivations
open Batch.B067 (Base)
open Certified.FamilyNames (Layer)

structure Prior where
  intact : String
  exposed : String
  last : Layer
  earlier : List Layer
  intended : Sound
  pendingGotra : Bool := false

inductive Source where
  | plain (base : Base)
  | counted (number noun : CaseCompounds.Member) (occasion : Nat)
  | layered (p : Prior)

structure Request where
  source : Source
  meaning : Nat
  event : Nat
  occurrence : Nat
  group : Nat
  head : Domain.Slot
  more : List Domain.Slot := []
  basis : Feminines.Basis := .stem
  denoted : Utsa.Denotation := .other

def pair (x y : CaseCompounds.Member) (event : Nat) : CaseCompounds.Designation :=
  ⟨.extension, ⟨x,y,{purpose := .taddhita event},.tatpurusa .left .right⟩,
    [.tatpurusa,.dvigu]⟩

def supported : Source → Bool
  | .counted x y e => CaseCompounds.classify (pair x y e)
  | _ => true

def Supported : Source → Prop
  | .counted x y _ => x.unitId = y.unitId ∧ CaseCompounds.InFrame .shared x y ∧
      .numeral ∈ x.senses
  | _ => True

theorem supported_iff (s : Source) : supported s = true ↔ Supported s := by
  cases s with
  | counted x y e =>
    rw [supported, CaseCompounds.exactDvigu.iff_spec]
    simp [pair, CaseCompounds.Dvigu, CaseCompounds.Query.get, Supported]
    constructor
    · rintro ⟨_,_,⟨rfl,rfl⟩,_,h⟩
      exact h
    · exact fun h => ⟨.left,.right,⟨rfl,rfl⟩,by decide,h⟩
  | _ => exact iff_of_true rfl trivial

structure View where
  base : Base
  history : List Layer
  deriving DecidableEq

def Prior.full (p : Prior) : View := ⟨.simple p.intact, p.last :: p.earlier⟩
def Prior.inner (p : Prior) : View := ⟨.simple p.exposed, p.earlier⟩
def Prior.next (p : Prior) (m : Nat) : FamilyNames.Next :=
  ⟨m, some p.intended, p.earlier, p.last, p.pendingGotra⟩

def original : Source → View
  | .plain b => ⟨b,[]⟩
  | .counted x y _ => ⟨.compound x.key y.key,[]⟩
  | .layered p => p.full

def cause : Source → Domain.Cause
  | .counted _ _ e => .dvigu e
  | _ => .other

/-- The vowel test here concerns the intended environment. A prior gotra
loss is effective unless protected. Ordinary young loss admits retention
only for phak and phiñ under the narrower rule. -/
def adjustments (p : Prior) (m : Nat) : List View :=
  let n := p.next m
  let young := FamilyNames.youngLoss false ⟨n,p.earlier⟩
  let retain := FamilyNames.youngLoss true ⟨n,p.last :: p.earlier⟩
  let pending := p.last.grade == .gotra && p.pendingGotra
  let veto := FamilyNames.protect ⟨n,p.last :: p.earlier⟩
  (if young || (pending && !veto) then [p.inner] else []) ++
    (if (!young || retain) && (!pending || veto) then [p.full] else [])

def Young (p : Prior) (m : Nat) :=
  FamilyNames.Ahead (p.next m) ∧ p.last.grade = .young

def Optional (p : Prior) :=
  p.last.mark = .known .phak ∨ p.last.mark = .known .«phiñ»

def Pending (p : Prior) := p.last.grade = .gotra ∧ p.pendingGotra = true

def Adjusted (p : Prior) (m : Nat) (v : View) : Prop :=
  (v = p.inner ∧ (Young p m ∨ Pending p ∧ ¬ FamilyNames.Ahead (p.next m))) ∨
  (v = p.full ∧ (Young p m → Optional p) ∧ (Pending p → FamilyNames.Ahead (p.next m)))

private theorem singleton_if {α : Type} (x y : α) (b : Bool) :
    x ∈ (if b then [y] else []) ↔ x = y ∧ b = true := by
  cases b <;> simp

theorem adjustments_iff (p : Prior) (m : Nat) (v : View) :
    v ∈ adjustments p m ↔ Adjusted p m v := by
  simp only [adjustments, List.mem_append, singleton_if, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq, ← Bool.not_eq_true, FamilyNames.exactYoungLoss.iff_spec,
    FamilyNames.exactOptionalLoss.iff_spec, FamilyNames.exactProtect.iff_spec,
    FamilyNames.youthReading, FamilyNames.optionalReading, FamilyNames.protectedReading,
    Adjusted, Young, Pending, Optional]
  by_cases c : FamilyNames.Ahead (p.next m) <;>
    cases hg : p.last.grade <;> simp [c,hg,show (p.next m).last = p.last from rfl,
      show (p.next m).earlier = p.earlier from rfl,
      show (p.next m).pendingLuk = p.pendingGotra from rfl]

def views (q : Request) : List View :=
  match q.source with
  | .layered p => adjustments p q.meaning
  | s => [original s]

def Visible (q : Request) (v : View) : Prop :=
  match q.source with
  | .layered p => Adjusted p q.meaning v
  | s => v = original s

theorem views_iff (q : Request) (v : View) : v ∈ views q ↔ Visible q v := by
  cases h : q.source <;> simp [views,Visible,h,adjustments_iff]

/-- The lexical key of a compound is a segmentation, never a substring
test. The combined string identifies the same nominal in the frame. -/
def citation : Base → String
  | .simple x => x
  | .compound x y => x ++ y

def frame (q : Request) (v : View) : Domain.Construction :=
  ⟨q.meaning, ⟨q.occurrence,citation v.base,q.basis,q.group⟩, q.head :: q.more⟩

def common (q : Request) (v : View) : FamilyNames.Common :=
  let f := frame q v
  ⟨v.base,q.meaning,q.occurrence,Domain.ids f,
    (f.rest.filter fun s => s.group == q.group).map (fun s => (q.occurrence,s.id)),q.head.id⟩

def entry (q : Request) (v : View) : Utsa.Site :=
  let last := match v.base with
    | .simple _ => none
    | .compound _ y => some y
  ⟨frame q v,last,q.denoted,"","","",(q.occurrence,citation v.base,"añ")⟩

inductive Named where
  | asva | diti | utsa | stri | pums
  deriving DecidableEq

/-- none identifies 4.1.83. The two aṇ licenses have distinct reasons. -/
abbrev Award := Option Named

def key : Award → String
  | none | some .asva => "aṇ"
  | some .diti => "ṇya"
  | some .utsa => "añ"
  | some .stri => "nañ"
  | some .pums => "snañ"

def onset : Award → Sound
  | none | some .asva | some .utsa => .a
  | some .diti => .y
  | some .stri => .n
  | some .pums => .s

def test (q : Request) (v : View) : Named → Bool
  | .asva => FamilyNames.asvapati ⟨common q v,(q.occurrence,.aN)⟩
  | .diti => FamilyNames.residualPati ⟨common q v,(q.occurrence,.Nya)⟩
  | .utsa => Utsa.grant (entry q v)
  | .stri => FamilyNames.wider ⟨common q v,(q.occurrence,.naNj)⟩
  | .pums => FamilyNames.wider ⟨common q v,(q.occurrence,.snaNj)⟩

def Grounds (q : Request) (v : View) : Named → Prop
  | .asva => FamilyNames.asvaReading ⟨common q v,(q.occurrence,.aN)⟩
  | .diti => FamilyNames.ditiReading ⟨common q v,(q.occurrence,.Nya)⟩
  | .utsa => Utsa.proposal (entry q v)
  | .stri => FamilyNames.widerReading ⟨common q v,(q.occurrence,.naNj)⟩
  | .pums => FamilyNames.widerReading ⟨common q v,(q.occurrence,.snaNj)⟩

def named (q : Request) (v : View) :=
  [Named.asva,.diti,.utsa,.stri,.pums].filter (test q v)

theorem named_iff (q : Request) (v : View) (a : Named) :
    a ∈ named q v ↔ Grounds q v a := by
  cases a <;> simp [named,test,Grounds,FamilyNames.exactAsvapati.iff_spec,
    FamilyNames.exactDiti.iff_spec,Utsa.exactUtsa.iff_spec,FamilyNames.exactWider.iff_spec]

def fallback (q : Request) (v : View) : Domain.Formation :=
  ⟨frame q v, (named q v).map fun a => (q.occurrence,key (some a)),
    (q.occurrence,citation v.base,"aṇ")⟩

def select (q : Request) (v : View) : List Award :=
  (named q v).map some ++ if Domain.basic (fallback q v) then [none] else []

def Preferred (q : Request) (v : View) : Award → Prop
  | none => 41083 < q.meaning ∧ q.meaning < 44002 ∧ Domain.Related (frame q v) ∧
      ∀ a, ¬ Grounds q v a
  | some a => Grounds q v a

theorem select_iff (q : Request) (v : View) (a : Award) :
    a ∈ select q v ↔ Preferred q v a := by
  cases a with
  | some a => simp [select,singleton_if,Preferred,named_iff]
  | none =>
    simp only [select,List.mem_append,singleton_if,Domain.exactDefault.iff_spec]
    simp [Domain.basicSpec,fallback,frame,Preferred,named_iff]

/-! Two executable passes. Each view receives its own fresh competition.
The non-formation path keeps the entire original sequence of IDs and
does not commit a change of prior layer. -/

def active (q : Request) : Bool :=
  let f := frame q (original q.source)
  decide (41091 < q.meaning) && supported q.source &&
    Domain.allow ⟨f,.authorize f.first.id f.first.stem⟩

def Eligible (q : Request) :=
  41091 < q.meaning ∧ Supported q.source ∧ Domain.Valid (frame q (original q.source))

theorem active_iff (q : Request) : active q = true ↔ Eligible q := by
  simp [active,Domain.exactChoice.iff_spec,Domain.allowSpec,supported_iff,Eligible,and_assoc]

structure Offer where
  meaning : Nat
  event : Nat
  why : Domain.Cause
  occurrence : Nat
  view : View
  award : Award

def offer (q : Request) (v : View) (a : Award) : Offer :=
  ⟨q.meaning,q.event,cause q.source,q.occurrence,v,a⟩

inductive Plan where
  | leave (ids : List Nat)
  | attach (p : Offer)

def ids (q : Request) := q.occurrence :: q.head.id :: q.more.map Domain.Slot.id

def plans (q : Request) : List (Unit × Plan) :=
  if active q then
    ((),.leave (ids q)) :: (views q).flatMap fun v =>
      (select q v).map fun a => ((),.attach (offer q v a))
  else []

def Planned (q : Request) (p : Plan) :=
  Eligible q ∧ (p = .leave (ids q) ∨
    ∃ v a, Visible q v ∧ Preferred q v a ∧ p = .attach (offer q v a))

theorem plans_iff (q : Request) (p : Plan) : ((),p) ∈ plans q ↔ Planned q p := by
  by_cases h : Eligible q
  · rw [plans, if_pos ((active_iff q).mpr h)]
    simp only [List.mem_cons,Prod.mk.injEq,true_and,List.mem_flatMap,List.mem_map,
      views_iff,select_iff,Planned,h]
    constructor
    · rintro (hp | ⟨v,hv,a,ha,hp⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨v,a,hv,ha,hp.symm⟩
    · rintro (hp | ⟨v,a,hv,ha,hp⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨v,hv,a,ha,hp.symm⟩
  · simp [plans,active_iff,h,Planned]

def choose : Pass Request Unit Plan where
  accepts := Eligible
  allows q _ := Planned q
  run := plans
  checked := by rintro q ⟨⟩ p; exact plans_iff q p
  progress := by
    intro q
    constructor
    · exact fun h => ⟨(),.leave (ids q),h,Or.inl rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

def pieces : Base → List Domain.Piece
  | .simple x => [.term x]
  | .compound x y => [.term x,.term y]

def query (p : Offer) : Domain.Loss :=
  ⟨p.meaning,onset p.award,p.meaning == 41092,p.why,p.event,pieces p.view.base,
    key p.award,pieces p.view.base ++ [.luk (key p.award)]⟩

/-- Characterize silent awards without supplying any phonological
parameter for the new suffix. The compound must have been formed
for this very event. -/
def Silent (p : Offer) :=
  41083 < p.meaning ∧ p.meaning < 44002 ∧
  (p.award = none ∨ p.award = some .asva ∨ p.award = some .utsa) ∧
  p.meaning ≠ 41092 ∧ p.why = .dvigu p.event

private theorem initial_iff (a : Award) :
    onset a ∈ [Sound.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au] ↔
      a = none ∨ a = some .asva ∨ a = some .utsa := by
  cases a with
  | none => decide
  | some x => cases x <;> decide

theorem silent_iff (p : Offer) : Domain.removeSlot (query p) = true ↔ Silent p := by
  rw [Domain.exactDvigu.iff_spec]
  simp only [Domain.omission,query,initial_iff]
  simp [Silent]

inductive Output where
  | phrase (ids : List Nat)
  | formed (id : Nat) (prior : List Layer) (reason : Award) (body : List Domain.Piece)
  deriving DecidableEq

def marked (p : Offer) (last : Domain.Piece) : Output :=
  .formed p.occurrence p.view.history p.award (pieces p.view.base ++ [last])

def realize : Plan → Output
  | .leave xs => .phrase xs
  | .attach p =>
    if Domain.removeSlot (query p) then marked p (.luk (key p.award))
    else marked p (.overt (key p.award))

def Realizes : Plan → Output → Prop
  | .leave xs, out => out = .phrase xs
  | .attach p, out =>
    (Silent p ∧ out = marked p (.luk (key p.award))) ∨
    (¬ Silent p ∧ out = marked p (.overt (key p.award)))

theorem realize_iff (p : Plan) (o : Output) : o = realize p ↔ Realizes p o := by
  cases p with
  | leave => exact Iff.rfl
  | attach x => by_cases h : Silent x <;> simp [realize,Realizes,silent_iff,h]

def finish : Pass Plan Unit Output where
  accepts _ := True
  allows p _ := Realizes p
  run p := [((),realize p)]
  checked := by rintro p ⟨⟩ o; simp [realize_iff]
  progress p := iff_of_true trivial ⟨(),realize p,(realize_iff p _).mp rfl⟩

def pipeline := choose.chain finish (by intro _ _ _ _; exact trivial)
def run (q : Request) : List Output := pipeline.outputs q

/-- All inputs, including disconnected or mislabeled compounds. -/
def Derivation (q : Request) (o : Output) :=
  Eligible q ∧ (o = .phrase (ids q) ∨ ∃ v a,
    Visible q v ∧ Preferred q v a ∧ Realizes (.attach (offer q v a)) o)

-- connects: Panini.Certified.CaseCompounds | Panini.Certified.FeminineDerivations | derive_iff | Check the actual numeral pair and connected nominal, reselect after family loss, resolve named grants against aṇ, and elide only the vowel award that motivated this dvigu.
theorem derive_iff (q : Request) (o : Output) : o ∈ run q ↔ Derivation q o := by
  rw [run,Pass.realizes]
  change (∃ t : Unit × Plan × Unit, Planned q t.2.1 ∧ Realizes t.2.1 o) ↔ _
  constructor
  · rintro ⟨⟨_,p,_⟩,⟨h,rfl | ⟨v,a,hv,ha,rfl⟩⟩,ho⟩
    · exact ⟨h,Or.inl ho⟩
    · exact ⟨h,Or.inr ⟨v,a,hv,ha,ho⟩⟩
  · rintro ⟨h,ho | ⟨v,a,hv,ha,ho⟩⟩
    · exact ⟨((),.leave (ids q),()),⟨h,Or.inl rfl⟩,ho⟩
    · exact ⟨((),.attach (offer q v a),()),⟨h,Or.inr ⟨v,a,hv,ha,rfl⟩⟩,ho⟩

/-- On every permitted prior analysis in the default range, there is
a genuine derivation branch. The option of keeping a phrase cannot
serve as its witness. -/
theorem productive (q : Request) (v : View) (h : Eligible q) (hv : Visible q v)
    (hi : q.meaning < 44002) :
    ∃ a, Preferred q v a ∧ realize (.attach (offer q v a)) ∈ run q := by
  have existsAward : ∃ a, Preferred q v a := by
    by_cases hx : ∃ a, Grounds q v a
    · obtain ⟨a,ha⟩ := hx
      exact ⟨some a,ha⟩
    · have lo := h.1
      exact ⟨none,by omega,hi,h.2.2.2.2,fun a ha => hx ⟨a,ha⟩⟩
  obtain ⟨a,ha⟩ := existsAward
  exact ⟨a,ha,(derive_iff _ _).mpr ⟨h,Or.inr ⟨v,a,hv,ha,(realize_iff _ _).mp rfl⟩⟩⟩

/-- Nonempty input analyses always have some visible source. -/
theorem visible_exists (q : Request) : ∃ v, Visible q v := by
  unfold Visible
  cases q.source with
  | layered p =>
    by_cases h : Young p q.meaning ∨ Pending p ∧ ¬ FamilyNames.Ahead (p.next q.meaning)
    · exact ⟨p.inner, Or.inl ⟨rfl,h⟩⟩
    · refine ⟨p.full, Or.inr ⟨rfl,fun hy => (h (Or.inl hy)).elim,?_⟩⟩
      intro hp
      exact Classical.byContradiction fun hc => h (Or.inr ⟨hp,hc⟩)
  | _ => exact ⟨_,rfl⟩

/-! Termination: the sole outer choice is between at most two prior
views, each filtering exactly five named grounds and testing at most
one default. Each offer has one terminal step. All other traversals
are structural on finite inputs and the existing finite lexical lists.
There is no iterative lookahead. -/

private def upagu : Request :=
  ⟨.plain (.simple "upagu"),41092,7,9,3,⟨4,"apatya",.stem,3⟩,[],.stem,.other⟩

example : run upagu =
    [.phrase [9,4],.formed 9 [] none [.term "upagu",.overt "aṇ"]] := by decide
example : run {upagu with head := ⟨4,"apatya",.stem,8⟩} = [] := by decide
example : run {upagu with source := .plain (.compound "aśva" "pati")} =
    [.phrase [9,4],.formed 9 [] (some .asva) [.term "aśva",.term "pati",.overt "aṇ"]] := by decide
example : run {upagu with source := .plain (.compound "prajā" "pati")} =
    [.phrase [9,4],.formed 9 [] (some .diti) [.term "prajā",.term "pati",.overt "ṇya"]] := by decide
example : run {upagu with source := .plain (.simple "utsa")} =
    [.phrase [9,4],.formed 9 [] (some .utsa) [.term "utsa",.overt "añ"]] := by decide
example : run {upagu with source := .plain (.simple "strī"), meaning := 51005} =
    [.phrase [9,4],.formed 9 [] (some .stri) [.term "strī",.overt "nañ"]] := by decide
example : run {upagu with source := .plain (.simple "strī"), meaning := 51115} =
    [.phrase [9,4]] := by decide

private def five : CaseCompounds.Member :=
  {key := "pañca",unitId := 11,vibhakti := .loc,object := 12,ground := 1,senses := [.numeral]}
private def pot : CaseCompounds.Member :=
  {key := "kapāla",unitId := 11,vibhakti := .loc,object := 12,ground := 2}
private def food : Request :=
  {upagu with source := .counted five pot 7,meaning := 42016,head := ⟨4,"saṃskṛta",.stem,3⟩}

example : run food = [.phrase [9,4],
    .formed 9 [] none [.term "pañca",.term "kapāla",.luk "aṇ"]] := by decide
example : run {food with source := .counted {five with senses := [.direction]} pot 7} =
    [] := by decide
example : run {food with event := 8,meaning := 43120,head := ⟨4,"idam",.stem,3⟩} =
    [.phrase [9,4],.formed 9 [] none [.term "pañca",.term "kapāla",.overt "aṇ"]] := by decide

private def garga : Prior :=
  ⟨"gārgyāyaṇa","gārgya",⟨.young,.known .phak⟩,[⟨.gotra,.known .«yañ»⟩],.i,false⟩

-- The two supports of the pupil example, before a later śaiṣika rule.
example : adjustments garga 43083 = [garga.inner,garga.full] := by decide
example : adjustments {garga with intended := .r} 43083 = [garga.full] := by decide

end Panini.Whole.DefaultAn
