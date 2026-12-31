import Panini.Whole.Pass
import Panini.Whole.Retention
import Panini.Certified.CaseAssignment
import Panini.Certified.Coordination
import Panini.Certified.Quantity
import Panini.Certified.CompoundTails
import Panini.Certified.CompoundScope
import Panini.Certified.PronounScope

/-!
# Grasping and striking in the reciprocal combat compound

Two linked nominal occurrences have the same number and independent roles.
We check unexpressed loci and instruments, then ask whether a battle also
licenses a bahuvrīhi. The free output reports the two technical case endings
alone. It makes no claim that the event has been described by a full sentence.

* Kāśikā on the instrumental and locative
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.18.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.36.htm
* The two combat readings, with the Nyāsa on daṇḍa as karaṇa
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.27.htm
* Internal case loss and the special ending of this very bahuvrīhi
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.127.htm
* The gaṇa entry under tiṣṭhadgu (2.1.17 in the project). Nyāsa on
  5.4.127 traces the outer suP loss and distinguishes marked ic from i.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.16.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.82.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.83.htm

Role, dependency, prior classification and two directed acts in one episode
are given. Each supplied full subanta is trusted for its underlying analysis.
Equality compares those forms first, then the SLP1 keys of the two stems
before lengthening for the ic route. Homophones with distinct keys are
outside that route. The joined result preserves the bahuvrīhi structure,
with ic still marked. Its additional designation acts at the whole node.
We assume no aluk or competing compound route. A supplied outer suP is
tested for loss, without choosing its syntax. The i of ic excludes the
short-a exceptions. No derivation of length, accent or final spelling.
-/

namespace Panini.Whole.BattleJoin

open Certified Batch Coordination
open B063 (Count sup readSup)
open CompoundsFinal (Result Piece)
open CaseAssignment (Role Unexpressed)

structure Noun where
  id : Nat
  stem : String
  form : String
  role : Role

structure Input where
  a : Noun
  b : Noun
  number : Count
  episode : Nat
  action : Action
  event : EventKind
  first : Nat × Nat
  second : Nat × Nat
  links : List (Nat × Nat)
  marks : List CaseAssignment.Expression := []
  prior : Coordination.Record := []
  outside : RootChanges.GrCase := .first
  count : Count := .sg

def argument (x : Input) (m : Noun) : CaseAssignment.Argument :=
  ⟨⟨x.episode,m.id,m.role⟩,x.marks⟩

def row (m : Noun) : B063.Case := if m.role = .locus then .loc else .instr

def assign (x : Input) (m : Noun) (s : String) :=
  match m.role with
  | .locus => CaseAssignment.locative ⟨⟨.other,.argument (argument x m)⟩,x.number,.loc,s⟩
  | .instrument => CaseAssignment.assign [.agent,.instrument] .instr
      ⟨argument x m,x.number,.instr,s⟩
  | _ => false

def Eligible (x : Input) (m : Noun) :=
  Unexpressed (argument x m) ∧ (m.role = .locus ∨ m.role = .instrument)

theorem case_iff (x : Input) (m : Noun) (s : String) :
    assign x m s = true ↔ Eligible x m ∧ (row m,x.number) ∈ readSup s := by
  cases h : m.role <;>
    simp [assign,h,CaseAssignment.exactLocative.iff_spec,CaseAssignment.locativeSpec,
      CaseAssignment.Locus,CaseAssignment.Distance,CaseAssignment.exactMeans.iff_spec,
      CaseAssignment.meansSpec,CaseAssignment.Reads,Eligible,row,argument]

def ending (x : Input) (m : Noun) := sup (row m) x.number

def slot (x : Input) (m : Noun) : Option B023.Vibhakti :=
  if assign x m (ending x m) then some (if m.role = .locus then .loc else .ins) else none

theorem slot_iff (x : Input) (m : Noun) :
    (∃ c, slot x m = some c) ↔ Eligible x m := by
  simp [slot,case_iff,B063.readSupIff,ending]

def pair (x : Input) : Pair :=
  ⟨⟨x.a.id,x.a.stem,slot x x.a⟩,⟨x.b.id,x.b.stem,slot x x.b⟩,x.links⟩

def ids (x : Input) := [x.a.id,x.b.id]
def free (x : Input) := Plan.separate (ids x)
def joint (x : Input) := Plan.join .bahuvrihi (ids x)

def Linked (x : Input) :=
  x.a.id ≠ x.b.id ∧ Eligible x x.a ∧ Eligible x x.b ∧
    ((x.a.id,x.b.id) ∈ x.links ∨ (x.b.id,x.a.id) ∈ x.links)

theorem linked_iff (x : Input) : Supported (pair x) ↔ Linked x := by
  simp only [Supported,pair,slot_iff,Linked]

def scene (x : Input) : Combat :=
  ⟨x.a.form,x.b.form,x.event,x.action,x.first,x.second⟩

def propose (x : Input) :=
  describe fight ⟨⟨pair x,x.prior,scene x⟩,joint x⟩

def MatchRoles (x : Input) :=
  (x.action = .grasp ∧ x.a.role = .locus ∧ x.b.role = .locus) ∨
  (x.action = .strike ∧ x.a.role = .instrument ∧ x.b.role = .instrument)

def Battle (x : Input) :=
  Linked x ∧ (∀ k, (k,[x.a.id,x.b.id]) ∉ x.prior) ∧
    x.a.form = x.b.form ∧ x.event = .battle ∧
    x.first.1 ≠ x.first.2 ∧ x.first.2 = x.second.1 ∧ x.first.1 = x.second.2 ∧
    MatchRoles x

private theorem slots (x : Input) (m : Noun) (h : Eligible x m) :
    (slot x m = some .loc ↔ m.role = .locus) ∧
    (slot x m = some .ins ↔ m.role = .instrument) := by
  rcases h.2 with k | k <;> simp [slot,case_iff,ending,B063.readSupIff,h,k]

-- connects: Panini.Certified.CaseAssignment | Panini.Certified.Coordination | formation | Both unexpressed roles supply the cases tested in the reciprocal combat reading.
theorem formation (x : Input) : propose x = true ↔ Battle x := by
  rw [propose,Coordination.exactCombat.iff_spec]
  have ok : Choice .bahuvrihi (pair x).ids (joint x) := .inr rfl
  simp only [combatSpec,Contextual,linked_iff,ok,and_true,and_assoc,Battle]
  apply and_congr_right
  intro h
  obtain ⟨la,ia⟩ := slots x x.a h.2.1
  obtain ⟨lb,ib⟩ := slots x x.b h.2.2.1
  simp only [Residual,Pair.ids,pair,Reciprocal,scene,la,ia,lb,ib,MatchRoles]

/-- Only the compound plan makes a word group a prātipadika.
The two internal suP positions use the same container. -/
def group (x : Input) (p : Plan) : Quantity.Expression :=
  ⟨⟨[],[]⟩,x.episode,.group (if p = joint x then some .bahuvrihi else none)⟩

def internal (x : Input) (p : Plan) (m : Noun) :=
  RootChanges.internalLuk
    ⟨.sup (if m.role = .locus then .seventh else .third) (Retention.number x.number),
     if Quantity.extended (group x p) then .pratipadika else .external,.luk⟩

-- connects: Panini.Certified.Quantity | Panini.Certified.RootChanges | containment | The same occurrence plan governs containment of each member ending.
theorem containment (x : Input) (p : Plan) (m : Noun) :
    internal x p m = true ↔ p = joint x := by
  rw [internal,RootChanges.exactInternal.iff_spec]
  by_cases h : p = joint x <;>
    simp [RootChanges.internalSpec,Quantity.exactExtendedStem.iff_spec,
      Quantity.stem,group,h]

def memberEnd (x : Input) (p : Plan) (m : Noun) :=
  if internal x p m then none else some (ending x m)

/-- The 5.4.127 site exists only on the successful formation branch.
The relation is inherited from the action whose cases were checked. -/
def frame (x : Input) : CompoundsFinal.Frame :=
  { kind := if propose x then .bahu else .other, left := x.a.stem, right := x.b.stem }

def link : Action → CompoundTails.Link
  | .grasp => .reciprocalLocation
  | .strike => .reciprocalInstrument
  | .other => .other

def acceptsTail (x : Input) (r : Result) :=
  CompoundTails.run .bahu (.affix CompoundTails.ic) false CompoundTails.exchange
    ⟨frame x,(r,none),{link := link x.action}⟩

def Joined (x : Input) := Battle x ∧ x.a.stem = x.b.stem

def body (x : Input) : Result :=
  ⟨.bahu,[.member x.a.stem,.member x.b.stem,.suffix (.further "ic")]⟩

private theorem relation (x : Input) (h : Battle x) :
    link x.action = .reciprocalLocation ∨ link x.action = .reciprocalInstrument := by
  rcases h.2.2.2.2.2.2.2 with ⟨a,_⟩ | ⟨a,_⟩ <;> simp [a,link]

-- connects: Panini.Certified.Coordination | Panini.Certified.CompoundTails | suffix_iff | A reciprocal bahuvrīhi supplies the two pre-lengthening keys and the relation for exactly one ic result.
theorem suffix_iff (x : Input) (r : Result) :
    acceptsTail x r = true ↔ Joined x ∧ r = body x := by
  rw [acceptsTail,CompoundTails.exactExchange.iff_spec]
  by_cases h : Battle x
  · have hr := relation x h
    have rev : r.items.reverse = [.suffix CompoundTails.ic,.member x.b.stem,
        .member x.a.stem] ↔ r.items = (body x).items := by
      exact List.reverse_inj (xs := r.items) (ys := (body x).items)
    simp only [CompoundTails.exchangeSpec,frame,formation,h,if_true,hr,
      CompoundTails.Added,CompoundTails.Realizes,Option.toList_some,List.map_cons,
      List.map_nil,List.reverse_nil,List.cons_append,List.nil_append,rev,
      Joined,Result.ext_iff,show (body x).kind = .bahu from rfl,true_and]
  · simp [CompoundTails.exchangeSpec,frame,formation,h,Joined]

def proposedBody (x : Input) := CompoundsFinal.attach (frame x) CompoundTails.ic

theorem proposed_iff (x : Input) : acceptsTail x (proposedBody x) = true ↔ Joined x := by
  rw [suffix_iff]
  apply and_iff_left_of_imp
  intro h
  simp [proposedBody,frame,formation,h.1,CompoundsFinal.attach,CompoundsFinal.bare,
    CompoundsFinal.members,body,CompoundTails.ic]

/-- The productive gaṇa entry sees the final affix of the result. The
citation key is opaque here. No lookup among lexical time words occurs. -/
def lastName (r : Result) : Option String :=
  match r.items.getLast? with
  | some (.suffix (.further k)) => some k
  | _ => none

def Ic (r : Result) :=
  r.kind = .bahu ∧ ∃ xs, r.items = xs ++ [.suffix (.further "ic")]

theorem name_iff (r : Result) :
    lastName r = some "ic" ↔ ∃ xs, r.items = xs ++ [.suffix (.further "ic")] := by
  rw [← List.getLast?_eq_some_iff]
  unfold lastName
  cases r.items.getLast? with
  | none => simp
  | some p =>
    cases p with
    | member => simp
    | suffix s => cases s <;> simp

def lexical (x : Input) (r : Result) : CompoundScope.Lexical :=
  let key := x.a.stem ++ "+" ++ x.b.stem
  { token := x.episode, key := key, focus := .reciprocal, finalAffix := lastName r,
    proposed := ⟨x.episode,key,.avyayibhava,false⟩ }

def classified (x : Input) (r : Result) :=
  r.kind == .bahu && CompoundScope.standingCows (lexical x r)

def indeclinable (x : Input) (r : Result) :=
  PronounScope.via .byCompound
    [if classified x r then .compound .avyayibhava else .compound .bahuvrihi]

-- connects: Panini.Certified.CompoundScope | Panini.Certified.PronounScope | designation | The productive gaṇa entry confers the additional class on the whole ic formation.
theorem designation (x : Input) (r : Result) : indeclinable x r = true ↔ Ic r := by
  have cls : classified x r = true ↔ Ic r := by
    simp [classified,CompoundScope.exactStanding.iff_spec,CompoundScope.standingSpec,
      CompoundScope.fixedAs,lexical,name_iff,Ic]
  rw [indeclinable,PronounScope.exactAvyayibhava.iff_spec,
    PronounScope.compoundSpec,← List.getLast?_eq_some_iff,← cls]
  cases classified x r <;> simp

def target (x : Input) := RootChanges.Suffix.sup x.outside (Retention.number x.count)

def boundary (x : Input) (r : Result) (e : RootChanges.Operation) : RootChanges.Boundary :=
  ⟨if indeclinable x r then .avyayibhava else .other,false,target x,e⟩

def outer (x : Input) (r : Result) : Option RootChanges.Suffix :=
  if RootChanges.avyayaBase (boundary x r .luk) then none else some (target x)

-- connects: Panini.Certified.PronounScope | Panini.Certified.RootChanges | outside_iff | The reciprocal ic designation removes the external suP for every supplied case and number.
theorem outside_iff (x : Input) (r : Result) :
    outer x r = none ↔ Ic r := by
  by_cases h : Ic r <;>
    simp [outer,RootChanges.exactAvyaya.iff_spec,RootChanges.avyayaSpec,
      boundary,target,designation,h]

theorem no_short_a (x : Input) (r : Result) (e : RootChanges.Operation) :
    RootChanges.compoundStep (boundary x r e) = false := by
  simp [← Bool.not_eq_true,RootChanges.exactCompound.iff_spec,
    RootChanges.compoundSpec,boundary]

structure Output where
  left : Option String
  right : Option String
  compound : Option Result
  external : Option RootChanges.Suffix
  deriving DecidableEq

def record (x : Input) (p : Plan) (r : Option Result) : Plan × Output :=
  (p,⟨memberEnd x p x.a,memberEnd x p x.b,r,r.bind (outer x)⟩)

def phrase (x : Input) :=
  if related (pair x) then [record x (free x) none] else []

def compound (x : Input) :=
  if acceptsTail x (proposedBody x) then [record x (joint x) (some (proposedBody x))] else []

def run (x : Input) := phrase x ++ compound x

def Separate (x : Input) (p : Plan) (o : Output) :=
  Linked x ∧ p = .separate [x.a.id,x.b.id] ∧
    ∃ u v, (row x.a,x.number) ∈ readSup u ∧ (row x.b,x.number) ∈ readSup v ∧
      o = ⟨some u,some v,none,none⟩

def Combined (x : Input) (p : Plan) (o : Output) :=
  Joined x ∧ p = .join .bahuvrihi [x.a.id,x.b.id] ∧ o = ⟨none,none,some (body x),none⟩

def Licensed (x : Input) (p : Plan) (o : Output) := Separate x p o ∨ Combined x p o

theorem phrase_iff (x : Input) (p : Plan) (o : Output) :
    (p,o) ∈ phrase x ↔ Separate x p o := by
  have diff : free x ≠ joint x := by simp [free,joint]
  have ends (m : Noun) : memberEnd x (free x) m = some (ending x m) := by
    simp [memberEnd,containment,diff]
  by_cases h : Linked x <;>
    simp only [phrase,related_iff,linked_iff,Separate,h,B063.readSupIff,
      record,ends] <;> simp [free,ids,ending]

theorem compound_iff (x : Input) (p : Plan) (o : Output) :
    (p,o) ∈ compound x ↔ Combined x p o := by
  by_cases h : Joined x
  · have hb := ((suffix_iff x _).mp ((proposed_iff x).mpr h)).2
    have lost : outer x (body x) = none := (outside_iff x _).mpr
      ⟨rfl,[.member x.a.stem,.member x.b.stem],rfl⟩
    have ends (m : Noun) : memberEnd x (joint x) m = none := by
      simp [memberEnd,containment]
    simp only [compound,proposed_iff,Combined,h,if_true,true_and,record,ends]
    simp [hb,lost,joint,ids]
  · simp [compound,proposed_iff,h,Combined]

-- connects: Panini.Certified.Coordination | Panini.Certified.CompoundTails | exact_run | The joined branch loses both internal case endings and the ic-derived outer ending. The unjoined branch keeps both original cells.
theorem exact_run (x : Input) (p : Plan) (o : Output) :
    (p,o) ∈ run x ↔ Licensed x p o := by
  rw [run,List.mem_append,phrase_iff,compound_iff,Licensed]

theorem progress (x : Input) : Linked x ↔ ∃ p o, Licensed x p o := by
  constructor
  · intro h
    exact ⟨free x,_,.inl ⟨h,rfl,ending x x.a,ending x x.b,
      (B063.readSupIff ..).mpr rfl,(B063.readSupIff ..).mpr rfl,rfl⟩⟩
  · rintro ⟨_,_,s|c⟩
    · exact s.1
    · exact c.1.1.1

def grammar : Pass Input Plan Output := ⟨Linked,Licensed,run,exact_run,progress⟩

/-- Neither route can stand in for the other. Both survive the choice
whenever the repeated stem and the reciprocal analysis are available. -/
theorem both (x : Input) :
    Joined x ↔ (free x,⟨some (ending x x.a),some (ending x x.b),none,none⟩) ∈ run x ∧
      (joint x,⟨none,none,some (body x),none⟩) ∈ run x := by
  rw [exact_run,exact_run]
  constructor
  · intro h
    exact ⟨.inl ⟨h.1.1,rfl,_,_,(B063.readSupIff ..).mpr rfl,
      (B063.readSupIff ..).mpr rfl,rfl⟩,.inr ⟨h,rfl,rfl⟩⟩
  · rintro ⟨_,s|c⟩
    · cases s.2.1
    · exact c.1

/-- Finite evidence searches and two acyclic candidate checks.
No retries or recursive application to a new compound. -/
theorem bounded (x : Input) : (run x).length ≤ 2 := by
  unfold run phrase compound
  split <;> split <;> simp

private def sticks : Input :=
  { a := ⟨4,"daRqa","daṇḍaiḥ",.instrument⟩, b := ⟨7,"daRqa","daṇḍaiḥ",.instrument⟩,
    number := .pl, episode := 10, action := .strike, event := .battle,
    first := (1,2), second := (2,1), links := [(7,4)] }

private def hair : Input :=
  {sticks with
    a := ⟨4,"keSa","keśeṣu",.locus⟩, b := ⟨7,"keSa","keśeṣu",.locus⟩,
    action := .grasp, outside := .fifth}

example : grammar.outputs sticks =
    [⟨some "bhis",some "bhis",none,none⟩,
     ⟨none,none,some ⟨.bahu,[.member "daRqa",.member "daRqa",.suffix (.further "ic")]⟩,none⟩] :=
  by decide

example : grammar.outputs hair =
    [⟨some "sup",some "sup",none,none⟩,
     ⟨none,none,some ⟨.bahu,[.member "keSa",.member "keSa",.suffix (.further "ic")]⟩,none⟩] :=
  by decide

example : grammar.outputs {sticks with second := (1,2)} =
    [⟨some "bhis",some "bhis",none,none⟩] := by decide

example : grammar.outputs {hair with action := .strike} =
    [⟨some "sup",some "sup",none,none⟩] := by decide

example : grammar.outputs {sticks with b := ⟨7,"musala","musalaiḥ",.instrument⟩} =
    [⟨some "bhis",some "bhis",none,none⟩] := by decide

example : grammar.outputs {sticks with marks := [⟨⟨10,7,.instrument⟩,some .krt⟩]} =
    [] := by decide

example : grammar.outputs {hair with prior := [(.tatpurusa,[4,7])]} =
    [⟨some "sup",some "sup",none,none⟩] := by decide

/-- Testing the outer operation in isolation. The unmarked i is not ic. -/
example : outer sticks ⟨.bahu,[.member "daRqa",.member "daRqa",.suffix (.further "i")]⟩ =
    some (.sup .first .sg) := by decide

end Panini.Whole.BattleJoin
