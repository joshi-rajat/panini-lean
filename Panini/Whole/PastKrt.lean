import Panini.Certified.RecurringActs
import Panini.Certified.WordEndings
import Panini.Certified.SoundRestrictions
import Panini.Derivation.PastAgents
import Panini.Whole.Address
import Panini.Grammar.Phonemes

/-!
# Calling one or two agents of a past event with soma

The same first member is the instrument of yaj or the object of vi-krī.
The person called must be the agent group of that very event. A sale
requires censure arising from this object. The time test is on completion
of the event, independently of the present call.

PastAgents.two_in already proves the two right members. We reuse them.
PastAgents.rite_exact is confined to agniṣṭoma and trade_exact ends in
nominative singular. Here the output is a masculine address. The su of
sambuddhi disappears, exposing an n protected first from deletion and
then from retroflexion. In the dual, au keeps n internal, so the r in the
seller's stem changes n across a-y-i. No such source occurs in somayājin.
Whole.Address supplies the discourse and marker tests. Its short-a
deletion does not apply here.

* Kāśikā on the past heading and Laghu-Siddhāntakaumudī on somayājī
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.84.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.85.htm
* Kāśikā and Nyāsa on somavikrayī and the censure condition
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.93.htm
* Address, short i before sambuddhi or au, su loss and the final n
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.49.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.13.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.8.htm
* Same-pada ṇ and the padāntasya prohibition, Kāśikā numbering
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.37.htm

Scope is ordinary speech with a prepared compound member soma, one
linked nominal and at most vi. The roles, event end and speech ticks,
assessment, group identity, cardinality and discourse links are supplied.
Only these two past grants are considered. No default aṇ, other compounds,
first-member inflection, plural, feminine, accent, external sandhi or he.
The four isolated addresses are grammatical predictions. Only the two
right members' n is at issue. Two acyclic passes inspect a finite link
list, bounded recitations and at most one same-member r interval.
-/

namespace Panini.Whole.PastKrt

open Certified Batch Derivation
open B043 (Role)
open RecurringActs (Time)
open ClusterChanges (lit)
abbrev Text := List Char

structure Scene where
  root : String
  vi : Bool
  support : Role
  reference : Role
  censured : Bool
  ended : Nat
  speech : Nat
  actor : Nat
  count : Nat
  acts : List (Genitives.Act × Nat)

inductive Family where
  | ritual | sale
  deriving DecidableEq

def Family.affix : Family → PastAgents.Suffix
  | .ritual => .nini
  | .sale => .ini

def clock (x : Scene) : Time :=
  if x.ended < x.speech then .past
  else if x.ended = x.speech then .present else .future

/-- Test the inherited requirement against the event, preserving the
earlier agent requirement. The two rule addresses are internal. -/
def scope (x : Scene) (f : Family) : RecurringActs.Inheritance :=
  ⟨3,2,if f = .ritual then 85 else 93,[.other "kartṛ"],
    [.other "kartṛ",.rootTime (clock x)]⟩

theorem scope_iff (x : Scene) (f : Family) :
    RecurringActs.transmit (scope x f) = true ↔ x.ended < x.speech := by
  rw [RecurringActs.exactPastScope.iff_spec]
  have tick : clock x = .past ↔ x.ended < x.speech := by
    unfold clock
    split
    · simp_all
    · split <;> simp_all
  cases f <;> simp [RecurringActs.Transmits,scope,tick]

/-- The frame at the body of the heading is instantiated only after
the scope test has succeeded. -/
def frame (x : Scene) : RecurringActs.Frame :=
  {root := x.root, u := .nominal "soma" x.support .particular,
   intervening := if x.vi then ["vi"] else [], meaning := x.reference,
   time := .past, actor := x.actor,
   traits := if x.censured then [.censureFromObject] else []}

def offer (x : Scene) : Family → Bool
  | .ritual => !x.vi && RecurringActs.sacrifice (RecurringActs.attach (frame x) "ṇini")
  | .sale => RecurringActs.sell (RecurringActs.attach (frame x) "ini")

def Context (x : Scene) : Family → Prop
  | .ritual => x.root = "yaj" ∧ x.vi = false ∧ x.support = .instrument
  | .sale => x.root = "krī" ∧ x.vi = true ∧ x.support = .object ∧ x.censured = true

def Granted (x : Scene) (f : Family) :=
  x.ended < x.speech ∧ x.reference = .agent ∧ Context x f

def issue (x : Scene) (f : Family) :=
  RecurringActs.transmit (scope x f) && offer x f

theorem issue_iff (x : Scene) (f : Family) : issue x f = true ↔ Granted x f := by
  have takes (a : String) : RecurringActs.Takes (RecurringActs.attach (frame x) a) a :=
    ⟨_,rfl,(RecurringActs.formation_iff ..).mpr rfl⟩
  rw [issue,Bool.and_eq_true,scope_iff,Granted]
  apply and_congr_right
  intro _
  cases f with
  | ritual =>
    rw [offer,Bool.and_eq_true,RecurringActs.exactSacrifice.iff_spec]
    simp only [RecurringActs.SacrificeSpec,takes,and_true]
    simp [RecurringActs.Agent,RecurringActs.Linked,RecurringActs.attach,
      RecurringActs.attachAs,frame,Context,and_comm,and_left_comm,and_assoc]
  | sale =>
    rw [offer,RecurringActs.exactSell.iff_spec]
    simp only [RecurringActs.SellSpec,takes,and_true]
    cases v : x.vi <;> cases c : x.censured <;>
      simp [RecurringActs.Agent,RecurringActs.Linked,RecurringActs.attach,
        RecurringActs.attachAs,frame,Context,v,c]

def target (x : Scene) : Address.Acts := ⟨x.actor,x.acts⟩

def column (x : Scene) : B063.Count := if x.count = 1 then .sg else .du

def call (x : Scene) := Address.call (target x) (column x)

def live (x : Scene) :=
  Nominal.acceptsNumber .nom x.count (column x) && Address.calling (call x)

def Called (x : Scene) (single : Bool) :=
  (Genitives.Act.call,x.actor) ∈ x.acts ∧
    ((x.count = 1 ∧ single = true) ∨ (x.count = 2 ∧ single = false))

theorem live_iff (x : Scene) (single : Bool) :
    live x = true ∧ single = Address.singular (call x) ↔ Called x single := by
  rw [live,Bool.and_eq_true,Nominal.number_iff,call,Address.admits]
  by_cases k : x.count = 1
  · cases single <;>
      simp [Called,k,← Bool.not_eq_true,Address.single,Genitives.Addressee,target,column,
        Nominal.Numbered]
  · cases single <;>
      simp [Called,k,← Bool.not_eq_true,Address.single,Genitives.Addressee,target,column,Nominal.Numbered,
        and_comm]

structure Port where
  family : Family
  single : Bool

def pick (x : Scene) : Family := if x.root = "yaj" then .ritual else .sale

theorem chosen {x : Scene} {f : Family} (h : Granted x f) : pick x = f := by
  have c := h.2.2
  cases f with
  | ritual => exact if_pos c.1
  | sale => exact if_neg (by rw [c.1]; decide)

def Released (x : Scene) (f : Family) (p : Port) :=
  Granted x f ∧ p.family = f ∧ Called x p.single

def openCall (x : Scene) : List (Family × Port) :=
  let f := pick x
  if issue x f && live x then [(f,⟨f,Address.singular (call x)⟩)] else []

-- connects: Panini.Certified.RecurringActs | Panini.Whole.Address | released_iff | The past agent grant and a call directed at that agent determine the stem family and the special status of su.
theorem released_iff (x : Scene) (f : Family) (p : Port) :
    (f,p) ∈ openCall x ↔ Released x f p := by
  rcases p with ⟨r,b⟩
  simp only [openCall,Released,← live_iff]
  constructor
  · split
    · rename_i h
      rw [Bool.and_eq_true,issue_iff] at h
      simp only [List.mem_singleton,Prod.mk.injEq,Port.mk.injEq]
      rintro ⟨rfl,rfl,rfl⟩
      exact ⟨h.1,rfl,h.2,rfl⟩
    · simp
  · rintro ⟨h,rfl,l,rfl⟩
    rw [chosen h,if_pos (by rw [Bool.and_eq_true,issue_iff]; exact ⟨h,l⟩)]
    exact List.mem_singleton_self _

def Domain (x : Scene) :=
  x.ended < x.speech ∧ x.reference = .agent ∧
  (Context x .ritual ∨ Context x .sale) ∧
  (Genitives.Act.call,x.actor) ∈ x.acts ∧ (x.count = 1 ∨ x.count = 2)

theorem admitted (x : Scene) : Domain x ↔ ∃ f p, Released x f p := by
  constructor
  · rintro ⟨ht,ha,hf,hc,hn⟩
    obtain ⟨f,ok⟩ : ∃ f, Context x f := hf.elim (fun h => ⟨.ritual,h⟩) (fun h => ⟨.sale,h⟩)
    rcases hn with h|h
    · exact ⟨f,⟨f,true⟩,⟨ht,ha,ok⟩,rfl,hc,.inl ⟨h,rfl⟩⟩
    · exact ⟨f,⟨f,false⟩,⟨ht,ha,ok⟩,rfl,hc,.inr ⟨h,rfl⟩⟩
  · rintro ⟨f,p,⟨ht,ha,hf⟩,_,hc,hn⟩
    exact ⟨ht,ha,by cases f <;> simp [hf],hc,hn.imp And.left And.left⟩

def first : Pass Scene Family Port := ⟨Domain,Released,openCall,released_iff,admitted⟩

/-! Reuse the computed marked forms. The full stem, including the
actual preverb, is retained through the search for a source of ṇ. -/

def stem (f : Family) : Text :=
  match f with
  | .ritual => "soma".toList ++ PastAgents.yaj f.affix
  | .sale => "somavi".toList ++ ((PastAgents.buy f.affix).head?.getD [])

theorem member (f : Family) : stem f =
    match f with
    | .ritual => "somayAjin".toList
    | .sale => "somavikrayin".toList := by
  cases f with
  | ritual =>
    change "soma".toList ++ PastAgents.yaj .nini = _
    rw [PastAgents.two_in.2.1]
    rfl
  | sale =>
    change "somavi".toList ++ ((PastAgents.buy .ini).head?.getD []) = _
    rw [PastAgents.two_in.2.2.2.2]
    rfl

def letter (c : Char) : ClusterChanges.Letter :=
  match Grammar.Phonemes.readChar? c with
  | some p => .plain (Grammar.Phonemes.to126 p)
  | none => .other

def lastPhone (f : Family) : B126.Phone :=
  match (stem f).getLast?.map letter with
  | some (.plain p) => p
  | _ => .p .a

def ending (p : Port) : B126.Phone :=
  if Address.strip (B063.sup .nom (if p.single then .sg else .du)) then .p .s else .p .au

/-- Work on the last segment of the stem. All earlier segments are
carried around this local loss site and remain available to 8.4.2. -/
def loss (p : Port) : LexicalChanges.LossSite :=
  ⟨[],lastPhone p.family,.neither,if p.single then .su else .other,
    p.single,ending p,[],[lastPhone p.family]⟩

def tail (p : Port) : B126.Form :=
  if LexicalChanges.loss68 (loss p) then [] else [ending p]

theorem edge (f : Family) : lastPhone f = .p .n := by
  unfold lastPhone
  rw [member]
  cases f <;> rfl

theorem ending_eq (p : Port) : ending p = if p.single then .p .s else .p .au := by
  cases h : p.single <;> simp [ending,h,Address.stripped,B063.sup]

theorem loss_iff (p : Port) : LexicalChanges.loss68 (loss p) = true ↔ p.single = true := by
  simp only [LexicalChanges.exactEnding.iff_spec,LexicalChanges.EndingLoss,loss,edge,ending_eq]
  cases p.single <;> decide

-- connects: Panini.Whole.Address | Panini.Certified.LexicalChanges | tail_eq | Marker removal on the address citation exposes a singleton consonant only in the singular.
theorem tail_eq (p : Port) : tail p = if p.single then [] else [.p .au] := by
  cases h : p.single <;> simp [tail,loss_iff,ending_eq,h]

def nasalSite (p : Port) (out : B126.Form) : WordEndings.Nominal :=
  {last := lastPhone p.family, pada := (tail p).isEmpty,
   following := if p.single then .vocSingular else .other, out}

def drop (p : Port) := WordEndings.dropN (nasalSite p [])
def protect (p : Port) := WordEndings.preserveN (nasalSite p [lastPhone p.family])

-- connects: Panini.Certified.LexicalChanges | Panini.Certified.WordEndings | survival | Only loss of su gives a deletion proposal. The surviving address designation bars it on exactly that path.
theorem survival (p : Port) : drop p = p.single ∧ protect p = p.single := by
  constructor
  · rw [Bool.eq_iff_iff,drop,WordEndings.exactDropN.iff_spec]
    simp only [WordEndings.DropNSpec,WordEndings.FinalN,nasalSite,tail_eq,edge]
    cases p.single <;> decide
  · rw [Bool.eq_iff_iff,protect,WordEndings.exactPreserveN.iff_spec]
    simp only [WordEndings.PreserveNSpec,WordEndings.FinalN,nasalSite,tail_eq,edge]
    cases p.single <;> decide

/-- Each selected stem has at most one r and no ṣ or vocalic r.
Take the actual interval up to the last n. -/
def window (f : Family) (z : Sound) : Option ClusterChanges.Span :=
  match (stem f).dropLast.dropWhile (· != 'r') with
  | [] => none
  | h :: rest =>
    some {ClusterChanges.propose (letter h) (rest.map letter) z with
          target := .plain (lastPhone f)}

def grantN (f : Family) : Bool :=
  (window f .«ṇ»).any fun w => ClusterChanges.separated ⟨w,0,0⟩

def vetoN (p : Port) : Bool :=
  (window p.family .n).any fun w =>
    SoundRestrictions.boundary ⟨w,(tail p).map ClusterChanges.Letter.plain⟩

theorem interval (f : Family) (z : Sound) :
    window f z =
      if f = .sale then some (ClusterChanges.propose (lit .r) [lit .a,lit .y,lit .i] z)
      else none := by
  unfold window
  rw [member,edge]
  cases f <;> rfl

-- connects: Panini.Derivation.PastAgents | Panini.Certified.ClusterChanges | source_iff | The right member krayin carries r across precisely a-y-i to the dental n.
theorem source_iff (f : Family) : grantN f = true ↔ f = .sale := by
  cases f <;> simp only [grantN,interval,Option.any,reduceCtorEq,if_false,if_true,
    ClusterChanges.exactSeparated.iff_spec,ClusterChanges.SeparatedSpec,
    ← ClusterChanges.sound_iff,ClusterChanges.Changes] <;> decide

-- connects: Panini.Certified.LexicalChanges | Panini.Certified.SoundRestrictions | veto_iff | The actual post-loss suffix is empty on the singular path, making the seller's n word-final.
theorem veto_iff (p : Port) :
    vetoN p = true ↔ p.family = .sale ∧ p.single = true := by
  rcases p with ⟨f,b⟩
  cases f <;> cases b <;>
    simp only [vetoN,interval,tail_eq,Option.any,reduceCtorEq,if_false,if_true,
      Bool.false_eq_true,SoundRestrictions.exactBoundaryVeto.iff_spec,
      SoundRestrictions.AtEdge,← ClusterChanges.sound_iff]
  all_goals simp [ClusterChanges.Keeps,ClusterChanges.propose] <;> decide

structure Decisions where
  proposedLoss : Bool
  barredLoss : Bool
  proposedRetro : Bool
  barredRetro : Bool
  deriving DecidableEq

def decisions (p : Port) : Decisions :=
  ⟨drop p,protect p,grantN p.family,vetoN p⟩

def emit (p : Port) (d : Decisions) : String :=
  let head := PastAgents.spell (stem p.family).dropLast
  let n := if d.proposedLoss && !d.barredLoss then ""
    else if d.proposedRetro && !d.barredRetro then "ṇ" else "n"
  head ++ n ++ Integration.Nasal.spell ((tail p).map Grammar.Phonemes.from126)

def finish (p : Port) := [(decisions p,emit p (decisions p))]

/-- Independent paradigm. The lexical right member determines the
permitted nasal only in the dual. -/
def Form (f : Family) (b : Bool) (w : String) :=
  match f,b with
  | .ritual,true => w = "somayājin"
  | .ritual,false => w = "somayājinau"
  | .sale,true => w = "somavikrayin"
  | .sale,false => w = "somavikrayiṇau"

def Grounds (p : Port) (d : Decisions) :=
  d.proposedLoss = p.single ∧ d.barredLoss = p.single ∧
  (d.proposedRetro = true ↔ p.family = .sale) ∧
  (d.barredRetro = true ↔ p.family = .sale ∧ p.single = true)

theorem audit (p : Port) (d : Decisions) : d = decisions p ↔ Grounds p d := by
  cases d
  rw [decisions,Decisions.mk.injEq,Grounds,← veto_iff,← source_iff]
  simp only [(survival p).1,(survival p).2,← Bool.eq_iff_iff]

theorem words (p : Port) (w : String) :
    w = emit p (decisions p) ↔ Form p.family p.single w := by
  simp only [emit,decisions,(survival p).1,(survival p).2,tail_eq,member,
    Bool.and_eq_true,Bool.not_eq_true,source_iff,show vetoN p = false ↔
      ¬ (p.family = .sale ∧ p.single = true) by rw [← veto_iff, Bool.not_eq_true]]
  rcases p with ⟨f,b⟩
  cases f <;> cases b <;> rfl

def Resolved (p : Port) (d : Decisions) (w : String) :=
  Grounds p d ∧ Form p.family p.single w

-- connects: Panini.Certified.WordEndings | Panini.Certified.SoundRestrictions | finish_iff | The saved n survives a second, independent retroflexion contest at the exposed boundary.
theorem finish_iff (p : Port) (d : Decisions) (w : String) :
    (d,w) ∈ finish p ↔ Resolved p d w := by
  simp only [finish,List.mem_singleton,Prod.mk.injEq,audit,words,Resolved]

def second : Pass Port Decisions String where
  accepts _ := True
  allows := Resolved
  run := finish
  checked := finish_iff
  progress p := iff_of_true trivial
    ⟨_,_,(finish_iff p _ _).mp (List.mem_singleton_self _)⟩

theorem feeds : first.Feeds second := fun _ _ _ _ => trivial

def grammar := first.chain second feeds

def Reading (x : Scene) (w : String) :=
  ∃ f b, Granted x f ∧ Called x b ∧ Form f b w

-- connects: Panini.Certified.RecurringActs | Panini.Certified.ClusterChanges | sound_complete | The rival soma roles lead through past-agent suffixation and address to distinct surviving n or ṇ in the dual.
-- connects: Panini.Whole.Address | Panini.Certified.SoundRestrictions | sound_complete | The call on the event's agent group determines whether a final n blocks the regular change across a-y-i.
theorem sound_complete (x : Scene) (w : String) :
    w ∈ grammar.outputs x ↔ Reading x w := by
  rw [grammar.realizes]
  change (∃ t : Family × Port × Decisions, Released x t.1 t.2.1 ∧
    Resolved t.2.1 t.2.2 w) ↔ _
  constructor
  · rintro ⟨⟨f,⟨g,b⟩,d⟩,⟨h,e,k⟩,_,q⟩
    change g = f at e
    subst g
    exact ⟨f,b,h,k,q⟩
  · rintro ⟨f,b,h,k,q⟩
    exact ⟨⟨f,⟨f,b⟩,decisions ⟨f,b⟩⟩,⟨h,rfl,k⟩,(audit _ _).mp rfl,q⟩

theorem progress (x : Scene) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  simp only [grammar.realizes]
  exact (grammar.progress x).trans exists_comm

theorem continues {x : Scene} {f : Family} {p : Port} (h : (f,p) ∈ first.run x) :
    ∃ d w, ((f,p,d),w) ∈ grammar.run x := first.continues second feeds h

/-- Read back the cause of an effective ṇ directly from the derivation.
No string comparison or assumption that a call succeeded is needed. -/
-- connects: Panini.Certified.RecurringActs | Panini.Certified.SoundRestrictions | changes_iff | Only a dual appeal to sellers admits a live ṇ proposal without its word-edge prohibition.
theorem changes_iff (x : Scene) :
    (∃ f p d w, ((f,p,d),w) ∈ grammar.run x ∧
      d.proposedRetro = true ∧ d.barredRetro = false) ↔
    Granted x .sale ∧ Called x false := by
  constructor
  · rintro ⟨f,p,d,w,h,hg,hv⟩
    have valid : Released x f p ∧ Resolved p d w := (grammar.checked ..).mp h
    obtain ⟨⟨gave,eq,heard⟩,⟨_,_,licensed,barred⟩,_⟩ := valid
    have sale := licensed.mp hg
    have dual : p.single = false := Bool.eq_false_iff.mpr fun s =>
      Bool.false_ne_true (hv.symm.trans (barred.mpr ⟨sale,s⟩))
    exact ⟨(eq.symm.trans sale) ▸ gave,dual ▸ heard⟩
  · rintro ⟨gave,heard⟩
    have start : (.sale,Port.mk .sale false) ∈ first.run x :=
      (released_iff ..).mpr ⟨gave,rfl,heard⟩
    obtain ⟨d,w,h⟩ := continues start
    have valid : Released x .sale ⟨.sale,false⟩ ∧ Resolved ⟨.sale,false⟩ d w :=
      (grammar.checked ..).mp h
    obtain ⟨_,⟨_,_,licensed,barred⟩,_⟩ := valid
    exact ⟨_,_,_,_,h,licensed.mpr rfl,
      Bool.eq_false_iff.mpr fun k => Bool.false_ne_true (barred.mp k).2⟩

theorem bound (x : Scene) : (grammar.run x).length ≤ 1 := by
  change ((openCall x).flatMap _).length ≤ 1
  unfold openCall
  dsimp only
  split <;> exact Nat.le_of_ble_eq_true rfl

def ritual : Scene := ⟨"yaj",false,.instrument,.agent,false,4,5,27,1,[(.call,27)]⟩
def seller : Scene := {ritual with root := "krī", vi := true, support := .object, censured := true}

theorem examples :
    grammar.outputs ritual = ["somayājin"] ∧
    grammar.outputs {ritual with count := 2} = ["somayājinau"] ∧
    grammar.outputs seller = ["somavikrayin"] ∧
    grammar.outputs {seller with count := 2} = ["somavikrayiṇau"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {ritual with ended := 5} = [] ∧
    grammar.outputs {ritual with support := .object} = [] ∧
    grammar.outputs {seller with reference := .object} = [] ∧
    grammar.outputs {seller with vi := false} = [] ∧
    grammar.outputs {seller with censured := false} = [] ∧
    grammar.outputs {seller with acts := [(.mention,27),(.call,28)]} = [] ∧
    grammar.outputs {seller with count := 3} = [] ∧
    ¬Reading seller "somavikrayiṇ" ∧
    ¬Reading {seller with count := 2} "somavikrayinau" ∧
    ¬Reading {ritual with count := 2} "somayājiṇau" := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · rw [← sound_complete,examples.2.2.1]
    decide
  · rw [← sound_complete,examples.2.2.2]
    decide
  · rw [← sound_complete,examples.2.1]
    decide

end Panini.Whole.PastKrt
