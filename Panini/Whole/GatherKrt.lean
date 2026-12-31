import Panini.Whole.ObjectsFromEvents
import Panini.Whole.Pass
import Panini.Certified.ClassMarkers
import Panini.Certified.Coordination
import Panini.Certified.KrtQualifications
import Panini.Certified.VerbAlternation
import Panini.Certified.Sandhi
import Panini.Grammar.Phonemes

/-!
# The thing brought and the agent of ā-hṛ

A single event analysis supplies rankings and reference effects. Resolve
karman, require a directed upapada link, and choose between marked aṇ
and ac. Carry the winning suffix into the grade competition and join the
nominal to āṅ. ObjectRoots.bringing starts from an object and requires
a successful a/ā merger. This pass starts before object designation and
also handles i/u before āṅ. KeeperTone's verbs and accent are outside it.

The object occurrence denotes the scene participant with the same ID.
The other occurrence is ā-hṛ with exactly this one preverb. Assume the
nominal's compound-ready IAST body, ordinary final short a, i or u and
a conventional agent reading when the syntactic and meaning tests pass.
Disposition means a characteristic inclination, independent of motive
for a particular act. Only the two suffixes in this competition enter.
No bare hṛ, other object grounds, exceptional first-member edits, other
hṛ prescriptions, feminine formation, pitch or outer inflection. The
output is a compound stem. The i/u examples test productive junctions,
without claiming lexical attestation of the resulting compounds.

Kāśikā on 3.2.11 contrasts puṣpāhara and phalāhara with bhārāhāra.
The Nyāsa drops the non-lifting restriction here. The 6.1.95 result
coincides with savarṇadīrgha at a + ā. We use the āṅ instruction.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.95.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
-/

namespace Panini.Whole.GatherKrt
open Certified

inductive Final where
  | a | i | u
  deriving DecidableEq

structure Noun where
  body : String
  last : Final
  deriving DecidableEq

def Noun.lemma (n : Noun) : String :=
  n.body ++ match n.last with | .a => "a" | .i => "i" | .u => "u"

structure Reading where
  scene : Batch.B015.Scene
  actor : Nat
  thing : Nat
  verb : Nat
  rank : Nat → Relations.Scale
  effects : List (Nat × Nat) := []
  usual : List Relations.Reference := []
  links : List (Nat × Nat)
  finite : List Nat := []
  noun : Noun
  meaning : AgentNouns.Meaning := .agent
  habitual : Bool

def event (x : Reading) : ObjectsFromEvents.Action :=
  {scene := x.scene, target := x.thing, token := x.verb,
   grounds := .effects .other x.actor x.rank x.effects x.usual}

def Object (x : Reading) :=
  x.thing ∈ x.scene.participants ∧ Relations.Principal x.scene x.actor ∧
  ((0 < x.rank x.actor x.thing ∧
      ∀ y ∈ x.scene.participants, x.rank x.actor y ≤ x.rank x.actor x.thing) ∨
   (x.rank x.actor x.thing = 0 ∧
      ObjectsFromEvents.Mimics x.thing x.effects x.usual))

def word (x : Reading) : ClassMarkers.Word := ⟨x.thing,x.noun.lemma,.second⟩

/-- The locative belongs to the rule's term. The label on the nominal
records its ordinary paraphrase case only. -/
def mention (x : Reading) : ClassMarkers.Environment :=
  ⟨⟨3,2,1⟩,x.verb,[⟨.seventh,if ObjectsFromEvents.offered (event x)
    then [word x] else []⟩],x.links,("upapada",word x)⟩

-- connects: Panini.Whole.ObjectsFromEvents | Panini.Certified.ClassMarkers | directed | The object of this event is the term's referent only on a directed dependency to the same verbal occurrence.
theorem directed (x : Reading) :
    ClassMarkers.designate (mention x) = true ↔ Object x ∧ (x.thing,x.verb) ∈ x.links := by
  have o : ObjectsFromEvents.offered (event x) = true ↔ Object x :=
    ObjectsFromEvents.offered_iff (event x)
  have sc : Obligation.AfterHeading ⟨3,2,1⟩ := (Obligation.inScope_iff _).mp rfl
  rw [ClassMarkers.exactUpapada.iff_spec]
  by_cases h : Object x <;> simp [ClassMarkers.Designate,mention,sc,o,h,word]

def frame (x : Reading) : AgentNouns.Frame :=
  {base := .root "hṛ", last := "ṛ", prep := ["ā"], word := x.noun.lemma,
   link := if ClassMarkers.designate (mention x) then .object else .absent,
   meaning := x.meaning, traits := if x.habitual then [.habitual] else []}

def ordinary (x : Reading) := KrtQualifications.objectAn (AgentNouns.attach (frame x) "aṇ")
def special (x : Reading) := AgentNouns.gather (AgentNouns.attach (frame x) "ac")

def Eligible (x : Reading) :=
  (Object x ∧ (x.thing,x.verb) ∈ x.links) ∧ x.meaning = .agent

-- connects: Panini.Certified.AgentNouns | Panini.Certified.KrtQualifications | offers | Both marked candidates refer to one object, preverb, root and agent reading. Only ac needs the dispositional sense.
theorem offers (x : Reading) :
    (ordinary x = true ↔ Eligible x) ∧
    (special x = true ↔ Eligible x ∧ x.habitual = true) := by
  have takes (a : String) : AgentNouns.Takes (AgentNouns.attach (frame x) a) a :=
    ⟨_,rfl,(AgentNouns.formation_iff _ _ _).mpr rfl⟩
  simp only [ordinary,special,KrtQualifications.exactObjectAn.iff_spec,
    KrtQualifications.ObjectAn,AgentNouns.exactGather.iff_spec,AgentNouns.GatherSpec,
    AgentNouns.Prefixed,takes,and_true]
  cases h : x.habitual <;>
    simp [AgentNouns.attach,frame,directed,Eligible,h,and_assoc,and_comm,and_left_comm]

inductive Affix where
  | an | ac
  deriving DecidableEq

def pick (x : Reading) : Affix := if special x then .ac else .an

def Wins (x : Reading) (k : Affix) :=
  (x.habitual = true ∧ k = .ac) ∨ (x.habitual = false ∧ k = .an)

theorem priority (x : Reading) (h : Eligible x) (k : Affix) :
    k = pick x ↔ Wins x k := by
  cases b : x.habitual <;> simp [pick,Wins,(offers x).2,h,b]

/-- A winning ac narrows a grant of the general construction. If even
the general grant fails there is no upapada edge for this construction. -/
def governor (x : Reading) : Coordination.Governor :=
  ⟨⟨⟨⟨x.thing,x.noun.lemma,none⟩,⟨x.verb,"ā-hṛ",none⟩,x.links⟩,x.finite⟩,
    if ordinary x then [(x.thing,x.verb)] else []⟩

def plan (x : Reading) := Coordination.Plan.join .tatpurusa [x.thing,x.verb]

def Domain (x : Reading) :=
  Eligible x ∧ x.thing ≠ x.verb ∧ x.thing ∉ x.finite ∧ x.verb ∉ x.finite

-- connects: Panini.Certified.KrtQualifications | Panini.Certified.Coordination | formation | A grant survives just for the ordered nonfinite pair. Reversed edges cannot license this grant.
theorem formation (x : Reading) (p : Coordination.Plan) :
    Coordination.regular ⟨governor x,p⟩ = true ↔ Domain x ∧ p = plan x := by
  have edge : (x.thing,x.verb) ∈ (governor x).upapadaOf ↔ Eligible x := by
    simp [governor,(offers x).1]
  rw [Coordination.exactUpapada.iff_spec]
  change (Coordination.Compatible (governor x).context ∧
    (x.thing,x.verb) ∈ (governor x).upapadaOf) ∧ p = plan x ↔ _
  rw [edge]
  constructor
  · rintro ⟨⟨⟨d,_,n,v⟩,e⟩,r⟩
    exact ⟨⟨e,d,n,v⟩,r⟩
  · rintro ⟨⟨e,d,n,v⟩,r⟩
    exact ⟨⟨⟨d,.inl e.1.2,n,v⟩,e⟩,r⟩

abbrev Piece := Noun × Affix

def first : Pass Reading Coordination.Plan Piece where
  accepts := Domain
  allows x p s := Domain x ∧ p = plan x ∧ s.1 = x.noun ∧ Wins x s.2
  run x := if Coordination.regular ⟨governor x,plan x⟩ then
    [(plan x,(x.noun,pick x))] else []
  checked := by
    rintro x p ⟨n,k⟩
    by_cases h : Domain x
    · simp [formation,h,priority x h.1]
    · simp [formation,h]
  progress := by
    intro x
    constructor
    · exact fun h => ⟨plan x,(x.noun,pick x),h,rfl,rfl,(priority x h.1 _).mp rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

/-! The grade check compares arbitrary proposed replacements of hṛ.
Both suffixes leave a. The c marker has no entry in the grade inventory.
The specific ṇ-conditioned instruction preempts the generic guṇa. -/
open VerbAlternation (Site Text)

def site (k : Affix) (g : Text) : Site :=
  {left := ['h'],trial := 'f',right := [],out := g,
   a := {cls := .ardha, text := ['a'], marks := if k = .an then [.nn] else []}}

def gradeTest (k : Affix) (g : Text) :=
  VerbAlternation.lastRun (site k g) ||
    (!VerbAlternation.marked (site k g).a && VerbAlternation.regularRun (site k g))

def Grade (k : Affix) (g : Text) :=
  (k = .an ∧ g = ['h','A','r']) ∨ (k = .ac ∧ g = ['h','a','r'])

theorem grade_iff (k : Affix) (g : Text) : gradeTest k g = true ↔ Grade k g := by
  simp only [gradeTest,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    VerbAlternation.exactLast.iff_spec,VerbAlternation.exactRegular.iff_spec,
    ← Bool.not_eq_true,VerbAlternation.marked_iff]
  cases k <;> simp [site,Grade,VerbAlternation.Last,VerbAlternation.Marked,
    VerbAlternation.RaisedSite,VerbAlternation.Raised,VerbAlternation.Regular,
    VerbAlternation.Free,VerbAlternation.Verbal,VerbAlternation.Graded,VerbAlternation.Guna]

open Sandhi (Letter basic aa)

def vowel : Final → Sound
  | .a => .a | .i => .i | .u => .u

def junction (v : Final) (z : List Letter) : Sandhi.Context :=
  {w := ⟨basic (vowel v),aa,true,z⟩,padaEnd := true,right := .ang}

def meets (v : Final) (z : List Letter) :=
  Sandhi.followingOm (junction v z) || Sandhi.beforeVowel Sandhi.yan (junction v z).w

def Contact (v : Final) (z : List Letter) :=
  (v = .a ∧ z = [aa]) ∨ (v = .i ∧ z = [basic .y,aa]) ∨
  (v = .u ∧ z = [basic .v,aa])

theorem meets_iff (v : Final) (z : List Letter) : meets v z = true ↔ Contact v z := by
  have vowelAA : Sandhi.Ac aa := .inr (.inl (.head _))
  simp only [meets,Bool.or_eq_true,Sandhi.exactOm.iff_spec,Sandhi.exactGlide.iff_spec,
    Sandhi.FollowingOm,Sandhi.BeforeVowel,junction,vowelAA,Sandhi.A,Sandhi.MapsTo,
    Sandhi.yanRows]
  cases v <;> simp [Contact,vowel,basic,Letter.base,Batch.B126.Phone.radical]

abbrev Changes := Text × List Letter

def check (s : Piece) (d : Changes) := gradeTest s.2 d.1 && meets s.1.last d.2

/-- Produce a grade and a replacement window. The validator above can
also judge arbitrary rival spellings at each site. -/
def change (s : Piece) : Changes :=
  let g := if VerbAlternation.lastRun (site s.2 ['h','A','r']) then
    VerbAlternation.vrddhi 'f' else Batch.B175.guna 'f'
  let z := if Sandhi.followingOm (junction s.1.last [aa]) then [aa]
    else (Sandhi.yan (vowel s.1.last)).getD [] ++ [aa]
  ('h' :: g,z)

def Correct (s : Piece) (d : Changes) := Grade s.2 d.1 ∧ Contact s.1.last d.2

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.Sandhi | local_iff | The marked suffix fixes the grade and the preserved nominal fixes the span before āṅ. Every accepted output at both sites equals the computed pair.
theorem local_iff (s : Piece) (d : Changes) :
    (check s d = true ↔ Correct s d) ∧ (Correct s d ↔ d = change s) := by
  constructor
  · simp only [check,Bool.and_eq_true,grade_iff,meets_iff,Correct]
  · rcases s with ⟨⟨b,v⟩,k⟩
    rcases d with ⟨g,z⟩
    cases v <;> cases k <;> simp [Correct,Grade,Contact,change,Prod.mk.injEq] <;> rfl

def showLetter : Letter → String
  | .ordinary .aa => "ā"
  | .ordinary (.p .y) => "y"
  | .ordinary (.p .v) => "v"
  | _ => ""

def render (s : Piece) (d : Changes) : String :=
  s.1.body ++ String.join (d.2.map showLetter) ++
    (Grammar.Phonemes.slpToIAST? (String.mk d.1)).getD "" ++ "a"

def front (n : Noun) : String :=
  n.body ++ match n.last with | .a => "ā" | .i => "yā" | .u => "vā"

def right : Affix → String
  | .an => "hāra" | .ac => "hara"

theorem spell (s : Piece) :
    render s (change s) = front s.1 ++ right s.2 := by
  rcases s with ⟨⟨b,v⟩,k⟩
  cases v <;> cases k <;> simp only [render,front,String.append_assoc] <;> rfl

def finish : Pass Piece Changes String where
  accepts _ := True
  allows s d w := Correct s d ∧ w = front s.1 ++ right s.2
  run s := if check s (change s) then [(change s,render s (change s))] else []
  checked := by
    intro s d w
    have valid := (local_iff s (change s)).1.mpr ((local_iff s _).2.mpr rfl)
    simp [valid,spell,(local_iff s d).2]
  progress := by
    intro s
    exact iff_of_true trivial ⟨change s,_,(local_iff s _).2.mpr rfl,rfl⟩

theorem feeds : first.Feeds finish := fun _ _ _ _ => trivial

def grammar := first.chain finish feeds

-- connects: Panini.Certified.AgentNouns | Panini.Certified.VerbAlternation | run_iff | The disposition that wins ac must use guṇa even though aṇ was eligible. Both steps retain the very same governed noun.
theorem run_iff (x : Reading) (p : Coordination.Plan) (s : Piece) (d : Changes) (w : String) :
    ((p,s,d),w) ∈ grammar.run x ↔
      (Domain x ∧ p = plan x ∧ s.1 = x.noun ∧ Wins x s.2) ∧
      Correct s d ∧ w = front s.1 ++ right s.2 :=
  grammar.checked x (p,s,d) w

def ReadingOf (x : Reading) (w : String) :=
  Domain x ∧ ((x.habitual = true ∧ w = front x.noun ++ "hara") ∨
               (x.habitual = false ∧ w = front x.noun ++ "hāra"))

theorem words_iff (x : Reading) (w : String) :
    w ∈ grammar.outputs x ↔ ReadingOf x w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨p,s,d⟩,h⟩
    obtain ⟨⟨dom,_,n,k⟩,_,out⟩ := (run_iff x p s d w).mp ((grammar.checked ..).mpr h)
    refine ⟨dom,?_⟩
    rw [n] at out
    rcases k with ⟨b,k⟩|⟨b,k⟩
    · rw [k] at out
      exact .inl ⟨b,out⟩
    · rw [k] at out
      exact .inr ⟨b,out⟩
  · rintro ⟨dom,h⟩
    have emit (k : Affix) (wins : Wins x k) (out : w = front x.noun ++ right k) :
        ∃ t, grammar.allows x t w :=
      ⟨(plan x,(x.noun,k),change (x.noun,k)),⟨dom,rfl,rfl,wins⟩,
        (local_iff (x.noun,k) _).2.mpr rfl,out⟩
    rcases h with ⟨b,w⟩|⟨b,w⟩
    · exact emit .ac (.inl ⟨b,rfl⟩) w
    · exact emit .an (.inr ⟨b,rfl⟩) w

theorem progress (x : Reading) : Domain x ↔ grammar.run x ≠ [] :=
  grammar.productive x

theorem continues {x p s} (h : (p,s) ∈ first.run x) :
    ∃ d w, ((p,s,d),w) ∈ grammar.run x := Pass.continues first finish feeds h

/-- Two total passes. The event tests traverse finite evidence and
neither pass can emit more than one path. -/
theorem bound (x : Reading) : (grammar.run x).length ≤ 1 := by
  simp only [grammar,Pass.chain,first,finish]
  split
  · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    split <;> simp
  · simp

theorem contrast (x : Reading) (w : String) :
    w ∈ grammar.outputs {x with habitual := true} →
    w ∉ grammar.outputs {x with habitual := false} := by
  simp only [words_iff,ReadingOf,Bool.true_eq_false,Bool.false_eq_true,
    false_and,true_and,or_false,false_or]
  rintro ⟨_,rfl⟩ ⟨_,bad⟩
  have eq := congrArg String.data bad
  simp only [String.data_append,List.append_cancel_left_eq] at eq
  exact (by decide : "hara".data ≠ "hāra".data) eq

def trial (n : Noun) (b : Bool) : Reading :=
  {scene := {participants := [1,2,3],controls := [(1,2),(1,3)]},
   actor := 1,thing := 2,verb := 4,rank := fun _ y => if y = 2 then 3 else 1,
   links := [(2,4)],noun := n,habitual := b}

def fruit := trial ⟨"phal",.a⟩ true

def incidental (e : Nat) : Reading :=
  {fruit with
    rank := fun _ _ => 0
    effects := [(2,e)]
    usual := [⟨[6,7],fun y => if y = 6 then 2 else 1,[(6,8),(7,9)]⟩]}

theorem witnesses :
    grammar.outputs fruit = ["phalāhara"] ∧
    grammar.outputs (trial ⟨"puṣp",.a⟩ true) = ["puṣpāhara"] ∧
    grammar.outputs (trial ⟨"bhār",.a⟩ false) = ["bhārāhāra"] ∧
    grammar.outputs (trial ⟨"dadh",.i⟩ true) = ["dadhyāhara"] ∧
    grammar.outputs (trial ⟨"madh",.u⟩ false) = ["madhvāhāra"] ∧
    grammar.outputs (trial ⟨"madh",.u⟩ true) = ["madhvāhara"] ∧
    grammar.outputs (incidental 8) = ["phalāhara"] := by
  decide +kernel

theorem controls :
    grammar.outputs (incidental 9) = [] ∧
    grammar.outputs {fruit with rank := fun _ y => y} = [] ∧
    grammar.outputs {fruit with links := [(4,2)]} = [] ∧
    grammar.outputs {fruit with finite := [4]} = [] ∧
    grammar.outputs {fruit with meaning := .action} = [] ∧
    gradeTest .an ['h','a','r'] = false ∧
    gradeTest .ac ['h','A','r'] = false ∧
    meets .u [basic .y,aa] = false := by
  decide +kernel

end Panini.Whole.GatherKrt
