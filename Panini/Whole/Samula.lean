import Panini.Certified.Nonfinite
import Panini.Certified.Absolutives
import Panini.Whole.ObjectsFromEvents
import Panini.Derivation.NamulObjects

/-!
# A single action with an object and a repeated verb, 3.4.34–36 and 46

The [Kāśikā on III.4](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/)
continues karman in all three rules, pairs the triples in 36 in order,
and names 34 as the beginning of the group in 46. Compare the
[Padamañjarī on 34, 36 and 37](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः)
on one agent, two descriptions of one action, and taking a living thing
alive. We impose no before/after relation. The object analysis follows
[1.4.49–50 and 54](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/)
and the unexpressed accusative path of ObjectsFromEvents.

Inputs are the speaker's event analysis, possible object readings of
particular participants (IAST combining stems with an internal number),
a finite list of possible bare verb entries and an independently supplied
accompanying use. The five root families are closed, entry IDs are open.
Effects and reference situations concern this action type. We consider
the ordinary, overt, action-denoting construction, without separate
secondary-object, instrument or comparison proposals. This describes
one route through case assignment, not a ban on other uses of these words.
Output is the compound in isolation. No finite inflection, pitch or
external sandhi is inferred. Duplicate input readings may repeat results.
-/
namespace Panini.Whole.Samula

open Batch Certified Derivation

inductive Root where
  | kas | pis | han | kr | grah
  deriving DecidableEq

structure Key where
  root : Root
  entry : Nat
  deriving DecidableEq

structure Use where
  key : Key
  agent : Nat
  event : Nat
  deriving DecidableEq

structure Noun where
  who : Nat
  stem : String
  number : B063.Count := .sg
  deriving DecidableEq

structure Context where
  scene : B015.Scene
  event : Nat
  agent : Nat
  rank : Nat → Relations.Scale
  actual : List (Nat × Nat) := []
  usual : List Relations.Reference := []
  marks : List CaseAssignment.Expression := []
  nouns : List Noun
  entries : List Key
  main : Option Use

/-! The event, agent and nominal IDs here are reused below. The role is
computed from the scene before the suffix test may use it. -/
def action (c : Context) (x : Noun) : ObjectsFromEvents.Action :=
  {scene := c.scene, token := c.event, target := x.who, marks := c.marks,
   grounds := .effects .other c.agent c.rank c.actual c.usual}

def accusative (c : Context) (x : Noun) : Bool :=
  ObjectsFromEvents.policy.rule.accept (Cases.canonical (action c x) x.number .acc)

def ObjectReading (c : Context) (x : Noun) : Prop :=
  x.who ∈ c.scene.participants ∧ Relations.Principal c.scene c.agent ∧
  ((0 < c.rank c.agent x.who ∧
      ∀ y ∈ c.scene.participants, c.rank c.agent y ≤ c.rank c.agent x.who) ∨
   (c.rank c.agent x.who = 0 ∧ ObjectsFromEvents.Mimics x.who c.actual c.usual)) ∧
  CaseAssignment.Unexpressed ⟨⟨c.event,x.who,.object⟩,c.marks⟩

theorem object_iff (c : Context) (x : Noun) :
    accusative c x = true ↔ ObjectReading c x := by
  rw [accusative,ObjectsFromEvents.policy.rule.agrees,ObjectsFromEvents.policy.correct]
  change ObjectsFromEvents.Supported (action c x) ∧
    Objects.Allowed (ObjectsFromEvents.act (action c x)) .acc ↔ _
  simp [ObjectsFromEvents.Supported,ObjectsFromEvents.act,action,ObjectReading,
    Objects.Allowed,CaseAssignment.ObjectIn,Objects.Omitted,and_assoc]

def Root.code : Root → Nonfinite.Root
  | .kas => .kash
  | .pis => .pish
  | .han => .han
  | .kr => .krny
  | .grah => .grah

def Root.rule : Root → Nat
  | .kas => 34
  | .pis => 35
  | .han | .kr | .grah => 36

def Matches (c : Context) (k : Key) : Prop :=
  c.main = some ⟨k,c.agent,c.event⟩

def proposal (c : Context) (x : Noun) (k : Key) : Nonfinite.Echo :=
  let i : Nonfinite.Input := {root := k.root.code,out := .defer}
  {q := {i := {i with out := .build (Nonfinite.attach i .namul)},
         role := .object,lemma := x.stem,word := x.stem,after := x.stem},
   entry := k.entry,agent := c.agent,event := c.event,
   main := c.main.map (fun u => (u.key.root.code,u.key.entry)),
   mainAgent := (c.main.map Use.agent).getD 0,mainEvent := (c.main.map Use.event).getD 0}

private theorem code_eq (r s : Root) : r.code = s.code ↔ r = s := by
  cases r <;> cases s <;> simp [Root.code]

theorem linked_iff (c : Context) (x : Noun) (k : Key) :
    Nonfinite.Linked (proposal c x k) .object ↔ Matches c k := by
  rcases k with ⟨r,i⟩
  cases h : c.main with
  | none => simp [Nonfinite.Linked,proposal,h,Matches]
  | some u =>
    rcases u with ⟨⟨s,j⟩,a,e⟩
    simp [Nonfinite.Linked,proposal,h,Matches,Nonfinite.Controlled,
      Nonfinite.Takes,Nonfinite.Form,Nonfinite.attach,code_eq,and_assoc,eq_comm]

/-! Transfer the actual marked chain. Absolutives has dedicated keys
for three of these roots. The two other families occupy disjoint parity
classes in its generic key. Only the five codes above enter this bridge. -/
private def verb (r : Nonfinite.Root) (i : Nat) : Absolutives.Verb :=
  match r with
  | .kash => ⟨.other,2*i,[]⟩
  | .pish => ⟨.other,2*i+1,[]⟩
  | .han => ⟨.han,i,[]⟩
  | .krny => ⟨.krny,i,[]⟩
  | .grah => ⟨.grah,i,[]⟩
  | _ => ⟨.other,i,[]⟩

theorem address_iff (r s : Root) (i j : Nat) :
    ((verb r.code i).key = (verb s.code j).key ∧
      (verb r.code i).index = (verb s.code j).index) ↔ r = s ∧ i = j := by
  cases r <;> cases s <;> simp [verb,Root.code] <;> omega

private def history (n : Nat) (p : Nonfinite.Echo) : Absolutives.Source :=
  let word : List Absolutives.Piece := match p.q.i.out with
    | .build [.base r,.affix .namul] =>
      let v := verb r p.entry
      [.dhatu v.key v.index,.krt .namul]
    | _ => []
  let cand : Absolutives.Candidate :=
    {verb := verb p.q.i.root p.entry,word,
     meaning := if p.q.i.sense == .action then .action else .other}
  let main := p.main.map fun b =>
    Absolutives.Occurrence.mk (verb b.1 b.2) p.mainAgent p.mainEvent
  ⟨⟨cand,p.agent,p.event,main⟩,3,4,n⟩

def source (c : Context) (x : Noun) (k : Key) (n : Nat) :=
  history n (proposal c x k)

theorem preserves (c : Context) (x : Noun) (k : Key) (n : Nat) :
    Absolutives.Takes (source c x k n).p.c .namul := by
  rcases k with ⟨r,i⟩
  cases r <;> exact ⟨rfl,rfl⟩

private theorem accompanying (c : Context) (x : Noun) (k : Key) (n : Nat) :
    Absolutives.Echo (source c x k n).p ↔ Matches c k := by
  rcases k with ⟨r,i⟩
  cases h : c.main with
  | none => simp [Absolutives.Echo,source,history,proposal,h,Matches]
  | some u =>
    rcases u with ⟨⟨s,j⟩,a,e⟩
    simp [Absolutives.Echo,source,history,proposal,h,Matches]
    rw [← and_assoc (a := (verb s.code j).key = (verb r.code i).key),address_iff]

/-- An origin from outside the twelve-rule group cannot be used here.
The generator below supplies only the actual origin in 34–36. -/
theorem scope_iff (c : Context) (x : Noun) (k : Key) (n : Nat) :
    Absolutives.correspondence (source c x k n) = true ↔
      34 ≤ n ∧ n ≤ 45 ∧ Matches c k := by
  rw [Absolutives.exactCorrespondence.iff_spec,Absolutives.CorrespondenceSpec,
    accompanying, and_iff_right (preserves c x k n)]
  exact ⟨fun h => h.2.2,fun h => ⟨rfl,rfl,h⟩⟩

def Family (w : String) : Root → Prop
  | .kas => w = "nimūla" ∨ w = "samūla"
  | .pis => w = "śuṣka" ∨ w = "cūrṇa" ∨ w = "rūkṣa"
  | .han => w = "samūla"
  | .kr => w = "akṛta"
  | .grah => w = "jīva"

def introduce (c : Context) (x : Noun) (k : Key) : Bool :=
  let p := proposal c x k
  match k.root with
  | .kas => Nonfinite.uproot p
  | .pis => Nonfinite.grindDry p
  | .han | .kr | .grah => Nonfinite.matchObjects p

theorem introduce_iff (c : Context) (x : Noun) (k : Key) :
    introduce c x k = true ↔ Family x.stem k.root ∧ Matches c k := by
  cases h : k.root <;>
    simp only [introduce,h,Nonfinite.exactUproot.iff_spec,Nonfinite.exactGrind.iff_spec,
      Nonfinite.exactMatch.iff_spec,Nonfinite.UprootSpec,Nonfinite.GrindSpec,
      Nonfinite.MatchSpec,linked_iff] <;>
    simp [proposal,h,Root.code,Family]

def eligible (c : Context) (x : Noun) (k : Key) :=
  accusative c x && introduce c x k &&
    Absolutives.correspondence (source c x k k.root.rule)

theorem eligible_iff (c : Context) (x : Noun) (k : Key) :
    eligible c x k = true ↔ ObjectReading c x ∧ Family x.stem k.root ∧ Matches c k := by
  have range : 34 ≤ k.root.rule ∧ k.root.rule ≤ 45 := by
    cases k.root <;> decide
  simp [eligible,object_iff,introduce_iff,scope_iff,range.1,range.2,and_assoc]

/-! Only after agreement of the full lexical addresses and of the two
event descriptions do we project to the coarser spelling interface.
NamulObjects derives the compound with internal sup loss, marker
stripping, grading, and the further treatment of han. -/
def Root.base : Root → NamulObjects.Root
  | .kas => .scrape
  | .pis => .grind
  | .han => .strike
  | .kr => .make
  | .grah => .grasp

def number : B063.Count → B031.Num
  | .sg => .sg
  | .du => .du
  | .pl => .pl

def spell (c : Context) (x : Noun) (k : Key) :=
  NamulObjects.derive .object x.stem k.root.base
    (c.main.map fun u => u.key.root.base.verb) (number x.number)

def right : Root → String
  | .kas => "kāṣam"
  | .pis => "peṣam"
  | .han => "ghātam"
  | .kr => "kāram"
  | .grah => "grāham"

theorem realization (c : Context) (x : Noun) (k : Key)
    (f : Family x.stem k.root) (m : Matches c k) :
    spell c x k = [x.stem ++ right k.root] := by
  unfold Matches at m
  have next : c.main.map (fun u => u.key.root.base.verb) = some k.root.base.verb := by
    rw [m]
    rfl
  rw [spell,NamulObjects.render,next]
  cases h : k.root <;> simp only [h,Family] at f
  · rcases f with a | a <;> rw [a] <;> rfl
  · rcases f with a | a | a <;> rw [a] <;> rfl
  all_goals rw [f] <;> rfl

/-- The internal analysis retains both the object token and the verb
entry even when the two are indistinguishable by their spelling. -/
structure Reading where
  noun : Noun
  key : Key
  origin : Nat
  word : String
  deriving DecidableEq

def step (c : Context) (x : Noun) (k : Key) : Option Reading :=
  if eligible c x k then
    (spell c x k).head?.map fun w => ⟨x,k,k.root.rule,w⟩
  else none

theorem step_iff (c : Context) (x : Noun) (k : Key) (r : Reading) :
    step c x k = some r ↔ ObjectReading c x ∧ Family x.stem k.root ∧ Matches c k ∧
      r = ⟨x,k,k.root.rule,x.stem ++ right k.root⟩ := by
  unfold step
  split
  · rename_i h
    obtain ⟨o,f,m⟩ := (eligible_iff c x k).mp h
    rw [realization c x k f m]
    simp [o,f,m,eq_comm]
  · rename_i h
    rw [eligible_iff] at h
    exact ⟨by simp,fun d => (h ⟨d.1,d.2.1,d.2.2.1⟩).elim⟩

def run (c : Context) : List Reading :=
  c.nouns.flatMap fun x => c.entries.filterMap (step c x)

def Evidence (c : Context) (r : Reading) : Prop :=
  r.noun ∈ c.nouns ∧ r.key ∈ c.entries ∧ ObjectReading c r.noun ∧
    Family r.noun.stem r.key.root ∧ Matches c r.key ∧ r.origin = r.key.root.rule ∧
    r.word = r.noun.stem ++ right r.key.root

-- connects: Panini.Whole.ObjectsFromEvents | Panini.Certified.Nonfinite | complete | The same participant and agent pass from the event to the object proposal and its marked suffix.
-- connects: Panini.Certified.Absolutives | Panini.Derivation.NamulObjects | complete | An accompanying lexical address and its action are checked before compound realization.
theorem complete (c : Context) (r : Reading) : r ∈ run c ↔ Evidence c r := by
  simp only [run,List.mem_flatMap,List.mem_filterMap,step_iff]
  constructor
  · rintro ⟨x,hx,k,hk,o,f,m,rfl⟩
    exact ⟨hx,hk,o,f,m,rfl,rfl⟩
  · rintro ⟨hx,hk,o,f,m,a,b⟩
    exact ⟨r.noun,hx,r.key,hk,o,f,m,by rw [← a,← b]⟩

/-- All traversals are structural over finite inputs. Each candidate
pair is tried once, with at most one completed reading per occurrence. -/
theorem bound (c : Context) :
    (run c).length ≤ c.nouns.length * c.entries.length := by
  unfold run
  induction c.nouns with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (List.length_filterMap_le _ _)

/-- Even though samūla occurs in two lists, one accompanying occurrence
fixes a single lexical address and source across all successful readings. -/
theorem one_source {c : Context} {r s : Reading} (a : r ∈ run c) (b : s ∈ run c) :
    r.key = s.key ∧ r.origin = s.origin := by
  obtain ⟨_,_,_,_,m,o,_⟩ := (complete _ _).mp a
  obtain ⟨_,_,_,_,n,p,_⟩ := (complete _ _).mp b
  have eq := congrArg Use.key (Option.some.inj (m.symm.trans n))
  change r.key = s.key at eq
  exact ⟨eq,by rw [o,p,eq]⟩

theorem samula_iff (c : Context) (x : Noun) (k : Key) (n : Nat) (w : String)
    (s : x.stem = "samūla") :
    ⟨x,k,n,w⟩ ∈ run c ↔
      x ∈ c.nouns ∧ k ∈ c.entries ∧ ObjectReading c x ∧ Matches c k ∧
      ((k.root = .kas ∧ n = 34 ∧ w = "samūlakāṣam") ∨
       (k.root = .han ∧ n = 36 ∧ w = "samūlaghātam")) := by
  rw [complete]
  cases h : k.root <;> simp [Evidence,h,s,Family,Root.rule,right]

private def sample (w : String) (r : Root) : Context :=
  {scene := {participants := [1,2,3],controls := [(1,2),(1,3)]},
   event := 9,agent := 1,rank := fun _ y => if y = 2 then 3 else 1,
   nouns := [⟨2,w,.sg⟩],entries := [⟨r,7⟩],main := some ⟨⟨r,7⟩,1,9⟩}

def words (c : Context) := (run c).map Reading.word

theorem examples :
    words (sample "nimūla" .kas) = ["nimūlakāṣam"] ∧
    words (sample "samūla" .kas) = ["samūlakāṣam"] ∧
    words (sample "śuṣka" .pis) = ["śuṣkapeṣam"] ∧
    words (sample "cūrṇa" .pis) = ["cūrṇapeṣam"] ∧
    words (sample "rūkṣa" .pis) = ["rūkṣapeṣam"] ∧
    words (sample "samūla" .han) = ["samūlaghātam"] ∧
    words (sample "akṛta" .kr) = ["akṛtakāram"] ∧
    words (sample "jīva" .grah) = ["jīvagrāham"] := by decide

theorem controls :
    let c := sample "samūla" .kas
    words {c with entries := [⟨.han,7⟩,⟨.kas,7⟩,⟨.kas,8⟩]} = ["samūlakāṣam"] ∧
    run {c with main := none} = [] ∧
    run {c with main := some ⟨⟨.han,7⟩,1,9⟩} = [] ∧
    run {c with main := some ⟨⟨.kas,8⟩,1,9⟩} = [] ∧
    run {c with main := some ⟨⟨.kas,7⟩,3,9⟩} = [] ∧
    run {c with main := some ⟨⟨.kas,7⟩,1,10⟩} = [] ∧
    run {c with nouns := [⟨3,"samūla",.sg⟩]} = [] ∧
    run {c with marks := [⟨⟨9,2,.object⟩,some .krt⟩]} = [] ∧
    words {c with marks := [⟨⟨10,2,.object⟩,some .krt⟩]} = ["samūlakāṣam"] ∧
    run (sample "jīva" .han) = [] ∧ run (sample "akṛta" .grah) = [] ∧
    run (sample "samūla" .kr) = [] := by decide

theorem effects :
    let c := {(sample "cūrṇa" .pis) with
      rank := fun _ _ => 0,actual := [(2,8)],usual := [⟨[3],fun _ => 1,[(3,8)]⟩]}
    words c = ["cūrṇapeṣam"] ∧ run {c with actual := [(2,7)]} = [] := by decide

end Panini.Whole.Samula
