import Panini.Whole.ActionGhan
import Panini.Whole.ActionName
import Panini.Certified.RootGrades

/-!
# The two consonants that distinguish prayājena from prayāgeṇa

Take one preceding pra or anu construed with yaj. Supply the particle's
links and sense, a resolved denotation (the action or a particular
participant and its role), complete naming records for this use,
immediate constituent links and the identities of sacrifices. Naming a
nonagent in this context follows Nyāsa 7.3.62 and the strict scope of
ActionNames. The source does not specify which nonagent role, so the
role is supplied. Take an action reading only outside a component name.
These two ghañ headings are the entire affix search here. The ac and ap
labels are controls for identical audible residues.

Kāśikā 7.3.62 illustrates prayājāḥ, anuyājāḥ and contrasts prayāgaḥ,
anuyāgaḥ. Nyāsa there explicitly cites 3.3.19 for the two ritual names.
The instrumental singular forms below are predictions. No inference
of a role from the four illustrations is intended.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.62.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.52.htm

Assume ordinary gati composition with the kṛdanta, before the external
ending. Use the masculine instrumental singular independently of the
internal role. The ending nasal in ina is in the inflection, outside
the kṛt. Both heads have two vowels. Only the velar outcome can make
retroflexion compulsory, and only with a trigger in the first member.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.13.htm

ActionGhan stops before prefix contact for five vowel-final roots.
ActionName has a root-internal r in grah. Here the final stop of yaj
itself determines whether r of pra has a path to the inflection. Exclude
other preverbs, other kṛts, further compounds, Vedic alternants, pitch,
external junction and other case cells.
-/

namespace Panini.Whole.RitualGrade
open Certified
open ActionGhan (Ending)

inductive Left where
  | pra | anu
  deriving DecidableEq

def Left.text : Left → String
  | .pra => "pra" | .anu => "anu"

def Left.entry : Left → ActionNouns.Preverb
  | .pra => .pra | .anu => .anu

def Left.prior : Left → RootGrades.Prior
  | .pra => .pra | .anu => .anu

structure Input where
  left : Left
  event : Nat
  related : List Nat
  use : Batch.B017.Frame := .other
  reference : Particles.Reference := .nonSubstantial
  participant : Option (Nat × ActionNouns.Role) := none
  names : List (Nat × Nat) := []
  constituents : List (Nat × Nat) := []
  sacrifices : List Nat := []

def verb (x : Input) : Particles.Action := ⟨x.event,.other "yaj",false⟩
def token (x : Input) : Stack.Token := ⟨x.left.text,x.use,x.reference,x.related⟩

def focus (x : Input) := (x.participant.map Prod.fst).getD x.event

def Part (x : Input) :=
  ∃ rite ∈ x.sacrifices, rite ≠ focus x ∧ (focus x,rite) ∈ x.constituents

def component (x : Input) :=
  x.sacrifices.any fun r => r != focus x && x.constituents.contains (focus x,r)

theorem part_iff (x : Input) : component x = true ↔ Part x := by
  simp [component,Part,List.any_eq_true]

def Named (x : Input) :=
  ∃ i r, x.participant = some (i,r) ∧ (x.event,i) ∈ x.names ∧ r ≠ .agent

def Domain (x : Input) :=
  Stack.Prefix (verb x) true (token x) ∧
    ((x.participant = none ∧ ¬ Part x) ∨ Named x)

def meaning (x : Input) : ActionNouns.Meaning :=
  match x.participant with
  | none => .action
  | some (i,r) => .participant r (x.names.contains (x.event,i))

def proposal (x : Input) (a : Ending) : ActionNouns.Query :=
  let ps := [x.left.entry]
  ⟨{key := "yaj",sounds := "yaj",preverbs := ps,meaning := meaning x},
   ps,"yaj",a.code⟩

def issue (x : Input) (a : Ending) :=
  let q := proposal x a
  Stack.bit (verb x) true (token x) &&
    ((!component x && ActionNouns.action q) || ActionNames.nonagentGrant (.grant q))

-- connects: Panini.Whole.StackForced | Panini.Certified.ActionNames | issue_iff | A participant name only enters this prefixed ghañ derivation when the preverb governs the same event as its naming record.
theorem issue_iff (x : Input) (a : Ending) :
    issue x a = true ↔ Domain x ∧ a = .ghan := by
  have n : ActionNames.Nonagent (meaning x) ↔ Named x := by
    rw [← ActionNames.participant_iff]
    cases h : x.participant with
    | none => simp [meaning,h,ActionNames.participant,Named]
    | some t =>
      rcases t with ⟨i,r⟩
      simp [meaning,h,ActionNames.participant,Named,and_assoc]
  have act : meaning x = .action ↔ x.participant = none := by
    cases h : x.participant <;> simp [meaning,h]
  have grant : a.code = .ghan ↔ a = .ghan := by cases a <;> decide
  simp only [issue,Bool.and_eq_true,Bool.or_eq_true,
    Stack.bit_iff (verb x) true (token x) (by simp [verb]),
    Bool.not_eq_true',← Bool.not_eq_true,part_iff,ActionNouns.exactAction.iff_spec,
    ActionNames.exactNonagent.iff_spec,ActionNames.NonagentReading,ActionNouns.Event,
    ActionNouns.Gives,ActionNouns.Result,proposal,act,n,grant,true_and,Domain]
  constructor
  · rintro ⟨z,⟨h,k,g⟩ | ⟨h,g⟩⟩
    · exact ⟨⟨z,.inl ⟨k,h⟩⟩,g⟩
    · exact ⟨⟨z,.inr h⟩,g⟩
  · rintro ⟨⟨z,⟨k,h⟩ | h⟩,g⟩
    · exact ⟨z,.inl ⟨h,k,g⟩⟩
    · exact ⟨z,.inr ⟨h,g⟩⟩

/-! The original ghañ record is read twice. Its ñ conditions the
penultimate grade. Its gh triggers the otherwise regular j → g. -/

def site (a : Ending) : VerbAlternation.Site :=
  {left := ['y'],trial := 'a',right := ['j'],a := ActionGhan.suffix a,out := ['y','A','j']}

def graded (a : Ending) :=
  if VerbAlternation.penultRun (site a) then (site a).out else "yaj".toList

def tag (a : Ending) : RootGrades.Suffix :=
  if (Derivation.Markers.deleted (ActionGhan.log a)).contains ActionGhan.gh
  then .ghan else .other

-- connects: Panini.Whole.ActionGhan | Panini.Certified.VerbAlternation | marker_effect | The earlier marker log determines the grade at the penultimate vowel before the final stop is exposed to the second marker.
theorem marker_effect (a : Ending) :
    graded a = (if a = .ghan then ['y','A','j'] else ['y','a','j']) ∧
    (ActionGhan.suffix a).text = ['a'] ∧
    tag a = (if a = .ghan then .ghan else .other) := by
  obtain ⟨_,_,_,_,heard,marked⟩ := ActionGhan.markers a
  refine ⟨?_,heard,by cases a <;> rfl⟩
  have raised : VerbAlternation.penultRun (site a) = true ↔ a = .ghan := by
    rw [VerbAlternation.exactPenult.iff_spec]
    simp [VerbAlternation.Penult,site,marked]
  simp only [graded,raised]
  split <;> rfl

def regular (a : Ending) : RootGrades.Edge :=
  let r := graded a
  ⟨r.dropLast,r.getLast?.getD '?',tag a,r.dropLast ++ ['g']⟩

def fixed (x : Input) (a : Ending) : RootGrades.Named :=
  ⟨.yaj,x.left.prior,tag a,if component x then .ritualPart else .other,
    graded a ++ (ActionGhan.suffix a).text⟩

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.RootGrades | priority | Both proposals see the same raised vowel. Only the constituent reading protects j against the live ghit substitution.
theorem priority (x : Input) :
    RootGrades.velarRun (regular .ghan) = true ∧
    (RootGrades.ritualRun (fixed x .ghan) = true ↔ Part x) := by
  obtain ⟨g,h,t⟩ := marker_effect .ghan
  have pre : x.left.prior = .pra ∨ x.left.prior = .anu ∨
      x.left.prior = .ni ∨ x.left.prior = .different := by cases x.left <;> decide
  rw [RootGrades.exactVelar.iff_spec,RootGrades.exactRitual.iff_spec]
  refine ⟨?_,?_⟩
  · simp only [regular,g,t,if_true]
    exact ⟨.inl rfl,.inr ⟨rfl,rfl⟩⟩
  · simp [RootGrades.Ritual,fixed,g,h,t,pre,part_iff]

structure Seam where
  left : Left
  head : List Char
  deriving DecidableEq

def make (x : Input) (a : Ending) : Seam :=
  let q := fixed x a
  let k := regular a
  let form := if RootGrades.ritualRun q then q.result
    else (if RootGrades.velarRun k then k.result else graded a) ++ (ActionGhan.suffix a).text
  ⟨x.left,form.map fun c => if c = 'A' then 'ā' else c⟩

inductive Stop where
  | j | g
  deriving DecidableEq

def Stop.letter : Stop → Char
  | .j => 'j' | .g => 'g'

def stem (p : Left) (s : Stop) : Seam := ⟨p,['y','ā',s.letter,'a']⟩

def forms (x : Input) :=
  ([Ending.ghan,.ac,.ap].filter (issue x)).map fun a => make x a

-- connects: Panini.Certified.ActionNames | Panini.Certified.RootGrades | formed | The named derivative can retain the original palatal even though the affix licenses its replacement in an ordinary derivative.
theorem formed (x : Input) :
    forms x = if issue x .ghan then
      [stem x.left (if component x then .j else .g)] else [] := by
  obtain ⟨v,r⟩ := priority x
  have a : issue x .ac = false := by simp [← Bool.not_eq_true,issue_iff]
  have b : issue x .ap = false := by simp [← Bool.not_eq_true,issue_iff]
  have same : RootGrades.ritualRun (fixed x .ghan) = component x :=
    Bool.eq_iff_iff.mpr (r.trans (part_iff x).symm)
  have winner : make x .ghan = stem x.left (if component x then .j else .g) := by
    simp only [make,same,v,if_true]
    cases component x <;> rfl
  cases e : issue x .ghan <;> simp [forms,a,b,winner,List.filter_cons,e]

/-! The input of the retroflexion test is split at the member boundary.
Read the second member before inflection for the ku condition, but use
the *new* e in the span reaching the n of the ending. -/

open ClusterChanges (lit Letter)

def phone : Char → Letter
  | 'p' => lit .p | 'r' => lit .r | 'a' => lit .a | 'n' => lit .n
  | 'u' => lit .u | 'y' => lit .y | 'ā' => .plain .aa | 'j' => lit .j
  | 'g' => lit .g | 'e' => lit .e | _ => .other

def contact (m : Seam) (d : List Char) : ClusterChanges.Compound :=
  let l := m.left.text.toList.map phone
  let after := l.reverse.takeWhile (fun c => !ClusterChanges.cause c)
  let source := (l.reverse.drop after.length).headD .other
  let gap := after.reverse ++ d.dropLast.dropLast.map phone
  {w := ClusterChanges.propose source gap,first := m.left.text,firstForm := l,
   second := String.mk m.head,secondForm := m.head.map phone,target := .inflection}

def dental (s : Stop) := ['y','ā',s.letter,'e','n','a']

def window (p : Left) (s : Stop) := contact (stem p s) (dental s)

def options (q : ClusterChanges.Compound) : List Bool :=
  if ClusterChanges.velar q || ClusterChanges.mono q then [true]
  else if ClusterChanges.stemOption q then [false,true] else [false]

/-- The optional rule has a usable span exactly when the exception
requiring retroflexion also has one. A free choice never reaches the
instrumental in this family. -/
theorem route (p : Left) (s : Stop) :
    (ClusterChanges.stemOption (window p s) = true ↔ p = .pra ∧ s = .g) ∧
    (ClusterChanges.velar (window p s) = true ↔ p = .pra ∧ s = .g) ∧
    ClusterChanges.mono (window p s) = false := by
  have path : ClusterChanges.Path (window p s).w ↔ p = .pra ∧ s = .g := by
    rw [← ClusterChanges.sound_iff]
    cases p <;> cases s <;> decide
  have slots : ClusterChanges.Slots (window p s) := ⟨rfl,rfl,.inr (.inr rfl)⟩
  have edits : ClusterChanges.Changes (window p s).w := by cases p <;> cases s <;> rfl
  rw [ClusterChanges.exactStem.iff_spec,ClusterChanges.exactVelar.iff_spec,
    ← Bool.not_eq_true,ClusterChanges.exactMono.iff_spec]
  refine ⟨⟨fun h => path.mp h.1,fun h => ⟨path.mpr h,slots,.inr edits⟩⟩,
    ⟨fun h => path.mp h.1,?_⟩,?_⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨path.mpr ⟨rfl,rfl⟩,slots,
      ⟨lit .g,by decide,.g,by decide,rfl⟩,edits⟩
  · rintro ⟨h,_,l,_⟩
    obtain ⟨rfl,rfl⟩ := path.mp h
    obtain ⟨v,e⟩ := l
    have k := congrArg List.length e
    change 2 = 1 at k
    contradiction

def write (p : Left) (d : List Char) (retro : Bool) :=
  p.text ++ String.mk (if retro then d.dropLast.dropLast ++ ['ṇ','a'] else d)

def finish (m : Seam) :=
  (ActionName.dental m.head).toList.flatMap fun d =>
    (options (contact m d)).map fun b => write m.left d b

def instrumental (p : Left) (s : Stop) :=
  p.text ++ "yā" ++ String.singleton s.letter ++
    (if p = .pra ∧ s = .g then "eṇa" else "ena")

-- connects: Panini.Whole.ActionName | Panini.Certified.ClusterChanges | finished | The actual ina junction supplies the intervening e while the retained member boundary decides whether velar ṇatva is obligatory.
theorem finished (p : Left) (s : Stop) :
    finish (stem p s) = [instrumental p s] := by
  have d : ActionName.dental (stem p s).head = some (dental s) :=
    (ActionName.dental_iff _ _).mpr ⟨['y','ā',s.letter],rfl,rfl⟩
  obtain ⟨o,v,u⟩ := route p s
  have outcome : options (contact (stem p s) (dental s)) =
      [decide (p = .pra ∧ s = .g)] := by
    change options (window p s) = _
    simp only [options,u,Bool.or_false,v,o]
    by_cases h : p = .pra ∧ s = .g <;> simp [h]
  simp only [finish,d,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    outcome,List.map_cons,List.map_nil]
  cases p <;> cases s <;> rfl

def paths (x : Input) : List (Seam × String) :=
  (forms x).flatMap fun m => (finish m).map fun w => (m,w)

def Licensed (x : Input) (m : Seam) (w : String) :=
  Domain x ∧ ((Part x ∧ m = stem x.left .j ∧ w = instrumental x.left .j) ∨
    (¬ Part x ∧ m = stem x.left .g ∧ w = instrumental x.left .g))

-- connects: Panini.Certified.RootGrades | Panini.Certified.ClusterChanges | path_iff | The protected j blocks the intervening span. The regular g both passes the span and makes ṇ obligatory after pra.
theorem path_iff (x : Input) (m : Seam) (w : String) :
    (m,w) ∈ paths x ↔ Licensed x m w := by
  by_cases d : Domain x <;> by_cases r : Part x <;>
    simp [paths,formed,issue_iff,part_iff,d,r,finished,Licensed]

theorem progress (x : Input) : Domain x ↔ ∃ m w, Licensed x m w := by
  constructor
  · intro d
    by_cases h : Part x
    · exact ⟨_,_,d,.inl ⟨h,rfl,rfl⟩⟩
    · exact ⟨_,_,d,.inr ⟨h,rfl,rfl⟩⟩
  · exact fun ⟨_,_,d,_⟩ => d

def grammar : Pass Input Seam String := ⟨Domain,Licensed,paths,path_iff,progress⟩

def Surface (x : Input) (w : String) :=
  Domain x ∧ ((Part x ∧ w = x.left.text ++ "yājena") ∨
    (¬ Part x ∧ ((x.left = .pra ∧ w = "prayāgeṇa") ∨
                 (x.left = .anu ∧ w = "anuyāgena"))))

-- connects: Panini.Certified.ActionNames | Panini.Certified.ClusterChanges | complete | Even a conventional name loses the retroflex outcome when its referent is a constituent of a sacrifice.
theorem complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Surface x w := by
  rw [Pass.realizes]
  change (∃ m, Licensed x m w) ↔ _
  simp only [Licensed,exists_and_left,exists_or,exists_eq_left]
  cases e : x.left <;> simp [Surface,e,Left.text,instrumental,Stop.letter] <;>
    exact fun _ => Iff.rfl

/-- On this domain the retroflex instrumental identifies both a
particular preverb and the absence of the constituent relation. -/
theorem diagnostic (x : Input) :
    "prayāgeṇa" ∈ grammar.outputs x ↔ Domain x ∧ x.left = .pra ∧ ¬ Part x := by
  cases e : x.left <;> simp [complete,Surface,e,Left.text]

theorem continued (x : Input) (m : Seam) (h : m ∈ forms x) :
    ∃ w, (m,w) ∈ grammar.run x := by
  rw [formed,List.mem_ite_nil_right,List.mem_singleton] at h
  obtain ⟨d,rfl⟩ := h
  refine ⟨instrumental x.left (if component x then .j else .g),
    (grammar.checked ..).mpr ⟨((issue_iff x .ghan).mp d).1,?_⟩⟩
  split
  · next k => exact .inl ⟨(part_iff x).mp k,rfl,rfl⟩
  · next k => exact .inr ⟨fun u => k ((part_iff x).mpr u),rfl,rfl⟩

/-- Three label checks, one stem and one inflection. Every search in
the input evidence is structural on finite lists. -/
theorem bound (x : Input) :
    (Domain x ∧ (grammar.outputs x).length = 1) ∨
    (¬ Domain x ∧ grammar.outputs x = []) := by
  change (Domain x ∧ ((paths x).map Prod.snd).length = 1) ∨
    (¬ Domain x ∧ (paths x).map Prod.snd = [])
  by_cases d : Domain x <;> simp [paths,formed,issue_iff,d,finished]

def sample (p : Left) : Input :=
  {left := p,event := 4,related := [4,8],participant := some (2,.instrument),
   names := [(4,2)],constituents := [(2,9)],sacrifices := [9]}

def ordinary (p : Left) : Input := {left := p,event := 4,related := [4]}

theorem predictions :
    grammar.outputs (sample .pra) = ["prayājena"] ∧
    grammar.outputs (sample .anu) = ["anuyājena"] ∧
    grammar.outputs (ordinary .pra) = ["prayāgeṇa"] ∧
    grammar.outputs (ordinary .anu) = ["anuyāgena"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Hold even the internal role and naming evidence fixed. Move the
constituent link to another offering, or its parent outside the rites. -/
theorem contrast :
    grammar.outputs {sample .pra with constituents := [(3,9)]} = ["prayāgeṇa"] ∧
    grammar.outputs {sample .pra with sacrifices := [10]} = ["prayāgeṇa"] ∧
    "prayāgena" ∉ grammar.outputs (ordinary .pra) ∧
    "prayājeṇa" ∉ grammar.outputs (sample .pra) := by
  rw [predictions.2.2.1,predictions.1]
  exact ⟨rfl,rfl,by decide,by decide⟩

theorem controls :
    grammar.outputs {sample .pra with related := [8]} = [] ∧
    grammar.outputs {sample .pra with names := [(8,2)]} = [] ∧
    grammar.outputs {sample .anu with participant := some (2,.agent)} = [] := by
  exact ⟨rfl,rfl,rfl⟩

end Panini.Whole.RitualGrade
