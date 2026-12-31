import Panini.Whole.Retention
import Panini.Certified.CaseAssignment
import Panini.Certified.Quantity

/-!
# The companion in an immediate saha compound

Follow one overt indeclinable and the accompanying nominal. The
nonprincipal referent supplies the instrumental, even with a synonym
of saha. Only literal saha qualifies for the compound here. In the
strict tulyayoga reading, a single action at a single time must occur
in both participants' records. Losing this witness leaves the free
phrase available. The first member is tested on the occurrence plan
of 2.2.28, before replacing its spelling. We study the saha-first
expansion of the Nyāsa and make no general ordering claim about
all-subordinate compounds.

* [2.3.19](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.19.htm)
  and [2.2.28](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.28.htm).
  Compare the Nyāsa on arrival with a son and Bālamanoramā on simultaneous participation.
* [2.4.82](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.82.htm)
  removes the particle's suP. The Nyāsa on
  [2.4.71](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm)
  explains internal containment through 1.2.46.
* [6.3.80](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.80.htm)
  on an inferred subordinate, [6.3.82](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.82.htm)
  on both forms with putra and on immediate scope, and
  [6.3.83](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.83.htm)
  on blessings and the three exceptions. Numbers follow the project's Kāśikā text.

Limits. Input keys are analysed IAST lexemes. A particle token bears the
underlying first singular slot. Directed associations for its reading,
syntactic dependencies, event participation, lexical and perceptual data
are supplied. The analysis separates assertions from direct blessings,
excluding an inference-only reading inside a blessing. No competing
name, book-end, surplus, mere-presence extension, aluk, samāsānta or
alternative compound route is resolved. We stop at the segmented boundary
before subsequent accent, sandhi and external inflection. The acute in
sá records the local replacement. The remaining suP is technical.
-/

namespace Panini.Whole.HiddenJoin

open Certified Batch Coordination
open B063 (Count sup readSup)

inductive Speech where
  | assertion (observed : List Nat) (inferred : List (Nat × Nat))
  | blessing
  deriving DecidableEq

structure Input where
  particle : Nat
  key : String
  noun : Nat
  stem : String
  number : Count
  indeclinables : List Nat
  dependencies : List (Nat × Nat)
  principal : Nat
  associate : Nat
  company : List (Nat × Nat)
  events : List (Nat × Nat)
  prior : Coordination.Record := []
  speech : Speech := .assertion [] []

def ids (x : Input) := [x.particle,x.noun]

/-- Project only associations with this principal. A different principal
cannot license the instrumental on behalf of the current reading. -/
def query (x : Input) (a : String) :
    CaseAssignment.Query (CaseAssignment.Graph CaseAssignment.Association) :=
  ⟨⟨x.associate, (x.company.filter fun r => r.1 == x.principal).map fun r =>
    (.accompaniment (some x.key) r.1,r.2)⟩,x.number,.instr,a⟩

def Secondary (x : Input) :=
  (x.principal,x.associate) ∈ x.company ∧ x.principal ≠ x.associate

theorem instrumental (x : Input) (a : String) :
    CaseAssignment.companionCase (query x a) = true ↔
      Secondary x ∧ (.instr,x.number) ∈ readSup a := by
  rw [CaseAssignment.exactCompanion.iff_spec]
  simp only [CaseAssignment.companionSpec,CaseAssignment.Reads,query,
    true_and, List.mem_map,List.mem_filter,beq_iff_eq,Prod.mk.injEq,
    CaseAssignment.Association.accompaniment.injEq]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨_,_,⟨⟨i,j⟩,⟨h,rfl⟩,⟨rfl,rfl⟩,rfl⟩,ne⟩
    exact ⟨h,ne⟩
  · rintro ⟨h,ne⟩
    exact ⟨_,_,⟨_,⟨h,rfl⟩,⟨rfl,rfl⟩,rfl⟩,ne⟩

def pair (x : Input) : Pair :=
  let ok := CaseAssignment.companionCase (query x (sup .instr x.number))
  ⟨⟨x.particle,x.key,some .nom⟩,
   ⟨x.noun,x.stem,if ok then some .ins else none⟩,x.dependencies⟩

def Linked (x : Input) :=
  x.particle ≠ x.noun ∧ Secondary x ∧
    ((x.particle,x.noun) ∈ x.dependencies ∨ (x.noun,x.particle) ∈ x.dependencies)

theorem linked (x : Input) : Supported (pair x) ↔ Linked x := by
  simp [Supported,pair,Linked,instrumental,B063.readSupIff]

def ready (x : Input) :=
  related (pair x) && RootChanges.avyayaBase
    ⟨if x.indeclinables.contains x.particle then .otherAvyaya else .other,
      false,.sup .first .sg,.luk⟩

def Attached (x : Input) := Linked x ∧ x.particle ∈ x.indeclinables

theorem ready_iff (x : Input) : ready x = true ↔ Attached x := by
  rw [ready,Bool.and_eq_true,related_iff,linked,RootChanges.exactAvyaya.iff_spec]
  by_cases h : x.particle ∈ x.indeclinables <;>
    simp [RootChanges.avyayaSpec,Attached,h]

def participations (x : Input) (who : Nat) :=
  (x.events.filter fun r => r.1 == who).map Prod.snd

theorem participated (x : Input) (who e : Nat) :
    e ∈ participations x who ↔ (who,e) ∈ x.events := by
  simp [participations,Prod.exists]

def source (x : Input) : Description CompoundLimits.Company :=
  ⟨pair x,x.prior,⟨participations x x.principal,participations x x.associate,x.indeclinables⟩⟩

def joinable (x : Input) (ms : List Nat) :=
  describe CompoundLimits.together ⟨source x,.join .bahuvrihi ms⟩

def Joint (x : Input) :=
  Attached x ∧ x.key = "saha" ∧ (∀ k, (k,[x.particle,x.noun]) ∉ x.prior) ∧
    ∃ e, (x.principal,e) ∈ x.events ∧ (x.associate,e) ∈ x.events

-- connects: Panini.Certified.CaseAssignment | Panini.Certified.CompoundLimits | formation | The linked accompaniment supplies the instrumental of this associate and a shared action licenses the ordered pair.
theorem formation (x : Input) (ms : List Nat) :
    joinable x ms = true ↔ Joint x ∧ ms = [x.particle,x.noun] := by
  rw [joinable,CompoundLimits.exactCompany.iff_spec]
  simp only [CompoundLimits.Together,Contextual,source,linked,Choice,participated,
    show (pair x).ids = [x.particle,x.noun] from rfl,
    show (pair x).x.key = x.key from rfl,show (pair x).x.id = x.particle from rfl]
  have ins : (pair x).y.vibhakti = some .ins ↔ Secondary x := by
    simp [pair,instrumental,B063.readSupIff]
  simp only [ins,Plan.join.injEq,true_and,reduceCtorEq,false_or,
    Joint,Attached,Residual]
  constructor
  · rintro ⟨⟨l,r⟩,k,i,_,e,m⟩
    exact ⟨⟨⟨l,i⟩,k,r,e⟩,m⟩
  · rintro ⟨⟨⟨l,i⟩,k,r,e⟩,m⟩
    exact ⟨⟨l,r⟩,k,i,l.2.1,e,m⟩

def free (x : Input) := Plan.separate (ids x)
def joined (x : Input) := Plan.join .bahuvrihi (ids x)

/-- The same plan supplies both the container of the right suP and
the local compound site. A free phrase is not a compound stem. -/
def shape (x : Input) (p : Plan) : Quantity.Expression :=
  ⟨⟨[],[]⟩,x.noun,.group (if p = joined x then some .bahuvrihi else none)⟩

def removed (x : Input) (p : Plan) :=
  RootChanges.internalLuk ⟨.sup .third (Retention.number x.number),
    if Quantity.extended (shape x p) then .pratipadika else .external,.luk⟩

-- connects: Panini.Certified.Quantity | Panini.Certified.RootChanges | containment | The instrumental is inside the new stem exactly on the same two-token bahuvrīhi plan.
theorem containment (x : Input) (p : Plan) :
    removed x p = true ↔ p = joined x := by
  rw [removed,RootChanges.exactInternal.iff_spec]
  by_cases h : p = joined x <;>
    simp [RootChanges.internalSpec,Quantity.exactExtendedStem.iff_spec,Quantity.stem,shape,h]

def residue (x : Input) (p : Plan) : Option String :=
  if removed x p then none else some (sup .instr x.number)

def frame (x : Input) (p : Plan) : WordJoins.Frame :=
  {left := x.key, right := x.stem, nextRef := x.associate,
   site := if p = joined x then .member .bahuvrihi else .outside,
   blessing := x.speech == .blessing}

def unseen (x : Input) (seen : List Nat) (inferred : List (Nat × Nat)) :=
  WordJoins.unseen ⟨⟨frame x (joined x),"sá"⟩,
    [(x.principal,x.associate)],seen,inferred⟩

def Indirect (x : Input) (seen : List Nat) (inferred : List (Nat × Nat)) :=
  x.associate ∉ seen ∧ (x.principal,x.associate) ∈ inferred

theorem unseen_iff (x : Input) (j : Joint x) (s : List Nat) (i : List (Nat × Nat)) :
    unseen x s i = true ↔ Indirect x s i := by
  have ne := j.1.1.2.1.2
  simp [unseen,WordJoins.exactUnseen.iff_spec,WordJoins.Unseen,
    WordJoins.Takes,WordJoins.Inside,frame,j.2.1,ne,Indirect]

/-- Mandatory inference and the restriction in a blessing are tested
before admitting the unchanged and short alternatives together. -/
def permit (x : Input) (w : String) : Bool :=
  let q : WordJoins.Query := ⟨frame x (joined x),w⟩
  match x.speech with
  | .assertion s i =>
    if unseen x s i then w == "sá"
    else WordJoins.form "saha" WordJoins.subordinate "sá" true q
  | .blessing => WordJoins.wish q

def Exception (x : Input) := x.stem = "go" ∨ x.stem = "vatsa" ∨ x.stem = "hala"

def Reading (x : Input) (w : String) : Prop :=
  match x.speech with
  | .assertion s i => w = "sá" ∨ (w = "saha" ∧ ¬ Indirect x s i)
  | .blessing => w = "saha" ∨ (Exception x ∧ w = "sá")

theorem permit_iff (x : Input) (j : Joint x) (w : String) :
    permit x w = true ↔ Reading x w := by
  cases h : x.speech with
  | assertion s i =>
    by_cases u : Indirect x s i <;>
      simp [permit,Reading,h,unseen_iff x j,u,WordJoins.exactSubordinate.iff_spec,
        WordJoins.Subordinate,WordJoins.Allows,frame,j.2.1]
  | blessing =>
    simp [permit,Reading,h,WordJoins.exactWish.iff_spec,WordJoins.Wish,frame,j.2.1,Exception]

def forms (x : Input) := ["saha","sá"].filter (permit x)

theorem forms_iff (x : Input) (j : Joint x) (w : String) :
    w ∈ forms x ↔ Reading x w := by
  rw [forms,List.mem_filter,permit_iff x j]
  refine and_iff_right_of_imp ?_
  cases h : x.speech with
  | assertion s i =>
    simp only [Reading,h,List.mem_cons,List.not_mem_nil,or_false]
    exact fun r => r.elim Or.inr (fun k => Or.inl k.1)
  | blessing =>
    simp only [Reading,h,List.mem_cons,List.not_mem_nil,or_false]
    exact fun r => r.elim Or.inl (fun k => Or.inr k.2)

/-- Segments at the immediate junction and the residual right suP. -/
abbrev Output := String × String × Option String

def record (x : Input) (p : Plan) (w : String) : Plan × Output :=
  (p,w,(frame x p).right,residue x p)

def phrase (x : Input) :=
  if ready x then [record x (free x) x.key] else []

def compounds (x : Input) :=
  if joinable x (ids x) then (forms x).map (record x (joined x)) else []

def run (x : Input) := phrase x ++ compounds x

def Separate (x : Input) (p : Plan) (o : Output) :=
  Attached x ∧ p = .separate [x.particle,x.noun] ∧ o.1 = x.key ∧ o.2.1 = x.stem ∧
    ∃ a, o.2.2 = some a ∧ (.instr,x.number) ∈ readSup a

def Compound (x : Input) (p : Plan) (o : Output) :=
  Joint x ∧ p = .join .bahuvrihi [x.particle,x.noun] ∧
    Reading x o.1 ∧ o.2.1 = x.stem ∧ o.2.2 = none

def Licensed (x : Input) (p : Plan) (o : Output) := Separate x p o ∨ Compound x p o

theorem free_iff (x : Input) (p : Plan) (o : Output) :
    (p,o) ∈ phrase x ↔ Separate x p o := by
  obtain ⟨w,r,a⟩ := o
  have ns : free x ≠ joined x := by simp [free,joined]
  have rem : residue x (free x) = some (sup .instr x.number) := by
    simp [residue,containment,ns]
  unfold free ids at rem
  by_cases h : Attached x <;>
    simp [phrase,ready_iff,h,Separate,record,frame,rem,B063.readSupIff,free,ids]

theorem joined_iff (x : Input) (p : Plan) (o : Output) :
    (p,o) ∈ compounds x ↔ Compound x p o := by
  obtain ⟨w,r,a⟩ := o
  by_cases j : Joint x
  · have rem : residue x (joined x) = none := by simp [residue,containment]
    simp only [compounds,formation,show ids x = [x.particle,x.noun] from rfl,j,
      and_self,if_true,List.mem_map,forms_iff x j,record,rem,Compound,true_and]
    simp [frame,joined,ids,eq_comm,and_assoc,and_comm,and_left_comm]
  · simp [compounds,formation,Compound,j]

-- connects: Panini.Certified.CompoundLimits | Panini.Certified.WordJoins | exact_run | Only an immediate joined saha reaches the directed inference and blessing restrictions. Free companionship keeps the unedited particle and instrumental.
theorem exact_run (x : Input) (p : Plan) (o : Output) :
    (p,o) ∈ run x ↔ Licensed x p o := by
  rw [run,List.mem_append,free_iff,joined_iff,Licensed]

theorem first_member (x : Input) (kind : Class) (ms : List Nat) (o : Output)
    (h : (.join kind ms,o) ∈ run x) :
    kind = .bahuvrihi ∧ ms = [x.particle,x.noun] ∧
      ms.head? = some x.particle ∧ x.particle ≠ x.noun ∧ x.key = "saha" ∧
      (pair x).y.vibhakti = some .ins ∧ o.2 = (x.stem,none) := by
  rcases (exact_run ..).mp h with s | ⟨j,m,_,r,a⟩
  · cases s.2.1
  · cases m
    have sec := j.1.1.2.1
    exact ⟨rfl,rfl,rfl,j.1.1.1,j.2.1,by simp [pair,instrumental,sec,B063.readSupIff],
      Prod.ext r a⟩

theorem join_progress (x : Input) :
    Joint x ↔ ∃ w, (joined x,w,x.stem,none) ∈ run x := by
  constructor
  · intro j
    have existsWord : ∃ w, Reading x w := by
      cases h : x.speech with
      | assertion s i => exact ⟨"sá",by simp [Reading,h]⟩
      | blessing => exact ⟨"saha",by simp [Reading,h]⟩
    obtain ⟨w,hw⟩ := existsWord
    exact ⟨w,(exact_run ..).mpr (.inr ⟨j,rfl,hw,rfl,rfl⟩)⟩
  · rintro ⟨w,h⟩
    rcases (exact_run ..).mp h with s|c
    · cases s.2.1
    · exact c.1

theorem progress (x : Input) : Attached x ↔ ∃ p o, Licensed x p o := by
  constructor
  · intro h
    exact ⟨free x,(x.key,x.stem,some (sup .instr x.number)),
      .inl ⟨h,rfl,rfl,rfl,_,rfl,(B063.readSupIff ..).mpr rfl⟩⟩
  · rintro ⟨_,_,s|c⟩
    · exact s.1
    · exact c.1.1

def grammar : Pass Input Plan Output :=
  ⟨Attached,Licensed,run,exact_run,progress⟩

/-- Only finite filters on the evidence and two joined candidates.
A single call returns at most three results regardless of graph size. -/
theorem bounded (x : Input) : (run x).length ≤ 3 := by
  have b : (forms x).length ≤ 2 := List.length_filter_le _ _
  unfold run phrase compounds
  rw [List.length_append]
  split <;> split <;> simp <;> omega

private def arrival : Input :=
  {particle := 7,key := "saha",noun := 8,stem := "putra",number := .sg,
   indeclinables := [7],dependencies := [(8,7)],principal := 1,associate := 2,
   company := [(1,2)],events := [(1,11),(2,11)]}

example : grammar.outputs arrival =
    [("saha","putra",some "ṭā"),("saha","putra",none),("sá","putra",none)] := by decide

example : grammar.outputs {arrival with speech := .blessing} =
    [("saha","putra",some "ṭā"),("saha","putra",none)] := by decide

example : grammar.outputs {arrival with stem := "go",speech := .blessing} =
    [("saha","go",some "ṭā"),("saha","go",none),("sá","go",none)] := by decide

/-- Controlled co-participation inputs, with the inference direction
changed in isolation. No claim of textual attestation of the full scene. -/
example : grammar.outputs {arrival with stem := "agni",speech := .assertion [1] [(1,2)]} =
    [("saha","agni",some "ṭā"),("sá","agni",none)] := by decide

example : grammar.outputs {arrival with stem := "agni",speech := .assertion [1] [(2,1)]} =
    [("saha","agni",some "ṭā"),("saha","agni",none),("sá","agni",none)] := by decide

example : grammar.outputs {arrival with number := .du,key := "sākam"} =
    [("sākam","putra",some "bhyām")] := by decide

example : grammar.outputs {arrival with events := [(1,11),(2,12)]} =
    [("saha","putra",some "ṭā")] := by decide

example : grammar.outputs {arrival with prior := [(.tatpurusa,[7,8])]} =
    [("saha","putra",some "ṭā")] := by decide

example : grammar.outputs {arrival with company := [(3,2)]} = [] := by decide
example : grammar.outputs {arrival with noun := 7,dependencies := [(7,7)]} = [] := by decide
example : grammar.outputs {arrival with associate := 1,company := [(1,1)]} = [] := by decide

end Panini.Whole.HiddenJoin
