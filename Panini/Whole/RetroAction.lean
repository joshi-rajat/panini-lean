import Panini.Whole.Address
import Panini.Whole.Attachment
import Panini.Whole.Residual
import Panini.Certified.Particles
import Panini.Certified.WordEndings
import Panini.Certified.SoundRestrictions

/-!
# The final n of an 'breathe' in address

Kāśikā 8.4.19–20 gives he prāṇ and he parāṇ. The Nyāsa on antaḥ
traces kvip, loss of the singular ending and the vocative exception to
n-loss. The same n would meet the general veto on final retroflexion.
Use the separate reading of 19 and 20, with 37 as the general veto.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.19.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/ (7–8)

The input supplies a masculine kvip derivative with one adjacent
non-substantial pra or parā and an, the prepared long ā at their joint,
and the dependency and discourse graphs. Use ordinary first case
in address or for bare nominal content. Count is one or two. No
neuter, alternative kṛt, compounds, pitch, distant call or further
contact. Output is the word alone, omitting the particle he. Bare
nominatives and duals are predictions. Unlike the soma agents of
PastKrt the target is the root n of an. The exception applies precisely
where an ordinary final dental would have survived unchanged. No
skand, kinship compound, han or śnā stem is involved.
-/

namespace Panini.Whole.RetroAction
open Batch Certified
open B126 (Form Phone)
open ClusterChanges (lit)

inductive Pre where | pra | para
  deriving DecidableEq

def Pre.key : Pre → String
  | .pra => "pra"
  | .para => "parā"

def Pre.left : Pre → String
  | .pra => "prā"
  | .para => "parā"

structure Input where
  pre : Pre
  event : Nat
  governs : List Nat
  acts : Address.Acts
  count : Nat
  content : List CaseOptions.Content := [.stem,.gender,.number]

def assignment (x : Input) : Particles.Query :=
  {item := .lexeme x.pre.key,action := ⟨x.event,.other "aniti",false⟩,
   related := x.governs,result := [.nipata,.upasarga]}

def column (x : Input) : B063.Count := if x.count = 1 then .sg else .du

def authorized (x : Input) :=
  Particles.upasarga (assignment x) && Nominal.acceptsNumber .nom x.count (column x) &&
    (Address.calling (Address.call x.acts (column x)) || Residual.plain x.content (column x))

def Eligible (x : Input) :=
  x.event ∈ x.governs ∧ (x.count = 1 ∨ x.count = 2) ∧
    (Genitives.Addressee x.acts ∨ Residual.Intrinsic x.content)

theorem authorized_iff (x : Input) : authorized x = true ↔ Eligible x := by
  have m : x.pre.key ∈ B015.pradi := by cases x.pre <;> decide
  simp only [authorized,Bool.and_eq_true,Bool.or_eq_true,Particles.exactUpasarga.iff_spec,
    Nominal.number_iff,Address.admits,Residual.plain_iff]
  by_cases h : x.count = 1 <;>
    simp [Particles.upasargaSpec,Particles.pradi,Particles.attached,assignment,
      ← List.mem_iff_append,m,Eligible,column,h,Nominal.Numbered,and_assoc]

/-- The visible ending and the name of the original suffix are
separate. Losing the last sound of su leaves its name available. -/
def loss (s voc : Bool) : LexicalChanges.LossSite :=
  ⟨[],.p .n,.neither,if s then .su else .other,voc,
    if s then .p .s else .p .au,[],[.p .n]⟩

def residue (s voc : Bool) : Form :=
  let q := loss s voc
  if LexicalChanges.loss68 q then [] else [q.first]

def nominal (a : Form) (voc : Bool) (out : Form) : WordEndings.Nominal :=
  {pada := a.isEmpty,following := if voc then .vocSingular else .other,out}

def survives (a : Form) (voc : Bool) :=
  WordEndings.preserveN (nominal a voc [.p .n]) || !WordEndings.dropN (nominal a voc [])

-- connects: Panini.Certified.LexicalChanges | Panini.Certified.WordEndings | survival | After loss of the singleton s both singulars expose n to deletion, but only sambuddhi saves it.
theorem survival (s voc : Bool) :
    residue s voc = (if s then [] else [.p .au]) ∧
    survives (residue s voc) voc = (voc || !s) := by
  have a : LexicalChanges.loss68 (loss s voc) = s := by
    rw [Bool.eq_iff_iff,LexicalChanges.exactEnding.iff_spec]
    simp only [LexicalChanges.EndingLoss,loss]
    cases s <;> decide
  have b : residue s voc = if s then [] else [.p .au] := by
    simp only [residue,a]
    cases s <;> rfl
  refine ⟨b,?_⟩
  rw [b,Bool.eq_iff_iff]
  simp only [survives,Bool.or_eq_true,Bool.not_eq_true',
    WordEndings.exactPreserveN.iff_spec,← Bool.not_eq_true,WordEndings.exactDropN.iff_spec,
    WordEndings.PreserveNSpec,WordEndings.DropNSpec,WordEndings.FinalN,nominal]
  cases s <;> cases voc <;> decide

structure Site where
  pre : Pre
  node : Nat
  rest : Form
  present : Bool

def prepare (x : Input) : Site :=
  let q := Address.call x.acts (column x)
  let v := Address.singular q
  let a := residue (Address.strip q.affix) v
  ⟨x.pre,x.event,a,survives a v⟩

def called (x : Input) := decide ((Genitives.Act.call,x.acts.target) ∈ x.acts.links)

-- connects: Panini.Whole.Address | Panini.Certified.WordEndings | prepare_eq | The discourse link to the target controls whether the singular with zero audible ending still contains a nasal.
theorem prepare_eq (x : Input) : prepare x =
    if x.count = 1 then ⟨x.pre,x.event,[],called x⟩
    else ⟨x.pre,x.event,[.p .au],true⟩ := by
  have cut := survival (Address.strip (Address.call x.acts (column x)).affix)
    (Address.singular (Address.call x.acts (column x)))
  unfold prepare
  dsimp only
  rw [cut.2,cut.1]
  have v : Address.singular (Address.call x.acts .sg) = called x := by
    rw [Bool.eq_iff_iff,Address.single]
    simp [called,Genitives.Addressee]
  have s (n : B063.Count) :
      Address.strip (Address.call x.acts n).affix = true ↔ n = .sg := by
    rw [Address.stripped]
    change B063.sup .nom n = B063.sup .nom .sg ↔ n = .sg
    cases n <;> decide
  by_cases h : x.count = 1 <;> simp [column,h,s,v,← Bool.not_eq_true]

/-- Both proposals use the same span. Only the remaining part of this
pada counts for the ordinary prohibition. -/
def change (q : Site) : ClusterChanges.Verbal :=
  {w := ClusterChanges.propose (lit .r) [.plain .aa],
   source := .upasarga q.node,node := q.node,verb := "aniti",
   finalN := q.rest.isEmpty,following := q.rest.head?.map .plain}

def veto (q : Site) : SoundRestrictions.EdgeCheck :=
  ⟨ClusterChanges.propose (lit .r) [.plain .aa] .n,q.rest.map .plain⟩

-- connects: Panini.Certified.ClusterChanges | Panini.Certified.SoundRestrictions | priority | The exceptional change and the ordinary veto compete at exactly the same surviving edge.
theorem priority (q : Site) :
    ClusterChanges.breath (change q) = true ∧
    ClusterChanges.vocative (change q) = q.rest.isEmpty ∧
    SoundRestrictions.boundary (veto q) = q.rest.isEmpty := by
  have p : ClusterChanges.Path (change q).w :=
    (ClusterChanges.sound_iff _).mp rfl
  have a : ClusterChanges.Prefix (change q) := ⟨p,rfl⟩
  have b : ClusterChanges.Breathe (change q) := ⟨rfl,rfl⟩
  have c : ClusterChanges.Changes (change q).w := rfl
  refine ⟨(ClusterChanges.exactBreath.iff_spec _).mpr ⟨a,b,c⟩,?_,?_⟩
  · rw [Bool.eq_iff_iff,ClusterChanges.exactEdge.iff_spec]
    exact ⟨fun h => h.2.2.1,fun h => ⟨a,b,h,c⟩⟩
  · rw [Bool.eq_iff_iff,SoundRestrictions.exactBoundaryVeto.iff_spec]
    have d : ClusterChanges.Path (veto q).w := (ClusterChanges.sound_iff _).mp rfl
    have k : ClusterChanges.Keeps (veto q).w := rfl
    simp only [SoundRestrictions.AtEdge,d,k,true_and,and_true]
    change (∀ x, x ∉ q.rest.map ClusterChanges.Letter.plain) ↔ q.rest.isEmpty = true
    cases q.rest with
    | nil => simp
    | cons a as =>
      exact ⟨fun t => (t (.plain a) List.mem_cons_self).elim,fun t => by contradiction⟩

inductive Route where | lost | internal | exception | dental
  deriving DecidableEq

def resolve (q : Site) : Route :=
  if !q.present then .lost
  else if SoundRestrictions.boundary (veto q) then
    if ClusterChanges.vocative (change q) then .exception else .dental
  else if ClusterChanges.breath (change q) then .internal else .dental

def emit (q : Site) : Route × String :=
  let n := match resolve q with
    | .lost => ""
    | .dental => "n"
    | _ => "ṇ"
  (resolve q,q.pre.left ++ n ++ if q.rest.isEmpty then "" else "au")

def run (x : Input) := if authorized x then [emit (prepare x)] else []

/-- Independent inputs to the spelling relation are the count and
the discourse dependency, without the ending, nasal or veto analysis. -/
def Reading (x : Input) (r : Route) (w : String) :=
  Eligible x ∧
  ((x.count = 1 ∧ Genitives.Addressee x.acts ∧ r = .exception ∧ w = x.pre.left ++ "ṇ") ∨
   (x.count = 1 ∧ ¬ Genitives.Addressee x.acts ∧ r = .lost ∧ w = x.pre.left) ∨
   (x.count = 2 ∧ r = .internal ∧ w = x.pre.left ++ "ṇau"))

theorem finish (x : Input) : emit (prepare x) =
    if x.count = 1 then
      if called x then (.exception,x.pre.left ++ "ṇ") else (.lost,x.pre.left)
    else (.internal,x.pre.left ++ "ṇau") := by
  rw [emit,resolve,(priority _).1,(priority _).2.1,(priority _).2.2,prepare_eq]
  split <;> cases h : called x <;> cases x.pre <;> rfl

-- connects: Panini.Whole.Address | Panini.Certified.ClusterChanges | sound_complete | Only a call on the focused singular reaches the special root-final grant after the two competing losses.
theorem sound_complete (x : Input) (r : Route) (w : String) :
    (r,w) ∈ run x ↔ Reading x r w := by
  unfold run
  by_cases h : Eligible x
  · rw [if_pos ((authorized_iff _).mpr h),finish,List.mem_singleton]
    have a : called x = true ↔ Genitives.Addressee x.acts := by simp [called,Genitives.Addressee]
    rcases h.2.1 with k | k <;> by_cases c : Genitives.Addressee x.acts <;>
      simp [Reading,h,k,a,c]
  · simp [authorized_iff,Reading,h]

theorem progress (x : Input) : Eligible x ↔ ∃ r w, (r,w) ∈ run x := by
  rw [← authorized_iff,run]
  cases authorized x <;> cases emit (prepare x) <;> simp

/-- Finite scans of two graphs, one suffix site and at most one nasal site.
All paths are acyclic. Neither veto adds an alternative spelling. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  unfold run
  split <;> simp

def sample (p : Pre) (k : Nat) (i : Nat) : Input :=
  ⟨p,5,[2,5],⟨7,[(.mention,7),(.call,i)]⟩,k,[.stem]⟩

theorem cited :
    run (sample .pra 1 7) = [(.exception,"prāṇ")] ∧
    run (sample .para 1 7) = [(.exception,"parāṇ")] := by decide

theorem predictions :
    run (sample .pra 1 8) = [(.lost,"prā")] ∧
    run (sample .para 2 7) = [(.internal,"parāṇau")] := by decide

theorem controls :
    (.dental,"prān") ∉ run (sample .pra 1 7) ∧
    (.lost,"prā") ∉ run (sample .pra 1 7) ∧
    (.exception,"prāṇ") ∉ run (sample .pra 1 8) ∧
    (.exception,"prāṇau") ∉ run (sample .pra 2 7) ∧
    run {sample .pra 1 7 with governs := [2]} = [] ∧
    run {sample .pra 1 8 with content := [.connection]} = [] ∧
    run (sample .pra 3 7) = [] := by decide

end Panini.Whole.RetroAction
