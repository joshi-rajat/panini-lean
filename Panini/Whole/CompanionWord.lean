import Panini.Whole.HiddenJoin
import Panini.Whole.TukJoin

/-!
# The name sāśvattha and an ordinary companion

HiddenJoin stopped at the immediate compound and excluded names. Reuse
its compound candidates *before* resolving the exceptional name reading.
The naming record must belong to the whole ordered pair and to the
principal it describes. A name on just the tree does not suffice.

* Kāśikā and Nyāsa, [2.2.28](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.28.htm)
  on the instrumental and common participation. As in HiddenJoin the
  relation is witnessed by a shared event or situation in the analysis.
* Kāśikā, [6.3.78](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.78.htm)
  gives sāśvattham. Nyāsa takes this as the bahuvrīhi with aśvattha under
  2.2.28. Bālamanoramā expressly gives priority over the optional rule.
* Kāśikā, [6.3.82](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.82.htm)
  gives sacchātraḥ and sahacchātraḥ. Numbering follows the Kāśikā headings.
* At the member seam compare [6.1.101](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm)
  and [6.1.73](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.73.htm)
  with [8.4.40](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.40.htm).
  TukJoin follows the inserted t through the pada changes to c before ch.

Only the compound branch is requested. Lexical identity, a complete
record of names in this context, events, observation and timing are
supplied. We restrict naming to the documented tree case. Direct
assertions only, one associate, no mere presence extension, blessing,
text limit, surplus, intervening suffix, protected hiatus or other
compound type. The clock is that of the two adjacent sounds after
member selection. Results are unaccented stems in ordinary connected
speech, before external inflection. The acute in sá belongs to the local
substitution. No further pitch, doubling or optional loss is asserted.
-/

namespace Panini.Whole.CompanionWord

open Certified Batch
open B126 (Form)
open GerundStem (write)

inductive Member where
  | tree | pupil
  deriving DecidableEq

def Member.key : Member → String
  | .tree => "aśvattha"
  | .pupil => "chātra"

def Member.onset : Member → Sound
  | .tree => .a
  | .pupil => .ch

def Member.rest : Member → Form
  | .tree => [.p .«ś»,.p .v,.p .a,.p .t,.p .th,.p .a]
  | .pupil => [.aa,.p .t,.p .r,.p .a]

theorem lexicon (m : Member) : write (.p m.onset :: m.rest) = m.key := by
  cases m <;> rfl

structure Input where
  scene : HiddenJoin.Input
  member : Member
  names : List (List Nat × Nat)
  scale : Nat := 0
  start : Nat := 0
  duration : Nat := 2
  next : Nat := 3

def Named (x : Input) :=
  ([x.scene.particle,x.scene.noun],x.scene.principal) ∈ x.names

def isName (x : Input) :=
  x.names.contains (HiddenJoin.ids x.scene,x.scene.principal)

theorem name_iff (x : Input) : isName x = true ↔ Named x := by
  simp [Named,isName,HiddenJoin.ids]

def Direct (s : HiddenJoin.Input) : Prop :=
  ∃ seen links, s.speech = .assertion seen links ∧ s.associate ∈ seen

def direct (s : HiddenJoin.Input) :=
  match s.speech with
  | .assertion seen _ => seen.contains s.associate
  | .blessing => false

theorem direct_iff (s : HiddenJoin.Input) : direct s = true ↔ Direct s := by
  cases e : s.speech <;> simp [direct,Direct,e]

def Scope (x : Input) :=
  Direct x.scene ∧ x.scene.number = .sg ∧ x.scene.stem = x.member.key ∧
    (Named x → x.member = .tree)

def scope (x : Input) :=
  direct x.scene && x.scene.number == .sg && x.scene.stem == x.member.key &&
    (!isName x || x.member == .tree)

theorem scope_iff (x : Input) : scope x = true ↔ Scope x := by
  by_cases h : Named x <;>
    simp [scope,Scope,direct_iff,← Bool.not_eq_true,name_iff,h,and_assoc]

inductive Left where
  | reduced | full
  deriving DecidableEq

def Left.key : Left → String
  | .reduced => "sá"
  | .full => "saha"

/-- Both candidates include the very same joined plan, right member
and absence of its instrumental. A separate phrase cannot match. -/
def proposed (x : Input) (l : Left) :=
  (HiddenJoin.compounds x.scene).contains
    (HiddenJoin.joined x.scene,l.key,x.member.key,none)

theorem proposals (x : Input) (d : Scope x) (l : Left) :
    proposed x l = true ↔ HiddenJoin.Joint x.scene := by
  obtain ⟨⟨seen,links,sp,vis⟩,_,rhs,_⟩ := d
  have available : HiddenJoin.Reading x.scene l.key := by
    cases l <;> simp [HiddenJoin.Reading,sp,HiddenJoin.Indirect,vis,Left.key]
  rw [proposed,List.contains_iff_mem,HiddenJoin.joined_iff]
  simp [HiddenJoin.Compound,HiddenJoin.joined,HiddenJoin.ids,available,rhs]

def special (x : Input) (l : Left) :=
  let f := HiddenJoin.frame x.scene (HiddenJoin.joined x.scene)
  WordJoins.form "saha" WordJoins.named "sá" false ⟨{f with name := isName x},l.key⟩

theorem special_iff (x : Input) (j : HiddenJoin.Joint x.scene) (l : Left) :
    special x l = true ↔ Named x ∧ l = .reduced := by
  cases l <;>
    simp [special,WordJoins.exactNamedCompanion.iff_spec,WordJoins.NamedCompanion,
      WordJoins.Takes,WordJoins.Inside,HiddenJoin.frame,Left.key,j.2.1,name_iff]

def offer (x : Input) (l : Left) :=
  scope x && proposed x l && (if special x .reduced then special x l else true)

def Choice (x : Input) (l : Left) := Named x → l = .reduced

-- connects: Panini.Whole.HiddenJoin | Panini.Certified.WordJoins | priority | The same overt compound with an elided instrumental supplies both candidates. Only a name of that whole for this principal defeats retention.
theorem priority (x : Input) (l : Left) :
    offer x l = true ↔ Scope x ∧ HiddenJoin.Joint x.scene ∧ Choice x l := by
  by_cases d : Scope x
  · by_cases j : HiddenJoin.Joint x.scene
    · by_cases n : Named x <;>
        simp [offer,scope_iff,d,proposals x d,j,special_iff x j,n,Choice]
    · simp [offer,scope_iff,d,proposals x d,j]
  · simp [offer,scope_iff,d]

/-- Phones before the final short a. The full candidate preserves h. -/
def front : Left → Form
  | .reduced => [.p .s]
  | .full => [.p .s,.p .a,.p .h]

def site (x : Input) (l : Left) : TukJoin.Site :=
  ⟨.plain ⟨front l,.p .a⟩,x.member.onset,x.member.rest,true,
    x.scale,x.start,x.duration,x.next⟩

def Close (x : Input) := x.start + x.duration + (x.scale + 1) = x.next

def merge (s : TukJoin.Site) :=
  Sandhi.homogeneous ⟨TukJoin.vowel s,Sandhi.basic s.onset,
    Person.closeRun (TukJoin.timing s),[Sandhi.aa]⟩

def surface (x : Input) (l : Left) : List Form :=
  let s := site x l
  match x.member with
  | .tree => if merge s then [s.host.edge.front ++ [.aa] ++ s.rest] else []
  | .pupil => TukJoin.joined.outputs s

/-- Independent contact specification, in phones. -/
def stem (m : Member) (l : Left) : Form :=
  front l ++ (match m with
    | .tree => [.aa]
    | .pupil => [.p .a,.p .c,.p .ch]) ++ m.rest

theorem merger (x : Input) (l : Left) (h : x.member = .tree) :
    merge (site x l) = true ↔ Close x := by
  rw [merge,Sandhi.exactHomogeneous.iff_spec]
  simp [Sandhi.Homogeneous,TukJoin.close_iff,Sandhi.Family,TukJoin.vowel,
    site,h,Member.onset,TukJoin.Host.edge,Sandhi.basic,Sandhi.Letter.base,
    B126.Phone.radical,Close]

theorem cluster (x : Input) (l : Left) (h : x.member = .pupil) (w : Form) :
    w ∈ TukJoin.joined.outputs (site x l) ↔ Close x ∧ w = stem x.member l := by
  have short : Sandhi.Short (TukJoin.vowel (site x l)) := .head _
  have long := TukJoin.disjoint _ short
  have touch : TukJoin.Touch (site x l) ↔ Close x := by
    simp [TukJoin.Touch,Close,site,h,Member.onset]
  have printed : TukJoin.span (site x l) true = stem x.member l := by
    simp [TukJoin.span,site,stem,h,Member.onset,TukJoin.Host.edge,GerundStem.Edge.value]
  rw [TukJoin.complete]
  simp [TukJoin.Domain,TukJoin.Optional,short,long,touch,printed]

-- connects: Panini.Certified.Sandhi | Panini.Whole.TukJoin | contact | The same measured member boundary gives either one long vowel or compulsory cch after short a. Both treatments preserve all material before that vowel.
theorem contact (x : Input) (l : Left) (w : Form) :
    w ∈ surface x l ↔ Close x ∧ w = stem x.member l := by
  cases h : x.member with
  | tree =>
    have val : (site x l).host.edge.front ++ [.aa] ++ (site x l).rest = stem .tree l := by
      simp [site,TukJoin.Host.edge,h,stem]
    by_cases k : merge (site x l) = true
    · have t := (merger x l h).mp k
      simp [surface,h,k,val,t]
    · have t : ¬Close x := fun a => k ((merger x l h).mpr a)
      simp [surface,h,k,t]
  | pupil =>
    simpa only [surface,h] using cluster x l h w

def candidates (x : Input) := [Left.reduced,.full].filter (offer x)

def run (x : Input) :=
  (candidates x).flatMap fun l => (surface x l).map fun w => (l,w)

def Domain (x : Input) := Scope x ∧ HiddenJoin.Joint x.scene ∧ Close x

def Reading (x : Input) (l : Left) (w : Form) :=
  Domain x ∧ Choice x l ∧ w = stem x.member l

-- connects: Panini.Whole.HiddenJoin | Panini.Whole.TukJoin | exact_run | A surviving compound candidate supplies the left edge for audible tuk while the vowel branch contracts aśvattha.
-- connects: Panini.Certified.WordJoins | Panini.Certified.Sandhi | exact_run | Restricting the name to sá before vowel merger prevents the extra ha from entering the resulting stem.
theorem exact_run (x : Input) (l : Left) (w : Form) :
    (l,w) ∈ run x ↔ Reading x l w := by
  have allLeft : l = .reduced ∨ l = .full := by cases l <;> decide
  simp [run,candidates,priority,allLeft,contact,Reading,Domain,and_assoc,and_left_comm,and_comm]

theorem progress (x : Input) : Domain x ↔ ∃ l w, Reading x l w := by
  constructor
  · intro h
    exact ⟨.reduced,_,h,fun _ => rfl,rfl⟩
  · rintro ⟨_,_,h,_,_⟩
    exact h

def grammar : Pass Input Left Form := ⟨Domain,Reading,run,exact_run,progress⟩

theorem continues (x : Input) (l : Left) (h : l ∈ candidates x) (c : Close x) :
    (l,stem x.member l) ∈ run x := by
  obtain ⟨d,j,p⟩ := (priority x l).mp (List.mem_filter.mp h).2
  exact (exact_run ..).mpr ⟨⟨d,j,c⟩,p,rfl⟩

def words (x : Input) := (grammar.outputs x).map write

def spelling (m : Member) (l : Left) :=
  (if l = .reduced then "s" else "sah") ++
    (if m = .tree then "āśvattha" else "acchātra")

theorem spelled (m : Member) (l : Left) : write (stem m l) = spelling m l := by
  cases m <;> cases l <;> rfl

theorem words_iff (x : Input) (w : String) :
    w ∈ words x ↔ Domain x ∧
     (w = spelling x.member .reduced ∨ (¬Named x ∧ w = spelling x.member .full)) := by
  rw [words,List.mem_map]
  constructor
  · rintro ⟨v,h,rfl⟩
    obtain ⟨l,d,c,e⟩ := (grammar.realizes x v).mp h
    change v = stem x.member l at e
    rw [e,spelled]
    cases l with
    | reduced => exact ⟨d,.inl rfl⟩
    | full => exact ⟨d,.inr ⟨fun n => (by cases c n),rfl⟩⟩
  · rintro ⟨d,rfl|⟨h,rfl⟩⟩
    · exact ⟨_,(grammar.realizes x _).mpr ⟨.reduced,d,fun _ => rfl,rfl⟩,spelled ..⟩
    · exact ⟨_,(grammar.realizes x _).mpr ⟨.full,d,fun n => (h n).elim,rfl⟩,spelled ..⟩

theorem distinguish (x : Input) :
    spelling x.member .full ∈ words x ↔ Domain x ∧ ¬Named x := by
  have sep : spelling x.member .full ≠ spelling x.member .reduced := by
    cases x.member <;> decide
  simp [words_iff,sep]

/-- Every boundary has at most one application. The optional long-vowel
route in TukJoin is unreachable even when full saha survives. -/
theorem one (x : Input) (l : Left) : (surface x l).length ≤ 1 := by
  cases h : x.member with
  | tree =>
    simp only [surface,h]
    split <;> simp
  | pupil =>
    let s := site x l
    have short : Sandhi.Short (TukJoin.vowel s) := .head _
    have long := TukJoin.disjoint _ short
    have mark : ¬ TukJoin.Marked s.host := fun e => e
    obtain ⟨a,b,c,_⟩ := TukJoin.tests s
    letI : Decidable (TukJoin.Touch s) := by unfold TukJoin.Touch; infer_instance
    have fixed : TukJoin.choices s = if TukJoin.Touch s then [TukJoin.Reason.short] else [] := by
      by_cases t : TukJoin.Touch s <;> simp [TukJoin.choices,a,b,c,mark,long,short,t]
    simp only [surface,h]
    change (TukJoin.joined.outputs s).length ≤ 1
    rw [TukJoin.joined,Pass.outputs_chain]
    by_cases t : TukJoin.Touch s <;>
      simp [Pass.outputs,TukJoin.insert,fixed,t,TukJoin.resolve]

/-- Finite evidence scans, two alternatives, no retries or recursion. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  have a := one x .reduced
  have b := one x .full
  by_cases p : offer x .reduced = true <;> by_cases q : offer x .full = true <;>
    simp [run,candidates,p,q] <;> omega

private def tree : Input :=
  {scene :=
     {particle := 7,key := "saha",noun := 8,stem := "aśvattha",number := .sg,
      indeclinables := [7],dependencies := [(8,7)],principal := 1,associate := 2,
      company := [(1,2)],events := [(1,11),(2,11)],speech := .assertion [1,2] []},
   member := .tree, names := [([7,8],1)]}

private def pupil : Input :=
  {tree with scene := {tree.scene with stem := "chātra"},member := .pupil,names := []}

/-- Stems underlying the three cited forms. -/
theorem witnesses :
    words tree = ["sāśvattha"] ∧ words pupil = ["sacchātra","sahacchātra"] := by
  exact ⟨rfl,rfl⟩

/-- Predictions with the naming evidence changed in isolation. In the
second case the name belongs only to the second token. -/
theorem contrast :
    words {tree with names := []} = ["sāśvattha","sahāśvattha"] ∧
    words {tree with names := [([8],2)]} = ["sāśvattha","sahāśvattha"] ∧
    words {tree with names := [([7,8],2)]} = ["sāśvattha","sahāśvattha"] := by
  exact ⟨rfl,rfl,rfl⟩

theorem controls :
    words {pupil with next := 4} = [] ∧ words {tree with next := 4} = [] ∧
    words {pupil with scene := {pupil.scene with key := "sākam"}} = [] ∧
    words {tree with scene := {tree.scene with events := [(1,11),(2,12)]}} = [] ∧
    words {pupil with scene := {pupil.scene with speech := .assertion [1] [(1,2)]}} = [] ∧
    words {tree with member := .pupil} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.CompanionWord
