import Panini.Whole.CopyStem
import Panini.Whole.MakeKrt
import Panini.Whole.YuVuStem
import Panini.Whole.Nominal
import Panini.Certified.RootFormation
import Panini.Certified.UsageConditions
import Panini.Certified.GradeLocus
import Panini.Certified.StemChanges

/-!
# Why the copy has o but the radical yields uv

Kāśikā and Nyāsa give loluvaḥ and popuvaḥ under 1.1.4 and 2.4.74.
The Nyāsa explicitly orders copying, copy guṇa, pacādi ac, yaṅ-luk,
the bar on the second guṇa and uvaṅ. The cause is the suffix ac,
not the class of vowels. The loss is internal because 3.1.32
designates the whole complex. A deleted c alone could not do this.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.74.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.22.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.77.htm

Only the optional intensive branch of bare lū in cutting and pū in
purifying, ordinary masculine agent nominative singular at pause.
Lexical senses, effective ya and pacādi entries with their restrictions
are supplied. CopyStem's analysed host and Nominal's short-a stem are
derived here. CopyChanges and IntenseBase stop with surviving yaṅ.
No independent luk, Vedic noncopy, accent or other kṛts. The alternative
with av below is a diagnostic prediction of a mistaken loss analysis.
-/
namespace Panini.Whole.BasisLoss

open Batch Certified
open B126 (Form)
open VerbAlternation (Text)

inductive Root where | cut | purify
  deriving DecidableEq

def onset : Root → B123.C
  | .cut => .l
  | .purify => .p

def slp (s : Form) : Text := s.map (Integration.Strong.slp ∘ Grammar.Phonemes.from126)
def first (r : Root) := B126.Phone.p (CopyStem.consSound (onset r))
def key (r : Root) := String.mk (slp [first r]) ++ "ū"
def host (r : Root) := B123.Host.two [onset r] .uu [.y] .a []
def complex (r : Root) : RootFormation.Complex := ⟨key r,[.localAffix .yan]⟩
def isRoot (r : Root) :=
  RootFormation.run RootFormation.giveStatus ⟨complex r,.dhatu (complex r)⟩

structure Input where
  root : Root
  sense : ClassMarkers.Sense
  use : ClassMarkers.AgentSite

def proposed (x : Input) :=
  let h : ClassMarkers.Host := ⟨key x.root,[]⟩
  ClassMarkers.run ClassMarkers.general
    ⟨h,⟨[.consonant (String.mk (slp [first x.root])),.vowel "ū"],false,x.sense⟩,h,.attach "yaṅ"⟩

def Intensive (x : Input) := x.sense = .repeated ∨ x.sense = .intense

theorem proposed_iff (x : Input) : proposed x = true ↔ Intensive x := by
  rw [proposed,ClassMarkers.exactIntensive.iff_spec]
  have sh : ClassMarkers.Shape [.consonant (String.mk (slp [first x.root])),.vowel "ū"] :=
    (ClassMarkers.shape_iff _).mp rfl
  have a : key x.root ≠ "śubh.shine" := by cases x.root <;> decide
  have b : key x.root ≠ "ruc.shine" := by cases x.root <;> decide
  simp [ClassMarkers.General,ClassMarkers.same,ClassMarkers.answer,ClassMarkers.IntensiveUse,
    Intensive,sh,a,b]

theorem whole (r : Root) : isRoot r = true :=
  (RootFormation.exactRoot.iff_spec _).mpr ⟨⟨[],.yan,rfl⟩,rfl⟩

def ctx : CopyStem.Context := {inside := .yang}
def copied (x : Input) : List Form :=
  if proposed x && isRoot x.root then
    CopyStem.pipeline.outputs (ctx,.root 0 (host x.root)) else []

def short (r : Root) : Form := [first r,.p .u,first r,.uu,.p .y,.p .a]

-- connects: Panini.Certified.ClassMarkers | Panini.Whole.CopyStem | copies | Supply a permitted yaṅ and the designated whole host for ordinary doubling and reduction.
theorem copies (x : Input) : copied x = if proposed x then [short x.root] else [] := by
  have ok : CopyStem.Licensed ctx := .inl ⟨rfl,.inr rfl⟩
  simp only [copied,whole,Bool.and_true,Pass.outputs,CopyStem.progress ctx _ _ ok]
  cases x.root <;> rfl

def raised (s : Form) := s.take 1 ++ [.p .o]
def copyTrial (s : Form) := CopyStem.copy .yan (s.take 2) (raised s)
def intensiveBase (s : Form) := raised s ++ s.drop 2
def entry (s : Form) : ClassMarkers.Host :=
  ⟨Integration.Nasal.spell (s.map Grammar.Phonemes.from126),[]⟩

def grants (a : ClassMarkers.AgentSite) (s : Form) :=
  ClassMarkers.run ClassMarkers.agentAffix ⟨entry s,a,entry s,"ac"⟩

def name (r : Root) : ClassMarkers.Host :=
  ⟨match r with | .cut => "lolūya" | .purify => "popūya",[]⟩

def Domain (x : Input) :=
  Intensive x ∧ x.use.agent = true ∧ ClassMarkers.EntryOf (name x.root) x.use .paci

-- connects: Panini.Certified.RepeatedBase | Panini.Certified.ClassMarkers | agent_iff | Grade the reduced first occurrence before matching the pacādi entry against the whole intensive.
theorem agent_iff (r : Root) (a : ClassMarkers.AgentSite) :
    (RepeatedBase.intensiveGrade (copyTrial (short r)) &&
      grants a (intensiveBase (short r))) = true ↔
      a.agent = true ∧ ClassMarkers.EntryOf (name r) a .paci := by
  have g : RepeatedBase.GradeSpec (copyTrial (short r)) :=
    ⟨.inl rfl,.p .u,[.p .o],.inr (.inl ⟨rfl,rfl⟩),[first r],rfl,rfl⟩
  have e : entry (intensiveBase (short r)) = name r := by cases r <;> rfl
  simp [Bool.and_eq_true,RepeatedBase.exactGrade.iff_spec,g,grants,e,
    ClassMarkers.exactAgentAffix.iff_spec,ClassMarkers.AgentAffix,
    ClassMarkers.same,ClassMarkers.answer]

/- The ac log is reused only for its marker, audible body and class.
Its unrelated 3.2.14 grant in MakeKrt is never used. -/
def ac := MakeKrt.affix .ac
def luk (s : Form) (next : String) : UsageConditions.Intensive :=
  ⟨"yaṅ",some next,slp s,⟨"",[],[],[]⟩,.dependent⟩

def radical (r : Root) := (intensiveBase (short r)).take 4
def body (s : Form) := slp s.dropLast
def last (s : Form) := s.getLastD (.p .a)
def offer (s : Form) : VerbAlternation.Site :=
  {left := body s,trial := (slp [last s]).headD '?',right := [],a := ac,
   out := body s ++ B175.guna ((slp [last s]).headD '?')}

def kind (r : Root) : GradeLocus.Loss := if isRoot r then .rootPart else .suffix

/-- Compare two occurrence IDs. The erased c is logged separately. -/
def obstacle (s : Form) (cause trigger : Nat) (k : GradeLocus.Loss) : GradeLocus.Query :=
  let p : GradeLocus.Position := ⟨(offer s).left.length,(last s).radical,.regular⟩
  ⟨{target := ⟨⟨.grade .guna,false,[p]⟩,p,.guna⟩,trigger,
    ardha := (offer s).a.cls == .ardha,
    events := [.deletion trigger .marker,.deletion cause k]},.block⟩

def veto (s : Form) (cause trigger : Nat) (k : GradeLocus.Loss) :=
  GradeLocus.issue GradeLocus.afterLoss (obstacle s cause trigger k)

-- connects: Panini.Certified.GradeLocus | Panini.Whole.MakeKrt | veto_iff | Only loss of a part of the root due to the same ārdhadhātuka ac can stop the second guṇa.
theorem veto_iff (r : Root) (i j : Nat) (k : GradeLocus.Loss) :
    veto (radical r) i j k = true ↔ i = j ∧ k = .rootPart := by
  have a := (Absolutives.exactRemainder.iff_spec _).mpr (MakeKrt.history .ac).2.2.2
  change Absolutives.assigns (MakeKrt.designation .ac) .ardhadhatuka = true at a
  have cl : ac.cls = .ardha := by simp [ac,MakeKrt.affix,a]
  have ok : GradeLocus.licensed (obstacle (radical r) i j k).data.target :=
    ⟨rfl,rfl,List.mem_singleton_self _,.inr (.inl (by cases r <;> rfl))⟩
  rw [veto,GradeLocus.exactLoss.iff_spec,GradeLocus.lostPart,and_iff_right ok]
  simp [obstacle,offer,cl,eq_comm]

def uv (s : Form) : StemChanges.Simple :=
  {source := .root,left := body s,last := (offer s).trial,
   following := {tag := .other,sounds := ac.text},out := body s ++ ['u','v']}

def finish (s : Form) (k : GradeLocus.Loss) : Option String := do
  guard (VerbAlternation.regularRun (offer s))
  if veto s 1 1 k then
    guard (StemChanges.extended (uv s))
    return String.mk ((uv s).out ++ ac.text)
  else
    let z ← YuVuStem.pieces (offer s).out
    return String.mk ((offer s).out.dropLast ++ YuVuStem.write z ++ ac.text)

def stem : Root → String
  | .cut => "loluva" | .purify => "popuva"

-- connects: Panini.Certified.GradeLocus | Panini.Certified.StemChanges | priority | The positive grade offer is blocked, leaving root-final ū available for uvaṅ before a.
theorem priority (r : Root) :
    finish (radical r) (kind r) = some (stem r) := by
  have g : VerbAlternation.Regular (offer (radical r)) :=
    ⟨(VerbAlternation.free_iff _).mp rfl,rfl,
      ['o'],.inr (.inl ⟨.inr (by cases r <;> rfl),rfl⟩),by cases r <;> rfl⟩
  have e : StemChanges.Extended (uv (radical r)) :=
    ⟨⟨'a',[],rfl,by decide⟩,.inr ⟨.inl (.inl rfl),.inr (by cases r <;> rfl),rfl⟩⟩
  have h := (veto_iff r 1 1 (kind r)).mpr ⟨rfl,by simp [kind,whole]⟩
  simp only [finish,(VerbAlternation.exactRegular.iff_spec _).mpr g,h,
    (StemChanges.exactExtended.iff_spec _).mpr e,if_true]
  cases r <;> rfl

def build (r : Root) (a : ClassMarkers.AgentSite) (s : Form) : Option String :=
  let full := intensiveBase s
  let base := full.take (full.length - 2)
  if RepeatedBase.intensiveGrade (copyTrial s) && grants a full then
    if UsageConditions.intensive (luk base "ac") then finish base (kind r) else none
  else none

def prepare (x : Input) := (copied x).filterMap (build x.root x.use)

-- connects: Panini.Certified.UsageConditions | Panini.Certified.GradeLocus | prepared | Dependent yaṅ-luk from the agent suffix supplies the root loss that bars precisely its grade.
theorem prepared (x : Input) [Decidable (Domain x)] :
    prepare x = if Domain x then [stem x.root] else [] := by
  have l : UsageConditions.intensive (luk (radical x.root) "ac") = true :=
    (UsageConditions.exactIntensive.iff_spec _).mpr ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  have b : (intensiveBase (short x.root)).take
      ((intensiveBase (short x.root)).length - 2) = radical x.root := by cases x.root <;> rfl
  rw [prepare,copies]
  by_cases hi : Intensive x
  · rw [if_pos ((proposed_iff x).mpr hi)]
    by_cases ha : x.use.agent = true ∧ ClassMarkers.EntryOf (name x.root) x.use .paci
    · rw [List.filterMap_cons,build,if_pos (show Domain x from ⟨hi,ha⟩)]
      rw [if_pos ((agent_iff x.root x.use).mpr ha),b,if_pos l,priority]
      rfl
    · rw [List.filterMap_cons,build,if_neg (show ¬Domain x from fun h => ha h.2)]
      rw [if_neg (mt (agent_iff x.root x.use).mp ha)]
      rfl
  · simp [proposed_iff,hi,if_neg (show ¬Domain x from fun h => hi h.1)]

def nom (s : String) : Nominal.Request := ⟨s,.masc,.nom,1⟩
def words (x : Input) := (prepare x).flatMap fun s => (Nominal.grammar false).outputs (nom s)
def cited : Root → String
  | .cut => "loluvaḥ" | .purify => "popuvaḥ"

-- connects: Panini.Certified.GradeLocus | Panini.Whole.Nominal | progress | The surviving ū supplies uv in the stem handed to ordinary masculine nominative singular inflection.
theorem progress (x : Input) [Decidable (Domain x)] :
    words x = if Domain x then [cited x.root] else [] := by
  rw [words,prepared]
  split
  · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Nominal.agreement]
    cases x.root <;> rfl
  · rfl

theorem sound_complete (x : Input) (w : String) :
    w ∈ words x ↔ Domain x ∧ w = cited x.root := by
  classical
  rw [progress]
  split <;> simp_all

/-- A finite lexical scan, a singleton copy pipeline and one acyclic
continuation through inflection. No search fuel or recursive retries. -/
theorem bound (x : Input) : (words x).length ≤ 1 := by
  classical
  rw [progress]
  split <;> simp

def sample (r : Root) : Input := ⟨r,.repeated,⟨true,[],[⟨.paci,name r,[]⟩]⟩⟩
theorem attested :
    words (sample .cut) = ["loluvaḥ"] ∧ words (sample .purify) = ["popuvaḥ"] := by
  decide +kernel

theorem controls :
    words {sample .cut with sense := .other} = [] ∧
    words {sample .cut with use := (sample .purify).use} = [] ∧
    UsageConditions.intensive (luk (radical .cut) "aṇ") = false ∧
    veto (radical .cut) 2 1 .rootPart = false ∧
    finish (radical .cut) .suffix = some "lolava" ∧
    "lolavaḥ" ∉ words (sample .cut) := by
  decide +kernel

end Panini.Whole.BasisLoss
