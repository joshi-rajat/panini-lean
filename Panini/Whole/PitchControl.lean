import Panini.Whole.Pass
import Panini.Whole.StriyaSlot
import Panini.Whole.EkaCopy
import Panini.Certified.KrtFormation
import Panini.Certified.FeminineAffixes
import Panini.Certified.RootFormation
import Panini.Certified.AccentBases
import Panini.Certified.Sandhi
import Panini.Certified.PitchConditions
import Panini.Certified.WordEndings

/-!
# A high vowel lost to yaṇ before instrumental ṭā

The Kāśikā contrasts kartrā and hartrā from tṛc with the homophonous
tṛn analyses. Only the tṛc formations enter here. The next rule and the
Nyāsa give brahmabandhvā and vīrabandhvā with ūṅ. They explain both
the accent of the coalesced ū and the svarita after its replacement by v.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.174.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.175.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.4.htm

Assume the regular tṛc branch with lexical grades kar and har, or an
already compounded feminine bahuvrīhi in bandhu under the human-class
reading used by the Nyāsa. The u in the latter enters coalescence low.
The tṛc and ūṅ residues are read from marked records. At the second
junction both paths have the same initially low instrumental singular.
Spelling is SLP1. Patterns count nuclei and record independent accents.
The contact theorem allows any preceding SLP1 material at the two edges.
The complete derivation is restricted to the four lexical analyses.
No tṛn, dhātu-glide, n-substitute, nadī target, other vibhakti or
connected-speech treatment. No claim of ungrammaticality outside the path.

Two total passes with at most one record each. The suP recital is
finite, and the string, marker and tone scans recurse on lists.
-/

namespace Panini.Whole.PitchControl
open Batch Certified
open B132 (Pattern Tone lows nuclei)

inductive Root where | make | take
  deriving DecidableEq
inductive First where | brahma | vira
  deriving DecidableEq

inductive History where
  | primary (root : Root) (role : KrtFormation.Role)
  | kin (first : First) (kind : FeminineAffixes.ClassUse) (dependent : Bool)

structure Input where
  history : History
  cas : B063.Case := .instr
  number : B063.Count := .sg

def Qualified : History → Prop
  | .primary _ r => r = .agent
  | .kin _ k d => k = .humanKind ∧ d = false

def Domain (i : Input) :=
  Qualified i.history ∧ i.cas = .instr ∧ i.number = .sg

def agent (v : Root) (r : KrtFormation.Role) : KrtFormation.Query :=
  let x : KrtFormation.Input := {key := match v with
    | .make => "kṛñ"
    | .take => "hṛñ"}
  ⟨x,KrtFormation.assemble x r "tṛc"⟩

def woman (p : First) (k : FeminineAffixes.ClassUse) (d : Bool) :
    FeminineAffixes.Query :=
  let first := match p with | .brahma => "brahma" | .vira => "vīra"
  let w := first ++ "bandhu"
  ⟨{word := w,kind := k,dependent := d,bahuvrihi := true,first,last := "bandhu"},
    .attach w .ung⟩

def grant : History → Bool
  | .primary v r => KrtFormation.run KrtFormation.agents (agent v r)
  | .kin p k d => FeminineAffixes.check FeminineAffixes.humanU (woman p k d)

theorem grant_iff (h : History) : grant h = true ↔ Qualified h := by
  cases h with
  | primary v r =>
    rw [grant,KrtFormation.exactAgents.iff_spec]
    simp [KrtFormation.Parses,agent,KrtFormation.assemble,Qualified]
  | kin p k d =>
    rw [grant,FeminineAffixes.exactHumanU.iff_spec]
    have a : FeminineAffixes.Ends (woman p k d).s 'u' :=
      (FeminineAffixes.ends_iff ..).mp (by cases p <;> rfl)
    have b : ¬ FeminineAffixes.BeforeFinal (woman p k d).s 'y' :=
      mt (FeminineAffixes.penult_iff ..).mpr (by cases p <;> exact Bool.eq_false_iff.mp rfl)
    simp only [FeminineAffixes.humanUSpec,a,b,not_false_eq_true,true_and]
    simp [FeminineAffixes.Principal,FeminineAffixes.Appends,woman,Qualified,and_comm]

inductive Edge where | trc | ung
  deriving DecidableEq

def pieces : Edge → List B008.Piece
  | .trc => B008.analyse (.affix false false)
      [.c (.stop .dental .voiceless),B008.oral .vocalicR,.c (.stop .palatal .voiceless)]
  | .ung => B008.analyse (.affix false false)
      [B008.oral .uu,.c (.stop .velar .nasal)]

def citProbe (grade : String) : AccentBases.Ask :=
  let markers := (pieces .trc).filterMap fun
    | .marker (.c (.stop .palatal .voiceless)) => some 'c'
    | _ => none
  ⟨{base := grade, ending := "tf",markers},B132.acute (nuclei grade) 0⟩

def joinU : Sandhi.Window :=
  ⟨Sandhi.basic .u,Sandhi.uu,true,[Sandhi.uu]⟩

def affixU : RootFormation.Query RootFormation.Accent (List B032.Marked) :=
  ⟨⟨[.vowel 'U'],false,false⟩,[(.vowel 'U',some .udatta)]⟩

def contraction : WordEndings.Union :=
  ⟨.low,.high,true,false,⟨.uu,.low,false⟩,⟨.uu,.high,false⟩⟩

def oldPitch (p : String) : Edge → Tone
  | .trc =>
    if (pieces .trc).flatMap B008.Piece.overt ==
         [.c (.stop .dental .voiceless),B008.oral .vocalicR] &&
       AccentBases.cit (citProbe p)
    then (citProbe p).out.getLast?.getD .low else .low
  | .ung =>
    if (pieces .ung).flatMap B008.Piece.overt == [B008.oral .uu] &&
       RootFormation.run (RootFormation.marked .udatta) affixU &&
       Sandhi.homogeneous joinU && WordEndings.highUnion contraction
    then .udatta else .low

-- connects: Panini.Certified.AccentBases | Panini.Certified.WordEndings | source_high | Final acute from surviving c-marked tṛc or from coalescence of low u with the high ūṅ vowel.
theorem source_high (p : String) (e : Edge) : oldPitch p e = .udatta := by
  cases e with
  | trc =>
    have m : (citProbe p).f.markers = ['c'] := rfl
    have a : AccentBases.cit (citProbe p) = true := by
      rw [AccentBases.exactCit.iff_spec]
      refine ⟨by rw [m]; simp,rfl,?_,?_⟩
      · change nuclei p + 1 - 1 < nuclei p + 1
        omega
      · change B132.acute (nuclei p) 0 =
          B132.acute (nuclei p + 1 - 1) (nuclei p + 1 - (nuclei p + 1 - 1) - 1)
        congr 1 <;> omega
    have t : ((pieces .trc).flatMap B008.Piece.overt ==
        [.c (.stop .dental .voiceless),B008.oral .vocalicR]) = true := rfl
    simp only [oldPitch,t,a,Bool.and_self,if_true]
    change (lows (nuclei p) ++ [Tone.udatta]).getLast?.getD .low = .udatta
    simp
  | ung =>
    have a : RootFormation.acuteReading affixU := .inr ⟨[],'U',[],rfl,rfl⟩
    have b := (Sandhi.exactHomogeneous.iff_spec joinU).mp rfl
    have c := (WordEndings.exactHighUnion.iff_spec contraction).mp rfl
    have t : ((pieces .ung).flatMap B008.Piece.overt == [B008.oral .uu]) = true := rfl
    simp only [oldPitch,t,Bool.and_eq_true,RootFormation.exactAcute.iff_spec,
      Sandhi.exactHomogeneous.iff_spec,WordEndings.exactHighUnion.iff_spec,a,b,c,
      and_self,if_true]

structure Site where
  pre : String
  edge : Edge
  old : Tone
  prior : Tone
  deriving DecidableEq

def before : History → String
  | .primary .make _ => "kar"
  | .primary .take _ => "har"
  | .kin .brahma _ _ => "brahmaban"
  | .kin .vira _ _ => "vIraban"

def edgeOf : History → Edge
  | .primary .. => .trc
  | .kin .. => .ung

def stem (p : String) (e : Edge) := p ++ match e with
  | .trc => "tf"
  | .ung => "DU"

def endingA : RootFormation.Query RootFormation.Accent (List B032.Marked) :=
  ⟨⟨[.vowel 'A'],true,false⟩,[(.vowel 'A',some .anudatta)]⟩

def incoming : Tone :=
  if EkaCopy.residue .instrumental == [B008.oral .aa] &&
     RootFormation.run RootFormation.lower endingA then .low else .udatta

theorem incoming_low : incoming = .low := by
  have a : RootFormation.lowReading endingA :=
    ⟨.inl rfl,.inr ⟨[],'A',[],rfl,rfl⟩⟩
  have b : (EkaCopy.residue .instrumental == [B008.oral .aa]) = true := rfl
  simp only [incoming,b,Bool.and_eq_true,RootFormation.exactLow.iff_spec,a,and_self,if_true]

def site (h : History) : Site :=
  ⟨before h,edgeOf h,oldPitch (before h) (edgeOf h),incoming⟩

def prepare (i : Input) : List (String × Site) :=
  let x := site i.history
  if grant i.history then
    ((Striya.ending ⟨stem x.pre x.edge,.stem⟩ i.cas i.number).filter
      (· == EkaCopy.tag .instrumental)).map fun u => (u,x)
  else []

def Prepared (i : Input) (u : String) (s : Site) :=
  Domain i ∧ u = "ṭā" ∧ s = ⟨before i.history,edgeOf i.history,.udatta,.low⟩

private theorem cell (c : B063.Case) (n : B063.Count) :
    B063.sup c n = EkaCopy.tag .instrumental ↔ c = .instr ∧ n = .sg := by
  cases c <;> cases n <;> decide

-- connects: Panini.Whole.StriyaSlot | Panini.Certified.FeminineAffixes | prepare_iff | The eligible derivative and the selected number must supply the same marked instrumental before yaṇ.
theorem prepare_iff (i : Input) (u : String) (s : Site) :
    (u,s) ∈ prepare i ↔ Prepared i u s := by
  simp only [prepare,List.mem_ite_nil_right,grant_iff,List.mem_map,List.mem_filter,
    Striya.ending_iff,Prod.mk.injEq,beq_iff_eq,Prepared,Domain]
  constructor
  · rintro ⟨g,w,⟨⟨_,rfl⟩,z⟩,rfl,rfl⟩
    exact ⟨⟨g,(cell ..).mp z⟩,z,by simp [site,source_high,incoming_low]⟩
  · rintro ⟨⟨g,c,n⟩,rfl,rfl⟩
    exact ⟨g,"ṭā",⟨⟨.inl rfl,by rw [c,n]; rfl⟩,rfl⟩,rfl,
      by simp [site,source_high,incoming_low]⟩

def bases : Pass Input String Site where
  accepts := Domain
  allows := Prepared
  run := prepare
  checked := prepare_iff
  progress _ := ⟨fun h => ⟨"ṭā",_,h,rfl,rfl⟩,fun ⟨_,_,h⟩ => h.1⟩

/-! The vowel that enters yaṇ has ceased to be an accent seat.
Keep separately the original proposal, the result after 175, and
the actual marked word after 8.2.4. -/

def glide : Edge → Sandhi.Window
  | .trc => ⟨Sandhi.basic .«ṛ»,Sandhi.aa,true,[Sandhi.basic .r,Sandhi.aa]⟩
  | .ung => ⟨Sandhi.uu,Sandhi.aa,true,[Sandhi.basic .v,Sandhi.aa]⟩

def changed (s : Site) := String.mk (s.pre.toList ++ match s.edge with
  | .trc => ['t','r']
  | .ung => ['D','v'])

def marked (s : Site) (t : Tone) : Pattern := lows (nuclei (changed s)) ++ [t]

def probe (s : Site) : PitchConditions.Glide :=
  ⟨⟨{base := changed s,ending := "A",caseNo := 3,priorEnding := [s.prior]},
    marked s .udatta⟩,.yan,s.old,false,
    match s.edge with | .trc => .nominal | .ung => .uung⟩

def Ready (s : Site) := s.old = .udatta ∧ s.prior = .low

def offer (s : Site) :=
  Sandhi.beforeVowel Sandhi.yan (glide s.edge) &&
    PitchConditions.promote (probe s) && s.prior == .low

private theorem actual (s : Site) : PitchConditions.Actual (probe s) := by
  apply (PitchConditions.actual_iff _).mp
  rcases s with ⟨p,e,t,u⟩
  cases e <;> simp only [PitchConditions.actual,probe,changed,String.toList,
    List.reverse_append] <;> rfl

private theorem peak (s : Site) : AccentBases.EndingHigh (probe s).q := by
  refine ⟨show 1 ≠ 0 by decide,?_,?_⟩
  · change nuclei (changed s) + 1 - 1 < nuclei (changed s) + 1
    omega
  · let n := nuclei (changed s)
    change B132.acute n 0 = B132.acute (n + 1 - 1) (n + 1 - (n + 1 - 1) - 1)
    congr 1 <;> omega

-- connects: Panini.Certified.Sandhi | Panini.Certified.PitchConditions | offer_iff | Both joined contacts actually produce a consonant-preceded glide and an acute proposal exactly for an acute source and low ṭā.
theorem offer_iff (s : Site) : offer s = true ↔ Ready s := by
  have g : Sandhi.BeforeVowel Sandhi.yanRows (glide s.edge) :=
    (Sandhi.exactGlide.iff_spec _).mp (by cases s.edge <;> rfl)
  have w : AccentRemainders.FeminineOrWeak (PitchConditions.following (probe s)) :=
    (AccentRemainders.feminineOrWeak_iff _).mp rfl
  simp only [offer,Bool.and_eq_true,Sandhi.exactGlide.iff_spec,g,
    PitchConditions.exactPromotion.iff_spec,PitchConditions.Promote,actual,w,peak,
    true_and,and_true,beq_iff_eq,Ready]
  rfl

def afterVeto (s : Site) :=
  let p := (probe s).q.out
  let cleared := p.map AccentRemainders.clearAcute
  if PitchConditions.prevent ⟨probe s,cleared⟩ then cleared else p

def postTone : Edge → Tone
  | .trc => .udatta
  | .ung => .low

private theorem flat (n : Nat) :
    (lows n).map AccentRemainders.clearAcute = lows n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Tone.low :: lows n).map _ = _
    rw [List.map_cons,ih]
    rfl

theorem veto_effect (s : Site) (h : Ready s) :
    afterVeto s = marked s (postTone s.edge) := by
  have prom := (PitchConditions.exactPromotion.iff_spec _).mp
    ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ((offer_iff s).mpr h)).1).2)
  let p := (probe s).q.out
  have c : AccentRemainders.ClearedAux p (p.map AccentRemainders.clearAcute) :=
    (AccentRemainders.cleared_iff ⟨(probe s).q.f,p,p.map AccentRemainders.clearAcute⟩).mp rfl
  have veto : PitchConditions.prevent ⟨probe s,p.map AccentRemainders.clearAcute⟩ = true ↔
      s.edge = .ung := by
    rw [PitchConditions.exactPrevention.iff_spec]
    change (PitchConditions.Promote (probe s) ∧ _ ∧ _ ∧ _ ∧
      AccentRemainders.ClearedAux p (p.map AccentRemainders.clearAcute)) ↔ _
    simp only [prom,c,true_and,and_true]
    cases e : s.edge <;> simp [probe,e]
  change (if PitchConditions.prevent ⟨probe s,p.map AccentRemainders.clearAcute⟩ then
    p.map AccentRemainders.clearAcute else p) = _
  by_cases e : s.edge = .ung
  · rw [if_pos (veto.mpr e),e]
    simp [p,probe,postTone,marked,flat,AccentRemainders.clearAcute]
  · rw [if_neg (mt veto.mp e)]
    have q : s.edge = .trc := by cases a : s.edge <;> simp_all
    rw [q]
    rfl

def toPitch : Tone → WordEndings.Tone
  | .udatta => .high
  | .low => .low
  | .svarita => .svarita

def fall (s : Site) (p : Pattern) : WordEndings.AfterGlide :=
  ⟨match s.edge with | .trc => .r | .ung => .v,
   some (toPitch s.old),⟨.aa,toPitch (p.getLast?.getD .low),false⟩,
   ⟨.aa,.svarita,false⟩⟩

def finish (s : Site) (p : Pattern) :=
  if WordEndings.glideAccent (fall s p) then p.dropLast ++ [.svarita] else p

def finalTone : Edge → Tone
  | .trc => .udatta
  | .ung => .svarita

-- connects: Panini.Certified.PitchConditions | Panini.Certified.WordEndings | resolved | The prevention leaves precisely the low nucleus required by the later svarita, whereas a surviving acute excludes that later operation.
theorem resolved (s : Site) (h : Ready s) :
    finish s (afterVeto s) = marked s (finalTone s.edge) := by
  rw [veto_effect s h]
  cases e : s.edge <;> simp [finish,WordEndings.exactGlideAccent.iff_spec,
    WordEndings.GlideAccentSpec,fall,e,h.1,postTone,finalTone,marked,toPitch]

abbrev Trace := Pattern × Pattern
abbrev Result := String × Pattern

def tune (s : Site) : List (Trace × Result) :=
  let p := afterVeto s
  if offer s then [(((probe s).q.out,p),(changed s ++ "A",finish s p))] else []

def Tuned (s : Site) (t : Trace) (o : Result) :=
  Ready s ∧ t = (marked s .udatta,marked s (postTone s.edge)) ∧
    o = (changed s ++ "A",marked s (finalTone s.edge))

theorem tune_iff (s : Site) (t : Trace) (o : Result) :
    (t,o) ∈ tune s ↔ Tuned s t o := by
  simp only [tune,List.mem_ite_nil_right,List.mem_singleton,Prod.mk.injEq,offer_iff,Tuned]
  apply and_congr_right
  intro h
  rw [resolved s h,veto_effect s h]
  rfl

def tones : Pass Site Trace Result where
  accepts := Ready
  allows := Tuned
  run := tune
  checked := tune_iff
  progress _ := ⟨fun h => ⟨_,_,h,rfl,rfl⟩,fun ⟨_,_,h⟩ => h.1⟩

theorem feeds : bases.Feeds tones := by
  rintro _ _ s ⟨_,_,rfl⟩
  exact ⟨rfl,rfl⟩

def derive := bases.chain tones feeds

/-- The independent spelling and tone criterion does not inspect any
local decision, glide, proposed pitch pattern or intermediate trace. -/
def Reading : History → Result → Prop
  | .primary v _, out =>
    out = ((match v with | .make => "kar" | .take => "har") ++ "trA",
      [.low,.udatta])
  | .kin p _ _, out =>
    out = ((match p with | .brahma => "brahma" | .vira => "vIra") ++ "banDvA",
      [.low,.low,.low,.svarita])

private theorem readback (h : History) (o : Result) :
    let s : Site := ⟨before h,edgeOf h,.udatta,.low⟩
    o = (changed s ++ "A",marked s (finalTone s.edge)) ↔ Reading h o := by
  cases h with
  | primary v _ => cases v <;> rfl
  | kin p _ _ => cases p <;> rfl

-- connects: Panini.Whole.StriyaSlot | Panini.Certified.PitchConditions | derive_iff | Exact sound and tone outcomes from semantic role or feminine class, number and case through both successive pitch decisions.
theorem derive_iff (i : Input) (o : Result) :
    o ∈ derive.outputs i ↔ Domain i ∧ Reading i.history o := by
  rw [Pass.realizes]
  change (∃ t : String × Site × Trace, Prepared i t.1 t.2.1 ∧ Tuned t.2.1 t.2.2 o) ↔ _
  constructor
  · rintro ⟨⟨_,s,_⟩,⟨h,_,rfl⟩,_,_,e⟩
    exact ⟨h,(readback _ _).mp e⟩
  · rintro ⟨h,e⟩
    let s : Site := ⟨before i.history,edgeOf i.history,.udatta,.low⟩
    exact ⟨("ṭā",s,marked s .udatta,marked s (postTone s.edge)),
      ⟨h,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,(readback _ _).mpr e⟩

theorem progress (i : Input) : Domain i ↔ ∃ o, o ∈ derive.outputs i := by
  constructor
  · intro h
    let s : Site := ⟨before i.history,edgeOf i.history,.udatta,.low⟩
    exact ⟨(changed s ++ "A",marked s (finalTone s.edge)),
      (derive_iff i _).mpr ⟨h,(readback _ _).mp rfl⟩⟩
  · rintro ⟨o,h⟩
    exact ((derive_iff i o).mp h).1

theorem bound (i : Input) : (derive.run i).length ≤ 1 := by
  have b : (prepare i).length ≤ 1 := by
    have once (x : String) := Striya.once ⟨x,.stem⟩ i.cas i.number (.inl rfl)
    simp only [prepare,once]
    split
    · simp only [List.length_map]
      exact List.length_filter_le ..
    · decide
  change ((prepare i).flatMap _).length ≤ 1
  cases e : prepare i with
  | nil => decide
  | cons a xs =>
    rw [e,List.length_cons] at b
    have z : xs = [] := List.length_eq_zero_iff.mp (by omega)
    rcases a with ⟨u,s⟩
    simp only [z,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map]
    change (tune s).length ≤ 1
    unfold tune
    split <;> simp

def maker : Input := {history := .primary .make .agent}
def kin : Input := {history := .kin .vira .humanKind false}

theorem examples :
    derive.outputs maker = [("kartrA",[.low,.udatta])] ∧
    derive.outputs kin = [("vIrabanDvA",[.low,.low,.low,.svarita])] ∧
    derive.outputs {history := .primary .take .agent} = [("hartrA",[.low,.udatta])] ∧
    derive.outputs {history := .kin .brahma .humanKind false} =
      [("brahmabanDvA",[.low,.low,.low,.svarita])] := by decide

theorem exclusions :
    ("kartrA",[.low,.svarita]) ∉ derive.outputs maker ∧
    ("vIrabanDvA",[.low,.low,.low,.udatta]) ∉ derive.outputs kin ∧
    derive.outputs {maker with number := .du} = [] ∧
    derive.outputs {kin with cas := .dat} = [] ∧
    derive.outputs {history := .primary .make .object} = [] ∧
    derive.outputs {history := .kin .vira .individual false} = [] ∧
    tune {site maker.history with old := .low} = [] := by decide

end Panini.Whole.PitchControl
