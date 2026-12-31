import Panini.Certified.AgreementEndings
import Panini.Certified.Retention
import Panini.Certified.RootReplacements
import Panini.Whole.Pass

/-!
# From a perfect ending to a pair of occurrences or a fixed participle

The input is analysed. A finite cell is tested for active liṭ, with its
entitlement assumed upstream. A prospective kvasu is already selected.
We do not infer that entitlement from the root. We take the doubling
branch where Vedic usage permits omission. The three fixed participles
are included in both registers, only at kvasu. Their finite forms lie
outside this fragment.

For the active series the p relevant to 1.2.5 belongs to the original
tiṅ position. The output retains the marked citation of its replacement.
We project only the k behaviour relevant here, with no independent ṅ
source. The lexical scope is the entries below before grade, loss of
consonants in the copy, subsequent changes of the suffix or declension.
In the ordinary branch the second block is the effective base. In the
fixed branch the result already includes vas. Nothing here interprets
a pair of raw blocks as a finished word.

Kāśikā and Nyāsa on the final cluster and inherited apit condition,
active series, non-doubling, timing and the joint śvi alternative
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.5.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.12.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.17.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.30.htm
-/

namespace Panini.Whole.PerfectBase

open Batch.B123 Certified Certified.RootReplacements

inductive Lexeme where
  | vac | svap | yaj | grah | vyadh | vrashc | shvi | dash | sah | mih
  deriving DecidableEq

def Lexeme.root : Lexeme → Root
  | .vac => .vac | .svap => .svap | .yaj => .yaj | .grah => .grah
  | .vyadh => .vyadh | .vrashc => .vrashc | .shvi => .shvi
  | _ => .other

def Lexeme.source : Lexeme → Source
  | .dash => .dashGive | .sah => .sahBear | .mih => .mihSprinkle
  | _ => .other

def Lexeme.entry : Lexeme → Reduplication.LiEntry
  | .dash => .dash | .sah => .sah | .mih => .mih
  | _ => .other

def Lexeme.full : Lexeme → Block
  | .vac => Batch.B123.vac | .svap => Batch.B123.svap
  | .yaj => Batch.B123.yaj | .grah => Batch.B123.grah
  | .vyadh => Batch.B123.vyadh | .vrashc => Batch.B123.vrashc
  | .shvi => Reduplication.shvi
  | .dash => daash | .sah => Batch.B123.sah | .mih => Batch.B123.mih

def Lexeme.sounds : Lexeme → Retention.Root
  | .vac => ⟨.other,.v,[.a,.c],.other⟩
  | .svap => ⟨.svap,.s,[.v,.a,.p],.other⟩
  | .yaj => ⟨.other,.y,[.a,.j],.other⟩
  | .grah => ⟨.grah,.g,[.r,.a,.h],.other⟩
  | .vyadh => ⟨.other,.v,[.y,.a,.dh],.other⟩
  | .vrashc => ⟨.other,.v,[.r,.a,.«ś»,.c],.other⟩
  | .shvi => ⟨.other,.«ś»,[.v,.i],.other⟩
  | .dash => ⟨.other,.d,[.a,.«ś»],.other⟩
  | .sah => ⟨.other,.s,[.a,.h],.other⟩
  | .mih => ⟨.other,.m,[.i,.h],.other⟩

def Ordinary (w : Lexeme) := w ≠ .dash ∧ w ≠ .sah ∧ w ≠ .mih

inductive Target where
  | finite (c : AgreementEndings.Cell)
  | participle (register : Register)
  deriving DecidableEq

structure Request where
  word : Lexeme
  target : Target
  before : List (Option Retention.Root) := []

inductive History where
  | finite (ending : String) (kit : Bool)
  | kvasu (register : Register)
  deriving DecidableEq

def History.k : History → Bool
  | .finite _ b => b
  | .kvasu _ => true

def History.suffix : History → Affix
  | .finite .. => .lit
  | .kvasu _ => .kvasu

inductive ResultForm where
  | pair (occurrences : Block × Block)
  | fixed (part : Participle)
  deriving DecidableEq

/-- Only the direct adjacency and the old p marker matter at this step.
Arbitrary earlier constituents remain present in the atideśa query. -/
def position (x : Request) (c : AgreementEndings.Cell) : Retention.Request :=
  {left := x.before ++ [some x.word.sounds], suffix := .lit, result := .asK,
   markers := if (Batch.B061.basic c.row c.slot).pit then [.p] else [],
   front := .ordinary (match c.slot with
     | .madSg => .th | .praPl => .u | .uttDu => .v | .uttPl => .m
     | _ => .a)}

def Weak (x : Request) (c : AgreementEndings.Cell) :=
  c.number ≠ .sg ∧ ¬ Retention.FinalCluster x.word.sounds.tokens

theorem k_ground (x : Request) (c : AgreementEndings.Cell) (h : c.pada = .para) :
    Retention.perfect (position x c) = true ↔ Weak x c := by
  have after : Retention.After (position x c) (fun r => ¬ Retention.FinalCluster r.tokens) ↔
      ¬ Retention.FinalCluster x.word.sounds.tokens := by
    constructor
    · rintro ⟨pre,r,e,t⟩
      change x.before ++ [some x.word.sounds] = pre ++ [some r] at e
      have k : x.word.sounds = r := by
        simpa using congrArg List.getLast? e
      exact k.symm ▸ t
    · exact fun t => ⟨x.before,x.word.sounds,rfl,t⟩
  have pit : Sound.p ∉ (position x c).markers ↔ c.number ≠ .sg := by
    rcases c with ⟨m,p,g,n⟩
    change p = .para at h
    subst p
    cases g <;> cases n <;>
      simp [position,AgreementEndings.Cell.slot,AgreementEndings.Cell.row,Batch.B061.basic,
        Batch.B061.Ending.pit,Batch.B061.plain]
  rw [Retention.exactPerfect.iff_spec,Retention.perfectSpec,after,pit]
  simp only [Weak,show (position x c).suffix = .lit from rfl,
    show (position x c).result = .asK from rfl,true_and,and_true,and_comm]

def histories (x : Request) : List History :=
  match x.target with
  | .finite c => (AgreementEndings.perfect c).map fun s =>
      .finite s (Retention.perfect (position x c))
  | .participle reg => [.kvasu reg]

def Selected (x : Request) (t : History) :=
  match x.target,t with
  | .finite c,.finite s k => c.mode = AgreementEndings.Mode.lit ∧ c.pada = Batch.B062.Pada.para ∧
      AgreementEndings.series[c.index]? = some s ∧ (k = true ↔ Weak x c)
  | .participle r,.kvasu r' => r = r'
  | _,_ => False

theorem selected_iff (x : Request) (t : History) :
    t ∈ histories x ↔ Selected x t := by
  have action (c : AgreementEndings.Cell) (s : String) :
      s ∈ AgreementEndings.perfect c ↔ c.mode = .lit ∧ c.pada = .para ∧
        AgreementEndings.series[c.index]? = some s := by
    simpa only [AgreementEndings.test_iff,AgreementEndings.perfectSpec] using
      AgreementEndings.exactPerfectActive.iff_spec ⟨c,s⟩
  cases ht : x.target with
  | participle r => cases t <;> simp [histories,Selected,ht,eq_comm]
  | finite c =>
    cases t with
    | kvasu _ => simp [histories,Selected,ht]
    | finite s k =>
      simp only [histories,Selected,ht,List.mem_map,History.finite.injEq]
      constructor
      · rintro ⟨_,a,rfl,rfl⟩
        obtain ⟨m,p,f⟩ := (action _ _).mp a
        exact ⟨m,p,f,k_ground x c p⟩
      · rintro ⟨m,p,f,b⟩
        refine ⟨s,(action _ _).mpr ⟨m,p,f⟩,rfl,?_⟩
        exact Bool.eq_iff_iff.mpr ((k_ground x c p).trans b.symm)

def env (w : Lexeme) (t : History) : Environment :=
  {root := w.root, suffix := t.suffix, it := if t.k then [.k] else []}

/-- A fresh, single-nucleus host. The earlier and later blocks coincide
at this point, before any change restricted to the earlier one. -/
def site (w : Lexeme) (t : History) (b : Block) : Reduplication.Doubling :=
  ⟨.root 0 (.one b), w.entry, (match t with
     | .finite .. => .lit | .kvasu _ => .kvasu), .other, false,
     .copied (double (.one b))⟩

theorem trigger (w : Lexeme) (t : History) (b : Block) :
    Reduplication.perform Reduplication.litSite (site w t b) = true ↔
      t.suffix = .lit ∨ Ordinary w := by
  have d : Reduplication.Regular (site w t b) := by
    refine ⟨0,.one b,rfl,Or.inl ⟨double (.one b),rfl,Or.inl ?_⟩⟩
    exact (Reduplication.exactFirst.iff_spec _).mp (by simp [Reduplication.licenseCopy,
      Reduplication.secondSite])
  rw [Reduplication.exactLit.iff_spec,Reduplication.Perfect,and_iff_left d]
  cases w <;> cases t <;> simp [site,History.suffix,Lexeme.entry,Ordinary]

/-- Project the lexical analysis into the planner for the two raw
occurrences. A missing reading yields no regular path. -/
def pairs (w : Lexeme) (t : History) : List (Block × Block) :=
  (analyse w.root).toList.flatMap (doubleChange (env w t))

def PairReading (w : Lexeme) (k : Bool) (p : Block × Block) :=
  ∃ r, reading w.root = some r ∧
    ((w = .shvi ∧ (p = (r.full,r.full) ∨ p = (r.reduced,r.reduced))) ∨
     (w ≠ .shvi ∧ p = (r.reduced,if k then r.reduced else r.full)))

private theorem pair_law (w : Lexeme) (t : History) (p : Block × Block) :
    CopyLaw ⟨env w t,p⟩ ↔ PairReading w t.k p := by
  have ph : Perfect (env w t) := by cases t <;> first | exact Or.inl rfl | exact Or.inr rfl
  simp only [CopyLaw,ph,show (env w t).level = .direct from rfl,true_and]
  obtain ⟨a,b⟩ := p
  cases w <;> cases k : t.k <;>
    simp [PairReading,PairLaw,env,k,Lexeme.root,reading,RootChanged,
      Reduplication.shu,Reduplication.shvi]

theorem pairs_iff (w : Lexeme) (t : History) (p : Block × Block) :
    p ∈ pairs w t ↔ PairReading w t.k p := by
  have ph : RootReplacements.perfect (env w t) = true := by cases t <;> rfl
  rw [← pair_law,← exactCopies.iff_spec]
  simp only [copies,ph,show attach (env w t) = true from rfl,Bool.true_and,pairs]
  change _ ↔ (analyse w.root).any _ = true
  cases analyse w.root <;> simp [List.contains_iff_mem]

def single (w : Lexeme) : Option Participle :=
  (cite w.source).map fun b =>
    ⟨.parasmai,(kvasuBase b).text ++ [.con .v,.vow .a,.con .s]⟩

theorem single_iff (w : Lexeme) (reg : Register) (p : Participle) :
    p ∈ (single w).toList ↔ PartLaw ⟨reg,w.source,[.kvasu],p⟩ := by
  rw [← exactParticiple.iff_spec]
  cases e : cite w.source <;> simp [single,perfectPart,e]

/-- The eligibility part of the doubling test is independent of the
host. Below we also verify it on each actual effective second block. -/
def useCopy (w : Lexeme) (t : History) :=
  Reduplication.litSite (site w t w.full)

theorem useCopy_iff (w : Lexeme) (t : History) :
    useCopy w t = true ↔ t.suffix = .lit ∨ Ordinary w := by
  rw [← trigger w t w.full]
  simp [useCopy,Reduplication.perform,site,Reduplication.choices]

def project (w : Lexeme) (t : History) : List ResultForm :=
  if useCopy w t then (pairs w t).map ResultForm.pair
  else (single w).toList.map ResultForm.fixed

def ReadingFor (w : Lexeme) (t : History) : ResultForm → Prop
  | .pair p => PairReading w t.k p
  | .fixed p => ∃ reg, t = .kvasu reg ∧ PartLaw ⟨reg,w.source,[.kvasu],p⟩

private theorem from_pair {w : Lexeme} {k : Bool} {p : Block × Block}
    (h : PairReading w k p) : Ordinary w := by
  obtain ⟨r,a,_⟩ := h
  cases w <;> simp [Ordinary,Lexeme.root,reading] at a ⊢

private theorem from_fixed {w : Lexeme} {r : Register} {p : Participle}
    (h : PartLaw ⟨r,w.source,[.kvasu],p⟩) : ¬ Ordinary w := by
  intro hw
  have e : w.source = .other := by
    cases w <;> simp [Ordinary,Lexeme.source] at hw ⊢
  simp [PartLaw,e] at h

theorem project_iff (w : Lexeme) (t : History) (o : ResultForm) :
    o ∈ project w t ↔ ReadingFor w t o := by
  cases o with
  | pair p =>
    simp [project,ReadingFor,apply_ite (fun l => ResultForm.pair p ∈ l),
      pairs_iff,useCopy_iff]
    exact fun h => Or.inr (from_pair h)
  | fixed p =>
    cases t with
    | finite s k =>
      have e := (useCopy_iff w (.finite s k)).mpr (Or.inl rfl)
      simp [ReadingFor,project,e]
    | kvasu r =>
      by_cases h : Ordinary w
      · have e := (useCopy_iff w (.kvasu r)).mpr (Or.inr h)
        simp [ReadingFor,project,e]
        exact fun a => from_fixed a h
      · have e : useCopy w (.kvasu r) ≠ true := by simp [useCopy_iff,History.suffix,h]
        simp [ReadingFor,project,e,single_iff w r]

def run (x : Request) : List (History × ResultForm) :=
  (histories x).flatMap fun t => (project x.word t).map fun o => (t,o)

def Admitted (x : Request) : Prop :=
  match x.target with
  | .finite c => c.mode = .lit ∧ c.pada = .para ∧ Ordinary x.word
  | .participle _ => True

def Derivation (x : Request) (t : History) (o : ResultForm) :=
  Selected x t ∧ ReadingFor x.word t o

-- connects: Panini.Certified.AgreementEndings | Panini.Certified.Retention | exact | The same liṭ position determines the replacement citation and the inherited p test for kit.
-- connects: Panini.Certified.Reduplication | Panini.Certified.RootReplacements | exact | The kvasu exception preempts copying. All other admitted histories feed the actual marker into the two lexical groups.
theorem exact (x : Request) (t : History) (o : ResultForm) :
    (t,o) ∈ run x ↔ Derivation x t o := by
  simp only [run,List.mem_flatMap,List.mem_map,Prod.mk.injEq,selected_iff,
    project_iff,Derivation]
  constructor
  · rintro ⟨_,s,_,r,rfl,rfl⟩
    exact ⟨s,r⟩
  · rintro ⟨s,r⟩
    exact ⟨t,s,o,r,rfl,rfl⟩

/-- Existence of a concrete path for every licensed history. -/
private theorem normal_path (w : Lexeme) (t : History) (h : Ordinary w) :
    ∃ o, ReadingFor w t o := by
  have a : ∃ r, reading w.root = some r := by
    cases w <;> simp [Ordinary,Lexeme.root,reading] at h ⊢
  obtain ⟨r,f⟩ := a
  by_cases e : w = .shvi
  · exact ⟨.pair (r.full,r.full),r,f,Or.inl ⟨e,Or.inl rfl⟩⟩
  · exact ⟨.pair (r.reduced,if t.k then r.reduced else r.full),r,f,Or.inr ⟨e,rfl⟩⟩

theorem progress (x : Request) :
    Admitted x ↔ ∃ t o, Derivation x t o := by
  cases e : x.target with
  | finite c =>
    simp only [Admitted,e]
    constructor
    · rintro ⟨m,p,w⟩
      let t := History.finite (Batch.B061.perfectActive c.slot).citation
        (Retention.perfect (position x c))
      obtain ⟨o,h⟩ := normal_path _ t w
      refine ⟨t,o,?_,h⟩
      simp only [Selected,e,t]
      exact ⟨m,p,AgreementEndings.activeIndex c p,k_ground x c p⟩
    · rintro ⟨t,o,s,r⟩
      cases t <;> simp only [Selected,e] at s
      · refine ⟨s.1,s.2.1,?_⟩
        cases o with
        | pair _ => exact from_pair r
        | fixed _ => simp [ReadingFor] at r
  | participle r =>
    simp only [Admitted,e,true_iff]
    by_cases h : Ordinary x.word
    · obtain ⟨o,a⟩ := normal_path _ (.kvasu r) h
      exact ⟨.kvasu r,o,by simp [Selected,e],a⟩
    · have a : ∃ b, cite x.word.source = some b := by
        cases hw : x.word <;> simp [Ordinary,hw,Lexeme.source,cite] at h ⊢
      obtain ⟨b,f⟩ := a
      let p : Participle := ⟨.parasmai,(kvasuBase b).text ++ [.con .v,.vow .a,.con .s]⟩
      exact ⟨.kvasu r,.fixed p,by simp [Selected,e],r,rfl,
        (single_iff _ r p).mp (by simp [single,f,p])⟩

def pipeline : Pass Request History ResultForm :=
  ⟨Admitted,Derivation,run,exact,progress⟩

theorem productive (x : Request) : run x ≠ [] ↔ Admitted x :=
  (pipeline.productive x).symm

/-- Reconstruct the pre-copy choice from the *two* affirmative root
licenses, independently of the pair algorithm. Their common ground in
this particular fragment is kit. Other ṅit derivations are excluded. -/
def early (w : Lexeme) (t : History) (b : Block) :=
  applyRoot .first firstTrigger ⟨env w t,b⟩ ||
  applyRoot .second secondTrigger ⟨env w t,b⟩

theorem early_iff {w : Lexeme} {r : Reading} (h : reading w.root = some r)
    (t : History) (b : Block) :
    early w t b = true ↔ t.k = true ∧ b = r.reduced := by
  have n : w.root ≠ .fromVe := by cases w <;> simp [Lexeme.root]
  have a : w.root ≠ .prach := by cases w <;> simp [Lexeme.root]
  rw [early,Bool.or_eq_true,RootReplacements.exactFirst.iff_spec,
    RootReplacements.exactSecond.iff_spec]
  cases k : t.k <;> cases g : r.group <;>
    simp [FirstLaw,SecondLaw,RootReplacements.Result,env,h,g,k,n,a]

/-- A trace can be replayed using just the two root tests and the
special joint choice. The prospective participle occupies the liṭ
position, as in RootReplacements.Perfect. A negative root test leaves
the second occurrence full while the first alone changes. -/
def Replay (w : Lexeme) (t : History) (p : Block × Block) : Prop :=
  (w = .shvi ∧ Reduplication.directRun ⟨.shvi,[.lit],p⟩ = true) ∨
  (w ≠ .shvi ∧ ∃ r, reading w.root = some r ∧ p.1 = r.reduced ∧
    (early w t p.2 = true ∨ (early w t r.reduced ≠ true ∧ p.2 = r.full)))

theorem replay_iff (w : Lexeme) (t : History) (p : Block × Block) :
    PairReading w t.k p ↔ Replay w t p := by
  by_cases h : w = .shvi
  · subst w
    simp [PairReading,Replay,Reduplication.exactShvi.iff_spec,Reduplication.DirectShvi,
      Reduplication.OptionalShu,Lexeme.root,reading,Reduplication.shvi,Reduplication.shu]
  simp only [PairReading,Replay,Ne,h,false_and,false_or,not_false_eq_true,true_and]
  constructor
  · rintro ⟨r,hr,rfl⟩
    refine ⟨r,hr,rfl,?_⟩
    simp only [early_iff hr]
    cases t.k <;> simp
  · rintro ⟨r,hr,a,b⟩
    refine ⟨r,hr,Prod.ext a ?_⟩
    simp only [early_iff hr] at b
    cases k : t.k <;> simpa [k] using b

-- connects: Panini.Certified.RootReplacements | Panini.Certified.Reduplication | effective | Each output replays the positive group test or its absence, with joint śvi priority and the regular doubling trigger on the effective second block.
theorem effective (x : Request) (t : History) (p : Block × Block) :
    (t,.pair p) ∈ run x ↔ Selected x t ∧
      Reduplication.perform Reduplication.litSite (site x.word t p.2) = true ∧
      Replay x.word t p := by
  rw [exact,Derivation,ReadingFor,trigger,← replay_iff]
  exact and_congr_right fun _ => ⟨fun h => ⟨Or.inr (from_pair h),h⟩,fun h => h.2⟩

theorem no_copy {x : Request} {t : History} {p : Participle}
    (h : (t,.fixed p) ∈ run x) (b : Block) :
    Reduplication.perform Reduplication.litSite (site x.word t b) = false := by
  obtain ⟨_,r,rfl,f⟩ := (exact _ _ _).mp h
  rw [← Bool.not_eq_true,trigger]
  simp [History.suffix,from_fixed f]

/-- No search fuel. Each pass traverses finite lists. At most one
agreement history survives, and only the joint choice can branch. -/
theorem bounded (x : Request) : (run x).length ≤ 2 := by
  have limit (w : Lexeme) (t : History) : (project w t).length ≤ 2 := by
    unfold project
    split
    · simp only [List.length_map,pairs]
      cases analyse w.root with
      | none => simp
      | some r =>
        simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
        unfold doubleChange
        split <;> try simp
        split <;> split <;> simp
    · cases single w <;> simp
  unfold run histories
  cases x.target with
  | participle r => simpa using limit x.word (.kvasu r)
  | finite c =>
    dsimp only
    unfold AgreementEndings.perfect
    split
    · simpa using limit x.word (.finite (Batch.B061.perfectActive c.slot).citation
        (Retention.perfect (position x c)))
    · simp

def finite (w : Lexeme) (n : Batch.B062.Number) : Request :=
  {word := w,target := .finite ⟨.lit,.para,.prathama,n⟩}

def uc : Block := ⟨[],.u,[.c]⟩

/-- Vac changes only in the first block before ṇal. Before atus its
base is already uc. A final cluster still defeats the apit path. -/
theorem contrast :
    run (finite .vac .sg) = [(.finite "ṇal" false,.pair (uc,vac))] ∧
    run (finite .vac .du) = [(.finite "atus" true,.pair (uc,uc))] ∧
    run (finite .vrashc .du) =
      [(.finite "atus" false,.pair (⟨[.v],.rv,[.sh,.c]⟩,vrashc))] := by
  exact ⟨rfl,rfl,rfl⟩

open Reduplication (shvi shu)

theorem joint_choice :
    run (finite .shvi .du) = [(.finite "atus" true,.pair (shvi,shvi)),
      (.finite "atus" true,.pair (shu,shu))] ∧
    (.finite "atus" true,.pair (shu,shvi)) ∉ run (finite .shvi .du) ∧
    (.finite "atus" true,.pair (shvi,shu)) ∉ run (finite .shvi .du) := by
  decide +kernel

theorem participles :
    run {word := .vac,target := .participle .vedic} =
      [(.kvasu .vedic,.pair (uc,uc))] ∧
    run {word := .sah,target := .participle .ordinary} =
      [(.kvasu .ordinary,.fixed ⟨.parasmai,
        [.con .s,.vow .aa,.con .h,.con .v,.vow .a,.con .s]⟩)] ∧
    run {word := .mih,target := .participle .vedic} =
      [(.kvasu .vedic,.fixed ⟨.parasmai,
        [.con .m,.vow .ii,.con .ddh,.con .v,.vow .a,.con .s]⟩)] := by
  exact ⟨rfl,rfl,rfl⟩

theorem controls :
    run {word := .vac,target := .finite ⟨.lat,.para,.prathama,.sg⟩} = [] ∧
    run {word := .vac,target := .finite ⟨.lit,.atma,.prathama,.sg⟩} = [] ∧
    (.finite "atus" true,.pair (uc,vac)) ∉ run (finite .vac .du) ∧
    (.kvasu .ordinary,.pair (sah,sah)) ∉ run {word := .sah,target := .participle .ordinary} := by
  decide +kernel

end Panini.Whole.PerfectBase
