import Panini.Whole.Manner
import Panini.Whole.Nominal
import Panini.Whole.YucName
import Panini.Derivation.HanCompounds
import Panini.Certified.AgentNouns

/-!
# Does a silent cvi still keep out instrumental lyuṭ?

HanCompounds.change_eq takes an overt choice and explicitly leaves lyuṭ
open. Manner stops with the unextended option or a changed left member.
Here the two histories arise together from observations on one patient.
Only the latter has a cvi entry, although after deletion neither carries
a spoken suffix. Its presence matters twice, for the vowel of the
quality and for the fate of the otherwise available 3.3.117 proposal.

* Kāśikā at 3.2.56 gives āḍhyaṅkaraṇam and six parallels. The final
  argument concerning lyuṭ excludes āḍhyīkaraṇam in this use. See also
  Nyāsa on attending to the source state and Tattvabodhinī's closing
  qualification about the rival interpretation.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.56.htm
* Siddhāntasudhānidhi III.2, āhnika 1, §56, immediately after the
  question acvau kim, gives āḍhyīkaraṇam specifically under lyuṭ.
  Its subsequent discussion explicitly contrasts the vṛttikāras.
  https://sa.wikisource.org/wiki/श्रीसिद्धान्तसुधानिधिः/अध्यायः_३-पादः_२/आह्निकम्_१
* Kāśikā and Nyāsa on the instrument as denotation, and on cvi
  with underlying subject of becoming, recitational i and loss of v.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.117.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.50.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.32.htm
* Left mum in the khit derivative, suffixal yu and neuter direct singular.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.67.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.24.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.107.htm

Unprefixed transitive kṛ. The patient is the subject of becoming.
The lexical key indexes the property in the supplied complete inventories.
An earlier state must actually be in view. The denotatum must identify
the means of making. Compare just the object-upapada khyun construction
and the cvi gati compound in lyuṭ. No claim about an independent noun
karaṇa, a free phrase, sāti, other suffixes or other readings of kṛ.
Rakta is outside the seven words, so its cvi instrumental here is a
prediction of the unopposed general provision. Only the homorganic
spelling of internal mum, ordinary neuter short-a paradigm at pause,
no accent. Case, cardinality, referents and fixed lexical analyses are
inputs. No grammatical judgment about a missing historical attestation.
-/

namespace Panini.Whole.ChangeKrt

open Batch Certified Derivation Integration Grammar
open B042 (Quality)
open B126 (Form)

inductive School where | kasika | sudha
  deriving DecidableEq

inductive Ending where | khyun | lyut
  deriving DecidableEq

structure Input where
  quality : Quality
  parts : List Manner.Part
  patient : Nat
  bearer : Nat
  origin : Option Nat
  tool : Nat
  denotes : Nat
  cas : B063.Case := .nom
  count : Nat := 1

/-- Numeric identities in the observation inventories. -/
def key : Quality → Nat
  | .adhya => 1 | .subhaga => 2 | .sthula => 3 | .palita => 4
  | .nagna => 5 | .andha => 6 | .priya => 7 | .rakta => 8

def body : Quality → Form
  | .adhya => [.aa,.p .«ḍh»,.p .y]
  | .subhaga => [.p .s,.p .u,.p .bh,.p .a,.p .g]
  | .sthula => [.p .s,.p .th,.uu,.p .l]
  | .palita => [.p .p,.p .a,.p .l,.p .i,.p .t]
  | .nagna => [.p .n,.p .a,.p .g,.p .n]
  | .andha => [.p .a,.p .n,.p .dh]
  | .priya => [.p .p,.p .r,.p .i,.p .y]
  | .rakta => [.p .r,.p .a,.p .k,.p .t]

theorem alignment (q : Quality) :
    Manner.iast (body q ++ [.p .a]) = q.text ∧
    Manner.iast (body q ++ [.ii]) = q.text.dropRight 1 ++ "ī" := by
  cases q <;> exact ⟨rfl,rfl⟩

def observe (x : Input) : Manner.Input :=
  ⟨key x.quality,x.patient,x.bearer,
   if x.origin == some x.patient then [x.parts] else [],.kr,[],.plain (body x.quality) .a⟩

def Gain (x : Input) :=
  x.origin = some x.patient ∧ x.bearer = x.patient ∧ x.parts ≠ [] ∧
    (∀ p ∈ x.parts, ∃ old, p.before = some old ∧ key x.quality ∉ old) ∧
    ∃ p ∈ x.parts, key x.quality ∈ p.after

def Domain (x : Input) := Gain x ∧ x.denotes = x.tool ∧ 0 < x.count

theorem observations (x : Input) : Manner.New (observe x) ↔ Gain x := by
  by_cases h : x.origin = some x.patient <;>
    simp [Manner.New,observe,Gain,h,and_assoc]

/-- The post-marker cvi is a taddhita. B126 supplies the singleton
v operation. The narrower kṛt-only lexical certificate would not apply. -/
def cvi : B126.Affix := ⟨.taddhita,[.c],[.p .v]⟩

structure Left where
  sounds : Form
  history : List B126.Affix
  deriving DecidableEq

def Left.hasCvi (l : Left) := l.history.contains cvi

def plain (q : Quality) : Left := ⟨body q ++ [.p .a],[]⟩
def changed (q : Quality) : Left := ⟨body q ++ [.ii],[cvi]⟩

def keep (q : Quality) : Manner.Surface → Option Left
  | .free => some (plain q)
  | .cvi w => some ⟨w ++ B126.viResidue cvi.body,[cvi]⟩
  | .sati _ => none

def histories (x : Input) :=
  (Manner.pipeline.outputs (observe x)).filterMap (keep x.quality)

theorem observed_iff (x : Input) :
    Manner.cviVote (observe x) = true ↔ Gain x := by
  rw [Manner.cvi_iff,Manner.CanCvi,observations]
  exact and_iff_left (.inl rfl)

-- connects: Panini.Whole.Manner | Panini.Batch.B126 | histories_eq | The optional derivation with ī retains the taddhita entry through singleton v loss. It coexists with the unchanged first member.
theorem histories_eq (x : Input) :
    histories x = if Manner.cviVote (observe x) then
      [plain x.quality,changed x.quality] else [] := by
  have f : Manner.vote (observe x) .free = Manner.cviVote (observe x) := by
    rw [Bool.eq_iff_iff,Manner.vote_iff,Manner.Eligible,Manner.cvi_iff]
    exact ⟨fun h => h.elim id (fun v => ⟨v.1,.inl rfl⟩),Or.inl⟩
  have c : Manner.vote (observe x) .cvi = Manner.cviVote (observe x) := by
    rw [Bool.eq_iff_iff,Manner.vote_iff,Manner.Eligible,Manner.cvi_iff]
  unfold histories
  rw [Manner.expansion,Manner.choices]
  simp only [List.filter_cons,f,c]
  cases h : Manner.cviVote (observe x) <;> cases u : Manner.vote (observe x) .sati <;> try rfl
  all_goals
    change [plain x.quality,⟨(body x.quality ++ [.ii]) ++ [],[cvi]⟩] =
      [plain x.quality,changed x.quality]
    rw [List.append_nil]
    rfl

/-! Two analyses of the proposed noun. Both use the same participant
test. In the general rule the question is the denotation of the noun.
The preceding gati stays in the caller's left history. -/

def frame (x : Input) (l : Left) : AgentNouns.Frame :=
  { base := .root "kṛ", word := x.quality.text, link := .object
    meaning := if x.denotes == x.tool then .instrument else .other
    heldBefore := (Manner.frame (observe x)).previously.getD true
    holdsAfter := (Manner.frame (observe x)).subsequently
    traits := (if x.origin == some x.patient then [.expressedSource] else []) ++
              (if l.hasCvi then [.cvi] else []) }

def grant (x : Input) (l : Left) :=
  AgentNouns.transform (AgentNouns.attach (frame x l) "khyun")

def veto (x : Input) (l : Left) :=
  AgentNouns.transform (AgentNouns.forbid (frame x l) "lyuṭ")

def ordinary (x : Input) : ActionRelations.Query :=
  let f : ActionRelations.Input :=
    {key := "kṛ",sounds := "kṛ",transitive := true,gender := .neut,
     sense := if x.denotes == x.tool then .means else .other}
  ⟨f,f.left,f.sounds,ActionRelations.add .lyut⟩

def general (x : Input) :=
  ActionRelations.applyOne ActionRelations.instrumentOrLocusTest .lyut .ordinary (ordinary x)

theorem general_iff (x : Input) : general x = true ↔ x.denotes = x.tool := by
  rw [general,ActionRelations.exactInstrumentOrLocus.iff_spec]
  by_cases h : x.denotes = x.tool <;>
    simp [ActionRelations.InstrumentOrLocusReading,ordinary,ActionRelations.Gives,
      ActionRelations.Result,ActionRelations.add,h]

private theorem lexical (q : Quality) :
    (q.text = "āḍhya" ∨ q.text = "subhaga" ∨ q.text = "sthūla" ∨
      q.text = "palita" ∨ q.text = "nagna" ∨ q.text = "andha" ∨ q.text = "priya") ↔
    q ≠ .rakta := by
  cases q <;> decide

theorem change_iff (x : Input) (l : Left) (h : Gain x) :
    AgentNouns.Change (frame x l) ↔ x.quality ≠ .rakta := by
  have seen := (Manner.observation _).mpr ((observations x).mpr h)
  simp [AgentNouns.Change,frame,seen.2.1,seen.2.2,h.1,lexical]

theorem grants (x : Input) (l : Left) (h : Gain x) :
    grant x l = true ↔ x.denotes = x.tool ∧ x.quality ≠ .rakta ∧ l.hasCvi = false := by
  rw [grant,AgentNouns.exactTransform.iff_spec,AgentNouns.TransformSpec]
  simp only [AgentNouns.attach,change_iff x l h]
  cases e : l.hasCvi <;> by_cases d : x.denotes = x.tool <;>
    simp [AgentNouns.Takes,AgentNouns.Bars,AgentNouns.formation_iff,frame,h.1,d,e]

theorem bars (x : Input) (l : Left) (h : Gain x) :
    veto x l = true ↔ x.denotes = x.tool ∧ x.quality ≠ .rakta ∧ l.hasCvi = true := by
  rw [veto,AgentNouns.exactTransform.iff_spec,AgentNouns.TransformSpec]
  simp only [AgentNouns.forbid,change_iff x l h]
  cases e : l.hasCvi <;> by_cases d : x.denotes = x.tool <;>
    simp [AgentNouns.Takes,AgentNouns.Bars,AgentNouns.formation_iff,frame,h.1,d,e]

/-- Only a gati compound is considered for the lyuṭ continuation.
The two readings disagree on the force of the inferred veto. -/
def select (s : School) (x : Input) (l : Left) : Option Ending :=
  if grant x l then some .khyun
  else if l.hasCvi && general x && !(s == .kasika && veto x l) then some .lyut
  else none

-- connects: Panini.Certified.AgentNouns | Panini.Certified.ActionRelations | priority | Both the general offer and the special prohibition are live at the cvi site. The unlisted quality has no special prohibition.
theorem priority (s : School) (x : Input) (h : Gain x) :
    select s x (plain x.quality) =
      (if x.denotes = x.tool ∧ x.quality ≠ .rakta then some .khyun else none) ∧
    select s x (changed x.quality) =
      (if x.denotes = x.tool ∧ (x.quality = .rakta ∨ s = .sudha) then some .lyut else none) := by
  have p : (plain x.quality).hasCvi = false := rfl
  have c : (changed x.quality).hasCvi = true := rfl
  have v : veto x (changed x.quality) = decide (x.denotes = x.tool ∧ x.quality ≠ .rakta) := by
    rw [Bool.eq_iff_iff,bars x _ h,c,decide_eq_true_eq,eq_self,and_true]
  simp only [select,Bool.and_eq_true,grants x _ h,v,general_iff,c,p]
  cases s <;> by_cases d : x.denotes = x.tool <;> by_cases q : x.quality = .rakta <;>
    simp [d,q]

/-- For the very same ī-final string, dropping the record would
incorrectly grant khyun and remove the veto. This is an audit of the
decision site, not an additional licensed input. -/
theorem erasure_changes_decision (x : Input) (h : Domain x) (q : x.quality ≠ .rakta) :
    let l := changed x.quality
    let forgotten := {l with history := []}
    l.sounds = forgotten.sounds ∧ B126.viResidue cvi.body = [] ∧
    general x = true ∧ veto x l = true ∧ select .kasika x l = none ∧
    grant x forgotten = true ∧ select .kasika x forgotten = some .khyun := by
  have g := (grants x {(changed x.quality) with history := []} h.1).mpr ⟨h.2.1,q,rfl⟩
  exact ⟨rfl,rfl,(general_iff _).mpr h.2.1,(bars _ _ h.1).mpr ⟨h.2.1,q,rfl⟩,
    by simp [(priority .kasika x h.1).2,q],g,by simp [select,g]⟩

/-! Reuse the existing khyun member with mum, guṇa, yu expansion
and nasal assimilation. The other branch uses the actual ī-final
member and the marker-free lyuṭ from YuVuStem. Nasal y and the guṇa
environment of this kṛ before the two suffixes are supplied. -/

def trial : EndingChanges.Glide :=
  ⟨.afterRoot,YuVuStem.residue .lyut,[0],['a','n','a']⟩

def right :=
  let suffix := if EndingChanges.glideRun trial then trial.output else trial.sounds
  YucName.nasalize ("k" ++ B174.guna 'ṛ' ++ String.mk suffix)

-- connects: Panini.Whole.YuVuStem | Panini.Certified.EndingChanges | right_eq | The retained yu from lyuṭ supplies the n that becomes retroflex after kar.
theorem right_eq : right = "karaṇa" := by
  have yes : EndingChanges.glideRun trial = true := by
    rw [EndingChanges.exactYuVu.iff_spec]
    exact ⟨.inl rfl,by decide,.inl ⟨(YuVuStem.citations .lyut).2.2.1,rfl⟩⟩
  unfold right
  rw [if_pos yes]
  rfl

def join (q : Quality) (l : Left) : Ending → Option String
  | .khyun => (HanCompounds.formed q .khyun).map Prod.snd
  | .lyut => some (Manner.iast l.sounds ++ right)

def stem (q : Quality) : Ending → String
  | .khyun => q.text ++ "ṅkaraṇa"
  | .lyut => q.text.dropRight 1 ++ "īkaraṇa"

theorem inserted (q : Quality) : join q (plain q) .khyun = some (stem q .khyun) := by
  cases q <;> rfl

theorem retained (q : Quality) : join q (changed q) .lyut = some (stem q .lyut) := by
  simp only [join,changed,right_eq,(alignment q).2,stem,String.append_assoc]
  rfl

def prepare (s : School) (x : Input) (l : Left) : Option (Ending × Nominal.Request) := do
  let a ← select s x l
  let w ← join x.quality l a
  return (a,⟨w,.neuter,x.cas,x.count⟩)

def start (s : School) (x : Input) :=
  if 0 < x.count then (histories x).filterMap (prepare s x) else []

def request (x : Input) (a : Ending) : Nominal.Request :=
  ⟨stem x.quality a,.neuter,x.cas,x.count⟩

def Wins (s : School) (q : Quality) : Ending → Prop
  | .khyun => q ≠ .rakta
  | .lyut => q = .rakta ∨ s = .sudha

def Prepared (s : School) (x : Input) (a : Ending) (m : Nominal.Request) :=
  Domain x ∧ Wins s x.quality a ∧ m = request x a

/-- An ordered description of the surviving routes, including the
unlisted case in which no khyun was possible in the first place. -/
def series (s : School) (q : Quality) : List Ending :=
  if q = .rakta then [.lyut]
  else if s = .sudha then [.khyun,.lyut] else [.khyun]

theorem series_iff (s : School) (q : Quality) (a : Ending) :
    a ∈ series s q ↔ Wins s q a := by
  by_cases h : q = .rakta <;> cases a <;> cases s <;> simp [h,series,Wins]

-- connects: Panini.Whole.Manner | Panini.Certified.AgentNouns | expansion | The actual pair of cvi histories drives a grant and a competing veto over one observation.
-- connects: Panini.Derivation.HanCompounds | Panini.Whole.YuVuStem | expansion | Carry the surviving ending to its corresponding left junction and right member.
theorem expansion (s : School) (x : Input) (d : Domain x) :
    start s x = (series s x.quality).map (fun a => (a,request x a)) := by
  obtain ⟨g,r,k⟩ := d
  obtain ⟨p,c⟩ := priority s x g
  rw [start,if_pos k,histories_eq,if_pos ((observed_iff _).mpr g)]
  by_cases n : x.quality = .rakta
  · simp [r,n] at p c
    rw [series,if_pos n]
    simp [List.filterMap_cons,prepare,n,p,c,retained,request]
  · rw [series,if_neg n]
    by_cases b : s = .sudha
    · simp [r,n,b] at p c
      rw [if_pos b]
      simp [List.filterMap_cons,prepare,b,p,c,inserted,retained,request]
    · simp [r,n,b] at p c
      rw [if_neg b]
      simp [List.filterMap_cons,prepare,p,c,inserted,request]

theorem rejection (s : School) (x : Input) (d : ¬ Domain x) : start s x = [] := by
  unfold start
  split
  · rename_i pos
    rw [histories_eq]
    split
    · rename_i found
      have g := (observed_iff _).mp found
      have n : x.denotes ≠ x.tool := fun h => d ⟨g,h,pos⟩
      obtain ⟨p,c⟩ := priority s x g
      simp [n] at p c
      simp [List.filterMap_cons,prepare,p,c]
    · rfl
  · rfl

theorem prepared_iff (s : School) (x : Input) (a : Ending) (m : Nominal.Request) :
    (a,m) ∈ start s x ↔ Prepared s x a m := by
  by_cases h : Domain x
  · rw [expansion _ _ h,List.mem_map]
    constructor
    · rintro ⟨e,w,eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨h,(series_iff ..).mp w,rfl⟩
    · rintro ⟨_,w,rfl⟩
      exact ⟨a,(series_iff ..).mpr w,rfl⟩
  · simp [rejection s x h,Prepared,h]

def first (s : School) : Pass Input Ending Nominal.Request where
  accepts := Domain
  allows := Prepared s
  run := start s
  checked := prepared_iff s
  progress := by
    intro x
    constructor
    · intro d
      by_cases e : x.quality = .rakta
      · exact ⟨.lyut,_,d,.inl e,rfl⟩
      · exact ⟨.khyun,_,d,e,rfl⟩
    · rintro ⟨_,_,d,_,_⟩
      exact d

/-- The retroflex inside karaṇa closes the live r window. A second
n in an inflection such as -ena or -āni stays dental on either route. -/
theorem transfer (q : Quality) (a : Ending) :
    Nominal.BaseOf (stem q a) ((stem q a).dropRight 1) ∧
    Retroflex.nasalAfter ((stem q a).dropRight 1) ≠ 'R' := by
  rw [← Nominal.parse_iff]
  cases q <;> cases a <;> decide

theorem safe (s : School) : (first s).Feeds (Nominal.grammar false) := by
  intro x a m p
  change Prepared s x a m at p
  rcases p with ⟨d,_,rfl⟩
  exact ⟨⟨_,(transfer x.quality a).1⟩,d.2.2⟩

def grammar (s : School) := (first s).chain (Nominal.grammar false) (safe s)

theorem continues {s : School} {x : Input} {a : Ending} {m : Nominal.Request}
    (h : (a,m) ∈ start s x) :
    ∃ u w, ((a,m,u),w) ∈ (grammar s).run x :=
  (first s).continues (Nominal.grammar false) (safe s) h

/-- The criterion uses the measured transition, independently described
suffix alternatives and the inverse case-number index of the final word. -/
def Reading (s : School) (x : Input) (w : String) :=
  Domain x ∧ ∃ a, Wins s x.quality a ∧ ∃ n, Nominal.Numbered x.count n ∧
    (x.cas,n) ∈ Paradigm.analyze (stem x.quality a) .neuter w

-- connects: Panini.Certified.AgentNouns | Panini.Whole.Nominal | sound_complete | The inferred bar on an otherwise offered lyuṭ removes precisely the ī-form from the competing declension histories.
-- connects: Panini.Certified.ActionRelations | Panini.Whole.Nominal | sound_complete | After actual cvi, an unopposed instrumental offer contributes its own stem to every requested neuter cell.
theorem sound_complete (s : School) (x : Input) (w : String) :
    w ∈ (grammar s).outputs x ↔ Reading s x w := by
  rw [(grammar s).realizes]
  change (∃ p : Ending × Nominal.Request × Nominal.History,
    Prepared s x p.1 p.2.1 ∧ Nominal.Licenses p.2.1 p.2.2 w) ↔ _
  constructor
  · rintro ⟨⟨a,m,h⟩,⟨d,g,e⟩,f⟩
    change m = request x a at e
    subst m
    exact ⟨d,a,g,(Nominal.inverse (request x a) w).mp ⟨h,f⟩⟩
  · rintro ⟨d,a,g,u⟩
    obtain ⟨h,f⟩ := (Nominal.inverse (request x a) w).mpr u
    exact ⟨⟨a,request x a,h⟩,⟨d,g,rfl⟩,f⟩

theorem progress (s : School) (x : Input) :
    Domain x ↔ ∃ w, w ∈ (grammar s).outputs x := by
  simp only [(grammar s).realizes]
  exact ((grammar s).progress x).trans exists_comm

def inflect (x : Input) (a : Ending) :=
  (Nominal.grammar false).outputs (request x a)

theorem outputs (s : School) (x : Input) (d : Domain x) :
    (grammar s).outputs x = (series s x.quality).flatMap (inflect x) := by
  rw [grammar,Pass.outputs_chain]
  change ((start s x).map Prod.snd).flatMap _ = _
  simp [expansion s x d,List.flatMap_map,Function.comp_def]
  rfl

theorem empty (s : School) (x : Input) (d : ¬ Domain x) :
    (grammar s).outputs x = [] := by
  rw [grammar,Pass.outputs_chain]
  change ((start s x).map Prod.snd).flatMap _ = _
  simp [rejection s x d]

/-- The two schools agree on the unlisted quality. On every listed
quality the second adds exactly one complete paradigm branch. -/
theorem difference (x : Input) (d : Domain x) :
    (grammar .sudha).outputs x = (grammar .kasika).outputs x ++
      (if x.quality = .rakta then [] else inflect x .lyut) := by
  rw [outputs _ _ d,outputs _ _ d]
  by_cases e : x.quality = .rakta <;> simp [series,e]

theorem size (x : Input) (a : Ending) (d : Domain x) :
    (inflect x a).length = if x.cas = .abl ∧ x.count = 1 then 2 else 1 := by
  unfold inflect
  rw [Nominal.agreement]
  change ((Paradigm.derive? (stem x.quality a) .neuter x.cas x.count).getD []).length = _
  rw [Paradigm.count_forms ((Nominal.parse_iff ..).mpr (transfer x.quality a).1)]
  have p : x.count ≠ 0 := Nat.ne_of_gt d.2.2
  by_cases k : x.count = 1 <;> by_cases t : x.count = 2 <;>
    simp [p,k,t,Paradigm.alternatives]

/-- Finite scans of the given inventories, at most three Manner paths,
two possible nominal requests and at most two pause alternatives each.
The bound is attained on the second reading in ablative singular. -/
theorem bound (s : School) (x : Input) : ((grammar s).outputs x).length ≤ 4 := by
  by_cases d : Domain x
  · rw [outputs _ _ d]
    by_cases e : x.quality = .rakta <;> cases s <;>
      simp [series,e,size x _ d] <;> split <;> decide
  · rw [empty _ _ d]
    decide

theorem instrumental (x : Input) (a : Ending) (c : x.cas = .instr) (k : x.count = 1) :
    inflect x a = [(stem x.quality a).dropRight 1 ++ "ena"] := by
  obtain ⟨p,b⟩ := transfer x.quality a
  rw [inflect,Nominal.agreement]
  change (Paradigm.derive? (stem x.quality a) .neuter x.cas x.count).getD [] = _
  rw [c,k,Paradigm.count_forms ((Nominal.parse_iff ..).mpr p)]
  change Paradigm.forms _ .neuter .instr .sg = _
  rw [(Paradigm.oblique_nasals ..).1,Paradigm.transparent_e,if_neg b]

def rich : Input :=
  {quality := .adhya,parts := [⟨some [4],[1,4]⟩],patient := 3,bearer := 3,
    origin := some 3,tool := 7,denotes := 7}

theorem cited :
    (grammar .kasika).outputs rich = ["āḍhyaṅkaraṇam"] ∧
    (grammar .sudha).outputs rich = ["āḍhyaṅkaraṇam","āḍhyīkaraṇam"] := by
  exact ⟨rfl,rfl⟩

theorem predictions :
    (grammar .kasika).outputs {rich with quality := .rakta,parts := [⟨some [],[8]⟩]} =
      ["raktīkaraṇam"] ∧
    (grammar .sudha).outputs {rich with cas := .instr} =
      ["āḍhyaṅkaraṇena","āḍhyīkaraṇena"] ∧
    (grammar .sudha).outputs {rich with cas := .abl} =
      ["āḍhyaṅkaraṇāt","āḍhyaṅkaraṇād","āḍhyīkaraṇāt","āḍhyīkaraṇād"] := by
  exact ⟨rfl,rfl,rfl⟩

theorem controls :
    (grammar .kasika).outputs {rich with origin := none} = [] ∧
    (grammar .sudha).outputs {rich with bearer := 4} = [] ∧
    (grammar .sudha).outputs {rich with parts := [⟨some [1],[1]⟩]} = [] ∧
    (grammar .kasika).outputs {rich with parts := [⟨none,[1]⟩]} = [] ∧
    (grammar .sudha).outputs {rich with denotes := 3} = [] ∧
    (grammar .kasika).outputs {rich with count := 0} = [] ∧
    ¬ Reading .kasika rich "āḍhyīkaraṇam" ∧
    ¬ Reading .sudha rich "āḍhyīṅkaraṇam" := by
  rw [← sound_complete,← sound_complete,cited.1,cited.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide,by decide⟩

end Panini.Whole.ChangeKrt
