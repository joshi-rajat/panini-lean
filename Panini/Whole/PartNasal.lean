import Panini.Certified.PronounScope
import Panini.Whole.SatChoice
import Panini.Whole.StriyaGround
import Panini.Whole.Pass
import Panini.Grammar.Phonemes
import Panini.Batch.B003
import Panini.Certified.Absolutives
import Panini.Certified.PastStems
import Panini.Certified.Bases
import Panini.Certified.Declension
import Panini.Certified.NasalPositions
import Panini.Certified.AccentRemainders

/-!
# Why tudatī and tudantī differ in more than spelling

The two long ī environments here are the newly formed feminine stem
and a neuter participle's direct dual. The distinct histories survive
up to the accent decision. Within either environment, the live śa of
tudādi allows a choice. The śap default and śyan force n. Only a
surviving *unaugmented* stem can supply the ending accent of 6.1.173.

Input is ordinary agentive usage with the same participant in agreement,
a supplied pada and source sign, and a lexical analysis in one of three
regular classes. Supply the root allomorph just before the theme (e.g.
dīv for div), including any already processed left material. No lexical
exception, theme loss, reduplication, glide exception to nadī, or
competing feminine instruction. The prior pitch tier belongs to the
contracted stem before num. Its length is checked, its lexical origin is
supplied. An absent accent result means *no proposal by this accent rule*.
No further accent resolution, inflection of the feminine or external sandhi.

The verbal designation sat of 3.2.127 and the numeral designation
ṣaṭ of 1.1.24–25 have different tests. Apply the veto in 4.1.10 to
the numeral flag only. We assume the participle has no lexical entry
among the seven svasrādi nouns.

Readings and examples from the Kāśikā and Nyāsa
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.25.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.127.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.80.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.173.htm
-/

namespace Panini.Whole.PartNasal
open Batch Certified
open B163 (Stem Phone Theme)
open Grammar.Phonemes (slp)
open Integration.Nasal (spell)
open KrtQualifications (PresentUse)
abbrev a : Phone := .listed .a
abbrev t : Phone := .listed .t
abbrev n : Phone := .listed .n
abbrev y : Phone := .listed .y

inductive Group where
  | bhu | div | tud
  deriving DecidableEq

inductive Goal where
  | formation
  | cell (c : B161.Case) (count : B161.Count)
  deriving DecidableEq

structure Input where
  root : Stem
  group : Group
  prior : B132.Pattern
  gender : B063.Gender
  goal : Goal
  pada : KrtQualifications.Pada := .parasmai
  before : Tense.Sign := .lat

def grammaticalCase : B161.Case → KrtQualifications.Case
  | .nom => .first | .acc => .second | .ins => .third | .dat => .fourth
  | .abl => .fifth | .gen => .sixth | .loc => .seventh

def useOf (i : Input) : PresentUse :=
  {beforeStep := i.before, afterStep := i.before, act := 0, participant := 1,
   pada := i.pada, target := match i.goal with
     | .formation => .nominalSuffix
     | .cell c _ => .agrees 1 (grammaticalCase c)}

def hasSatr (i : Input) := (Participle.options (useOf i)).contains .shatr

theorem satr_iff (i : Input) :
    hasSatr i = true ↔ i.before = .lat ∧ i.pada = .parasmai := by
  have g : Participle.General (useOf i) := by
    cases h : i.goal <;> simp [Participle.General,useOf,h]
  rw [hasSatr,List.contains_iff,Participle.options_iff]
  cases h : i.pada <;>
    simp [Participle.Replaces,g,Participle.satSign,
      show (useOf i).pada = i.pada from rfl,show (useOf i).beforeStep = i.before from rfl,
      h,KrtQualifications.participle]

def Group.classOf : Group → PastStems.Class
  | .bhu => .bhu | .div => .div | .tud => .tud

def Group.theme : Group → Theme
  | .bhu => .shap | .div => .shyan | .tud => .sha

def marks : List Char := ['ś','ṛ']

def verbal (i : Input) : PastStems.Input :=
  {root := .lex (spell i.root), gana := i.group.classOf, current := none,
   next := .other "śatṛ", sarva := Absolutives.assigns
     {basis := .dhatoh, personal := none, markers := marks, out := [.sarvadhatuka]}
     .sarvadhatuka}

open PastStems in
/-- The two class prescriptions displace the same general grant.
Keep the technical distinction even though śa and śap sound alike. -/
def themeOf (x : PastStems.Input) : Option Theme :=
  if run (forClass .tud .sa) (trial x .sa) then some .sha
  else if run (forClass .div .syan) (trial x .syan) then some .shyan
  else if run sap (trial x .sap) then some .shap else none

open PastStems in
-- connects: Panini.Certified.Absolutives | Panini.Certified.PastStems | theme_eq | The ś marker of the active replacement licenses the agentive grant and both class-specific tests before priority.
theorem theme_eq (i : Input) : themeOf (verbal i) = some i.group.theme := by
  have sarva : (verbal i).sarva = true := by
    exact (Absolutives.exactSarva.iff_spec
      {basis := .dhatoh, personal := none, markers := marks, out := [.sarvadhatuka]}).mpr
      ⟨rfl,.inr (by decide),rfl⟩
  have stem : PastStems.Stem (verbal i) := ⟨⟨sarva,rfl⟩,.inl rfl⟩
  have given (m : PastStems.Marker) : Gives (trial (verbal i) m) m :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have gana : (verbal i).gana = i.group.classOf := rfl
  unfold themeOf
  simp only [exactTudadi.iff_spec,exactDivadi.iff_spec,exactSap.iff_spec,
    Tudadi,Divadi,Sap,show ∀ m, (trial (verbal i) m).x = verbal i from fun _ => rfl,
    stem,given,gana,true_and,and_true]
  cases i.group <;> rfl

/-- The long ī of the feminine is the residue of ṅīp. -/
def ngip : B003.Script := [.it "ṅ",.sound "ī",.it "p"]

/-- Right-edge projection for the numeral test. Only the final
t of śatṛ is retained. The lexical analysis is nonnumeral. -/
def edge : Labels.Stem := .other .t []

def feminine (w : Stem) (g : B063.Gender) : Feminines.Stem :=
  {word := spell w, gender := g, terminal := [⟨.affix,marks⟩],
   sat := Labels.sat edge, suffixName := "śatṛ"}

def veto (s : Feminines.Stem) :=
  Feminines.run Feminines.suppress ⟨s,s.word,.vetoAll⟩

theorem separate :
    Tense.sat .shatr = true ∧ Labels.sat edge = false := by
  refine ⟨(Tense.exactSat.iff_spec _).mpr .first,Bool.eq_false_iff.mpr ?_⟩
  simp [Labels.sat,PronounScope.exactFinalSat.iff_spec,PronounScope.exactDatiSat.iff_spec,
    PronounScope.finalSat,PronounScope.datiSat,PronounScope.numeral,PronounScope.additional,edge]

-- connects: Panini.Certified.PronounScope | Panini.Certified.Feminines | unblocked | The nonnumeral participle fails both routes to ṣaṭ and keeps its feminine proposal.
theorem unblocked (w : Stem) (g : B063.Gender) : veto (feminine w g) = false := by
  apply Bool.eq_false_iff.mpr
  simp [veto,Feminines.exactSuppression.iff_spec,Feminines.suppressionSpec,
    feminine,separate.2,Feminines.Svasradi]

/-- A control reproducing the failure when sat is copied into the ṣaṭ field. -/
theorem conflated (w : Stem) :
    veto {(feminine w .feminine) with sat := Tense.sat .shatr} = true :=
  (Feminines.exactSuppression.iff_spec _).mpr ⟨⟨rfl,rfl⟩,.inl separate.1,rfl⟩

def river (w : Stem) : Bases.Stem :=
  {key := spell w ++ String.join (B003.audible ngip), gender := .fixedFem,
   propose := .grantNadi}

def canForm (w : Stem) (g : B063.Gender) :=
  Tense.sat .shatr && !veto (feminine w g) && Striya.introduce (feminine w g) .marked &&
    Bases.submit Bases.initialNadi [.grantNadi] (river w) && !Bases.barred (river w)

-- connects: Panini.Whole.StriyaGround | Panini.Certified.Bases | form_iff | The licensed ṅīp supplies the long ī for the intrinsic feminine nadī designation on this very participle.
theorem form_iff (w : Stem) (g : B063.Gender) :
    canForm w g = true ↔ g = .feminine := by
  have designation : Bases.firstSpec (river w) := by
    refine ⟨⟨⟨(spell w).toList,.inl ?_⟩,rfl⟩,rfl⟩
    change (spell w ++ "ī").toList = _
    rfl
  have clear : Bases.barred (river w) = false := by
    apply Bool.eq_false_iff.mpr
    simp [Bases.barred_iff,Bases.classFour,river]
  rw [canForm,unblocked,separate.1]
  simp [Striya.introduction,Striya.Grounded,Feminines.Feminine,
    Feminines.UGives,feminine,marks,Bases.exactNadi.iff_spec,designation,clear]

def genderOf : B063.Gender → Declension.Gender
  | .feminine => .feminine | .masculine => .masculine | .neuter => .neuter

def live (i : Input) (w : Stem) : Bool :=
  match i.goal with
  | .formation => canForm w i.gender
  | .cell c k => Declension.run (.both .du) Declension.dualNeuter
      ⟨⟨(spell w).toList,.other,genderOf i.gender⟩,c,k,.replace "śī"⟩

def Right (i : Input) : Prop :=
  match i.goal with
  | .formation => i.gender = .feminine
  | .cell c k => (c = .nom ∨ c = .acc) ∧ k = .du ∧ i.gender = .neuter

theorem live_iff (i : Input) (w : Stem) : live i w = true ↔ Right i := by
  cases h : i.goal with
  | formation => simp [live,h,Right,form_iff]
  | cell c k =>
    have e : genderOf i.gender = .neuter ↔ i.gender = .neuter := by
      cases i.gender <;> simp [genderOf]
    simp [live,h,Right,Declension.neuterDual.iff_spec,Declension.neuterSpec,
      Declension.Slot,e,and_assoc]

inductive Ending where
  | ngip | shiiNom | shiiAcc
  deriving DecidableEq

/-- Used only after the corresponding formation or slot has passed. -/
def Goal.right : Goal → Ending
  | .formation => .ngip
  | .cell .nom _ => .shiiNom
  | .cell _ _ => .shiiAcc

structure Stage where
  left : Stem
  theme : Theme
  ending : Ending
  prior : B132.Pattern

def Stage.bare (s : Stage) := B163.satrStem (s.left ++ [a])

theorem bare_eq (s : Stage) : s.bare = s.left ++ [a,t] := by
  have e : B163.endsInA (s.left ++ [a]) = true := by
    simp [B163.endsInA,Option.any,B163.Phone.base,a]
  simp [Stage.bare,B163.satrStem,e]

def Stage.nasal (s : Stage) : Stem := s.left ++ [a,n,t]

def make (i : Input) (m : Theme) : Stage :=
  ⟨if m = .shyan then i.root ++ [y] else i.root,m,i.goal.right,i.prior⟩

def prepare (i : Input) : Option Stage := do
  if !hasSatr i then none else
    let m ← themeOf (verbal i)
    let s := make i m
    if live i s.bare && i.prior.length == B132.nuclei (slp i.root) + 1
    then some s else none

def Domain (i : Input) :=
  i.before = .lat ∧ i.pada = .parasmai ∧ Right i ∧
  i.prior.length = B132.nuclei (slp i.root) + 1

theorem prepare_iff (i : Input) (s : Stage) :
    prepare i = some s ↔ Domain i ∧ make i i.group.theme = s := by
  cases h : hasSatr i <;>
    simp [prepare,h,theme_eq,Option.bind_eq_bind,Option.bind,Domain,
      ← and_assoc,← satr_iff,live_iff]

/-! ## The two candidates consume the same stem and effective suffix. -/

def site (s : Stage) : NasalPositions.Part :=
  ⟨s.bare,true,false,s.ending != .ngip,
    if s.ending = .ngip then .nadi else .shii,s.theme,.merged⟩

theorem longSite (s : Stage) : NasalPositions.LongI (site s) := by
  refine ⟨rfl,.inl rfl,⟨.listed .a,?_,rfl⟩,?_⟩
  · have e : s.bare = (s.left ++ [a]) ++ [t] := by simp [bare_eq]
    simp [site,e]
  · cases h : s.ending <;> simp [site,h]

theorem augmentation (s : Stage) (w : Stem) :
    Augments.Augmented s.bare w ↔ w = s.nasal := by
  have occurs : s.bare.any B163.vowel = true := by
    rw [bare_eq,List.any_append]
    simp [show ([a,t] : Stem).any B163.vowel = true from rfl]
  rw [← Augments.num_ok,and_iff_right occurs,bare_eq,
    B163.num_at_last_vowel s.left [t] a rfl rfl]
  exact eq_comm

theorem changed (s : Stage) : s.nasal ≠ s.bare := by
  intro h
  have len := congrArg List.length h
  simp [Stage.nasal,bare_eq] at len

open NasalPositions in
def alternatives (s : Stage) :=
  optionN (fun x => longI x && !specialTheme x) (site s) ++ requireN (site s)

def Variant (s : Stage) (w : Stem) :=
  w = s.nasal ∨ (s.theme ≠ .shap ∧ s.theme ≠ .shyan ∧ w = s.bare)

open NasalPositions in
theorem alternatives_iff (s : Stage) (w : Stem) :
    w ∈ alternatives s ↔ Variant s w := by
  have opt := (CompoundGender.check_iff _ (⟨site s,w⟩ : PTest)).symm.trans
    (exactOption.iff_spec ⟨site s,w⟩)
  have req := (CompoundGender.check_iff _ (⟨site s,w⟩ : PTest)).symm.trans
    (exactMandatory.iff_spec ⟨site s,w⟩)
  rw [alternatives,List.mem_append,opt,req]
  simp only [longSite,true_and,Both,SpecialTheme,
    show (site s).word = s.bare from rfl,show (site s).theme = s.theme from rfl,
    augmentation,Variant]
  cases s.theme <;> simp [or_comm]

theorem bound (s : Stage) : (alternatives s).length ≤ 2 := by
  unfold alternatives NasalPositions.optionN NasalPositions.requireN
  cases h : NasalPositions.longI (site s) <;>
    cases k : NasalPositions.specialTheme (site s) <;>
    simp [h,k,NasalPositions.applyNum] <;> split <;> simp

/-! ## Read num from the actual change, then test the ending accent. -/

def Ending.script : Ending → B003.Script
  | .ngip => PartNasal.ngip
  | _ => B003.longShi

def Ending.number : Ending → Nat
  | .ngip => 0 | .shiiNom => 1 | .shiiAcc => 2

def Ending.residue (e : Ending) : Stem :=
  if B003.audible e.script = ["ī"] then [.ii] else []

theorem residue_eq (e : Ending) : e.residue = [.ii] := by cases e <;> rfl

def probe (s : Stage) (w : Stem) : AccentRemainders.Participle :=
  {q := ⟨{base := slp w,ending := slp s.ending.residue,
          caseNo := s.ending.number, strong := B003.strong true s.ending.script},
           B132.acute (B132.nuclei (slp w)) 0⟩,
   satr := true, num := w != s.bare, nadi := s.ending == .ngip, prior := s.prior}

open AccentRemainders in
theorem fires (s : Stage) (w : Stem) :
    participial (probe s w) = true ↔
      s.prior.getLast? = some .udatta ∧ w = s.bare := by
  have route : FeminineOrWeak (probe s w) := by
    cases h : s.ending with
    | ngip => left; simp [probe,h]
    | shiiNom =>
      right
      rw [show (probe s w).q.f = {base := slp w, ending := "I", caseNo := 1} by
        unfold probe; rw [h]; rfl]
      exact ⟨⟨⟨by simp,by simp⟩,rfl⟩,'I',[],rfl,by decide⟩
    | shiiAcc =>
      right
      rw [show (probe s w).q.f = {base := slp w, ending := "I", caseNo := 2} by
        unfold probe; rw [h]; rfl]
      exact ⟨⟨⟨by simp,by simp⟩,rfl⟩,'I',[],rfl,by decide⟩
  have pitch : AccentBases.EndingHigh (probe s w).q := by
    have one : B132.nuclei (probe s w).q.f.ending = 1 := by
      unfold probe
      rw [residue_eq]
      rfl
    simp only [AccentBases.EndingHigh,AccentBases.Ult,AccentBases.Peak,AccentBases.size,one]
    change _ ∧ (_ ∧ B132.acute (B132.nuclei (slp w)) 0 =
      B132.acute (B132.nuclei (slp w) + 1 - 1)
        (B132.nuclei (slp w) + 1 - (B132.nuclei (slp w) + 1 - 1) - 1))
    simp [Nat.add_sub_cancel_left]
  rw [exactParticiple.iff_spec,Participial,and_iff_right route,and_iff_left pitch,
    ← finalHigh_iff]
  simp [probe,finalHigh]

structure Result where
  word : Stem
  endingAccent : Option B132.Pattern
  deriving DecidableEq

def finish (s : Stage) (w : Stem) : Result :=
  let q := probe s w
  ⟨w ++ s.ending.residue,if AccentRemainders.participial q then some q.q.out else none⟩

def inserted (s : Stage) : Result := ⟨s.left ++ [a,n,t,.ii],none⟩

def retained (s : Stage) : Result :=
  ⟨s.left ++ [a,t,.ii],if s.prior.getLast? = some .udatta then
     some (B132.acute (B132.nuclei (slp s.left) + 1) 0) else none⟩

theorem count_bare (s : Stage) :
    B132.nuclei (slp s.bare) = B132.nuclei (slp s.left) + 1 := by
  rw [bare_eq]
  change (((s.left ++ [a,t]).map Integration.Strong.slp).filter B132.isVowel).length =
    ((s.left.map Integration.Strong.slp).filter B132.isVowel).length + 1
  rw [List.map_append,List.filter_append,List.length_append]
  rfl

-- connects: Panini.Certified.NasalPositions | Panini.Certified.AccentRemainders | derive_iff | The presence of the computed nasal blocks the accent proposal. The surviving bare form admits it precisely with prior final udātta.
theorem effective (s : Stage) :
    finish s s.nasal = inserted s ∧ finish s s.bare = retained s := by
  constructor
  · simp only [finish,fires,changed,and_false,if_false,residue_eq]
    simp [Stage.nasal,inserted]
  · simp only [finish,fires,and_true,residue_eq]
    change Result.mk _ (if _ then some (B132.acute (B132.nuclei (slp s.bare)) 0)
      else none) = _
    rw [count_bare]
    simp [bare_eq,retained]

def Path (s : Stage) (w : Stem) (o : Result) :=
  (w = s.nasal ∧ o = inserted s) ∨
  (s.theme ≠ .shap ∧ s.theme ≠ .shyan ∧ w = s.bare ∧ o = retained s)

def realize : Pass Stage Stem Result where
  accepts _ := True
  allows := Path
  run s := (alternatives s).map fun w => (w,finish s w)
  checked := by
    intro s w o
    simp only [List.mem_map,Prod.mk.injEq,alternatives_iff,Variant,Path]
    constructor
    · rintro ⟨z,h,rfl,rfl⟩
      rcases h with rfl | ⟨a₁,a₂,rfl⟩
      · exact .inl ⟨rfl,(effective s).1⟩
      · exact .inr ⟨a₁,a₂,rfl,(effective s).2⟩
    · rintro (⟨rfl,rfl⟩ | ⟨a₁,a₂,rfl,rfl⟩)
      · exact ⟨_,.inl rfl,rfl,(effective s).1⟩
      · exact ⟨_,.inr ⟨a₁,a₂,rfl⟩,rfl,(effective s).2⟩
  progress s := iff_of_true trivial ⟨_,_,.inl ⟨rfl,rfl⟩⟩

def derive (i : Input) := (prepare i).toList.flatMap realize.outputs

/-- The independent endpoint description uses just the lexical class,
the input phones, grammatical coordinates and prior tone. -/
def front (i : Input) : Stem :=
  match i.group with | .div => i.root ++ [y] | _ => i.root

def withN (i : Input) : Result := ⟨front i ++ [a,n,t,.ii],none⟩

def withoutN (i : Input) : Result :=
  ⟨i.root ++ [a,t,.ii],if i.prior.getLast? = some .udatta then
    some (B132.acute (B132.nuclei (slp i.root) + 1) 0) else none⟩

def Reading (i : Input) (o : Result) :=
  Domain i ∧ (o = withN i ∨ (i.group = .tud ∧ o = withoutN i))

private theorem possibilities (i : Input) (o : Result) :
    (∃ w, Path (make i i.group.theme) w o) ↔
      (o = withN i ∨ (i.group = .tud ∧ o = withoutN i)) := by
  cases h : i.group <;>
    simp [Path,make,Group.theme,inserted,retained,withN,withoutN,front,h,exists_or]

-- connects: Panini.Whole.SatChoice | Panini.Certified.PastStems | derive_iff | Only an available śatṛ replacement reaches the prioritized class theme that selects one or two full outputs.
-- connects: Panini.Certified.Declension | Panini.Certified.NasalPositions | derive_iff | The neuter śī decision at the live suP coordinate supplies the permissive or compulsory participial environment.
-- connects: Panini.Whole.StriyaGround | Panini.Certified.NasalPositions | derive_iff | The feminine ṅīp route reaches the same nasal decision through nadī.
theorem derive_iff (i : Input) (o : Result) :
    o ∈ derive i ↔ Reading i o := by
  simp only [derive,List.mem_flatMap,Option.mem_toList,Option.mem_def,prepare_iff,Pass.realizes]
  change (∃ s, (Domain i ∧ make i i.group.theme = s) ∧ ∃ w, Path s w o) ↔ _
  simp [Reading,and_assoc,possibilities]

theorem progress (i : Input) : Domain i ↔ withN i ∈ derive i := by
  simp [derive_iff,Reading]

theorem distinguish (i : Input) : withoutN i ≠ withN i := by
  intro h
  have len := congrArg (fun o : Result => o.word.length) h
  cases k : i.group <;> simp [withoutN,withN,front,k] at len

theorem optional_iff (i : Input) :
    withoutN i ∈ derive i ↔ Domain i ∧ i.group = .tud := by
  simp [derive_iff,Reading,distinguish]

theorem rejected (i : Input) : derive i = [] ↔ ¬ Domain i := by
  constructor
  · intro h d
    have k := (progress i).mp d
    simp [h] at k
  · intro d
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun o h => d ((derive_iff i o).mp h).1

/-- Total functions traverse finite lists. The first stage returns at
most one frame and the only branching stage contributes at most two
results, each with a single accent check. -/
theorem bounded (i : Input) : (derive i).length ≤ 2 := by
  unfold derive
  cases prepare i with
  | none => simp
  | some s => simpa [Pass.outputs,realize] using bound s

def tud : Input :=
  {root := [t,.listed .u,.listed .d],group := .tud,prior := [.low,.udatta],
   gender := .feminine,goal := .formation}

def dual (i : Input) : Input := {i with gender := .neuter,goal := .cell .acc .du}

def observe (i : Input) :=
  (derive i).map fun o => (spell o.word,o.endingAccent)

theorem contrast :
    observe tud = [("tudatī",some [.low,.low,.udatta]),("tudantī",none)] ∧
    observe (dual tud) = observe tud ∧
    observe {dual tud with goal := .cell .nom .du} = observe tud ∧
    observe {tud with prior := [.udatta,.low]} = [("tudatī",none),("tudantī",none)] := by
  decide +kernel

theorem overrides :
    observe {tud with group := .bhu,root := [.listed .p,a,.listed .c]} =
      [("pacantī",none)] ∧
    observe {dual tud with group := .div,root := [.listed .d,.ii,.listed .v]} =
      [("dīvyantī",none)] := by
  decide +kernel

theorem outside :
    observe {tud with pada := .atmane} = [] ∧
    observe {tud with before := .lit} = [] ∧
    observe {tud with gender := .masculine} = [] ∧
    observe {tud with prior := [.udatta]} = [] ∧
    observe {dual tud with goal := .cell .acc .pl} = [] ∧
    observe {dual tud with goal := .cell .ins .du} = [] := by
  decide +kernel

end Panini.Whole.PartNasal
