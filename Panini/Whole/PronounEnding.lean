import Panini.Whole.WeakStem
import Panini.Whole.SatChoice
import Panini.Certified.VerbAlternation
import Panini.Certified.ConsonantChoice
import Panini.Certified.AgreementEndings
import Panini.Certified.Genitives
import Panini.Certified.Augments
import Panini.Certified.EndingUsage
import Panini.Certified.VowelStrength
import Panini.Certified.VowelJunctions

/-!
# What the live ending licenses in 7.1

The nominal input is an analyzed non-neuter slot, after case assignment
and number restrictions and before junction. For the consonant and u stems
we take the original suP still to be present. A discourse graph records
calls as well as mentions of the same or other tokens. Only a call on this
token in the singular first case supplies sambuddhi. The bha test uses the
actual residue onset and the suṬ designation. Stem sounds are SLP1, with
Á the specified high long vowel of 7.1.98. The left context is preserved.
These are intermediate edits, before contraction, n-loss or further grading.

The scope of the lexical keys, substitutions and options is that of
Certified.EndingChanges and Batch.B164, especially the Kāśikā and Nyāsa on
7.1.83–99. See also Certified.Genitives on 2.3.49 and Certified.Bases on
1.4.18. A rejection concerns the queried edit, not inflectability.

Separate verbal sections treat the corresponding live jh and ṇal
sites, the śatṛ option of vid, and two root edits involving ṝ. They
give their own evidence and conditions below. In each Vedic query,
acceptance is relative to the supplied observations and analysis keys.
-/

namespace Panini.Whole.PronounEnding
open Batch Certified
open B063 (Case Count)
open B164 (Sounds)
open EndingChanges

structure Cell where
  row : Case
  n : Count
  acts : CaseAssignment.Graph Genitives.Act := ⟨0,[]⟩

def original (x : Cell) := B161.source (WeakStem.row x.row) (WeakStem.col x.n)

def sambuddhi (x : Cell) :=
  Genitives.named .sambuddhi
    ⟨⟨x.acts,x.n,x.row,Nominal.notationOf (Nominal.recorded x.row x.n)⟩,.ending⟩

def site (x : Cell) : Environment :=
  {affix := .sup (original x), address := sambuddhi x}

def First (x : Cell) := x.row = .nom ∧ x.n = .sg

def Appeal (x : Cell) := First x ∧ (.call,x.acts.target) ∈ x.acts.links

def Direct (x : Cell) := x.row = .nom ∨ (x.row = .acc ∧ x.n ≠ .pl)

def Oblique (x : Cell) :=
  ((x.row = .instr ∨ x.row = .dat ∨ x.row = .abl) ∧ x.n = .sg) ∨
    x.row = .gen ∨ (x.row = .loc ∧ x.n ≠ .pl)

def Weak (x : Cell) := (x.row = .acc ∧ x.n = .pl) ∨ Oblique x

theorem addressed (x : Cell) : sambuddhi x = true ↔ Appeal x := by
  simp only [sambuddhi,Genitives.exactCalledSuffix.iff_spec,Genitives.calledSuffix,
    CaseAssignment.Reads,B063.readSupIff,(Nominal.recitations x.row x.n).2.1,
    Appeal,First,Genitives.Addressee]
  by_cases h : x.row = .nom <;> simp [h,and_comm]

theorem first (x : Cell) : Su (site x) ↔ First x := by
  simp only [Su,site,original,First]
  cases x.row <;> cases x.n <;> decide

theorem appeal (x : Cell) : Call (site x) ↔ Appeal x := by
  rw [Call,first]
  change First x ∧ sambuddhi x = true ↔ _
  rw [addressed]
  exact and_iff_right_of_imp And.left

theorem direct (x : Cell) : Strong (site x) ↔ Direct x := by
  simp only [Strong,site,original,Direct]
  cases x.row <;> cases x.n <;> decide

theorem oblique (x : Cell) : VowelOblique (site x).affix ↔ Oblique x := by
  simp only [VowelOblique,site,original,Oblique]
  cases x.row <;> cases x.n <;> decide

def sut (x : Cell) :=
  let c : Indeclinables.NominalCase := match x.row with
    | .nom => .nominative | .acc => .accusative | .instr => .instrumental
    | .dat => .dative | .abl => .ablative | .gen => .genitive | .loc => .locative
  let n : Indeclinables.Number := match x.n with
    | .sg => .singular | .du => .dual | .pl => .plural
  PronounScope.endingRule .ordinary ⟨.masculine,.sup ⟨c,n⟩⟩

theorem sut_iff (x : Cell) : sut x = true ↔ Direct x := by
  simp only [sut,PronounScope.exactSut.iff_spec,PronounScope.sutSpec,Direct]
  cases x.row <;> cases x.n <;> simp

def view : B161.Sup → Sound × List Sound
  | .su => (.s,[.u]) | .au => (.au,[]) | .jas => (.a,[.j])
  | .am => (.a,[]) | .auT => (.au,[.«ṭ»]) | .shas => (.a,[.«ś»])
  | .TA => (.a,[.«ṭ»]) | .bhyAm | .bhis | .bhyas => (.bh,[])
  | .nge => (.e,[.«ṅ»]) | .ngasi => (.a,[.«ṅ»,.i]) | .ngas => (.a,[.«ṅ»])
  | .os => (.o,[]) | .Am => (.a,[]) | .ngi => (.i,[.«ṅ»]) | .sup => (.s,[.p])

def role (x : Cell) : Role :=
  let v := view (original x)
  let e : Bases.Suffix := ⟨.sup (Nominal.cellIndex x.row x.n),v.1,v.2,sut x,.other⟩
  if Bases.classify Bases.bha ⟨[.n],some e,.bha⟩ then .bha else .other

theorem role_iff (x : Cell) : role x = .bha ↔ Weak x := by
  simp [role]
  rw [Bases.exactBha.iff_spec]
  simp [Bases.bhaSpec,Bases.normal,← Bool.not_eq_true,sut_iff]
  unfold original Weak Oblique Direct
  cases x.row <;> cases x.n <;> decide

structure BaseForm where
  head : Head
  left : Sounds := []
  cell : Cell
  mode : B160.Usage := .ordinary

def ask (b : BaseForm) (label : String) (s : Sounds) : Noun :=
  ⟨b.head,b.left,site b.cell,role b.cell,b.mode,label,s⟩

/-- Proposals are the audible material after each step, including any
compound prefix. The first two columns make the chronology inspectable. -/
structure Stages where
  firstPass : Sounds
  lowered : Sounds
  last : Sounds
  deriving DecidableEq

def ordered (b : BaseForm) (t : Stages) :=
  let pre := if su (site b.cell) then finalRun (ask b "āt" t.firstPass)
    else t.firstPass == b.left ++ b.head.sounds
  pre && lowerRun (ask b "at" t.lowered) &&
    (if b.head.sounds.contains 'T' then nasalRun (ask b "nth" t.last)
     else t.last == t.lowered)

def changeIn (b : BaseForm) (t : Stages) :=
  if sut b.cell then ordered b t
  else t.firstPass == b.left ++ b.head.sounds && t.lowered == t.firstPass &&
    bhaRun (ask b "ṭi-lopa" t.last)

def StrongTrace (b : BaseForm) (t : Stages) :=
  ∃ body nasal endSound,
    ((b.head = .pathin ∧ body = "paT".toList ∧ nasal = "panT".toList) ∨
     (b.head = .mathin ∧ body = "maT".toList ∧ nasal = "manT".toList) ∨
     (b.head = .rbhuksin ∧ body = "fBukz".toList ∧ nasal = body)) ∧
    ((First b.cell ∧ endSound = 'A') ∨ (¬First b.cell ∧ endSound = 'n')) ∧
    t.firstPass = b.left ++ (body ++ ['i',endSound]) ∧
    t.lowered = b.left ++ (body ++ ['a',endSound]) ∧
    t.last = b.left ++ (nasal ++ ['a',endSound])

def WeakTrace (b : BaseForm) (t : Stages) :=
  t.firstPass = b.left ++ b.head.sounds ∧ t.lowered = t.firstPass ∧
    ((b.head = .pathin ∧ t.last = b.left ++ "paT".toList) ∨
     (b.head = .mathin ∧ t.last = b.left ++ "maT".toList) ∨
     (b.head = .rbhuksin ∧ t.last = b.left ++ "fBukz".toList))

theorem ordered_iff (b : BaseForm) (t : Stages) (h : Direct b.cell) :
    ordered b t = true ↔ StrongTrace b t := by
  have hp : su (site b.cell) = true ↔ First b.cell := by rw [← first]; simp [su,Su]
  have hf : (site b.cell).affix = .sup .su ↔ First b.cell := first _
  by_cases k : First b.cell
  all_goals
    simp only [ordered,Bool.and_eq_true,apply_ite (fun v : Bool => v = true),
      exactLongA.iff_spec,exactLower.iff_spec,exactNasal.iff_spec,Lower,LongA,Nasal,Gives,
      ask,finish,first,direct,h,beq_iff_eq,StrongTrace]
    have hs := hp
    simp only [k,iff_true,iff_false] at hs hf
    cases e : b.head <;>
      simp [hs,hf,k,e,Head.sounds,B164.pathin,B164.mathin,B164.rbhuksin,and_assoc]
  all_goals intro _ v; rw [v]

-- connects: Panini.Certified.Bases | Panini.Certified.EndingChanges | in_iff | Classify the live boundary before choosing the ordered strong edits or loss of the entire weak final syllable.
theorem in_iff (b : BaseForm) (t : Stages) :
    changeIn b t = true ↔
      (Direct b.cell ∧ StrongTrace b t) ∨ (Weak b.cell ∧ WeakTrace b t) := by
  have disjoint : Weak b.cell → ¬Direct b.cell := by
    unfold Weak Oblique Direct
    cases b.cell.row <;> cases b.cell.n <;> decide
  by_cases h : Direct b.cell
  · simp [changeIn,sut_iff,h,ordered_iff b t h,show ¬Weak b.cell from fun w => disjoint w h]
  · simp [changeIn,sut_iff,h,EndingChanges.exactBha.iff_spec,BhaLoss,ask,role_iff,
      Gives,WeakTrace,and_assoc,and_left_comm,and_comm]

/-! ## Recovering the case of an observed stem edit

The case can be unknown even when the lexical analysis, number of
referents and discourse acts are given. Recover all compatible rows,
without asking the observer to specify a rule or technical tag.
The Vedic examples use the underlying dṛś formation before its final
consonant changes. We keep both paths for Uśanas in address.
-/

def changes (b : BaseForm) (s : Sounds) :=
  numRun (ask b "num" s) || divRun (ask b "aut" s) ||
  pumsRun (ask b "asuṅ" s) || augmentRun false (ask b "ām" s) ||
  augmentRun true (ask b "am" s) ||
  moreRun (ask b "anaṅ" s) || moreRun (ask b "retain" s)

def Ana (b : BaseForm) (s : Sounds) :=
  ∃ l c, b.head.sounds = l ++ [c] ∧ s = b.left ++ (l ++ ['a','n'])

def Edited (b : BaseForm) (s : Sounds) :=
  (b.mode = .vedic ∧ First b.cell ∧
    ((b.head = .drk ∧ s = b.left ++ "dfnS".toList) ∨
     (b.head = .svavas ∧ s = b.left ++ "svavans".toList) ∨
     (b.head = .svatavas ∧ s = b.left ++ "svatavans".toList))) ∨
  (First b.cell ∧ b.head = .divNoun ∧ s = b.left ++ "diO".toList) ∨
  (Direct b.cell ∧ b.head = .pums ∧ s = b.left ++ "pumas".toList) ∨
  (Direct b.cell ∧ ¬Appeal b.cell ∧
    ((b.head = .catur ∧ s = b.left ++ "catuÁr".toList) ∨
     (b.head = .anaduh ∧ s = b.left ++ "anaquÁh".toList))) ∨
  (Appeal b.cell ∧
    ((b.head = .catur ∧ s = b.left ++ "catuar".toList) ∨
     (b.head = .anaduh ∧ s = b.left ++ "anaquah".toList))) ∨
  (First b.cell ∧
    ((¬Appeal b.cell ∧
      ((∃ l, b.head.sounds = l ++ ['f']) ∨ b.head = .usanas ∨
        b.head = .purudamsas ∨ b.head = .anehas) ∧ Ana b s) ∨
     (Appeal b.cell ∧ b.head = .usanas ∧ (Ana b s ∨ s = b.left ++ b.head.sounds))))

theorem changes_iff (b : BaseForm) (s : Sounds) : changes b s = true ↔ Edited b s := by
  have how : (site b.cell).address = true ↔ Appeal b.cell := addressed _
  simp only [changes,Bool.or_eq_true,exactNum.iff_spec,exactDiv.iff_spec,exactPums.iff_spec,
    exactLongAugment.iff_spec,exactShortAugment.iff_spec,exactMore.iff_spec,
    VedicNum,EndingChanges.Div,Pums,LongAugment,ShortAugment,More,WithAn,Gives,ask,Edited,Ana,first,
    direct,appeal,← Bool.not_eq_true,how]
  simp [or_assoc,String.toList]
  repeat apply or_congr Iff.rfl
  by_cases h : Appeal b.cell <;> simp [h,and_or_left]

structure Reading where
  head : Head
  left : Sounds := []
  mode : B160.Usage := .ordinary
  count : Nat
  acts : CaseAssignment.Graph Genitives.Act := ⟨0,[]⟩

def fill (r : Reading) (c : Case) (n : Count) : BaseForm :=
  ⟨r.head,r.left,⟨c,n,r.acts⟩,r.mode⟩

def recover (r : Reading) (s : Sounds) :=
  [Case.nom,.acc,.instr,.dat,.abl,.gen,.loc].filter fun c =>
    [Count.sg,.du,.pl].any fun n =>
      Nominal.acceptsNumber c r.count n && changes (fill r c n) s

-- connects: Panini.Certified.Genitives | Panini.Certified.EndingChanges | recover_iff | A call on the focused token selects the short augment and can open the retention option for Uśanas when reading a stem back to possible cases.
theorem recover_iff (r : Reading) (s : Sounds) (c : Case) :
    c ∈ recover r s ↔ ∃ n, Nominal.Numbered r.count n ∧ Edited (fill r c n) s := by
  have rows : c ∈ [Case.nom,.acc,.instr,.dat,.abl,.gen,.loc] := by cases c <;> decide
  have cols (n : Count) : n ∈ [Count.sg,.du,.pl] := by cases n <;> decide
  simp only [recover,List.mem_filter,rows,List.any_eq_true,cols,Bool.and_eq_true,
    true_and,Nominal.number_iff,changes_iff]

private def calling : Reading :=
  {head := .catur,left := "priya".toList,count := 1,acts := ⟨2,[(.mention,1),(.call,2)]⟩}

example : recover calling "priyacatuar".toList = [.nom] ∧
    recover calling "priyacatuÁr".toList = [.acc] ∧
    recover {calling with acts := ⟨1,calling.acts.links⟩} "priyacatuÁr".toList = [.nom,.acc] ∧
    recover {calling with count := 2} "priyacatuar".toList = [] := by decide

example :
    let u := {calling with head := .usanas,left := []}
    recover u "uSanas".toList = [.nom] ∧ recover u "uSanaan".toList = [.nom] ∧
    recover {u with head := .anehas} "anehaan".toList = [] ∧
    recover {u with head := .divRoot} "diO".toList = [] ∧
    recover {u with head := .divNoun} "diO".toList = [.nom] ∧
    recover {u with head := .pums,count := 4} "pumas".toList = [.nom] ∧
    recover {u with head := .drk,left := ['I']} "IdfnS".toList = [] ∧
    recover {u with head := .drk,left := ['I'],mode := .vedic} "IdfnS".toList = [.nom] :=
  by decide

example :
    let road : BaseForm := {head := .pathin,cell := {row := .nom,n := .sg}}
    let t : Stages := ⟨"paTiA".toList,"paTaA".toList,"panTaA".toList⟩
    changeIn road t ∧ ¬ changeIn road {t with firstPass := "paTaA".toList} ∧
    ¬ changeIn road {t with last := t.lowered} ∧
    changeIn {road with cell := {row := .acc,n := .pl}}
      ⟨B164.pathin,B164.pathin,"paT".toList⟩ ∧
    ¬ changeIn {road with cell := {row := .instr,n := .du}}
      ⟨B164.pathin,B164.pathin,"paT".toList⟩ := by decide

/-! ## The kroṣṭu exception

Here the masculine input is the conventional tun noun, without a prior
stem augment. The u-final base feeds the genitive plural test, so the
caller cannot obtain a spurious alternative by forgetting about nuṭ.
The feminine reading ends at the model for later ī suffixation. Only
the masculine reading can continue immediately to anaṅ. Accent records
the transfer step, before any further accent assignment. See B164 on
7.1.95–97 and Certified.Augments on 7.1.54.
-/

def nut (x : Cell) := Augments.basicRun
  {slot := some (WeakStem.row x.row,WeakStem.col x.n),body := [.listed .u],
   result := [.listed .n,.aa,.listed .m]}

theorem nut_iff (x : Cell) : nut x = true ↔ x.row = .gen ∧ x.n = .pl := by
  have short : Augments.Hrasva [.listed .u] := ⟨[],.u,rfl,by decide⟩
  simp [nut,Augments.exactBasicNut.iff_spec,Augments.BasicNut,Augments.GenPl,short]
  cases x.row <;> cases x.n <;> decide

def Flexible (x : Cell) := Oblique x ∧ ¬ (x.row = .gen ∧ x.n = .pl)

def offered (x : Cell) (f : Bool) (body : Sounds × Accent) :=
  let j : Jackal :=
    {head := .krostu,site := site x,feminine := f,result := body,
     priorAugments := if !f && nut x then ["nuṭ"] else []}
  nominalRun j || femRun j || optionalRun j

def agent : Sounds × Accent := ("krozwf".toList,.finalHigh)
def tun : Sounds × Accent := (B164.krostu,.original)

def Offered (x : Cell) (f : Bool) (body : Sounds × Accent) :=
  ((Direct x ∧ ¬Appeal x) ∨ f = true) ∧ body = agent ∨
    f = false ∧ Flexible x ∧ (body = agent ∨ body = tun)

theorem offered_iff (x : Cell) (f : Bool) (body : Sounds × Accent) :
    offered x f body = true ↔ Offered x f body := by
  simp only [offered,Bool.or_eq_true,exactJackal.iff_spec,exactFemale.iff_spec,
    exactOptional.iff_spec,Nominal,Feminine,OptionalJackal,Modelled,
    direct,appeal,oblique,Offered,Flexible,agent,tun,Prod.ext_iff]
  cases f <;> by_cases k : x.row = .gen ∧ x.n = .pl <;>
    simp [nut_iff,k,← and_assoc,or_and_right]
  all_goals exact fun _ _ u v => ⟨u,v⟩

def completeModel (x : Cell) (f : Bool) (body : Sounds × Accent) (out : Sounds) :=
  if !f && su (site x) then
    moreRun (ask {head := .other body.1,cell := x} "anaṅ" out)
  else out == body.1

def jackal (x : Cell) (f : Bool) (body : Sounds × Accent) (out : Sounds) :=
  offered x f body && completeModel x f body out

def ModelResult (x : Cell) (f : Bool) (body : Sounds × Accent) (out : Sounds) :=
  Offered x f body ∧
    ((f = false ∧ First x ∧ out = "krozwan".toList) ∨
     ((f = true ∨ ¬First x) ∧ out = body.1))

-- connects: Panini.Certified.Augments | Panini.Certified.EndingChanges | jackal_iff | Prior nuṭ blocks a vowel-initial oblique, while the masculine model with final ṛ feeds anaṅ at ordinary su.
theorem jackal_iff (x : Cell) (f : Bool) (body : Sounds × Accent) (out : Sounds) :
    jackal x f body out = true ↔ ModelResult x f body out := by
  rw [jackal,Bool.and_eq_true,offered_iff,ModelResult]
  apply and_congr_right
  intro h
  have hp : su (site x) = true ↔ First x := by rw [← first]; simp [su,Su]
  cases f
  · by_cases k : First x
    · have non : ¬Flexible x := by
        simp [Flexible,Oblique,k.1,k.2]
      simp [Offered,non] at h
      rw [completeModel,if_pos (by simp [hp,k]),h.2,exactMore.iff_spec]
      have a := Bool.eq_false_iff.mpr (mt (addressed x).mp h.1.2)
      have endR : ∃ l, agent.1 = l ++ ['f'] := ⟨"krozw".toList,rfl⟩
      have whole : (∃ l c, agent.1 = l ++ [c] ∧ out = l ++ ['a','n']) ↔
          out = "krozwan".toList := by
        constructor
        · rintro ⟨l,c,e,rfl⟩
          have q := congrArg List.dropLast e
          simp at q
          rw [← q]; rfl
        · intro e; exact ⟨"krozw".toList,'f',rfl,e⟩
      have ha : (site x).address = false := a
      simpa [More,ask,Head.sounds,WithAn,Gives,first,k,ha,endR] using whole
    · simp [completeModel,hp,k]
  · simp [completeModel]

example :
    let n : Cell := {row := .nom,n := .sg}
    let d : Cell := {row := .dat,n := .sg}
    jackal n false agent "krozwan".toList ∧ ¬ jackal n false agent agent.1 ∧
    ¬ jackal {n with acts := calling.acts} false agent "krozwan".toList ∧
    jackal n true agent agent.1 ∧ jackal d false agent agent.1 ∧
    jackal d false tun tun.1 ∧ ¬ jackal d true tun tun.1 ∧
    ¬ jackal {row := .gen,n := .pl} false agent agent.1 ∧
    ¬ jackal d false (agent.1,.original) agent.1 := by decide

/-! ## Substitution and junction in the a and ā paradigms

These are **simplex** entries in IAST, on the ordinary reading. The
gaṇa key includes its lexical sense (as in Certified.PronounScope).
The current spelling of the simplex itself tests membership in the nine.
There are no compound vetoes, independent substitutes, personal pronouns
or later deictic operations in this fragment. The āp history is supplied,
including the distinction from a lexical long ā.

We follow ṅe, ṅasi, pronominal ṅi, and the two direct dual endings
after āp. A retained ṅi of 7.1.16 and a śī of 7.1.18 can both give e.
For śī the original case still controls the prohibition of the direct
merger. The outputs precede tripādī and preserve the affix decision.
See Certified.Declension on 7.1.12–18, Certified.VowelStrength on
7.3.102 and Certified.VowelJunctions on 6.1.104.
-/
namespace AFinal

open Declension.ShortA
open Sandhi (basic aa ii)

structure Entry where
  stem : List Char
  key : String
  role : PronounScope.Role := .direct
  ap : Declension.Feminine := .other
  c : B161.Case
  n : B161.Count := .sg

def listed (x : Entry) := PronounScope.byGana ⟨[x.key],x.role⟩

def Listed (x : Entry) := x.role = .direct ∧ x.key ∈ PronounScope.sarvadi

theorem listed_iff (x : Entry) : listed x = true ↔ Listed x := by
  rw [listed,PronounScope.exactSarvadi.iff_spec]
  cases h : x.role <;>
    simp [PronounScope.memberEnd,← List.getLast?_eq_some_iff,Listed,h]

def Nine (x : Entry) :=
  Listed x ∧
    (x.stem = "pūrva".data ∨ x.stem = "para".data ∨ x.stem = "avara".data ∨
     x.stem = "dakṣiṇa".data ∨ x.stem = "uttara".data ∨ x.stem = "apara".data ∨
     x.stem = "adhara".data ∨ x.stem = "sva".data ∨ x.stem = "antara".data)

def inquiry (x : Entry) (e : B160.Ending) : Query :=
  ⟨x.stem,if listed x then some x.stem else none,x.c,x.n,e⟩

theorem pronoun_iff (x : Entry) (e : B160.Ending) :
    pronoun (inquiry x e) ↔ Listed x := by
  by_cases h : Listed x <;> simp [pronoun,inquiry,listed_iff,h]

theorem nine_iff (x : Entry) (e : B160.Ending) :
    nine (inquiry x e) ↔ Nine x := by
  by_cases h : Listed x <;> simp [nine,inquiry,listed_iff,h,Nine]

inductive Tail where
  | ya | smai | atLong | smat | retained | smin | longI
  deriving DecidableEq

def select (x : Entry) : Tail → Bool
  | .ya => run .dative (inquiry x (.replace "ya"))
  | .smai => run .specialDative (inquiry x (.replace "smai"))
  | .atLong => run .triple (inquiry x (.replace "āt"))
  | .smat => run .specialPair (inquiry x (.replace "smāt"))
  | .retained => run .optionalPair (inquiry x (.keep .Ni))
  | .smin => run .specialPair (inquiry x (.replace "smin"))
  | .longI => Declension.run (.both .du) Declension.dualAp
      ⟨⟨x.stem,x.ap,.feminine⟩,x.c,x.n,.replace "śī"⟩

def Single (x : Entry) (c : B161.Case) :=
  (∃ p, x.stem = p ++ ['a']) ∧ x.n = .sg ∧ x.c = c

def Entitled (x : Entry) : Tail → Prop
  | .ya => Single x .dat ∧ ¬Listed x
  | .smai => Single x .dat ∧ Listed x
  | .atLong => Single x .abl ∧ (¬Listed x ∨ Nine x)
  | .smat => Single x .abl ∧ Listed x
  | .retained => Single x .loc ∧ Nine x
  | .smin => Single x .loc ∧ Listed x
  | .longI => (x.c = .nom ∨ x.c = .acc) ∧ x.n = .du ∧
      (x.ap = .tap ∨ x.ap = .dap ∨ x.ap = .cap) ∧ ∃ p, x.stem = p ++ ['ā']

theorem selected_iff (x : Entry) (t : Tail) : select x t = true ↔ Entitled x t := by
  cases t <;>
    simp only [select,Declension.dativeYa.iff_spec,Declension.dativeSmai.iff_spec,
      Declension.orderedObliques.iff_spec,Declension.specialPair.iff_spec,
      Declension.nineAlternatives.iff_spec,Declension.feminineDual.iff_spec,
      dat,prDat,triple,special,Declension.ShortA.optional,Declension.apSpec,
      Declension.Slot,pronoun_iff,nine_iff,short,Entitled,Single] <;>
    simp [inquiry,and_comm,and_left_comm,and_assoc]

def lengthen (onset : Sound) := VowelStrength.nominal
  {last := .a,ending := .sg .other,proposed := VowelStrength.change .aa,right := [onset]}

theorem lengthen_iff (onset : Sound) :
    lengthen onset = true ↔ VowelStrength.Yan onset := by
  simp [lengthen,VowelStrength.exactNominal.iff_spec,VowelStrength.nominalSpec,
    VowelStrength.Begins,VowelStrength.Sup,VowelStrength.change]

def dualGate (x : Entry) := VowelJunctions.noA
  ⟨if x.c == .nom then .au else .aut,⟨aa,ii,true,[aa,ii]⟩,false⟩

theorem dualGate_ok (x : Entry) : dualGate x = true := by
  unfold dualGate
  rw [VowelJunctions.exactNoA.iff_spec]
  split <;> exact ⟨⟨rfl,by unfold VowelJunctions.FirstTwo; decide,
    by unfold Sandhi.Ak; decide,Or.inr (Or.inl (by decide))⟩,
    rfl,⟨.i,rfl,by decide⟩,rfl⟩

def join (x : Entry) : Tail → Option String
  | .ya => some (if lengthen .y then "āya" else "aya")
  | .smai => some (if lengthen .s then "āsmai" else "asmai")
  | .atLong => if Sandhi.homogeneous ⟨basic .a,aa,true,[aa]⟩ then some "āt" else none
  | .smat => some (if lengthen .s then "āsmāt" else "asmāt")
  | .smin => some (if lengthen .s then "āsmin" else "asmin")
  | .retained => if Sandhi.basicGuna ⟨basic .a,basic .i,true,[basic .e]⟩ then some "e" else none
  | .longI => if dualGate x && Sandhi.basicGuna ⟨aa,ii,true,[basic .e]⟩ then some "e" else none

def text : Tail → String
  | .ya => "āya" | .smai => "asmai" | .atLong => "āt" | .smat => "asmāt"
  | .smin => "asmin" | .retained | .longI => "e"

theorem join_eq (x : Entry) (t : Tail) : join x t = some (text t) := by
  have l := (lengthen_iff .y).mpr (by unfold VowelStrength.Yan; decide)
  have s := Bool.eq_false_iff.mpr (mt (lengthen_iff .s).mp (by unfold VowelStrength.Yan; decide))
  have a : Sandhi.homogeneous ⟨basic .a,aa,true,[aa]⟩ = true :=
    (Sandhi.exactHomogeneous.iff_spec _).mpr
      ⟨rfl,aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩
  have i : Sandhi.basicGuna ⟨basic .a,basic .i,true,[basic .e]⟩ = true :=
    (Sandhi.exactGuna.iff_spec _).mpr ⟨rfl,rfl,.i,rfl,by decide⟩
  have j : Sandhi.basicGuna ⟨aa,ii,true,[basic .e]⟩ = true :=
    (Sandhi.exactGuna.iff_spec _).mpr ⟨rfl,rfl,.i,rfl,by decide⟩
  cases t <;> simp [join,text,l,s,a,i,j,dualGate_ok]

def derive (x : Entry) : List (Tail × String) :=
  [Tail.ya,.smai,.atLong,.smat,.retained,.smin,.longI].filterMap fun t =>
    if select x t then (join x t).map fun z => (t,String.mk x.stem.dropLast ++ z)
    else none

-- connects: Panini.Certified.PronounScope | Panini.Certified.Declension | derive_iff | The lexical designation selects ya or smai and preserves the extra ablative and locative choices for the nine.
-- connects: Panini.Certified.Declension | Panini.Certified.VowelJunctions | derive_iff | The ī of āp dual śī is still in a direct case for the merger veto, opening the way to e.
theorem derive_iff (x : Entry) (t : Tail) (w : String) :
    (t,w) ∈ derive x ↔ Entitled x t ∧ w = String.mk x.stem.dropLast ++ text t := by
  have all (u : Tail) : u ∈ [Tail.ya,.smai,.atLong,.smat,.retained,.smin,.longI] := by
    cases u <;> decide
  simp [derive,all,join_eq,selected_iff,eq_comm (a := w)]
  constructor
  · rintro ⟨_,h,rfl,e⟩; exact ⟨h,e⟩
  · rintro ⟨h,e⟩; exact ⟨t,h,rfl,e⟩

private def east : Entry := {stem := "pūrva".data,key := "pūrva/relative",c := .dat}

example : derive east = [(.smai,"pūrvasmai")] ∧
    derive {east with role := .name} = [(.ya,"pūrvāya")] ∧
    derive {east with c := .loc} = [(.retained,"pūrve"),(.smin,"pūrvasmin")] ∧
    derive {east with c := .abl} = [(.atLong,"pūrvāt"),(.smat,"pūrvasmāt")] ∧
    derive {stem := "sarva".data,key := "sarva",c := .abl} = [(.smat,"sarvasmāt")] ∧
    derive {stem := "khaṭvā".data,key := "khaṭva",ap := .tap,c := .acc,n := .du} =
      [(.longI,"khaṭve")] ∧
    derive {stem := "viśvapā".data,key := "viśvapā",c := .nom,n := .du} = [] := by decide

end AFinal

/-! ## Plural pathin with Vedic su

The source and its number stay fixed in the corpus query. After the
substitution only, the classifier sees the **ending** su. Its
non-address su environment can be projected to the same local input
as ordinary first singular. We check all three passes, then contract
the two a-vowels before adding s. The normalized and fused witnesses
are those of Certified.EndingUsage.singular on 7.1.39.
-/

structure Citation where
  source : Cell
  vedic : Bool
  high : Option Nat
  corpus : List EndingUsage.Observation

def roadSup (x : Citation) : EndingUsage.SupQuery :=
  ⟨x.vedic,"paTin",some (original x.source),B164.pathin,x.high,x.corpus,
    .su,⟨B164.pathin,['s'],x.high⟩⟩

def SeenSu (x : Citation) :=
  x.vedic = true ∧ x.source.row = .nom ∧ x.source.n = .pl ∧
    ∃ e ∈ x.corpus, e.lexeme = "paTin" ∧ e.source = .jas ∧ e.high = x.high ∧
      (e.word = "paTins".toList ∨ e.word = "panTAs".toList)

theorem roadSup_iff (x : Citation) :
    EndingUsage.consider (.sutra (roadSup x)) = true ↔ SeenSu x := by
  have jas : original x.source = .jas ↔ x.source.row = .nom ∧ x.source.n = .pl := by
    unfold original
    cases x.source.row <;> cases x.source.n <;> decide
  rw [EndingUsage.exactSup.iff_spec,SeenSu,← and_assoc (a := x.source.row = .nom),← jas]
  by_cases k : original x.source = .jas <;>
    simp [EndingUsage.Allows,EndingUsage.Primary,EndingUsage.SuP,roadSup,EndingUsage.Affix,
      EndingUsage.AsIs,EndingUsage.Attested,EndingUsage.joined,k,B164.pathin,EndingUsage.w]

def suRoad : BaseForm := {head := .pathin,cell := {row := .nom,n := .sg},mode := .vedic}

def readRoad (x : Citation) (t : Stages) (s : Sounds) :=
  EndingUsage.consider (.sutra (roadSup x)) &&
    changeIn suRoad t &&
    Sandhi.homogeneous ⟨Sandhi.basic .a,Sandhi.aa,true,[Sandhi.aa]⟩ &&
    s == t.last.dropLast.dropLast ++ ['A','s']

-- connects: Panini.Certified.EndingUsage | Panini.Certified.EndingChanges | road_iff | Only the observed jas to su reading enables the ā step on this plural pathin route.
theorem road_iff (x : Citation) (t : Stages) (s : Sounds) :
    readRoad x t s = true ↔ SeenSu x ∧
    t = ⟨"paTiA".toList,"paTaA".toList,"panTaA".toList⟩ ∧ s = "panTAs".toList := by
  have merge : Sandhi.homogeneous ⟨Sandhi.basic .a,Sandhi.aa,true,[Sandhi.aa]⟩ = true :=
    (Sandhi.exactHomogeneous.iff_spec _).mpr
      ⟨rfl,Sandhi.aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩
  rcases t with ⟨u,v,w⟩
  simp [readRoad,roadSup_iff,in_iff,merge,suRoad,Direct,Weak,Oblique,First,StrongTrace,and_assoc]
  intros _ _ _ e
  rw [e]; rfl

example :
    let obs : Citation :=
      ⟨{row := .nom,n := .pl},true,none,EndingUsage.singular.records⟩
    let t : Stages := ⟨"paTiA".toList,"paTaA".toList,"panTaA".toList⟩
    readRoad obs t "panTAs".toList ∧
    ¬ readRoad obs {t with firstPass := B164.pathin} "panTAs".toList ∧
    ¬ readRoad {obs with source := {row := .nom,n := .sg}} t "panTAs".toList ∧
    ¬ readRoad {obs with high := some 1} t "panTAs".toList := by decide

/-! ## Instrumental plural at short a

For the Vedic reading require positive evidence at this construction.
The ordinary reading uses the default and its deictic exception. Resolve
the ending first. Retained bhis gives e before bh, whereas ais triggers
joint vṛddhi. SLP1 output ends before the later deictic and s changes.
See Certified.EndingUsage on 7.1.10 and VowelStrength on 7.3.103.
-/
namespace Instrument

structure Input where
  pre : Sounds
  cell : Cell
  source : Option B160.Demonstrative := none
  inserted : Sounds := []
  corpus : Option EndingUsage.Archive := none

def trial (x : Input) (e : Sounds) : Instrumental :=
  ⟨x.pre ++ ['a'],original x.cell,x.source,x.inserted,e⟩

def useEnding (x : Input) (e : Sounds) :=
  let q := trial x e
  match x.corpus with
  | none => aisRun q || bhisRun q
  | some a => EndingUsage.instrumental ⟨true,q,a⟩

def Bare (x : Input) :=
  (x.source = some .idam ∨ x.source = some .adas) ∧ 'k' ∉ x.inserted

def Permitted (x : Input) (e : Sounds) :=
  (x.cell.row = .instr ∧ x.cell.n = .pl) ∧
    match x.corpus with
    | none => (¬Bare x ∧ e = ['E','s']) ∨ (Bare x ∧ e = ['B','i','s'])
    | some a =>
      (¬Bare x ∧ EndingUsage.AisUse a (x.pre ++ ['a']) ∧ e = ['E','s']) ∨
      (EndingUsage.Retained a (x.pre ++ ['a']) ∧ e = ['B','i','s'])

theorem use_iff (x : Input) (e : Sounds) : useEnding x e = true ↔ Permitted x e := by
  have h : original x.cell = .bhis ↔ x.cell.row = .instr ∧ x.cell.n = .pl := by
    unfold original
    cases x.cell.row <;> cases x.cell.n <;> decide
  cases k : x.corpus <;>
    simp [useEnding,k,exactAis.iff_spec,exactBhis.iff_spec,EndingUsage.exactInstrument.iff_spec,
      Ais,Bhis,AStem,Plain,EndingUsage.InstrumentSpec,trial,h,Permitted,Bare,
      and_or_left,and_assoc]

def joined (x : Input) (e : Sounds) : Option Sounds :=
  match e with
  | ['E','s'] =>
    if Sandhi.elevated ⟨Sandhi.basic .a,Sandhi.basic .ai,true,[Sandhi.basic .ai]⟩
    then some (x.pre ++ ['E','s']) else none
  | ['B','i','s'] =>
    if VowelStrength.pluralE
        {last := .a,ending := .pl .other,right := [.bh,.i,.s],proposed := VowelStrength.change .e}
    then some (x.pre ++ 'e' :: e) else none
  | _ => none

def forms (x : Input) := ([['E','s'],['B','i','s']].filter (useEnding x)).filterMap (joined x)

-- connects: Panini.Certified.EndingUsage | Panini.Certified.VowelStrength | Instrument.forms_iff | Vedic evidence for retained bhis opens the e change which is absent on the ais route.
theorem forms_iff (x : Input) (s : Sounds) :
    s ∈ forms x ↔
      (Permitted x ['E','s'] ∧ s = x.pre ++ ['E','s']) ∨
      (Permitted x ['B','i','s'] ∧ s = x.pre ++ ['e','B','i','s']) := by
  have a : Sandhi.elevated ⟨Sandhi.basic .a,Sandhi.basic .ai,true,[Sandhi.basic .ai]⟩ = true :=
    (Sandhi.exactVrddhi.iff_spec _).mpr ⟨rfl,rfl,by unfold Sandhi.Ec; decide,.ai,rfl,by decide⟩
  have b : VowelStrength.pluralE
        {last := .a,ending := .pl .other,right := [.bh,.i,.s],proposed := VowelStrength.change .e} = true :=
    (VowelStrength.exactPlural.iff_spec _).mpr
      ⟨⟨.other,rfl⟩,rfl,⟨.bh,[.i,.s],rfl,by unfold VowelStrength.Jhal; decide⟩,rfl⟩
  simp only [forms,List.mem_filterMap,List.mem_filter,List.mem_cons,List.not_mem_nil,
    or_false,use_iff]
  simp [or_and_right,exists_or,joined,a,b,eq_comm (a := s),and_assoc]

example :
    let god : Input := {pre := "dev".toList,cell := {row := .instr,n := .pl}}
    let a : EndingUsage.Archive :=
      ⟨"deva",[],[],[("deva","devEs".toList),("deva","deveBis".toList)]⟩
    forms god = ["devEs".toList] ∧
    forms {god with corpus := some a} = ["devEs".toList,"deveBis".toList] ∧
    forms {god with corpus := some {a with analysis := "other"}} = [] ∧
    forms {god with pre := [],source := some .idam} = ["eBis".toList] ∧
    forms {god with pre := "imak".toList,source := some .idam,inserted := ['k']} =
      ["imakEs".toList] := by decide
end Instrument

/-! ## Verbal endings and the lexical identity of vid

The same adādi vid key distinguishes the knowledge root in both
alternations. We first ask what can follow the live jh to at change.
The archive, when supplied, restricts this query to **observed** Vedic
outcomes, including evidence in the contracted form. The answer is
the uncontracted intermediate, as in Certified.EndingUsage on 7.1.8.
No lexical grading or inference of a dhātu from its spelling.

Independently, on the participial side we carry all available laṭ
readings from Whole.SatChoice into the optional reading documented in
Certified.Declension on 7.1.36. Only an actual śatṛ enters this option.
-/
namespace Vid

def extra (r : Bool) : Sounds := if r then ['r'] else []

def useRut (j : Jh) (b : Base) (a : Option EndingUsage.Archive) (r : Bool) :=
  let q : EndingChanges.Augment := ⟨j,b,extra r ++ j.output⟩
  match a with
  | some e => EndingUsage.rutRun ⟨true,.fromJh j,e,j.host ++ q.result⟩
  | none => shiRun q || vidRun q || (b != .shiN && b != .adadiVid && !r)

def forms (j : Jh) (b : Base) (a : Option EndingUsage.Archive) :=
  if doubleRun j || middleRun j then
    ([false,true].filter (useRut j b a)).map fun r => j.host ++ (extra r ++ j.output)
  else []

def Ready (j : Jh) :=
  Live j ∧ (Doubled j ∨ Middle j) ∧ j.output = 'a' :: 't' :: j.after

def Reading (j : Jh) (b : Base) (a : Option EndingUsage.Archive) (r : Bool) : Prop :=
  match a with
  | none => if r then b = .shiN ∨ b = .adadiVid else b ≠ .shiN
  | some e =>
    EndingUsage.Seen e (j.host ++ (extra r ++ 'a' :: 't' :: j.after)) ∨
      (j.domain = .middle ∧ j.after = ['a'] ∧ EndingUsage.Seen e (j.host ++ (extra r ++ ['a'])))

theorem ready_iff (j : Jh) : (doubleRun j || middleRun j) = true ↔ Ready j := by
  simp only [Bool.or_eq_true,exactDouble.iff_spec,exactMiddle.iff_spec,
    DoubleAt,MiddleAt,Ready,and_or_left,or_and_right]

theorem use_iff (j : Jh) (b : Base) (a : Option EndingUsage.Archive) (r : Bool)
    (h : Ready j) : useRut j b a r = true ↔ Reading j b a r := by
  have hj := h.2.2
  cases a with
  | none =>
    have site (q : Base) (s : Sounds) : atSite ⟨j,q,s⟩ := h
    cases r <;> cases b <;>
      simp [useRut,Reading,exactShi.iff_spec,exactVid.iff_spec,Shi,Vid,site,hj,extra]
  | some e =>
    have valid : DoubleAt j ∨ MiddleAt j := by
      simpa only [DoubleAt,MiddleAt,and_or_left,or_and_right,Ready] using h
    cases r <;>
      simp [useRut,Reading,EndingUsage.exactRut.iff_spec,EndingUsage.Rut,valid,
        EndingUsage.JhReading,hj,extra,List.append_assoc]

-- connects: Panini.Certified.EndingChanges | Panini.Certified.EndingUsage | Vid.forms_iff | A verified at replacement opens the ordinary ruṭ choices or the witnessed Vedic ones, including contracted evidence.
theorem forms_iff (j : Jh) (b : Base) (a : Option EndingUsage.Archive) (s : Sounds) :
    s ∈ forms j b a ↔ Ready j ∧
      ∃ r, Reading j b a r ∧ s = j.host ++ (extra r ++ 'a' :: 't' :: j.after) := by
  by_cases h : Ready j
  · have both (r : Bool) : r ∈ [false,true] := by cases r <;> decide
    simp only [forms,ready_iff,h,if_true,true_and,List.mem_map,List.mem_filter,both,
      use_iff j b a _ h,h.2.2,eq_comm (b := s)]
  · simp only [forms,ready_iff,h,if_false,List.not_mem_nil,false_and]

private def know : Jh :=
  {domain := .middle,host := "vid".toList,after := ['e'],output := "ate".toList}

example :
    forms know .adadiVid none = ["vidate".toList,"vidrate".toList] ∧
    forms know .rudhadiVid none = ["vidate".toList] ∧
    forms {know with host := "SI".toList} .shiN none = ["SIrate".toList] ∧
    forms {know with host := "SI".toList} .intensiveShi none = ["SIate".toList] ∧
    forms {know with before := ['A']} .adadiVid none = [] ∧
    forms {know with output := "ante".toList} .adadiVid none = [] := by decide

example :
    let milk : Jh := {domain := .middle,host := "aduh".toList,after := ['a'],output := "ata".toList}
    forms milk .other (some EndingUsage.imperfect.usage) =
      ["aduhata".toList,"aduhrata".toList] ∧
    forms milk .other (some {EndingUsage.imperfect.usage with tokens := []}) = [] := by decide

def root : Base → Declension.Root
  | .adadiVid => .vidKnow
  | .rudhadiVid => .vidOther
  | _ => .other

def follow (b : Base) : Tense.Sign → List String
  | .shatr =>
    if b == .adadiVid then
      ["śatṛ","vasu"].filter fun z => Declension.participle ⟨root b,"śatṛ",z⟩
    else ["śatṛ"]
  | .shanac => ["śānac"]
  | .lat => ["laṭ"]
  | _ => []

def choices (u : KrtQualifications.PresentUse) (b : Base) :=
  (Participle.options u).flatMap (follow b)

def SatResult (u : KrtQualifications.PresentUse) (b : Base) (z : String) :=
  (u.pada = .parasmai ∧ (z = "śatṛ" ∨ b = .adadiVid ∧ z = "vasu")) ∨
  (u.pada = .atmane ∧ z = "śānac")

theorem follow_iff (u : KrtQualifications.PresentUse) (b : Base) (z : String) :
    z ∈ follow b (Participle.satSign u) ↔ SatResult u b z := by
  cases k : u.pada <;> by_cases h : b = .adadiVid <;>
    simp [Participle.satSign,KrtQualifications.participle,k,follow,h,
      Declension.optionalVasu.iff_spec,Declension.participleSpec,root,SatResult]

-- connects: Panini.Certified.KrtQualifications | Panini.Certified.Declension | choices_iff | Derive the competing finite and participial readings before offering vasu only to the active śatṛ of vid.
theorem choices_iff (u : KrtQualifications.PresentUse) (b : Base) (z : String) :
    z ∈ choices u b ↔
    (Participle.Replaces u ∧ SatResult u b z) ∨ (Participle.Stays u ∧ z = "laṭ") := by
  simp only [choices,List.mem_flatMap,Participle.options_iff,or_and_right,exists_or]
  simp [and_assoc,follow_iff,show follow b .lat = ["laṭ"] from rfl]

example :
    let u : KrtQualifications.PresentUse :=
      {beforeStep := .lat,pada := .parasmai,participant := 1,target := .agrees 1 .first,
       act := 2,afterStep := .lat}
    choices u .adadiVid = ["śatṛ","vasu","laṭ"] ∧
    choices {u with vocatives := [1]} .adadiVid = ["śatṛ","vasu"] ∧
    choices {u with pada := .atmane} .adadiVid = ["śānac","laṭ"] ∧
    choices u .rudhadiVid = ["śatṛ","laṭ"] := by decide

end Vid

/-! ## The two ṇal cells

At an already reduplicated perfect stem ending in short a plus one
segment, test the effect of the marker while keeping the technical
citation of the suffix. Only the speaker may suspend the effect.
No competing length, accent or contraction. See Batch.B164.nal_papac
and Certified.AgreementEndings on the two cells of 3.4.82.
-/
namespace PerfectA

abbrev Slot := AgreementEndings.Cell

def receives (x : Slot) := AgreementEndings.test AgreementEndings.perfect ⟨x,"ṇal"⟩

def Eligible (x : Slot) := x.mode = .lit ∧ x.pada = .para ∧ x.number = .sg ∧
    (x.person = .uttama ∨ x.person = .prathama)

theorem receives_iff (x : Slot) : receives x = true ↔ Eligible x := by
  rw [receives,AgreementEndings.exactPerfectActive.iff_spec]
  rcases x with ⟨m,d,p,n⟩
  cases d <;> cases p <;> cases n <;>
    simp [AgreementEndings.perfectSpec,AgreementEndings.series,AgreementEndings.Cell.index,Eligible]

def who : B062.Person → EndingChanges.Person
  | .uttama => .speaker | .madhyama => .addressee | .prathama => .third

def enabled (x : Slot) (f : Force) :=
  if x.person == .prathama then f == .operative
  else nalRun ⟨"ṇal",who x.person,x.index,x.index,f⟩

def lengthen (left : Sounds) (last : Char) (f : Force) :=
  let a : VerbAlternation.Suffix :=
    {cls := .ardha,text := ['a'],marks := if f == .operative then [.nn] else [],tin := true,tag := .nal}
  let q : VerbAlternation.Site := ⟨left,'a',[last],a,left ++ ['A',last],false,true⟩
  (if VerbAlternation.penultRun q then q.out else left ++ ['a',last]) ++ a.text

def outputs (x : Slot) (left : Sounds) (last : Char) :=
  if receives x then
    ([Force.suspended,.operative].filter (enabled x)).map (lengthen left last)
  else []

theorem lengthen_eq (l : Sounds) (c : Char) (f : Force) :
    lengthen l c f = l ++ [if f = .operative then 'A' else 'a',c,'a'] := by
  cases f <;>
    simp [lengthen,VerbAlternation.exactPenult.iff_spec,VerbAlternation.Penult,
      VerbAlternation.Marked]

-- connects: Panini.Certified.EndingChanges | Panini.Certified.VerbAlternation | outputs_eq | Only the operative branch of the same perfect ending supplies ṇit for penultimate lengthening.
theorem outputs_eq (x : Slot) (l : Sounds) (c : Char) :
    outputs x l c =
      if x.mode = .lit ∧ x.pada = .para ∧ x.number = .sg then
        match x.person with
        | .uttama => [l ++ ['a',c,'a'],l ++ ['A',c,'a']]
        | .prathama => [l ++ ['A',c,'a']]
        | .madhyama => []
      else [] := by
  cases p : x.person <;>
    simp [outputs,receives_iff,Eligible,enabled,p,who,exactNal.iff_spec,Nal,lengthen_eq]

example :
    outputs ⟨.lit,.para,.uttama,.sg⟩ "pap".toList 'c' =
      ["papaca".toList,"papAca".toList] ∧
    outputs ⟨.lit,.para,.prathama,.sg⟩ "pap".toList 'c' = ["papAca".toList] ∧
    outputs ⟨.lit,.para,.uttama,.du⟩ "pap".toList 'c' = [] := by decide

end PerfectA

/-! ## The two ṝ environments omitted from Whole.FinalR

Take the root extent at the time of the edit, assuming no intervening
change in the visible sounds. An ir from penultimate ṝ leaves r inside
the root, enabling internal lengthening at a consonant. In the Vedic
ki/kin evidence of Certified.EndingUsage on 7.1.103, retained final ṝ
instead meets the following short i and gives r. The usage archive
contains external material, including any analyzed reduplicant.
-/
namespace LiquidSite

def letter (finalSound : Sound) := Integration.Strong.slp (.listed finalSound)

def internal (q : Liquid) (finalSound : Sound) (out : Sounds) :=
  q.after == [letter finalSound] && penultRun q &&
  ConsonantChoice.internalRV {focus := .i,remaining := [.r,finalSound],out := .ii} &&
  out == q.result.dropLast.dropLast.dropLast ++ ['I','r',letter finalSound]

-- connects: Panini.Certified.EndingChanges | Panini.Certified.ConsonantChoice | internal_iff | A single root-final consonant leaves the newly inserted r penultimate and triggers the internal lengthening.
theorem internal_iff (q : Liquid) (finalSound : Sound) (out : Sounds) :
    internal q finalSound out = true ↔
      q.after = [letter finalSound] ∧ RootR q ∧
      q.result = q.outside ++ (q.before ++ ['i','r',letter finalSound]) ∧
      ConsonantChoice.Hal finalSound ∧ out = q.outside ++ (q.before ++ ['I','r',letter finalSound]) := by
  simp only [internal,Bool.and_eq_true,beq_iff_eq,EndingChanges.exactPenult.iff_spec,
    ConsonantChoice.exactInternalRV.iff_spec,Penult,ConsonantChoice.InternalRVSpec,
    ConsonantChoice.RV,ConsonantChoice.Longer]
  by_cases h : q.after = [letter finalSound] <;>
    simp [h,and_assoc]
  intro _ e _
  have eq : (q.outside ++ q.before ++ ['i','r',letter finalSound]).dropLast.dropLast.dropLast =
      q.outside ++ q.before := by
    generalize q.outside ++ q.before = pre
    rw [show pre ++ ['i','r',letter finalSound] = pre ++ ['i'] ++ ['r'] ++ [letter finalSound] by
      simp]
    simp only [List.dropLast_concat]
  rw [e,← List.append_assoc,eq,List.append_assoc]

def beforeI (x : EndingUsage.RQuery) (out : Sounds) :=
  let q := x.site
  let a := x.usage
  let glide := Sandhi.beforeVowel Sandhi.yan
    ⟨Sandhi.rr,Sandhi.basic .i,true,[Sandhi.basic .r,Sandhi.basic .i]⟩
  EndingUsage.uRun x && a.right.head? == some 'i' &&
    if q.result.getLast? == some 'F' then
      glide && out == a.left ++ q.result.dropLast ++ ['r'] ++ a.right
    else out == a.left ++ q.result ++ a.right

def AtI (x : EndingUsage.RQuery) (out : Sounds) :=
  let q := x.site
  let a := x.usage
  let p := q.outside ++ q.before
  x.vedic = true ∧ RootR q ∧ q.after = [] ∧ (∃ cs, a.right = 'i' :: cs) ∧
    ((EndingUsage.Seen a (p ++ ['u','r']) ∧ q.result = p ++ ['u','r'] ∧
      out = a.left ++ p ++ ['u','r'] ++ a.right) ∨
     (Labial q ∧ EndingUsage.Untouched a p ∧ q.result = p ++ ['F'] ∧
      out = a.left ++ p ++ ['r'] ++ a.right))

-- connects: Panini.Certified.EndingUsage | Panini.Certified.Sandhi | beforeI_iff | Only suspension of ur leaves a vocalic ṝ to glide at the following i, preserving the copy and all inflection.
theorem beforeI_iff (x : EndingUsage.RQuery) (out : Sounds) :
    beforeI x out = true ↔ AtI x out := by
  have g : Sandhi.beforeVowel Sandhi.yan
      ⟨Sandhi.rr,Sandhi.basic .i,true,[Sandhi.basic .r,Sandhi.basic .i]⟩ = true :=
    (Sandhi.exactGlide.iff_spec _).mpr
      ⟨rfl,.inl (by decide),.«ṛ»,[Sandhi.basic .r],rfl,by decide,rfl⟩
  simp only [beforeI,Bool.and_eq_true,EndingUsage.exactVedicU.iff_spec,EndingUsage.VedicU,
    beq_iff_eq,g,true_and,List.head?_eq_some_iff,AtI,and_assoc]
  constructor
  · rintro ⟨v,r,e,h,i,k⟩
    refine ⟨v,r,e,i,?_⟩
    rcases h with ⟨u,a⟩|⟨l,u,a⟩
    · exact .inl ⟨u,a,by simpa [a] using k⟩
    · exact .inr ⟨l,u,a,by simpa [a] using k⟩
  · rintro ⟨v,r,e,i,h⟩
    rcases h with ⟨u,a,z⟩|⟨l,u,a,z⟩
    · exact ⟨v,r,e,.inl ⟨u,a⟩,i,by simp [a,z]⟩
    · exact ⟨v,r,e,.inr ⟨l,u,a⟩,i,by simp [a,z]⟩

example :
    let q : Liquid := {kind := .root,before := ['k'],focus := 'F',after := ['t'],result := "kirt".toList}
    internal q .t "kIrt".toList ∧ ¬ internal {q with grade := some .guna} .t "kIrt".toList ∧
    beforeI (EndingUsage.ki 't' "ta" "im" "taturim" "tur") "taturim".toList ∧
    beforeI (EndingUsage.ki 'p' "pa" "itamam" "papritamam" "pF") "papritamam".toList ∧
    ¬ beforeI (EndingUsage.ki 'p' "pa" "itamam" "papritamam" "pF") "papFitamam".toList := by decide

end LiquidSite

end Panini.Whole.PronounEnding
