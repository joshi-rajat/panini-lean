import Panini.Certified.Retention
import Panini.Certified.GradeLocus
import Panini.Certified.StemChanges
import Panini.Certified.Bases
import Panini.Certified.Feminines

/-!
# Two changes of grammatical status before realization

We follow the local Kāśikā and Nyāsa readings in Certified.Retention, in particular
the priority of 1.2.7–8 over 18, the lapse of the jhaL condition from 14, and the
distinction between a designation of two stars and a dvandva containing the pair.
https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/द्वितीयः_पादः

The first window starts at an analysed root immediately before one affix. We take
its actual onset after any augment, resolved lexical identity (including prior ghu),
classes and effective original indicators. A mere ṅ of the lakāra is excluded.
The pass handles the obligatory ṅ assignments of 1–2 and 4, kit through 17 and the
restrictions of 18–19. Optional ṅ of ūrṇu and further lexical options are outside
this comparison. A branch declining kit leaves every independent cause intact.
As in Certified.GradeLocus, we test the obstacle to an implicit grade, before
special reinstatements. We also follow the final m of gam and yam separately.

The second window takes a counted nominal with its complete agreement domain.
We compute the pending number, apply the optional extensions or compulsory dual,
and select a technical suP. The caller supplies case, nominal support and lexical
analysis. The number of references counts denotata, so Tiṣya plus the Punarvasu
pair under enumeration counts as three. We do not license compound formation,
choose a collective reading, or infer analyses from surface spellings.
-/

namespace Panini.Whole.RetentionWindow

open Batch Certified
open Panini.Certified.Retention
open B063 (Count Case)

structure Edge where
  root : Root
  suffix : Suffix
  front : Initial
  markers : List Sound := []
  classes : List B063.Class := []
  pada : Option B063.Pada := none
  prior : List (Option Root) := []

def atEdge (x : Edge) (d : Directive) : Request :=
  ⟨x.prior ++ [some x.root], x.suffix, x.front, d, x.markers, x.classes, x.pada⟩

def lower (x : Edge) :=
  shorten (atEdge x (.asKWithFinalShortI (x.root.tokens.dropLast ++ [.i])))

def Short (x : Edge) :=
  (x.root.entry = .stha ∨ x.root.entry = .ghu) ∧ x.suffix = .sic ∧ x.pada = some .atmane

theorem lower_iff (x : Edge) : lower x ↔ Short x := by
  rw [lower,exactStha.iff_spec]
  constructor
  · rintro ⟨xs,r,e,a,b,_⟩
    have eq : x.root = r := by
      simpa [atEdge] using congrArg List.getLast? e
    subst r
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    have ne : x.root.tokens ≠ [] := by simp [Root.tokens]
    exact ⟨_,x.root,rfl,a,b,_,_,(List.dropLast_concat_getLast ne).symm,rfl⟩

def ng (x : Edge) :=
  let q := atEdge x .asNg
  x.markers.contains .«ṅ» || fromGroup q || augment .oviji false q || fromClass q

def Ng (x : Edge) :=
  let q := atEdge x .asNg
  Sound.«ṅ» ∈ x.markers ∨ groupSpec q ∨ vijSpec q ∨ classSpec q

theorem ng_iff (x : Edge) : ng x ↔ Ng x := by
  simp only [ng,Ng,Bool.or_eq_true,List.contains_iff_mem,exactGroup.iff_spec,
    exactVij.iff_spec,exactClass.iff_spec,or_assoc]

/-- Inhibition removes an original k. A specific positive assignment can still
suffice, including when an iṭ actually stands before ktvā. -/
def required (x : Edge) :=
  let q := atEdge x .asK
  let deny := atEdge x .suppressK
  (x.markers.contains .k && !(suppress deny || nistha deny)) ||
    perfect q || fixedKit [.indh,.bhu] [.lit] q || fixedKit mrdRoots [.ktva] q ||
    fixedKit rudRoots [.san,.ktva] q || sanMark openIk q || sanMark closedIk q ||
    finite closedIk [.asK] q || finite finalR [.asK] q || han q ||
    yam .disclosure [.asK] q || lower x

def Required (x : Edge) :=
  let q := atEdge x .asK
  let deny := atEdge x .suppressK
  (Sound.k ∈ x.markers ∧ ¬(setKtva deny ∨ nisthaSpec deny)) ∨
    perfectSpec q ∨ exceptionalSpec q ∨ mrdSpec q ∨ rudSpec q ∨
    sanSpec (Ending ik) q ∨ sanSpec Closed q ∨ finiteSpec Closed q ∨
    finiteSpec (Ending (· = .«ṛ»)) q ∨ hanSpec q ∨ disclosureSpec q ∨ Short x

theorem required_iff (x : Edge) : required x ↔ Required x := by
  simp only [required,Required,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    Bool.not_eq_true',← Bool.not_eq_true,exactLoss.iff_spec,exactNistha.iff_spec,
    exactPerfect.iff_spec,exactIndhBhu.iff_spec,exactMrd.iff_spec,exactRud.iff_spec,
    exactSanOpen.iff_spec,exactSanClosed.iff_spec,exactClosedMiddle.iff_spec,
    exactFinalR.iff_spec,exactHan.iff_spec,exactDisclosure.iff_spec,lower_iff,or_assoc]

def elective (x : Edge) :=
  let q := atEdge x .asK
  finite (fun r => r.entry == .gam) [.asK,.unchanged] q ||
    yam .marriage [.asK,.unchanged] q

def Elective (x : Edge) :=
  (x.root.entry = .gam ∧ Middle (atEdge x .asK)) ∨
    (x.root.entry = .yam ∧ x.root.sense = .marriage ∧ Sic (atEdge x .asK))

private theorem last_root (x : Edge) (p : Root → Prop) :
    After (atEdge x .asK) p ↔ p x.root := by
  constructor
  · rintro ⟨xs,r,h,hr⟩
    have eq : x.root = r := by simpa [atEdge] using congrArg List.getLast? h
    exact eq.symm ▸ hr
  · exact fun h => ⟨_,_,rfl,h⟩

theorem elective_iff (x : Edge) : elective x ↔ Elective x := by
  simp only [elective,Elective,Bool.or_eq_true,exactGam.iff_spec,exactMarriage.iff_spec,
    gamSpec,marriageSpec,YamIn,last_root,show (atEdge x .asK).result = .asK from rfl,
    true_or,and_true,and_assoc]

/-- Enumerate effective conditions, coalescing branches if an independent k
already forces exactly the same condition. -/
def choices (x : Edge) : List Bool :=
  if required x then [true] else if elective x then [true,false] else [false]

def Kit (x : Edge) (k : Bool) :=
  (Required x → k = true) ∧ (k = true → Required x ∨ Elective x)

theorem choices_iff (x : Edge) (k : Bool) : k ∈ choices x ↔ Kit x k := by
  rw [Kit,← required_iff,← elective_iff]
  cases a : required x <;> cases b : elective x <;> cases k <;> simp [choices,a,b]

def body (x : Edge) :=
  if lower x then x.root.tokens.dropLast ++ [.i] else x.root.tokens

def Body (x : Edge) (ys : List Sound) :=
  (Short x ∧ ∃ pre old, x.root.tokens = pre ++ [old] ∧ ys = pre ++ [.i]) ∨
  (¬ Short x ∧ ys = x.root.tokens)

theorem body_iff (x : Edge) (ys : List Sound) : ys = body x ↔ Body x ys := by
  by_cases h : Short x
  · simp only [body,lower_iff,h,if_true,Body,not_true_eq_false,false_and,or_false,true_and]
    constructor
    · intro e
      have ne : x.root.tokens ≠ [] := by simp [Root.tokens]
      exact ⟨_,_,(List.dropLast_concat_getLast ne).symm,e⟩
    · rintro ⟨pre,old,e,rfl⟩
      simp [e]
  · simp [Body,body,lower_iff,h]

/-! ## Recheck the proposed position against the changed root

Position is zero based. This is the local block of 1.1.5, with the candidate
positions of the other prescription supplied as in Certified.GradeLocus.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.5.htm
-/

def event (x : Edge) (letter : Sound) : GradeLocus.Event :=
  .marker 0 letter (if letter ∈ x.markers then .affix else .conferred)

def obstruction (x : Edge) (t : GradeLocus.Target) (k : Bool) : GradeLocus.Query :=
  let events := (if k then [event x .k] else []) ++
    (if ng x then [event x .«ṅ»] else []) ++
    (if x.markers.contains .g then [event x .g] else [])
  ⟨{target := t, trigger := 0, ardha := x.classes.contains .ardhadhatuka, events},.block⟩

def Blocked (x : Edge) (k : Bool) := k = true ∨ Ng x ∨ Sound.g ∈ x.markers

theorem obstruction_iff (x : Edge) (t : GradeLocus.Target) (k : Bool) :
    GradeLocus.issue GradeLocus.afterMarker (obstruction x t k) ↔
      GradeLocus.licensed t ∧ Blocked x k := by
  have contributes (letter : Sound) (h : letter = .k ∨ letter = .«ṅ» ∨ letter = .g) :
      GradeLocus.marked 0 (event x letter) = true := by
    rcases h with rfl|rfl|rfl <;> unfold event <;> split <;> rfl
  rw [GradeLocus.exactMarker.iff_spec,GradeLocus.markerSpec,← GradeLocus.cause_test]
  simp only [obstruction,or_true,true_or,and_true,Blocked,← ng_iff,← List.contains_iff_mem]
  cases k <;> cases ng x <;> cases x.markers.contains .g <;>
    simp [contributes .k (.inl rfl),contributes .«ṅ» (.inr (.inl rfl)),
      contributes .g (.inr (.inr rfl))]

/-- Return the revised root, effective kit status and whether a correctly located
implicit grade is blocked. A stale position receives no verdict. -/
def inspectGrade (x : Edge) (t : GradeLocus.Target) : List (List Sound × Bool × Bool) :=
  if (body x)[t.atSite.index]? == some t.atSite.base && GradeLocus.supplies t then
    (choices x).map fun k =>
      (body x,k,GradeLocus.issue GradeLocus.afterMarker (obstruction x t k))
  else []

def Verdict (x : Edge) (t : GradeLocus.Target) (ys : List Sound) (k veto : Bool) :=
  Body x ys ∧ ys[t.atSite.index]? = some t.atSite.base ∧ GradeLocus.licensed t ∧
  Kit x k ∧ (veto = true ↔ Blocked x k)

-- connects: Panini.Certified.Retention | Panini.Certified.GradeLocus | grade_iff | At middle sic the short i and kit arise together, and a lexical kit grant can still bar grading despite seṭ suppression.
theorem grade_iff (x : Edge) (t : GradeLocus.Target) (ys : List Sound) (k veto : Bool) :
    (ys,k,veto) ∈ inspectGrade x t ↔ Verdict x t ys k veto := by
  simp only [inspectGrade,Verdict,← body_iff]
  split
  · next h =>
    rw [Bool.and_eq_true,beq_iff_eq,GradeLocus.exactLocus.iff_spec] at h
    constructor
    · intro m
      obtain ⟨k',km,e⟩ := List.mem_map.mp m
      cases e
      exact ⟨rfl,h.1,h.2,(choices_iff ..).mp km,(obstruction_iff ..).trans (and_iff_right h.2)⟩
    · rintro ⟨rfl,_,_,km,v⟩
      refine List.mem_map.mpr ⟨k,(choices_iff ..).mpr km,?_⟩
      have eq := ((obstruction_iff x t k).trans (and_iff_right h.2)).trans v.symm
      simp only [Prod.mk.injEq,true_and]
      exact Bool.eq_iff_iff.mpr eq
  · next h =>
    rw [Bool.and_eq_true,beq_iff_eq,GradeLocus.exactLocus.iff_spec] at h
    exact iff_of_false List.not_mem_nil (fun ⟨e,p,g,_⟩ => h ⟨e ▸ p,g⟩)

/-! ## Is m really lost?

Take direct sic with just the c indicator. B152 at 6.4.37 places both gam
and yam among the anudāttopadeśa examples. We test even hypothetical augmented
inputs here, leaving iṭ entitlement and voice choice upstream. The result in
SLP1 is the root before sic loss, sibilant changes and nasal assimilation.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.37.htm
-/

inductive Motion where
  | gam | yam (sense : Meaning)
  deriving DecidableEq

def Motion.root : Motion → Root
  | .gam => ⟨.gam,.g,[.a,.m],.other⟩
  | .yam m => ⟨.yam,.y,[.a,.m],m⟩

def Motion.stem : Motion → List Char
  | .gam => ['g','a']
  | .yam _ => ['y','a']

structure Sigmatic where
  verb : Motion
  pada : B063.Pada
  augmented : Bool

def focus (x : Sigmatic) : Edge :=
  {root := x.verb.root, suffix := .sic, markers := [.c], pada := some x.pada,
   classes := [.ardhadhatuka], front := if x.augmented then .itAugment else .ordinary .s}

def Forced (x : Sigmatic) :=
  x.verb = .yam .disclosure ∧ x.pada = .atmane

def Free (x : Sigmatic) :=
  ((x.verb = .gam ∧ x.augmented = false) ∨ x.verb = .yam .marriage) ∧ x.pada = .atmane

theorem forced_iff (x : Sigmatic) : required (focus x) ↔ Forced x := by
  have e : required (focus x) = yam .disclosure [.asK] (atEdge (focus x) .asK) := by
    rcases x with ⟨_ | (_ | _ | _),_ | _,_⟩ <;> rfl
  rw [e,exactDisclosure.iff_spec,disclosureSpec,YamIn,last_root]
  cases h : x.verb <;> simp [Forced,focus,h,Motion.root,Sic,atEdge]

theorem free_iff (x : Sigmatic) : elective (focus x) ↔ Free x := by
  rw [elective_iff,Elective]
  cases h : x.verb <;> cases a : x.augmented <;>
    simp [Free,focus,h,a,Motion.root,Middle,Jhal,Sic,atEdge]

def nasalSite (x : Sigmatic) (k : Bool) : StemChanges.Final :=
  let a : StemChanges.Affix :=
    {tag := .other, sounds := if x.augmented then ['i','s'] else ['s'],
     marks := if k then ['k'] else [], it := x.augmented, secondary := true}
  {left := x.verb.stem, last := 'm', following := a, unaccentedTeaching := true,
   verb := if x.verb == .gam then .gam else .other, out := x.verb.stem}

def drops (x : Sigmatic) (k : Bool) :=
  StemChanges.lastRun StemChanges.standard [.omit] (nasalSite x k)

theorem drops_iff (x : Sigmatic) (k : Bool) :
    drops x k ↔ x.augmented = false ∧ k = true := by
  rw [drops,StemChanges.exactStandard.iff_spec,StemChanges.Standard]
  cases a : x.augmented <;> cases k <;>
    simp [StemChanges.Classes,StemChanges.Nasal,nasalSite,
      StemChanges.Begins,StemChanges.Jhal,StemChanges.stops,StemChanges.Marked,a]

/-- One result per effective kit choice. An augmented marriage reading
can yield the same stem twice because neither branch exposes jhaL. -/
def stems (x : Sigmatic) :=
  (choices (focus x)).map fun k =>
    if drops x k then (nasalSite x k).out else (nasalSite x k).old

def Stem (x : Sigmatic) (w : List Char) :=
  (w = x.verb.stem ∧ x.augmented = false ∧ (Forced x ∨ Free x)) ∨
  (w = x.verb.stem ++ ['m'] ∧ (x.augmented = true ∨ ¬ Forced x))

-- connects: Panini.Certified.Retention | Panini.Certified.StemChanges | stems_iff | The two senses of yam give different m loss options, but an augmented onset defeats deletion even where kit survives.
theorem stems_iff (x : Sigmatic) (w : List Char) : w ∈ stems x ↔ Stem x w := by
  rw [Stem,← forced_iff,← free_iff]
  cases f : required (focus x) <;> cases e : elective (focus x) <;>
    cases a : x.augmented <;>
    simp [stems,choices,f,e,a,drops_iff,nasalSite,StemChanges.Final.old]

/-! The lexical controls follow the positive and negative probes of
Certified.Retention. The grade tests use representative sounds without
quantity. A grade target here probes its local obstacle only. The added
k in the final control tests coexistence with an independent marker. -/

private def trial (i : Nat) (vowel : Sound) : GradeLocus.Target :=
  let p : GradeLocus.Position := ⟨i,vowel,.regular⟩
  ⟨⟨.grade .guna,false,[p]⟩,p,.guna⟩

private def vij : Edge :=
  {root := ⟨.oviji,.v,[.i,.j],.other⟩, suffix := .other, front := .itAugment}

example : inspectGrade vij (trial 1 .i) = [([.v,.i,.j],false,true)] ∧
    inspectGrade {vij with front := .ordinary .i} (trial 1 .i) =
      [([.v,.i,.j],false,false)] := by decide

example :
    let bhu : Edge := {root := ⟨.bhu,.bh,[.u],.other⟩, suffix := .lit,
                       front := .ordinary .a, markers := [.p]}
    let indh : Edge := {bhu with root := ⟨.indh,.i,[.n,.dh],.other⟩}
    inspectGrade bhu (trial 1 .u) = [([.bh,.u],true,true)] ∧
    perfect (atEdge indh .asK) = false ∧ choices indh = [true] := by decide

example :
    let gudh : Edge := {root := ⟨.gudh,.g,[.u,.dh],.other⟩, suffix := .ktva,
                        front := .itAugment, markers := [.k]}
    let other : Edge := {gudh with prior := [some gudh.root], root := ⟨.other,.l,[.u,.bh],.other⟩}
    suppress (atEdge gudh .suppressK) = true ∧
    inspectGrade gudh (trial 1 .u) = [([.g,.u,.dh],true,true)] ∧
    inspectGrade other (trial 1 .u) = [([.l,.u,.bh],false,false)] := by decide

example :
    let stha : Edge := {root := ⟨.stha,.s,[.th,.a],.other⟩, suffix := .sic,
                        front := .ordinary .s, pada := some .atmane}
    inspectGrade stha (trial 2 .i) = [([.s,.th,.i],true,true)] ∧
    inspectGrade {stha with pada := some .parasmai} (trial 2 .i) = [] := by decide

example :
    stems ⟨.gam,.atmane,false⟩ = ["ga".toList,"gam".toList] ∧
    stems ⟨.gam,.parasmai,false⟩ = ["gam".toList] ∧
    stems ⟨.yam .marriage,.atmane,false⟩ = ["ya".toList,"yam".toList] ∧
    stems ⟨.yam .disclosure,.atmane,false⟩ = ["ya".toList] ∧
    stems ⟨.yam .disclosure,.atmane,true⟩ = ["yam".toList] ∧
    choices {(focus ⟨.yam .marriage,.atmane,false⟩) with markers := [.k]} =
      [true] := by decide

/-! ## Number before suP

The seven rows below follow B018. The mandatory replacement of 1.2.63 tests the
pending plural on the very same row as the ordinary proposal. In particular
a collective counted as one never passes that test. The other five provisions
preserve the ordinary reading. See Certified.Bases on the counted reading,
Certified.Retention on the agreement domain, and Certified.Feminines on the
technical suP citations, including repeated spellings such as bhyām.
-/

structure Nominal where
  name : Name
  meaning : Reference
  references : Nat
  word : String
  row : Case := .nom
  basis : Feminines.Basis := .stem
  register : Register := .ordinary
  links : List Dependent := []
  construction : Construction := .other
  members : List Star := []

def rowIndex : Case → Fin 7
  | .nom => 0 | .acc => 1 | .instr => 2 | .dat => 3
  | .abl => 4 | .gen => 5 | .loc => 6

def column : Count → B018.Vacana
  | .sg => .eka | .du => .dvi | .pl => .bahu

def proposed (x : Nominal) (n : Count) : Bases.Counting :=
  let row := Bases.Row.nominal (rowIndex x.row)
  ⟨row,some x.references,Bases.cell row (column n)⟩

def Usual (x : Nominal) (n : Count) :=
  (x.references = 1 ∧ n = .sg) ∨ (x.references = 2 ∧ n = .du) ∨
  (3 ≤ x.references ∧ n = .pl)

private theorem same_column (r : Fin 7) (n m : B018.Vacana) :
    Bases.cell (.nominal r) n = Bases.cell (.nominal r) m ↔ n = m := by
  cases n <;> cases m <;> revert r <;> decide

theorem many_iff (x : Nominal) (n : Count) :
    Bases.many (proposed x n) ↔ 3 ≤ x.references ∧ n = .pl := by
  rw [Bases.exactMany.iff_spec]
  cases n <;> simp [Bases.manySpec,proposed,same_column,column]

theorem usual_iff (x : Nominal) (n : Count) :
    (Bases.few (proposed x n) || Bases.many (proposed x n)) ↔ Usual x n := by
  rw [Bool.or_eq_true,many_iff,Bases.exactFew.iff_spec]
  cases n <;> simp [Bases.fewSpec,proposed,same_column,column,Usual]

def supersede (x : Nominal) :=
  Bases.many (proposed x .pl) && double ⟨x.construction,x.members,.pl,.du⟩

def PairOverride (x : Nominal) :=
  3 ≤ x.references ∧ x.construction = .dvandva ∧
    (x.members = [.tisya,.punarvasuPair] ∨ x.members = [.punarvasuPair,.tisya])

theorem supersede_iff (x : Nominal) : supersede x ↔ PairOverride x := by
  simp only [supersede,Bool.and_eq_true,many_iff,exactDvandva.iff_spec,starsSpec,
    PairOverride,and_true]

def usage (x : Nominal) (c : Concord) : NumberUse :=
  ⟨x.name,x.meaning,x.references,x.register,x.links,c⟩

def exceptions (q : NumberUse) :=
  kind q || speakers q || stellar [.phalguni,.prosthapada] false .pl q ||
    stellar [.punarvasu] true .sg q || stellar [.visakha] true .sg q

def Alternatives (q : NumberUse) :=
  kindSpec q ∨ speakerSpec q ∨ twoPairs q ∨ vedicPair .punarvasu q ∨ vedicPair .visakha q

theorem exceptions_iff (q : NumberUse) : exceptions q ↔ Alternatives q := by
  simp only [exceptions,Alternatives,Bool.or_eq_true,exactKind.iff_spec,exactAsmad.iff_spec,
    exactPhalguni.iff_spec,exactPunarvasu.iff_spec,exactVisakha.iff_spec,or_assoc]

def concord (x : Nominal) (c : Concord) :=
  if supersede x then c == agree x.links .du
  else
    let p := proposed x c.head
    ((Bases.few p || Bases.many p) && c == agree x.links c.head) ||
      exceptions (usage x c)

def PluralOption (x : Nominal) :=
  (x.meaning = .kind ∧ x.references = 1 ∧ Dependent.numeral ∉ x.links) ∨
  (x.name = .asmad ∧ Dependent.numeral ∉ x.links ∧ Dependent.qualifier ∉ x.links ∧
    (x.references = 1 ∨ x.references = 2)) ∨
  ((x.name = .phalguni ∨ x.name = .prosthapada) ∧ x.meaning = .stars ∧ x.references = 2)

def SingularOption (x : Nominal) :=
  (x.name = .punarvasu ∨ x.name = .visakha) ∧ x.register = .vedic ∧
    x.meaning = .stars ∧ x.references = 2

def VariableNumber (x : Nominal) (n : Count) :=
  Usual x n ∨ (n = .pl ∧ PluralOption x) ∨ (n = .sg ∧ SingularOption x)

def Agreement (x : Nominal) (c : Concord) :=
  Agrees (usage x c) ∧
    ((PairOverride x ∧ c.head = .du) ∨ (¬ PairOverride x ∧ VariableNumber x c.head))

/-- Separate the common concord requirement from the semantic extensions.
The ordinary path bundled in each optional licence adds no new number. -/
private theorem number_iff (x : Nominal) (c : Concord) :
    ((Usual x c.head ∧ Agrees (usage x c)) ∨ Alternatives (usage x c)) ↔
      Agrees (usage x c) ∧ VariableNumber x c.head := by
  constructor
  · rintro (⟨u,a⟩ | ⟨m,k,b,a,h⟩ | ⟨s,b,v,a,h⟩ | ⟨s,m,k,a,h⟩ |
      ⟨s,r,m,k,a,h⟩ | ⟨s,r,m,k,a,h⟩)
    · exact ⟨a,.inl u⟩
    · rcases h with h|h
      · exact ⟨a,.inl (.inl ⟨k,h⟩)⟩
      · exact ⟨a,.inr (.inl ⟨h,.inl ⟨m,k,b⟩⟩)⟩
    · rcases h with ⟨k,h|h⟩|⟨k,h|h⟩
      · exact ⟨a,.inl (.inl ⟨k,h⟩)⟩
      · exact ⟨a,.inr (.inl ⟨h,.inr (.inl ⟨s,b,v,.inl k⟩)⟩)⟩
      · exact ⟨a,.inl (.inr (.inl ⟨k,h⟩))⟩
      · exact ⟨a,.inr (.inl ⟨h,.inr (.inl ⟨s,b,v,.inr k⟩)⟩)⟩
    · rcases h with h|h
      · exact ⟨a,.inl (.inr (.inl ⟨k,h⟩))⟩
      · exact ⟨a,.inr (.inl ⟨h,.inr (.inr ⟨s,m,k⟩)⟩)⟩
    · rcases h with h|h
      · exact ⟨a,.inl (.inr (.inl ⟨k,h⟩))⟩
      · exact ⟨a,.inr (.inr ⟨h,.inl s,r,m,k⟩)⟩
    · rcases h with h|h
      · exact ⟨a,.inl (.inr (.inl ⟨k,h⟩))⟩
      · exact ⟨a,.inr (.inr ⟨h,.inr s,r,m,k⟩)⟩
  · rintro ⟨a,u|⟨h,⟨m,k,b⟩|⟨s,b,v,k|k⟩|⟨s,m,k⟩⟩|⟨h,(s|s),r,m,k⟩⟩
    · exact .inl ⟨u,a⟩
    · exact .inr (.inl ⟨m,k,b,a,.inr h⟩)
    · exact .inr (.inr (.inl ⟨s,b,v,a,.inl ⟨k,.inr h⟩⟩))
    · exact .inr (.inr (.inl ⟨s,b,v,a,.inr ⟨k,.inr h⟩⟩))
    · exact .inr (.inr (.inr (.inl ⟨s,m,k,a,.inr h⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨s,r,m,k,a,.inr h⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨s,r,m,k,a,.inr h⟩))))

private theorem agree_iff (x : Nominal) (c : Concord) (n : Count) :
    c = agree x.links n ↔ c.head = n ∧ Agrees (usage x c) := by
  have e : x.links.map (fun _ => n) = List.replicate x.links.length n := by
    simp [List.eq_replicate_iff]
  cases c with
  | mk h deps =>
    simp only [agree,e,Concord.mk.injEq,Agrees,usage,List.eq_replicate_iff]
    constructor <;> rintro ⟨rfl,ok⟩ <;> exact ⟨rfl,ok⟩

theorem concord_iff (x : Nominal) (c : Concord) : concord x c ↔ Agreement x c := by
  rw [Agreement,← supersede_iff]
  cases h : supersede x <;>
    simp only [concord,h,if_false,if_true,Bool.false_eq_true,not_false_eq_true,
      not_true_eq_false,true_and,false_and,false_or,or_false,Bool.or_eq_true,
      Bool.and_eq_true,beq_iff_eq,agree_iff,exceptions_iff]
  · rw [← Bool.or_eq_true,usual_iff,number_iff]
  · exact and_comm

/-- Invert a proposed technical ending and a list of observed dependent
numbers. The head number is deliberately absent from both observations. -/
def readings (x : Nominal) (deps : List Count) (form : String × String) :=
  [Count.sg,.du,.pl].filter fun n =>
    concord x ⟨n,deps⟩ && Feminines.inflect ⟨x.basis,x.word,x.row,n,form⟩

def Reading (x : Nominal) (deps : List Count) (form : String × String) (n : Count) :=
  Agreement x ⟨n,deps⟩ ∧ Feminines.Nominal x.basis ∧ form = (x.word,B063.sup x.row n)

-- connects: Panini.Certified.Bases | Panini.Certified.Retention | readings_iff | An independently licensed pending plural gives way to the mandatory dual, leaving a counted collective singular alone.
-- connects: Panini.Certified.Retention | Panini.Certified.Feminines | readings_iff | Invert the technical suP under the number choices of the whole agreement domain.
theorem readings_iff (x : Nominal) (deps : List Count) (form : String × String) (n : Count) :
    n ∈ readings x deps form ↔ Reading x deps form n := by
  have all : n ∈ [Count.sg,.du,.pl] := by cases n <;> decide
  simp only [readings,List.mem_filter,all,true_and,Bool.and_eq_true,concord_iff,
    Feminines.exactSup.iff_spec,Feminines.isInflection,Reading]

/-- Even where other cases share the ending, a fixed case never gives
two numbers to a single observed form. -/
theorem unique_number {x : Nominal} {deps : List Count} {form : String × String}
    {n m : Count} (hn : n ∈ readings x deps form) (hm : m ∈ readings x deps form) : n = m := by
  have slots (row : Case) (a b : Count) : B063.sup row a = B063.sup row b → a = b := by
    cases row <;> cases a <;> cases b <;> decide
  obtain ⟨_,_,en⟩ := (readings_iff ..).mp hn
  obtain ⟨_,_,em⟩ := (readings_iff ..).mp hm
  exact slots x.row n m (Prod.mk.inj (en.symm.trans em)).2

/-! Examples use the technical citations from B063, before any later
replacements of the stem or the suffix. -/

example :
    let kindWord : Nominal :=
      {name := .other, meaning := .kind, references := 1,
       word := "go", links := [.qualifier,.predicate]}
    readings kindWord [.sg,.sg] ("go","su") = [.sg] ∧
    readings kindWord [.pl,.pl] ("go","jas") = [.pl] ∧
    readings kindWord [.pl,.sg] ("go","jas") = [] ∧
    readings {kindWord with links := [.numeral]} [.pl] ("go","jas") = [] := by decide

example :
    let speakers : Nominal :=
      {name := .asmad, meaning := .other, references := 2,
       word := "asmad", links := [.predicate]}
    readings speakers [.du] ("asmad","au") = [.du] ∧
    readings speakers [.pl] ("asmad","jas") = [.pl] ∧
    readings {speakers with links := [.qualifier]} [.pl] ("asmad","jas") = [] := by decide

example :
    let stars : Nominal :=
      {name := .phalguni, meaning := .stars, references := 2,
       word := "phalgunī", row := .dat}
    readings stars [] ("phalgunī","bhyām") = [.du] ∧
    readings stars [] ("phalgunī","bhyas") = [.pl] ∧
    readings {stars with meaning := .other} [] ("phalgunī","bhyas") = [] := by decide

example :
    let stars : Nominal :=
      {name := .punarvasu, meaning := .stars, references := 2,
       word := "punarvasu", register := .vedic}
    readings stars [] ("punarvasu","su") = [.sg] ∧
    readings stars [] ("punarvasu","au") = [.du] ∧
    readings {stars with register := .ordinary} [] ("punarvasu","su") = [] ∧
    readings {stars with name := .visakha, word := "viśākhā"} [] ("viśākhā","su") = [.sg]
    := by decide

example :
    let both : Nominal :=
      {name := .other, meaning := .stars, references := 3,
       word := "tiṣyapunarvasu", construction := .dvandva, members := [.tisya,.punarvasuPair]}
    readings both [] (both.word,"au") = [.du] ∧
    readings both [] (both.word,"jas") = [] ∧
    readings {both with references := 1} [] (both.word,"su") = [.sg] ∧
    readings {both with basis := .other} [] (both.word,"au") = [] := by decide

end Panini.Whole.RetentionWindow
