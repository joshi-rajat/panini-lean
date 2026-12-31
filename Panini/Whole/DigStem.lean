import Panini.Whole.SaleContact
import Panini.Certified.LexicalChanges
import Panini.Certified.StemChanges

/-!
# Two sources of e and a retained short i before ya

This projection takes a transitive lexical analysis, an already classified
preverb list and an identified object reading. The event and object must
be linked under exactly this reading. We consider the ordinary unprefixed
khan, the three special combinations of 3.1.117, and the contrasting
ordinary vi-nī. The latter alone has a fallback here. In particular the
ji case is exclusively the large plough, outside SaleContact's ordinary
and possibility readings. No interpretation of vah, sah or the fixed
forms of 3.1.119 ff. is involved.

Kāśikā and Nyāsa on the long substitution (taking precedence over
optional ā), its internal guṇa, and the three object exceptions to yat
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.111.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.117.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.97.htm
For root-level tuk, internal vowel coalescence and suffix-driven guṇa
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.5.htm

Unaccented IAST stems in continuous speech. No extra governors,
special register, supplementary affixes, necessity, inflection or
external junction. Empty output refuses the projected analysis only.
The two suffixes have ordinary ārdhadhātuka status. No extra markers
are assigned. The spelling of the transitive pūṅ entry follows the
lexical analysis in KrtFormation.exactThree.
-/

namespace Panini.Whole.DigStem
open Batch Certified Derivation
open B126 (Phone Form)
open KrtFormation (Referent Role)

inductive Root where
  | dig | purify | lead | win
  deriving DecidableEq

structure Input where
  root : Root
  pre : List String
  sense : Referent
  role : Role
  event : Nat
  patient : Nat
  links : List (Nat × Nat × Referent)

inductive Suffix where
  | kyap | yat
  deriving DecidableEq

def taught : Suffix → List B008.Phone
  | .kyap => [.c (.stop .velar .voiceless),.c .y,B008.oral .a,.c (.stop .labial .voiceless)]
  | .yat => SaleContact.taught

def log (a : Suffix) := Markers.parse (.affix false false) (taught a)
def name (a : Suffix) := Markers.spell (taught a)
def marks (a : Suffix) := (Markers.spell (Markers.deleted (log a))).toList
def residue (a : Suffix) := Markers.spell (Markers.audible (log a))

def affix (a : Suffix) : B126.Affix :=
  let tags := (marks a).filterMap fun c =>
    match c with
    | 'k' => some Sound.k
    | 'p' => some Sound.p
    | 't' => some Sound.t
    | _ => none
  let body := (Markers.audible (log a)).filterMap fun p =>
    match p with
    | .c .y => some (Phone.p .y)
    | .v .a _ false => some (Phone.p .a)
    | _ => none
  ⟨.krt,tags,body⟩

theorem markers (a : Suffix) :
    Markers.source (log a) = taught a ∧
    name a = (if a = .kyap then "kyap" else "yat") ∧
    (affix a).markers = (if a = .kyap then [.k,.p] else [.t]) ∧
    Ru.spell (affix a).body = residue a ∧ residue a = "ya" := by
  refine ⟨(Markers.accounting _ _).1,?_⟩
  cases a
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,SaleContact.read_yat.2.2.2.1⟩

/-- The last pair is kept segmented, including the internal a + ī. -/
structure Radical where
  front : Form
  penult : Phone
  last : Phone
  deriving DecidableEq

def Radical.sounds (b : Radical) := b.front ++ [b.penult,b.last]

def base : Root → Radical
  | .dig => ⟨[.p .kh],.p .a,.p .n⟩
  | .purify => ⟨[],.p .p,.uu⟩
  | .lead => ⟨[],.p .n,.ii⟩
  | .win => ⟨[],.p .j,.p .i⟩

def changed (r : Root) : Option Radical :=
  if r = .dig then some {base r with last := .ii} else none

structure Line where
  pre : List String
  radical : Radical
  suffix : Suffix
  deriving DecidableEq

def carry (x : Input) (s : Suffix) : Line :=
  ⟨x.pre,(changed x.root).getD (base x.root),s⟩

def entry (x : Input) : KrtFormation.Input :=
  let (key,sounds) : String × List KrtFormation.Sound := match x.root with
    | .dig => ("khan",[.c "kh",.a,.c "n"])
    | .purify => ("pūṅ",[.c "p",.longU])
    | .lead => ("nīñ",[.c "n",.longI])
    | .win => ("ji.win",[.c "j",.i])
  {key,sounds,preverbs := x.pre,meaning := x.sense}

def proposal (x : Input) (s : Suffix) : KrtFormation.Query :=
  let change := (changed x.root).map fun b => Ru.spell b.sounds
  ⟨entry x,KrtFormation.assemble (entry x) x.role (name s) change⟩

def Dig (x : Input) := x.root = .dig ∧ x.pre = [] ∧ x.sense = .unspecified
def Grass (x : Input) := x.root = .purify ∧ x.pre = ["vi"] ∧ x.sense = .munja
def Paste (x : Input) := x.root = .lead ∧ x.pre = ["vi"] ∧ x.sense = .kalka
def Plough (x : Input) := x.root = .win ∧ x.pre = [] ∧ x.sense = .plough
def Ordinary (x : Input) := x.root = .lead ∧ x.pre = ["vi"] ∧ x.sense = .unspecified

def Linked (x : Input) := (x.event,x.patient,x.sense) ∈ x.links
def Special (x : Input) := Dig x ∨ Grass x ∨ Paste x ∨ Plough x
def Domain (x : Input) := Linked x ∧ x.role = .object ∧ (Special x ∨ Ordinary x)

/-- Only the unprefixed ordinary reading of khan is requested.
The other three roots are constrained by the actual exception. -/
def prefer (x : Input) :=
  (x.pre.isEmpty && x.sense == .unspecified &&
    KrtFormation.run KrtFormation.digging (proposal x .kyap)) ||
  KrtFormation.run KrtFormation.threeContexts (proposal x .kyap)

/-- Test yat even in the competing paste case, before ranking. -/
def rival (x : Input) :=
  x.root == .lead && x.pre == ["vi"] &&
  [Referent.kalka,.unspecified].contains x.sense &&
  KrtFormation.run KrtFormation.vowelYat (proposal x .yat)

private theorem dug (x : Input) :
    KrtFormation.run KrtFormation.digging (proposal x .kyap) = true ↔
      x.root = .dig ∧ x.role = .object := by
  rw [KrtFormation.exactDigging.iff_spec]
  have v : Ru.spell ({base .dig with last := .ii} : Radical).sounds = "khaī" := rfl
  have k : name .kyap = "kyap" := rfl
  cases h : x.root <;>
    simp [proposal,entry,h,← KrtFormation.regular_iff,KrtFormation.ordinary,
      KrtFormation.assemble,changed,v,k]

private theorem contexts (x : Input) :
    KrtFormation.run KrtFormation.threeContexts (proposal x .kyap) = true ↔
      x.role = .object ∧ (Grass x ∨ Paste x ∨ Plough x) := by
  rw [KrtFormation.exactThree.iff_spec]
  have k : name .kyap = "kyap" := rfl
  cases h : x.root <;>
    simp [KrtFormation.ThreeContexts,proposal,entry,h,← KrtFormation.parses_iff,
      KrtFormation.assemble,changed,k,Grass,Paste,Plough,and_assoc,and_comm,and_left_comm]

theorem prefer_iff (x : Input) :
    prefer x = true ↔ x.role = .object ∧ Special x := by
  simp only [prefer,Bool.or_eq_true,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq,
    dug,contexts]
  constructor
  · rintro (⟨⟨p,v⟩,d,r⟩|⟨r,h⟩)
    · exact ⟨r,.inl ⟨d,p,v⟩⟩
    · exact ⟨r,.inr h⟩
  · rintro ⟨r,⟨d,p,v⟩|h⟩
    · exact .inl ⟨⟨p,v⟩,d,r⟩
    · exact .inr ⟨r,h⟩

theorem rival_iff (x : Input) :
    rival x = true ↔ x.role = .object ∧ (Paste x ∨ Ordinary x) := by
  have k : name .yat = "yat" := rfl
  by_cases h : x.root = .lead
  · by_cases p : x.pre = ["vi"] <;> by_cases r : x.role = .object <;>
      simp [rival,KrtFormation.exactVowel.iff_spec,proposal,entry,h,p,r,
      ← KrtFormation.vowel_iff,KrtFormation.last,KrtFormation.vocalic,
      ← KrtFormation.regular_iff,KrtFormation.ordinary,KrtFormation.assemble,
      changed,k,Paste,Ordinary]
  · simp [rival,h,Paste,Ordinary]

def issue (x : Input) : List (Suffix × Line) :=
  if x.links.contains (x.event,x.patient,x.sense) then
    if prefer x then [(.kyap,carry x .kyap)]
    else if rival x then [(.yat,carry x .yat)]
    else []
  else []

def Licensed (x : Input) (s : Suffix) (m : Line) :=
  Linked x ∧ x.role = .object ∧
  ((Special x ∧ s = .kyap) ∨ (Ordinary x ∧ s = .yat)) ∧ m = carry x s

private theorem exclusive (x : Input) (h : Ordinary x) : ¬ Special x := by
  simp [Special,Dig,Grass,Paste,Plough,h.1,h.2.2]

theorem license_iff (x : Input) (s : Suffix) (m : Line) :
    (s,m) ∈ issue x ↔ Licensed x s m := by
  rw [issue,List.mem_ite_nil_right,List.contains_iff_mem,Licensed,Linked]
  apply and_congr_right
  intro _
  by_cases hp : prefer x = true
  · obtain ⟨r,e⟩ := (prefer_iff x).mp hp
    have no : ¬ Ordinary x := fun h => exclusive x h e
    cases s <;> simp [hp,r,e,no]
  · rw [if_neg hp,List.mem_ite_nil_right,rival_iff]
    by_cases r : x.role = .object
    · have no : ¬ Special x := fun h => hp ((prefer_iff x).mpr ⟨r,h⟩)
      have miss : ¬ Paste x := fun h => no (.inr (.inr (.inl h)))
      cases s <;> simp [no,miss,r]
    · simp [r]

def introduce : Pass Input Suffix Line where
  accepts := Domain
  allows := Licensed
  run := issue
  checked := license_iff
  progress x := by
    constructor
    · rintro ⟨l,r,h|h⟩
      · exact ⟨.kyap,_,l,r,.inl ⟨h,rfl⟩,rfl⟩
      · exact ⟨.yat,_,l,r,.inr ⟨h,rfl⟩,rfl⟩
    · rintro ⟨_,_,l,r,h,_⟩
      exact ⟨l,r,h.imp And.left And.left⟩

/-! ## A postcondition on the radical before coalescence -/

def code (p : Phone) := Integration.Strong.slp (Grammar.Phonemes.from126 p)

def nasalTrial (m : Line) (out : List Char) : StemChanges.Final :=
  {left := (m.radical.front ++ [m.radical.penult]).map code,
   last := code m.radical.last, verb := .khan,
   following := {tag := .other,sounds := (residue m.suffix).toList,
                 marks := marks m.suffix,secondary := true},
   out := out}

def optionalA := StemChanges.lastRun StemChanges.beforeY [.keep,.longA]

-- connects: Panini.Certified.KrtFormation | Panini.Certified.StemChanges | displaced | The licensed ī changes the very edge at which raw khan could retain n or take ā before y.
theorem displaced {x : Input} {s : Suffix} {m : Line}
    (run : (s,m) ∈ issue x) (h : x.root = .dig) (out : List Char) :
    (optionalA (nasalTrial {m with radical := base .dig} out) = true ↔
      out = ['K','a','n'] ∨ out = ['K','a','A']) ∧
    optionalA (nasalTrial m out) = false := by
  obtain ⟨_,_,a,rfl⟩ := (license_iff ..).mp run
  have hs : s = .kyap := by
    rcases a with ⟨_,e⟩|⟨e,_⟩
    · exact e
    · exact absurd (h.symm.trans e.1) (by decide)
  subst s
  rw [carry,h]
  unfold optionalA
  rw [StemChanges.exactY.iff_spec]
  refine ⟨⟨fun p => p.2.2.2.2,fun p => ?_⟩,rfl⟩
  exact ⟨⟨rfl,.inr (.inr rfl)⟩,.inl (show 'k' ∈ ['k','p'] by decide),⟨['a'],rfl⟩,
    fun eq => absurd eq (show StemChanges.Dhatu.khan ≠ .jan by decide),p⟩

/-! ## Continue on the actual marked material

Only an internal e coalescence is possible in this fragment.
The following passes check i/ī and ū grades and then the surviving
root edge for tuk. They cannot inspect a root key or object meaning. -/

structure Edge where
  front : Form
  last : Phone

def contact (m : Line) : Sandhi.Window :=
  ⟨.ordinary m.radical.penult,.ordinary m.radical.last,true,[Sandhi.basic .e]⟩

def join (m : Line) (fuse : Bool) : Edge :=
  if fuse then ⟨m.radical.front,.p .e⟩
  else ⟨m.radical.front ++ [m.radical.penult],m.radical.last⟩

def gradeTarget (e : Edge) : Phone := if e.last = .uu then .p .o else .p .e

def gradeSite (e : Edge) (s : Suffix) : VerbAlternation.Site :=
  let flags := (affix s).markers.filterMap fun tag =>
    match tag with
    | .k => some VerbAlternation.Mark.k
    | .p => some VerbAlternation.Mark.p
    | _ => none
  {left := e.front.map code,trial := code e.last,right := [],
   a := {cls := .ardha,text := (residue s).toList,marks := flags},
   out := (e.front ++ [gradeTarget e]).map code}

def afterGrade (e : Edge) (g : Bool) : Edge :=
  if g then {e with last := gradeTarget e} else e

def trial (e : Edge) (a : Suffix) : LexicalChanges.TukSite :=
  ⟨e.front,e.last,.internal,true,affix a,e.front ++ [e.last,.p .t]⟩

structure Edits where
  fusion : Bool
  grade : Bool
  tuk : Bool
  deriving DecidableEq

def decideEdits (m : Line) : Edits :=
  let f := Sandhi.basicGuna (contact m)
  let e := join m f
  let g := VerbAlternation.regularRun (gradeSite e m.suffix)
  ⟨f,g,LexicalChanges.krtT (trial (afterGrade e g) m.suffix)⟩

def edge (m : Line) (d : Edits) := afterGrade (join m d.fusion) d.grade

def write (m : Line) (d : Edits) :=
  let e := edge m d
  let body := if d.tuk then (trial e m.suffix).out else e.front ++ [e.last]
  String.join m.pre ++ Ru.spell (body ++ (affix m.suffix).body)

def Effect (m : Line) (d : Edits) :=
  (d.fusion = true ↔ Sandhi.Guna (contact m)) ∧
  (d.grade = true ↔ VerbAlternation.Regular (gradeSite (join m d.fusion) m.suffix)) ∧
  (d.tuk = true ↔ LexicalChanges.Tuk (trial (edge m d) m.suffix))

-- connects: Panini.Certified.Sandhi | Panini.Certified.VerbAlternation | edits_iff | Distinguish the a plus ī replacement from suffix-driven grade at the resulting edge.
-- connects: Panini.Certified.VerbAlternation | Panini.Certified.LexicalChanges | edits_iff | Tuk sees the graded or protected vowel and the p marker of the same surviving affix.
theorem edits_iff (m : Line) (d : Edits) : d = decideEdits m ↔ Effect m d := by
  rw [Effect,← Sandhi.exactGuna.iff_spec,← VerbAlternation.exactRegular.iff_spec,
    ← LexicalChanges.exactKrtT.iff_spec]
  constructor
  · rintro rfl
    exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩
  · rcases d with ⟨f,g,t⟩
    rintro ⟨a,b,c⟩
    have u : f = _ := Bool.eq_iff_iff.mpr a
    have v : g = VerbAlternation.regularRun (gradeSite (join m f) m.suffix) :=
      Bool.eq_iff_iff.mpr b
    have w : t = LexicalChanges.krtT (trial (afterGrade (join m f) g) m.suffix) :=
      Bool.eq_iff_iff.mpr c
    subst t g f
    rfl

/-- This tests the indicated edits only. Its linguistic interpretation
as the full next step is restricted to lines issued by introduce. -/
def realize : Pass Line Edits String where
  accepts _ := True
  allows m d w := Effect m d ∧ w = write m d
  run m := [(decideEdits m,write m (decideEdits m))]
  checked m d w := by
    rw [List.mem_singleton,Prod.mk.injEq,← edits_iff]
    exact and_congr_right fun e => by rw [e]
  progress m := by
    exact ⟨fun _ => ⟨_,_,(edits_iff m _).mp rfl,rfl⟩,fun _ => trivial⟩

def grammar := introduce.chain realize (fun _ _ _ _ => trivial)

theorem trace_iff (x : Input) (s : Suffix) (m : Line) (d : Edits) (w : String) :
    ((s,m,d),w) ∈ grammar.run x ↔
      Licensed x s m ∧ Effect m d ∧ w = write m d :=
  grammar.checked x (s,m,d) w

theorem continued {x : Input} {s : Suffix} {m : Line} (h : (s,m) ∈ issue x) :
    ∃ d w, ((s,m,d),w) ∈ grammar.run x :=
  introduce.continues realize (fun _ _ _ _ => trivial) h

theorem progress (x : Input) :
    Domain x ↔ ∃ path w, (path,w) ∈ grammar.run x := by
  simp only [grammar.checked]
  exact grammar.progress x

/-- Independent of the marked proposals, edit tests and spelling code. -/
def Reading (x : Input) (w : String) :=
  Linked x ∧ x.role = .object ∧
    ((Dig x ∧ w = "kheya") ∨ (Grass x ∧ w = "vipūya") ∨
     (Paste x ∧ w = "vinīya") ∨ (Plough x ∧ w = "jitya") ∨
     (Ordinary x ∧ w = "vineya"))

def result (x : Input) (s : Suffix) :=
  write (carry x s) (decideEdits (carry x s))

private theorem form (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ s, Licensed x s (carry x s) ∧ w = result x s := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨s,m,d⟩,h⟩
    obtain ⟨l,e,rfl⟩ := (trace_iff ..).mp ((grammar.checked ..).mpr h)
    rw [(edits_iff m d).mpr e]
    obtain ⟨a,b,c,rfl⟩ := l
    exact ⟨s,⟨a,b,c,rfl⟩,rfl⟩
  · rintro ⟨s,l,rfl⟩
    exact ⟨(s,carry x s,decideEdits (carry x s)),l,(edits_iff ..).mp rfl,rfl⟩

private theorem spellings (x : Input) :
    (Dig x → result x .kyap = "kheya") ∧
    (Grass x → result x .kyap = "vipūya") ∧
    (Paste x → result x .kyap = "vinīya") ∧
    (Plough x → result x .kyap = "jitya") ∧
    (Ordinary x → result x .yat = "vineya") := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;>
    simp only [result,carry,h.1,h.2.1] <;> rfl

-- connects: Panini.Certified.KrtFormation | Panini.Certified.Sandhi | complete | The exceptional changed khan supplies an internal contact even though its marked suffix blocks suffix-driven grading.
-- connects: Panini.Certified.KrtFormation | Panini.Certified.LexicalChanges | complete | Of these three contextual kyap formations only the plough has the short edge needed by tuk.
theorem complete (x : Input) (w : String) : w ∈ grammar.outputs x ↔ Reading x w := by
  rw [form]
  obtain ⟨a,b,c,d,e⟩ := spellings x
  constructor
  · rintro ⟨s,⟨l,r,h,_⟩,rfl⟩
    refine ⟨l,r,?_⟩
    rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
    · rcases h with h|h|h|h
      · exact .inl ⟨h,a h⟩
      · exact .inr (.inl ⟨h,b h⟩)
      · exact .inr (.inr (.inl ⟨h,c h⟩))
      · exact .inr (.inr (.inr (.inl ⟨h,d h⟩)))
    · exact .inr (.inr (.inr (.inr ⟨h,e h⟩)))
  · rintro ⟨l,r,h⟩
    rcases h with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩
    · exact ⟨.kyap,⟨l,r,.inl ⟨.inl h,rfl⟩,rfl⟩,(a h).symm⟩
    · exact ⟨.kyap,⟨l,r,.inl ⟨.inr (.inl h),rfl⟩,rfl⟩,(b h).symm⟩
    · exact ⟨.kyap,⟨l,r,.inl ⟨.inr (.inr (.inl h)),rfl⟩,rfl⟩,(c h).symm⟩
    · exact ⟨.kyap,⟨l,r,.inl ⟨.inr (.inr (.inr h)),rfl⟩,rfl⟩,(d h).symm⟩
    · exact ⟨.yat,⟨l,r,.inr ⟨h,rfl⟩,rfl⟩,(e h).symm⟩

/-- Two acyclic passes. The input lists are scanned finitely. Priority
settles the first pass before any realization, including for paste. -/
theorem bound (x : Input) : (grammar.outputs x).length ≤ 1 := by
  rw [grammar,Pass.outputs_chain]
  change (((issue x).map Prod.snd).flatMap realize.outputs).length ≤ 1
  unfold issue
  split
  · split
    · exact Nat.le_refl 1
    · split
      · exact Nat.le_refl 1
      · exact Nat.zero_le _
  · exact Nat.zero_le _

def sample (r : Root) (p : List String) (v : Referent) : Input :=
  ⟨r,p,v,.object,5,7,[(5,7,v)]⟩

def paste := sample .lead ["vi"] .kalka
def other := sample .lead ["vi"] .unspecified
def digging := sample .dig [] .unspecified
def plough := sample .win [] .plough

theorem priority {x : Input} (h : Paste x) (l : Linked x) (r : x.role = .object) :
    rival x = true ∧ issue x = [(.kyap,carry x .kyap)] ∧
    decideEdits (carry x .kyap) = ⟨false,false,false⟩ ∧
    decideEdits (carry x .yat) = ⟨false,true,false⟩ := by
  have p := (prefer_iff x).mpr ⟨r,.inr (.inr (.inl h))⟩
  refine ⟨(rival_iff x).mpr ⟨r,.inl h⟩,?_,?_,?_⟩
  · simp only [issue,List.contains_iff_mem,show (x.event,x.patient,x.sense) ∈ x.links from l,
      p,if_true]
  · rw [carry,h.1]
    rfl
  · rw [carry,h.1]
    rfl

theorem witnesses :
    ((Suffix.kyap,carry digging .kyap,⟨true,false,false⟩),"kheya") ∈ grammar.run digging ∧
    ((Suffix.kyap,carry plough .kyap,⟨false,false,true⟩),"jitya") ∈ grammar.run plough ∧
    grammar.outputs (sample .purify ["vi"] .munja) = ["vipūya"] ∧
    grammar.outputs paste = ["vinīya"] ∧ grammar.outputs other = ["vineya"] := by
  refine ⟨List.mem_singleton.mpr rfl,List.mem_singleton.mpr rfl,rfl,rfl,rfl⟩

theorem controls :
    "khāya" ∉ grammar.outputs digging ∧ "khetya" ∉ grammar.outputs digging ∧
    "jeya" ∉ grammar.outputs plough ∧ "vineya" ∉ grammar.outputs paste ∧
    "vinīya" ∉ grammar.outputs other ∧
    grammar.outputs {paste with pre := []} = [] ∧
    grammar.outputs {paste with role := .agent} = [] ∧
    grammar.outputs {paste with patient := 8} = [] ∧
    grammar.outputs {plough with sense := .munja,links := [(5,7,.munja)]} = [] := by
  decide +kernel

end Panini.Whole.DigStem
