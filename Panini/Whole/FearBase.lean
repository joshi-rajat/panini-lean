import Panini.Whole.Instigation
import Panini.Whole.Pass
import Panini.Certified.RootFormation
import Panini.Certified.ActiveChoice
import Panini.Certified.RemainingVoices
import Panini.Certified.LexicalChanges
import Panini.Certified.VrddhiBases
import Panini.Certified.VerbAlternation
import Panini.Certified.Sandhi
import Panini.Derivation.SecondaryRoots

/-!
# From the source of a reaction to the third singular causative

Ordinary kartari laṭ with a single causal ṇic, unprefixed bhī in fear or
vi + smiṅ in wonder. The lexical analysis and immediate stimulus are
given. Different stimulus and causer model the instrument reading. We
assume no intended benefit to the causer, other pada grounds, withdrawals,
nested causing, special phonology, external sandhi or accent. Person,
number and tense are fixed. We do not infer these from a sentence.
Only the two readings of 6.1.56–57 are in scope within 6.1.54–63.

Kāśikā on inducement and the two middle grounds
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.26.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.68.htm
Kāśikā and Nyāsa on the optional change, the obligatory change and
the surviving ī required for ṣuk
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.56.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.57.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.36.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.40.htm
For indirect wonder we follow vismāyayati at 1.3.68 and the
Bālamanoramā discussion at 6.1.57. We exclude the variant with p
in the latter page's Kāśikā example and the double causative analysis.
-/

namespace Panini.Whole.FearBase
open Batch Certified Derivation
open B123 (Block V)
open B012 (Pada)

inductive Lexeme where
  | bhi | vismi
  deriving DecidableEq, Repr

def Lexeme.block : Lexeme → Block
  | .bhi => LexicalChanges.bhi
  | .vismi => LexicalChanges.smi

def Lexeme.front : Lexeme → List Char
  | .bhi => ['B']
  | .vismi => ['s','m']

def Lexeme.affect : Lexeme → ActiveChoice.Response
  | .bhi => .fear
  | .vismi => .wonder

def code : V → Char
  | .a => 'a' | .aa => 'A' | .i => 'i' | .ii => 'I' | .u => 'u'
  | .uu => 'U' | .rv => 'f' | .rrv => 'F' | .lv => 'x'
  | .e => 'e' | .ai => 'E' | .o => 'o' | .au => 'O'

def Lexeme.key (r : Lexeme) := String.mk (r.front ++ [code r.block.vowel])

structure Reading where
  verb : Lexeme
  affect : ActiveChoice.Response
  causer : Nat
  stimulus : Nat
  token : Nat

structure Input where
  reading : Reading
  inner : B015.Scene
  reactor : Nat
  links : List (Nat × Designations.Head)
  prompts : List (Nat × Nat)

def event (x : Input) : Instigation.Event :=
  ⟨{token := x.reading.token, prior := x.inner, person := x.reactor},
    x.reading.causer,x.links,x.prompts⟩

def Valid (x : Input) : Prop :=
  x.reading.affect = x.reading.verb.affect ∧
  Relations.Principal x.inner x.reactor ∧ Instigation.Relates (event x)

/-- Restrict the inner actors to the particular reactor under analysis.
The scene stores controller first. Formation expects dependent first. -/
def cause (x : Input) : RootFormation.Causing :=
  ⟨x.reading.verb.key,.root,[x.reactor],x.inner.controls.map Prod.swap,
    x.prompts,some x.reading.causer⟩

def takesNic (x : Input) :=
  RootFormation.run RootFormation.cause ⟨cause x,.add x.reading.verb.key .nic⟩

def admit (x : Input) :=
  x.reading.affect == x.reading.verb.affect &&
  Causee.initial (event x).base && Instigation.induces (event x) && takesNic x

-- connects: Panini.Whole.Instigation | Panini.Certified.RootFormation | admitted | The linked causer must prompt this independent reactor to license the same root's ṇic.
theorem admitted (x : Input) : admit x = true ↔ Valid x := by
  simp only [admit,Bool.and_eq_true,beq_iff_eq,Causee.initial_iff,Valid]
  constructor
  · rintro ⟨⟨⟨a,p⟩,i⟩,_⟩
    exact ⟨a,p,(Instigation.connected _ p).mp i⟩
  · rintro ⟨a,p,i⟩
    refine ⟨⟨⟨a,p⟩,(Instigation.connected _ p).mpr i⟩,?_⟩
    apply (RootFormation.exactCause.iff_spec _).mpr
    refine ⟨rfl,⟨x.reading.causer,x.reactor,i.2.1,rfl,by simp [cause],?_⟩,rfl⟩
    intro y h
    change (x.reactor,y) ∈ x.inner.controls.map Prod.swap at h
    obtain ⟨⟨u,v⟩,m,e⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact p.2 _ m

/-! ## Project the ordinary grade, then branch before augmenting -/

def ordinary (r : Lexeme) : VerbAlternation.Site :=
  ⟨r.front,code r.block.vowel,[],{cls := .ardha, text := ['i'], marks := [.nn]},
    B170.strengthen (.ordinary .nit) r.key.toList,false,false⟩

def projected (r : Lexeme) : V :=
  if (ordinary r).out.getLast? == some 'E' then .ai else r.block.vowel

theorem projection (r : Lexeme) :
    VerbAlternation.Last (ordinary r) ∧ (ordinary r).out = r.front ++ ['E'] ∧
    projected r = .ai := by
  refine ⟨(VerbAlternation.exactLast.iff_spec _).mp ?_,?_,?_⟩ <;> cases r <;> rfl

def prospect (e : Reading) (v : V) : LexicalChanges.Prospect :=
  ⟨{entry := if e.verb = .bhi then .bhi else .smi,
    suffix := LexicalChanges.ni,
    preverbs := if e.verb = .vismi then ["vi"] else [],
    meaning := if e.affect = .fear then .fear else .wonder,
    causer := e.causer, stimulus := e.stimulus},
    projected e.verb,{e.verb.block with vowel := v}⟩

def offered (e : Reading) (v : V) :=
  LexicalChanges.frighten (prospect e v) || LexicalChanges.astonish (prospect e v)

open LexicalChanges in
-- connects: Panini.Certified.VerbAlternation | Panini.Certified.LexicalChanges | offered_iff | The ordinary ṇit projection supplies ec while the retained branch still carries original ī.
theorem offered_iff (e : Reading) (h : e.affect = e.verb.affect) (v : V) :
    offered e v = true ↔ e.causer = e.stimulus ∧
      (v = .aa ∨ (e.verb = .bhi ∧ v = .ii)) := by
  rw [offered,Bool.or_eq_true,exactFrighten.iff_spec,exactAstonish.iff_spec]
  cases k : e.verb <;>
    simp [Frighten,Astonish,Direct,prospect,h,k,Lexeme.affect,Lexeme.block,
      ni,Ec,(projection _).2.2,bhi,smi]

/-- The unchanged lexical vowel remains available by default only when
no special ā was licensed. With ā, retention needs a separate grant. -/
def heads (e : Reading) : List V :=
  let old := e.verb.block.vowel
  if offered e .aa then .aa :: (if offered e old then [old] else []) else [old]

def Head (e : Reading) (v : V) :=
  (e.causer = e.stimulus ∧ (v = .aa ∨ (e.verb = .bhi ∧ v = .ii))) ∨
  (e.causer ≠ e.stimulus ∧ v = e.verb.block.vowel)

theorem heads_eq (e : Reading) (h : e.affect = e.verb.affect) :
    heads e = if e.causer = e.stimulus then
      (if e.verb = .bhi then [.aa,.ii] else [.aa]) else [e.verb.block.vowel] := by
  simp only [heads,offered_iff e h]
  cases k : e.verb <;> by_cases d : e.causer = e.stimulus <;>
    simp [d,Lexeme.block,LexicalChanges.bhi,LexicalChanges.smi]

theorem heads_iff (e : Reading) (h : e.affect = e.verb.affect) (v : V) :
    v ∈ heads e ↔ Head e v := by
  rw [heads_eq e h]
  cases k : e.verb <;> by_cases d : e.causer = e.stimulus <;> simp [Head,k,d]

/-! ## Keep the lexical key, inspect the effective final -/

def site (e : Reading) (v : V) (c : Char) : VrddhiBases.Verb :=
  {key := e.verb.key, stem := e.verb.front, final := code v,
   affix := ⟨.nic,['R','c'],"Ric"⟩, out := e.verb.front ++ [code v,c],
   preverbs := if e.verb = .vismi then ["vi"] else [],
   causer := e.causer, sourceOfFear := e.stimulus}

def augment (e : Reading) (v : V) : Option Char :=
  if VrddhiBases.fearRun (site e v 'z') then some 'z'
  else if VrddhiBases.pukRun (site e v 'p') then some 'p' else none

open VrddhiBases in
theorem applications (e : Reading) (v : V) :
    (fearRun (site e v 'z') = true ↔
      e.verb = .bhi ∧ v = .ii ∧ e.causer = e.stimulus) ∧
    (pukRun (site e v 'p') = true ↔ v = .aa) := by
  rw [exactFear.iff_spec,exactPuk.iff_spec]
  have key : e.verb.key = "BI" ↔ e.verb = .bhi := by
    cases k : e.verb <;> decide
  have other : ¬(e.verb.key = "f" ∨ e.verb.key = "hrI" ∨ e.verb.key = "vlI" ∨
      e.verb.key = "rI" ∨ e.verb.key = "knUy" ∨ e.verb.key = "kzmAy") := by
    cases k : e.verb <;> decide
  have ci : code v = 'I' ↔ v = .ii := by cases v <;> decide
  have ca : code v = 'A' ↔ v = .aa := by cases v <;> decide
  simp only [Fear,Puk,site,Effect,key,ci,ca,other,and_true,true_and,or_false]

-- connects: Panini.Certified.LexicalChanges | Panini.Certified.VrddhiBases | exclusive | An ā allomorph takes puk and excludes ṣuk even on the lexical bhī branch.
theorem exclusive (e : Reading) (v : V) (h : Head e v) :
    augment e v =
      if v = .aa then some 'p' else if e.causer = e.stimulus then some 'z' else none := by
  simp only [augment,(applications e v).1,(applications e v).2]
  rcases h with ⟨d,rfl|⟨k,rfl⟩⟩ | ⟨d,rfl⟩
  · simp
  · simp [k,d]
  · cases k : e.verb <;> simp [d,Lexeme.block,LexicalChanges.bhi,LexicalChanges.smi]

/-! ## The response fact at the very same event controls the finite ending -/

def query (e : Reading) : ActiveChoice.Query :=
  {stem := .nic (if e.verb = .bhi then .bhi else .smi),
   actor := e.causer, event := e.token,
   facts := [(e.token,.response e.affect e.stimulus)], candidate := .ting 9}

def middle (e : Reading) := ActiveChoice.middle ActiveChoice.response (query e)

theorem middle_iff (e : Reading) (h : e.affect = e.verb.affect) :
    middle e = true ↔ e.causer = e.stimulus := by
  have m : ActiveChoice.Middle (query e) := ⟨rfl,.inl ⟨9,rfl,by decide⟩⟩
  rw [middle,ActiveChoice.exactResponse.iff_spec,ActiveChoice.FromCauser,and_iff_left m]
  cases k : e.verb <;> simp [query,ActiveChoice.Has,h,k,Lexeme.affect]

def residue (e : Reading) : RemainingVoices.Residual :=
  ⟨{occurrence := e.token,facts := [],
    grounds := if middle e then [⟨e.token,68,.atmane,[]⟩] else []},
   {member := .ting 0}⟩

def voice (e : Reading) : Pada :=
  if RemainingVoices.defaultRun (residue e) then .parasmai else .atmane

-- connects: Panini.Certified.ActiveChoice | Panini.Certified.RemainingVoices | voice_eq | A direct reaction supplies the live middle ground and closes the residual active choice.
theorem voice_eq (e : Reading) (h : e.affect = e.verb.affect) :
    voice e = if e.causer = e.stimulus then .atmane else .parasmai := by
  have p : RemainingVoices.acceptP (residue e).test := ⟨rfl,rfl,.inl ⟨0,rfl,by decide⟩⟩
  have residual : RemainingVoices.defaultRun (residue e) = true ↔ e.causer ≠ e.stimulus := by
    rw [RemainingVoices.exactResidual.iff_spec,RemainingVoices.defaultSpec,and_iff_left p]
    by_cases d : e.causer = e.stimulus <;>
      simp [RemainingVoices.valid,residue,middle_iff e h,d]
  by_cases d : e.causer = e.stimulus <;> simp [voice,residual,d]

/-! ## Realize the augmented host, ṇic and śap

Internal sounds use SLP1. The consonant of puk or ṣuk already belongs
to the left member when the final-vowel test for vṛddhi is made.
Only the unaugmented branch can now reach ai + i. The next junction
(e + a) uses the i of ṇic in all branches.
-/

def raw (r : Lexeme) (v : V) (a : Option Char) : List Char :=
  let left := r.front ++ [code v] ++ a.toList
  let raised := B170.strengthen (.ordinary .nit) left
  let hist : B175.History := if a = some 'p' then .puk else .simple
  let suffix := SecondaryRoots.extensionGrade .Ric
  B175.regular raised hist suffix ++ (suffix.first :: suffix.rest)

open Sandhi in
def contact : Window := ⟨basic .ai,basic .i,true,[aa,basic .y,basic .i]⟩

def join (xs : List Char) : List Char :=
  match xs.reverse with
  | 'i' :: 'E' :: ys =>
    if Sandhi.beforeVowel Sandhi.ec contact then ys.reverse ++ ['A','y','i'] else xs
  | _ => xs

open Sandhi in
theorem ordinary_join (r : Lexeme) :
    raw r r.block.vowel none = (ordinary r).out ++ ['i'] ∧
    Sandhi.BeforeVowel Sandhi.ecRows contact ∧
    join (raw r r.block.vowel none) = r.front ++ ['A','y','i'] := by
  have legal : BeforeVowel ecRows contact :=
    ⟨rfl,.inl (by decide),.ai,[aa,basic .y],rfl,by decide,rfl⟩
  have a : raw r r.block.vowel none = (ordinary r).out ++ ['i'] := by cases r <;> rfl
  refine ⟨a,legal,?_⟩
  have j (xs : List Char) : join (xs ++ ['E','i']) = xs ++ ['A','y','i'] := by
    have h := (Sandhi.exactExpansion.iff_spec contact).mpr legal
    simp [join,List.reverse_append,h]
  rw [a,(projection _).2.1,List.append_assoc]
  exact j _

structure Trace where
  vowel : V
  inserted : Option Char
  nicStem : List Char
  pada : Pada
  deriving DecidableEq, Repr

def preverb (r : Lexeme) : String := if r = .vismi then "vi" else ""

def finish (e : Reading) (v : V) : List (Trace × String) :=
  let aug := augment e v
  let stem := join (raw e.verb v aug)
  let p := voice e
  (SecondaryRoots.lat stem p).map fun w =>
    (⟨v,aug,stem,p⟩,preverb e.verb ++ w)

def run (x : Input) : List (Trace × String) :=
  if admit x then (heads x.reading).flatMap (finish x.reading) else []

/-! ## Independent criterion

A head has a vocalic choice, a base-final addition, and a retained
causative i. The surface description uses the three pre-aya sequences
ā-p, ī-ṣ, ā-y and the ordinary third singular ta/ti outcomes. Neither
it nor the trace criterion calls the grade, augment, voice or word builder.
-/

def expected (e : Reading) (v : V) : Trace :=
  let direct := e.causer = e.stimulus
  let endGroup := if v = .aa then ['A','p'] else
    if direct then ['I','z'] else ['A','y']
  ⟨v,if v = .aa then some 'p' else if direct then some 'z' else none,
    e.verb.front ++ endGroup ++ ['i'],if direct then .atmane else .parasmai⟩

def surface (e : Reading) (v : V) : String :=
  let initial := if e.verb = .bhi then "bh" else "vism"
  let group := if v = .aa then "āp" else if e.causer = e.stimulus then "īṣ" else "āy"
  initial ++ group ++ "aya" ++ (if e.causer = e.stimulus then "te" else "ti")

def Derives (x : Input) (t : Trace) (w : String) :=
  Valid x ∧ ∃ v, Head x.reading v ∧ t = expected x.reading v ∧ w = surface x.reading v

/-- The inherited secondary-root builder grades final i and expands e
before the audible a of śap. Its possible lexical exceptions have to be
excluded on the actual derived stem. -/
theorem final_contact (ys : List Char) (p : Pada)
    (s : SecondaryRoots.signs (ys ++ ['i']) = [.shap]) :
    SecondaryRoots.lat (ys ++ ['i']) p =
      [SecondaryRoots.iast ys ++ "aya" ++ SecondaryRoots.presentEnding p] := by
  rw [SecondaryRoots.lat,s,List.flatMap_cons,List.flatMap_nil,List.append_nil,if_pos rfl]
  exact (SecondaryRoots.contacts_eq ys (SecondaryRoots.presentEnding p).toList).1

-- connects: Panini.Certified.VrddhiBases | Panini.Derivation.SecondaryRoots | finish_eq | The augment closes the root before ṇit vṛddhi while the surviving ṇic vowel still grades before śap.
theorem finish_eq (e : Reading) (f : e.affect = e.verb.affect) (v : V) (h : Head e v) :
    finish e v = [(expected e v,surface e v)] := by
  have base :
      join (raw e.verb v (augment e v)) =
        (expected e v).nicStem := by
    rw [exclusive e v h]
    rcases h with ⟨d,rfl|⟨k,rfl⟩⟩ | ⟨d,rfl⟩
    · simp only [expected,if_pos rfl,if_pos d]
      cases e.verb <;> rfl
    · simp only [expected,k,if_pos d]
      rfl
    · have old : e.verb.block.vowel ≠ .aa := by cases e.verb <;> decide
      simp only [expected,if_neg d,if_neg old,(ordinary_join e.verb).2.2]
      cases e.verb <;> rfl
  simp only [finish,base]
  simp only [exclusive e v h,voice_eq e f,expected]
  rw [final_contact]
  · rcases h with ⟨d,rfl|⟨k,rfl⟩⟩ | ⟨d,rfl⟩
    · simp only [surface,if_pos d,if_pos rfl]
      cases e.verb <;> rfl
    · simp only [surface,k,if_pos d]
      rfl
    · simp only [surface,if_neg d]
      cases e.verb <;> rfl
  · rcases h with ⟨d,rfl|⟨k,rfl⟩⟩ | ⟨d,rfl⟩
    · simp only [if_pos d,if_pos rfl]
      cases e.verb <;> rfl
    · simp only [k,if_pos d]
      rfl
    · simp only [if_neg d]
      cases e.verb <;> rfl

/-- In particular the optional retained host cannot disappear at a
suffix or ending step, even if its ā alternative has already succeeded. -/
theorem complete_heads (x : Input) (a : Valid x) :
    run x = (heads x.reading).map fun v => (expected x.reading v,surface x.reading v) := by
  rw [run,if_pos ((admitted x).mpr a)]
  have go (xs : List V) (h : ∀ v ∈ xs, Head x.reading v) :
      xs.flatMap (finish x.reading) =
        xs.map fun v => (expected x.reading v,surface x.reading v) := by
    induction xs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.flatMap_cons,finish_eq _ a.1 _ (h v (by simp)),
        ih (fun z m => h z (List.mem_cons_of_mem _ m))]
      rfl
  exact go _ (fun v m => (heads_iff _ a.1 v).mp m)

-- connects: Panini.Certified.LexicalChanges | Panini.Certified.ActiveChoice | exact | A single event and source pair determine the permissible head, subsequent addition, ṇic base, finite series and spelling.
theorem exact (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Derives x t w := by
  by_cases a : Valid x
  · rw [complete_heads x a]
    simp only [List.mem_map,heads_iff _ a.1,Prod.mk.injEq,Derives,a,true_and]
    exact exists_congr fun _ => and_congr_right fun _ => and_congr eq_comm eq_comm
  · simp [run,admitted,Derives,a]

def witness (e : Reading) : V :=
  if e.causer = e.stimulus then .aa else e.verb.block.vowel

theorem progress (x : Input) (h : Valid x) :
    (expected x.reading (witness x.reading),surface x.reading (witness x.reading)) ∈ run x := by
  apply (exact ..).mpr
  refine ⟨h,_,?_,rfl,rfl⟩
  by_cases d : x.reading.causer = x.reading.stimulus <;> simp [Head,witness,d]

def grammar : Pass Input Trace String where
  accepts := Valid
  allows := Derives
  run := run
  checked := exact
  progress x := by
    constructor
    · intro h
      exact ⟨_,_,(exact ..).mp (progress x h)⟩
    · rintro ⟨_,_,h,_⟩
      exact h

/-- All participant scans recurse on finite lists. The acyclic suffix
pipeline runs once per licensed head, at most twice. -/
theorem bound (x : Input) :
    (run x).length = if admit x then
      (if x.reading.causer = x.reading.stimulus ∧ x.reading.verb = .bhi then 2 else 1)
      else 0 := by
  by_cases a : Valid x
  · rw [complete_heads x a,List.length_map,heads_eq _ a.1,if_pos ((admitted x).mpr a)]
    by_cases d : x.reading.causer = x.reading.stimulus <;>
      by_cases k : x.reading.verb = .bhi <;> simp [d,k]
  · rw [run,if_neg (mt (admitted x).mp a),if_neg (mt (admitted x).mp a)]
    rfl

def scene (r : Lexeme) (s : Nat) : Input :=
  ⟨⟨r,r.affect,7,s,18⟩,⟨[4],[],[],[]⟩,4,[(7,.action 18),(4,.action 18)],[(7,4)]⟩

theorem contrasts :
    grammar.outputs (scene .bhi 7) = ["bhāpayate","bhīṣayate"] ∧
    grammar.outputs (scene .bhi 3) = ["bhāyayati"] ∧
    grammar.outputs (scene .vismi 7) = ["vismāpayate"] ∧
    grammar.outputs (scene .vismi 3) = ["vismāyayati"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    run {scene .bhi 7 with prompts := [(7,3)]} = [] ∧
    run {scene .bhi 7 with inner := ⟨[4,2],[(2,4)],[],[]⟩} = [] ∧
    run {scene .bhi 7 with links := [(7,.action 19),(4,.action 18)]} = [] ∧
    run {scene .vismi 7 with reading := ⟨.vismi,.fear,7,7,18⟩} = [] ∧
    "bhāṣayate" ∉ grammar.outputs (scene .bhi 7) ∧
    "bhīṣayate" ∉ grammar.outputs (scene .bhi 3) ∧
    "vismāyayate" ∉ grammar.outputs (scene .vismi 7) := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · rw [contrasts.1]
    decide
  · rw [contrasts.2.1]
    decide
  · rw [contrasts.2.2.1]
    decide

end Panini.Whole.FearBase
