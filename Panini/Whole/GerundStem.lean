import Panini.Whole.Pass
import Panini.Grammar.Phonemes
import Panini.Certified.NominalBases
import Panini.Certified.StemElisions
import Panini.Certified.LexicalChanges
import Panini.Certified.Sandhi

/-!
# The aṅga at an already chosen lyap

Input is internal, before prefix junctions. The caller supplies lexical identity,
the current grade and any earlier losses (e.g. the y in the intensive example),
mit standing, register and the selection of aniṭ ārdhadhātuka lyap. No inference
of eligibility for a compound or substitution of ktvā takes place here.

* Before ṇic or ṇiṅ we admit any two or more phones ending in a consonant.
  For mit the penult must be a or ā. We compute 6.4.92, show why 6.4.22 lets
  6.4.56 see the new vowel, and settle competition with 6.4.51 and 6.4.57.
* The other inputs are yu in mixing, plu in motion and the two unmarked kṣi
  entries. Length is settled before testing for tuk. The marked violence
  entry is out of scope, with no prediction for its independent treatment.
* Outputs are unaccented right members through tuk and audible ya. The final
  examples also join selected left members. Other boundary changes, further
  lexical exceptions and external sandhi lie outside this fragment.

Kāśikā on 6.4.51, 56–59 and 92, including the contrasts in the examples
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
Nyāsa on distinct conditions, the two āp entries and the scope of kṣi
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.56.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.57.htm
https://sanskritvidya.com/panini/6/4/59
For root-final tuk and the p of lyap see
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.71.htm
-/

namespace Panini.Whole.GerundStem

open Certified Batch Grammar Integration
open B126 (Phone Form)
open StemChanges (NiBase ISource ShortRoot)

def letter (p : Phone) := Strong.slp (Phonemes.from126 p)
def code (xs : Form) := xs.map letter
def write (xs : Form) := Nasal.spell (xs.map Phonemes.from126)

theorem transcribe (xs : Form) :
    Phonemes.slpToIAST? (String.mk (code xs)) = some (write xs) := by
  have h : String.mk (code xs) = Phonemes.slp (xs.map Phonemes.from126) := by
    simp [code,letter,Phonemes.slp,List.map_map,Function.comp_def]
  rw [h,Phonemes.slpToIAST?,Phonemes.slp_roundtrip]
  rfl

structure Edge where
  front : Form
  last : Phone
  deriving DecidableEq

def Edge.value (e : Edge) := e.front ++ [e.last]
def Edge.text (e : Edge) := code e.value

theorem edge_iff (e f : Edge) : e.text = f.text ↔ e = f := by
  refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
  have h' : Phonemes.slp (e.value.map Phonemes.from126) =
      Phonemes.slp (f.value.map Phonemes.from126) := by
    simpa [Phonemes.slp,Edge.text,code,letter,List.map_map,Function.comp_def] using h
  have k := congrArg (List.map Phonemes.to126) (Phonemes.slp_injective h')
  rw [(Phonemes.form_roundtrip [] _).2,(Phonemes.form_roundtrip [] _).2] at k
  cases e
  cases f
  simpa [Edge.value,and_comm] using congrArg List.reverse k

/-- The two members ending in āp and the morphologically distinct iṅ substitute
are tested as occurrences of the same current sound sequence. -/
structure Base where
  front : Form
  penult : Phone
  last : Sound
  source : ISource := .nic
  root : NiBase := .other
  mit : Bool := false

def Base.old (n : Base) : Edge := ⟨n.front ++ [n.penult],.p n.last⟩
def Base.reduced (n : Base) : Edge := ⟨n.front ++ [.p .a],.p n.last⟩
def Base.current (n : Base) := if n.mit then n.reduced else n.old
def withAy (e : Edge) : Edge := ⟨e.value ++ [.p .a],.p .y⟩

theorem ay_text (e : Edge) : (withAy e).text = e.text ++ ['a','y'] := by
  simp [withAy,Edge.text,Edge.value,code,letter,Phonemes.from126,Strong.slp,B165.letter]

def Supported (n : Base) :=
  (n.source = .nic ∨ n.source = .nin) ∧ (Phone.p n.last).hal = true ∧
  (n.mit = false ∨ n.penult = .aa ∨ n.penult = .p .a) ∧
  ((n.root = .apAttain ∨ n.root = .apObtain ∨ n.root = .inReplacement) →
    n.mit = false ∧ n.old.text = "Ap".toList)

def supported (n : Base) :=
  n.source != .other && (Phone.p n.last).hal &&
  (!n.mit || n.penult == .aa || n.penult == .p .a) &&
  (![NiBase.apAttain,.apObtain,.inReplacement].contains n.root ||
    (!n.mit && n.old.text == "Ap".toList))

theorem supported_iff (n : Base) : supported n ↔ Supported n := by
  have orig : (n.source != .other) = true ↔ (n.source = .nic ∨ n.source = .nin) := by
    cases n.source <;> decide
  simp only [supported,Supported,Bool.and_eq_true,Bool.or_eq_true,orig,
    beq_iff_eq,Bool.not_eq_true',and_assoc,or_assoc]
  simp only [← Bool.not_eq_true,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false]
  apply and_congr_right'
  apply and_congr_right'
  apply and_congr_right'
  constructor
  · rintro (no | yes) same
    · exact (no same).elim
    · exact yes
  · intro f
    by_cases same : n.root = .apAttain ∨ n.root = .apObtain ∨ n.root = .inReplacement
    · exact Or.inr (f same)
    · exact Or.inl same

def shortening (n : Base) (b : List Char) : StemElisions.Penult :=
  {left := code n.front,middle := letter n.penult,last := letter (.p n.last),
   following := {tag := .ni,sounds := ['i']},mit := n.mit,out := b}

/-- Slot zero is ṇi. Slot one is lyap. No identity of the conditioning
occurrences can be inferred from identity of the material affected. -/
def view (n : Base) (b r : List Char) : NominalBases.Visibility :=
  ⟨⟨6,4,92⟩,⟨6,4,56⟩,0,1,.other,.other,n.old.text,b,r,b⟩

theorem visible (n : Base) (b r : List Char) : NominalBases.View (view n b r) ↔ r = b := by
  have h : ¬ NominalBases.Shared (view n b r) := fun k => Nat.zero_ne_one k.2.2.1
  simp only [NominalBases.View,h,false_and,false_or,not_false_eq_true,true_and]
  exact and_iff_left rfl

def Prepared (n : Base) (r : List Char) :=
  (n.mit = false ∧ r = n.old.text) ∨
  ∃ b, StemElisions.Cause (shortening n b) ∧ NominalBases.View (view n b r)

theorem prepared_iff (n : Base) (ok : Supported n) (r : List Char) :
    Prepared n r ↔ r = n.current.text := by
  have h (b : List Char) : StemElisions.Cause (shortening n b) ↔
      n.mit = true ∧ b = n.reduced.text := by
    simp only [StemElisions.Cause,StemElisions.Causative,shortening,and_true]
    apply and_congr_right
    intro m
    have p := ok.2.2.1
    rw [m] at p
    rcases p with f | f | f
    · contradiction
    all_goals simp [StemElisions.Shorten,f,Base.reduced,Edge.text,Edge.value,code,
      letter,Phonemes.from126,Strong.slp,B165.letter]
  simp only [Prepared,h,visible]
  cases e : n.mit <;> simp [Base.current,e]

inductive Step where
  | loss | light | optional | longU | longI | unchanged
  deriving DecidableEq

def site (n : Base) (b out : List Char) : StemChanges.NiSite :=
  {before := b,source := n.source,following := StemChanges.lyap,root := n.root,out}

/-- Probe with the actual ay candidate. The boolean below uses the
executable reverse index of 56, while the evidence quantifies over splits. -/
def light (n : Base) (b : List Char) :=
  StemChanges.niRun (fun q => q.following.tag == .lyap &&
    q.before.reverse[1]?.any (fun c => "aiufx".toList.contains c))
    [['a','y']] (site n b (b ++ ['a','y']))

def optional (n : Base) (b : List Char) :=
  StemChanges.niRun StemChanges.reach [['a','y'],[]] (site n b (b ++ ['a','y']))

theorem light_probe (n : Base) (b : List Char) :
    light n b ↔ StemChanges.Light (site n b (b ++ ['a','y'])) :=
  StemChanges.exactLight.iff_spec _

theorem optional_probe (n : Base) (b : List Char) :
    optional n b ↔ StemChanges.Reach (site n b (b ++ ['a','y'])) :=
  StemChanges.exactReach.iff_spec _

theorem exclusive (n : Base) (b : List Char) (h : optional n b) : light n b = false := by
  have e : b = "Ap".toList := ((optional_probe n b).mp h).2.2.2.1
  subst b
  simp only [light,StemChanges.niRun]
  rw [show ((site n "Ap".toList ("Ap".toList ++ ['a','y'])).following.tag == .lyap &&
        (site n "Ap".toList ("Ap".toList ++ ['a','y'])).before.reverse[1]?.any
          (fun c => "aiufx".toList.contains c)) = false by rfl]
  simp

def NiEvidence (n : Base) (d : Step) (e : Edge) :=
  Supported n ∧ ∃ b, Prepared n b ∧
    ((d = .light ∧ StemChanges.Light (site n b e.text)) ∨
     (d = .optional ∧ StemChanges.Reach (site n b e.text) ∧ e.text ≠ b) ∨
     (d = .loss ∧ StemChanges.PlainNi (site n b e.text) ∧
        ¬∃ y, StemChanges.Light (site n b y)))

def niSteps (n : Base) : List (Step × Edge) :=
  let a := n.current
  if !supported n then []
  else if light n a.text then [(.light,withAy a)]
  else if optional n a.text then [(.optional,withAy a),(.loss,a)]
  else [(.loss,a)]

private theorem hasLight (n : Base) (a : Edge) (y : List Char) :
    StemChanges.Light (site n a.text y) ↔
      light n a.text ∧ y = (withAy a).text := by
  rw [light_probe,ay_text]
  simp [StemChanges.Light,StemChanges.Ni,site,and_assoc]

private theorem hasReach (n : Base) (a e : Edge) :
    StemChanges.Reach (site n a.text e.text) ∧ e.text ≠ a.text ↔
      optional n a.text ∧ e = withAy a := by
  rw [optional_probe,← edge_iff,ay_text]
  by_cases h : a.text = "Ap".toList
  · have r : "Ap".toList ++ ['a','y'] = "Apay".toList := rfl
    have diff : "Apay".toList ≠ "Ap".toList := by decide
    simp only [StemChanges.Reach,StemChanges.Ni,site,h,r]
    constructor
    · rintro ⟨⟨a₁,a₂,a₃,_,u|u⟩,ne⟩
      · exact ⟨⟨a₁,a₂,a₃,trivial,Or.inl trivial⟩,u⟩
      · exact (ne u).elim
    · rintro ⟨⟨a₁,a₂,a₃,_⟩,u⟩
      exact ⟨⟨a₁,a₂,a₃,trivial,Or.inl u⟩,u ▸ diff⟩
  · simp only [StemChanges.Reach,site,h,false_and,and_false]

private theorem hasLoss (n : Base) (ok : Supported n) (a e : Edge) :
    StemChanges.PlainNi (site n a.text e.text) ↔ e = a := by
  have h : StemChanges.Ni (site n a.text e.text) := ⟨rfl,ok.1⟩
  have k : ¬ StemChanges.Nistha (site n a.text e.text).following := by
    change ¬ (StemChanges.Tag.lyap = .kta ∨ StemChanges.Tag.lyap = .ktavatu)
    decide
  rw [StemChanges.PlainNi,and_iff_right h,and_iff_right (show
    (site n a.text e.text).following.it = false from rfl),and_iff_right k]
  exact edge_iff e a

theorem ni_iff (n : Base) (d : Step) (e : Edge) :
    (d,e) ∈ niSteps n ↔ NiEvidence n d e := by
  by_cases ok : Supported n
  · have yes := (supported_iff n).mpr ok
    simp only [NiEvidence,ok,true_and,prepared_iff n ok,exists_eq_left,hasLight,
      hasReach,hasLoss n ok,edge_iff,exists_and_left,exists_eq',and_true]
    simp only [niSteps,yes,Bool.not_true,Bool.false_eq_true,if_false]
    by_cases h : light n n.current.text
    · have no : ¬ optional n n.current.text := fun k => Bool.false_ne_true
        ((exclusive n _ k).symm.trans h)
      simp [h,no]
    · by_cases k : optional n n.current.text <;> simp [h,k,and_assoc]
  · have no : supported n = false := Bool.eq_false_iff.mpr (mt (supported_iff n).mp ok)
    simp [niSteps,no,NiEvidence,ok]

/-! The lexical input fixes the internal phones for the four simple roots.
Unknown roots and the marked homonym cannot enter via an unchanged fallback. -/
def Simple (r : ShortRoot) :=
  r = .yuMix ∨ r = .pluMove ∨ r = .ksiDecay ∨ r = .ksiDwell

def simple (r : ShortRoot) :=
  [ShortRoot.yuMix,.pluMove,.ksiDecay,.ksiDwell].contains r

theorem simple_iff (r : ShortRoot) : simple r ↔ Simple r := by
  simp [simple,Simple]

def radical : ShortRoot → Edge
  | .yuMix => ⟨[.p .y],.p .u⟩
  | .pluMove => ⟨[.p .p,.p .l],.p .u⟩
  | .ksiDecay | .ksiDwell => ⟨[.p .k,.p .«ṣ»],.p .i⟩
  | .ksisHarm | .other => ⟨[],.p .h⟩

def lengthSite (r : ShortRoot) (v : Bool) (z : List Char) : StemChanges.LengthSite :=
  {left := code (radical r).front,last := letter (radical r).last,
   following := StemChanges.lyap,out := z,root := r,vedic := v}

def extend (r : ShortRoot) (p : Phone) : Edge := ⟨(radical r).front,p⟩

def longU (r : ShortRoot) (v : Bool) :=
  StemChanges.yu (lengthSite r v (extend r .uu).text)
def longI (r : ShortRoot) (v : Bool) :=
  StemChanges.decayGerund (lengthSite r v (extend r .ii).text)

def RootEvidence (r : ShortRoot) (v : Bool) (d : Step) (e : Edge) :=
  Simple r ∧
    ((d = .longU ∧ StemChanges.Yu (lengthSite r v e.text)) ∨
     (d = .longI ∧ StemChanges.DecayGerund (lengthSite r v e.text)) ∨
     (d = .unchanged ∧ e = radical r ∧
        (¬∃ y, StemChanges.Yu (lengthSite r v y)) ∧
        (¬∃ y, StemChanges.DecayGerund (lengthSite r v y))))

def rootSteps (r : ShortRoot) (v : Bool) : List (Step × Edge) :=
  if !simple r then []
  else if longU r v then [(.longU,extend r .uu)]
  else if longI r v then [(.longI,extend r .ii)]
  else [(.unchanged,radical r)]

private theorem extended (r : ShortRoot) (p : Phone) :
    (extend r p).text = code (radical r).front ++ [letter p] := by
  simp [extend,Edge.text,Edge.value,code]

private theorem yu_iff (r : ShortRoot) (v : Bool) (y : List Char) :
    StemChanges.Yu (lengthSite r v y) ↔ longU r v ∧ y = (extend r .uu).text := by
  rw [longU,StemChanges.exactYu.iff_spec,extended]
  simp [StemChanges.Yu,lengthSite,show letter .uu = 'U' from rfl,and_assoc]

private theorem ksi_iff (r : ShortRoot) (v : Bool) (y : List Char) :
    StemChanges.DecayGerund (lengthSite r v y) ↔ longI r v ∧ y = (extend r .ii).text := by
  rw [longI,StemChanges.exactDecayGerund.iff_spec,extended]
  simp [StemChanges.DecayGerund,StemChanges.Kshi,lengthSite,
    show letter .ii = 'I' from rfl,and_assoc]

theorem root_iff (r : ShortRoot) (v : Bool) (d : Step) (e : Edge) :
    (d,e) ∈ rootSteps r v ↔ RootEvidence r v d e := by
  simp only [RootEvidence,yu_iff,ksi_iff,exists_and_left,exists_eq',and_true,edge_iff,
    ← simple_iff]
  have notBoth : longU r v = true → longI r v = false := by
    cases r <;> cases v <;> decide
  by_cases yes : simple r
  · by_cases u : longU r v
    · simp [rootSteps,yes,u,notBoth u]
    · by_cases i : longI r v <;> simp [rootSteps,yes,u,i]
  · simp [rootSteps,yes]

inductive Input where
  | derived (n : Base)
  | direct (r : ShortRoot) (vedic : Bool)

def Domain : Input → Prop
  | .derived n => Supported n
  | .direct r _ => Simple r

def Evidence : Input → Step → Edge → Prop
  | .derived n => NiEvidence n
  | .direct r v => RootEvidence r v

def stems : Input → List (Step × Edge)
  | .derived n => niSteps n
  | .direct r v => rootSteps r v

theorem stems_iff (x : Input) (d : Step) (e : Edge) :
    (d,e) ∈ stems x ↔ Evidence x d e := by
  cases x with
  | derived n => exact ni_iff n d e
  | direct r v => exact root_iff r v d e

theorem capacity (x : Input) :
    (Domain x ↔ (stems x).length > 0) ∧ (stems x).length ≤ 2 := by
  cases x with
  | derived n =>
    simp only [Domain,stems,niSteps,← supported_iff]
    cases supported n <;> cases light n n.current.text <;>
      cases optional n n.current.text <;> simp
  | direct r v =>
    simp only [Domain,stems,rootSteps,← simple_iff]
    cases simple r <;> cases longU r v <;> cases longI r v <;> simp

def stemPass : Pass Input Step Edge where
  accepts := Domain
  allows := Evidence
  run := stems
  checked := stems_iff
  progress x := by
    rw [(capacity x).1]
    simp only [← stems_iff]
    cases stems x with
    | nil => simp
    | cons p l => exact iff_of_true (Nat.succ_pos _) ⟨p.1,p.2,by simp⟩

/-! Keep the p of lyap for 6.1.71. The effective k inherited in the
stem analysis and the two indicatory sounds of lyap have distinct jobs. -/
def lyap : B126.Affix := ⟨.krt,[.l,.p],[.p .y,.p .a]⟩

theorem suffix_agreement :
    code lyap.body = StemChanges.lyap.sounds ∧
    StemChanges.lyap.secondary = true ∧ StemChanges.lyap.it = false ∧
    write lyap.body = "ya" := ⟨rfl,rfl,rfl,rfl⟩

def contact (e : Edge) (z : Form) : LexicalChanges.TukSite :=
  ⟨e.front,e.last,.internal,true,lyap,z⟩

def Attachment (e : Edge) (t : Bool) (w : Form) :=
  ∃ z, ((t = true ∧ LexicalChanges.Tuk (contact e z)) ∨
    (t = false ∧ (¬∃ y, LexicalChanges.Tuk (contact e y)) ∧ z = e.value)) ∧
    w = z ++ lyap.body

def finish (e : Edge) :=
  B126.beforeKrt e.front e.last lyap ++ lyap.body

theorem tuk_iff (e : Edge) (z : Form) :
    LexicalChanges.Tuk (contact e z) ↔ e.last.short = true ∧ z = e.value ++ [.p .t] := by
  rw [← LexicalChanges.exactKrtT.iff_spec]
  simp [LexicalChanges.krtT,contact,LexicalChanges.internalLast,
    B126.krt_tuk_iff,lyap,Edge.value]
  intro h
  simp [B126.beforeKrt,h]

theorem attachment_iff (e : Edge) (t : Bool) (w : Form) :
    Attachment e t w ↔ t = e.last.short ∧ w = finish e := by
  simp only [Attachment,tuk_iff,exists_and_left,exists_eq',and_true]
  cases h : e.last.short <;>
    simp [finish,B126.beforeKrt,lyap,h,Edge.value,and_assoc,exists_and_left]

def suffixPass : Pass Edge Bool Form where
  accepts _ := True
  allows := Attachment
  run e := [(e.last.short,finish e)]
  checked e t w := by simp [attachment_iff]
  progress e := iff_of_true trivial ⟨_,_,(attachment_iff e _ _).mpr ⟨rfl,rfl⟩⟩

abbrev Path := Step × Edge × Bool
def grammar : Pass Input Path Form :=
  stemPass.chain suffixPass (fun _ _ _ _ => trivial)

theorem path_iff (x : Input) (d : Step) (e : Edge) (t : Bool) (w : Form) :
    ((d,e,t),w) ∈ grammar.run x ↔ Evidence x d e ∧ Attachment e t w :=
  grammar.checked x (d,e,t) w

theorem continues {x : Input} {d : Step} {e : Edge} (h : (d,e) ∈ stems x) :
    ∃ t w, ((d,e,t),w) ∈ grammar.run x :=
  stemPass.continues suffixPass (fun _ _ _ _ => trivial) h

def Licensed (x : Input) (w : Form) :=
  ∃ d e t, Evidence x d e ∧ Attachment e t w

theorem forms_iff (x : Input) (w : Form) : w ∈ grammar.outputs x ↔ Licensed x w := by
  rw [Pass.realizes]
  exact ⟨fun ⟨⟨d,e,t⟩,h⟩ => ⟨d,e,t,h⟩,fun ⟨d,e,t,h⟩ => ⟨(d,e,t),h⟩⟩

/-- Both passes terminate by construction. No recursive search, repeated
application or fuel cut-off. Exactly one continuation per stem. -/
theorem outputs (x : Input) :
    grammar.outputs x = (stems x).map (fun r => finish r.2) := by
  unfold grammar
  rw [Pass.outputs_chain]
  change (((stems x).map Prod.snd).flatMap suffixPass.outputs) = _
  generalize stems x = rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,List.flatMap_cons,ih]
    rfl

theorem bounded (x : Input) :
    (Domain x ↔ (grammar.outputs x).length > 0) ∧ (grammar.outputs x).length ≤ 2 := by
  rw [outputs,List.length_map]
  exact capacity x

/-- The sole source of two paths is the lexical āp alternation.
The homophonous substitute of iṅ cannot supply the second path. -/
theorem two_iff (n : Base) :
    (niSteps n).length = 2 ↔ Supported n ∧ (n.root = .apAttain ∨ n.root = .apObtain) := by
  by_cases ok : Supported n
  · have yes := (supported_iff n).mpr ok
    have opt : optional n n.current.text ↔ n.root = .apAttain ∨ n.root = .apObtain := by
      rw [optional_probe]
      constructor
      · exact fun h => h.2.2.1
      · intro h
        have a := ok.2.2.2 (h.imp_right Or.inl)
        have b : n.current.text = "Ap".toList := by simp [Base.current,a.1,a.2]
        rw [b]
        exact ⟨⟨rfl,ok.1⟩,rfl,h,rfl,Or.inl rfl⟩
    rw [← opt]
    by_cases p : optional n n.current.text
    · simp [niSteps,ok,yes,p,exclusive n _ p]
    · cases h : light n n.current.text <;> simp [niSteps,ok,yes,p,h]
  · have no := Bool.eq_false_iff.mpr (mt (supported_iff n).mp ok)
    simp [niSteps,no,ok]

private theorem different (e : Edge) : finish (withAy e) ≠ finish e := by
  intro eq
  have h := congrArg List.length eq
  have non : (Phone.p .y).short = false := by decide
  cases b : e.last.short <;>
    simp [finish,B126.beforeKrt,withAy,Edge.value,lyap,non,b] at h

def Two : Input → Prop
  | .derived n => Supported n ∧ (n.root = .apAttain ∨ n.root = .apObtain)
  | .direct _ _ => False

theorem distinct (x : Input) :
    (grammar.outputs x).Nodup ∧ ((grammar.outputs x).length = 2 ↔ Two x) := by
  rw [outputs,List.length_map]
  cases x with
  | derived n =>
    refine ⟨?_,two_iff n⟩
    simp only [stems,niSteps]
    cases supported n <;> cases light n n.current.text <;>
      cases optional n n.current.text <;> simp [different]
  | direct r v =>
    simp only [stems,rootSteps,Two]
    cases simple r <;> cases longU r v <;> cases longI r v <;> simp

/-! Fully joined illustrations. For a consonant-initial member, supply the
left phones as already resolved. For ā-initial members the two contacts below
implement pra + ā and adhi + ā. No other vowel junctions are offered.
Kāśikā on 6.1.77 and 6.1.101
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
-/
inductive Left where
  | stable (before : Form)
  | praA
  | adhiA

def join : Left → Form → Option Form
  | .stable ps,p :: tail => if p.hal then some (ps ++ p :: tail) else none
  | .praA,.aa :: tail => some ([.p .p,.p .r,.aa] ++ tail)
  | .adhiA,.aa :: tail => some ([.p .a,.p .dh,.p .y,.aa] ++ tail)
  | _,_ => none

def Joined : Left → Form → Form → Prop
  | .stable ps,w,z => (∃ p t, w = p :: t ∧ p.hal = true) ∧ z = ps ++ w
  | .praA,w,z => ∃ t, w = .aa :: t ∧
      Sandhi.Homogeneous ⟨Sandhi.basic .a,Sandhi.aa,true,[Sandhi.aa]⟩ ∧
      z = [.p .p,.p .r,.aa] ++ t
  | .adhiA,w,z => ∃ t, w = .aa :: t ∧
      Sandhi.BeforeVowel Sandhi.yanRows
        ⟨Sandhi.basic .i,Sandhi.aa,true,[Sandhi.basic .y,Sandhi.aa]⟩ ∧
      z = [.p .a,.p .dh,.p .y,.aa] ++ t

theorem joined_iff (l : Left) (w z : Form) : join l w = some z ↔ Joined l w z := by
  have p : Sandhi.Homogeneous ⟨Sandhi.basic .a,Sandhi.aa,true,[Sandhi.aa]⟩ :=
    (Sandhi.exactHomogeneous.iff_spec _).mp rfl
  have a : Sandhi.BeforeVowel Sandhi.yanRows
      ⟨Sandhi.basic .i,Sandhi.aa,true,[Sandhi.basic .y,Sandhi.aa]⟩ :=
    (Sandhi.exactGlide.iff_spec _).mp rfl
  cases l with
  | stable ps =>
    cases w with
    | nil => simp [join,Joined]
    | cons b t =>
      have eq : (∃ p t', b :: t = p :: t' ∧ p.hal = true) ↔ b.hal = true :=
        ⟨fun ⟨p,_,e,k⟩ => (List.cons.inj e).1.symm ▸ k,fun k => ⟨b,t,rfl,k⟩⟩
      rw [Joined,eq]
      cases h : b.hal <;> simp [join,h,eq_comm]
  | _ =>
    cases w with
    | nil => simp [join,Joined]
    | cons b t => cases b <;> simp [join,Joined,a,p,eq_comm]

def words (l : Left) (x : Input) :=
  ((grammar.outputs x).filterMap (join l)).map write

theorem words_iff (l : Left) (x : Input) (s : String) :
    s ∈ words l x ↔ ∃ w z, Licensed x w ∧ Joined l w z ∧
      Phonemes.slpToIAST? (String.mk (code z)) = some s := by
  simp only [words,List.mem_map,List.mem_filterMap,forms_iff,joined_iff,
    transcribe,Option.some.injEq]
  exact ⟨fun ⟨z,⟨w,h,k⟩,m⟩ => ⟨w,z,h,k,m⟩,fun ⟨w,z,h,k,m⟩ => ⟨z,⟨w,h,k⟩,m⟩⟩

def pra : Left := .stable [.p .p,.p .r,.p .a]
def tam : Base := {front := [.p .t],penult := .aa,last := .m,mit := true}
def pat : Base := {front := [.p .p],penult := .aa,last := .t}
def ap (r : NiBase) : Base := {front := [],penult := .aa,last := .p,root := r}

theorem examples :
    words pra (.derived tam) = ["pratamayya"] ∧
    words pra (.derived pat) = ["prapātya"] ∧
    words .praA (.derived (ap .apAttain)) = ["prāpayya","prāpya"] ∧
    words .praA (.derived (ap .apObtain)) = ["prāpayya","prāpya"] ∧
    words .adhiA (.derived (ap .inReplacement)) = ["adhyāpya"] ∧
    words (.stable [.p .v,.p .i]) (.direct .yuMix true) = ["viyūya"] ∧
    words (.stable [.p .p,.p .a,.p .r,.p .i]) (.direct .pluMove true) = ["pariplūya"] ∧
    words (.stable [.aa]) (.direct .pluMove false) = ["āplutya"] ∧
    words pra (.direct .ksiDecay false) = ["prakṣīya"] ∧
    words pra (.direct .ksiDwell true) = ["prakṣīya"] := by
  repeat' apply And.intro
  all_goals rfl

theorem controls :
    "pratāmya" ∉ words pra (.derived tam) ∧
    "pratamya" ∉ words pra (.derived tam) ∧
    "prapātayya" ∉ words pra (.derived pat) ∧
    "adhyāpayya" ∉ words .adhiA (.derived (ap .inReplacement)) ∧
    "āplūya" ∉ words (.stable [.aa]) (.direct .pluMove false) ∧
    "prakṣitya" ∉ words pra (.direct .ksiDecay false) ∧
    grammar.outputs (.direct .ksisHarm false) = [] ∧
    grammar.outputs (.derived {tam with source := .other}) = [] ∧
    grammar.outputs (.derived {pat with root := .apAttain}) = [] ∧
    grammar.outputs (.derived {pat with last := .a}) = [] := by
  repeat' apply And.intro
  all_goals decide

end Panini.Whole.GerundStem
