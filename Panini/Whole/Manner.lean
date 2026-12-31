import Panini.Whole.Pass
import Panini.Grammar.Phonemes
import Panini.Certified.AdverbialChanges
import Panini.Certified.RootDoubling
import Panini.Certified.EchoVowels

/-!
# From a change of state to competing cvi and sāti forms

The separate Derivation.FinalAffix study concerns ḍāc repetition. Here
the input is a predicate changing over observed parts, with no copying.
The Kāśikā distinguishes an entire substance from a change affecting
even just part of each individual. It retains cvi alongside sāti but
does not extend cvi to sam-pad. At 5.4.51 the new operation is deletion.
See the Puṣpā text on 5.4.50–53 and 7.4.26, 32.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/

Here the relevant substance is partitioned into individual rows and
their parts. We require a nonempty observation for every row. The
plural reading requires at least two individual occurrences. Both
extent tests can succeed together. Absence must be established in
the initial inventory of *every* part. One unknown inventory blocks
the inference. The row partition, complete inventories when present,
denotation of the predicate, subject of the underlying becoming,
bearer of the intended property, link to the verb and morphological
segmentation are evidence supplied by the caller.

The productive domain is a/ā/i/u plus the six s-final lexical heads,
with arbitrary preceding members in the shared phone inventory.
Stems are prepared for this stage, excluding independent competing
stem treatments. Output is the unaccented pre-sandhi sequence with
the usual post-marker exponents (zero for cvi, sāt for sāti) or a
request to use the free construction. No internal sandhi of compounds,
marker analysis, inflection or derivation of the free phrase. Other
grounds such as authority at 5.4.54 are outside this transformation.
-/

namespace Panini.Whole.Manner

open Panini.Certified
open AdverbialChanges
open Batch.B126 (Phone Form)

inductive Vowel where
  | a | aa | i | u
  deriving DecidableEq, Repr

def Vowel.phone : Vowel → Phone
  | .a => .p .a | .aa => .aa | .i => .p .i | .u => .p .u

def Vowel.letter : Vowel → Char
  | .a => 'a' | .aa => 'ā' | .i => 'i' | .u => 'u'

inductive Name where
  | arus | manas | cakshus | cetas | rahas | rajas
  deriving DecidableEq, Repr

inductive Head where
  | plain (body : Form) (v : Vowel)
  | named (n : Name)
  deriving DecidableEq, Repr

def Head.body : Head → Form
  | .plain b _ => b
  | .named .arus => [.p .a,.p .r]
  | .named .manas => [.p .m,.p .a,.p .n]
  | .named .cakshus => [.p .c,.p .a,.p .k,.p .«ṣ»]
  | .named .cetas => [.p .c,.p .e,.p .t]
  | .named .rahas => [.p .r,.p .a,.p .h]
  | .named .rajas => [.p .r,.p .a,.p .j]

def Head.vowel : Head → Vowel
  | .plain _ v => v
  | .named .arus | .named .cakshus => .u
  | .named _ => .a

def Head.bare (h : Head) := h.body ++ [h.vowel.phone]

def Head.original (h : Head) := h.bare ++ match h with
  | .plain .. => []
  | .named _ => [.p .s]

def code (f : Form) := Grammar.Phonemes.slp (f.map Grammar.Phonemes.from126)
def iast (f : Form) := Integration.Nasal.spell (f.map Grammar.Phonemes.from126)

structure Part where
  before : Option (List Nat)
  after : List Nat

structure Input where
  property : Nat
  subject : Nat
  bearer : Nat
  rows : List (List Part)
  verb : Verb
  prior : List Form
  head : Head

def New (x : Input) : Prop :=
  x.bearer = x.subject ∧
  (∀ row ∈ x.rows, row ≠ [] ∧ ∀ p ∈ row,
    ∃ old, p.before = some old ∧ x.property ∉ old) ∧
  ∃ row ∈ x.rows, ∃ p ∈ row, x.property ∈ p.after

def Entire (x : Input) : Prop :=
  ∀ row ∈ x.rows, ∀ p ∈ row, x.property ∈ p.after

def Pervades (x : Input) : Prop :=
  2 ≤ x.rows.length ∧ ∀ row ∈ x.rows, ∃ p ∈ row, x.property ∈ p.after

def CanCvi (x : Input) := New x ∧ Three x.verb
def CanSati (x : Input) := New x ∧
  ((Entire x ∧ Three x.verb) ∨ (Pervades x ∧ Four x.verb))

def Valid (x : Input) := CanCvi x ∨ CanSati x

def priorClear (x : Input) := x.rows.all fun row =>
  !row.isEmpty && row.all fun p => p.before.any (fun old => !old.contains x.property)

def frame (x : Input) : Frame :=
  { parts := x.prior.map code ++ [code x.head.original]
    verb := x.verb
    changeRole := if x.bearer == x.subject then .subject else .other
    previously := if priorClear x then some false else none
    subsequently := x.rows.any (fun row => row.any (fun p => p.after.contains x.property))
    entireSubstance := x.rows.all (fun row => row.all (fun p => p.after.contains x.property))
    acrossAll := decide (2 ≤ x.rows.length) &&
      x.rows.all (fun row => row.any (fun p => p.after.contains x.property)) }

theorem observation (x : Input) : Transformation (frame x) ↔ New x := by
  have prior (t : Option (List Nat)) :
      t.any (fun old => !old.contains x.property) = true ↔
      ∃ old, t = some old ∧ x.property ∉ old := by
    cases t <;> simp
  simp only [Transformation,frame,priorClear,New,List.any_eq_true,List.all_eq_true,
    Bool.and_eq_true,prior]
  simp

theorem entire_iff (x : Input) : (frame x).entireSubstance = true ↔ Entire x := by
  simp [frame,Entire,List.all_eq_true]

theorem pervades_iff (x : Input) : (frame x).acrossAll = true ↔ Pervades x := by
  simp [frame,Pervades,List.all_eq_true,List.any_eq_true]

def proposal (x : Input) (s : Suffix) : Query :=
  ⟨frame x, attach (frame x) false s⟩

theorem attached_iff (x : Input) (s t : Suffix) :
    Attached (proposal x s) false t ↔ s = t := by
  simp [Attached,proposal,attach,material]

theorem allows_iff (x : Input) (s t : Suffix) :
    Allows (proposal x s) false t ↔ s = t := by
  rw [Allows,attached_iff]
  exact or_iff_right (by simp [proposal,attach])

def cviVote (x : Input) := offer false .cvi cvi (proposal x .cvi)

def satiVote (x : Input) :=
  run false true wholly (proposal x .sati) ||
  run false true throughout (proposal x .sati)

/-- Every complete-substance phrase is covered already by the general
grant. Only the pervasive reading can enlarge the verb set. -/
def freeVote (x : Input) :=
  offer false .cvi cvi ⟨frame x,.phrase⟩ ||
  run false true throughout ⟨frame x,.phrase⟩

theorem cvi_iff (x : Input) : cviVote x = true ↔ CanCvi x := by
  rw [cviVote,exactBecoming.iff_spec,Becoming,allows_iff]
  change Three x.verb ∧ Transformation (frame x) ∧ _ ↔ _
  simp [observation,CanCvi,and_comm]

theorem sati_iff (x : Input) : satiVote x = true ↔ CanSati x := by
  rw [satiVote,Bool.or_eq_true,exactWhole.iff_spec,exactPervasive.iff_spec,
    Whole,Pervasive]
  simp only [allows_iff,attached_iff]
  simp only [proposal,observation,entire_iff,pervades_iff,true_or,false_or,
    and_true,or_true,and_false,or_false,reduceCtorEq]
  change (Entire x ∧ New x ∧ Three x.verb) ∨ (Pervades x ∧ New x ∧ Four x.verb) ↔ _
  unfold CanSati
  rw [and_or_left]
  exact or_congr and_left_comm and_left_comm

theorem free_iff (x : Input) : freeVote x = true ↔ Valid x := by
  rw [freeVote,Bool.or_eq_true,exactBecoming.iff_spec,exactPervasive.iff_spec,
    Becoming,Pervasive]
  have no : ¬ Attached ⟨frame x,.phrase⟩ false .cvi := by simp [Attached]
  simp only [Allows,true_or,no,and_true,and_false,or_false,observation,pervades_iff]
  change Three x.verb ∧ New x ∨ Pervades x ∧ New x ∧ Four x.verb ↔ _
  constructor
  · rintro (⟨t,n⟩|⟨p,n,f⟩)
    · exact .inl ⟨n,t⟩
    · exact .inr ⟨n,.inr ⟨p,f⟩⟩
  · rintro (⟨n,t⟩|⟨n,(⟨_,t⟩|⟨p,f⟩)⟩)
    · exact .inl ⟨t,n⟩
    · exact .inl ⟨t,n⟩
    · exact .inr ⟨p,n,f⟩

/-- The edit is checked on the selected cvi derivation with the
complete earlier member sequence still present. -/
def stripVote (x : Input) :=
  trim ⟨⟨frame x,.derived ((x.prior.map code).map Piece.nominal ++
    [.nominal (code x.head.bare),.affix .cvi])⟩,.cvi⟩

theorem named_loss (n : Name) :
    LossPair (code (Head.named n).original) (code (Head.named n).bare) := by
  cases n <;> unfold LossPair <;> decide

theorem strip_iff (x : Input) (n : Name) (h : x.head = .named n) :
    stripVote x = true ↔ CanCvi x := by
  rw [stripVote,exactLoss.iff_spec]
  constructor
  · exact fun k => ⟨(observation _).mp k.2.1,k.2.2.1⟩
  · rintro ⟨w,t⟩
    exact ⟨rfl,(observation _).mpr w,t,x.prior.map code,
      code x.head.original,code x.head.bare,rfl,by rw [h]; exact named_loss n,rfl⟩

inductive Path where
  | free | cvi | sati
  deriving DecidableEq, Repr

inductive Pending where
  | free
  | cvi (body : Form) (v : Vowel)
  | sati (stem : Form)
  deriving DecidableEq, Repr

def Eligible (x : Input) : Path → Prop
  | .free => Valid x
  | .cvi => CanCvi x
  | .sati => CanSati x

def vote (x : Input) : Path → Bool
  | .free => freeVote x
  | .cvi => cviVote x && match x.head with
    | .plain .. => true
    | .named _ => stripVote x
  | .sati => satiVote x

theorem vote_iff (x : Input) (k : Path) : vote x k = true ↔ Eligible x k := by
  cases k with
  | free => exact free_iff x
  | sati => exact sati_iff x
  | cvi =>
    unfold vote
    cases h : x.head with
    | plain => simp [cvi_iff,Eligible]
    | named n => simp [cvi_iff,strip_iff x n h,Eligible]

def prepare (x : Input) : Path → Pending
  | .free => .free
  | .cvi => .cvi (x.prior.flatten ++ x.head.body) x.head.vowel
  | .sati => .sati (x.prior.flatten ++ x.head.original)

def choices (x : Input) := [Path.free,.cvi,.sati].filter (vote x)

theorem choices_iff (x : Input) (k : Path) : k ∈ choices x ↔ Eligible x k := by
  rw [choices,List.mem_filter,vote_iff]
  exact and_iff_right (by cases k <;> simp)

def select : Pass Input Path Pending where
  accepts := Valid
  allows x k m := Eligible x k ∧ m = prepare x k
  run x := (choices x).map fun k => (k,prepare x k)
  checked := by
    intro x k m
    rw [List.mem_map]
    constructor
    · rintro ⟨a,h,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨(choices_iff x _).mp h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨k,(choices_iff x k).mpr h,rfl⟩
  progress := by
    intro x
    constructor
    · exact fun h => ⟨.free,_,h,rfl⟩
    · rintro ⟨k,m,e,_⟩
      cases k with
      | free => exact e
      | cvi => exact .inl e
      | sati => exact .inr e

/-! The same exposed vowel goes to both phonological decisions. The
specific prescription for a/ā takes priority over long ā. On other
members of this domain the ordinary length operation supplies ī/ū. -/

def Vowel.long : Vowel → Phone
  | .a | .aa => .aa
  | .i => .ii
  | .u => .uu

def ordinary (b : Form) (v : Vowel) :=
  RootDoubling.cviLength ⟨b ++ [v.phone],⟨.taddhita,[],[]⟩,false,"cvi",b ++ [v.long]⟩

def special (b : Form) (v : Vowel) :=
  CompoundGender.check (EchoVowels.replaceLast (EchoVowels.ordinaryI .cvi) 'ī')
    ⟨{body := iast b,last := v.letter,suffix := .cvi},iast b ++ "ī"⟩

theorem ordinary_yes (b : Form) (v : Vowel) : ordinary b v = true := by
  rw [ordinary,RootDoubling.exactCvi.iff_spec]
  refine ⟨rfl,b,v.phone,v.long,rfl,?_,rfl⟩
  cases v <;> unfold RootDoubling.LongForm <;> decide

theorem special_iff (b : Form) (v : Vowel) :
    special b v = true ↔ v = .a ∨ v = .aa := by
  rw [special,EchoVowels.exactCviI.iff_spec,EchoVowels.FinalI]
  cases v <;> simp [Vowel.letter]

inductive Surface where
  | free
  | cvi (word : Form)
  | sati (word : Form)
  deriving DecidableEq, Repr

def sat : Form := [.p .s,.aa,.p .t]

def finish : Pending → List Surface
  | .free => [.free]
  | .sati f => [.sati (f ++ sat)]
  | .cvi b v =>
    if special b v then [.cvi (b ++ [.ii])]
    else if ordinary b v then [.cvi (b ++ [v.long])]
    else []

def expected : Pending → Surface
  | .free => .free
  | .sati f => .sati (f ++ sat)
  | .cvi b v => .cvi (b ++ [if v = .u then .uu else .ii])

-- connects: Panini.Certified.RootDoubling | Panini.Certified.EchoVowels | precedence | Resolve the two effective cvi vowel operations on one and the same aṅga.
theorem precedence (m : Pending) : finish m = [expected m] := by
  cases m with
  | free | sati => rfl
  | cvi b v => cases v <;> simp [finish,expected,special_iff,ordinary_yes,Vowel.long]

def realize : Pass Pending Unit Surface where
  accepts _ := True
  allows m _ y := y = expected m
  run m := (finish m).map (fun y => ((),y))
  checked := by
    rintro m ⟨⟩ y
    simp [precedence]
  progress m := iff_of_true trivial ⟨(),expected m,rfl⟩

def pipeline := select.chain realize (fun _ _ _ _ => trivial)

/-- The criterion on final words uses only observed states, lexeme
structure and the phonological shape of the intended derivative. -/
def Reading (x : Input) : Surface → Prop
  | .free => Valid x
  | .sati word => CanSati x ∧ word = x.prior.flatten ++ x.head.original ++ sat
  | .cvi word => CanCvi x ∧
    ((x.head.vowel = .u ∧ word = x.prior.flatten ++ x.head.body ++ [.uu]) ∨
     (x.head.vowel ≠ .u ∧ word = x.prior.flatten ++ x.head.body ++ [.ii]))

theorem expansion (x : Input) :
    pipeline.outputs x = (choices x).map (fun k => expected (prepare x k)) := by
  rw [pipeline,Pass.outputs_chain]
  have first : select.outputs x = (choices x).map (prepare x) := by
    simp [Pass.outputs,select,Function.comp_def]
  have last (m : Pending) : realize.outputs m = [expected m] := by
    simp [Pass.outputs,realize,precedence]
  rw [first]
  induction choices x with
  | nil => rfl
  | cons k ks ih => simp only [List.map_cons,List.flatMap_cons,last,ih]; rfl

-- connects: Panini.Certified.AdverbialChanges | Panini.Certified.EchoVowels | sound_complete | A selected cvi on manas exposes a for ī while sāti keeps s and the original vowel.
-- connects: Panini.Certified.AdverbialChanges | Panini.Certified.RootDoubling | sound_complete | The same edit on arus or cakṣus exposes u for obligatory lengthening on the cvi branch.
theorem sound_complete (x : Input) (y : Surface) :
    y ∈ pipeline.outputs x ↔ Reading x y := by
  rw [expansion,List.mem_map]
  constructor
  · rintro ⟨k,h,rfl⟩
    rw [choices_iff] at h
    cases k with
    | free => exact h
    | sati => exact ⟨h,rfl⟩
    | cvi =>
      by_cases hu : x.head.vowel = .u
      · exact ⟨h,.inl ⟨hu,by rw [if_pos hu]⟩⟩
      · exact ⟨h,.inr ⟨hu,by rw [if_neg hu]⟩⟩
  · cases y with
    | free =>
      intro h
      exact ⟨.free,(choices_iff x .free).mpr h,rfl⟩
    | sati w =>
      rintro ⟨h,rfl⟩
      exact ⟨.sati,(choices_iff x .sati).mpr h,rfl⟩
    | cvi w =>
      rintro ⟨h,t⟩
      refine ⟨.cvi,(choices_iff x .cvi).mpr h,?_⟩
      rcases t with ⟨u,rfl⟩|⟨u,rfl⟩ <;> simp [prepare,expected,u]

theorem progress (x : Input) : Valid x ↔ pipeline.outputs x ≠ [] := by
  constructor
  · exact fun h => List.ne_nil_of_mem ((sound_complete x .free).mpr h)
  · intro h
    obtain ⟨y,m⟩ := List.exists_mem_of_ne_nil _ h
    rw [sound_complete] at m
    cases y with
    | free => exact m
    | cvi => exact .inl m.1
    | sati => exact .inr m.1

def Surface.path : Surface → Path
  | .free => .free | .cvi _ => .cvi | .sati _ => .sati

/-- All scans recurse on finite lists. There are exactly three tests in
the outer filter and each successful path has a single continuation.
Overlapping extent witnesses never duplicate a derivative. -/
theorem bound (x : Input) :
    (pipeline.outputs x).length ≤ 3 ∧ (pipeline.outputs x).Nodup := by
  rw [expansion,List.length_map]
  refine ⟨List.length_filter_le _ _,?_⟩
  have left (k : Path) : (expected (prepare x k)).path = k := by cases k <;> rfl
  have uniq : (choices x).Nodup :=
    List.Pairwise.filter _ (show [Path.free,.cvi,.sati].Nodup by decide)
  apply List.Pairwise.map _ _ uniq
  intro a b ne h
  exact ne ((left a).symm.trans ((congrArg Surface.path h).trans (left b)))

/-- Even when both extent conditions hold, the general ā proposal can
never survive on the cvi path. -/
theorem no_aa (x : Input) :
    Surface.cvi (x.prior.flatten ++ x.head.body ++ [.aa]) ∉ pipeline.outputs x := by
  rw [sound_complete]
  simp [Reading]

/-- Only the per-individual witnesses sustain a derivative with sam-pad.
No complete conversion of a single item can license it by itself. -/
theorem sampad (x : Input) (hv : x.verb = .sampad) :
    pipeline.outputs x ≠ [] ↔ New x ∧ Pervades x := by
  rw [← progress]
  simp [Valid,CanCvi,CanSati,Three,Four,hv]

def words (x : Input) : List (Option String) :=
  (pipeline.outputs x).map fun y => match y with
    | .free => none
    | .cvi f | .sati f => some (iast f)

private def gained : Part := ⟨some [],[7]⟩
private def untouched : Part := ⟨some [],[]⟩
private def water : Input :=
  ⟨7,0,0,[[gained,gained]],.bhu,[],.plain [.p .u,.p .d,.p .a,.p .k] .a⟩

theorem contrast :
    words water = [none,some "udakī",some "udakasāt"] ∧
    words {water with rows := [[gained,untouched]]} = [none,some "udakī"] ∧
    words {water with rows := [[gained,untouched],[gained]],verb := .sampad} =
      [none,some "udakasāt"] ∧
    words {water with rows := [[gained,untouched],[untouched]],verb := .sampad} = [] := by
  decide

theorem loss_examples :
    words {water with head := .named .arus,rows := [[gained,untouched]]} =
      [none,some "arū"] ∧
    words {water with head := .named .manas,prior := [[.p .u,.p .d]],rows := [[gained,untouched]]} = [none,some "udmanī"] ∧
    words {water with head := .plain [.p .p,.p .a,.p .«ṭ»] .u,rows := [[gained,untouched]]} = [none,some "paṭū"] := by
  decide

theorem reject :
    words {water with bearer := 1} = [] ∧
    words {water with rows := [[⟨none,[7]⟩]]} = [] ∧
    words {water with rows := [[⟨some [7],[7]⟩]]} = [] ∧
    words {water with rows := [[untouched]]} = [] ∧
    words {water with verb := .sampad} = [] := by
  decide

end Panini.Whole.Manner
