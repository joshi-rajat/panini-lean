import Panini.Whole.EchoPair
import Panini.Grammar.Phonemes
import Panini.PluralTrace
import Panini.Certified.RootChanges
import Panini.Certified.WordJoins
import Panini.Certified.LexicalChanges
import Panini.Certified.AccentRemainders
import Panini.Certified.Comparisons

/-!
# Quality and comparison, 8.1.11–12

The Kāśikā and Nyāsa give paṭupaṭuḥ, paṭupaṭvī and kālakakālikā.
The last illustrates puṃvat even in the prohibitory class of 6.3.37.
In this reading the transfer in 11 supplies the operation itself, so its
final high accent displaces the lowering of 8.1.3. The comparison in 12
has a deficient bearer compared with a full exemplar. It leaves jātīyar
available for the bearer of this kind. See
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.42.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.69.htm

Input scope is an analyzed ordinary nominative singular quality word.
Use short a or u for a masculine, long ṅī or āp for a feminine with
a supplied same-sense masculine. The feminine derivation has already
been resolved. A missing counterpart is insufficient lexical evidence.
The lexicon supplies stems already prepared for direct concatenation
at a consonant onset. Exclude further stem changes, aluk, competing
suffixes, other grounds for repetition and sentence pitch. Use a common
key for the lexical sense and its comparison scale. Comparison intent,
the level of the full exemplar and inherent denotation come from the
analysis. Numeric degrees in the examples illustrate the order only.

The two output constructors distinguish a repeated word at pause with
its independent accent from the alternative uninflected jātīyar base.
The latter stops before new gender, case and accent operations.
-/

namespace Panini.Whole.QualityCopy
open Batch Certified Grammar.Phonemes
open B126 (Form Phone)
open B132 (Pattern nuclei)

inductive End where
  | shortA | shortU | ngi | ap
  deriving DecidableEq

def End.last : End → Phone
  | .shortA => .p .a
  | .shortU => .p .u
  | .ngi => .ii
  | .ap => .aa

def End.family : End → B126.Feminine
  | .ngi => .ngi
  | .ap => .aap
  | _ => .neither

def End.fem (e : End) := e.family != .neither

def roman (s : Form) := Integration.Nasal.spell (s.map from126)
def code (s : Form) := slp (s.map from126)
def count (s : Form) := nuclei (code s)

theorem code_append (a b : Form) : code (a ++ b) = code a ++ code b := by
  simp only [code,slp,List.map_append]
  rfl

theorem roman_append (a b : Form) : roman (a ++ b) = roman a ++ roman b := by
  simp only [roman,List.map_append,spell_append]

theorem count_append (a b : Form) : count (a ++ b) = count a + count b := by
  simp [count,code_append,nuclei,List.filter_append]

structure Input where
  front : Form
  ending : End
  sense : Nat
  inherent : Bool
  level : Nat
  standard : Option (Nat × Nat)
  tones : B183.Contour
  males : List (Nat × Form) := []

def Input.stem (x : Input) := x.front ++ [x.ending.last]

theorem slots (x : Input) : count x.stem = count x.front + 1 := by
  rw [Input.stem,count_append]
  have h (e : End) : count [e.last] = 1 := by cases e <;> decide
  rw [h]

def original (x : Input) : Repetition.Form :=
  {key := roman x.stem, ending := ["su"], tones := x.tones}

def scene (x : Input) : Repetition.Context :=
  {form := original x, category := .sup, qualityWord := x.inherent,
   resembles := x.standard.any fun v => v.1 == x.sense,
   extent := x.level, full := (x.standard.map Prod.snd).getD 0}

def Eligible (x : Input) : Prop :=
  x.inherent = true ∧ (∃ n, x.standard = some (x.sense,n) ∧ x.level < n) ∧
    (∃ h t, x.front = h :: t ∧ h.hal = true) ∧
    x.tones.length = count x.front + 1

def aligned (x : Input) :=
  x.front.head?.any Phone.hal && x.tones.length == count x.stem

theorem shape (x : Input) : aligned x = true ↔
    (∃ h t, x.front = h :: t ∧ h.hal = true) ∧ x.tones.length = count x.front + 1 := by
  cases h : x.front <;> simp [aligned,slots,h]

/-- A candidate pair can be supplied by a caller. The transfer is tested
on the two actual pre-adjustment copies, and the proposal retains their
outer material. Mismatched copies cannot license a transfer here. -/
def transferred (x : Input) (p : Echo.Pair) :=
  match p.copies.copies with
  | [a,b] =>
    Repetition.later ⟨⟨8,1,12⟩,.whole,a,b,Repetition.asKarmadharaya⟩ &&
    Repetition.likeness ⟨scene x,{p.copies with work := Repetition.asKarmadharaya}⟩
  | _ => false

def copyOK (x : Input) (p : Echo.Pair) :=
  aligned x && Echo.valid ⟨12,original x,[]⟩ (original x) p && transferred x p

def kindOK (x : Input) :=
  aligned x && Repetition.likeness ⟨scene x,Repetition.single (original x) ["jātīyar"]⟩

theorem comparison (x : Input) :
    (aligned x = true ∧ (scene x).qualityWord = true ∧
      (scene x).resembles = true ∧ (scene x).extent < (scene x).full) ↔ Eligible x := by
  cases h : x.standard with
  | none => simp [scene,h,Eligible]
  | some v =>
    rcases v with ⟨i,n⟩
    simp [scene,h,Eligible,shape,and_assoc,and_left_comm,and_comm]

theorem transferred_iff (x : Input) :
    transferred x (Echo.pair (original x)) = true ↔
      (scene x).qualityWord = true ∧ (scene x).resembles = true ∧
      (scene x).extent < (scene x).full := by
  have a : Repetition.later ⟨⟨8,1,12⟩,.whole,original x,original x,
      Repetition.asKarmadharaya⟩ = true :=
    (Repetition.exactLater.iff_spec _).mpr
      ⟨⟨rfl,original x,rfl,rfl⟩,rfl,rfl,.inl rfl,rfl⟩
  change (Repetition.later _ && Repetition.likeness
    ⟨scene x,Repetition.repeatForm (original x) Repetition.asKarmadharaya⟩) = true ↔ _
  rw [Bool.and_eq_true,and_iff_right a,Repetition.exactLikeness.iff_spec]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    and_iff_left (.inl ((Repetition.repeat_iff ..).mp rfl))

-- connects: Panini.Whole.EchoPair | Panini.Certified.Repetition | copy_iff | From a complete occurrence trace to the transferred comparison operation.
theorem copy_iff (x : Input) (p : Echo.Pair) :
    copyOK x p = true ↔ Eligible x ∧ p = Echo.pair (original x) := by
  simp only [copyOK,Bool.and_eq_true,Echo.accepted,Echo.presentation]
  have e : Echo.scope ⟨12,original x,[]⟩ := by simp [Echo.scope]
  by_cases k : p = Echo.pair (original x)
  · simp [k,e,transferred_iff,← comparison]
  · simp [k]

theorem kind_iff (x : Input) : kindOK x = true ↔ Eligible x := by
  rw [kindOK,Bool.and_eq_true,Repetition.exactLikeness.iff_spec,← comparison]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_iff_left (.inr rfl)

inductive Path where
  | doubled | jatiyar
  deriving DecidableEq

def Path.site : Path → WordJoins.Site
  | .doubled => .member .karmadharaya
  | .jatiyar => .affix "jātīyar"

def Path.enabled (x : Input) : Path → Bool
  | .doubled => copyOK x (Echo.pair (original x))
  | .jatiyar => kindOK x

theorem enabled_iff (x : Input) (p : Path) : p.enabled x = true ↔ Eligible x := by
  cases p <;> simp [Path.enabled,copy_iff,kind_iff]

/-- Lexical witnesses are inspected separately. This checks the sense of
each actual segmented masculine even if two segmentations spell alike. -/
def witness (x : Input) (p : Path) (a : Nat × Form) : WordJoins.FQuery :=
  ⟨{form := roman x.stem, feminine := x.ending.fem, basis := x.sense,
    masculine := [(a.1,roman a.2)], site := p.site,
    next := roman x.stem, nextFeminine := x.ending.fem},roman a.2⟩

def proposals (x : Input) (p : Path) :=
  if x.ending.fem then
    (x.males.filter fun a =>
      WordJoins.masculine WordJoins.reaffirm (witness x p a) &&
        decide (0 < count a.2)).map Prod.snd
  else [x.stem]

def First (x : Input) (m : Form) : Prop :=
  (x.ending.fem = false ∧ m = x.stem) ∨
    (x.ending.fem = true ∧ (x.sense,m) ∈ x.males ∧ 0 < count m)

theorem first_iff (x : Input) (p : Path) (m : Form) :
    m ∈ proposals x p ↔ First x m := by
  cases h : x.ending.fem with
  | false => simp [First,proposals,h]
  | true =>
    have ok (a : Nat × Form) :
        WordJoins.masculine WordJoins.reaffirm (witness x p a) = true ↔ x.sense = a.1 := by
      cases p <;> simp [WordJoins.exactReaffirm.iff_spec,WordJoins.Reaffirm,
        WordJoins.Equivalent,witness,Path.site,h]
    simp [First,proposals,h,ok]
    constructor
    · rintro ⟨a,w,rfl,k⟩
      exact ⟨w,k⟩
    · rintro ⟨w,k⟩
      exact ⟨_,w,rfl,k⟩

/-- The first sup is internal in both routes. In the copying route the
outer su survives this step, though its singleton s can disappear later. -/
def sup (c : RootChanges.Container) : Form :=
  if RootChanges.internalLuk ⟨.sup .first .sg,c,.luk⟩ then [] else [.p .s]

theorem internal :
    sup .pratipadika = [] ∧ sup .external = [.p .s] := by
  simp [sup,RootChanges.exactInternal.iff_spec,RootChanges.internalSpec]

def atPause (s : String) (e : End) :=
  let r := B126.endingResidue e.last e.family .su (sup .external)
  if r.isEmpty then some s else Conflict.Transfer.Trace.finish s.data

theorem pause_eq (s : String) (e : End) :
    atPause s e = some (if e.fem then s else s ++ "ḥ") := by
  have residue : B126.endingResidue e.last e.family .su (sup .external) =
      if e.fem then [] else [.p .s] := by
    cases e <;> decide
  unfold atPause
  rw [residue]
  cases e.fem
  · exact Conflict.Transfer.Trace.final_s _
  · rfl

theorem external_loss (b : Form) (e : End) :
    LexicalChanges.loss68 ⟨b,e.last,e.family,.su,false,.p .s,[],b ++ [e.last]⟩ =
      e.fem := by
  rw [Bool.eq_iff_iff,LexicalChanges.exactEnding.iff_spec]
  cases e <;> simp [LexicalChanges.EndingLoss] <;> decide

/-! The accent operation scans the joined base, after puṃvat and
internal sup loss. su contributes no vowel. The ordinary low second
track remains available in the trace for the priority comparison. -/

def tone : B183.Tone → B132.Tone
  | .udatta => .udatta
  | .anudatta => .low
  | .svarita => .svarita

def asCompound (x : Input) (b : Form) (t : Pattern) : AccentRemainders.Samasa :=
  ⟨⟨{base := code b,caseNo := 1},t⟩,.elsewhere,code x.stem,
    (Echo.pair (original x)).lower.map tone⟩

def accent (b : Form) :=
  let vs := AccentBases.seats (code b)
  (B130.place .acute (vs.length - 1) vs).map AccentBases.readTone

def High (x : Input) (m : Form) (t : Pattern) :=
  ∃ lo : Pattern, lo.length = count m + count x.front ∧
    (∀ z ∈ lo, z = .low) ∧ t = lo ++ [.udatta]

theorem high_iff (x : Input) (m : Form) (t : Pattern) :
    High x m t ↔ t = B132.acute (count m + count x.front) 0 := by
  unfold High
  constructor
  · rintro ⟨lo,h,k,rfl⟩
    rw [show lo = List.replicate (count m + count x.front) B132.Tone.low from
      List.eq_replicate_iff.mpr ⟨h,k⟩]
    rfl
  · rintro rfl
    exact ⟨B132.lows _,by simp [B132.lows],by simp [B132.lows,List.mem_replicate],rfl⟩

theorem seats_count (x : Input) (m : Form) :
    nuclei (code (m ++ x.stem)) = count m + count x.front + 1 := by
  change count (m ++ x.stem) = _
  rw [count_append,slots,Nat.add_assoc]

theorem compound_iff (x : Input) (m : Form) (t : Pattern) :
    AccentRemainders.compound (asCompound x (m ++ x.stem) t) = true ↔ High x m t := by
  rw [AccentRemainders.exactCompound.iff_spec,high_iff]
  simp [asCompound,AccentRemainders.Compound,AccentBases.BeforeSuffix,
    AccentBases.Peak,AccentBases.size,seats_count,Nat.add_sub_cancel_left,show nuclei "" = 0 from rfl]

theorem accent_eq (x : Input) (m : Form) :
    accent (m ++ x.stem) = B132.acute (count m + count x.front) 0 := by
  have n := (AccentBases.lengthSeats _).trans (seats_count x m)
  unfold accent
  dsimp only
  rw [AccentBases.acutePattern _ _ (by rw [n]; omega),n]
  simp [Nat.add_sub_cancel_left]

/-- A low second occurrence remains a valid intermediate even though
no pitch track ending in that low occurrence can be the final output. -/
theorem override {x : Input} {p : Echo.Pair} (h : copyOK x p = true)
    {m : Form} {t : Pattern} (k : High x m t) :
    Repetition.LowTrack x.tones p.lower ∧ ∀ left : Pattern, t ≠ left ++ p.lower.map tone := by
  obtain ⟨a,rfl⟩ := (copy_iff ..).mp h
  refine ⟨(Repetition.low_track ..).mp rfl,?_⟩
  intro left e
  have u := congrArg List.getLast? e
  rw [(high_iff ..).mp k] at u
  simp [B132.acute,B132.lows,Echo.pair,original,B183.nighata,a.2.2.2,
    List.map_replicate,List.replicate_succ',tone] at u

/-! ## Outputs and independent description -/

inductive Output where
  | word (text : String) (tones : Pattern)
  | base (text : String)
  deriving DecidableEq

def Printed (x : Input) (m : Form) : Path → Output → Prop
  | .doubled, .word s t =>
      s = (if x.ending.fem then roman m ++ roman x.stem
           else roman m ++ roman x.stem ++ "ḥ") ∧ High x m t
  | .jatiyar, .base s => s = roman m ++ "jātīya"
  | _, _ => False

def Allows (x : Input) (track : Path × Form) (y : Output) :=
  Eligible x ∧ First x track.2 ∧ Printed x track.2 track.1 y

def join (x : Input) (m : Form) : Option Output := do
  let b := m ++ sup .pratipadika ++ x.stem
  let t := accent b
  guard (AccentRemainders.compound (asCompound x b t))
  let s ← atPause (roman b) x.ending
  return .word s t

theorem join_eq (x : Input) (m : Form) :
    join x m = some (.word
      (if x.ending.fem then roman m ++ roman x.stem else roman m ++ roman x.stem ++ "ḥ")
      (B132.acute (count m + count x.front) 0)) := by
  have v := (compound_iff x m _).mpr ((high_iff ..).mpr (accent_eq x m))
  rw [accent_eq] at v
  simp [join,internal.1,v,guard,pause_eq,accent_eq,roman_append]

def jatiya : Form := [.p .j,.aa,.p .t,.ii,.p .y,.p .a]

def deriveKind (m : Form) : Option Output := do
  let b := m ++ sup .pratipadika
  let q : Comparisons.Description := ⟨some .sup,some .particularKind,code b⟩
  let result := code (b ++ jatiya)
  guard (Comparisons.test (Comparisons.describe .kind) ⟨q,(.jatiyar,result)⟩)
  return .base (← slpToIAST? result)

theorem kind_eq (m : Form) : deriveKind m = some (.base (roman m ++ "jātīya")) := by
  have a : Comparisons.test (Comparisons.describe .kind)
      ⟨⟨some .sup,some .particularKind,code m⟩,(.jatiyar,code (m ++ jatiya))⟩ = true := by
    rw [Comparisons.exactJatiyar.iff_spec]
    exact ⟨rfl,rfl,by rw [code_append]; rfl⟩
  have b (s : Form) : slpToIAST? (code s) = some (roman s) := by
    simp only [slpToIAST?,code,slp_roundtrip,roman]
    rfl
  simp [deriveKind,internal.1,a,guard,b,roman_append,show roman jatiya = "jātīya" from rfl]

def emit (x : Input) (m : Form) : Path → Option Output
  | .doubled => join x m
  | .jatiyar => deriveKind m

theorem emit_iff (x : Input) (m : Form) (p : Path) (y : Output) :
    emit x m p = some y ↔ Printed x m p y := by
  cases p <;> simp only [emit,join_eq,kind_eq,Option.some.injEq] <;>
    rw [eq_comm] <;> cases y <;> simp [Printed,high_iff]

theorem emit_total (x : Input) (m : Form) (p : Path) :
    ∃ y, emit x m p = some y := by
  cases p
  · exact ⟨_,join_eq x m⟩
  · exact ⟨_,kind_eq m⟩

/-- Two routes, with one finite lexicon scan per route. Each entry
produces at most one result. No branch calls back into repetition. -/
def branch (x : Input) (p : Path) :=
  if p.enabled x then
    (proposals x p).filterMap fun m => (emit x m p).map fun y => ((p,m),y)
  else []

def run (x : Input) := branch x .doubled ++ branch x .jatiyar

theorem branch_iff (x : Input) (p : Path) (t : Path × Form) (y : Output) :
    (t,y) ∈ branch x p ↔ t.1 = p ∧ Allows x t y := by
  rcases t with ⟨q,m⟩
  unfold branch
  split
  next h =>
    have e := (enabled_iff x p).mp h
    simp only [List.mem_filterMap,Option.map_eq_some',Prod.mk.injEq,first_iff,emit_iff]
    constructor
    · rintro ⟨s,k,z,w,⟨rfl,rfl⟩,rfl⟩
      exact ⟨rfl,e,k,w⟩
    · rintro ⟨rfl,_,k,w⟩
      exact ⟨m,k,y,w,⟨rfl,rfl⟩,rfl⟩
  next h => simp [Allows,mt (enabled_iff x p).mpr h]

-- connects: Panini.Whole.EchoPair | Panini.Certified.WordJoins | sound_complete | Apply puṃvat to one copy and retain both comparison routes with their actual realizations.
theorem sound_complete (x : Input) (t : Path × Form) (y : Output) :
    (t,y) ∈ run x ↔ Allows x t y := by
  rcases t with ⟨p,m⟩
  cases p <;> simp [run,branch_iff]

def Ready (x : Input) := Eligible x ∧ ∃ m, First x m

theorem progress (x : Input) :
    Ready x ↔ ∃ t y, Allows x t y := by
  constructor
  · rintro ⟨a,m,b⟩
    obtain ⟨y,e⟩ := emit_total x m .doubled
    exact ⟨(.doubled,m),y,a,b,(emit_iff ..).mp e⟩
  · rintro ⟨t,_,a,b,_⟩
    exact ⟨a,t.2,b⟩

def grammar : Pass Input (Path × Form) Output where
  accepts := Ready
  allows := Allows
  run := run
  checked := sound_complete
  progress := progress

/-- Every eligible masculine selection has both continuations, and
the word or stem on each such continuation is unique. -/
theorem both (x : Input) (m : Form) (p : Path) :
    (∃ y, ((p,m),y) ∈ run x ∧ ∀ z, ((p,m),z) ∈ run x → z = y) ↔ Eligible x ∧ First x m := by
  constructor
  · rintro ⟨y,h,_⟩
    have a := (sound_complete ..).mp h
    exact ⟨a.1,a.2.1⟩
  · rintro ⟨a,f⟩
    obtain ⟨y,e⟩ := emit_total x m p
    refine ⟨y,(sound_complete ..).mpr ⟨a,f,(emit_iff ..).mp e⟩,?_⟩
    intro z hz
    have q := (emit_iff x m p z).mpr ((sound_complete ..).mp hz).2.2
    exact Option.some.inj (q.symm.trans e)

theorem finite (x : Input) : (run x).length ≤ 2 * (x.males.length + 1) := by
  have small (p : Path) : (proposals x p).length ≤ x.males.length + 1 := by
    unfold proposals
    split
    · rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le ..) (Nat.le_succ _)
    · simp
  have b (p : Path) : (branch x p).length ≤ x.males.length + 1 := by
    unfold branch
    split
    · exact Nat.le_trans (List.length_filterMap_le ..) (small p)
    · simp
  rw [run,List.length_append]
  have h := Nat.add_le_add (b .doubled) (b .jatiyar)
  omega

/-! ## Kāśikā examples and controls

The illustrative lexical keys, numbers and input contours serve to
exercise the analysis and the contrast with plain low pitch. -/

def sharp : Input :=
  {front := [.p .p,.p .a,.p .«ṭ»],ending := .shortU,sense := 7,
   inherent := true,level := 2,standard := some (7,3),tones := [.udatta,.anudatta]}

def sharpF : Input :=
  {sharp with
   front := sharp.front ++ [.p .v],ending := .ngi,
   males := [(8,[.p .k,.p .a]),(7,sharp.stem)]}

def dark : Form := [.p .k,.aa,.p .l,.p .a,.p .k,.p .a]

def darkF : Input :=
  {front := [.p .k,.aa,.p .l,.p .i,.p .k],ending := .ap,sense := 9,
   inherent := true,level := 1,standard := some (9,4),
   tones := [.anudatta,.udatta,.anudatta],males := [(9,dark)]}

def four : Pattern := [.low,.low,.low,.udatta]

theorem contrast :
    grammar.outputs sharp = [.word "paṭupaṭuḥ" four,.base "paṭujātīya"] ∧
    grammar.outputs sharpF = [.word "paṭupaṭvī" four,.base "paṭujātīya"] := by
  decide +kernel

def blocked : WordJoins.History :=
  {proposal := witness darkF .doubled (9,dark),origin := .taddhita,
   out := roman darkF.stem}

theorem reinstated :
    WordJoins.veto WordJoins.penultimate blocked = true ∧
    WordJoins.masculine WordJoins.reaffirm blocked.proposal = true ∧
    grammar.outputs darkF =
      [.word "kālakakālikā" [.low,.low,.low,.low,.low,.udatta],.base "kālakajātīya"] := by
  decide +kernel

theorem reject :
    grammar.outputs {sharp with level := 3} = [] ∧
    grammar.outputs {sharp with inherent := false} = [] ∧
    grammar.outputs {sharp with standard := none} = [] ∧
    grammar.outputs {sharp with standard := some (8,3)} = [] ∧
    grammar.outputs {sharpF with males := [(8,sharp.stem)]} = [] ∧
    grammar.outputs {sharpF with tones := [.udatta]} = [] ∧
    .word "paṭvīpaṭvī" four ∉ grammar.outputs sharpF ∧
    .word "paṭupaṭvī" [.udatta,.low,.low,.low] ∉ grammar.outputs sharpF ∧
    .word "paṭuḥpaṭuḥ" four ∉ grammar.outputs sharp := by
  decide +kernel

end Panini.Whole.QualityCopy
