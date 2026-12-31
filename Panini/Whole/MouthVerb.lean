import Panini.Whole.NounVerbWitness
import Panini.Whole.Visibility
import Panini.Whole.Pass
import Panini.Certified.RootFormation
import Panini.Certified.RootChanges
import Panini.Certified.RootDoubling
import Panini.Certified.Pause
import Panini.Grammar.Phonemes

/-!
# Which object becomes part of the verb, and which edge survives?

Kāśikā ad 3.1.15–16 supplies romanthāyate, tapasyati, bāṣpāyate
and ūṣmāyate. The Nyāsa on 15 specifies chewing after regurgitation
and contrasts an insect rolling material. It also excludes the ordinary
middle in the practice of tapas. Bālamanoramā explains why its s escapes ru.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.15.htm

The earlier Denominative.emission_exact takes ūṣma. SK 2672 names
the underlying n-stem. This file explains when the earlier function
can be called on the shorter string, and proves agreement at that point.
https://www.premabase.com/siddhanta-kaumudi/p58/textbook/index.html
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.15.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.2.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.25.htm

Reuse the ranked-event record and case theorem of NounVerbWitness
for the object of the *expansion*, before incorporation. Its record
contains only participants, control, event, rankings and prior expressions.
Here the governing act is turning, practicing or emitting. We take the
ordinary, foremost intended, unexpressed object reading, singular am.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.49.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.2.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.32.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm

Assume simple nominal citations, the listed senses, observed jaw motion
in the relevant sense, ordinary agent laṭ third singular, marker analysis
k-ya-ṅ and regular śap. No inference of lexical sense or of a new external
object, no extra phena provision, accent, Vedic or other competing grants.
A decline returns the technical slot to syntax without declining the noun.
Empty output excludes this pair of derivations only.
-/

namespace Panini.Whole.MouthVerb

open Batch Certified Grammar Derivation
open B126 (Form Phone)
open RootFormation (Act Scene Step)

structure Input where
  event : NounVerbWitness.Worship
  target : Nat
  noun : String
  act : Act
  jaw : Bool := false

def Purpose (w : String) (a : Act) (j : Bool) :=
  ((w = "romantha" ∧ a = .turning ∧ j = true) ∨
   (w = "tapas" ∧ a = .practice)) ∨
   ((w = "bāṣpa" ∨ w = "ūṣman") ∧ a = .expel)

def Admissible (i : Input) :=
  NounVerbWitness.Goal i.event i.target ∧ Purpose i.noun i.act i.jaw

def source (i : Input) :=
  Cases.canonical (NounVerbWitness.action i.event i.target) .sg .acc

def scene (i : Input) : Scene :=
  {word := i.noun, action := i.act, jawMoves := i.jaw,
   role := if ObjectsFromEvents.test.accept (source i) then .object else .other}

theorem role_iff (i : Input) :
    (scene i).role = .object ↔ NounVerbWitness.Goal i.event i.target := by
  have h : ObjectsFromEvents.test.accept (source i) = true ↔
      NounVerbWitness.Goal i.event i.target :=
    (NounVerbWitness.verb_iff i.event i.target .sg .acc).trans (and_iff_left rfl)
  rw [← h]
  unfold scene
  cases ObjectsFromEvents.test.accept (source i) <;> simp

def offers (i : Input) (s : Step) :=
  RootFormation.run RootFormation.chew ⟨scene i,s⟩ ||
  RootFormation.run RootFormation.emit ⟨scene i,s⟩

-- connects: Panini.Whole.NounVerbWitness | Panini.Certified.RootFormation | offers_iff | An actual object of the expansion becomes the host, with the n still present and the jaw restriction tested independently.
theorem offers_iff (i : Input) (s : Step) :
    offers i s = true ↔ Admissible i ∧ RootFormation.OptionOf i.noun .kyan s := by
  simp only [offers,Bool.or_eq_true,RootFormation.exactRumination.iff_spec,
    RootFormation.exactEmission.iff_spec,RootFormation.rumination,RootFormation.emission,
    role_iff,Admissible,Purpose]
  constructor
  · rintro (⟨g,p,e⟩ | ⟨g,w,a,e⟩)
    · exact ⟨⟨g,.inl p⟩,e⟩
    · exact ⟨⟨g,.inr ⟨w,a⟩⟩,e⟩
  · rintro ⟨⟨g,p|⟨w,a⟩⟩,e⟩
    · exact .inl ⟨g,p,e⟩
    · exact .inr ⟨g,w,a,e⟩

def absorbed (w : String) (hist : List RootFormation.AttachmentKind) : Bool :=
  let c : RootFormation.Complex := ⟨w,hist⟩
  let root := RootFormation.run RootFormation.giveStatus ⟨c,.dhatu c⟩
  RootChanges.internalLuk ⟨.sup .second .sg,if root then .dhatu else .external,.luk⟩

-- connects: Panini.Certified.RootFormation | Panini.Certified.RootChanges | absorbed_iff | Membership of the whole in the root class is what puts the nominal accusative inside a dhātu.
theorem absorbed_iff (w : String) (hist : List RootFormation.AttachmentKind) :
    absorbed w hist = true ↔ RootFormation.FinalSanadi ⟨w,hist⟩ := by
  simp [absorbed,RootChanges.exactInternal.iff_spec,RootChanges.internalSpec,
    RootFormation.exactRoot.iff_spec,RootFormation.stateSpec]
  split <;> simp

inductive Tail where
  | short | nasal | sibilant
  deriving DecidableEq

/-- Split the last syllable only after the nominal key has been tested. -/
def parse (w : String) : Option (String × Tail) :=
  match w.toList.reverse with
  | 'n' :: 'a' :: xs => some (String.mk xs.reverse,.nasal)
  | 's' :: 'a' :: xs => some (String.mk xs.reverse,.sibilant)
  | 'a' :: xs => some (String.mk xs.reverse,.short)
  | _ => none

def window : Tail → Form
  | .short => [.p .a]
  | .nasal => [.p .a,.p .n]
  | .sibilant => [.p .a,.p .s]

def affix : B126.Affix := ⟨.other,[.k,.«ṅ»],[.p .y,.p .a]⟩

def title (t : Tail) :=
  Bases.classify Bases.kya
    ⟨(window t).map Phone.radical,
     some {family := .kyang,onset := .y,markers := affix.markers},.pada⟩

theorem title_iff (t : Tail) : title t = true ↔ t = .nasal := by
  simp only [title,Bases.exactKya.iff_spec,Bases.kyaSpec,Option.some.injEq,
    exists_eq_left',or_true,true_or,true_and,reduceCtorEq,false_and,or_false,
    ← List.getLast?_eq_some_iff]
  cases t <;> decide

def locus (t : Tail) : WordEndings.Nominal :=
  {front := (window t).dropLast, last := (window t).getLast?.getD (.p .a),
   pada := title t, out := (window t).dropLast}

-- connects: Panini.Certified.Bases | Panini.Certified.WordEndings | deletion | The kya boundary of the nominal before the suffix supplies the required pada for n loss.
theorem deletion (t : Tail) : WordEndings.dropN (locus t) = true ↔ t = .nasal := by
  simp only [WordEndings.exactDropN.iff_spec,WordEndings.DropNSpec,WordEndings.FinalN,
    locus,title_iff]
  cases t <;> decide

def ru (b : String) (t : Tail) :=
  let before := (b ++ "a").toList
  t == .sibilant && Pause.ruRun ⟨before,'s',title t,(before,.ru)⟩

theorem retains_s (b : String) (t : Tail) : ru b t = false := by
  rw [← Bool.not_eq_true]
  cases t <;> simp [ru,Pause.exactRu.iff_spec,Pause.Ru,title_iff]

def lengthClient : Visibility.Client :=
  {observer := ⟨Catalog.ordinal ⟨7,4,25⟩,by decide⟩,acts := [.other]}

def seen (t : Tail) (c : Visibility.Client) :=
  if WordEndings.dropN (locus t) then
    let edit := Visibility.loss ((locus t).out.map Phone.radical)
    (Visibility.read edit c).2.map Phone.p
  else window t

def exposed : Tail → Form
  | .sibilant => [.p .a,.p .s]
  | _ => [.p .a]

-- connects: Panini.Whole.Visibility | Panini.Certified.WordEndings | length_window | The y-triggered operation reads the surviving vowel even though it precedes the rule of n loss in the text.
theorem length_window (t : Tail) : seen t lengthClient = exposed t := by
  have h (xs : List Sound) :
      Visibility.read (Visibility.loss xs) lengthClient = (.new,xs) := by
    apply Visibility.after
    simp [Visibility.Hidden,Visibility.loss,Visibility.Consults,lengthClient]
  simp only [seen,deletion,h]
  cases t <;> rfl

def longer (f : Form) :=
  let y := f.dropLast ++ [.aa]
  if RootDoubling.yLength ⟨f,affix,false,"kyaṅ",y⟩ then y else f

def expected : Tail → Form
  | .sibilant => [.p .a,.p .s]
  | _ => [.aa]

theorem vowel : longer [.p .a] = [.aa] := by
  unfold longer
  apply if_pos
  apply (RootDoubling.exactY.iff_spec _).mpr
  exact ⟨⟨[.p .a],rfl⟩,by decide,rfl,.inl (by decide),[],.p .a,.aa,rfl,
    .inr (.inl ⟨rfl,rfl⟩),rfl⟩

-- connects: Panini.Whole.Visibility | Panini.Certified.RootDoubling | lengthened | Length applies to the exposed a of the n stem and the original a of the open stem. The remaining s prevents it.
theorem lengthened (t : Tail) : longer (seen t lengthClient) = expected t := by
  rw [length_window]
  cases t
  · exact vowel
  · exact vowel
  · rfl

/-- In contrast the earlier designation observer still has the n.
Using that view for the length test would fail to lengthen. -/
def nameClient : Visibility.Client :=
  {observer := ⟨Catalog.ordinal ⟨1,4,15⟩,by decide⟩,acts := [.designation]}

theorem different_views :
    seen .nasal nameClient = [.p .a,.p .n] ∧
    longer (seen .nasal nameClient) = [.p .a,.p .n] ∧
    longer (seen .nasal lengthClient) = [.aa] := by
  have old (xs : List Sound) :
      Visibility.read (Visibility.loss xs) nameClient = (.old,xs ++ [.n]) := by
    apply Visibility.before
    simp [Visibility.Hidden,Visibility.loss,Visibility.Consults,nameClient]
    decide
  refine ⟨?_,?_,lengthened .nasal⟩ <;> simp only [seen,deletion,if_true,old] <;> rfl

def spell (xs : Form) := Integration.Nasal.spell (xs.map Phonemes.from126)

def meaning (a : Act) (j : Bool) : B032.Action :=
  match a with
  | .turning => .turn j
  | .practice => .practice
  | .expel => .emit
  | _ => .other

inductive Trace where
  | free (noun ending : String)
  | built (noun visible graded ending : String)
  deriving DecidableEq

abbrev Results := List (Trace × Option String)

/-- Join the overt ya and the thematic vowel internally. The earlier
lexical voice procedure retains the action until after the base change. -/
def inflect (w b : String) (t : Tail) (a : Act) (j : Bool) : Results :=
  if ru b t then [] else
  let f := seen t lengthClient
  let base := b ++ spell f
  let long := b ++ spell (longer f)
  (VowelJunction.primary .internal .a .a).flatMap fun v =>
    (Denominative.endings (meaning a j) .kyan Denominative.third).map fun d =>
      (.built w base long d,some (v.surface (long ++ "y") d))

theorem inflect_eq (w b : String) (t : Tail) (a : Act) (j : Bool) :
    inflect w b t a j =
      (VowelJunction.primary .internal .a .a).flatMap fun v =>
        (Denominative.endings (meaning a j) .kyan Denominative.third).map fun d =>
          let long := b ++ spell (expected t)
          (Trace.built w (b ++ spell (exposed t)) long d,some (v.surface (long ++ "y") d)) := by
  simp only [inflect,retains_s,Bool.false_eq_true,if_false]
  rw [lengthened,length_window]

def realize (i : Input) : Step → Results
  | .analytic => [(.free i.noun (source i).affix,none)]
  | .add w .kyan =>
    if absorbed w [.localAffix .kyan] then
      (parse w).toList.flatMap fun p => inflect w p.1 p.2 i.act i.jaw
    else []
  | .add _ _ => []

def run (i : Input) : Results :=
  ([Step.analytic,.add i.noun .kyan].filter (offers i)).flatMap (realize i)

/- The target relation uses independent IAST operations on lexical
strings. It does not consult a candidate generator or rule tester. -/
def host (w : String) := if w = "ūṣman" then "ūṣma" else w
def graded (w : String) := if w = "tapas" then w else B032.loseLast (host w) ++ "ā"
def ending (a : Act) := if a = .practice then "ti" else "te"
def word (i : Input) := graded i.noun ++ "ya" ++ ending i.act
def record (i : Input) := Trace.built i.noun (host i.noun) (graded i.noun) (ending i.act)

def DerivationOf (i : Input) (t : Trace) (o : Option String) :=
  Admissible i ∧ ((t = .free i.noun "am" ∧ o = none) ∨
    (t = record i ∧ o = some (word i)))

-- connects: Panini.Certified.RootChanges | Panini.Derivation.Denominative | synthetic | The classified complex loses its inner ending, the visible base feeds the actual vowel junction, and the practice exception controls the ending.
theorem synthetic (i : Input) (h : Purpose i.noun i.act i.jaw) :
    realize i (.add i.noun .kyan) = [(record i,some (word i))] := by
  have loss (w : String) : absorbed w [.localAffix .kyan] = true :=
    (absorbed_iff w _).mpr ⟨[],.kyan,rfl⟩
  rcases i with ⟨ev,id,w,a,j⟩
  change Purpose w a j at h
  rcases h with (⟨rfl,rfl,rfl⟩|⟨rfl,rfl⟩)|⟨(rfl|rfl),rfl⟩
  all_goals
    simp only [realize,loss,if_true,inflect_eq]
    rfl

theorem both (i : Input) (h : Admissible i) :
    run i = [(.free i.noun "am",none),(record i,some (word i))] := by
  have free := (offers_iff i .analytic).mpr ⟨h,.inr rfl⟩
  have built := (offers_iff i (.add i.noun .kyan)).mpr ⟨h,.inl rfl⟩
  simp only [run,List.filter_cons,free,built,if_true,List.filter_nil,List.flatMap_cons,
    List.flatMap_nil,synthetic i h.2]
  rfl

theorem blocked (i : Input) (h : ¬ Admissible i) : run i = [] := by
  simp [run,List.filter_cons,offers_iff,h]

-- connects: Panini.Certified.RootFormation | Panini.Whole.Visibility | trace_iff | Both the free accusative and the synthetic history are recovered from event evidence. The latter records the visible base before lengthening.
theorem trace_iff (i : Input) (t : Trace) (o : Option String) :
    (t,o) ∈ run i ↔ DerivationOf i t o := by
  by_cases h : Admissible i
  · simp [both i h,DerivationOf,h]
  · simp [blocked i h,DerivationOf,h]

def grammar : Pass Input Trace (Option String) where
  accepts := Admissible
  allows := DerivationOf
  run := run
  checked := trace_iff
  progress i := ⟨fun h => ⟨record i,some (word i),h,.inr ⟨rfl,rfl⟩⟩,
    fun ⟨_,_,h,_⟩ => h⟩

-- connects: Panini.Whole.NounVerbWitness | Panini.Certified.RootDoubling | sound_complete | The ranked internal object, sense and jaw observation determine exactly the available finite word after the nominal edge has been processed.
theorem sound_complete (i : Input) (w : String) :
    some w ∈ grammar.outputs i ↔ Admissible i ∧ w = word i := by
  rw [grammar.realizes]
  simp [grammar,DerivationOf,and_assoc,exists_and_left,exists_and_right]

theorem progress (i : Input) : grammar.run i ≠ [] ↔ Admissible i :=
  (grammar.productive i).symm

/-- Two proposals and fixed acyclic processing. The other traversals
are structural on the input lists of participants, prior marks and letters. -/
theorem bound (i : Input) : (grammar.run i).length ≤ 2 := by
  change (run i).length ≤ 2
  by_cases h : Admissible i
  · rw [both i h]; exact Nat.le_refl _
  · rw [blocked i h]; exact Nat.zero_le _

-- connects: Panini.Certified.RootFormation | Panini.Derivation.Denominative | agreement | Only after interpreting the object and reducing the n stem do the older lexical tables agree with the full set of options.
theorem agreement (i : Input) (h : Admissible i) :
    grammar.outputs i =
      Denominative.lexical (host i.noun) .object (meaning i.act i.jaw) := by
  change (run i).map Prod.snd = _
  rw [both i h]
  rcases i with ⟨e,t,w,a,j⟩
  have p : Purpose w a j := h.2
  rcases p with (⟨rfl,rfl,rfl⟩|⟨rfl,rfl⟩)|⟨(rfl|rfl),rfl⟩
  · rw [show meaning .turning true = .turn true from rfl,
      (Denominative.two_objects _ _ true).1]
    rfl
  · rw [show meaning .practice j = .practice from rfl,
      (Denominative.two_objects _ _ j).2]
    rfl
  · rw [show meaning .expel j = .emit from rfl,Denominative.emission_exact]
    rfl
  · rw [show meaning .expel j = .emit from rfl,Denominative.emission_exact]
    rfl

def incident : NounVerbWitness.Worship :=
  {scene := {participants := [1,2,3],controls := [(1,2),(1,3)]},
   actor := 1,event := 7,rank := fun _ y => if y = 2 then 2 else 1}

def exampleOf (w : String) (a : Act) (jaw : Bool := false) : Input :=
  {event := incident,target := 2,noun := w,act := a,jaw := jaw}

theorem attestations :
    grammar.outputs (exampleOf "romantha" .turning true) = [none,some "romanthāyate"] ∧
    grammar.outputs (exampleOf "tapas" .practice) = [none,some "tapasyati"] ∧
    grammar.outputs (exampleOf "bāṣpa" .expel) = [none,some "bāṣpāyate"] ∧
    grammar.outputs (exampleOf "ūṣman" .expel) = [none,some "ūṣmāyate"] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs (exampleOf "romantha" .turning false) = [] ∧
    grammar.outputs (exampleOf "tapas" .turning true) = [] ∧
    grammar.outputs (exampleOf "ūṣma" .expel) = [] ∧
    grammar.outputs (exampleOf "ūṣman" .make) = [] ∧
    grammar.outputs {exampleOf "ūṣman" .expel with target := 3} = [] ∧
    some "tapasyate" ∉ grammar.outputs (exampleOf "tapas" .practice) ∧
    some "ūṣmanyate" ∉ grammar.outputs (exampleOf "ūṣman" .expel) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · rw [attestations.2.1]; decide
  · rw [attestations.2.2.2]; decide

end Panini.Whole.MouthVerb
