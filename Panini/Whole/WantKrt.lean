import Panini.Whole.StackForced
import Panini.Whole.HabitKrt
import Panini.Whole.StriyaGround
import Panini.Whole.AgeStem
import Panini.Derivation.AgentNoun
import Panini.Certified.ClusterChanges

/-!
# Which apa can produce an agent in -iṇī?

Disposition.vi_apa starts with named preverbs and tests masculine
nominatives. HabitKrt handles other roots. Here one adjacent lexical
token, its relation to the event, and its particle sense compete for
a preverb position. In particular apa of exclusion loses that position
even with a matching action link. The kṛt must still fit the root.
The surviving n feeds the ordinary feminine rule before the same
segment is tested for ṇatva. Deleted ṇ of ghinuṇ feeds grade only.

We use las in play, laṣ in desire and katth in praise. Inputs give an
ordinary female referent, a resolved lexical sense, the dependencies of
this predication, its time spans and the predicated readings. The
test concerns a single preceding token, no additional preverbs. The
comparison is restricted to these ghinuṇ prescriptions and the ordinary
n-final ṅīp branch, with no special feminine or lexical nasal exception.
Only the last radical phone can trigger across i here. No ranking
against other kṛts, nominal inflection, pitch or parsing of running text.

Kāśikā 1.4.54, 58–60 and 83, 88 on the linked particle and exclusion,
with 93 explicitly discussing loss of the two verbal designations
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
Kāśikā 3.2.134, 141, 143–144 on the readings, phonetic u, ṇ and the
two preverbs. Attested masculine examples include vilāsī, vikatthī,
vilāṣī and apalāṣī. The feminine stems below are predictions.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.144.htm
Kāśikā on penultimate a, the kṛdanta as a nominal base, ṅīp after n
and the same-word sibilant ṣ trigger across a vowel
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/02/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.5.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
-/

namespace Panini.Whole.WantKrt

open Batch Certified Derivation

inductive Sense where
  | play | desire | praise
  deriving DecidableEq

def Sense.key : Sense → String
  | .play => "las"
  | .desire => "laṣ"
  | .praise => "katth"

structure Input where
  root : Sense
  node : Nat
  token : Stack.Token
  time : Tense.Calendar
  event : B015.Scene
  person : Nat
  readings : List Habitual.Reading

def action (x : Input) : Certified.Particles.Action :=
  ⟨x.node,.other x.root.key,false⟩

def Context (x : Input) :=
  Tense.Present x.time ∧ Relations.Principal x.event x.person ∧
  (.disposition ∈ x.readings ∨ .custom ∈ x.readings ∨ .excellence ∈ x.readings)

def Governs (x : Input) (p : String) :=
  Stack.Prefix (action x) true x.token ∧ x.token.word = p

def Domain (x : Input) :=
  Context x ∧ (Governs x "vi" ∨ (Governs x "apa" ∧ x.root = .desire))

def preceding (x : Input) : List Habitual.Prior :=
  if Stack.bit (action x) true x.token then [.upa x.token.word] else []

def agent (x : Input) := Relations.agentRun ⟨x.event,x.person,[.kartr]⟩

def request (x : Input) : Habitual.Query :=
  let q : Habitual.Query :=
    {stem := .root x.root.key, front := preceding x, present := Tense.going x.time,
     role := if agent x then .agent else .other, readings := x.readings, result := .give []}
  {q with result := .give (Habitual.attach q (HabitKrt.name .ghin))}

theorem governing (x : Input) (p : String) :
    Habitual.WithPreverb (request x) p ↔ Governs x p := by
  have h : (action x).root ≠ .krn := by simp [action]
  simp [Habitual.WithPreverb,request,preceding,Governs,← Stack.bit_iff _ _ _ h]
  split <;> simp_all

theorem qualified (x : Input) :
    Habitual.Licensed (request x) "ghinuṇ" ↔ Context x := by
  have takes : Habitual.Takes (request x) "ghinuṇ" :=
    (Habitual.takes_iff ..).mp rfl
  have a : agent x = true ↔ Relations.Principal x.event x.person := by
    simp [agent,Relations.exactAgent.iff_spec,Relations.agentSpec]
  rw [Habitual.Licensed,and_iff_left takes]
  cases e : agent x <;>
    simp [Habitual.Relevant,Habitual.Typical,request,Context,Tense.going_iff,← a,e]

def permit (x : Input) :=
  Habitual.governed (request x) ["vi"] Habitual.viSet ||
  Habitual.governed (request x) ["apa","vi"] [.root "laṣ"]

-- connects: Panini.Whole.StackForced | Panini.Certified.Habitual | permit_iff | Only a preverb surviving the competing particle designation supplies vi or apa to the actual ghinuṇ test.
theorem permit_iff (x : Input) : permit x = true ↔ Domain x := by
  have v : ((request x).stem = .root "kaṣ" ∨ (request x).stem = .root "las" ∨
      (request x).stem = .root "katth" ∨ (request x).stem = .root "srambh") ↔
      x.root ≠ .desire := by
    simp only [request]
    cases x.root <;> decide
  have a : (request x).stem = .root "laṣ" ↔ x.root = .desire := by
    simp only [request]
    cases x.root <;> decide
  rw [permit,Bool.or_eq_true,Habitual.exactVi.iff_spec,Habitual.exactDesire.iff_spec,
    governing,governing,v,a,qualified,Domain]
  constructor
  · rintro (⟨p,_,c⟩|⟨p,d,c⟩)
    · exact ⟨c,.inl p⟩
    · exact ⟨c,p.elim (fun u => .inr ⟨u,d⟩) Or.inl⟩
  · rintro ⟨c,p|⟨p,d⟩⟩
    · by_cases d : x.root = .desire
      · exact .inr ⟨.inr p,d,c⟩
      · exact .inl ⟨p,d,c⟩
    · exact .inr ⟨.inl p,d,c⟩

/-! Grade uses SLP1 and the parsed citation of HabitKrt. Convert each
segment to a phone before taking the last one. Thus th is one phone,
whereas the full coda of katth has two. -/

def onset : Sense → Char
  | .praise => 'k'
  | _ => 'l'

def coda : Sense → List Char
  | .play => ['s']
  | .desire => ['z']
  | .praise => ['t','T']

def trial (k : Sense) : VerbAlternation.Site :=
  {left := [onset k], trial := 'a', right := coda k,
   a := {cls := .ardha, text := HabitKrt.body .ghin,
         marks := (HabitKrt.marks .ghin).filterMap fun c => if c == 'R' then some .nn else none},
   out := onset k :: 'A' :: coda k}

def lengthen (k : Sense) := VerbAlternation.penultRun (trial k)

-- connects: Panini.Whole.HabitKrt | Panini.Certified.VerbAlternation | grade_iff | The recovered ṇ licenses long ā only if one radical consonant follows the vowel.
theorem grade_iff (k : Sense) : lengthen k = true ↔ k ≠ .praise := by
  rw [lengthen,VerbAlternation.exactPenult.iff_spec]
  cases k <;>
    simp [VerbAlternation.Penult,VerbAlternation.Marked,trial,(HabitKrt.parsed _).2.2,coda]

def phones (cs : List Char) : B126.Form :=
  ((Grammar.Phonemes.readSLP? (String.mk cs)).getD []).map Grammar.Phonemes.to126

structure Material where
  pre : String
  radical : B126.Form
  suffix : B126.Form
  deriving DecidableEq

def assemble (p : String) (k : Sense) (g : Bool) : Material :=
  let t := trial k
  let raw := if g then t.out else t.left ++ [t.trial] ++ t.right
  ⟨p,phones raw,phones t.a.text⟩

/-- A phonemic description independent of the SLP1 grade operation. -/
def radical (k : Sense) (g : Bool) : B126.Form :=
  let v := if g then B126.Phone.aa else .p .a
  match k with
  | .play => [.p .l,v,.p .s]
  | .desire => [.p .l,v,.p .«ṣ»]
  | .praise => [.p .k,v,.p .t,.p .th]

def intermediate (p : String) (k : Sense) (g : Bool) : Material :=
  ⟨p,radical k g,[.p .i,.p .n]⟩

theorem segments (p : String) (k : Sense) (g : Bool) :
    assemble p k g = intermediate p k g := by
  have residue : HabitKrt.body .ghin = ['i','n'] := (HabitKrt.parsed .ghin).2.1
  unfold assemble trial
  rw [residue]
  cases k <;> cases g <;> rfl

def Grade (k : Sense) (g : Bool) := g = true ↔ k ≠ .praise

theorem grade_result (k : Sense) (g : Bool) : g = lengthen k ↔ Grade k g := by
  rw [Grade,← grade_iff,Bool.eq_iff_iff]

def build : Pass Input Bool Material where
  accepts := Domain
  allows x g m := Domain x ∧ Grade x.root g ∧ m = intermediate x.token.word x.root g
  run x := if permit x then
    [(lengthen x.root,assemble x.token.word x.root (lengthen x.root))] else []
  checked := by
    intro x g m
    rw [List.mem_ite_nil_right,List.mem_singleton,Prod.mk.injEq,permit_iff,segments,
      ← grade_result]
    constructor
    · rintro ⟨d,rfl,h⟩
      exact ⟨d,rfl,h⟩
    · rintro ⟨d,rfl,h⟩
      exact ⟨d,rfl,h⟩
  progress := by
    intro x
    exact ⟨fun h => ⟨_,_,h,grade_iff x.root,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

/-! The next stage sees only the segments and prefix. The retained
n is tested as dental at the feminine boundary. Its new position
before ī permits inspection of the internal span ending in that n. -/

def base (m : Material) : Feminines.Stem :=
  let text := m.pre ++ AgentNoun.spell (m.radical ++ m.suffix)
  {word := text, citation := text, suffixName := HabitKrt.name .ghin}

def Ready (m : Material) :=
  Striya.Grounded (base m) .ending ∧ m.suffix = [.p .i,.p .n]

def attach (m : Material) :=
  Striya.introduce (base m) .ending && m.suffix == [.p .i,.p .n]

theorem attach_iff (m : Material) : attach m = true ↔ Ready m := by
  rw [attach,Bool.and_eq_true,Striya.introduction,beq_iff_eq,Ready]

theorem available (p : String) (k : Sense) (g : Bool) :
    Ready (intermediate p k g) := by
  refine ⟨⟨⟨rfl,rfl⟩,Or.inr ⟨p.toList ++
    (AgentNoun.spell (radical k g ++ [.p .i])).toList,?_⟩⟩,rfl⟩
  simp only [base,intermediate,String.toList,String.data_append,List.append_assoc]
  cases k <;> cases g <;> rfl

def window (m : Material) : Option ClusterChanges.Local := do
  let src ← m.radical.getLast?
  let target ← m.suffix.getLast?
  let gap := m.suffix.dropLast.map ClusterChanges.Letter.plain
  let span := ClusterChanges.propose (.plain src) gap
  return ⟨{span with target := .plain target},0,0⟩

def turns (m : Material) := (window m).any ClusterChanges.separated

def Across (m : Material) :=
  ∃ q, window m = some q ∧ ClusterChanges.SeparatedSpec q

theorem turns_iff (m : Material) : turns m = true ↔ Across m := by
  simp only [turns,Stack.any_iff,ClusterChanges.exactSeparated.iff_spec,Across]

theorem source (p : String) (k : Sense) (g : Bool) :
    Across (intermediate p k g) ↔ k = .desire := by
  rw [← turns_iff]
  change turns (intermediate "" k g) = true ↔ _
  cases k <;> cases g <;> decide

def nasal (b : Bool) : B126.Phone := if b then .p .«ṇ» else .p .n

def spell (m : Material) (b : Bool) :=
  let edge := m.suffix.dropLast ++ [nasal b]
  m.pre ++ AgentNoun.spell (m.radical ++ edge) ++
    String.join ((AgeStem.audible .ngip).map AgeStem.spell)

def Written (m : Material) (b : Bool) (w : String) :=
  w = m.pre ++ AgentNoun.spell (m.radical ++ m.suffix.dropLast ++ [nasal b]) ++ "ī"

theorem spell_iff (m : Material) (b : Bool) (w : String) :
    w = spell m b ↔ Written m b w := by
  simp only [spell,Written,List.append_assoc]
  rfl

def feminize : Pass Material Bool String where
  accepts := Ready
  allows m b w := Ready m ∧ (b = true ↔ Across m) ∧ Written m b w
  run m := if attach m then [(turns m,spell m (turns m))] else []
  checked := by
    intro m b w
    have h : b = turns m ↔ (b = true ↔ Across m) := by
      rw [← turns_iff,Bool.eq_iff_iff]
    rw [List.mem_ite_nil_right,List.mem_singleton,Prod.mk.injEq,attach_iff,← h]
    constructor
    · rintro ⟨d,rfl,e⟩
      exact ⟨d,rfl,(spell_iff ..).mp e⟩
    · rintro ⟨d,rfl,e⟩
      exact ⟨d,rfl,(spell_iff ..).mpr e⟩
  progress := by
    intro m
    exact ⟨fun h => ⟨_,_,h,turns_iff m,(spell_iff ..).mp rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

theorem safe : build.Feeds feminize := by
  rintro x g m ⟨_,_,e⟩
  rw [e]
  exact available ..

def grammar := build.chain feminize safe

/-- This end-to-end criterion uses no generated list, designation bit,
marker parser, grade probe, feminine test or nasal scanner. -/
def Derives (x : Input) (g n : Bool) (w : String) :=
  Domain x ∧ Grade x.root g ∧ (n = true ↔ x.root = .desire) ∧
  w = x.token.word ++ AgentNoun.spell (radical x.root g) ++ (if n then "iṇī" else "inī")

theorem output_shape (p : String) (k : Sense) (g n : Bool) (w : String) :
    Written (intermediate p k g) n w ↔
    w = p ++ AgentNoun.spell (radical k g) ++ (if n then "iṇī" else "inī") := by
  unfold Written
  apply iff_of_eq
  apply congrArg (w = ·)
  simp only [intermediate,String.append_assoc]
  cases k <;> cases g <;> cases n <;> rfl

-- connects: Panini.Whole.StriyaGround | Panini.Certified.ClusterChanges | history_iff | The generated dental n licenses ṅīp before that same nasal changes across i in the laṣ history alone.
theorem history_iff (x : Input) (g n : Bool) (m : Material) (w : String) :
    ((g,m,n),w) ∈ grammar.run x ↔
      m = intermediate x.token.word x.root g ∧ Derives x g n w := by
  rw [grammar.checked]
  change ((Domain x ∧ Grade x.root g ∧ m = intermediate x.token.word x.root g) ∧ Ready m ∧
    (n = true ↔ Across m) ∧ Written m n w) ↔ _
  constructor
  · rintro ⟨⟨d,l,rfl⟩,_,b,f⟩
    exact ⟨rfl,d,l,b.trans (source ..),(output_shape ..).mp f⟩
  · rintro ⟨rfl,d,l,b,f⟩
    exact ⟨⟨d,l,rfl⟩,available ..,b.trans (source ..).symm,(output_shape ..).mpr f⟩

-- connects: Panini.Certified.Habitual | Panini.Certified.ClusterChanges | sound_complete | Preverb competition and lexical government reach the feminine stem with both the vowel grade and effective nasal determined.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ g n, Derives x g n w := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨⟨g,m,n⟩,h⟩
    exact ⟨g,n,((history_iff ..).mp ((grammar.checked ..).mpr h)).2⟩
  · rintro ⟨g,n,h⟩
    exact ⟨(g,_,n),(grammar.checked ..).mp ((history_iff ..).mpr ⟨rfl,h⟩)⟩

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem continues {x : Input} {g : Bool} {m : Material} (h : (g,m) ∈ build.run x) :
    ∃ n w, ((g,m,n),w) ∈ grammar.run x :=
  build.continues feminize safe h

/-- Two acyclic passes, at most one continuation each. The other scans
are structural over the supplied readings, event and time lists. -/
theorem bounded (x : Input) : (grammar.outputs x).length ≤ 1 := by
  rw [grammar,Pass.outputs_chain]
  simp only [Pass.outputs,build,feminize]
  split
  · simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    dsimp only [Pass.outputs]
    split <;> simp
  · exact Nat.zero_le _

/-- The exclusion reading defeats a real earlier linked prādi grant.
There is no need to break the link to prevent the undesired stem. -/
theorem priority (x : Input) (p : x.token.word = "apa")
    (s : x.token.sense = .exclusion) (r : x.token.reference = .nonSubstantial)
    (l : x.node ∈ x.token.related) :
    Stack.marked (action x) x.token = true ∧ grammar.run x = [] := by
  have m : Stack.Member x.token := ⟨by rw [p]; decide,r⟩
  have veto : Stack.KP (action x) true x.token :=
    ⟨r,.apa,p,by simp [Stack.context,s,B017.candidates]⟩
  refine ⟨(Stack.marked_iff ..).mpr ⟨m,l⟩,?_⟩
  apply Classical.byContradiction
  intro h
  obtain ⟨_,e⟩ := (progress x).mp h
  exact (e.elim (fun t => t.1.2) (fun t => t.1.1.2)) veto

/-- With a surviving apa both the long grade and retroflex nasal are
forced. Neither the root nor either sound decision is a premise. -/
theorem readback {x : Input} {w : String} (p : x.token.word = "apa")
    (h : w ∈ grammar.outputs x) :
    x.root = .desire ∧ w = "apalāṣiṇī" := by
  obtain ⟨g,n,⟨_,v⟩,j,b,f⟩ := (sound_complete x w).mp h
  have d : x.root = .desire :=
    (v.resolve_left fun e => (by decide : "apa" ≠ "vi") (p.symm.trans e.2)).2
  have a := j.mpr (by rw [d]; decide)
  exact ⟨d,by rw [f,p,d,a,b.mpr d]; rfl⟩

private def want : Input :=
  {root := .desire, node := 8, token := {word := "apa",related := [3,8]},
   time := ⟨10,7,3,⟨6,none⟩,[]⟩,event := {participants := [1,2],controls := [(1,2)]},
   person := 1, readings := [.custom]}

private def vi (k : Sense) : Input :=
  {want with root := k,token := {want.token with word := "vi"}}

theorem predictions :
    grammar.outputs want = ["apalāṣiṇī"] ∧
    grammar.outputs (vi .desire) = ["vilāṣiṇī"] ∧
    grammar.outputs (vi .play) = ["vilāsinī"] ∧
    grammar.outputs (vi .praise) = ["vikatthinī"] := by
  decide

theorem controls :
    grammar.outputs {want with root := .play} = [] ∧
    grammar.outputs {want with token := {want.token with related := [3]}} = [] ∧
    grammar.outputs {want with token := {want.token with sense := .exclusion}} = [] ∧
    grammar.outputs {want with person := 2} = [] ∧
    grammar.outputs {want with readings := [.ability]} = [] ∧
    grammar.outputs {want with time := {want.time with more := [⟨6,some 2⟩]}} = [] ∧
    "apalāṣinī" ∉ grammar.outputs want ∧ "vilāsiṇī" ∉ grammar.outputs (vi .play) ∧
    "vikātthinī" ∉ grammar.outputs (vi .praise) := by
  decide

end Panini.Whole.WantKrt
