import Panini.Whole.Pass
import Panini.Certified.FeminineDerivations
import Panini.Certified.SpecialRelations
import Panini.Certified.SemanticSuffixes
import Panini.Certified.RootGrades
import Panini.Certified.VrddhiBases
import Panini.Certified.StemEndings

/-!
# A dependent occurrence, its taddhita and the visible ending

4.4.42–74 form the remainder of the ṭhak domain in this ticket. The
input is an analysed paraphrase on the derivational branch of 4.1.82.
We check the occurrence and semantic group, carry the winning marked
suffix into 7.3.50–51 and preserve the rule and the occurrence even
when two paths sound alike. For habitual karman we also compute the
exceptional complete pre-inflectional stem by 6.4.172.

Use the lexical senses, alternative readings and exclusions specified
in SemanticSuffixes, in particular the ritual reading of hotṛ and
the two-base reading of 4.4.67. Habit here uses named lexemes only.
A compound supplied as separate members has an IAST terminal member
and the indicated prior member. For recitation lapses the prior member
is an SLP1 sound list. The lexical key with + records segmentation,
before junction. The paired case is significant only for meanings
with two case requirements. Genuine is/us affix history is supplied
by the analysis. It is checked for compatible sounds, never guessed
from spelling. Other lexical and semantic annotations are assumed
truthful. A negative result is relative to this meaning and section.

The output ending is isolated SLP1 after marker separation, before
changes to the host or junction. The technical markers remain in
the trace. Apart from kārma there is no full stem claim. The optional
free paraphrase, the yat section beginning at 4.4.75, supplements,
accent, feminine derivation and case inflection are outside this run.

Kāśikā on the senses and the two accents in the axe example
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
Kāśikā and Nyāsa on the predeletion conditioning of ṭh, the distinction
of the two genuine uṇādi endings and the habitual karman exception
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.51.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.172.htm
-/

namespace Panini.Whole.DutyName

open Panini.Batch
open Panini.Certified
open SemanticSuffixes

open FeminineDerivations.Domain

inductive Meaning where
  | path (going : Bool) (how : Motion)
  | join (what : Denotation) (arrives admitted : Bool)
  | seeing (sees : Bool) (who : B090.Referent)
  | due (ritual custom : Bool)
  | lease (custom payment : Bool)
  | occupation (role : Employment) (scent : Bool)
  | opinion (content : Opinion)
  | habit (how : Conduct)
  | lapse (prior : Option (List Char)) (occurred studying wrong : Bool)
  | food (kind : FoodKind) (benefit : Benefit)
  | grant (prior : Option String) (given : Bool) (mode : Provision)
  | post (prior : Option String) (station : Station)
  | study (studies : Bool) (locus : Circumstance) (places times : List String)
  | practice (prior : Option String) (sense : Vyavahara)
  | dwelling (resides required : Bool)
  deriving DecidableEq

inductive History where
  | ordinary | isAffix | usAffix
  deriving DecidableEq

structure Request where
  word : String
  meaning : Meaning
  src : B084.Case := .nom
  related : B084.Case := .gen
  history : History := .ordinary
  id : Nat := 1
  basis : Feminines.Basis := .stem
  group : Nat := 1
  rest : List FeminineDerivations.Domain.Slot := [⟨2,"asya",.stem,1⟩]

def prior : Meaning → Option String
  | .lapse p .. => p.map String.mk
  | .grant p .. | .post p .. | .practice p .. => p
  | _ => none

def parsed (x : Request) : B091.Base :=
  match prior x.meaning with
  | none => .simple x.word
  | some p => .compound p x.word

def key (x : Request) : String :=
  match parsed x with
  | .simple w => w
  | .compound p w => p ++ "+" ++ w

def frame (x : Request) (n : Nat) : FeminineDerivations.Domain.Construction :=
  ⟨44000 + n, ⟨x.id,key x,x.basis,x.group⟩, x.rest⟩

def support : B084.Case → B090.Support
  | .nom => .nom | .acc => .acc | .gen => .gen | _ => .other

/-- Normalize the two local alphabets while retaining marked identities.
Only overt outcomes from the ṭhak domain are projected. -/
inductive Mark where
  | thak | special (a : B090.Alternative) | na | thac | tithan | shthal
  deriving DecidableEq, Repr

def early : B090.Affix → Option Mark
  | .«ṭhak» => some .thak
  | .special a => some (.special a)

def late : B091.Outcome → Option Mark
  | .overt .«ṭhak» => some .thak
  | .overt .«ṭhan» => some (.special .«ṭhan»)
  | .overt .«aṇ» => some (.special .«aṇ»)
  | .overt .«ṇa» => some .na
  | .overt .«ṭhac» => some .thac
  | .overt .«ṭiṭhan» => some .tithan
  | .overt .«ṣṭhal» => some .shthal
  | _ => none

/-- Each node carries the separate linguistic reading of its inputs.
In particular joining nodes disjoins evidence without making the
availability of a general suffix independent of its exclusions. -/
structure Menu where
  rows : List (Nat × Mark)
  evidence : Nat → Mark → Prop
  checked : ∀ n a, (n,a) ∈ rows ↔ evidence n a
  range : ∀ n a, evidence n a → 42 ≤ n ∧ n ≤ 74

def leaf {X Y : Type} [DecidableEq Y] {ref : String}
    {run : X → List Y} {reading : Query X Y → Prop}
    (n : Nat) (bound : 42 ≤ n ∧ n ≤ 74) (encode : Y → Option Mark)
    (cert : RuleExact ref (test run) reading) (x : X) : Menu where
  rows := (run x).filterMap fun y => (encode y).map (n,·)
  evidence k a := k = n ∧ ∃ y, reading ⟨x,y⟩ ∧ encode y = some a
  checked := by
    intro k a
    have h (y : Y) : y ∈ run x ↔ reading ⟨x,y⟩ :=
      (test_iff run ⟨x,y⟩).symm.trans (cert.iff_spec _)
    simp only [List.mem_filterMap, h, Option.map_eq_some', Prod.mk.injEq]
    constructor
    · rintro ⟨y,r,b,e,rfl,rfl⟩
      exact ⟨rfl,y,r,e⟩
    · rintro ⟨rfl,y,r,e⟩
      exact ⟨y,r,a,e,rfl,rfl⟩
  range := by
    rintro _ _ ⟨rfl,_⟩
    exact bound

def joinMenu (p q : Menu) : Menu where
  rows := p.rows ++ q.rows
  evidence n a := p.evidence n a ∨ q.evidence n a
  checked := by intros; simp only [List.mem_append, p.checked, q.checked]
  range n a e := e.elim (p.range n a) (q.range n a)

local infixl:60 " ⊔ₘ " => joinMenu

def jobs (s : Trade) : Menu :=
  leaf 51 (by decide) early exactWare s ⊔ₘ
  leaf 52 (by decide) early exactSalt s ⊔ₘ
  leaf 53 (by decide) early exactFragrances s ⊔ₘ
  leaf 54 (by decide) early exactShalalu s ⊔ₘ
  leaf 55 (by decide) early exactCraft s ⊔ₘ
  leaf 56 (by decide) early exactDrums s ⊔ₘ
  leaf 57 (by decide) early exactWeapon s ⊔ₘ
  leaf 58 (by decide) early exactAxe s ⊔ₘ
  leaf 59 (by decide) early exactSpearStaff s

def menu (x : Request) : Menu :=
  let c := support x.src
  let p : Pair := ⟨x.src,x.related⟩
  match x.meaning with
  | .path g h => leaf 42 (by decide) early exactPath ⟨x.word,c,g,h⟩
  | .join m a b =>
    let s : Assembly := ⟨x.word,c,m,a,b⟩
    leaf 43 (by decide) early exactMembership s ⊔ₘ
    leaf 44 (by decide) early exactCouncil s ⊔ₘ
    leaf 45 (by decide) early exactArmy s
  | .seeing b r => leaf 46 (by decide) early exactVision ⟨x.word,c,b,r⟩
  | .due o d =>
    let s : Charge := ⟨x.word,c,o,d,false⟩
    leaf 47 (by decide) early exactCustom s ⊔ₘ
    leaf 48 (by decide) early exactMahi s ⊔ₘ
    leaf 49 (by decide) early exactFinalR s
  | .lease d b => leaf 50 (by decide) early exactRent ⟨x.word,c,false,d,b⟩
  | .occupation r f => jobs ⟨x.word,c,support x.related,r,f⟩
  | .opinion o => leaf 60 (by decide) late exactBelief ⟨x.word,p,o⟩
  | .habit h =>
    let s : Habit := ⟨.named x.word,p,h⟩
    leaf 61 (by decide) late exactConduct s ⊔ₘ leaf 62 (by decide) late exactChatra s
  | .lapse f o s w =>
    let t : Lapse := ⟨p,o,s,w,f⟩
    leaf 63 (by decide) late exactLapse t ⊔ₘ leaf 64 (by decide) late exactLongFirst t
  | .food k b => leaf 65 (by decide) late exactConsumption ⟨p,k,b⟩
  | .grant _ g m =>
    let s : Grant := ⟨parsed x,p,g,m⟩
    leaf 66 (by decide) late exactGrant s ⊔ₘ
    leaf 67 (by decide) late exactGruel s ⊔ₘ
    leaf 68 (by decide) late exactBhakta s
  | .post _ st =>
    let s : Duty := ⟨parsed x,x.src,st⟩
    leaf 69 (by decide) late exactAppointment s ⊔ₘ leaf 70 (by decide) late exactAgara s
  | .study b l ps ts => leaf 71 (by decide) late exactForbidden ⟨x.src,b,l,ps,ts⟩
  | .practice _ s => leaf 72 (by decide) late exactPractice ⟨parsed x,x.src,s⟩
  | .dwelling b r =>
    let s : Abode := ⟨parsed x,x.src,b,r⟩
    leaf 73 (by decide) late exactNear s ⊔ₘ leaf 74 (by decide) late exactHostel s

/-! Authorization for the particular winning prescription. We pass the
actual slot and canonical key to 4.1.82. The heading is consulted even
on a branch that will replace its default. -/

def historyCheck (x : Request) : Bool :=
  match x.history with
  | .ordinary => true
  | .isAffix => ['i','s'].isSuffixOf x.word.toList
  | .usAffix => ['u','s'].isSuffixOf x.word.toList

def HistoryFits (x : Request) : Prop :=
  match x.history with
  | .ordinary => True
  | .isAffix => ∃ l, l ++ ['i','s'] = x.word.toList
  | .usAffix => ∃ l, l ++ ['u','s'] = x.word.toList

theorem history_iff (x : Request) : historyCheck x = true ↔ HistoryFits x := by
  cases h : x.history <;>
    simp [historyCheck, HistoryFits, h, List.isSuffixOf_iff_suffix, List.IsSuffix]

def Connected (x : Request) : Prop :=
  x.word ≠ "" ∧ prior x.meaning ≠ some "" ∧ HistoryFits x ∧
    Feminines.Nominal x.basis ∧ x.rest ≠ [] ∧
      ∀ s ∈ x.rest, s.id ≠ x.id ∧ s.group = x.group

def authorized (x : Request) (n : Nat) : Bool :=
  x.word != "" && prior x.meaning != some "" && historyCheck x &&
    SpecialRelations.scope ⟨4,4,n,.marked .Wak⟩ &&
    allow ⟨frame x n,.authorize x.id (key x)⟩

theorem authorization (x : Request) (n : Nat) (h : 42 ≤ n ∧ n ≤ 74) :
    authorized x n = true ↔ Connected x := by
  have h₁ : 1 < n := by omega
  have h₂ : n < 76 := by omega
  have h₃ : 41082 < 44000 + n := by omega
  have h₄ : 44000 + n < 53001 := by omega
  simp [authorized, Connected, history_iff, SpecialRelations.exactScope.iff_spec,
    SpecialRelations.ScopeSpec, exactChoice.iff_spec, allowSpec, Valid, Related,
    frame, h₁, h₂, h₃, h₄, and_assoc]

def candidates (x : Request) : List (Nat × Mark) :=
  (menu x).rows.filter fun t => authorized x t.1

theorem candidates_iff (x : Request) (n : Nat) (a : Mark) :
    (n,a) ∈ candidates x ↔ Connected x ∧ (menu x).evidence n a := by
  rw [candidates, List.mem_filter, (menu x).checked]
  constructor
  · rintro ⟨e,h⟩
    exact ⟨(authorization x n ((menu x).range n a e)).mp h,e⟩
  · rintro ⟨h,e⟩
    exact ⟨e,(authorization x n ((menu x).range n a e)).mpr h⟩

def select : Pass Request Nat (Request × Mark) where
  accepts x := Connected x ∧ ∃ n a, (menu x).evidence n a
  allows x n y := y.1 = x ∧ Connected x ∧ (menu x).evidence n y.2
  run x := (candidates x).map fun t => (t.1,x,t.2)
  checked := by
    rintro x n ⟨y,a⟩
    simp only [List.mem_map, Prod.exists, Prod.mk.injEq, candidates_iff]
    constructor
    · rintro ⟨_,_,h,rfl,rfl,rfl⟩
      exact ⟨rfl,h⟩
    · rintro ⟨rfl,h⟩
      exact ⟨n,a,h,rfl,rfl,rfl⟩
  progress := by
    intro x
    constructor
    · rintro ⟨h,n,a,e⟩
      exact ⟨n,(x,a),rfl,h,e⟩
    · rintro ⟨n,y,_,h,e⟩
      exact ⟨h,n,y.2,e⟩

/-! The second decision acts on the selected suffix. For the ṭh
family test the narrower 7.3.51 before admitting general 7.3.50.
The terminal conversion only needs SLP1 codes distinguished by uk
and t. All other IAST finals are outside that class. -/

def lastCode : Char → Char
  | 'ū' => 'U' | 'ṛ' => 'f' | 'ṝ' => 'F' | 'ḷ' => 'x' | 'ḹ' => 'X'
  | 'u' => 'u' | 't' => 't' | _ => '_'

def ending (x : Request) : RootGrades.Ending :=
  match x.history with
  | .isAffix => .isAffix
  | .usAffix => .usAffix
  | .ordinary => .other (lastCode (x.word.toList.getLast?.getD '_'))

def residue : Mark → List Char
  | .special .«ṇya» => ['y','a']
  | .special .«aṇ» | .special .«añ» | .na => ['a']
  | .special .«īkak» => ['I','k','a']
  | _ => ['W','a']

inductive Operation where
  | retain | ik | k
  deriving DecidableEq, Repr

def segment (e : RootGrades.Ending) (s : List Char) : Operation × List Char :=
  if RootGrades.thaRun ⟨e,s,'k' :: s.tail⟩ then (.k,'k' :: s.tail)
  else if VrddhiBases.thaRun ⟨.affix,s,'i' :: 'k' :: s.tail⟩ then (.ik,'i' :: 'k' :: s.tail)
  else (.retain,s)

/-- An effective ik grant requires the absence of *any* replacement
by k. Retention requires both rule domains to be empty. -/
def Segment (e : RootGrades.Ending) (s : List Char) (op : Operation) (out : List Char) :=
  match op with
  | .k => RootGrades.SubstituteK ⟨e,s,out⟩
  | .ik => (¬ ∃ t, RootGrades.SubstituteK ⟨e,s,t⟩) ∧
      VrddhiBases.ThaReplacement ⟨.affix,s,out⟩
  | .retain => (¬ ∃ t, RootGrades.SubstituteK ⟨e,s,t⟩) ∧
      (¬ ∃ t, VrddhiBases.ThaReplacement ⟨.affix,s,t⟩) ∧ out = s

theorem segment_iff (e : RootGrades.Ending) (s : List Char)
    (op : Operation) (out : List Char) :
    segment e s = (op,out) ↔ Segment e s op out := by
  have k (w : List Char) : RootGrades.SubstituteK ⟨e,s,w⟩ ↔
      RootGrades.thaRun ⟨e,s,'k' :: s.tail⟩ = true ∧ w = 'k' :: s.tail := by
    rw [RootGrades.exactTha.iff_spec]
    cases s <;> simp [RootGrades.SubstituteK, and_assoc]
  have ik (w : List Char) : VrddhiBases.ThaReplacement ⟨.affix,s,w⟩ ↔
      VrddhiBases.thaRun ⟨.affix,s,'i' :: 'k' :: s.tail⟩ = true ∧
        w = 'i' :: 'k' :: s.tail := by
    rw [VrddhiBases.exactTha.iff_spec]
    cases s <;> simp [VrddhiBases.ThaReplacement, and_assoc]
  cases op <;>
    cases hk : RootGrades.thaRun ⟨e,s,'k' :: s.tail⟩ <;>
    cases hi : VrddhiBases.thaRun ⟨.affix,s,'i' :: 'k' :: s.tail⟩ <;>
    simp [segment, Segment, k, ik, hk, hi, eq_comm]

/-! The exception is an additional stem result, conditional on the
selected ṇa and the same lexical and semantic analysis. We are at
the bha stage on this vowel-initial derivative. The spelling karman
is identical in the input and output alphabets. -/

def trial (x : Request) (a : Mark) : StemEndings.ExceptionForm :=
  {base := x.word.toList, suffix := if a == .na then .na else .other,
   disposition := x.meaning == .habit .habitual, out := []}

def karmic (x : Request) (a : Mark) : Option (List Char) :=
  let q := trial x a
  let w := StemEndings.cutAndJoin q
  if StemEndings.habit {q with out := w} then some w else none

def Karmic (x : Request) (a : Mark) (w : List Char) : Prop :=
  x.word = "karman" ∧ a = .na ∧ x.meaning = .habit .habitual ∧ w = "kArma".toList

theorem karmic_iff (x : Request) (a : Mark) (w : List Char) :
    karmic x a = some w ↔ Karmic x a w := by
  by_cases b : x.word = "karman"
  · have cut : StemEndings.cutAndJoin (trial x a) = "kArma".toList := by
      simp only [StemEndings.cutAndJoin,trial,b]
      rfl
    simp only [karmic, cut, StemEndings.exactHabit.iff_spec]
    by_cases ha : a = .na <;> by_cases hm : x.meaning = .habit .habitual <;>
      simp [trial, Karmic, b, ha, hm, StemEndings.w] <;> exact eq_comm
  · have hb : x.word.data ≠ ['k','a','r','m','a','n'] := by
      intro h
      exact b (congrArg String.mk h)
    simp [karmic, StemEndings.exactHabit.iff_spec, trial, Karmic, StemEndings.w, hb, b]

structure Result where
  occurrence : Nat
  base : String
  affix : Mark
  sounds : List Char
  stem : Option (List Char)
  deriving DecidableEq, Repr

def record (x : Request) (a : Mark) : Operation × Result :=
  let p := segment (ending x) (residue a)
  (p.1,⟨x.id,key x,a,p.2,karmic x a⟩)

def Realized (x : Request) (a : Mark) (op : Operation) (o : Result) : Prop :=
  o.occurrence = x.id ∧ o.base = key x ∧ o.affix = a ∧
  Segment (ending x) (residue a) op o.sounds ∧
  ∀ w, o.stem = some w ↔ Karmic x a w

theorem record_iff (x : Request) (a : Mark) (op : Operation) (o : Result) :
    record x a = (op,o) ↔ Realized x a op o := by
  rcases o with ⟨i,b,m,s,t⟩
  have unique : (∀ w, t = some w ↔ Karmic x a w) ↔ t = karmic x a := by
    simp only [← karmic_iff]
    exact ⟨fun h => Option.ext h, fun h => by rw [h]; intro; exact Iff.rfl⟩
  simp only [Realized, unique, ← segment_iff, record, Prod.mk.injEq, Result.mk.injEq]
  cases segment (ending x) (residue a)
  simp [eq_comm, and_assoc, and_left_comm, and_comm]

def realize : Pass (Request × Mark) Operation Result where
  accepts _ := True
  allows y op o := Realized y.1 y.2 op o
  run y := [record y.1 y.2]
  checked := by
    intro y op o
    rw [List.mem_singleton, eq_comm, record_iff]
  progress := by
    rintro ⟨x,a⟩
    exact iff_of_true trivial ⟨(record x a).1,(record x a).2,(record_iff _ _ _ _).mp rfl⟩

theorem feeds : select.Feeds realize := by intros _ _ _ _; trivial

/-- Two acyclic passes. Each meaning contributes at most nine local
queries. All searches in them inspect finite words, lexical lists or
parsed slots. Every selected row has exactly one segmental continuation. -/
def derive := select.chain realize feeds

/-- Replaying any proposed row requires the same request, including
its lexical analysis, case pair, affix, occurrence and semantic group. -/
theorem trace_iff (x y : Request) (n : Nat) (a : Mark) (op : Operation) (o : Result) :
    ((n,(y,a),op),o) ∈ derive.run x ↔
      y = x ∧ Connected x ∧ (menu x).evidence n a ∧ Realized x a op o := by
  rw [derive.checked]
  change (y = x ∧ Connected x ∧ (menu x).evidence n a) ∧ Realized y a op o ↔ _
  constructor
  · rintro ⟨⟨rfl,c,h⟩,r⟩
    exact ⟨rfl,c,h,r⟩
  · rintro ⟨rfl,c,h,r⟩
    exact ⟨⟨rfl,c,h⟩,r⟩

-- connects: Panini.Certified.SemanticSuffixes | Panini.Certified.RootGrades | complete | The same nominal support, sense, effective marked affix and terminal history govern the 7.3.51 override and each surviving ending.
-- connects: Panini.Certified.FeminineDerivations | Panini.Certified.SpecialRelations | complete | Authorize the actual first occurrence at the winning address within the inherited ṭhak domain before changing its affix.
-- connects: Panini.Certified.VrddhiBases | Panini.Certified.RootGrades | complete | Each retained ṭh becomes ik exactly when the narrower k provision cannot fire at the actual predeletion ending.
theorem complete (x : Request) (o : Result) :
    o ∈ derive.outputs x ↔ Connected x ∧
      ∃ n op, (menu x).evidence n o.affix ∧ Realized x o.affix op o := by
  rw [Pass.realizes]
  simp only [← derive.checked, Prod.exists, trace_iff]
  constructor
  · rintro ⟨n,y,a,op,rfl,c,h,r⟩
    have ha := r.2.2.1
    rw [ha]
    exact ⟨c,n,op,h,r⟩
  · rintro ⟨c,n,op,h,r⟩
    exact ⟨n,x,o.affix,op,rfl,c,h,r⟩

theorem habit_route (x : Request) (b : x.word = "karman")
    (h : x.meaning = .habit .habitual) (n : Nat) (a : Mark) :
    (menu x).evidence n a ↔ n = 62 ∧ a = .na ∧ x.src = .nom ∧ x.related = .gen := by
  have hc : habitClass (.named "karman") := by simp [habitClass]
  simp [menu,h,b,joinMenu,leaf,conductReading,hc,late, and_assoc, and_left_comm, and_comm,
    eq_comm]

-- connects: Panini.Certified.SemanticSuffixes | Panini.Certified.StemEndings | karma_iff | Recover the full conditions for kārma from the terminal stem alone, including the unexpressed case pair and the overriding ṇa.
theorem karma_iff (x : Request) :
    (∃ o ∈ derive.outputs x, o.stem = some "kArma".toList) ↔
    Connected x ∧ x.word = "karman" ∧ x.meaning = .habit .habitual ∧
      x.src = .nom ∧ x.related = .gen := by
  constructor
  · rintro ⟨o,ho,w⟩
    obtain ⟨c,n,op,h,r⟩ := (complete x o).mp ho
    obtain ⟨b,_,m,_⟩ := (r.2.2.2.2 _).mp w
    exact ⟨c,b,m,((habit_route x b m n o.affix).mp h).2.2⟩
  · rintro ⟨c,b,m,s,t⟩
    have e := (habit_route x b m 62 .na).mpr ⟨rfl,rfl,s,t⟩
    obtain ⟨op,o,r⟩ := (realize.progress (x,.na)).mp trivial
    change Realized x .na op o at r
    refine ⟨o,(complete _ _).mpr ⟨c,62,op,?_⟩, (r.2.2.2.2 _).mpr ⟨b,rfl,m,rfl⟩⟩
    rw [r.2.2.1]
    exact ⟨e,r⟩

/-! In trades two outputs can have different technical marks even
though the evidence forces a unique winning prescription. -/

def number : Route → Nat
  | .ordinary => 51 | .salt => 52 | .scents => 53 | .shalalu => 54
  | .craft => 55 | .drums => 56 | .weapon => 57 | .axe => 58 | .spear => 59

theorem jobs_iff (s : Trade) (n : Nat) (a : Mark) :
    (jobs s).evidence n a ↔
      ∃ r, n = number r ∧ ∃ y, tradeReading r ⟨s,y⟩ ∧ early y = some a := by
  simp only [jobs,joinMenu,leaf]
  constructor
  · rintro ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
    · exact ⟨.ordinary,h⟩
    · exact ⟨.salt,h⟩
    · exact ⟨.scents,h⟩
    · exact ⟨.shalalu,h⟩
    · exact ⟨.craft,h⟩
    · exact ⟨.drums,h⟩
    · exact ⟨.weapon,h⟩
    · exact ⟨.axe,h⟩
    · exact ⟨.spear,h⟩
  · rintro ⟨r,rfl,h⟩
    cases r <;> simp [number,h]

theorem one_winner (x : Request) (use : Employment) (scent : Bool)
    (h : x.meaning = .occupation use scent)
    {i j : Nat} {a b : Mark} {u v : Operation} {o p : Result}
    (first : ((i,(x,a),u),o) ∈ derive.run x)
    (second : ((j,(x,b),v),p) ∈ derive.run x) : i = j := by
  have hi := ((trace_iff _ _ _ _ _ _).mp first).2.2.1
  have hj := ((trace_iff _ _ _ _ _ _).mp second).2.2.1
  simp only [menu,h,jobs_iff] at hi hj
  obtain ⟨r,rfl,_,t,_⟩ := hi
  obtain ⟨s,rfl,_,w,_⟩ := hj
  have z := (sector_iff r _).mpr t.2.2.1
  have y := (sector_iff s _).mpr w.2.2.1
  exact congrArg number (Option.some.inj (z.symm.trans y))

private def axe : Request := {word := "paraśvadha", meaning := .occupation .weapon false}
private def spear : Request := {axe with word := "śakti"}
private def belief : Request := {word := "nāsti", meaning := .opinion (.afterlife false)}
private def worker : Request := {word := "karman", meaning := .habit .habitual}
private def store : Request :=
  {word := "agāra", meaning := .post (some "deva") .assignedWork, src := .loc}
private def bow : Request := {axe with word := "dhanus", history := .usAffix}

/-- The two marked histories of the axe converge segmentally. The
mandatory īkak of śakti disappears in a different role at the same base. -/
theorem weapon_controls :
    derive.outputs axe =
      [⟨1,"paraśvadha",.special .«ṭhañ»,"ika".toList,none⟩,
       ⟨1,"paraśvadha",.thak,"ika".toList,none⟩] ∧
    derive.outputs spear = [⟨1,"śakti",.special .«īkak»,"Ika".toList,none⟩] ∧
    derive.outputs {spear with meaning := .occupation .merchandise false} =
      [⟨1,"śakti",.thak,"ika".toList,none⟩] ∧
    derive.outputs {spear with meaning := .occupation .mereObject false} = [] := by decide

example : derive.outputs bow = [⟨1,"dhanus",.thak,"ka".toList,none⟩] ∧
    derive.outputs {bow with history := .isAffix} = [] ∧
    derive.outputs {bow with rest := [⟨2,"asya",.stem,7⟩]} = [] := by decide

example : derive.outputs belief = [⟨1,"nāsti",.thak,"ika".toList,none⟩] ∧
    derive.outputs {belief with meaning := .opinion (.afterlife true)} = [] ∧
    derive.outputs {belief with related := .dat} = [] := by decide

example : derive.outputs worker = [⟨1,"karman",.na,['a'],some "kArma".toList⟩] ∧
    derive.outputs {worker with meaning := .habit .isolated} = [] ∧
    derive.outputs {worker with rest := []} = [] := by decide

example : derive.outputs store =
      [⟨1,"deva+agāra",.special .«ṭhan»,"ika".toList,none⟩] ∧
    derive.outputs {store with meaning := .post (some "deva") .present} = [] ∧
    derive.outputs {store with src := .gen} = [] := by decide

end Panini.Whole.DutyName
