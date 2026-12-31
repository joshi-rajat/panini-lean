import Panini.Whole.Arguments
import Panini.Whole.FinalLoss
import Panini.Certified.AgentNouns
import Panini.Certified.Particles
import Panini.Certified.StemChanges
import Panini.Certified.ConsonantChoice

/-!
# The boundary inside unnyau

One masculine dual agent group. Which action does its kvip express?
In a second action the very same group may still need an instrumental.
This changes the right contact from au to bhyām. At the other edge
of the root the n of ud + nī belongs to the root only once. In krī both
members of kr belong to the root. Thus the test for another vowel sees
more material than the test for a consonant cluster.

The four analysed readings below are the examples of Kāśikā and Nyāsa
on 6.4.82. Attested nominative dual niyau, unnyau, paramaniyau,
yavakriyau. The instrumental dual forms are predictions. For ud retain
only the nasal spelling of the commentary by selecting the assimilated
option at the later joined preverb boundary. Words are unaccented SLP1.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.82.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.77.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.45.htm

Use the specific preverb grant for ud and the general kvip grant for
the others, restricted to these cited lexical examples. The yava
object and the later attributive composition with parama are supplied
analyses. No unrestricted productivity, independent decision on the
usage extension for krī, internal case derivation or choice of compound.
Nyāsa 6.4.77 preserves root status after kvip. FinalLoss supplies its
actual vi analysis, but treats different roots and assigned nominatives.
StrongName and TwoWomen treat feminine plurals, including lexical strī.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.59.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.61.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.76.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.67.htm

Ordinary agent with no competing construction. Prior expressions are
indexed by action, group and role. Only intrinsic nominal content
remains when this occurrence has already been expressed.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.1.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.46.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.2.htm
-/

namespace Panini.Whole.ExpandY

open Batch Certified
open CaseAssignment (Argument Expression Unexpressed)
open StemChanges (Text)

inductive Base where
  | leader | raising | foremost | buyer
  deriving DecidableEq, Repr

structure Input where
  base : Base
  inner : Nat
  outer : Nat
  group : Nat
  count : Nat
  links : List Nat := []
  prior : List Expression := []
  sense : B043.Role := .agent

def particle (x : Input) : Particles.Query :=
  {item := .lexeme "ud", action := ⟨x.inner,.other "nī",false⟩,
   related := x.links, result := [.nipata,.upasarga,.gati]}

def specific (x : Input) : AgentNouns.Frame :=
  {base := .root "nī", word := "", link := .absent,
   prep := if Particles.combined (particle x) then ["ud"] else [],
   meaning := if x.sense = .agent then .agent else .other}

def general (x : Input) : RecurringActs.Frame :=
  {root := if x.base = .buyer then "krī" else "nī",
   u := if x.base = .buyer then .nominal "yava" .object .particular else .bare,
   meaning := x.sense, actor := x.group}

def offer (x : Input) : Bool :=
  if x.base = .raising then AgentNouns.kvip (AgentNouns.attach (specific x) "kvip")
  else RecurringActs.generalKvip (RecurringActs.attach (general x) "kvip")

theorem linked (x : Input) : Particles.combined (particle x) = true ↔ x.inner ∈ x.links := by
  have key : Particles.pradi (particle x) := ⟨⟨"ud",by decide,rfl⟩,rfl⟩
  rw [Particles.exactCombined.iff_spec,Particles.combinedSpec,and_iff_right key,
    and_iff_left (show (particle x).result = [.nipata,.upasarga,.gati] from rfl)]
  exact List.mem_iff_append.symm

-- connects: Panini.Certified.Particles | Panini.Certified.AgentNouns | offer_iff | Only a link to this particular nī makes ud a governing preverb for the specific kvip grant.
theorem offer_iff (x : Input) : offer x = true ↔
    x.sense = .agent ∧ (x.base = .raising → x.inner ∈ x.links) := by
  unfold offer
  split
  · rename_i h
    have t : AgentNouns.Takes (AgentNouns.attach (specific x) "kvip") "kvip" :=
      ⟨_,rfl,(AgentNouns.formation_iff ..).mpr rfl⟩
    have k : AgentNouns.KvipRoot (specific x).base := by
      change AgentNouns.KvipRoot (.root "nī")
      rw [← AgentNouns.kvip_iff]
      decide
    rw [AgentNouns.exactKvip.iff_spec,AgentNouns.KvipSpec,and_iff_left ⟨k,t⟩]
    by_cases e : x.inner ∈ x.links <;>
      simp [AgentNouns.Supported,AgentNouns.attach,specific,linked,h,e]
  · rename_i h
    have t : RecurringActs.Takes (RecurringActs.attach (general x) "kvip") "kvip" :=
      ⟨_,rfl,(RecurringActs.formation_iff ..).mpr rfl⟩
    rw [RecurringActs.exactGeneralKvip.iff_spec,RecurringActs.GeneralKvipSpec,
      and_iff_left t,and_iff_left (fun e => (h e).elim)]
    rfl

def rootEdge (b : Base) : FinalLoss.Edge :=
  ⟨if b = .buyer then [.p .k,.p .r] else [.p .n],.ii⟩

def sound (p : B126.Phone) := Integration.Strong.slp (Grammar.Phonemes.from126 p)
def exposed (b : Base) := (FinalLoss.vi (rootEdge b)).out.map sound

-- connects: Panini.Whole.FinalLoss | Panini.Certified.LexicalChanges | exposed_iff | Loss of the marked singleton v exposes the root rather than a v-final base at the suP boundary.
theorem exposed_iff (b : Base) :
    LexicalChanges.loseVi (FinalLoss.vi (rootEdge b)) = true ∧
    exposed b = (if b = .buyer then ['k','r','I'] else ['n','I']) := by
  rw [LexicalChanges.exactVi.iff_spec]
  exact ⟨⟨rfl,rfl,rfl,rfl⟩,by cases b <;> rfl⟩

def Domain (x : Input) :=
  x.sense = .agent ∧ (x.base = .raising → x.inner ∈ x.links) ∧ x.count = 2

def gap (x : Input) : Argument := ⟨⟨x.outer,x.group,.agent⟩,x.prior⟩
def marked (x : Input) : Argument :=
  ⟨(gap x).target,⟨⟨x.inner,x.group,.agent⟩,some .krt⟩ :: x.prior⟩

def Open (x : Input) := x.inner ≠ x.outer ∧ Unexpressed (gap x)

theorem gap_iff (x : Input) : Unexpressed (marked x) ↔ Open x := by
  simp [Unexpressed,marked,gap,Open]

inductive Cell where
  | direct | means
  deriving DecidableEq, Repr

def Cell.row : Cell → B063.Case
  | .direct => .nom
  | .means => .instr

def Legal (x : Input) : Cell → Prop
  | .direct => ¬Open x
  | .means => Open x

def takeCell (x : Input) (c : Cell) :=
  Nominal.acceptsNumber c.row x.count .du &&
    Arguments.ordinary (Cases.canonical (marked x) .du c.row)

-- connects: Panini.Whole.Arguments | Panini.Whole.Attachment | take_iff | Reuse the expression of the inner agent in the ordinary row test, then admit only its dual index.
theorem take_iff (x : Input) (c : Cell) :
    takeCell x c = true ↔ x.count = 2 ∧ Legal x c := by
  have e : Arguments.row (marked x).target.role = .instr := rfl
  cases c <;>
    simp [takeCell,Nominal.number_iff,Nominal.Numbered,Arguments.ordinary_exact,
      Arguments.Prescribed,Cases.canonical,CaseAssignment.Reads,B063.readSupIff,
      gap_iff,Legal,Cell.row,e]

abbrev Contact := Base × Cell

def beginRun (x : Input) : List (Cell × Contact) :=
  if offer x && LexicalChanges.loseVi (FinalLoss.vi (rootEdge x.base)) then
    ([Cell.direct,.means].filter (takeCell x)).map fun c => (c,x.base,c)
  else []

theorem begin_iff (x : Input) (c : Cell) (p : Contact) :
    (c,p) ∈ beginRun x ↔ Domain x ∧ Legal x c ∧ p = (x.base,c) := by
  simp only [beginRun,List.mem_ite_nil_right,Bool.and_eq_true,offer_iff,
    (exposed_iff x.base).1,and_true,List.mem_map,List.mem_filter,take_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨s,l⟩,_,⟨_,n,h⟩,rfl,rfl⟩
    exact ⟨⟨s,l,n⟩,h,rfl⟩
  · rintro ⟨⟨s,l,n⟩,h,rfl⟩
    exact ⟨⟨s,l⟩,c,⟨by cases c <;> simp,n,h⟩,rfl,rfl⟩

def first : Pass Input Cell Contact where
  accepts := Domain
  allows x c p := Domain x ∧ Legal x c ∧ p = (x.base,c)
  run := beginRun
  checked := begin_iff
  progress x := by
    constructor
    · intro h
      by_cases a : Open x
      · exact ⟨.means,_,h,a,rfl⟩
      · exact ⟨.direct,_,h,a,rfl⟩
    · exact fun ⟨_,_,h,_⟩ => h

/-! Both dual citations are already audible. Preserve the selected row
even though dative and ablative share the second spelling. -/

def ending (c : Cell) : StemChanges.Affix :=
  let s := Nominal.notationOf (Nominal.recorded c.row .du)
  {tag := .other, sounds := match s with
    | "au" => ['O']
    | "bhyām" => ['B','y','A','m']
    | _ => []}

theorem sounds (c : Cell) : (ending c).sounds =
    if c = .direct then ['O'] else ['B','y','A','m'] := by
  simp only [ending,(Nominal.recitations c.row .du).2.1]
  cases c <;> rfl

def Base.left : Base → Text
  | .leader => []
  | .raising => ['u','d']
  | .foremost => ['p','a','r','a','m','a']
  | .buyer => ['y','a','v','a']

def Base.relation : Base → StemChanges.Prior
  | .leader => .noMember
  | .raising => .gati
  | .foremost => .other
  | .buyer => .karaka

def body (b : Base) := b.left ++ (exposed b).dropLast
def full (b : Base) (c : Cell) : StemChanges.Simple :=
  {source := .root, left := body b, last := (exposed b).getLastD ' ',
   following := ending c, out := body b ++ ['i','y']}

def short (b : Base) (c : Cell) : StemChanges.Many :=
  ⟨.root,b.relation,b.left,(exposed b).dropLast,(exposed b).getLastD ' ',
   ending c,true,body b ++ ['y']⟩

open StemChanges in
theorem expansion (b : Base) (c : Cell) : extended (full b c) = true ↔ c = .direct := by
  rw [exactExtended.iff_spec]
  cases b <;> cases c <;>
    simp [Extended,full,IsDhatu,IClass,UClass,Begins,sounds,(exposed_iff _).2] <;> decide

open StemChanges in
theorem exception (b : Base) (c : Cell) :
    manyY (short b c) = true ↔ b = .raising ∧ c = .direct := by
  have n : ¬ InternalPair ['n'] := by
    rintro ⟨t,u,v,h,_⟩
    have := congrArg List.length h
    simp at this
  have kr : InternalPair ['k','r'] := ⟨[],'k','r',rfl,by unfold Hal Jhal stops nasals; decide,
    by unfold Hal Jhal stops nasals; decide⟩
  rw [exactManyY.iff_spec]
  cases b <;> cases c <;>
    simp [ManyY,ManySite,short,body,IsDhatu,IClass,Begins,sounds,
      (exposed_iff _).2,Base.relation,Base.left,n,kr] <;> decide

inductive Change where
  | glide | expand | keep
  deriving DecidableEq, Repr

def choose (b : Base) (c : Cell) :=
  if StemChanges.manyY (short b c) then (Change.glide,(short b c).out)
  else if StemChanges.extended (full b c) then (.expand,(full b c).out)
  else (.keep,b.left ++ exposed b)

theorem priority (b : Base) (c : Cell) :
    (StemChanges.extended (full b c) = true ∧ (choose b c).1 = .glide) ↔
      b = .raising ∧ c = .direct := by
  cases b <;> cases c <;> simp [choose,expansion,exception]

def nasal : ConsonantChoice.Nasalization :=
  {input := .bare .d, next := .plain .n, lexeme := "ud", out := .bare .n}

def joined : Text → Text
  | 'u' :: 'd' :: 'n' :: rest =>
      if ConsonantChoice.assimilate nasal then 'u' :: 'n' :: 'n' :: rest
      else 'u' :: 'd' :: 'n' :: rest
  | s => s

theorem assimilated : ConsonantChoice.assimilate nasal = true := by
  rw [ConsonantChoice.exactNasal.iff_spec]
  exact ⟨rfl,rfl,by simp [nasal,ConsonantChoice.Nasal],.inr (by simp [nasal]),
    .bare .n,by simp [nasal,ConsonantChoice.Partner,Consonants.NasalPartner],.inl rfl⟩

def realize (p : Contact) : Change × Text :=
  let h := choose p.1 p.2
  (h.1,joined (h.2 ++ (ending p.2).sounds))

/-! Independent spelling criterion with the cut and the selected
dual ending resolved. No tests for affix admission or local substitution. -/

def front : Base → Text
  | .leader => ['n']
  | .raising => ['u','n','n']
  | .foremost => ['p','a','r','a','m','a','n']
  | .buyer => ['y','a','v','a','k','r']

def Spells (b : Base) (c : Cell) (d : Change) (w : Text) :=
  (c = .means ∧ d = .keep ∧ w = front b ++ ['I','B','y','A','m']) ∨
  (c = .direct ∧ b = .raising ∧ d = .glide ∧ w = front b ++ ['y','O']) ∨
  (c = .direct ∧ b ≠ .raising ∧ d = .expand ∧ w = front b ++ ['i','y','O'])

-- connects: Panini.Certified.StemChanges | Panini.Certified.ConsonantChoice | realized | Apply the root-internal cluster test before selecting the attested nasal rendering at the preverb edge.
theorem realized (b : Base) (c : Cell) (d : Change) (w : Text) :
    (d,w) = realize (b,c) ↔ Spells b c d w := by
  cases b <;> cases c <;>
    simp [realize,choose,exception,expansion,Spells,front,sounds] <;>
    simp [full,short,body,Base.left,(exposed_iff _).2,joined,assimilated]

def second : Pass Contact Change Text where
  accepts _ := True
  allows p := Spells p.1 p.2
  run p := [realize p]
  checked := by
    rintro ⟨b,c⟩ d w
    exact List.mem_singleton.trans (realized b c d w)
  progress := by
    rintro ⟨b,c⟩
    exact iff_of_true trivial ⟨(realize (b,c)).1,(realize (b,c)).2,
      (realized b c _ _).mp rfl⟩

theorem feeds : first.Feeds second := fun _ _ _ _ => trivial
def grammar := first.chain second feeds

-- connects: Panini.Whole.Arguments | Panini.Certified.StemChanges | sound_complete | The kvip expression discharges only its own occurrence and thereby determines whether the glide competition is even reached.
theorem sound_complete (x : Input) (c : Cell) (p : Contact) (d : Change) (w : Text) :
    ((c,p,d),w) ∈ grammar.run x ↔
    Domain x ∧ Legal x c ∧ p = (x.base,c) ∧ Spells x.base c d w := by
  rw [grammar.checked]
  change ((Domain x ∧ Legal x c ∧ p = (x.base,c)) ∧ Spells p.1 p.2 d w) ↔ _
  constructor
  · rintro ⟨⟨h,l,rfl⟩,s⟩
    exact ⟨h,l,rfl,s⟩
  · rintro ⟨h,l,rfl,s⟩
    exact ⟨⟨h,l,rfl⟩,s⟩

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem glide_iff (x : Input) :
    (∃ c p w, ((c,p,Change.glide),w) ∈ grammar.run x) ↔
      Domain x ∧ x.base = .raising ∧ ¬Open x := by
  constructor
  · rintro ⟨c,p,w,r⟩
    obtain ⟨h,l,_,⟨_,e,_⟩|⟨rfl,b,_⟩|⟨_,_,e,_⟩⟩ := (sound_complete ..).mp r
    · contradiction
    · exact ⟨h,b,l⟩
    · contradiction
  · rintro ⟨h,b,l⟩
    exact ⟨.direct,_,_,(sound_complete ..).mpr ⟨h,l,rfl,.inr (.inl ⟨rfl,b,rfl,rfl⟩)⟩⟩

/- Fixed passes, finite history and link scans, two possible cells and
one deterministic spelling per cell. The two tests are complementary. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 1 := by
  by_cases a : Open x <;> by_cases h : x.count = 2 <;>
    simp [grammar,Pass.chain,first,second,beginRun,List.filter_cons,take_iff,Legal,a,h]
  all_goals split <;> simp

def sample (b : Base) : Input :=
  {base := b,inner := 4,outer := 4,group := 8,count := 2,links := [5,4]}

theorem cited :
    grammar.outputs (sample .leader) = ["niyO".toList] ∧
    grammar.outputs (sample .raising) = ["unnyO".toList] ∧
    grammar.outputs (sample .foremost) = ["paramaniyO".toList] ∧
    grammar.outputs (sample .buyer) = ["yavakriyO".toList] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def other (b : Base) : Input := {sample b with outer := 5}

theorem contrast :
    grammar.outputs (other .raising) = ["unnIByAm".toList] ∧
    grammar.outputs (other .buyer) = ["yavakrIByAm".toList] ∧
    grammar.outputs {other .raising with prior := [⟨⟨5,8,.agent⟩,some .ting⟩]} =
      ["unnyO".toList] := by
  exact ⟨rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {other .raising with links := [5]} = [] ∧
    grammar.outputs {sample .buyer with sense := .object} = [] ∧
    grammar.outputs {sample .leader with count := 1} = [] ∧
    grammar.outputs {other .raising with prior := [⟨⟨5,8,.agent⟩,some .sup⟩]} =
      ["unnIByAm".toList] ∧
    grammar.outputs {other .raising with prior := [⟨⟨5,9,.agent⟩,some .ting⟩]} =
      ["unnIByAm".toList] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.ExpandY
