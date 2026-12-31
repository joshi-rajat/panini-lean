import Panini.Whole.AffixScope
import Panini.Whole.PrefixStack
import Panini.Certified.RootChanges
import Panini.Certified.StemLength
import Panini.Derivation.VerbalReplacements

/-!
# Which occurrence supplies the copy in a wish?

VerbalReplacements.sanBody supplies the g-a-m and s-a blocks by hand.
Here we derive the actual interval, including the extent of the coda,
and send the selected block to that study's sanCopy. The third case,
adhi + ik in recollection, is distinct from adhi + iṅ in study.

Kāśikā on 2.4.47 gives jigamiṣati, arthān pratīṣiṣati and adhijigamiṣati.
Nyāsa identifies the second unit in the bodhana reading. Bālamanoramā
identifies ik in recollection and the length on retention.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.47.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.59.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.7.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.58.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.16.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.2.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.9.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.62.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.79.htm

Scope is the synthetic option for a simple root in those three readings,
with parasmaipada supplied, marker-free sa and the lexical aniṭ default
of VerbalReplacements. We check one adjacent preverb where required.
Preverbs stay outside the copy host. We predict raw intervals and the
copy before ṣatva. No finite endings, prefix junctions or voice selection.
-/
namespace Panini.Whole.MotionSan
open Batch Certified Derivation
open RootFormation (Context)

inductive Sense where
  | motion | understanding | memory
  deriving DecidableEq

def entry : Sense → RootChanges.Root
  | .memory => .ik
  | _ => .iN

def key (s : Sense) := if entry s == .ik then "ik" else "iṇ"

def left : Sense → Option String
  | .motion => none
  | .understanding => some "prati"
  | .memory => some "adhi"

structure Input where
  sense : Sense
  event : Nat
  wish : Context
  particle : Option Stack.Token := none

def action (x : Input) : Certified.Particles.Action :=
  ⟨x.event,.other x.wish.word,x.sense == .motion⟩

def linked (x : Input) :=
  x.particle.all (Stack.marked (action x)) && x.particle.map Stack.Token.word == left x.sense

def Domain (x : Input) : Prop :=
  (∀ p ∈ x.particle, Stack.Member p ∧ x.event ∈ p.related) ∧
  x.particle.map Stack.Token.word = left x.sense ∧ x.wish.word = key x.sense ∧
  x.wish.history = .other ∧ x.wish.unit = .root ∧ x.wish.predicate = .want ∧
  x.wish.agent = x.wish.innerAgent ∧ x.wish.relation = .object

def eligible (x : Input) :=
  linked x && x.wish.word == key x.sense && x.wish.history == .other &&
    RootFormation.run RootFormation.desire ⟨x.wish,.add x.wish.word .san⟩

theorem eligible_iff (x : Input) : eligible x ↔ Domain x := by
  have h : x.particle.all (Stack.marked (action x)) = true ↔
      ∀ p ∈ x.particle, Stack.Member p ∧ x.event ∈ p.related := by
    cases x.particle <;> simp [Stack.marked_iff,action]
  simp +contextual [eligible,linked,h,RootFormation.exactDesire.iff_spec,
    RootFormation.verbalWish,RootFormation.OptionOf,Domain,and_assoc]

def change (s : Sense) : RootChanges.Query :=
  {root := entry s, first := .san, edit := .gam, ardha := AffixScope.secondary .wish,
   bodhana := s == .understanding}

-- connects: Panini.Whole.AffixScope | Panini.Certified.RootChanges | change_iff | The intended san of a wish supplies the secondary domain for iṇ and ik, while bodhana blocks gam.
theorem change_iff (s : Sense) :
    RootChanges.inDesiderative (change s) = true ↔ s ≠ .understanding := by
  rw [RootChanges.exactMotionSan.iff_spec]
  cases s <;> simp [RootChanges.motionGam,change,entry,AffixScope.class_iff]

inductive Current where
  | gam | retained
  deriving DecidableEq

def current (s : Sense) : Current :=
  if RootChanges.inDesiderative (change s) then .gam else .retained

def site (c : Current) : AugmentChoices.Query :=
  { AffixScope.offer (if c == .gam then "gam" else "i") (AffixScope.secondary .wish)
      ['i','s','a'] with pada := .para }

def insertIt (c : Current) := AugmentChoices.gamSRun (site c)

theorem it_iff (c : Current) : insertIt c ↔ c = .gam := by
  rw [insertIt,AugmentChoices.exactGamS.iff_spec]
  cases c <;> simp [AugmentChoices.GamS,AugmentChoices.SSite,AugmentChoices.Site,
    AugmentChoices.Short,AugmentChoices.Val,site,AffixScope.offer,AffixScope.class_iff]

-- connects: Panini.Certified.RootChanges | Panini.Certified.AugmentChoices | augment_iff | In parasmaipada the specific iṭ requirement consults the substitute even though both original entries have the sound i.
theorem augment_iff (s : Sense) :
    insertIt (current s) = true ↔ s ≠ .understanding := by
  rw [it_iff]
  simp [current,change_iff]

/-- The vowel-final branch alone can meet jhal here. The gam of these
active readings always has iṭ, independently of the source of gam. -/
def lengthSite (c : Current) (it : Bool) : StemLength.Verbal :=
  {stem := if c == .gam then ⟨['g'],'a',['m'],['g','A','m']⟩ else ⟨[],'i',[],['I']⟩,
   affix := ⟨.san,some (if it then 'i' else 's'),['n']⟩}

structure Edge where
  base : Current
  it : Bool
  long : Bool
  deriving DecidableEq

def edge (s : Sense) : Edge :=
  let c := current s
  let a := insertIt c
  ⟨c,a,StemLength.sanRun (lengthSite c a)⟩

def Boundary (s : Sense) (e : Edge) : Prop :=
  (e.base = .gam ↔ s ≠ .understanding) ∧
  (e.it = true ↔ AugmentChoices.GamS (site e.base)) ∧
  (e.long = true ↔ StemLength.SanLong (lengthSite e.base e.it))

theorem edge_iff (s : Sense) (e : Edge) : Boundary s e ↔ e = edge s := by
  have h (c : Current) : (c = .gam ↔ s ≠ .understanding) ↔ c = current s := by
    rw [← change_iff]
    unfold current
    cases c <;> cases RootChanges.inDesiderative (change s) <;> simp
  obtain ⟨c,a,l⟩ := e
  simp only [Boundary,h,← AugmentChoices.exactGamS.iff_spec,
    ← StemLength.exactSan.iff_spec,← Bool.eq_iff_iff,edge,Edge.mk.injEq,insertIt]
  constructor
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

/-- Assemble the two or three nuclei before choosing an interval.
Without iṭ the s and any preceding coda are in the same cluster. -/
def host (e : Edge) : B123.Host :=
  let start : List B123.C := if e.base == .gam then [.g] else []
  let coda : List B123.C := if e.base == .gam then [.m] else []
  let v : B123.V := if e.base == .gam then (if e.long then .aa else .a)
    else (if e.long then .ii else .i)
  if e.it then .many start v coda .i [.s] (some (.a,[]))
  else .two start v (coda ++ [.s]) .a []

def packet (e : Edge) : CopyStem.Input :=
  (AffixScope.trigger,.root 0 (host e))

def prepare (x : Input) : List (Edge × CopyStem.Input) :=
  if eligible x then [(edge x.sense,packet (edge x.sense))] else []

def Prepared (x : Input) (e : Edge) (i : CopyStem.Input) :=
  Domain x ∧ Boundary x.sense e ∧ i = packet e

theorem prepared_iff (x : Input) (e : Edge) (i : CopyStem.Input) :
    (e,i) ∈ prepare x ↔ Prepared x e i := by
  simp only [prepare,List.mem_ite_nil_right,eligible_iff,List.mem_singleton,
    Prod.mk.injEq,Prepared,edge_iff]
  constructor <;> rintro ⟨h,rfl,rfl⟩ <;> exact ⟨h,rfl,rfl⟩

def first : Pass Input Edge CopyStem.Input where
  accepts := Domain
  allows := Prepared
  run := prepare
  checked := prepared_iff
  progress _ := ⟨fun h => ⟨_,_,h,(edge_iff _ _).mpr rfl,rfl⟩,
    fun ⟨_,_,h,_⟩ => h⟩

theorem safe : first.Feeds CopyStem.select := by
  intro x e i h
  obtain ⟨_,_,rfl⟩ := h
  exact ⟨.inl ⟨rfl,.inl rfl⟩,0,host e,rfl⟩

def grammar := first.chain CopyStem.select safe

abbrev Trace := Edge × CopyStem.Input × CopyStem.Position

-- connects: Panini.Certified.StemLength | Panini.Whole.CopyStem | sound_complete | The real seam after iṭ and quantity supplies the first or second ekāc inside the san host.
theorem sound_complete (x : Input) (t : Trace) (b : CopyStem.Pair) :
    (t,b) ∈ grammar.run x ↔
      Prepared x t.1 t.2.1 ∧ CopyStem.Issued t.2.1 t.2.2 b :=
  grammar.checked x t b

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] :=
  grammar.productive x

def witness (e : Edge) : Trace × CopyStem.Pair :=
  let d := B123.double (host e)
  ((e,packet e,CopyStem.position (host e) d),⟨.san,d⟩)

theorem unique (x : Input) (h : Domain x) :
    grammar.run x = [witness (edge x.sense)] := by
  have start (e : Edge) : CopyStem.launch (packet e) (B123.double (host e)) = true :=
    (CopyStem.launch_iff _ _ _ _).mpr
      ⟨.inl ⟨rfl,.inl rfl⟩,(CopyStem.target_unique _ _).mpr rfl⟩
  simp only [grammar,Pass.chain,first,prepare,if_pos ((eligible_iff _).mpr h),
    List.flatMap_cons,List.flatMap_nil,List.append_nil,CopyStem.select,CopyStem.start,
    packet]
  unfold packet at start
  rw [if_pos (start _)]
  rfl

/-- A fixed two-pass chain. Each pass is total on finite data, including
the particle links. No path retries a failed choice. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 1 := by
  by_cases h : Domain x
  · rw [unique x h]
    exact Nat.le_refl _
  · have z := Classical.not_not.mp (mt (progress x).mpr h)
    simp [z]

/-- Only a short-a block is in the domain of the earlier sanCopy call. -/
def exportCopy (b : B123.Block) : Option B179.Copy :=
  if b.vowel == .a then
    some ⟨b.onset.map CopyStem.consSound,.a,b.coda.map CopyStem.consSound⟩
  else none

def transferred (p : CopyStem.Pair) : List String :=
  let b := p.raw.first
  let next := if p.raw.second.onset == [.s] then B180.C.s else .other
  (exportCopy b).toList.flatMap (fun a => VerbalReplacements.sanCopy a next)

-- connects: Panini.Whole.CopyStem | Panini.Derivation.VerbalReplacements | handoff | Derive the exact raw interval and the copy used before ṣatva from the assembled root and suffix, including adhi + ik.
theorem handoff {x : Input} {t : Trace} {b : CopyStem.Pair}
    (h : (t,b) ∈ grammar.run x) :
    if x.sense = .understanding then
      t.2.2.locus = .second ∧ b.raw.pre = [.vow .ii] ∧
      b.raw.first = ⟨[.s],.a,[]⟩ ∧ transferred b = ["si"]
    else
      t.2.2.locus = .initial ∧ b.raw.pre = [] ∧
      b.raw.first = ⟨[.g],.a,[.m]⟩ ∧ transferred b = ["ji"] := by
  have hx := ((sound_complete _ _ _).mp h).1.1
  rw [unique x hx,List.mem_singleton] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  cases x.sense <;> decide

def sample (s : Sense) : Input :=
  ⟨s,9,{word := key s,unit := .root,agent := 4,innerAgent := 4},
    (left s).map fun w => {word := w,related := [9]}⟩

theorem examples :
    (grammar.outputs (sample .memory)).map transferred = [["ji"]] ∧
    (grammar.outputs (sample .motion)).map transferred = [["ji"]] ∧
    (grammar.outputs (sample .understanding)).map transferred = [["si"]] := by decide

/-- Looking through the replacement at stale i loses iṭ. Omitting iṭ
alone also wrongly includes the suffix s in the first raw block. -/
theorem controls :
    insertIt .retained = false ∧ insertIt (current .memory) = true ∧
    (witness ⟨.gam,false,false⟩).2.raw.first = ⟨[.g],.a,[.m,.s]⟩ ∧
    grammar.outputs {(sample .memory) with event := 10} = [] ∧
    grammar.outputs {(sample .understanding) with
      wish := {(sample .understanding).wish with innerAgent := 5}} = [] ∧
    grammar.outputs {(sample .memory) with
      wish := {(sample .memory).wish with word := "iṅ"}} = [] := by decide

end Panini.Whole.MotionSan
