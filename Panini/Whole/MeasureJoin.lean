import Panini.Certified.CompoundClass
import Panini.Certified.PronounScope
import Panini.Certified.RootChanges
import Panini.Certified.ConsonantChoice
import Panini.Whole.AdhyaCopy
import Panini.Whole.Pass

/-!
# Which constituent supplies the last vowel of the measure compound?

Input roles are particle and noun. Neither linear order, compound status,
nor the source of the *compound's* indeclinability is supplied. A lexical
designation of the particle licenses an ordered proposal. Only the newly
formed outer layer can license the ending decision. This matters even with
the same a-stem noun and external su. A postposed prati leaves i exposed.

Kāśikā and Nyāsa on the distributive example, bounded extent, and the
little-amount reading. Bālamanoramā on 9 places the subanta before prati.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.41.htm

The next suP belongs to the whole. Nyāsa on 83 separates prohibition of
luk from replacement by am. Use the current nominal am at the vowel
junction. In ordinary speech only one short a survives before m.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.83.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.107.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.39.htm

Limits. The IAST stems, underlying member affixes, dependency edges,
contextual particle lexicon, sense and external first or second singular
are analysed inputs. The two nominal supports precede internal loss.
We assume ordinary internal loss with no aluk, samāsānta or intervening
stem edit. The noun must end in short a. The only initial junctions
modelled after yāvat and yathā are respectively short a and v. Assume a
pada boundary on yāvat. Body spellings are opaque outside these contacts.
We stop before external sandhi. No Vedic option, other grammatical cases,
competing constructions, accent or upstream determination of meaning.
-/

namespace Panini.Whole.MeasureJoin

open Certified
open Batch.B018 (Word Dependencies)
open CompoundClass (Analysis Result)
open RootChanges (Operation)

structure Input where
  particle : Word
  noun : Word
  lex : Indeclinables.Lexicon
  links : Dependencies
  sense : CompoundClass.Sense

inductive Slot where
  | nominative | accusative
  deriving DecidableEq

def FinalA (w : Word) : Prop := ∃ front, w.stem.toList = front ++ ['a']

def isA (w : Word) := w.stem.toList.getLast? == some 'a'

theorem isA_iff (w : Word) : isA w = true ↔ FinalA w := by
  rw [isA,beq_iff_eq,List.getLast?_eq_some_iff,FinalA]

def Lexical (x : Input) :=
  x.particle.stem ∈ x.lex.svaradi ∨ x.particle.stem ∈ x.lex.nipata

def Supports (x : Input) :=
  x.particle.token ≠ x.noun.token ∧
    ((x.noun.token,x.particle.token) ∈ x.links ∨
      (x.particle.token,x.noun.token) ∈ x.links) ∧
    (∃ i, x.particle.ending = .sup i) ∧ (∃ j, x.noun.ending = .sup j)

def Shared (x : Input) := FinalA x.noun ∧ Supports x ∧ Lexical x

def Manner (x : Input) :=
  x.noun.stem.toList.head? = some 'v' ∧
    x.particle.stem = "yathā" ∧ x.sense ≠ .resemblance

def Extent (x : Input) :=
  x.noun.stem.toList.head? = some 'a' ∧
    x.particle.stem = "yāvat" ∧ x.sense = .definiteQuantity

def Portion (x : Input) :=
  x.particle.stem = "prati" ∧ x.sense = .smallAmount

def Domain (x : Input) := Shared x ∧ (Manner x ∨ Extent x ∨ Portion x)

def features (x : Input) : List CompoundClass.Feature :=
  if PronounScope.lexical ⟨x.lex,x.particle.stem⟩ then [.indeclinable] else []

theorem features_iff (x : Input) :
    CompoundClass.Feature.indeclinable ∈ features x ↔ Lexical x := by
  have ok : PronounScope.lexical ⟨x.lex,x.particle.stem⟩ = true ↔ Lexical x := by
    rw [PronounScope.exactLexical.iff_spec]
    simp [PronounScope.lexicalSpec,Lexical,or_and_right,exists_or]
  by_cases h : Lexical x <;> simp [features,ok,h]

def pre (x : Input) : Analysis :=
  {x := x.particle, y := x.noun, links := x.links, left := features x, sense := x.sense}

def post (x : Input) : Analysis :=
  {x := x.noun, y := x.particle, links := x.links, right := features x, sense := x.sense}

def first (x : Input) : Result := .joined .avyayibhava x.particle x.noun
def last (x : Input) : Result := .joined .avyayibhava x.noun x.particle

def preposed (x : Input) :=
  (x.noun.stem.toList.head? == some 'v' &&
    CompoundClass.run .fixedAv CompoundClass.how ⟨pre x,first x⟩) ||
  (x.noun.stem.toList.head? == some 'a' &&
    CompoundClass.run .fixedAv CompoundClass.quantity ⟨pre x,first x⟩)

def postposed (x : Input) :=
  CompoundClass.run .fixedAv CompoundClass.little ⟨post x,last x⟩

theorem pre_iff (x : Input) : preposed x = true ↔
    Supports x ∧ Lexical x ∧ (Manner x ∨ Extent x) := by
  have s : CompoundClass.supported (pre x) ↔ Supports x := Iff.rfl
  simp only [preposed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    CompoundClass.exactHow.iff_spec,CompoundClass.exactQuantity.iff_spec,
    CompoundClass.spec,s]
  simp [CompoundClass.howSpec,CompoundClass.quantitySpec,CompoundClass.outcome,
    first,pre,features_iff,Manner,Extent,and_assoc]
  constructor
  · rintro (⟨v,u,l,p,r⟩|⟨a,u,l,p,r⟩)
    · exact ⟨u,l,.inl ⟨v,p,r⟩⟩
    · exact ⟨u,l,.inr ⟨a,p,r⟩⟩
  · rintro ⟨u,l,⟨v,p,r⟩|⟨a,p,r⟩⟩
    · exact .inl ⟨v,u,l,p,r⟩
    · exact .inr ⟨a,u,l,p,r⟩

theorem post_iff (x : Input) : postposed x = true ↔
    Supports x ∧ Lexical x ∧ Portion x := by
  have s : CompoundClass.supported (post x) ↔ Supports x := by
    simp [CompoundClass.supported,post,Supports,ne_comm,or_comm,and_comm,
      and_left_comm,and_assoc]
  rw [postposed,CompoundClass.exactLittle.iff_spec,CompoundClass.spec,s]
  simp [CompoundClass.littleSpec,CompoundClass.outcome,last,post,features_iff,
    Portion,and_assoc]

/-- The two routes are disjoint even if the lexicon lists both particles. -/
theorem exclusive (x : Input) (h : preposed x = true) : postposed x ≠ true := by
  intro k
  have e := ((post_iff x).mp k).2.2.1
  rcases ((pre_iff x).mp h).2.2 with ⟨_,u,_⟩ | ⟨_,u,_⟩ <;> simp [e] at u

def proposals (x : Input) : List Result :=
  if isA x.noun then
    if preposed x then [first x] else if postposed x then [last x] else []
  else []

def Ordered (x : Input) (r : Result) :=
  Shared x ∧ (((Manner x ∨ Extent x) ∧ r = first x) ∨ (Portion x ∧ r = last x))

-- connects: Panini.Certified.PronounScope | Panini.Certified.CompoundClass | formation | Lexical evidence enables the particle on its actual side of the ordered pair, subject to the appropriate reading and two underlying suP supports.
theorem formation (x : Input) (r : Result) : r ∈ proposals x ↔ Ordered x r := by
  have eitherOrder : proposals x =
      (if isA x.noun && preposed x then [first x] else []) ++
      (if isA x.noun && postposed x then [last x] else []) := by
    by_cases p : preposed x = true
    · have n := exclusive x p
      cases h : isA x.noun <;> simp [proposals,h,p,n]
    · cases h : isA x.noun <;> simp [proposals,h,p]
  have test (b : Bool) (u : Result) : r ∈ (if b then [u] else []) ↔
      b = true ∧ r = u := by cases b <;> simp
  rw [eitherOrder,List.mem_append,test,test,Bool.and_eq_true,Bool.and_eq_true,
    isA_iff,pre_iff,post_iff]
  constructor
  · rintro (⟨⟨a,u,l,m⟩,rfl⟩|⟨⟨a,u,l,p⟩,rfl⟩)
    · exact ⟨⟨a,u,l⟩,.inl ⟨m,rfl⟩⟩
    · exact ⟨⟨a,u,l⟩,.inr ⟨p,rfl⟩⟩
  · rintro ⟨⟨a,u,l⟩,⟨m,rfl⟩|⟨p,rfl⟩⟩
    · exact .inl ⟨⟨a,u,l,m⟩,rfl⟩
    · exact .inr ⟨⟨a,u,l,p⟩,rfl⟩

def initial : Pass Input Unit Result where
  accepts := Domain
  allows x _ r := Ordered x r
  run x := (proposals x).map (fun r => ((),r))
  checked := by
    rintro x ⟨⟩ r
    simp [formation]
  progress := by
    intro x
    constructor
    · rintro ⟨h,m|e|p⟩
      · exact ⟨(),_,h,.inl ⟨.inl m,rfl⟩⟩
      · exact ⟨(),_,h,.inl ⟨.inr e,rfl⟩⟩
      · exact ⟨(),_,h,.inr ⟨p,rfl⟩⟩
    · rintro ⟨_,_,h,⟨m|e,_⟩|⟨p,_⟩⟩
      · exact ⟨h,.inl m⟩
      · exact ⟨h,.inr (.inl e)⟩
      · exact ⟨h,.inr (.inr p)⟩

/-! The second pass receives only the ordered result and the external
slot. In particular it cannot inspect the original particle role. -/

def layer : Batch.B019.Kind → PronounScope.Layer
  | .avyayibhava => .compound .avyayibhava
  | .tatpurusa | .dvigu => .compound .tatpurusa

def host (k : Batch.B019.Kind) : RootChanges.Host :=
  if PronounScope.via .byCompound [layer k] then .avyayibhava else .other

theorem marked (k : Batch.B019.Kind) :
    host k = if k = .avyayibhava then .avyayibhava else .other := by
  have eq : PronounScope.via .byCompound [layer k] = true ↔ k = .avyayibhava := by
    rw [PronounScope.exactAvyayibhava.iff_spec,PronounScope.compoundSpec,
      ← List.getLast?_eq_some_iff]
    cases k <;> simp [layer]
  simp [host,eq]

def target : Slot → RootChanges.Suffix
  | .nominative => .sup .first .sg
  | .accusative => .sup .second .sg

def general (s : Slot) (k : Batch.B019.Kind) (w : Word) :=
  RootChanges.avyayaBase ⟨host k,isA w,target s,.luk⟩

def replaceAm (s : Slot) (k : Batch.B019.Kind) (w : Word) :=
  RootChanges.compoundStep ⟨host k,isA w,target s,.am⟩

-- connects: Panini.Certified.PronounScope | Panini.Certified.RootChanges | case_priority | The new compound licenses the general deletion. Only its own last vowel can displace that proposal by nominal am on the two singular slots.
theorem case_priority (s : Slot) (k : Batch.B019.Kind) (w : Word) :
    (general s k w = true ↔ k = .avyayibhava) ∧
    (replaceAm s k w = true ↔ k = .avyayibhava ∧ FinalA w) := by
  rw [general,replaceAm,RootChanges.exactAvyaya.iff_spec,RootChanges.exactCompound.iff_spec]
  cases s <;> cases k <;>
    simp [RootChanges.avyayaSpec,RootChanges.compoundSpec,target,marked,isA_iff]

/-- The window here is created only by a successful am substitution.
The general long-vowel candidate must yield to any specific contraction. -/
def merger (z : List Sandhi.Letter) :=
  Sandhi.accusative ⟨Adhya.meet z,.am,false⟩ ||
    (Sandhi.homogeneous (Adhya.meet z) &&
      !Sandhi.accusative ⟨Adhya.meet [Sandhi.basic .a],.am,false⟩)

-- connects: Panini.Certified.Sandhi | Panini.Whole.AdhyaCopy | merger_iff | The specific am prescription has a witness at this junction, so the general long substitute cannot survive.
theorem merger_iff (z : List Sandhi.Letter) :
    merger z = true ↔ z = [Sandhi.basic .a] := by
  have witness : Sandhi.accusative ⟨Adhya.meet [Sandhi.basic .a],.am,false⟩ = true :=
    (Sandhi.exactAm.iff_spec _).mpr ((Adhya.short _).mpr rfl)
  simp [merger,witness,Sandhi.exactAm.iff_spec,Adhya.short]

def vowels := [false,true].filter fun long =>
  merger [if long then Sandhi.aa else Sandhi.basic .a]

theorem vowels_eq : vowels = [false] := by
  have n : merger [Sandhi.aa] ≠ true := by rw [Ne,merger_iff]; decide
  have y : merger [Sandhi.basic .a] = true := (merger_iff _).mpr rfl
  simp [vowels,List.filter_cons,n,y]

/-- This spelling operation concerns the first member only. -/
def voiced (stop : Sound) :=
  ConsonantChoice.finalVoiced {x := stop, right := [.a], padaEnd := true, out := .d}

def leftText (l r : Word) :=
  if l.stem == "yāvat" && r.stem.toList.head? == some 'a' && voiced .t
    then "yāvad" else l.stem

theorem leftText_eq (l r : Word) :
    leftText l r = if l.stem = "yāvat" ∧ r.stem.toList.head? = some 'a'
      then "yāvad" else l.stem := by
  have h : voiced .t = true :=
    (ConsonantChoice.exactFinalVoiced.iff_spec _).mpr ⟨rfl,(ConsonantChoice.voice_iff ..).mp rfl⟩
  simp [leftText,h]

def withAm (l r : Word) (long : Bool) : Operation × String :=
  (.am, leftText l r ++ (if long then r.stem.dropRight 1 ++ "ām" else r.stem ++ "m"))

def finish (s : Slot) : Result → List (Operation × String)
  | .free _ _ => []
  | .joined k l r =>
    if general s k r then
      if replaceAm s k r then vowels.map (withAm l r)
      else [(.luk,leftText l r ++ r.stem)]
    else []

def Compound (r : Result) := ∃ a b, r = .joined .avyayibhava a b

def Endpoint (r : Result) (e : Operation) (o : String) :=
  ∃ a b, r = .joined .avyayibhava a b ∧
    ((FinalA b ∧ e = .am ∧ o = leftText a b ++ (b.stem ++ "m")) ∨
      (¬ FinalA b ∧ e = .luk ∧ o = leftText a b ++ b.stem))

-- connects: Panini.Certified.RootChanges | Panini.Certified.Sandhi | finish_iff | A successful short-a exception creates the two-vowel contact, while actual luk creates no vowel contact.
theorem finish_iff (s : Slot) (r : Result) (e : Operation) (o : String) :
    (e,o) ∈ finish s r ↔ Endpoint r e o := by
  cases r with
  | free => simp [finish,Endpoint]
  | joined k a b =>
    obtain ⟨g,m⟩ := case_priority s k b
    cases k <;> by_cases h : FinalA b <;>
      simp [finish,g,m,Endpoint,h,vowels_eq,withAm,and_assoc]

def terminal (s : Slot) : Pass Result Operation String where
  accepts := Compound
  allows := Endpoint
  run := finish s
  checked := finish_iff s
  progress := by
    intro r
    constructor
    · rintro ⟨a,b,rfl⟩
      by_cases h : FinalA b
      · exact ⟨.am,_,a,b,rfl,.inl ⟨h,rfl,rfl⟩⟩
      · exact ⟨.luk,_,a,b,rfl,.inr ⟨h,rfl,rfl⟩⟩
    · rintro ⟨_,_,a,b,h,_⟩
      exact ⟨a,b,h⟩

theorem safe (s : Slot) : initial.Feeds (terminal s) := by
  intro x _ r h
  change Ordered x r at h
  change Compound r
  rcases h with ⟨_,⟨_,rfl⟩|⟨_,rfl⟩⟩ <;> exact ⟨_,_,rfl⟩

def grammar (s : Slot) := initial.chain (terminal s) (safe s)

theorem continues (x : Input) (s : Slot) (r : Result) (h : r ∈ proposals x) :
    ∃ e o, (((),r,e),o) ∈ (grammar s).run x := by
  apply initial.continues (terminal s) (safe s)
  exact (initial.checked x () r).mpr ((formation x r).mp h)

def run (x : Input) (s : Slot) :=
  ((grammar s).run x).map (fun p => (p.1.2.2,p.2))

theorem through (x : Input) (s : Slot) (e : Operation) (o : String) :
    (e,o) ∈ run x s ↔ ∃ r, Ordered x r ∧ Endpoint r e o := by
  rw [run,List.mem_map]
  constructor
  · rintro ⟨⟨⟨⟨⟩,r,u⟩,v⟩,h,k⟩
    change (u,v) = (e,o) at k
    cases k
    exact ⟨r,((grammar s).checked ..).mp h⟩
  · rintro ⟨r,h⟩
    exact ⟨(((),r,e),o),((grammar s).checked ..).mpr h,rfl⟩

/-- A criterion stated on the original two analyses and resulting IAST
text. It refers to no intermediate derivations, rule numbers or tests. -/
def Surface (x : Input) (e : Operation) (o : String) :=
  Shared x ∧
    ((Manner x ∧ e = .am ∧ o = "yathā" ++ (x.noun.stem ++ "m")) ∨
     (Extent x ∧ e = .am ∧ o = "yāvad" ++ (x.noun.stem ++ "m")) ∨
     (Portion x ∧ e = .luk ∧ o = x.noun.stem ++ "prati"))

private theorem forward (x : Input) (h : Shared x) (e : Operation) (o : String) :
    Endpoint (first x) e o ↔
    e = .am ∧ o = leftText x.particle x.noun ++ (x.noun.stem ++ "m") := by
  simp [Endpoint,first,h.1,and_assoc]

private theorem backward (x : Input) (h : Shared x) (p : Portion x)
    (e : Operation) (o : String) :
    Endpoint (last x) e o ↔ e = .luk ∧ o = x.noun.stem ++ "prati" := by
  have hn : x.noun.stem ≠ "yāvat" := by
    intro k
    have t := (isA_iff _).mpr h.1
    rw [isA,k] at t
    exact (by decide : ("yāvat".toList.getLast? == some 'a') ≠ true) t
  have hp : ¬ FinalA x.particle := by
    rw [← isA_iff,isA,p.1]
    decide
  simp [Endpoint,last,hp,leftText_eq,hn,p.1,and_assoc]

-- connects: Panini.Certified.CompoundClass | Panini.Certified.RootChanges | complete | With the same external singular, quantity or manner places the a-stem last and supplies am. The small-amount reading moves prati to the right and loses the ending.
-- connects: Panini.Certified.CompoundClass | Panini.Certified.ConsonantChoice | complete | The bounded-extent construction puts pada-final t before the initial a of the noun, giving d in the realized compound.
theorem complete (x : Input) (s : Slot) (e : Operation) (o : String) :
    (e,o) ∈ run x s ↔ Surface x e o := by
  rw [through]
  constructor
  · rintro ⟨_,⟨h,⟨m|a,rfl⟩|⟨p,rfl⟩⟩,t⟩
    · refine ⟨h,.inl ⟨m,?_⟩⟩
      simpa [leftText_eq,m.2.1] using (forward x h e o).mp t
    · refine ⟨h,.inr (.inl ⟨a,?_⟩)⟩
      simpa only [leftText_eq,a.2.1,a.1,and_self,if_true] using (forward x h e o).mp t
    · exact ⟨h,.inr (.inr ⟨p,(backward x h p e o).mp t⟩)⟩
  · rintro ⟨h,⟨m,t⟩|⟨a,t⟩|⟨p,t⟩⟩
    · refine ⟨first x,⟨h,.inl ⟨.inl m,rfl⟩⟩,(forward x h e o).mpr ?_⟩
      simpa [leftText_eq,m.2.1] using t
    · refine ⟨first x,⟨h,.inl ⟨.inr a,rfl⟩⟩,(forward x h e o).mpr ?_⟩
      simpa only [leftText_eq,a.2.1,a.1,and_self,if_true] using t
    · exact ⟨last x,⟨h,.inr ⟨p,rfl⟩⟩,(backward x h p e o).mpr t⟩

theorem progress (x : Input) (s : Slot) :
    Domain x ↔ ∃ e o, (e,o) ∈ run x s := by
  constructor
  · rintro ⟨h,m|a|p⟩
    · exact ⟨.am,_,(complete ..).mpr ⟨h,.inl ⟨m,rfl,rfl⟩⟩⟩
    · exact ⟨.am,_,(complete ..).mpr ⟨h,.inr (.inl ⟨a,rfl,rfl⟩)⟩⟩
    · exact ⟨.luk,_,(complete ..).mpr ⟨h,.inr (.inr ⟨p,rfl,rfl⟩)⟩⟩
  · rintro ⟨e,o,t⟩
    rcases (complete ..).mp t with ⟨h,⟨m,_⟩|⟨a,_⟩|⟨p,_⟩⟩
    · exact ⟨h,.inl m⟩
    · exact ⟨h,.inr (.inl a)⟩
    · exact ⟨h,.inr (.inr p)⟩

/-- A fixed chain of two passes, each with finite scans and no recursive
return to the proposal step. At most one path survives either pass. -/
theorem bound (x : Input) (s : Slot) : (run x s).length ≤ 1 := by
  have one (r : Result) : (finish s r).length ≤ 1 := by
    cases r with
    | free => exact Nat.zero_le _
    | joined k a b =>
      simp only [finish,vowels_eq]
      split
      · split <;> simp
      · simp
  have paths : (run x s).length = ((proposals x).flatMap (finish s)).length := by
    simp [run,grammar,Pass.chain,initial,terminal,List.flatMap_map,
      Function.comp_def,List.length_flatMap,List.map_map]
  rw [paths]
  unfold proposals
  split
  · split
    · simpa using one (first x)
    · split
      · simpa using one (last x)
      · simp
  · simp

private def sample (p n : String) (r : CompoundClass.Sense) : Input :=
  ⟨⟨2,p,.sup 0⟩,⟨7,n,.sup 15⟩,⟨[],["yāvat","yathā","prati"]⟩,[(7,2)],r⟩

private def vessels := sample "yāvat" "amatra" .definiteQuantity
private def greens := sample "prati" "śāka" .smallAmount
private def elders := sample "yathā" "vṛddha" .other

/-- Commentary headwords, with controlled underlying support slots. -/
theorem witnesses :
    run vessels .nominative = [(.am,"yāvadamatram")] ∧
    run elders .accusative = [(.am,"yathāvṛddham")] ∧
    run greens .nominative = [(.luk,"śākaprati")] ∧
    run (sample "prati" "sūpa" .smallAmount) .accusative = [(.luk,"sūpaprati")] := by
  decide

/-- Same nominal token, same lexicon and same external su. Only the
particle and its reading change. The second combination is a formal
control, with no claim of an attestation for that combination. -/
theorem order_contrast :
    run vessels .nominative = [(.am,"yāvadamatram")] ∧
    run {vessels with particle := greens.particle, sense := .smallAmount} .nominative =
      [(.luk,"amatraprati")] := by decide

theorem rejects :
    run {vessels with sense := .other} .nominative = [] ∧
    run {elders with sense := .resemblance} .accusative = [] ∧
    run {greens with sense := .facing} .nominative = [] ∧
    run {greens with links := [(7,3)]} .nominative = [] ∧
    run {greens with lex := ⟨[],["yāvat"]⟩} .nominative = [] ∧
    run {greens with noun := {greens.noun with ending := .ting 0}} .nominative = [] ∧
    (.am,"yāvadamatrām") ∉ run vessels .nominative ∧
    (.am,"pratiśākam") ∉ run greens .nominative := by decide

end Panini.Whole.MeasureJoin
