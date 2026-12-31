import Panini.Whole.Pass
import Panini.Whole.FirstKrt
import Panini.Certified.Nonfinite
import Panini.Certified.VerbAlternation
import Panini.Certified.Absolutives
import Panini.Certified.ItMarkers

/-!
# Vedic infinitives, from the governing construction to the graded radical

One analysed upapada or a directional temporal landmark, with arbitrary
event IDs and a finite list of relations. The action reading and register
are supplied. A landmark must link two different occurrences. Sources
for the four direct grants and lexical examples, Kāśikā and Nyāsa:
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.12.htm
  distinguishes verbal śak and explicitly motivates ṇ and k by grade.
  Follow Nyāsa's apa-lup, without importing a present-class nasal.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.13.htm
  takes the word īśvara. The two choices now have different residues.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.17.htm
  restrict the two landmark suffixes to different lexical groups.

Six normalized entries. Of the eight roots at 16 only iṇ and hu are
in the lexicon. Both roots at 17 are included. The cross-product with
the two upapadas gives structural predictions, without claiming textual
attestation. This extends the existing marker analysis of ṇamul to its
homophonous competitor kamul under śak, and contrasts both with the
landmark construction. There is no finite mood selection or linked loṭ.
Keep the ordinary 3.4.114 designation and effective markers. Exclude
alternative classification at 3.4.117, independent suffix grants, special
stem treatments and changes to the given preverb analysis. Output is a
segmented grade calculation. It keeps the bare suffix residue separate
from the radical and leaves iṭ, later contact, accent and pause unresolved.
Preverb lemmas use IAST. Radical and residue use SLP1.

Grade precedence follows Nyāsa on 7.2.115, including the overlap with guṇa.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.117.htm
-/

namespace Panini.Whole.LinkedTime
open Batch Certified Derivation
open B008 (Phone oral)

inductive Base where
  | bhaj | lup | go | hu | srp | trd
  deriving DecidableEq

def root : Base → Nonfinite.Root
  | .bhaj => .other 1
  | .lup => .other 2
  | .go => .inGo
  | .hu => .hu
  | .srp => .srp
  | .trd => .trd

def pre : Base → List String
  | .bhaj | .srp => ["vi"]
  | .lup => ["apa"]
  | .go => ["ud"]
  | .hu => []
  | .trd => ["ā"]

inductive Setting where
  | word (companion : Nonfinite.Companion)
  | landmark (event principal : Nat) (links : List (Nat × Nat))

structure Frame where
  base : Base
  setting : Setting
  vedic : Bool := true
  sense : Nonfinite.Meaning := .action

inductive Ending where
  | namul | kamul | tosun | kasun
  deriving DecidableEq

def name : Ending → Nonfinite.Suffix
  | .namul => .namul
  | .kamul => .kamul
  | .tosun => .tosun
  | .kasun => .kasun

def proposal (x : Frame) (a : Ending) : Nonfinite.Input :=
  let b : Nonfinite.Input :=
    {pre := pre x.base, root := root x.base, sense := x.sense, out := .defer}
  {b with out := .build (Nonfinite.attach b (name a))}

theorem takes_iff (x : Frame) (a : Ending) (s : Nonfinite.Suffix) :
    Nonfinite.Takes (proposal x a) s ↔ name a = s := by
  simp [Nonfinite.Takes,Nonfinite.Form,proposal,Nonfinite.attach,List.append_assoc]

def atWord (x : Frame) (a : Ending) (c : Nonfinite.Companion) : Nonfinite.Veda :=
  {i := proposal x a, vedic := x.vedic, companion := c}

def atTime (x : Frame) (a : Ending) (e p : Nat) (ls : List (Nat × Nat)) :
    Nonfinite.Veda :=
  {i := proposal x a, vedic := x.vedic, event := e, principal := p, landmarks := ls}

def eligible (x : Frame) (a : Ending) : Bool :=
  match x.setting with
  | .word c =>
    let q := atWord x a c
    Nonfinite.ability q || Nonfinite.lord q
  | .landmark e p ls =>
    let q := atTime x a e p ls
    e != p && (Nonfinite.mark q Nonfinite.eight .tosun ||
      Nonfinite.mark q [.srp,.trd] .kasun)

def PairA (a : Ending) := a = .namul ∨ a = .kamul
def PairB (a : Ending) := a = .tosun ∨ a = .kasun
def First (b : Base) := b = .go ∨ b = .hu
def Second (b : Base) := b = .srp ∨ b = .trd

def License (x : Frame) (a : Ending) :=
  x.vedic = true ∧ x.sense = .action ∧
  match x.setting with
  | .word c => (c = .shaknoti ∧ PairA a) ∨ (c = .noun "īśvara" ∧ PairB a)
  | .landmark e p ls => e ≠ p ∧ (e,p) ∈ ls ∧
    ((First x.base ∧ a = .tosun) ∨ (Second x.base ∧ a = .kasun))

def Domain (x : Frame) :=
  x.vedic = true ∧ x.sense = .action ∧
  match x.setting with
  | .word c => c = .shaknoti ∨ c = .noun "īśvara"
  | .landmark e p ls => e ≠ p ∧ (e,p) ∈ ls ∧ (First x.base ∨ Second x.base)

private theorem word_iff (x : Frame) (a : Ending) (c : Nonfinite.Companion) :
    Nonfinite.ability (atWord x a c) = true ↔
    x.vedic = true ∧ c = .shaknoti ∧ x.sense = .action ∧ PairA a := by
  rw [Nonfinite.exactAbility.iff_spec]
  simp only [Nonfinite.AbilitySpec,atWord,takes_iff]
  cases a <;> simp [PairA,name,proposal]

private theorem lord_iff (x : Frame) (a : Ending) (c : Nonfinite.Companion) :
    Nonfinite.lord (atWord x a c) = true ↔
    x.vedic = true ∧ c = .noun "īśvara" ∧ x.sense = .action ∧ PairB a := by
  rw [Nonfinite.exactLord.iff_spec]
  simp only [Nonfinite.LordSpec,atWord,takes_iff]
  cases a <;> simp [PairB,name,proposal]

private theorem limit_iff (x : Frame) (a : Ending) (e p : Nat) (ls : List (Nat × Nat)) :
    Nonfinite.mark (atTime x a e p ls) Nonfinite.eight .tosun = true ↔
    First x.base ∧ x.vedic = true ∧ (e,p) ∈ ls ∧ x.sense = .action ∧ a = .tosun := by
  have h := (Nonfinite.exactLimit.iff_spec (atTime x a e p ls))
  simp only [Nonfinite.LimitSpec,Nonfinite.Marks,atTime,takes_iff] at h
  apply h.trans
  cases hb : x.base <;> cases a <;> simp [proposal,hb,First,name,root]

private theorem two_iff (x : Frame) (a : Ending) (e p : Nat) (ls : List (Nat × Nat)) :
    Nonfinite.mark (atTime x a e p ls) [.srp,.trd] .kasun = true ↔
    Second x.base ∧ x.vedic = true ∧ (e,p) ∈ ls ∧ x.sense = .action ∧ a = .kasun := by
  have h := (Nonfinite.exactTwo.iff_spec (atTime x a e p ls))
  simp only [Nonfinite.TwoSpec,Nonfinite.Marks,atTime,takes_iff] at h
  apply h.trans
  cases hb : x.base <;> cases a <;> simp [proposal,hb,Second,name,root]

theorem eligible_iff (x : Frame) (a : Ending) : eligible x a = true ↔ License x a := by
  cases h : x.setting with
  | word c =>
    simp only [eligible,License,h,Bool.or_eq_true,word_iff,lord_iff]
    simp [and_or_left,and_assoc,and_left_comm,and_comm]
  | landmark e p ls =>
    simp only [eligible,License,h,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,
      limit_iff,two_iff]
    simp [and_or_left,and_assoc,and_left_comm,and_comm]

def pool (x : Frame) : List Ending :=
  match x.setting with
  | .word .shaknoti => [.namul,.kamul]
  | _ => [.tosun,.kasun]

def choices (x : Frame) := (pool x).filter (eligible x)

theorem choices_iff (x : Frame) (a : Ending) : a ∈ choices x ↔ License x a := by
  rw [choices,List.mem_filter,eligible_iff]
  refine and_iff_right_of_imp ?_
  intro h
  obtain ⟨_,_,h⟩ := h
  cases e : x.setting with
  | word c =>
    simp only [e] at h
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · simpa [pool,e,PairA] using h
    · simpa [pool,e,PairB] using h
  | landmark i p ls =>
    simp only [e] at h
    rcases h with ⟨_,_,⟨_,rfl⟩ | ⟨_,rfl⟩⟩ <;> simp [pool,e]

theorem domain_iff (x : Frame) : Domain x ↔ ∃ a, License x a := by
  unfold Domain License
  cases x.setting with
  | word c =>
    constructor
    · rintro ⟨v,s,h|h⟩
      · exact ⟨.namul,v,s,.inl ⟨h,.inl rfl⟩⟩
      · exact ⟨.tosun,v,s,.inr ⟨h,.inl rfl⟩⟩
    · rintro ⟨_,v,s,⟨h,_⟩|⟨h,_⟩⟩
      · exact ⟨v,s,.inl h⟩
      · exact ⟨v,s,.inr h⟩
  | landmark e p ls =>
    constructor
    · rintro ⟨v,s,d,l,h|h⟩
      · exact ⟨.tosun,v,s,d,l,.inl ⟨h,rfl⟩⟩
      · exact ⟨.kasun,v,s,d,l,.inr ⟨h,rfl⟩⟩
    · rintro ⟨_,v,s,d,l,⟨h,_⟩|⟨h,_⟩⟩
      · exact ⟨v,s,d,l,.inl h⟩
      · exact ⟨v,s,d,l,.inr h⟩

structure Packet where
  base : Base
  ending : Ending
  deriving DecidableEq

def issue : Pass Frame Unit Packet where
  accepts := Domain
  allows x _ m := m.base = x.base ∧ License x m.ending
  run x := (choices x).map fun a => ((),⟨x.base,a⟩)
  checked := by
    rintro x ⟨⟩ ⟨b,a⟩
    simp only [List.mem_map,choices_iff,Prod.mk.injEq,Packet.mk.injEq,true_and]
    constructor
    · rintro ⟨_,h,rfl,rfl⟩
      exact ⟨rfl,h⟩
    · rintro ⟨rfl,h⟩
      exact ⟨a,h,rfl,rfl⟩
  progress := by
    intro x
    rw [domain_iff]
    constructor
    · rintro ⟨a,h⟩
      exact ⟨(),⟨x.base,a⟩,rfl,h⟩
    · rintro ⟨_,m,_,h⟩
      exact ⟨m.ending,h⟩

/- Retain the original marker log through grading. The two -am
branches differ in the first event even after deletion. -/
def dn : Phone := .c (.stop .dental .nasal)

def teaching : Ending → List Phone
  | .namul => Bhuj.teaching .namul
  | .kamul => [Bhuj.ka,oral .a,Bhuj.ma,Bhuj.nasalU,.c .l]
  | .tosun => [Eti.t,oral .o,.c .s,Bhuj.nasalU,dn]
  | .kasun => [Bhuj.ka,oral .a,.c .s,Bhuj.nasalU,dn]

def blocks : Ending → List ItMarkers.Block
  | .namul => Bhuj.blocks .namul
  | .kamul => [.it Bhuj.ka [],.sound (oral .a),.sound Bhuj.ma,.it Bhuj.nasalU [],.it (.c .l) []]
  | .tosun => [.sound Eti.t,.sound (oral .o),.sound (.c .s),.it Bhuj.nasalU [],.it dn []]
  | .kasun => [.it Bhuj.ka [],.sound (oral .a),.sound (.c .s),.it Bhuj.nasalU [],.it dn []]

def log (a : Ending) := Markers.parse (.affix false false) (teaching a)
def audible (a : Ending) := Markers.audible (log a)

def key : Markers.Event → Option Char
  | .finalIt (.stop .dental .nasal) => some 'n'
  | e => Bhuj.key e

def designation (a : Ending) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := (log a).filterMap key,
   out := [.ardhadhatuka]}

def suffix (a : Ending) : VerbAlternation.Suffix :=
  {cls := if Absolutives.assigns (designation a) .ardhadhatuka then .ardha else .other
   marks := (Markers.deleted (log a)).filterMap FirstKrt.gradeMark
   text := (Markers.spell (audible a)).toList}

abbrev Text := List Char

def residue : Ending → Text
  | .namul | .kamul => ['a','m']
  | .tosun => ['t','o','s']
  | .kasun => ['a','s']

def history : Ending → List VerbAlternation.Mark
  | .namul => [.nn]
  | .kamul | .kasun => [.k]
  | .tosun => []

def Parsed (a : Ending) :=
  Markers.source (log a) = teaching a ∧
  ItMarkers.deletionSpec ⟨blocks a,audible a⟩ ∧
  Absolutives.RemainderSpec (designation a) ∧
  (suffix a).cls = .ardha ∧ (suffix a).marks = history a ∧ (suffix a).text = residue a

theorem parsed (a : Ending) : Parsed a := by
  refine ⟨(Markers.accounting _ _).1,(ItMarkers.exactDeletion.iff_spec _).mp ?_,
    (Absolutives.exactRemainder.iff_spec _).mp ?_,?_,?_,?_⟩
  all_goals cases a <;> rfl

def left : Base → Text
  | .bhaj => ['B'] | .lup => ['l'] | .go => []
  | .hu => ['h'] | .srp => ['s'] | .trd => ['t']

def vowel : Base → Char
  | .bhaj => 'a' | .lup | .hu => 'u' | .go => 'i' | .srp | .trd => 'f'

def right : Base → Text
  | .bhaj => ['j'] | .lup | .srp => ['p'] | .go | .hu => [] | .trd => ['d']

def fill (b : Base) (middle : Text) := left b ++ middle ++ right b
def bare (b : Base) := fill b [vowel b]
def raised (b : Base) := fill b (VerbAlternation.vrddhi (vowel b))
def graded (b : Base) := fill b (B175.guna (vowel b))

def site (m : Packet) (w : Text) : VerbAlternation.Site :=
  {left := left m.base,trial := vowel m.base,right := right m.base,
   a := suffix m.ending,out := w}

def high (m : Packet) :=
  let q := site m (raised m.base)
  VerbAlternation.lastRun q || VerbAlternation.penultRun q

def mid (m : Packet) :=
  let q := site m (graded m.base)
  VerbAlternation.regularRun q || VerbAlternation.internalRun q

inductive Grade where
  | vrddhi | guna | unchanged
  deriving DecidableEq

def select (m : Packet) : Grade :=
  if high m then .vrddhi else if mid m then .guna else .unchanged

def stem (b : Base) : Grade → Text
  | .vrddhi => raised b
  | .guna => graded b
  | .unchanged => bare b

/- Quantify over *any* competing spelling in the specification.
It is not enough to reject the proposed guṇa as a vṛddhi. -/
def Strong (m : Packet) (w : Text) :=
  VerbAlternation.Last (site m w) ∨ VerbAlternation.Penult (site m w)

def Normal (m : Packet) (w : Text) :=
  VerbAlternation.Regular (site m w) ∨ VerbAlternation.Internal (site m w)

def Wins (m : Packet) (g : Grade) (w : Text) :=
  (g = .vrddhi ∧ Strong m w) ∨
  (¬(∃ z, Strong m z) ∧
    ((g = .guna ∧ Normal m w) ∨
     (g = .unchanged ∧ ¬(∃ z, Normal m z) ∧ w = bare m.base)))

theorem strong_iff (m : Packet) (w : Text) :
    Strong m w ↔ high m = true ∧ w = raised m.base := by
  unfold Strong
  rw [← VerbAlternation.exactLast.iff_spec,← VerbAlternation.exactPenult.iff_spec]
  have only : (VerbAlternation.lastRun (site m w) = true ∨
      VerbAlternation.penultRun (site m w) = true) → w = raised m.base := by
    simp only [VerbAlternation.lastRun,VerbAlternation.penultRun,VerbAlternation.raiseSite,
      Bool.and_eq_true,beq_iff_eq]
    rintro (⟨_,_,h⟩ | ⟨_,h⟩) <;> exact h
  rw [high,Bool.or_eq_true]
  constructor
  · intro h
    have e := only h
    exact ⟨e ▸ h,e⟩
  · rintro ⟨h,rfl⟩
    exact h

theorem normal_iff (m : Packet) (w : Text) :
    Normal m w ↔ mid m = true ∧ w = graded m.base := by
  unfold Normal
  rw [← VerbAlternation.exactRegular.iff_spec,← VerbAlternation.exactInternal.iff_spec]
  have only : (VerbAlternation.regularRun (site m w) = true ∨
      VerbAlternation.internalRun (site m w) = true) → w = graded m.base := by
    simp only [VerbAlternation.regularRun,VerbAlternation.internalRun,VerbAlternation.applyGrade,
      Bool.and_eq_true,beq_iff_eq]
    rintro (⟨_,_,h⟩ | ⟨_,_,h⟩) <;> exact h
  rw [mid,Bool.or_eq_true]
  constructor
  · intro h
    have e := only h
    exact ⟨e ▸ h,e⟩
  · rintro ⟨h,rfl⟩
    exact h

theorem grade_iff (m : Packet) (g : Grade) (w : Text) :
    Wins m g w ↔ g = select m ∧ w = stem m.base (select m) := by
  cases h : high m <;> cases k : mid m <;>
    simp [Wins,strong_iff,normal_iff,select,h,k,stem]

structure Segment where
  preverbs : List String
  radical : Text
  ending : Text
  deriving DecidableEq

def realize (m : Packet) : Segment :=
  ⟨pre m.base,stem m.base (select m),(suffix m.ending).text⟩

def Realization (m : Packet) (g : Grade) (o : Segment) :=
  Parsed m.ending ∧ o.preverbs = pre m.base ∧ o.ending = residue m.ending ∧
    Wins m g o.radical

theorem realization_iff (m : Packet) (g : Grade) (o : Segment) :
    Realization m g o ↔ g = select m ∧ o = realize m := by
  have h := (parsed m.ending).2.2.2.2.2
  cases o
  simp [Realization,parsed,grade_iff,realize,h,and_left_comm,and_comm,and_assoc]

def realizePass : Pass Packet Grade Segment where
  accepts _ := True
  allows := Realization
  run m := [(select m,realize m)]
  checked := by
    intro m g o
    simp [realization_iff]
  progress := by
    intro m
    exact iff_of_true trivial ⟨select m,realize m,(realization_iff _ _ _).mpr ⟨rfl,rfl⟩⟩

theorem feeds : issue.Feeds realizePass := by
  intro _ _ _ _
  trivial

def grammar := issue.chain realizePass feeds

def History (x : Frame) (m : Packet) (g : Grade) (o : Segment) :=
  m.base = x.base ∧ License x m.ending ∧ Realization m g o

-- connects: Panini.Certified.Nonfinite | Panini.Certified.VerbAlternation | trace_iff | Each contextual grant contributes its own deleted markers to the competing final and penultimate grades.
theorem trace_iff (x : Frame) (m : Packet) (g : Grade) (o : Segment) :
    (((),m,g),o) ∈ grammar.run x ↔ History x m g o := by
  rw [grammar.checked]
  exact and_assoc

def Derives (x : Frame) (o : Segment) := ∃ a g, License x a ∧ Realization ⟨x.base,a⟩ g o

theorem outputs_iff (x : Frame) (o : Segment) : o ∈ grammar.outputs x ↔ Derives x o := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨_,⟨b,a⟩,g⟩,⟨h,ha⟩,hg⟩
    change b = x.base at h
    subst b
    exact ⟨a,g,ha,hg⟩
  · rintro ⟨a,g,h,k⟩
    exact ⟨((),⟨x.base,a⟩,g),⟨rfl,h⟩,k⟩

theorem continues (x : Frame) (a : Ending) (h : License x a) :
    ∃ g o, (((),⟨x.base,a⟩,g),o) ∈ grammar.run x :=
  Pass.continues issue realizePass feeds
    ((issue.checked x () ⟨x.base,a⟩).mpr ⟨rfl,h⟩)

theorem progress (x : Frame) : Domain x ↔ ∃ o, o ∈ grammar.outputs x := by
  rw [domain_iff]
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨g,o,hgo⟩ := continues x a h
    exact ⟨o,(outputs_iff _ _).mpr ⟨a,g,h,((trace_iff _ _ _ _).mp hgo).2.2⟩⟩
  · rintro ⟨o,h⟩
    obtain ⟨a,_,ha,_⟩ := (outputs_iff x o).mp h
    exact ⟨a,ha⟩

/-- Two candidates, at most four finite scans of the given links,
then exactly one nonrecursive marker and grade pass per surviving suffix. -/
theorem bound (x : Frame) : (grammar.outputs x).length ≤ 2 := by
  have h : (pool x).length = 2 := by
    unfold pool
    split <;> rfl
  have k : (choices x).length ≤ 2 := by
    rw [← h]
    exact List.length_filter_le _ _
  have count (xs : List Ending) : (xs.map fun _ => (1 : Nat)).sum = xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih,Nat.add_comm]
  rw [grammar,Pass.outputs_chain]
  simpa [Pass.outputs,issue,realizePass,List.flatMap_map,Function.comp_def,count] using k

def ability (b : Base) : Frame := {base := b,setting := .word .shaknoti}
def lord (b : Base) : Frame := {base := b,setting := .word (.noun "īśvara")}
def timed (b : Base) : Frame :=
  {base := b,setting := .landmark 7 2 [(8,7),(7,2)]}

/-- In this lexicon the surface of the suffix alone always loses the
ability distinction. The radical still discriminates the alternatives. -/
theorem contrast (b : Base) :
    grammar.outputs (ability b) = [realize ⟨b,.namul⟩,realize ⟨b,.kamul⟩] ∧
    (realize ⟨b,.namul⟩).ending = (realize ⟨b,.kamul⟩).ending ∧
    (realize ⟨b,.namul⟩).radical ≠ (realize ⟨b,.kamul⟩).radical := by
  cases b <;> exact ⟨rfl,rfl,by decide⟩

/-- The same final vowel has a guṇa proposal even on the ṇamul branch.
The stronger proposal prevents it from being the emitted grade. -/
theorem priority :
    Normal ⟨.hu,.namul⟩ ['h','o'] ∧
    ¬ Wins ⟨.hu,.namul⟩ .guna ['h','o'] ∧
    Wins ⟨.hu,.namul⟩ .vrddhi ['h','O'] ∧
    Wins ⟨.hu,.tosun⟩ .guna ['h','o'] := by
  rw [normal_iff,grade_iff,grade_iff,grade_iff]
  decide

theorem examples :
    grammar.outputs (ability .bhaj) =
      [⟨["vi"],"BAj".toList,"am".toList⟩,⟨["vi"],"Baj".toList,"am".toList⟩] ∧
    grammar.outputs (ability .lup) =
      [⟨["apa"],"lop".toList,"am".toList⟩,⟨["apa"],"lup".toList,"am".toList⟩] ∧
    grammar.outputs (lord .trd) =
      [⟨["ā"],"tard".toList,"tos".toList⟩,⟨["ā"],"tfd".toList,"as".toList⟩] ∧
    grammar.outputs (timed .trd) = [⟨["ā"],"tfd".toList,"as".toList⟩] ∧
    grammar.outputs (timed .go) = [⟨["ud"],['e'],"tos".toList⟩] ∧
    grammar.outputs (timed .srp) = [⟨["vi"],"sfp".toList,"as".toList⟩] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {(ability .bhaj) with setting := .word (.noun "śak")} = [] ∧
    grammar.outputs {(ability .lup) with vedic := false} = [] ∧
    grammar.outputs {(lord .trd) with sense := .krtyaObject} = [] ∧
    grammar.outputs {(timed .go) with setting := .landmark 7 2 [(2,7)]} = [] ∧
    grammar.outputs {(timed .srp) with setting := .landmark 7 7 [(7,7)]} = [] ∧
    grammar.outputs (timed .bhaj) = [] ∧
    (⟨["ā"],"tard".toList,"as".toList⟩ : Segment) ∉ grammar.outputs (timed .trd) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide⟩

end Panini.Whole.LinkedTime
