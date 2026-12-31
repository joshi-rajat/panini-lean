import Panini.Certified.StemOptions
import Panini.Certified.Technical
import Panini.Whole.FamilyWomen
import Panini.Whole.Nominal

/-!
# A seer's descendants from a genitive to the inflected word

Kāśikā on 4.1.114 gives aṇ over iñ and names Vasiṣṭha and Viśvāmitra.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.114.htm
Kāśikā on 2.4.65 supplies the three short-a sources, their suffix and
their plurals. Bālamanoramā there explicitly cancels initial vṛddhi.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.65.htm
Nyāsa on 2.4.62 takes plurality as reference to many. We count the
distinct individuals denoted by the descendant head before inflection.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.62.htm
For the aṅga restriction on the effect of an absent suffix see
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.63.htm

Scope is a single elected gotra formation from one of four sage lexemes
in the indicated senses. Viśvāmitra takes the same sage suffix but lies
outside the loss list. The individual IDs in a supplied roster are
distinct witnesses for the head's denotation. The caller supplies the
genitive analysis, rank and case. We restrict to masculine derivatives,
no prospective second derivative, no coordination or outside possessor.
Foreign plurality is tested below, but cannot feed simple inflection.
The four derivatives use the ordinary short-a paradigm of Whole.Nominal
in its seven non-address cases at pause. No general lexical recognition,
other gotras, accent, Vedic alternatives or external junction.
-/

namespace Panini.Whole.LineageLoss

open Panini.Certified FamilyNames
open Panini.Batch.B063 (Case)

structure Input where
  family : Family
  members : List Nat
  counted : Nat
  cas : Case

def Lex (s : String) :=
  s = "kutsa" ∨ s = "vasiṣṭha" ∨ s = "gotama" ∨ s = "viśvāmitra"

def Scope (x : Input) : Prop :=
  Lex x.family.stem ∧ Descent x.family.toFrame ∧ x.family.grade = .gotra ∧
  x.family.history = [] ∧ x.family.feminine = false ∧ x.counted = x.family.head ∧
  x.members.Nodup ∧ 0 < x.members.length

def sages := ["kutsa","vasiṣṭha","gotama","viśvāmitra"]

def source (f : Family) : Origin := ⟨f,sages.contains f.stem,.other⟩

/-- 4.1.93 admits the first slot only. Test the actual aṇ proposal for
this source, excluding a deferral of the genitive construction. -/
def awardAn (x : Input) :=
  route .gotra ⟨x.family,[.gotra]⟩ &&
    originStep ⟨source x.family,attach x.family .«aṇ»⟩

theorem award_iff (x : Input) :
    awardAn x = true ↔ Lex x.family.stem ∧ Descent x.family.toFrame ∧
      x.family.grade = .gotra ∧ x.family.history = [] := by
  simp only [awardAn,Bool.and_eq_true,exactOne.iff_spec,exactOrigin.iff_spec,
    oneGotra,originReading,SageOrClan,Offer,source]
  simp [sages,Lex]
  constructor
  · rintro ⟨⟨a,b,c⟩,_,d⟩
    exact ⟨d,a,b,c⟩
  · rintro ⟨d,a,b,c⟩
    exact ⟨⟨a,b,c⟩,⟨a,.inr (.inr (.inl ⟨b,c⟩))⟩,d⟩

def licensed (x : Input) :=
  awardAn x && !x.family.feminine && x.counted == x.family.head &&
    decide x.members.Nodup && decide (0 < x.members.length)

theorem licensed_iff (x : Input) : licensed x = true ↔ Scope x := by
  simp [licensed,award_iff,Scope,and_assoc]

/-- Here iñ always has a genuine short-a claim. It cannot remain as a
second suffix choice even when aṇ itself will be lost. -/
theorem priority {x : Input} (h : Scope x) :
    shortA ⟨x.family,attach x.family .«iñ»⟩ = true ∧
    compareOrigin ⟨source x.family,attach x.family .«iñ»⟩ = false := by
  obtain ⟨lex,desc,grade,old,_⟩ := h
  have mem : sages.contains x.family.stem = true := by simpa [sages,Lex] using lex
  constructor
  · rw [exactShortA.iff_spec]
    refine ⟨⟨desc,.inr (.inr (.inl ⟨grade,old⟩))⟩,?_,.inr rfl⟩
    rcases lex with e|e|e|e <;> rw [e]
    · exact ⟨"kuts".toList,rfl⟩
    · exact ⟨"vasiṣṭh".toList,rfl⟩
    · exact ⟨"gotam".toList,rfl⟩
    · exact ⟨"viśvāmitr".toList,rfl⟩
  · rw [← Bool.not_eq_true]
    intro h
    exact ((shortSurvival (source x.family)).mp h).2.2 (.inl mem)

def key (s : String) : String :=
  if s == "kutsa" then "कुत्स" else if s == "vasiṣṭha" then "वसिष्ठ"
  else if s == "gotama" then "गोतम" else if s == "viśvāmitra" then "विश्वामित्र" else ""

def listed (s : String) : Prop :=
  s = "kutsa" ∨ s = "vasiṣṭha" ∨ s = "gotama"

def lossSite (x : Input) : StemOptions.Family :=
  {left := [x.family.stem], token := "aṇ", result := (.luk,[x.family.stem])
   number := x.members.length, counted := x.counted, suffixReferent := x.family.head
   gender := if x.family.feminine then .fem else .masc
   key := key x.family.stem, meaning := .gotra}

def drops (x : Input) := StemOptions.seerRun (lossSite x)

/-- This equivalence is before excluding an outside referent or female
descendants from the ordinary masculine inflector. -/
theorem drops_iff (x : Input) (h : Lex x.family.stem) :
    drops x = true ↔ 3 ≤ x.members.length ∧ x.family.head = x.counted ∧
      x.family.feminine = false ∧ listed x.family.stem := by
  have names :
      (key x.family.stem = "अत्रि" ∨ key x.family.stem = "भृगु" ∨
       key x.family.stem = "कुत्स" ∨ key x.family.stem = "वसिष्ठ" ∨
       key x.family.stem = "गोतम" ∨ key x.family.stem = "अङ्गिरस्") ↔
       listed x.family.stem := by
    rcases h with e|e|e|e <;> rw [e] <;> unfold listed <;> decide
  rw [drops, StemOptions.exactSeers.iff_spec]
  cases e : x.family.feminine <;>
    simp [StemOptions.SeerLoss,StemOptions.Gotra,StemOptions.Several,StemOptions.Removed,
      StemOptions.Veto,lossSite,e,names,and_assoc]

def PluralLoss (x : Input) := 3 ≤ x.members.length ∧ listed x.family.stem

theorem decision {x : Input} (h : Scope x) : drops x = true ↔ PluralLoss x := by
  rw [drops_iff x h.1]
  obtain ⟨_,_,_,_,male,owner,_⟩ := h
  simp [male,owner,PluralLoss]

/-- After marker interpretation aṇ has exponent a. The single slot is
indexed by its source occurrence, with no unremoved flank. The test
concerns the effect on the aṅga, not the existence of the descendant. -/
def gradeTest (id : Nat) (lost : Bool) : Technical.Test :=
  let event : Technical.Event :=
    ⟨some (.affix id [] [],⟨.a,[]⟩),if lost then [] else [[.a]],
      if lost then .named .luk else .plain⟩
  ⟨event,.suffix [id],.anga,id⟩

theorem grade_blocked (id : Nat) (d : Bool) :
    Technical.prevent (gradeTest id d) = true ↔ d = true := by
  rw [Technical.exactBlocking.iff_spec]
  cases d <;> simp [Technical.blocked,Technical.evidence,Technical.forbidden,
    Technical.whole,← Technical.silent_iff,gradeTest]

def effective (x : Input) (d : Bool) :=
  if Technical.prevent (gradeTest x.family.source d) then x.family.stem
  else FamilyWomen.stem x.family.stem .an

/-- The independent spellings are fixed only for this small lexicon.
The implementation uses first-vowel strengthening and the aṇ exponent. -/
def Raised (s t : String) : Prop :=
  (s = "kutsa" ∧ t = "kautsa") ∨ (s = "vasiṣṭha" ∧ t = "vāsiṣṭha") ∨
  (s = "gotama" ∧ t = "gautama") ∨ (s = "viśvāmitra" ∧ t = "vaiśvāmitra")

theorem raised_iff {s : String} (h : Lex s) (t : String) :
    t = FamilyWomen.stem s .an ↔ Raised s t := by
  rcases h with rfl|rfl|rfl|rfl <;> simp [Raised] <;> rfl

def ReadingOf (s : String) (d : Bool) (t : String) : Prop :=
  (d = true ∧ t = s) ∨ (d = false ∧ Raised s t)

theorem effective_iff {x : Input} (h : Lex x.family.stem) (d : Bool) (s : String) :
    s = effective x d ↔ ReadingOf x.family.stem d s := by
  cases d <;> simp [effective,grade_blocked,ReadingOf,raised_iff h]

-- connects: Panini.Certified.StemOptions | Panini.Certified.Technical | ungraded_iff | A plural luk blocks the very aṇ effect that would distinguish the descendant stem from the source.
theorem ungraded_iff {x : Input} (h : Scope x) :
    effective x (drops x) = x.family.stem ↔ PluralLoss x := by
  have ne : ¬ Raised x.family.stem x.family.stem := by
    rcases h.1 with e|e|e|e <;> rw [e] <;> unfold Raised <;> decide
  rw [effective,ite_eq_left_iff]
  have neq : FamilyWomen.stem x.family.stem .an ≠ x.family.stem :=
    fun e => ne ((raised_iff h.1 _).mp e.symm)
  simp [neq,grade_blocked,decision h]

def request (x : Input) (s : String) : Nominal.Request :=
  ⟨s,.masc,x.cas,x.members.length⟩

def select (x : Input) : List (Bool × Nominal.Request) :=
  if licensed x then [(drops x,request x (effective x (drops x)))] else []

def Formation (x : Input) (d : Bool) (r : Nominal.Request) : Prop :=
  Scope x ∧ (d = true ↔ PluralLoss x) ∧
    ∃ s, ReadingOf x.family.stem d s ∧ r = request x s

-- connects: Panini.Certified.FamilyNames | Panini.Certified.StemOptions | select_iff | From a linked first gotra slot and the sage award through loss to the independently specified inflection input.
theorem select_iff (x : Input) (d : Bool) (r : Nominal.Request) :
    (d,r) ∈ select x ↔ Formation x d r := by
  simp only [select,List.mem_ite_nil_right,List.mem_singleton,Prod.mk.injEq,
    licensed_iff,Formation]
  apply and_congr_right
  intro h
  rw [← decision h,← Bool.eq_iff_iff]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,_,(effective_iff h.1 _ _).mp rfl,rfl⟩
  · rintro ⟨rfl,s,k,rfl⟩
    rw [← effective_iff h.1] at k
    exact ⟨rfl,congrArg (request x) k⟩

def formation : Pass Input Bool Nominal.Request where
  accepts := Scope
  allows := Formation
  run := select
  checked := select_iff
  progress x := by
    constructor
    · intro h
      exact ⟨drops x,_,h,decision h,_,(effective_iff h.1 _ _).mp rfl,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

private theorem parseable {s t : String} {d : Bool} (h : Lex s) (k : ReadingOf s d t) :
    ∃ b, Nominal.BaseOf t b := by
  have ok : (Integration.Retroflex.base? t).isSome = true := by
    rcases k with ⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩⟩
    · rcases h with rfl|rfl|rfl|rfl <;> decide
    all_goals decide
  obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨b,(Nominal.parse_iff _ _).mp e⟩

theorem safe : formation.Feeds (Nominal.grammar false) := by
  rintro x d _ ⟨h,_,s,k,rfl⟩
  exact ⟨parseable h.1 k,h.2.2.2.2.2.2.2⟩

abbrev Trace := Bool × Nominal.Request × Nominal.History

def grammar : Pass Input Trace String :=
  formation.chain (Nominal.grammar false) safe

def Derives (x : Input) (t : Trace) (w : String) :=
  Formation x t.1 t.2.1 ∧ Nominal.Licenses t.2.1 t.2.2 w

-- connects: Panini.Certified.StemOptions | Panini.Whole.Nominal | sound_complete | The effective stem after the seer loss feeds every permitted case and number through to pause.
theorem sound_complete (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ grammar.run x ↔ Derives x t w :=
  grammar.checked x t w

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Scope x :=
  (grammar.productive x).symm

theorem continuation {x : Input} {d : Bool} {r : Nominal.Request}
    (f : Formation x d r) : ∃ h w, ((d,r,h),w) ∈ grammar.run x :=
  formation.continues (Nominal.grammar false) safe ((select_iff x d r).mpr f)

/-- The number inferred at attachment agrees with the earlier semantic
plurality. The suffix is tested against that same recorded column. -/
theorem count_agreement {x : Input} {t : Trace} {w : String}
    (run : (t,w) ∈ grammar.run x) :
    let a := t.2.2.2.1
    (t.1 = true ↔ a.num = .pl ∧ listed x.family.stem) ∧
    Nominal.BaseOf t.2.1.stem a.base ∧ a.suffix = Panini.Batch.B063.sup x.cas a.num := by
  obtain ⟨⟨_,loss,s,_,req⟩,license⟩ := (sound_complete x t w).mp run
  obtain ⟨b,n,base,col,_,aff⟩ := license.1
  rw [req] at col
  change Nominal.Numbered x.members.length n at col
  have many : 3 ≤ x.members.length ↔ n = .pl := by
    cases n <;> simp [Nominal.Numbered] at col ⊢ <;> omega
  dsimp only
  rw [aff]
  refine ⟨?_,base,?_⟩
  · simpa only [PluralLoss,many,Nominal.attachAt] using loss
  · rw [req]
    rfl

/-- All computations are total. The prepass checks a finite roster,
one proposal and one possible loss. The nominal pass has a second
pause form only in the singular ablative. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  by_cases ok : licensed x = true
  · have h := (licensed_iff x).mp ok
    let r := request x (effective x (drops x))
    have dom : Nominal.Domain r :=
      safe x (drops x) r ⟨h,decision h,_,(effective_iff h.1 _ _).mp rfl,rfl⟩
    obtain ⟨b,hb⟩ := dom.1
    obtain ⟨i,a,b',n,_,col,_,_⟩ := (Nominal.attachment.progress r).mp dom
    have len := Nominal.multiplicity false r b n hb col
    simp only [grammar,Pass.chain,formation,select,if_pos ok,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.length_map]
    change ((Nominal.grammar false).run r).length ≤ 2
    rw [len]
    split <;> decide
  · simp [grammar,Pass.chain,formation,select,ok]

def sample (stem : String) (xs : List Nat) (c : Case := .nom) : Input :=
  ⟨{stem := stem,grade := .gotra},xs,2,c⟩

def report (x : Input) :=
  (grammar.run x).map fun p => (p.1.1,p.1.2.1.stem,p.1.2.2.2.1.suffix,p.2)

theorem witnesses :
    report (sample "vasiṣṭha" [7]) = [(false,"vāsiṣṭha","su","vāsiṣṭhaḥ")] ∧
    report (sample "vasiṣṭha" [7,8]) = [(false,"vāsiṣṭha","au","vāsiṣṭhau")] ∧
    report (sample "vasiṣṭha" [7,8,9]) = [(true,"vasiṣṭha","jas","vasiṣṭhāḥ")] ∧
    report (sample "gotama" [7,8,9] .instr) = [(true,"gotama","bhis","gotamaiḥ")] ∧
    report (sample "kutsa" [7,8,9] .dat) = [(true,"kutsa","bhyas","kutsebhyaḥ")] ∧
    report (sample "viśvāmitra" [7,8,9]) = [(false,"vaiśvāmitra","jas","vaiśvāmitrāḥ")] := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem controls :
    let x := sample "gotama" [1,2,3]
    drops {x with counted := 4} = false ∧
    drops {x with family.feminine := true} = false ∧
    report {x with counted := 4} = [] ∧
    report {x with members := [1,2,2]} = [] ∧
    report {x with members := []} = [] ∧
    report {x with family.sense := .possession} = [] ∧
    report {x with family.history := [⟨.gotra,.known .«aṇ»⟩]} = [] ∧
    report {x with family.feminine := true} = [] := by
  repeat' apply And.intro
  all_goals decide +kernel

end Panini.Whole.LineageLoss
