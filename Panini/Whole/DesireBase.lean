import Panini.Whole.Pass
import Panini.Certified.RootFormation
import Panini.Certified.EchoVowels
import Panini.Certified.NasalPositions
import Panini.Certified.Sandhi
import Panini.Derivation.SuffixDomain

/-!
# What becomes of the object in a nominal wish?

This slice handles the seven short-a heads of 7.1.51 and 7.4.34 in
speech. A parsed subanta supplies its stem after internal suP loss.
The caller gives an object relation, participant identities, the
standard in comparative conduct if applicable, and the intended sense.
The latter is a contextual feature, never a request for a spelling.
A comparison has no desire feature. A match of BOTH head and sense
is required for either exceptional treatment.

SuffixDomain.synthetic_eq treats ordinary wishes. Denominative.conduct_exact
has ordinary comparative stems with present inflection. Here a common
offer stage also handles the exceptional wishes, retaining the analytic
choice and the actual host and affix through stem realization. In the
kyac branch asuk supplies a consonant-final base, so the earlier a can
no longer become ī. The two adjacent short vowels are joined internally
on that augmented string. In the unaugmented branch the stipulation on
aśana, udaka or dhana takes priority over ī. The source of suffix sounds
is SuffixDomain's marker analysis, including the retained k of kāmyac.

Kāśikā and Nyāsa on the shared and separate options, 3.1.8–10:
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.9.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.10.htm
For 7.1.51 use the restricted mating and craving account. Nyāsa distinguishes
the comparison and the ordinary wish and specifies the internal junction.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.51.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.97.htm
For 7.4.33–34 follow Kāśikā, e.g. drinking versus other uses of water.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.33.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.34.htm

Outputs are unaccented verbal bases or a return to syntax (none).
No Vedic options, general craving extension, agent/locus comparisons,
phrase generation, inflection, or inference of the intended reading.
-/

namespace Panini.Whole.DesireBase

open Certified
open RootFormation (Context Step)
open Derivation.SuffixDomain (exponent initial_exception)

inductive Interest where
  | neutral | hunger | thirst | greed | mating | craving
  deriving DecidableEq

structure Input where
  frame : Context
  body : String
  interest : Interest := .neutral

def bare (x : Input) := x.body ++ "a"

def inventory := ["aśan", "udak", "dhan", "aśv", "vṛṣ", "kṣīr", "lavaṇ"]

def Scope (x : Input) : Prop := x.body ∈ inventory ∧ x.frame.word = bare x

def Wish (x : Input) := RootFormation.Own x.frame
def Conduct (x : Input) :=
  x.interest = .neutral ∧ RootFormation.Compared .object x.frame

def Valid (x : Input) := Scope x ∧ (Wish x ∨ Conduct x)

inductive Source where
  | want | compare
  deriving DecidableEq

abbrev Site := Input × Step

def Licensed (x : Input) (r : Source) (s : Step) : Prop :=
  Scope x ∧
    ((r = .want ∧ Wish x ∧
      ((s = .add x.frame.word .kyac ∨ s = .analytic) ∨ s = .add x.frame.word .kamyac)) ∨
     (r = .compare ∧ Conduct x ∧ (s = .add x.frame.word .kyac ∨ s = .analytic)))

def offer (x : Input) : List (Source × Site) :=
  if inventory.contains x.body && x.frame.word == bare x then
    (RootFormation.alsoKamyac x.frame).map (fun s => (.want, x, s)) ++
    (if x.interest == .neutral then
       (RootFormation.objectLike x.frame).map (fun s => (.compare, x, s))
     else [])
  else []

private theorem wish_iff (x : Input) (s : Step) :
    s ∈ RootFormation.alsoKamyac x.frame ↔
      Wish x ∧ ((s = .add x.frame.word .kyac ∨ s = .analytic) ∨
        s = .add x.frame.word .kamyac) :=
  (RootFormation.run_iff RootFormation.alsoKamyac ⟨x.frame,s⟩).symm.trans
    (RootFormation.exactKamyac.iff_spec _)

private theorem compare_iff (x : Input) (s : Step) :
    s ∈ RootFormation.objectLike x.frame ↔
      RootFormation.Compared .object x.frame ∧
        (s = .add x.frame.word .kyac ∨ s = .analytic) :=
  (RootFormation.run_iff RootFormation.objectLike ⟨x.frame,s⟩).symm.trans
    (RootFormation.exactObject.iff_spec _)

def Issued (x : Input) (r : Source) (m : Site) : Prop :=
  m.1 = x ∧ Licensed x r m.2

theorem offer_iff (x : Input) (r : Source) (m : Site) :
    (r,m) ∈ offer x ↔ Issued x r m := by
  rcases m with ⟨y,s⟩
  cases r <;>
    simp [offer, List.mem_ite_nil_right, List.mem_map, wish_iff, compare_iff,
      Issued, Licensed, Scope, Conduct, and_assoc, and_left_comm, and_comm, eq_comm (a := x)]

def selection : Pass Input Source Site where
  accepts := Valid
  allows := Issued
  run := offer
  checked := offer_iff
  progress := by
    intro x
    constructor
    · rintro ⟨hs,hw|hc⟩
      · exact ⟨.want,(x,.add x.frame.word .kyac),rfl,hs,.inl ⟨rfl,hw,.inl (.inl rfl)⟩⟩
      · exact ⟨.compare,(x,.add x.frame.word .kyac),rfl,hs,.inr ⟨rfl,hc,.inl rfl⟩⟩
    · rintro ⟨r,m,_,hs,⟨_,hw,_⟩|⟨_,hc,_⟩⟩
      · exact ⟨hs,.inl hw⟩
      · exact ⟨hs,.inr hc⟩

/-! The two filters inspect different evidence from the same request. -/

def desireSite (x : Input) : NasalPositions.Want :=
  ⟨bare x, x.frame.predicate == .want && x.frame.agent == x.frame.beneficiary,
    (match x.interest with
     | .mating => .mating
     | .craving => .craving
     | _ => .other), "kyac"⟩

def vowelSite (x : Input) : EchoVowels.Nominal :=
  { body := x.body, last := 'a', suffix := .kyac,
    sense := match x.interest with
      | .hunger => .hunger
      | .thirst => .thirst
      | .greed => .greed
      | _ => .ordinaryWish }

def Augment (x : Input) (raw : String) := NasalPositions.Asuk ⟨desireSite x,raw⟩
def Fixed (x : Input) (v : String) := EchoVowels.Desire ⟨vowelSite x,v⟩

def augment (x : Input) := (NasalPositions.asuk (desireSite x)).head?
def fixed (x : Input) :=
  (EchoVowels.lexemes (fun _ => true) EchoVowels.desires (vowelSite x)).head?
def regular (x : Input) :=
  (EchoVowels.replaceLast (EchoVowels.ordinaryI .kyac) 'ī' (vowelSite x)).head?

/-- A deterministic selection from a local list is complete only after
showing that every local witness has the same value. -/
private theorem onlyHead (l : List String) (P : String → Prop)
    (correct : ∀ v, v ∈ l ↔ P v) (unique : ∀ u v, P u → P v → u = v) (v : String) :
    l.head? = some v ↔ P v := by
  cases l with
  | nil => simp [← correct]
  | cons a rest =>
    have ha := (correct a).mp (by simp)
    constructor
    · intro h
      exact (Option.some.inj h : a = v) ▸ ha
    · intro h
      exact congrArg some (unique _ _ ha h)

theorem augment_iff (x : Input) (v : String) :
    augment x = some v ↔ Augment x v := by
  apply onlyHead
  · intro y
    exact (CompoundGender.check_iff NasalPositions.asuk ⟨desireSite x,y⟩).symm.trans
      (NasalPositions.exactAsuk.iff_spec _)
  · intro u w h k
    exact h.2.2.2.trans k.2.2.2.symm

theorem fixed_iff (x : Input) (v : String) :
    fixed x = some v ↔ Fixed x v := by
  apply onlyHead
  · intro y
    exact (CompoundGender.check_iff _ ⟨vowelSite x,y⟩).symm.trans
      (EchoVowels.exactDesire.iff_spec _)
  · intro u w h k
    simp only [Fixed,EchoVowels.Desire] at h k
    rcases h.2 with h|h|h <;> rcases k.2 with k|k|k
    all_goals first
      | exact h.2.2.2.trans k.2.2.2.symm
      | have e := h.2.2.1.symm.trans k.2.2.1; contradiction

theorem regular_eq (x : Input) : regular x = some (x.body ++ "ī") := by
  have he (v : String) : v ∈ EchoVowels.replaceLast (EchoVowels.ordinaryI .kyac)
      'ī' (vowelSite x) ↔ v = x.body ++ "ī" := by
    rw [← CompoundGender.check_iff _ ⟨vowelSite x,v⟩, EchoVowels.exactKyacI.iff_spec]
    simp [EchoVowels.FinalI, vowelSite]
  exact (onlyHead _ (fun v => v = x.body ++ "ī") he
    (fun _ _ h k => h.trans k.symm) _).mpr rfl

def junction : Sandhi.Context :=
  { w := ⟨Sandhi.basic .a, Sandhi.basic .a, true, [Sandhi.basic .a]⟩,
    tail := [Sandhi.basic .s] }

def joinAs (raw : String) : String :=
  match raw.toList.reverse with
  | 's' :: 'a' :: 'a' :: front =>
    if Sandhi.internal junction then String.mk front.reverse ++ "as" else raw
  | _ => raw

-- connects: Panini.Certified.NasalPositions | Panini.Certified.Sandhi | joined | The actual asuk output has the internal short-a contact. One vowel survives with the final s still in place.
theorem joined (x : Input) (raw : String) (h : augment x = some raw) :
    Sandhi.Internal junction ∧ joinAs raw = x.body ++ "as" := by
  have a : raw = (x.body ++ "a") ++ "as" := ((augment_iff x raw).mp h).2.2.2
  have j : Sandhi.Internal junction :=
    (Sandhi.exactInternal.iff_spec junction).mp (by decide)
  have e : raw.toList.reverse = 's' :: 'a' :: 'a' :: x.body.toList.reverse := by
    rw [a]
    change ((x.body.toList ++ ['a']) ++ ['a','s']).reverse = _
    simp
  refine ⟨j,?_⟩
  unfold joinAs
  rw [e]
  simp [(Sandhi.exactInternal.iff_spec junction).mpr j]

inductive Effect where
  | analytic
  | unchanged
  | inserted (beforeJoin : String)
  | stipulated (replacement : String)
  | finalI
  deriving DecidableEq

abbrev Output := Option String

def kyac (x : Input) : Effect × Output :=
  match augment x with
  | some raw => (.inserted raw, some (joinAs raw ++ exponent .kyac))
  | none =>
    match fixed x with
    | some v => (.stipulated v, some (v ++ exponent .kyac))
    | none => (.finalI, (regular x).map (· ++ exponent .kyac))

def KyacLaw (x : Input) (e : Effect) (o : Output) : Prop :=
  (∃ raw, Augment x raw ∧ Sandhi.Internal junction ∧ e = .inserted raw ∧
    o = some (x.body ++ "asya")) ∨
  (¬ ∃ raw, Augment x raw) ∧
    ((∃ v, Fixed x v ∧ e = .stipulated v ∧ o = some (v ++ "ya")) ∨
     (¬ ∃ v, Fixed x v) ∧ e = .finalI ∧ o = some (x.body ++ "īya"))

-- connects: Panini.Certified.NasalPositions | Panini.Certified.EchoVowels | kyac_iff | A surviving asuk excludes both vowel steps. Otherwise a lexical replacement blocks regular ī exactly in its paired sense.
theorem kyac_iff (x : Input) (e : Effect) (o : Output) :
    (e,o) = kyac x ↔ KyacLaw x e o := by
  simp only [KyacLaw, ← augment_iff, ← fixed_iff, kyac, initial_exception.1]
  cases ha : augment x with
  | some raw =>
    have j := joined x raw ha
    simp [j.1, j.2, String.append_assoc]
  | none =>
    cases fixed x <;> simp [regular_eq,String.append_assoc]

def Admissible (m : Site) :=
  m.2 = .analytic ∨ m.2 = .add (bare m.1) .kyac ∨ m.2 = .add (bare m.1) .kamyac

def Realized (m : Site) (e : Effect) (o : Output) :=
  (m.2 = .analytic ∧ e = .analytic ∧ o = none) ∨
  (m.2 = .add (bare m.1) .kyac ∧ KyacLaw m.1 e o) ∨
  (m.2 = .add (bare m.1) .kamyac ∧ e = .unchanged ∧
    o = some (bare m.1 ++ "kāmya"))

def spell (m : Site) : List (Effect × Output) :=
  (if m.2 = .analytic then [(.analytic,none)] else []) ++
  ((if m.2 = .add (bare m.1) .kyac then [kyac m.1] else []) ++
   (if m.2 = .add (bare m.1) .kamyac then
      [(.unchanged,some (bare m.1 ++ exponent .kamyac))] else []))

-- connects: Panini.Derivation.SuffixDomain | Panini.Certified.EchoVowels | spell_iff | The retained initial k of kāmyac preserves the head, whereas the kyac branch realizes the effective head before overt ya.
theorem spell_iff (m : Site) (e : Effect) (o : Output) :
    (e,o) ∈ spell m ↔ Realized m e o := by
  simp only [spell,List.mem_append,List.mem_ite_nil_right,List.mem_singleton,
    Prod.mk.injEq,kyac_iff,initial_exception.2.1,Realized]

def realization : Pass Site Effect Output where
  accepts := Admissible
  allows := Realized
  run := spell
  checked := spell_iff
  progress := by
    intro m
    constructor
    · rintro (h|h|h)
      · exact ⟨.analytic,none,.inl ⟨h,rfl,rfl⟩⟩
      · exact ⟨(kyac m.1).1,(kyac m.1).2,.inr (.inl ⟨h,(kyac_iff _ _ _).mp rfl⟩)⟩
      · exact ⟨.unchanged,_,.inr (.inr ⟨h,rfl,rfl⟩)⟩
    · rintro ⟨_,_,⟨h,_⟩|⟨h,_⟩|⟨h,_⟩⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)

theorem feeds : selection.Feeds realization := by
  rintro x r ⟨y,s⟩ h
  change Issued x r (y,s) at h
  obtain ⟨hy, ⟨_,hw⟩, hs⟩ := h
  change y = x at hy
  subst y
  change s = .analytic ∨ s = .add (bare x) .kyac ∨ s = .add (bare x) .kamyac
  rw [← hw]
  rcases hs with ⟨_,_,(h|h)|h⟩|⟨_,_,h|h⟩
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h)
  · exact .inr (.inl h)
  · exact .inl h

def derive := selection.chain realization feeds

-- connects: Panini.Certified.RootFormation | Panini.Certified.NasalPositions | trace_iff | Only a licensed synthetic kyac branch can reach the augmented and contracted object. Every licensed source retains all its alternatives.
theorem trace_iff (x : Input) (r : Source) (m : Site) (e : Effect) (o : Output) :
    ((r,m,e),o) ∈ derive.run x ↔ Issued x r m ∧ Realized m e o :=
  derive.checked _ _ _

/-- Forget the trace. The independent criterion needs no choice of
source or affix by the caller. Only a wish can use the last disjunct. -/
def Outcome (x : Input) (o : Output) : Prop :=
  Valid x ∧ (o = none ∨ (∃ e, KyacLaw x e o) ∨
    (Wish x ∧ o = some (bare x ++ "kāmya")))

private theorem shared {x : Input} (v : Valid x) {s : Step}
    (hs : s = .add (bare x) .kyac ∨ s = .analytic) :
    ∃ r, Issued x r (x,s) := by
  have h : s = .add x.frame.word .kyac ∨ s = .analytic := by
    rw [v.1.2]
    exact hs
  rcases v with ⟨sc,hw|hc⟩
  · exact ⟨.want,rfl,sc,.inl ⟨rfl,hw,.inl h⟩⟩
  · exact ⟨.compare,rfl,sc,.inr ⟨rfl,hc,h⟩⟩

-- connects: Panini.Certified.RootFormation | Panini.Certified.EchoVowels | outputs_iff | Comparison permits the conditioned kyac result but never extends the kāmyac alternative of self-directed desire.
theorem outputs_iff (x : Input) (o : Output) :
    o ∈ derive.outputs x ↔ Outcome x o := by
  rw [Pass.realizes]
  change (∃ t : Source × Site × Effect,
    Issued x t.1 t.2.1 ∧ Realized t.2.1 t.2.2 o) ↔ _
  constructor
  · rintro ⟨⟨r,⟨y,s⟩,e⟩,h,k⟩
    have hy : y = x := h.1
    subst y
    have v : Valid x := (selection.progress x).mpr ⟨r,(x,s),h⟩
    refine ⟨v,?_⟩
    rcases k with ⟨_,_,ho⟩|⟨_,he⟩|⟨hs,_,ho⟩
    · exact .inl ho
    · exact .inr (.inl ⟨e,he⟩)
    · refine .inr (.inr ⟨?_,ho⟩)
      change s = .add (bare x) .kamyac at hs
      subst s
      have l : Licensed x r (.add (bare x) .kamyac) := h.2
      rcases l.2 with ⟨_,hw,_⟩|⟨_,_,bad⟩
      · exact hw
      · simp at bad
  · rintro ⟨v,rfl|⟨e,he⟩|⟨hw,rfl⟩⟩
    · obtain ⟨r,h⟩ := shared v (.inr (rfl : Step.analytic = .analytic))
      exact ⟨(r,(x,.analytic),.analytic),h,.inl ⟨rfl,rfl,rfl⟩⟩
    · obtain ⟨r,h⟩ := shared v (.inl rfl)
      exact ⟨(r,(x,.add (bare x) .kyac),e),h,.inr (.inl ⟨rfl,he⟩)⟩
    · refine ⟨(.want,(x,.add (bare x) .kamyac),.unchanged),?_,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩
      exact ⟨rfl,v.1,.inl ⟨rfl,hw,.inr (by change Step.add _ _ = _; rw [v.1.2])⟩⟩

theorem progress (x : Input) : Valid x ↔ derive.run x ≠ [] :=
  derive.productive x

theorem every_choice {x : Input} {r : Source} {m : Site} (h : (r,m) ∈ offer x) :
    ∃ e o, ((r,m,e),o) ∈ derive.run x :=
  selection.continues realization feeds h

/-- A domain witness always has an actual synthetic continuation. -/
theorem synthetic {x : Input} (h : Valid x) :
    ∃ r e w, ((r,(x,.add (bare x) .kyac),e),some w) ∈ derive.run x := by
  obtain ⟨r,hr⟩ := shared h (.inl rfl)
  have ok : ∃ e w, KyacLaw x e (some w) := by
    simp only [← kyac_iff,kyac,regular_eq]
    cases augment x <;> cases fixed x <;> simp
  obtain ⟨e,w,hk⟩ := ok
  exact ⟨r,e,w,(trace_iff _ _ _ _ _).mpr ⟨hr,.inr (.inl ⟨rfl,hk⟩)⟩⟩

/-! Two nonrecursive passes. The local lexeme scan is over a fixed
three-entry table. The first pass produces at most three offers, each
of which has at most one downstream trace. -/

private theorem offer_bound (x : Input) : (offer x).length ≤ 3 := by
  have excl (hw : RootFormation.wantsOwn x.frame = true) :
      RootFormation.compareWith .object x.frame = false := by
    have p := ((RootFormation.wants_iff _).mp hw).2.2.1
    simp [RootFormation.compareWith,p]
  unfold offer
  split
  · cases hw : RootFormation.wantsOwn x.frame with
    | true =>
      simp [RootFormation.alsoKamyac,RootFormation.nominalWish,RootFormation.objectLike,
        RootFormation.whenTrue,RootFormation.alternatives,hw,excl hw]
    | false =>
      cases hc : RootFormation.compareWith .object x.frame <;>
        by_cases hi : x.interest = .neutral <;>
        simp [RootFormation.alsoKamyac,RootFormation.nominalWish,RootFormation.objectLike,
          RootFormation.whenTrue,RootFormation.alternatives,hw,hc,hi]
  · simp

private theorem spell_bound (m : Site) : (spell m).length ≤ 1 := by
  rcases m with ⟨x,_|⟨w,a⟩⟩
  · simp [spell]
  · cases a <;> by_cases hw : w = bare x <;> simp [spell,hw]

theorem bound (x : Input) : (derive.run x).length ≤ 3 := by
  have h (xs : List (Source × Site)) :
      (xs.flatMap fun p => (spell p.2).map fun q => ((p.1,p.2,q.1),q.2)).length ≤
        xs.length := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
      have := spell_bound p.2
      omega
  exact Nat.le_trans (h (offer x)) (offer_bound x)

private def water : Input :=
  ⟨{word := "udaka", agent := 3, beneficiary := 3},"udak",.thirst⟩
private def milk : Input := ⟨{word := "kṣīra"},"kṣīr",.craving⟩
private def comparison : Input :=
  ⟨{word := "aśva", predicate := .actLike, argument := 4, standard := some 4},
   "aśv",.neutral⟩

example : derive.outputs water = [none,some "udanya",some "udakakāmya"] ∧
    derive.outputs {water with interest := .neutral} =
      [none,some "udakīya",some "udakakāmya"] := by decide

example : derive.outputs milk = [none,some "kṣīrasya",some "kṣīrakāmya"] ∧
    derive.outputs {milk with interest := .neutral} =
      [none,some "kṣīrīya",some "kṣīrakāmya"] := by decide

example : some "udakīya" ∉ derive.outputs water ∧
    some "kṣīrīya" ∉ derive.outputs milk ∧
    some "aśvakāmya" ∉ derive.outputs comparison ∧
    some "aśvasya" ∈ derive.outputs ⟨{word := "aśva"},"aśv",.mating⟩ ∧
    some "aśanāya" ∈ derive.outputs ⟨{word := "aśana"},"aśan",.hunger⟩ ∧
    some "dhanāya" ∈ derive.outputs ⟨{word := "dhana"},"dhan",.greed⟩ := by decide

example : derive.outputs comparison = [none,some "aśvīya"] ∧
    derive.outputs {comparison with frame := {comparison.frame with standard := some 7}} = [] ∧
    derive.outputs {water with frame := {water.frame with beneficiary := 4}} = [] ∧
    derive.outputs {water with frame := {water.frame with unit := .phrase}} = [] ∧
    derive.outputs {water with body := "dhan"} = [] := by decide

end Panini.Whole.DesireBase
