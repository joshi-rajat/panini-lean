import Panini.Whole.PlainA
import Panini.Whole.PlainEc
import Panini.Whole.VowelShort
import Panini.Whole.Pass
import Panini.Whole.Unknown

/-!
# Completing the ordinary external junction for all thirteen vowels

Resolve the designation on the analyzed word before deciding the
substitution. An ik edit or an obligatory hold already has a result.
Only a pending action is passed to the a/ā or ec continuation. Retain
the independent reasons for a shortened hiatus, including cases where
two different permissions give the same pronunciation.

This pass covers a single close word boundary between ordinary vowels
with the supplied word analyses, shortening conditions and the Vedic
distinctions of WordContact. It assumes no pluta, special root or
suffix junctions, preverb overrides, exceptional lexemes such as go,
verse protections of eṅ, or subsequent loss of y/v. It stops at the
vowel resolution before accent and later consonant rules.
-/
namespace Panini.Whole.VowelEdge
open Pragrhya (Form Outcome)
open Initial (Vowel)
open WordContact (Action Next Phrase oral phone join Entitled Permitted)
open ShortGrant (Conditions Reason)

inductive History where
  | normal (o : Outcome) (a : Action)
  | shortened (r : Reason)
  deriving DecidableEq

structure Input where
  word : Form
  next : Next
  conditions : Conditions := {}

def Domain (i : Input) :=
  ∃ x, phone i.word.last = TimedIk.actual x

def expand (x z : Vowel) :=
  if x = .a ∨ x = .«ā» then PlainA.run x z else PlainEc.run x z

def Replacement (x z : Vowel) (v : Batch.B126.Form) :=
  ((x = .a ∨ x = .«ā») ∧ PlainA.Reading x z v) ∨
  (x ∈ [.e,.o,.ai,.au] ∧ PlainEc.Reading x z v)

theorem residual {i : Input} {x : Vowel} (h : phone i.word.last = TimedIk.actual x)
    {o : Outcome} (m : (o,Action.pending) ∈ WordContact.run i.word i.next) :
    (x = .a ∨ x = .«ā») ∨ x ∈ [.e,.o,.ai,.au] := by
  have exclude (l : TimedIk.Left) (k : x = l.vowel) : False :=
    WordContact.no_pending_ik i.word i.next l (k ▸ h) o m
  cases x <;> first | decide | exfalso
  all_goals first | exact exclude .i rfl | exact exclude .ii rfl |
    exact exclude .u rfl | exact exclude .uu rfl | exact exclude .vocalicR rfl |
    exact exclude .longR rfl | exact exclude .vocalicL rfl

theorem replacement (x z : Vowel)
    (h : (x = .a ∨ x = .«ā») ∨ x ∈ [.e,.o,.ai,.au]) (v : Batch.B126.Form) :
    expand x z = v ↔ Replacement x z v := by
  rcases h with a | e
  · have t : x ∉ [.e,.o,.ai,.au] := by rcases a with rfl | rfl <;> decide
    simp only [expand,if_pos a,Replacement,a,t,true_and,false_and,or_false]
    exact PlainA.run_iff _ _ a _
  · have t : ¬(x = .a ∨ x = .«ā») := by
      rintro (rfl|rfl) <;> contradiction
    simp only [expand,if_neg t,Replacement,t,e,false_and,true_and,false_or]
    exact PlainEc.run_iff _ _ e _

def finish (i : Input) (x : Vowel) (a : Action) :=
  join i.word i.next (match a with
    | .hold y => [y,oral i.next.onset]
    | .edit h => h.emitted.map oral
    | .pending => (expand x i.next.head).map oral)

def Spells (i : Input) (x : Vowel) (a : Action) (ys : Phrase) : Prop :=
  match a with
  | .hold y => join i.word i.next [y,oral i.next.onset] = ys
  | .edit h => join i.word i.next (h.emitted.map oral) = ys
  | .pending => ∃ v, Replacement x i.next.head v ∧ join i.word i.next (v.map oral) = ys

theorem finish_iff {i : Input} {x : Vowel} (h : phone i.word.last = TimedIk.actual x)
    {o a} (m : (o,a) ∈ WordContact.run i.word i.next) (ys : Phrase) :
    finish i x a = ys ↔ Spells i x a ys := by
  cases a with
  | edit | hold => rfl
  | pending =>
    simp only [Spells,← replacement _ _ (residual h m),exists_eq_left']
    rfl

def Allows (i : Input) (t : History) (ys : Phrase) :=
  ∃ x, phone i.word.last = TimedIk.actual x ∧
    match t with
    | .normal o a =>
      Entitled i.word i.next o ∧ Permitted i.word i.next a o ∧ Spells i x a ys
    | .shortened r =>
      Entitled i.word i.next .plain ∧ ¬ WordContact.VedicAng i.word i.next ∧
      VowelShort.Ground x i.next i.conditions r ∧
      join i.word i.next [oral (.p x.base),oral i.next.onset] = ys

def run (i : Input) : List (History × Phrase) :=
  match IkChain.vowel? (phone i.word.last) with
  | none => []
  | some x =>
    ((WordContact.run i.word i.next).map fun d => (.normal d.1 d.2,finish i x d.2)) ++
      ((ShortGrant.reasons i.word i.next i.conditions).map fun r =>
        (.shortened r,ShortGrant.short i.word i.next))

theorem exact_at (i : Input) (x : Vowel) (h : phone i.word.last = TimedIk.actual x)
    (t : History) (ys : Phrase) : (t,ys) ∈ run i ↔ Allows i t ys := by
  have k := (IkChain.vowel_iff ..).mpr h
  simp only [run,k,List.mem_append,List.mem_map,Prod.exists,Prod.mk.injEq,
    Allows,← IkChain.vowel_iff,k,Option.some.injEq,exists_eq_left']
  cases t with
  | normal o a =>
    simp only [History.normal.injEq,reduceCtorEq,false_and,and_false,exists_false,or_false]
    constructor
    · rintro ⟨_,_,m,⟨rfl,rfl⟩,v⟩
      obtain ⟨j,p⟩ := (WordContact.sound_complete ..).mp m
      exact ⟨j,p,(finish_iff h m ys).mp v⟩
    · rintro ⟨j,p,f⟩
      have m := (WordContact.sound_complete ..).mpr ⟨j,p⟩
      exact ⟨_,_,m,⟨rfl,rfl⟩,(finish_iff h m ys).mpr f⟩
  | shortened r =>
    simp only [History.shortened.injEq,reduceCtorEq,false_and,and_false,exists_false,false_or]
    constructor
    · rintro ⟨_,m,rfl,v⟩
      obtain ⟨j,g,f⟩ := (VowelShort.reasons_iff _ _ _ x h _).mp m
      rw [VowelShort.short_eq _ _ _ _ h _ m] at v
      exact ⟨j,g,f,v⟩
    · rintro ⟨j,g,f,v⟩
      have m := (VowelShort.reasons_iff _ _ _ x h r).mpr ⟨j,g,f⟩
      exact ⟨_,m,rfl,(VowelShort.short_eq _ _ _ _ h _ m).trans v⟩

-- connects: Panini.Whole.WordContact | Panini.Whole.VowelShort | exact | Complete pending edits while retaining separate predictions for every protected or shortened reading.
theorem exact (i : Input) (t : History) (ys : Phrase) : (t,ys) ∈ run i ↔ Allows i t ys := by
  cases k : IkChain.vowel? (phone i.word.last) with
  | none => simp [run,k,Allows,← IkChain.vowel_iff]
  | some x => exact exact_at i x ((IkChain.vowel_iff ..).mp k) t ys

theorem continues {i : Input} (d : Domain i) {o a}
    (m : (o,a) ∈ WordContact.run i.word i.next) :
    ∃ ys, (.normal o a,ys) ∈ run i := by
  obtain ⟨x,h⟩ := d
  have v := (IkChain.vowel_iff ..).mpr h
  refine ⟨finish i x a,?_⟩
  simp only [run,v,List.mem_append]
  exact .inl (List.mem_map.mpr ⟨(o,a),m,rfl⟩)

theorem progress (i : Input) : Domain i ↔ ∃ t ys, Allows i t ys := by
  constructor
  · intro d
    have k := (WordContact.bound i.word i.next).1
    obtain ⟨⟨o,a⟩,m⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos k)
    obtain ⟨ys,t⟩ := continues d m
    exact ⟨_,ys,(exact ..).mp t⟩
  · rintro ⟨_,_,x,h,_⟩
    exact ⟨_,h⟩

def pass : Pass Input History Phrase := ⟨Domain,Allows,run,exact,progress⟩

def outputs (i : Input) := Unknown.unique (pass.outputs i)

theorem outputs_iff (i : Input) (ys : Phrase) :
    ys ∈ outputs i ↔ ∃ t, Allows i t ys := by
  rw [outputs,Unknown.mem_unique,Pass.realizes]
  rfl

theorem membership (i : Input) (x : Vowel) (h : phone i.word.last = TimedIk.actual x)
    (ys : Phrase) : ys ∈ pass.outputs i ↔
      (∃ o a, (o,a) ∈ WordContact.run i.word i.next ∧ finish i x a = ys) ∨
      (ShortGrant.reasons i.word i.next i.conditions ≠ [] ∧
        ShortGrant.short i.word i.next = ys) := by
  have k := (IkChain.vowel_iff ..).mpr h
  change ys ∈ (run i).map Prod.snd ↔ _
  simp only [run,k,List.map_append,List.mem_append,List.map_map,
    List.mem_map,Prod.exists,Function.comp_apply]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨_,m,e⟩
    exact ⟨List.ne_nil_of_mem m,e⟩
  · rintro ⟨t,e⟩
    obtain ⟨r,m⟩ := List.exists_mem_of_ne_nil _ t
    exact ⟨r,m,e⟩

/-- On the original seven endings, the new dispatch never overrides a
completed contact. This comparison concerns membership, since a single
spelling may have several explanations. -/
theorem ik (i : Input) (x : TimedIk.Left) (h : phone i.word.last = TimedIk.actual x.vowel)
    (ys : Phrase) :
    ys ∈ pass.outputs i ↔ ys ∈ ShortGrant.answers i.word i.next i.conditions := by
  rw [membership i x.vowel h,ShortGrant.answers_iff,ShortGrant.result,List.mem_append]
  apply or_congr
  · simp only [WordContact.surfaces,List.mem_filterMap,Prod.exists]
    apply exists_congr
    intro o
    apply exists_congr
    intro a
    apply and_congr_right
    intro m
    cases a with
    | pending => exact (WordContact.no_pending_ik _ _ x h o m).elim
    | hold | edit => simp [WordContact.span,finish]
  · by_cases e : ShortGrant.reasons i.word i.next i.conditions = []
    · simp [e]
    · rw [if_neg e,and_iff_right e,List.mem_singleton,eq_comm]

end Panini.Whole.VowelEdge
