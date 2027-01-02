import Panini.Whole.FordAdverb
import Panini.Whole.VowelDual

/-!
# Identifying the adverb after nominal e

Use FordAdverb's connected locative requests and DrinkGrade's short-a
filter. The place reading gives atra from etad (5.3.5, 5.3.10). The
present-time reading gives adhunā from idam (5.3.17). The other time
words in that inventory have a different onset. See FordAdverb for the
Kāśikā readings and DrinkGrade for the two source enumerators.

The left word ranges over VowelDual's regular neuter short-a analyses
yielding e. Ordinary non-Vedic contact keeps both vowels after a direct
dual (1.1.11, 6.1.125) and retains e alone after a locative singular
(6.1.109). The reader checks the whole ending from e through the end
of the adverb, before any further edits. It makes no lexical claim
about the preceding phones or about a phrase with additional words.
-/

namespace Panini.Whole.VowelAdverb
open Batch
open DrinkGrade (Cue)
open FordAdverb (Request Suitable)
open VowelDual (Body)
open WordContact (Next Phrase oral phone)
open ShortGrant (Conditions)
open B063 (Case)

def next (cue : Cue) : Next := .other .a (DrinkGrade.rest cue) false

/-- Build following words only from licensed, decoded remainders. -/
def words (a : Request) : List Next :=
  (FordAdverb.rights a).map fun r => .other .a r false

theorem words_eq (a : Request) :
    words a = if Suitable a then [next a.cue] else [] := by
  rw [words,FordAdverb.rights_eq]
  split <;> rfl

theorem words_iff (a : Request) (n : Next) :
    n ∈ words a ↔ Suitable a ∧ n = next a.cue := by
  rw [words_eq,List.mem_ite_nil_right,List.mem_singleton]

private theorem starts_a {w : String} {r : B126.Form}
    (h : DrinkGrade.afterA w = some r) : w.toList.head? = some 'a' := by
  unfold DrinkGrade.afterA at h
  split at h
  · rename_i cs p
    rw [p]; rfl
  · contradiction

/-- Both directions retain the source word. In particular the aspirate
in adhunā is a single dh phone and the final vowel is long. -/
theorem link (a : Request) (n : Next) (w : String) :
    (n ∈ words a ∧ Ru.spell (n.onset :: n.tail) = w) ↔
    Suitable a ∧ w ∈ DrinkGrade.adverbs a.cue ∧
      n = .other .a n.tail false ∧ DrinkGrade.afterA w = some n.tail := by
  rw [words_iff]
  have source := (DrinkGrade.source a.cue).1
  have spell : Ru.spell ((next a.cue).onset :: (next a.cue).tail) =
      "a" ++ DrinkGrade.tail a.cue := by cases a.cue <;> rfl
  constructor
  · rintro ⟨⟨s,rfl⟩,rfl⟩
    have hm : DrinkGrade.rest a.cue ∈ DrinkGrade.right a.cue := by
      rw [source]; exact List.mem_cons_self
    obtain ⟨v,hv,e⟩ := List.mem_filterMap.mp hm
    have p := ((DrinkGrade.source a.cue).2.2 v hv).mp (starts_a e)
    rw [spell,← p]
    exact ⟨s,hv,rfl,e⟩
  · rintro ⟨s,hv,e,h⟩
    have hm : n.tail ∈ DrinkGrade.right a.cue :=
      List.mem_filterMap.mpr ⟨w,hv,h⟩
    rw [source,List.mem_singleton] at hm
    have nt : n = next a.cue := e.trans (by rw [hm]; rfl)
    have hw := ((DrinkGrade.source a.cue).2.2 w hv).mp (starts_a h)
    rw [nt]
    exact ⟨⟨s,rfl⟩,spell.trans hw.symm⟩

def run (xs : Body) (d : Case) (k : Nat) (a : Request) (c : Conditions) : List Phrase :=
  (words a).flatMap fun n => VowelDual.runE xs d k n c

theorem run_iff (xs : Body) (d : Case) (k : Nat) (a : Request) (c : Conditions) (ys : Phrase) :
    ys ∈ run xs d k a c ↔ Suitable a ∧ ys ∈ VowelDual.runE xs d k (next a.cue) c := by
  simp only [run,List.mem_flatMap,words_iff]
  constructor
  · rintro ⟨_,⟨s,rfl⟩,h⟩
    exact ⟨s,h⟩
  · rintro ⟨s,h⟩
    exact ⟨_,⟨s,rfl⟩,h⟩

/-- The nominal final e starts the ending in either reading. -/
def ending (cue : Cue) (dual : Bool) : Phrase :=
  (if dual then [oral (.p .e),oral (.p .a)] else [oral (.p .e)]) ++
    (DrinkGrade.rest cue).map oral

theorem held_eq (xs : Body) (cue : Cue) :
    VowelDual.held xs (.listed .e) (next cue) =
      xs.map (oral ∘ phone) ++ ending cue true := by
  rw [VowelDual.held,WordContact.join,List.append_assoc]
  rfl

theorem altered_eq (xs : Body) (cue : Cue) :
    VowelDual.altered xs (next cue) =
      xs.map (oral ∘ phone) ++ ending cue false := by
  rw [VowelDual.altered,WordContact.join,List.append_assoc]
  rfl

-- connects: Panini.Whole.FordAdverb | Panini.Whole.VowelDual | sound_complete | The licensed adverb supplies the onset and remainder for both nominal e readings.
theorem sound_complete (xs : Body) (d : Case) (k : Nat) (a : Request) (c : Conditions)
    (ys : Phrase) :
    ys ∈ run xs d k a c ↔ Suitable a ∧ VowelDual.Valid xs ∧
      ((VowelDual.Direct d ∧ k = 2 ∧ ys = xs.map (oral ∘ phone) ++ ending a.cue true) ∨
       (d = .loc ∧ k = 1 ∧ ys = xs.map (oral ∘ phone) ++ ending a.cue false)) := by
  rw [run_iff,VowelDual.runE_iff,held_eq,altered_eq]

/-- No matter what precedes either ending, the final quantities
distinguish these two cues. -/
theorem disjoint {p q : Phrase} {a b : Cue} {i j : Bool}
    (h : p ++ ending a i = q ++ ending b j) : a = b := by
  have e := congrArg List.getLast? h
  rw [List.getLast?_append,List.getLast?_append] at e
  cases a <;> cases b <;> first | rfl | cases i <;> cases j <;> simp [ending,DrinkGrade.rest,oral] at e

def fits (cue : Cue) (ys : Phrase) : Bool :=
  (ending cue true).isSuffixOf ys || (ending cue false).isSuffixOf ys

theorem fits_iff (cue : Cue) (ys : Phrase) :
    fits cue ys = true ↔ ∃ p i, ys = p ++ ending cue i := by
  simp only [fits,Bool.or_eq_true,List.isSuffixOf_iff_suffix,List.IsSuffix]
  constructor
  · rintro (⟨p,rfl⟩ | ⟨p,rfl⟩)
    · exact ⟨p,true,rfl⟩
    · exact ⟨p,false,rfl⟩
  · rintro ⟨p,i,rfl⟩
    cases i
    · exact .inr ⟨p,rfl⟩
    · exact .inl ⟨p,rfl⟩

def read (ys : Phrase) : Option Cue :=
  if fits .place ys then some .place
  else if fits .time ys then some .time else none

theorem reader (ys : Phrase) (cue : Cue) :
    read ys = some cue ↔ ∃ p i, ys = p ++ ending cue i := by
  rw [← fits_iff]
  by_cases h : fits .place ys = true
  · have hn : ¬ fits .time ys = true := by
      intro k
      obtain ⟨_,_,hp⟩ := (fits_iff ..).mp h
      obtain ⟨_,_,ht⟩ := (fits_iff ..).mp k
      cases disjoint (hp.symm.trans ht)
    cases cue <;> simp [read,h,hn]
  · cases cue <;> simp [read,h]

theorem recover {xs d k cue c ys}
    (h : ys ∈ VowelDual.runE xs d k (next cue) c) : read ys = some cue := by
  rw [reader]
  rcases ((VowelDual.runE_iff ..).mp h).2 with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  · exact ⟨_,true,held_eq ..⟩
  · exact ⟨_,false,altered_eq ..⟩

theorem recover_request {xs d k a c ys}
    (h : ys ∈ run xs d k a c) : Suitable a ∧ read ys = some a.cue :=
  ((run_iff ..).mp h).imp_right recover

theorem no_collision {xs d k cue c ys xs' d' k' cue' c'}
    (h : ys ∈ VowelDual.runE xs d k (next cue) c)
    (g : ys ∈ VowelDual.runE xs' d' k' (next cue') c') : cue = cue' :=
  Option.some.inj ((recover h).symm.trans (recover g))

/-- Even with unrelated left analyses, sharing a result fixes the
complete locative adverb request, including the source host. -/
theorem unique_request {xs d k a c ys xs' d' k' b c'}
    (h : ys ∈ run xs d k a c) (g : ys ∈ run xs' d' k' b c') : a = b := by
  obtain ⟨⟨ha,ia,sa⟩,u⟩ := (run_iff ..).mp h
  obtain ⟨⟨hb,ib,sb⟩,v⟩ := (run_iff ..).mp g
  have eq := no_collision u v
  cases a; cases b
  simp only [Request.mk.injEq] at *
  exact ⟨eq,sa.trans ((congrArg FordAdverb.sourceHost eq).trans sb.symm),
    ia.trans ib.symm,ha.trans hb.symm⟩

open FordAdverb (here now)
open VowelDual (phal)

theorem examples :
    run phal .acc 2 here {} =
      [[.p .ph,.p .a,.p .l,.p .e,.p .a,.p .t,.p .r,.p .a].map oral] ∧
    run phal .loc 1 here {} =
      [[.p .ph,.p .a,.p .l,.p .e,.p .t,.p .r,.p .a].map oral] ∧
    run phal .nom 2 now {} =
      [[.p .ph,.p .a,.p .l,.p .e,.p .a,.p .dh,.p .u,.p .n,.aa].map oral] ∧
    run phal .loc 1 now {} =
      [[.p .ph,.p .a,.p .l,.p .e,.p .dh,.p .u,.p .n,.aa].map oral] := by decide +kernel

theorem controls :
    run phal .nom 2 {here with host := .named .idam} {} = [] ∧
    run phal .loc 1 {now with connected := false} {} = [] ∧
    run phal .loc 1 {now with origin := .acc} {} = [] ∧
    run phal .loc 2 here {} = [] ∧
    read ([.p .e,.p .t,.p .r,.aa].map oral) = none ∧
    read ([.p .e,.p .dh,.p .u,.p .n,.p .a].map oral) = none ∧
    read ([.p .a,.p .t,.p .r,.p .a].map oral) = none := by decide +kernel

end Panini.Whole.VowelAdverb
