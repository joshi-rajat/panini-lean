import Panini.Certified.Technical
import Panini.Grammar.RetroflexDomain
import Panini.Whole.GradeContact

/-!
# Locating -at in an unsplit imitation before iti

GradeContact.Input asks the caller for the front, its last consonant,
the penult and the final. Here the entire last utterance is one list.
For a single imitation the relevant -at is the whole ṭi. For a proposed
repetition only the final t can be absorbed, so read the upadhā and
the final separately. These are two ways to identify the particular
sounds of 6.1.98–99. Neither designation itself licenses a deletion.

Kāśikā, using the numbering in the commentary headings
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.65.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.98.htm
  gives paṭiti, ghaṭiti and the extra multiple-vowel condition.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.99.htm
  gives paṭatpaṭaditi and paṭatpaṭeti as the repeated alternatives.

Assume a noise imitation in close contact with iti, with optional
previous utterance and provenance. GradeContact checks that earlier
occurrence. Its unaccented Sound alphabet, consonant before -at and
unchanged inter-copy contact remain in force. No ḍāc or semantics of
doubling. Rejections exclude only this analysis. The near misses at
the end test the model and are not asserted as source examples.
-/

namespace Panini.Whole.BasisEdge

open Certified.Technical (tiRun penRun exactTi exactUpadha)
open Grammar.RetroflexDomain (slp)
open GradeContact (Word Prior spell)
open Certified.ConsonantChoice (Vowel)

structure Input where
  body : Word
  prior : Option Prior := none

def window (w : Word) (paired : Bool) :=
  if paired then penRun (w.map slp,'a') && w.getLast? == some .t
  else tiRun (w.map slp,['a','t'])

/-- Lift a two-segment location on the SLP1 projection back to the
original sound list. The earlier material is never transliterated back. -/
private theorem lift_at {w : Word} {l : List Char} {z : Char}
    (e : w.map slp = l ++ ['a',z]) :
    ∃ p stop, w = p ++ [.a,stop] ∧ slp stop = z := by
  obtain ⟨p,r,rfl,_,h⟩ := List.map_eq_append_iff.mp e
  obtain ⟨vow,s,rfl,hv,hs⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨stop,rfl,ht⟩ := List.map_eq_singleton_iff.mp hs
  have a : vow = .a := by cases vow <;> first | rfl | contradiction
  exact ⟨p,stop,by rw [a],ht⟩

theorem window_iff (w : Word) (paired : Bool) :
    window w paired = true ↔ ∃ k, w = k ++ [.a,.t] := by
  cases paired
  · change tiRun (w.map slp,['a','t']) = true ↔ _
    rw [exactTi.iff_spec]
    constructor
    · rintro ⟨l,vow,r,e,_,_,h⟩
      change ['a','t'] = vow :: r at h
      cases h
      obtain ⟨k,stop,eq,ht⟩ := lift_at e
      have a : stop = .t := by cases stop <;> first | rfl | contradiction
      exact ⟨k,by rw [eq,a]⟩
    · rintro ⟨k,rfl⟩
      exact ⟨k.map slp,'a',['t'],List.map_append,by decide,
        by simp [Certified.Technical.SilentCoda,Batch.B004.vowel],rfl⟩
  · change (penRun (w.map slp,'a') && w.getLast? == some .t) = true ↔ _
    rw [Bool.and_eq_true,exactUpadha.iff_spec,beq_iff_eq]
    constructor
    · rintro ⟨⟨l,z,e⟩,h⟩
      obtain ⟨k,stop,eq,_⟩ := lift_at e
      have a : stop = .t := by simpa [eq] using h
      exact ⟨k,by rw [eq,a]⟩
    · rintro ⟨k,rfl⟩
      exact ⟨⟨k.map slp,'t',List.map_append⟩,by simp⟩

def recover (x : Input) : Option (Word × Sound) :=
  if window x.body x.prior.isSome then
    let core := x.body.dropLast.dropLast
    core.getLast?.map fun con => (core.dropLast,con)
  else none

theorem recover_iff (x : Input) (p : Word) (con : Sound) :
    recover x = some (p,con) ↔ x.body = p ++ [con,.a,.t] := by
  unfold recover
  constructor
  · intro h
    split at h
    · rename_i good
      obtain ⟨k,e⟩ := (window_iff ..).mp good
      rw [e] at h
      have d : (k ++ [.a,.t] : Word).dropLast.dropLast = k := by simp
      simp only [d,Option.map_eq_some',Prod.mk.injEq] at h
      obtain ⟨_,hc,rfl,rfl⟩ := h
      obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp hc
      simp [e]
    · contradiction
  · intro e
    have good := (window_iff x.body x.prior.isSome).mpr
      ⟨p ++ [con],by simp [e]⟩
    rw [if_pos good,e]
    simp

def feed (x : Input) (p : Word) (con : Sound) : GradeContact.Input :=
  ⟨p,con,.a,.t,true,x.prior,[.i,.t,.i],true⟩

def run (x : Input) : List Word :=
  (recover x).toList.flatMap fun (p,con) => GradeContact.run (feed x p con)

def Site (x : Input) (p : Word) (con : Sound) :=
  x.body = p ++ [con,.a,.t] ∧ ¬ Vowel con ∧ ∃ vow ∈ p ++ [con], Vowel vow

def Domain (x : Input) :=
  (∃ p con, Site x p con) ∧ (x.prior = none ∨ x.prior = some (.whole,x.body))

def Reading (x : Input) (o : Word) :=
  ∃ p con, Site x p con ∧
    ((x.prior = none ∧ o = (p ++ [con]) ++ [.i,.t,.i]) ∨
     (x.prior = some (.whole,x.body) ∧
       (o = x.body ++ (p ++ [con]) ++ [.a,.d,.i,.t,.i] ∨
        o = x.body ++ (p ++ [con]) ++ [.e,.t,.i])))

-- connects: Panini.Certified.Technical | Panini.Whole.GradeContact | sound_complete | The unsplit occurrence supplies either the whole -at or the upadhā and final stop for the choice between vowel merger and voicing.
theorem sound_complete (x : Input) (o : Word) : o ∈ run x ↔ Reading x o := by
  simp only [run,List.mem_flatMap,Prod.exists,Option.mem_toList,Option.mem_def,
    recover_iff,GradeContact.complete,Reading,Site,and_assoc]
  apply exists_congr
  intro p
  apply exists_congr
  intro con
  apply and_congr_right
  intro e
  simp [GradeContact.Surface,GradeContact.Frame,GradeContact.Shape,
    GradeContact.Input.word,GradeContact.Input.core,feed,e,and_assoc]

def grammar : Pass Input Unit Word where
  accepts := Domain
  allows x _ o := Reading x o
  run x := (run x).map fun o => ((),o)
  checked := by
    rintro x ⟨⟩ o
    simp [sound_complete]
  progress := by
    intro x
    constructor
    · rintro ⟨⟨p,con,s⟩,h|h⟩
      · exact ⟨(),_,p,con,s,.inl ⟨h,rfl⟩⟩
      · exact ⟨(),_,p,con,s,.inr ⟨h,.inr rfl⟩⟩
    · rintro ⟨_,_,p,con,s,⟨h,_⟩|⟨h,_⟩⟩
      · exact ⟨⟨p,con,s⟩,.inl h⟩
      · exact ⟨⟨p,con,s⟩,.inr h⟩

theorem progress (x : Input) : Domain x ↔ run x ≠ [] := by
  simpa [grammar] using grammar.productive x

/-- Structural list operations and one optional handoff. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  unfold run
  cases recover x with
  | none => simp
  | some pair =>
    obtain ⟨p,con⟩ := pair
    simpa using GradeContact.bound (feed x p con)

def patat : Word := [.p,.a,.«ṭ»,.a,.t]

theorem cited :
    (run ⟨patat,none⟩).map spell = ["paṭiti"] ∧
    (run ⟨[.gh,.a,.«ṭ»,.a,.t],none⟩).map spell = ["ghaṭiti"] ∧
    (run ⟨patat,some (.whole,patat)⟩).map spell =
      ["paṭatpaṭaditi","paṭatpaṭeti"] := by decide

/-- An earlier -at cannot serve across a trailing stop. A genuine -at
in a monosyllable reaches the next stage but fails its vowel count. -/
theorem controls :
    recover ⟨patat ++ [.k],none⟩ = none ∧
    recover ⟨patat ++ [.k],some (.whole,patat ++ [.k])⟩ = none ∧
    recover ⟨[.«ś»,.r,.a,.t],none⟩ = some ([.«ś»],.r) ∧
    run ⟨[.«ś»,.r,.a,.t],none⟩ = [] ∧
    run ⟨patat,some (.independent,patat)⟩ = [] ∧
    "paṭatpaṭiti" ∉ (run ⟨patat,some (.whole,patat)⟩).map spell := by decide

end Panini.Whole.BasisEdge
