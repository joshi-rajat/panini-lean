import Panini.Whole.AdhyaSamples

/-!
# Exact vocabulary over all requests in the fragment

Every accepted code has a witness. For a fixed request a written
expression also recovers its whole stored trace, independently of
which of the two nominal conflict procedures was used.
-/

namespace Panini.Whole.Adhya
open Batch
open B018 (Pada)

def codes : List Code :=
  [Quality.wealthy,.delicate].flatMap fun q =>
    levels.flatMap fun l =>
      [Naya.Pre.aa,.upa,.pra,.pari].flatMap fun b =>
        [Pada.parasmai,.atmane].flatMap fun p =>
          (table (openVerb b)).map (Code.mk q l b p)

theorem code_iff (c : Code) : c ∈ codes ↔ Legal c := by
  obtain ⟨q,l,b,p,v⟩ := c
  have f : q ∈ [Quality.wealthy,.delicate] := by cases q <;> decide
  have g : l ∈ levels := by cases l <;> decide
  have h : b ∈ [Naya.Pre.aa,.upa,.pra,.pari] := by cases b <;> decide
  have i : p ∈ [Pada.parasmai,.atmane] := by cases p <;> decide
  simp only [codes,List.mem_flatMap,List.mem_map,Code.mk.injEq,Legal]
  exact ⟨by rintro ⟨_,_,_,_,_,_,_,_,_,m,rfl,rfl,rfl,rfl,rfl⟩; exact m,
    fun m => ⟨_,f,_,g,_,h,_,i,_,m,rfl,rfl,rfl,rfl,rfl⟩⟩

def vocabulary := codes.map Code.write

theorem language_iff (a : Bool) (w : String) :
    w ∈ vocabulary ↔ ∃ x, w ∈ (grammar a).outputs x := by
  rw [vocabulary,List.mem_map]
  constructor
  · rintro ⟨c,j,rfl⟩
    exact ⟨_,reaches a c ((code_iff ..).mp j)⟩
  · rintro ⟨x,h⟩
    obtain ⟨c,k,_⟩ := (reader ..).mp h
    obtain ⟨v,f⟩ := (read_iff ..).mp k
    exact ⟨c,(code_iff ..).mpr v,f.symm⟩

theorem unique_code {c d : Code} (m : Legal c) (n : Legal d)
    (h : c.write = d.write) : c = d := by
  have j := roundtrip c m
  rw [h,roundtrip d n] at j
  exact Option.some.inj j.symm

theorem seventy_two : vocabulary.length = 72 ∧ vocabulary.Nodup := by
  rw [vocabulary,List.length_map]
  have h : codes.Nodup := by decide
  refine ⟨by decide,List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ h)⟩
  exact fun a b c d => c (unique_code ((code_iff _).mp a) ((code_iff _).mp b) d)

theorem unique {a b : Bool} {x : Input} {w : String} {t u : Trace}
    (h : (t,w) ∈ run a x) (j : (u,w) ∈ run b x) : t = u := by
  obtain ⟨m,rfl⟩ := (exact ..).mp h
  obtain ⟨n,f⟩ := (exact ..).mp j
  obtain ⟨r,i⟩ := (normal ..).mp m
  obtain ⟨s,k⟩ := (normal ..).mp n
  change spell x t = spell x u at f
  rw [i,k] at f
  obtain ⟨_,e,_,g,v⟩ := one_word r.2.2.2 s.2.2.2
    (show written x.quality t.degree x.command.pre t.verb.choice t.right =
      written x.quality u.degree x.command.pre u.verb.choice u.right from f)
  rw [i,e,g,v,← k]

end Panini.Whole.Adhya
