import Panini.Whole.AdhyaReader

/-!
# Separate the choices visible on the page

For an eligible command the language is the product of the common
degrees with the correct contour, the personal series and the
available nasal spellings at the command boundary.
-/

namespace Panini.Whole.Adhya
open Batch
open Nitya (Level)
open B018 (Pada)

def texts (q : Quality) (b : Naya.Pre) (ls : List Level) (ps : List Pada) :=
  ls.flatMap fun l => ps.flatMap fun p => (table (openVerb b)).map (written q l b p)

theorem language (a : Bool) (x : Input) (h : Naya.Eligible x.command) :
    (grammar a).outputs x = texts x.quality x.command.pre (options a x) (Naya.series x.command) := by
  change ((run a x).map Prod.snd) = _
  simp only [run,pathsFor,Naya.enumerate x.command h,List.flatMap_map,Naya.put,follow,
    atNoun,atCommand,only,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_map,
    List.map_flatMap,Function.comp_def]
  rfl

theorem one_word {q l b p v q' l' b' p' v'}
    (h : v ∈ table (openVerb b)) (k : v' ∈ table (openVerb b'))
    (e : written q l b p v = written q' l' b' p' v') :
    q = q' ∧ l = l' ∧ b = b' ∧ p = p' ∧ v = v' := by
  have f := (read_iff _ (Code.mk q l b p v)).mpr ⟨h,rfl⟩
  have g := (read_iff _ (Code.mk q' l' b' p' v')).mpr ⟨k,rfl⟩
  change read (written q l b p v) = _ at f
  rw [Code.write] at g
  rw [e,g] at f
  exact Code.mk.inj (Option.some.inj f.symm)

theorem distinct (q : Quality) (b : Naya.Pre) (ls : List Level) (ps : List Pada)
    (h : ls.Nodup) (j : ps.Nodup) :
    (texts q b ls ps).Nodup := by
  have k : (table (openVerb b)).Nodup := by cases b <;> decide
  refine List.pairwise_flatMap.mpr ⟨fun l _ => ?_,?_⟩
  · refine List.pairwise_flatMap.mpr ⟨fun p _ => List.pairwise_map.mpr ?_,?_⟩
    · exact List.Pairwise.imp_of_mem
        (fun a c d e => d (one_word a c e).2.2.2.2) k
    · refine List.Pairwise.imp ?_ j
      rintro p r ne _ i _ t eq
      obtain ⟨_,m,rfl⟩ := List.mem_map.mp i
      obtain ⟨_,n,rfl⟩ := List.mem_map.mp t
      exact ne (one_word m n eq).2.2.2.1
  · refine List.Pairwise.imp ?_ h
    rintro l r ne _ i _ t eq
    obtain ⟨_,_,i⟩ := List.mem_flatMap.mp i
    obtain ⟨_,_,t⟩ := List.mem_flatMap.mp t
    obtain ⟨_,m,rfl⟩ := List.mem_map.mp i
    obtain ⟨_,n,rfl⟩ := List.mem_map.mp t
    exact ne (one_word m n eq).2.1

theorem product (q : Quality) (b : Naya.Pre) (ls : List Level) (ps : List Pada) :
    (texts q b ls ps).length = ls.length * (ps.length * (table (openVerb b)).length) := by
  simp only [texts,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]

end Panini.Whole.Adhya
