import Panini.Whole.EchoAddress

/-! Align both copies with the same underlying phone sequence. -/

namespace Panini.Whole.Echo
open Batch Certified
open B183 (Contour nighata)
open Pluta (Beat Scan)

abbrev Tracks := List Beat × List Beat

def scans (q : Request) (h : WordPath) (p : Pair) : Option Tracks := do
  let xs ← Pluta.parse q.noun h (Address.high q.noun)
  let ys ← Pluta.parse q.noun h p.lower
  return (xs,ys)

def Aligned (q : Request) (h : WordPath) (p : Pair) (t : Tracks) :=
  Scan q.noun h (Address.high q.noun) t.1 ∧ Scan q.noun h p.lower t.2

theorem alignment (q : Request) (h : WordPath) (p : Pair) (t : Tracks) :
    scans q h p = some t ↔ Aligned q h p t := by
  obtain ⟨x,y⟩ := t
  simp [scans,Aligned,Option.bind_eq_some,Pluta.parse_iff]

theorem tracks (q : Request) (h : WordPath) (w : String) (p : Pair)
    (a : Double q h w p) :
    ∃ t, Aligned q h p t := by
  obtain ⟨xs,k,_⟩ := Pluta.parsed (independent q h w p a).1
  have v : Scan q.noun h (Address.high q.noun) xs := (Pluta.parse_iff ..).mp k
  obtain ⟨ps,b,c,d⟩ := v
  have n : p.lower.length = (Address.high q.noun).length := a.2.2.2.2.2.2.1
  have m : (Pluta.sites ps).length = p.lower.length := by
    rw [n,← c,List.length_map]
    simpa using congrArg List.length d
  obtain ⟨ys,j⟩ := (Pluta.assigned ..).mpr m
  exact ⟨(xs,ys),⟨ps,b,c,d⟩,ps,b,(Pluta.assign_iff ..).mp j⟩

theorem common {q : Request} {h : WordPath} {p : Pair} {t : Tracks}
    (b : Aligned q h p t) :
    t.1.map Beat.site = t.2.map Beat.site ∧ t.1 ≠ [] ∧ t.2 ≠ [] := by
  obtain ⟨⟨ps,u,c,d⟩,⟨rs,v,e,_⟩⟩ := b
  have y : ps = rs :=
    Option.some.inj (((Grammar.Phonemes.readSLP_iff ..).mpr u).symm.trans
      ((Grammar.Phonemes.readSLP_iff ..).mpr v))
  have s : t.1.map Beat.site = t.2.map Beat.site := by rw [c,e,y]
  have z : t.1 ≠ [] := by
    intro m
    simp [m,Address.pattern_iff] at d
  exact ⟨s,z,by intro m; simp [m,z] at s⟩

theorem parallel {q : Request} {h : WordPath} {w : String} {p : Pair} {t : Tracks}
    (a : Double q h w p) (b : Aligned q h p t) :
    t.1.map Beat.pitch = .high :: List.replicate (B132.nuclei q.noun.code) .low ∧
    t.2.map Beat.pitch = List.replicate (B132.nuclei q.noun.code + 1) .low := by
  obtain ⟨⟨_,_,_,v⟩,⟨_,_,_,u⟩⟩ := b
  have e : p.lower = nighata (Address.high q.noun) := (Repetition.low_track ..).mpr
    a.2.2.2.2.2.2
  simp [v,u,e,nighata,Address.pattern_iff,List.map_replicate,Pluta.tone]

end Panini.Whole.Echo
