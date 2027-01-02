import Panini.Whole.DeclRepresent
import Panini.Whole.DeclListen

/-!
# Does every unsegmented reading have a consistent scene?

Forget participant indices and preserve grammatical number. Each
successful division of the unspaced nominal sequence gives a witness
with a single agent and fresh indices for nonagents. Conversely every
consistent derivation, with any indices and any positive counts, is
recovered in those observable fields.

The word order, initial short-a restriction and ordinary contact
assumptions are those of DeclLine. The search has no dictionary and
does not presume the number of nouns. It returns formal candidates,
including strings a lexicon or a valency test could exclude.
-/

namespace Panini.Whole.DeclInverse
open Batch Certified
open B063 (Count)
open DeclLine (Frame Item Pieces)
open DeclChunk (Tag frame)
open DeclRepresent (items Matches)
open DeclListen (blocks read)
open DrinkGrade (Cue tail)
open Sight (Event)

/-- Matching successive chunks cancels the known adverb tail. -/
theorem alignment (m : Count) (first : Bool) (q : Cue) (i : Nat) (zs : List Tag) (w : String) :
    Pieces (frame m) q first (items i zs) w ↔ ∃ u, w = u ++ tail q ∧ zs ∈ blocks m first u := by
  induction zs generalizing first i w with
  | nil =>
    simp [items,Pieces,DeclListen.empty]
  | cons z zs ih =>
    rw [items,Pieces]
    constructor
    · rintro ⟨s,t,p,h,rfl⟩
      obtain ⟨u,rfl,b⟩ := (ih ..).mp h
      exact ⟨z.body ++ s ++ u,(String.append_assoc ..).symm,(DeclListen.cons ..).mpr
        ⟨_,_,rfl,(DeclChunk.exact _ _ _ _ i).mpr ⟨s,p,rfl⟩,b⟩⟩
    · rintro ⟨u,rfl,k⟩
      obtain ⟨p,t,rfl,l,j⟩ := (DeclListen.cons ..).mp k
      obtain ⟨s,v,rfl⟩ := (DeclChunk.exact _ _ _ _ i).mp l
      exact ⟨s,t ++ tail q,v,(ih ..).mpr ⟨_,rfl,j⟩,String.append_assoc ..⟩

/-- Require concrete requests, an actor and a nonempty sequence of
mentions with one consistent count for each participant. -/
def Realizes (t : Tense.Calendar) (w : String) (zs : List Tag) (q : Cue) (e : Event) (m : Count) :=
  ∃ (f : Frame) (x : Item) (xs : List Item) (a : FordAdverb.Request),
    a.cue = q ∧ Nominal.Numbered f.actor.count m ∧ Matches zs (x :: xs) ∧
    w ∈ DeclIdentity.run f x xs a e t

-- connects: Panini.Whole.DeclListen | Panini.Whole.DeclIdentity | inverse | The chart returns every licensed sequence of labels and each has one consistent scene with the same verb and adverb.
theorem inverse (t : Tense.Calendar) (w : String) (zs : List Tag) (q : Cue) (e : Event) (m : Count) :
    Realizes t w zs q e m ↔ Tense.Present t ∧ (zs,q,e,m) ∈ read w := by
  rw [DeclListen.read_iff]
  constructor
  · rintro ⟨f,x,xs,a,rfl,hm,d,g⟩
    obtain ⟨_,_,p,v,k,h,l,u⟩ := (DeclIdentity.complete ..).mp g
    have eq := Construction.number_unique h hm
    subst k
    obtain ⟨r,rfl,b⟩ := (alignment ..).mp (DeclRepresent.transfer hm d u 0)
    refine ⟨p,?_,r,l,b⟩
    rintro rfl
    exact d
  · rintro ⟨p,h,u,k,j⟩
    cases zs with
    | nil => contradiction
    | cons z zs =>
      have r := (alignment m true q 0 (z :: zs) _).mpr ⟨u,rfl,j⟩
      exact ⟨frame m,z.item 0,items 1 zs,VowelScene.plain q,rfl,DeclChunk.number _,
        DeclRepresent.canonical 0 (z :: zs),(DeclIdentity.complete ..).mpr
          ⟨DeclRepresent.identity r,VowelScene.genuine _,p,_,m,DeclChunk.number _,k,r⟩⟩

/-- No loss from replacing supplied identities by a representative.
This also applies to the locally licensed pass, even when its original
indices were inconsistent, since they are absent from the observation. -/
theorem restore {f : Frame} {x : Item} {xs : List Item} {a : FordAdverb.Request} {e : Event}
    {t : Tense.Calendar} {w : String} (h : w ∈ DeclLine.run f x xs a e t) :
    ∃ zs m, Matches zs (x :: xs) ∧ Nominal.Numbered f.actor.count m ∧
      (zs,a.cue,e,m) ∈ read w ∧ Realizes t w zs a.cue e m := by
  obtain ⟨_,p,v,m,hm,g,u⟩ := (DeclLine.complete ..).mp h
  obtain ⟨zs,d,r⟩ := DeclRepresent.represent hm u 0
  obtain ⟨b,rfl,y⟩ := (alignment ..).mp r
  have j : (zs,a.cue,e,m) ∈ read w := (DeclListen.read_iff ..).mpr
    ⟨by rintro rfl; exact d,b,g,y⟩
  exact ⟨zs,m,d,hm,j,(inverse ..).mpr ⟨p,j⟩⟩

theorem rejected (t : Tense.Calendar) (h : Tense.Present t) (w : String) :
    read w = [] ↔ ¬∃ zs q e m, Realizes t w zs q e m := by
  constructor
  · rintro a ⟨zs,q,e,m,b⟩
    have k := ((inverse ..).mp b).2
    rw [a] at k
    contradiction
  · intro r
    apply Classical.byContradiction
    intro k
    obtain ⟨⟨zs,q,e,m⟩,b⟩ := List.exists_mem_of_ne_nil _ k
    exact r ⟨zs,q,e,m,(inverse ..).mpr ⟨h,b⟩⟩

end Panini.Whole.DeclInverse
