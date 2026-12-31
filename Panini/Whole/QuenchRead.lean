import Panini.Whole.QuenchRun

/-!
# Reconstructing the hidden boundary without splitting the joined word

For this inventory the audible right edge identifies the adverb and
the number of the verb, even with optional treatment of final i.
The possible noun entries and the agent can then be recovered by the
citation-form reader. Neither a dictionary nor a supplied cue is needed.
-/

namespace Panini.Whole.Quench
open Hearing
open Batch.B063 (Count)
open DrinkGrade (Cue)
open Sight (Side Sentence Scene)

def decode (v : String) : Option (Cue × Count) :=
  ([Cue.place,.time].flatMap fun c =>
    [Count.sg,.du,.pl].map (c,·)).find? fun p => (sound p.1 p.2).contains v

theorem decoder (v : String) (c : Cue) (n : Count) :
    decode v = some (c,n) ↔ v ∈ sound c n := by
  constructor
  · intro h
    have k := List.find?_some h
    exact List.contains_iff_mem.mp k
  · have d : ∀ s ∈ sound c n, decode s = some (c,n) := by
      cases c <;> cases n <;> decide +kernel
    exact d v

def citation (u : Sentence) (n : Count) : Sentence :=
  (u.1,u.2.1,Sight.finite .drink n)

-- connects: Panini.Whole.QuenchRun | Panini.Whole.SightSentence | restores | The joined form identifies its cue and the exact pause form, including a dual whose s has disappeared in connected speech.
theorem restores (x : Scene) (a : Side) (c : Cue) (w : Sentence) :
    w ∈ run x a c ↔ ∃ n, decode w.2.2 = some (c,n) ∧ citation w n ∈ Sight.run x a := by
  simp only [exact,Means,Joined,decoder,Sight.exact,Sight.Means,Sight.Word,citation]
  constructor
  · rintro ⟨d,⟨e,t,n,h,q⟩,f,g⟩
    exact ⟨n,q,d,⟨t,n,h,by rw [e]⟩,f,g⟩
  · rintro ⟨n,q,d,⟨t,m,h,k⟩,f,g⟩
    obtain ⟨e,rfl⟩ := (Sight.identifies ..).mp k
    exact ⟨d,⟨e.symm,t,n,h,q⟩,f,g⟩

def parse (u : Sentence) : List (Cue × Reading) :=
  match decode u.2.2 with
  | none => []
  | some (c,n) => (Hearing.parse (citation u n)).map (c,·)

theorem parse_iff (u : Sentence) (c : Cue) (r : Reading) :
    (c,r) ∈ parse u ↔ ∃ n, decode u.2.2 = some (c,n) ∧ r ∈ Hearing.parse (citation u n) := by
  unfold parse
  cases t : decode u.2.2 with
  | none => simp
  | some p =>
    rcases p with ⟨d,n⟩
    by_cases e : c = d
    · subst d; simp
    · simp [e,Ne.symm e]

theorem distinct (u : Sentence) : (parse u).Nodup := by
  unfold parse
  split
  · simp
  · rename_i c n _
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (by intro x y ne eq; exact ne (Prod.mk.inj eq).2)
      (Hearing.distinct _)

theorem hear (x : Scene) (a : Side) (c : Cue) (w : Sentence) :
    w ∈ run x a c ↔ Context x ∧ ∃ r, (c,r) ∈ parse w ∧ Matches x a r := by
  simp only [restores,recover,parse_iff]
  constructor
  · rintro ⟨n,d,h,r,k,t⟩
    exact ⟨h,r,⟨n,d,k⟩,t⟩
  · rintro ⟨h,r,⟨n,d,k⟩,t⟩
    exact ⟨n,d,h,r,k,t⟩

theorem complete (w : Sentence) :
    parse w ≠ [] ↔ ∃ x a c, w ∈ run x a c := by
  constructor
  · intro h
    obtain ⟨⟨c,r⟩,t⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨n,d,k⟩ := (parse_iff ..).mp t
    exact ⟨_,_,c,(restores ..).mpr ⟨n,d,Hearing.sound _ _ k⟩⟩
  · rintro ⟨x,a,c,h⟩
    obtain ⟨_,_,d,_⟩ := (hear ..).mp h
    exact List.ne_nil_of_mem d

end Panini.Whole.Quench
