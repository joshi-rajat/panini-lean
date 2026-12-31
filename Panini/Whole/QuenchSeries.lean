import Panini.Whole.QuenchRead

/-!
# Mixed sequences of bare and joined predicates

No tag distinguishes a bare finite word from the output of a contact.
Decide from the sound, then transfer every history to the earlier
sequence problem. The time of each utterance is a present witness.
-/

namespace Panini.Whole.Quench
open Batch.B063 (Count)
open Sight (Side Sentence Participant)
open Series (Pair)

def normalize (w : Sentence) : Sentence :=
  match decode w.2.2 with
  | none => w
  | some (_,n) => citation w n

theorem apart (e : Sight.Event) (n : Count) :
    decode (Sight.finite e n) = none := by
  cases e <;> cases n <;> decide +kernel

theorem bare {x y : Participant} {w : Sentence} {a : Side}
    (k : Series.Says x y w a) : decode w.2.2 = none := by
  obtain ⟨_,h⟩ := k
  obtain ⟨_,⟨_,_,_,d⟩,_⟩ := (Sight.exact ..).mp h
  exact d ▸ apart _ _

def Utter (x y : Participant) (w : Sentence) (a : Side) :=
  Series.Says x y w a ∨ ∃ c, w ∈ run (Series.scene x y .drink) a c

theorem utter_iff (x y : Participant) (w : Sentence) (a : Side) :
    Utter x y w a ↔ Series.Says x y (normalize w) a := by
  constructor
  · rintro (h|⟨c,h⟩)
    · rwa [normalize,bare h]
    · obtain ⟨n,d,k⟩ := (restores ..).mp h
      rw [normalize,d]
      exact ⟨_,k⟩
  · unfold normalize
    cases t : decode w.2.2 with
    | none => exact Or.inl
    | some p =>
      rcases p with ⟨c,n⟩
      rintro ⟨e,h⟩
      obtain ⟨_,⟨_,_,_,g⟩,_⟩ := (Sight.exact ..).mp h
      have eq : Sight.Event.drink = e := ((Sight.identifies ..).mp g).1
      subst e
      exact .inr ⟨c,(restores ..).mpr ⟨_,t,h⟩⟩

def Story (x y : Participant) : List Sentence → List Side → Prop
  | [],[] => True
  | w::ws,a::l => Utter x y w a ∧ Story x y ws l
  | _,_ => False

-- connects: Panini.Whole.SeriesHistory | Panini.Whole.QuenchRead | transfer | Infer bare versus connected pronunciation from each word without changing the participants or direction of any event.
theorem transfer (x y : Participant) (ws : List Sentence) (l : List Side) :
    Story x y ws l ↔ Series.Tells x y (ws.map normalize) l := by
  induction ws generalizing l with
  | nil => cases l <;> rfl
  | cons w ws ih =>
    cases l <;> simp [Story,Series.Tells,utter_iff,ih]

def analyses (u : Sentence) (us : List Sentence) :=
  Series.explanations (normalize u) (us.map normalize)

theorem all_pairs (u : Sentence) (us : List Sentence) (p : Pair) (l : List Side) :
    (p,l) ∈ analyses u us ↔ ∃ x y, Series.Shared x y p ∧ Story x y (u::us) l := by
  simp only [analyses,Series.exact,transfer,List.map_cons]

theorem recover (u : Sentence) (us : List Sentence) :
    analyses u us ≠ [] ↔ ∃ x y l, Story x y (u::us) l := by
  constructor
  · intro h
    obtain ⟨⟨p,l⟩,k⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨x,y,_,t⟩ := (all_pairs ..).mp k
    exact ⟨x,y,l,t⟩
  · rintro ⟨x,y,l,t⟩
    have k := (transfer ..).mp t
    rw [List.map_cons] at k
    obtain ⟨_,a⟩ := (List.forall_mem_cons.mp ((Series.coherent ..).mp ⟨l,k⟩)).1
    obtain ⟨p,s⟩ := Series.start a
    exact List.ne_nil_of_mem ((all_pairs ..).mpr ⟨x,y,s,t⟩)

theorem fast (u : Sentence) (us : List Sentence) :
    Series.quick (normalize u) (us.map normalize) = (analyses u us).length ∧
      (analyses u us).Nodup :=
  ⟨Series.count_all ..,Series.distinct_explanations ..⟩

end Panini.Whole.Quench
