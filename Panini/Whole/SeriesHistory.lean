import Panini.Whole.SeriesRead

/-!
# All role assignments for an arbitrary nonempty sequence

Compare a search that knows no counts, stems or verbs against the forward
grammar supplied with two concrete participants for the whole sequence.
The list of agent positions is ordered. Repeated clauses need separate
positions, even if they have the very same spelling.
-/

namespace Panini.Whole.Series
open Hearing
open Sight (Side Sentence Participant)

def Tells (x y : Participant) : List Sentence → List Side → Prop
  | [],[] => True
  | w::ws,a::l => Says x y w a ∧ Tells x y ws l
  | _,_ => False

def histories (p : Pair) : List Sentence → List (List Side)
  | [] => [[]]
  | u::us => (roles p u).flatMap fun a => (histories p us).map (a :: ·)

theorem history {x y : Participant} {p : Pair} (s : Shared x y p)
    (ws : List Sentence) (l : List Side) :
    l ∈ histories p ws ↔ Tells x y ws l := by
  induction ws generalizing l with
  | nil => cases l <;> simp [histories,Tells]
  | cons u us ih =>
    cases l <;> simp [histories,Tells,clause s,ih]

theorem size (x y : Participant) (ws : List Sentence) (l : List Side)
    (h : Tells x y ws l) : l.length = ws.length := by
  induction ws generalizing l with
  | nil => cases l <;> simp_all [Tells]
  | cons w ws ih =>
    cases l with
    | nil => contradiction
    | cons a l => exact congrArg Nat.succ (ih l h.2)

theorem coherent (x y : Participant) (ws : List Sentence) :
    (∃ l, Tells x y ws l) ↔ ∀ u ∈ ws, ∃ a, Says x y u a := by
  induction ws with
  | nil => exact ⟨by simp,fun _ => ⟨[],trivial⟩⟩
  | cons w ws ih =>
    rw [List.forall_mem_cons,← ih]
    constructor
    · rintro ⟨_|⟨a,l⟩,h⟩
      · contradiction
      · exact ⟨⟨a,h.1⟩,l,h.2⟩
    · rintro ⟨⟨a,k⟩,l,t⟩
      exact ⟨a::l,k,t⟩

theorem start {x y : Participant} {w : Sentence} {a : Side} (h : Says x y w a) :
    ∃ p, Shared x y p := by
  obtain ⟨e,t⟩ := h
  obtain ⟨c,r,_,_,_,f,g⟩ := (recover ..).mp t
  exact ⟨pair r,c.1,f,g⟩

theorem complete (w : Sentence) (ws : List Sentence) (l : List Side) :
    (∃ p ∈ observed w ws, l ∈ histories p (w::ws)) ↔
      ∃ x y, Tells x y (w::ws) l := by
  constructor
  · rintro ⟨p,_,d⟩
    exact ⟨_,_,(history (sample_pair p) ..).mp d⟩
  · rintro ⟨x,y,h⟩
    have f := (coherent ..).mp ⟨l,h⟩
    obtain ⟨_,a⟩ := f w (by simp)
    obtain ⟨p,s⟩ := start a
    exact ⟨p,(readings s ..).mpr f,(history s ..).mpr h⟩

theorem progress (w : Sentence) (ws : List Sentence) :
    observed w ws ≠ [] ↔ ∃ x y l, Tells x y (w::ws) l := by
  constructor
  · intro h
    obtain ⟨p,d⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨_,_,(coherent ..).mpr ((readings (sample_pair p) ..).mp d)⟩
  · rintro ⟨x,y,l,h⟩
    obtain ⟨_,d,_⟩ := (complete ..).mpr ⟨x,y,h⟩
    exact List.ne_nil_of_mem d

theorem unique_histories (p : Pair) (ws : List Sentence) :
    (histories p ws).Nodup := by
  induction ws with
  | nil => simp [histories]
  | cons u us ih =>
    have k : (roles p u).Nodup := (show sides.Nodup by decide).filter _
    rw [histories,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro a _
      rw [List.pairwise_map]
      exact List.Pairwise.imp (by intro x y ne eq; exact ne (List.cons.inj eq).2) ih
    · apply List.Pairwise.imp _ k
      intro a b ne x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact fun e => ne (List.cons.inj e).1

end Panini.Whole.Series
