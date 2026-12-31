import Panini.Whole.HearingDictionary

/-!
# Inferring the same two groups from several clauses

Each observation is one Sight triple at pause. The position of each
group is fixed by the question. Lexical entries, counts, predicates
and agent assignments are unknown. Independent predicates may describe
the same pair in either direction, including repeated observations.
We supply co-reference, not a rule for inferring it from discourse.
-/

namespace Panini.Whole.Series
open Hearing
open Sight (Side Sentence Participant Event Scene)

abbrev Pair := Group × Group
def pair (r : Reading) : Pair := (r.first,r.second)

def seeds (w : Sentence) := Unknown.unique ((parse w).map pair)

def roles (p : Pair) (w : Sentence) :=
  sides.filter fun a => (parse w).any fun r => pair r == p && r.agent == a

theorem option_iff (p : Pair) (w : Sentence) (a : Side) :
    a ∈ roles p w ↔ ∃ r ∈ parse w, pair r = p ∧ r.agent = a := by
  have k : a ∈ sides := by cases a <;> decide
  simp [roles,k]

theorem seed_iff (w : Sentence) (p : Pair) :
    p ∈ seeds w ↔ ∃ a, a ∈ roles p w := by
  rw [seeds,Unknown.mem_unique,List.mem_map]
  simp only [option_iff]
  exact ⟨fun ⟨r,h,d⟩ => ⟨_,r,h,d,rfl⟩,fun ⟨_,r,h,d,_⟩ => ⟨r,h,d⟩⟩

def observed (w : Sentence) (ws : List Sentence) :=
  (seeds w).filter fun p => ws.all fun u => (seeds u).contains p

theorem observe (w : Sentence) (ws : List Sentence) (p : Pair) :
    p ∈ observed w ws ↔ ∀ u ∈ w::ws, ∃ a, a ∈ roles p u := by
  simp [observed,List.forall_mem_cons,seed_iff]

theorem distinct (w : Sentence) (ws : List Sentence) :
    (observed w ws).Nodup := (Unknown.nodup _).filter _

def scene (x y : Participant) (e : Event) : Scene :=
  ⟨3,e,(PresentGrade.sample e.root).time,x,y⟩

def Says (x y : Participant) (u : Sentence) (a : Side) :=
  ∃ e, u ∈ Sight.run (scene x y e) a

def Shared (x y : Participant) (p : Pair) :=
  x.id ≠ y.id ∧ Fits x p.1 ∧ Fits y p.2

theorem same {x : Participant} {g h : Group} (a : Fits x g) (b : Fits x h) :
    g = h := Prod.ext (a.1.symm.trans b.1) (Construction.number_unique a.2 b.2)

-- connects: Panini.Whole.HearingParse | Panini.Whole.SightSentence | clause | Choose either participant as agent without changing their identities or counts.
theorem clause {x y : Participant} {p : Pair} (s : Shared x y p) (u : Sentence) (a : Side) :
    a ∈ roles p u ↔ Says x y u a := by
  rw [option_iff]
  constructor
  · rintro ⟨r,h,rfl,rfl⟩
    exact ⟨r.action,(recover ..).mpr ⟨⟨s.1,(context r 1 1).2⟩,r,h,rfl,rfl,s.2⟩⟩
  · rintro ⟨e,h⟩
    obtain ⟨_,r,k,_,d,f,g⟩ := (recover ..).mp h
    exact ⟨r,k,Prod.ext (same f s.2.1) (same g s.2.2),d.symm⟩

/-- One grammatical category covers all populations of three or more. -/
def person (i : Nat) (g : Group) : Participant := ⟨i,g.1,population g.2⟩

theorem sample_pair (p : Pair) : Shared (person 1 p.1) (person 2 p.2) p :=
  ⟨by change 1 ≠ 2; decide,⟨rfl,represents _⟩,rfl,represents _⟩

theorem readings {x y : Participant} {p : Pair} (s : Shared x y p)
    (w : Sentence) (ws : List Sentence) :
    p ∈ observed w ws ↔ ∀ u ∈ w::ws, ∃ a, Says x y u a := by
  simp only [observe,clause s]

end Panini.Whole.Series
