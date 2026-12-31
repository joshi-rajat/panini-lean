import Panini.Whole.CarrierRole

/-!
# What does the finite verb force on the subject?

Check agreement and event identity on the same records that produced
the two verb forms. Keep the suffix, subject and predicate together so
that the theorem can reject incorrect explanations of a correct string.
-/

namespace Panini.Whole.Carrier
open Lyap (Suffix)

abbrev Trace := Suffix × String × String

def text (n v : String) := n ++ " " ++ v

def run (x : Input) : List (Trace × String) :=
  if permitted x then
    (Prakrtya.run x.first x.last x.vedic).flatMap fun q =>
      (Gomati.words x.owner).map fun n => ((q.1,n,q.2),text n q.2)
  else []

def phrase : Suffix → String
  | .lyap => "prakṛtya vrajati"
  | .ktva => "prakṛtvā vrajati"

def Allowed (x : Input) (k : Suffix) := k = .lyap ∨ x.vedic = true

theorem predicate (x : Input) (k : Suffix) (v : String) :
    (k,v) ∈ Prakrtya.run x.first x.last x.vedic ↔
    Prakrtya.Ready x.first x.last ∧ Allowed x k ∧ v = phrase k := by
  rw [Prakrtya.exact]
  cases k <;> simp [Allowed,phrase]

def Derives (x : Input) (t : Trace) (w : String) :=
  Eligible x ∧ Allowed x t.1 ∧ t.2.1 = x.owner.item.expected ∧
    t.2.2 = phrase t.1 ∧ w = text t.2.1 t.2.2

-- connects: Panini.Whole.GomatiWord | Panini.Whole.Prakrtya | exact | One bearer, agent, event and number in both the possessive subject and the two actions.
-- connects: Panini.Whole.CarrierRole | Panini.Whole.Arguments | exact | The actual agent expression determines the noun case before its nominative realization is admitted.
theorem exact (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Derives x t w := by
  rcases t with ⟨k,n,v⟩
  simp only [run,List.mem_ite_nil_right,List.mem_flatMap,List.mem_map,Prod.exists,
    Prod.mk.injEq,predicate,Gomati.exact]
  constructor
  · rintro ⟨p,_,_,⟨r,a,u⟩,_,⟨b,f⟩,⟨rfl,rfl,rfl⟩,rfl⟩
    obtain ⟨d,j⟩ := (permits _ r).mp p
    exact ⟨⟨b,d,j,r⟩,a,f,u,rfl⟩
  · rintro ⟨⟨b,d,j,r⟩,a,f,u,e⟩
    exact ⟨(permits _ r).mpr ⟨d,j⟩,k,v,⟨r,a,u⟩,n,⟨b,f⟩,⟨rfl,rfl,rfl⟩,e.symm⟩

def grammar : Pass Input Trace String where
  accepts := Eligible
  allows := Derives
  run := run
  checked := exact
  progress x := by
    constructor
    · exact fun h => ⟨(.lyap,x.owner.item.expected,phrase .lyap),_,h,.inl rfl,rfl,rfl,rfl⟩
    · exact fun ⟨_,_,h⟩ => h.1

theorem surface (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Eligible x ∧
      ∃ k, Allowed x k ∧ w = text x.owner.item.expected (phrase k) := by
  rw [Pass.realizes]
  change (∃ t, Derives x t w) ↔ _
  constructor
  · rintro ⟨⟨k,n,v⟩,e,a,f,u,b⟩
    exact ⟨e,k,a,b.trans (congr (congrArg text f) u)⟩
  · rintro ⟨e,k,a,b⟩
    exact ⟨(k,_,_),e,a,rfl,rfl,b⟩

end Panini.Whole.Carrier
