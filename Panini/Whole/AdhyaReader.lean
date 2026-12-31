import Panini.Whole.AdhyaGrammar
import Panini.Whole.NayaReader

/-!
# Reading a string without word separators

Recover the adjective and degree from the opening. Read the second
nasal ending at its predicted position and pass the remainder to
the command reader. Check the whole expression before returning
anything. The pattern guess need not be trusted on bad strings.
-/

namespace Panini.Whole.Adhya
open Batch
open Nitya (Level)
open B018 (Pada)

structure Code where
  q : Quality
  l : Level
  b : Naya.Pre
  p : Pada
  v : String
  deriving DecidableEq, Repr

def Code.write (c : Code) := written c.q c.l c.b c.p c.v
def Legal (c : Code) := c.v ∈ table (openVerb c.b)

def look (cs : List Char) : Level :=
  match cs.take 3 with
  | ['t','a','r'] => .more
  | ['t','a','m'] => .most
  | _ => .bare

def guess (w : String) : Option Code :=
  let q := if w.data.head? == some 'ā' then Quality.wealthy else .delicate
  let l := look (w.data.drop q.name.data.length)
  let rest := w.data.drop (2 * (base q l).data.length + 2)
  let v := String.mk (rest.take 2)
  (Naya.read (String.mk (rest.drop 2))).map fun (b,p) => ⟨q,l,b,p,v⟩

def read (w : String) : Option Code :=
  (guess w).filter fun c => (table (openVerb c.b)).contains c.v && c.write == w

theorem roundtrip (c : Code) (h : Legal c) : guess c.write = some c := by
  obtain ⟨q,l,b,p,v⟩ := c
  cases b <;> simp [Legal,table,openVerb] at h
  all_goals
    first | subst v | rcases h with rfl|rfl
    all_goals cases q <;> cases l <;> cases p <;> decide

theorem read_iff (w : String) (c : Code) :
    read w = some c ↔ Legal c ∧ w = c.write := by
  simp only [read,Option.filter_eq_some,Bool.and_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨_,h,k⟩
    exact ⟨h,(eq_of_beq k).symm⟩
  · rintro ⟨h,rfl⟩
    exact ⟨roundtrip _ h,h,by simp⟩

def Fits (x : Input) (c : Code) :=
  c.q = x.quality ∧ c.b = x.command.pre ∧ Ready x c.l c.p c.v

theorem reader (a : Bool) (x : Input) (w : String) :
    w ∈ (grammar a).outputs x ↔ ∃ c, read w = some c ∧ Fits x c := by
  rw [outputs]
  constructor
  · rintro ⟨l,p,v,h,rfl⟩
    exact ⟨⟨x.quality,l,x.command.pre,p,v⟩,(read_iff ..).mpr ⟨h.2.2.2,rfl⟩,rfl,rfl,h⟩
  · rintro ⟨⟨q,l,b,p,v⟩,k,h⟩
    obtain ⟨_,rfl⟩ := (read_iff ..).mp k
    simp only [Fits] at h
    obtain ⟨rfl,rfl,m⟩ := h
    exact ⟨_,_,_,m,rfl⟩

end Panini.Whole.Adhya
