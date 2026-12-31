import Panini.Whole.NayaReader

/-!
# Removing independent evidence

Compare the list of allowed words after retaining any subset of
three input lists. Keep principal result and cue facts together.
An experiment changes no lexical, person or preverb information.
This tests what the procedure does on modified input records.
-/

namespace Panini.Whole.Naya
open Batch
open B018 (Pada)

structure Test where
  senses : Bool
  objects : Bool
  benefits : Bool
  deriving DecidableEq, Repr

def senseOnly : Test := ⟨true,false,false⟩
def objectOnly : Test := ⟨false,true,false⟩
def benefitOnly : Test := ⟨false,false,true⟩

def retain (x : Input) (m : Test) : Input :=
  {x with
    senses := if m.senses then x.senses else [],
    args := if m.objects then x.args else [],facts := if m.benefits then x.facts else []}

def keep (r : Record) (m : Test) : Record :=
  ⟨m.senses && r.sense,m.objects && r.object,m.benefits && r.verb,m.benefits && r.cue⟩

theorem projection (x : Input) (m : Test) : record (retain x m) = keep (record x) m := by
  obtain ⟨s,o,f⟩ := m
  cases s <;> cases o <;> cases f <;> rfl

def observe (x : Input) (m : Test) := grammar.outputs (retain x m)

def predicted (b : Pre) (r : Record) (m : Test) := (choices (keep r m)).map (output b)

theorem predict (x : Input) (h : Eligible x) (m : Test) :
    observe x m = predicted x.pre (record x) m := by
  rw [observe,all_words _ (show Eligible (retain x m) from h),(summary _).2,projection]
  rfl

def Same (ms : List Test) (x y : Input) :=
  ∀ m ∈ ms, observe x m = observe y m

def Separates (ms : List Test) :=
  ∀ x y, Eligible x → Eligible y → x.pre = y.pre → Same ms x y → record x = record y

def Includes (ms : List Test) :=
  senseOnly ∈ ms ∧ objectOnly ∈ ms ∧ benefitOnly ∈ ms

theorem isolate (b : Pre) (r : Record) (h : consistent r = true) :
    (predicted b r senseOnly = [output b .atmane] ↔ r.sense = true) ∧
    (predicted b r objectOnly = [output b .atmane] ↔ r.object = true) ∧
    (predicted b r benefitOnly = [output b .atmane] ↔ r.verb = true) ∧
    ((predicted b r benefitOnly).length = 2 ↔ r.cue = true) := by
  have e : output b .parasmai ≠ output b .atmane := by simp [separate]
  obtain ⟨s,o,v,c⟩ := r
  cases v <;> cases c <;> first | contradiction |
    simp [predicted,choices,keep,senseOnly,objectOnly,benefitOnly,e] <;>
      cases s <;> cases o <;> simp [e]

theorem sufficient (ms : List Test) (h : Includes ms) : Separates ms := by
  intro x y a b e k
  have u := k _ h.1
  have v := k _ h.2.1
  have w := k _ h.2.2
  rw [predict x a,predict y b,e] at u v w
  obtain ⟨s,o,f,c⟩ := isolate y.pre (record x) (summary x).1
  obtain ⟨g,i,j,l⟩ := isolate y.pre (record y) (summary y).1
  rw [u] at s
  rw [v] at o
  rw [w] at f c
  have eq (r t : Record) (m : r.sense = t.sense) (n : r.object = t.object)
      (p : r.verb = t.verb) (q : r.cue = t.cue) : r = t := by
    cases r; cases t; simp only [Record.mk.injEq]; exact ⟨m,n,p,q⟩
  exact eq _ _ (Bool.eq_iff_iff.mpr (s.symm.trans g)) (Bool.eq_iff_iff.mpr (o.symm.trans i))
    (Bool.eq_iff_iff.mpr (f.symm.trans j)) (Bool.eq_iff_iff.mpr (c.symm.trans l))

end Panini.Whole.Naya
