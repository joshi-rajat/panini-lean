import Panini.Whole.StreamCutWidth
import Panini.Whole.SeriesShort

/-!
# A shared noun across two formats

Receive a nonempty series of ordinary three-word observations at pause
and a continuous string of drinking clauses. Assume a designated group of
the series and every object in the string use the same lexical entry,
singular in both formats. No specific word, gender, role, object length
or break is supplied. The two formats need not report the same event.
-/

namespace Panini.Whole.Tied
open Grammar Series StreamCut
open Sight (Side Sentence)
open Hearing (Group)
open Paradigm (Gender)

def word (j : Side) (u : Sentence) := if j = .first then u.1 else u.2.1
def group (j : Side) (p : Pair) := if j = .first then p.1 else p.2

variable (j : Side)

def root (u : Sentence) :=
  String.mk ((word j u).data.take ((word j u).data.length - 2))

def ordinary (b : String) (g : Gender) : Group := (.ordinary (b ++ "a") g,.sg)

def Same (q : Group) (t : Text) :=
  ∃ x : Liquid.Input, q = ordinary x.base x.gender ∧ String.mk t ∈ Liquid.run x

def Across (q : Group) (s : Text) (js : List Nat) :=
  ∀ t ∈ pieces s 0 js, Same q t

theorem strip {u : Sentence} {p : Pair} {a : Side} {b : String} {g : Gender}
    (h : a ∈ roles p u) (e : group j p = ordinary b g) (v : Liquid.Valid b) :
    root j u = b := by
  have d : (Sight.role a j,(group j p).2) ∈
      Nouns.analyze (group j p).1 (word j u) := by
    obtain ⟨x,y,_⟩ := (signal ..).mp h
    cases j
    · exact x
    · exact y
  rw [e] at d
  change (Sight.role a j,.sg) ∈ Paradigm.analyze (b ++ "a") g (word j u) at d
  rw [Paradigm.analyze,((Liquid.stem ..).mpr v).2] at d
  have k := (Paradigm.mem_search_iff ..).mp d
  have y : word j u = b ++ "am" ∨ word j u = b ++ "aḥ" := by
    cases j <;> cases a <;> cases g <;> unfold Paradigm.forms at k <;>
      cases e : (Integration.Retroflex.nasalAfter b == 'R') <;> rw [e] at k <;>
      first | exact .inl (List.mem_singleton.mp k) | exact .inr (List.mem_singleton.mp k)
  rcases y with y|y <;> simp [root,y,List.take_left]

theorem one {p : Pair} {u : Sentence} {a : Side} (h : a ∈ roles p u) (t : Text) :
    Same (group j p) t ↔ (∃ g, group j p = ordinary (root j u) g) ∧ Known [root j u] t := by
  constructor
  · rintro ⟨x,f,l⟩
    have e := strip j h f ((Liquid.exact ..).mp l).1.2.2.2.1
    rw [e]
    exact ⟨⟨_,f⟩,x,List.mem_cons_self,l⟩
  · rintro ⟨⟨g,e⟩,x,i,k⟩
    obtain ⟨_,r,d,_,t,_⟩ := (Liquid.recover ..).mp k
    exact ⟨_,by rw [e]; change _ = ordinary r.base g; rw [t,List.mem_singleton.mp i],
      Liquid.replay d g⟩

def eligible (u : Sentence) (p : Pair) :=
  [Gender.masc,.neuter].any fun g => group j p == ordinary (root j u) g

theorem allowed (u : Sentence) (p : Pair) :
    eligible j u p = true ↔ ∃ g, group j p = ordinary (root j u) g := by
  rw [eligible,List.any_eq_true]
  exact ⟨fun ⟨g,_,h⟩ => ⟨g,eq_of_beq h⟩,fun ⟨g,h⟩ =>
    ⟨g,by cases g <;> decide,beq_iff_eq.mpr h⟩⟩

def recover (u : Sentence) (s : Text) := atIndex [root j u] s 0

-- connects: Panini.Whole.SeriesClue | Panini.Whole.StreamCutWidth | align | A singular noun in the observed triple forces all break positions in the continuous text.
theorem align {u : Sentence} {p : Pair} {a : Side} (h : a ∈ roles p u)
    (s : Text) (js : List Nat) :
    Across (group j p) s js ↔ eligible j u p = true ∧ recover j u s = some js := by
  simp only [Across,one j h,allowed,recover,singleton,Division]
  constructor
  · intro d
    have k : ∃ t, t ∈ pieces s 0 js := by cases js <;> simp [pieces]
    obtain ⟨t,m⟩ := k
    exact ⟨(d _ m).1,fun v b => (d v b).2⟩
  · exact fun ⟨a,f⟩ v b => ⟨a,f v b⟩

end Panini.Whole.Tied
