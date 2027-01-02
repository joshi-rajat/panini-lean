import Panini.Whole.VowelScene
import Panini.Whole.VowelWritten
import Panini.Whole.VerbTail

/-!
# A clause without word or phone separators

Print the two observations of VowelScene as one precomposed IAST string.
There is no avagraha in this encoding. The verb is the paused form.
Concatenation renders the two observations, with no further change
across the adverb and verb. The earlier noun contact itself is derived.

Work from the right. First recover the finite word, then use the last
letter of the adverb to identify its source. The contact tells us how
much of the remaining text to remove. This returns a candidate body
*string*. Deciding where its phones start is a separate question.
-/

namespace Panini.Whole.VowelPrint
open Batch Certified
open B063 (Count)
open DrinkGrade (Cue)
open VowelClause (Sense)
open VowelDual (text Valid)
open VowelWritten (render)
open ShortGrant (Conditions)
open FordAdverb (Request)
open Sight (Event)

structure Key where
  base : String
  count : Nat
  cue : Cue
  action : Event
  agreement : Count
  deriving DecidableEq

def key (q : Cue) (s : Sense) : Key :=
  ⟨text s.body,s.count,q,s.action,s.agreement⟩

def showText (z : VowelClause.Sound) := render z.1 ++ z.2

def cueOf (p : String) : Cue :=
  if p.data.reverse.head? = some 'ā' then .time else .place

theorem ending {p s : String} {q : Cue} {k : Nat}
    (h : VowelWritten.read (VowelAdverb.next q) p = some (s,k)) : cueOf p = q := by
  rcases (VowelWritten.candidate_iff ..).mp h with ⟨_,rfl⟩ | ⟨_,rfl⟩
  all_goals
    rw [cueOf,String.data_append,List.reverse_append]
    cases q <;> rfl

def read (w : String) : Option Key :=
  (VerbTail.read w).bind fun z =>
    (VowelWritten.read (VowelAdverb.next (cueOf z.1)) z.1).map fun p =>
      ⟨p.1,p.2,cueOf z.1,z.2.1,z.2.2⟩

theorem candidate (w : String) (u : Key) :
    read w = some u ↔ ∃ p, w = p ++ Sight.finite u.action u.agreement ∧
      VowelWritten.read (VowelAdverb.next u.cue) p = some (u.base,u.count) := by
  rcases u with ⟨b,k,q,e,m⟩
  simp only [read,Option.bind_eq_some,Option.map_eq_some']
  constructor
  · rintro ⟨⟨p,f,n⟩,hp,⟨a,i⟩,l,g⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := Key.mk.inj g
    exact ⟨p,(VerbTail.read_iff ..).mp hp,l⟩
  · rintro ⟨p,h,l⟩
    have a := ending l
    refine ⟨(p,e,m),(VerbTail.read_iff ..).mpr h,(b,k),?_,?_⟩
    · simpa only [a] using l
    · simp only [a]

def Possible (t : Tense.Calendar) (c : Conditions) (w : String) (a : Request) (s : Sense) :=
  ∃ z, VowelScene.Possible t c z a s ∧ showText z = w

-- connects: Panini.Whole.VowelScene | Panini.Whole.VowelWritten | inverse | Recover the event, numbers, adverb and stem text from one unsegmented string and test an arbitrary proposed phone sequence and role.
theorem inverse (t : Tense.Calendar) (c : Conditions) (w : String) (a : Request) (s : Sense) :
    Possible t c w a s ↔ Tense.Present t ∧ a = VowelScene.plain a.cue ∧
      read w = some (key a.cue s) ∧ Valid s.body ∧
      s.role ∈ VowelClause.roles s.count s.agreement := by
  simp only [Possible,VowelScene.inverse,VowelScene.listened,VowelClause.listened,
    VowelVerb.parse_iff,showText,candidate,key]
  constructor
  · rintro ⟨⟨ys,v⟩,⟨time,req,p,f,r⟩,rfl⟩
    obtain ⟨d,g⟩ := (VowelTail.read_iff _ _ _ _ c).mp p
    obtain ⟨a1,a2⟩ := (VowelWritten.read_iff _ _ _ _ c).mpr ⟨d,ys,g,rfl⟩
    exact ⟨time,req,⟨_,by rw [f],a1⟩,a2,r⟩
  · rintro ⟨time,req,⟨p,rfl,g⟩,v,r⟩
    obtain ⟨d,ys,b,rfl⟩ := (VowelWritten.read_iff _ _ _ _ c).mp ⟨g,v⟩
    exact ⟨(ys,Sight.finite _ _),⟨time,req,(VowelTail.read_iff _ _ _ _ c).mpr ⟨d,b⟩,rfl,r⟩,rfl⟩

theorem shared {t t' : Tense.Calendar} {c c' : Conditions} {w : String} {a b : Request}
    {s u : Sense} (h : Possible t c w a s) (g : Possible t' c' w b u) :
    a = b ∧ text s.body = text u.body ∧ s.count = u.count ∧ s.action = u.action ∧
      s.agreement = u.agreement := by
  obtain ⟨_,f,i,_⟩ := (inverse ..).mp h
  obtain ⟨_,j,l,_⟩ := (inverse ..).mp g
  obtain ⟨x,k,q,e,m⟩ := Key.mk.inj (Option.some.inj (i.symm.trans l))
  exact ⟨f.trans ((congrArg VowelScene.plain q).trans j.symm),x,k,e,m⟩

theorem examples :
    read "mitreatrapaśyataḥ" = some ⟨"mitr",2,.place,.see,.du⟩ ∧
    read "mitretrapibanti" = some ⟨"mitr",1,.place,.drink,.pl⟩ ∧
    read "phaleadhunātarati" = some ⟨"phal",2,.time,.cross,.sg⟩ ∧
    read "phaledhunātarati" = some ⟨"phal",1,.time,.cross,.sg⟩ ∧
    read "mitreatrapaśyatas" = none ∧
    read "mitretrapaśyasi" = none := by decide

end Panini.Whole.VowelPrint
