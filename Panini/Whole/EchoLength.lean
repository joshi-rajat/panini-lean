import Panini.Whole.EchoTracks

/-!
# Alternatives for a doubled initial address

Map the reproach reading of 8.1.8 to disparagement in 8.2.103.
Only 8.2.95 can put the protraction on the second member here.
Use the final vowel of the affected copy in each case.
-/

namespace Panini.Whole.Echo
open Certified WordEndings
open Pluta (Beat line)

abbrev Spoken := Line × Line

def intention : Repetition.Attitude → Attitude
  | .envy => .envy
  | .approval => .approval
  | .anger => .anger
  | .reproach => .disparagement
  | .threat => .threat
  | _ => .other

def firstId (q : Request) := q.preceding.length

def parent (q : Request) (p : Pair) :=
  match p.occurrences with
  | [⟨_,false⟩,⟨_,true⟩] => some (firstId q)
  | _ => none

def utterance (q : Request) (h : WordPath) (p : Pair) (t : Tracks) (o : Spoken) :
    Repeated :=
  {initial := q.preceding.isEmpty
   vocative := (Address.lexical q.noun h).address
   firstId := firstId q
   secondCopiedFrom := parent q p
   between := []
   use := intention q.use
   first := ⟨line t.1,o.1⟩
   second := ⟨line t.2,o.2⟩}

theorem adjacent {q : Request} {h : WordPath} {w : String} {p : Pair}
    (a : Double q h w p) (t : Tracks) (o : Spoken) :
    DoubledSpec (utterance q h p t o) := by
  have v : (Address.lexical q.noun h).address = true := a.2.1.2.1
  obtain ⟨_,⟨k,_⟩,rfl⟩ := (shape ..).mp a
  exact ⟨by simp [utterance,k],v,rfl,rfl⟩

def Licensed (q : Request) (h : WordPath) (p : Pair) (t : Tracks) (o : Spoken) :=
  ThreatSpec (utterance q h p t o) ∨ ExpressiveSpec (utterance q h p t o)

def test (q : Request) (h : WordPath) (p : Pair) (t : Tracks) (o : Spoken) :=
  let u := utterance q h p t o
  threat u || expressive u

theorem tests (q : Request) (h : WordPath) (p : Pair) (t : Tracks) (o : Spoken) :
    test q h p t o = true ↔ Licensed q h p t o := by
  simp only [test,Bool.or_eq_true,exactThreat.iff_spec,exactExpressive.iff_spec,Licensed]

def raised (s : Tone) (xs : List Beat) :=
  (changeLast s (line xs)).getD []

theorem raised_iff (s : Tone) (xs : List Beat) (h : xs ≠ []) (o : Line) :
    Last ⟨line xs,o⟩ s ↔ o = raised s xs := by
  obtain ⟨a,x,rfl⟩ := Pluta.terminal h
  rw [← changeLast_iff]
  simp [raised,changeLast,changeFirst,line,eq_comm]

def firstHigh (t : Tracks) : Spoken := (raised .high t.1,line t.2)
def otherHigh (t : Tracks) : Spoken := (line t.1,raised .high t.2)
def firstFall (t : Tracks) : Spoken := (raised .svarita t.1,line t.2)
def unchanged (t : Tracks) : Spoken := (line t.1,line t.2)

def options (b : Bool) (t : Tracks) : List Spoken :=
  if b then [firstHigh t,otherHigh t] else [firstFall t,unchanged t]

def threatens (q : Request) := q.use == .threat

theorem precise {q : Request} {h : WordPath} {w : String} {p : Pair} {t : Tracks}
    (a : Double q h w p) (b : Aligned q h p t) (o : Spoken) :
    Licensed q h p t o ↔ o ∈ options (threatens q) t := by
  have d := adjacent a t o
  obtain ⟨_,u,v⟩ := common b
  have n : line t.1 ≠ [] := by simp [line,u]
  have k := ((shape ..).mp a).2.1.2
  obtain ⟨x,y⟩ := o
  rw [Licensed,ThreatSpec,ExpressiveSpec,and_iff_right d,and_iff_right d]
  simp only [true_and,utterance,LastOrSame,
    raised_iff _ _ u,raised_iff _ _ v,n,ne_eq,not_false_eq_true,options,
    firstHigh,otherHigh,firstFall,unchanged,threatens]
  rcases k with e|e|e|e|e <;> simp [e,intention,and_or_left,or_and_right,and_comm,and_left_comm]

def speak (q : Request) (h : WordPath) (p : Pair) (t : Tracks) :=
  (options (threatens q) t).filter (test q h p t)

theorem complete {q : Request} {h : WordPath} {w : String} {p : Pair} {t : Tracks}
    (a : Double q h w p) (b : Aligned q h p t) :
    speak q h p t = options (threatens q) t := by
  rw [speak,List.filter_eq_self]
  intro o e
  exact (tests ..).mpr ((precise a b o).mpr e)

end Panini.Whole.Echo
