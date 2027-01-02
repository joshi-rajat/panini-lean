import Panini.Whole.SightSentence
import Panini.Certified.Pause

/-!
# Reading an active present from one word

Use the six unprefixed readings of PresentGrade, with no associated
pronoun, an empty sign slot and ordinary third-person agent agreement.
The input is a separate IAST word. As in SightSentence the citation
word stands at pause, where the technical dual ending atas gives ataḥ.
The reader strips an ending from the right, then looks up the remaining
stem. A separate table of whole words checks all eighteen combinations.

The three events of Sight form a restriction of this reader. A successful
reading gives a grammatical number. The speaker's time and the identity
and count of the controller are supplied separately when checking a
request. No lexical readings outside PresentGrade or external sandhi
with the preceding word are included.
-/

namespace Panini.Whole.VowelVerb
open Batch Grammar Certified
open B063 (Count)
open PresentGrade (Reading)
open Sight (Event)

/-- Independent citation forms for the three active columns. -/
def citation : Reading → Count → String
  | .move false, .sg => "sarati"
  | .move false, .du => "sarataḥ"
  | .move false, .pl => "saranti"
  | .move true, .sg => "dhāvati"
  | .move true, .du => "dhāvataḥ"
  | .move true, .pl => "dhāvanti"
  | .cross, .sg => "tarati"
  | .cross, .du => "tarataḥ"
  | .cross, .pl => "taranti"
  | .drink, .sg => "pibati"
  | .drink, .du => "pibataḥ"
  | .drink, .pl => "pibanti"
  | .see, .sg => "paśyati"
  | .see, .du => "paśyataḥ"
  | .see, .pl => "paśyanti"
  | .stand, .sg => "tiṣṭhati"
  | .stand, .du => "tiṣṭhataḥ"
  | .stand, .pl => "tiṣṭhanti"

def agreement (n : Count) : Personal.Agreement := ⟨.prathama,Sight.number n⟩

def ending (paused : Bool) (n : Count) :=
  if paused then Sight.ending n
  else Derivation.VerbalStem.expected .lat (agreement n) .parasmai

def technical (r : Reading) (n : Count) := PresentGrade.stem r ++ ending false n

/-- Input in reverse order. Only the dual checks the pause boundary. -/
def split (paused : Bool) : List Char → Option (Count × List Char)
  | 'i' :: 't' :: 'a' :: rest => some (.sg,rest)
  | 'i' :: 't' :: 'n' :: 'a' :: rest => some (.pl,rest)
  | c :: 'a' :: 't' :: 'a' :: rest =>
    if c = (if paused then 'ḥ' else 's') then some (.du,rest) else none
  | _ => none

theorem split_iff (paused : Bool) (ys : List Char) (n : Count) (xs : List Char) :
    split paused ys = some (n,xs) ↔ ys = (ending paused n).toList.reverse ++ xs := by
  constructor
  · rw [split.eq_def]
    split
    · intro e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      cases paused <;> rfl
    · intro e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      cases paused <;> rfl
    · simp only [Option.ite_none_right_eq_some,Option.some.injEq,Prod.mk.injEq]
      rintro ⟨rfl,rfl,rfl⟩
      cases paused <;> rfl
    · simp
  · rintro rfl
    cases n <;> cases paused <;> rfl

def stems (s : String) : Option Reading :=
  [Reading.move false,.move true,.cross,.drink,.see,.stand].find?
    fun r => s == PresentGrade.stem r

theorem stems_iff (s : String) (r : Reading) :
    stems s = some r ↔ s = PresentGrade.stem r := by
  constructor
  · intro h
    have e := List.find?_some h
    exact eq_of_beq e
  · rintro rfl
    cases r with
    | move b => cases b <;> decide
    | _ => decide

def decode (paused : Bool) (w : String) : Option (Reading × Count) :=
  (split paused w.toList.reverse).bind fun p =>
    (stems (String.mk p.2.reverse)).map fun r => (r,p.1)

theorem decode_iff (paused : Bool) (w : String) (r : Reading) (n : Count) :
    decode paused w = some (r,n) ↔ w = PresentGrade.stem r ++ ending paused n := by
  simp only [decode,Option.bind_eq_some,Option.map_eq_some',stems_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨m,xs⟩,h,t,k,rfl,rfl⟩
    have e := (split_iff ..).mp h
    rw [← k]
    apply congrArg String.mk
    apply List.reverse_inj.mp
    change w.toList.reverse = (xs.reverse ++ (ending paused m).toList).reverse
    rw [e,List.reverse_append,List.reverse_reverse]
  · rintro rfl
    refine ⟨(n,(PresentGrade.stem r).toList.reverse),(split_iff ..).mpr ?_,r,?_,rfl,rfl⟩
    · exact List.reverse_append
    · simp

theorem listed (r : Reading) (n : Count) :
    citation r n = PresentGrade.stem r ++ Sight.ending n := by
  cases r with
  | move b => cases b <;> cases n <;> decide
  | _ => cases n <;> decide

theorem technical_iff (w : String) (r : Reading) (n : Count) :
    decode false w = some (r,n) ↔ w = technical r n := decode_iff ..

theorem citation_iff (w : String) (r : Reading) (n : Count) :
    decode true w = some (r,n) ↔ w = citation r n := by
  rw [listed]
  exact decode_iff ..

theorem identifies (r s : Reading) (n m : Count) :
    citation r n = citation s m ↔ r = s ∧ n = m := by
  rw [← citation_iff]
  have h := (citation_iff _ r n).mpr rfl
  rw [h,Option.some.injEq,Prod.mk.injEq]

theorem technical_identifies (r s : Reading) (n m : Count) :
    technical r n = technical s m ↔ r = s ∧ n = m := by
  rw [← technical_iff]
  have h := (technical_iff _ r n).mpr rfl
  rw [h,Option.some.injEq,Prod.mk.injEq]

/-- Exactly the dual requires knowing which side of pause is being read. -/
theorem overlap (r s : Reading) (n m : Count) :
    citation r n = technical s m ↔ r = s ∧ n = m ∧ n ≠ .du := by
  by_cases h : n = .du
  · subst n
    have e : decode false (citation r .du) = none := by
      cases r with
      | move b => cases b <;> rfl
      | _ => rfl
    rw [← technical_iff,e]
    simp
  · have e : citation r n = technical r n := by
      rw [listed]
      cases n <;> first | rfl | contradiction
    rw [e,technical_identifies,and_iff_left h]

def ask (r : Reading) (time : Tense.Calendar) (id count : Nat) : PresentGrade.Request :=
  {reading := r,time := time,party := ⟨id,count⟩}

theorem chosen (r : Reading) (time : Tense.Calendar) (id count : Nat)
    (a : Personal.Agreement) :
    PresentGrade.Chosen (ask r time id count) a ↔
      ∃ n, Nominal.Numbered count n ∧ a = agreement n := by
  rcases a with ⟨p,v⟩
  rw [PresentGrade.chosen_iff,Personal.controller_iff]
  constructor
  · rintro ⟨rfl,k⟩
    refine ⟨Sight.column v,?_,?_⟩
    · cases v <;> exact k
    · cases v <;> rfl
  · rintro ⟨n,k,e⟩
    obtain ⟨rfl,rfl⟩ := Personal.Agreement.mk.inj e
    exact ⟨rfl,by cases n <;> exact k⟩

theorem before (r : Reading) (time : Tense.Calendar) (id count : Nat) (w : String) :
    w ∈ PresentGrade.run (ask r time id count) ↔
      Tense.Present time ∧ ∃ n, Nominal.Numbered count n ∧ decode false w = some (r,n) := by
  rw [PresentGrade.surface_iff]
  simp only [PresentGrade.Surface,chosen,technical_iff]
  constructor
  · rintro ⟨k,a,⟨n,p,rfl⟩,h⟩
    exact ⟨k.1,n,p,h⟩
  · rintro ⟨k,n,p,h⟩
    exact ⟨⟨k,rfl,rfl⟩,agreement n,⟨n,p,rfl⟩,h⟩

private theorem dual_end (xs : List Char) :
    Paradigm.pause ⟨xs ++ ['s']⟩ = [⟨xs ++ ['ḥ']⟩] := by
  have ru := (Pause.exactRu.iff_spec ⟨xs,'s',true,(xs,.ru)⟩).mpr ⟨rfl,.inl rfl,rfl,rfl⟩
  have vis := (Pause.exactVisarga.iff_spec ⟨xs,.ru,.pause,xs ++ ['ḥ']⟩).mpr
    ⟨.inr rfl,.inl rfl,rfl⟩
  simp only [Pause.ruRun,Bool.and_eq_true,decide_eq_true_eq] at ru
  change (B191.Phone.ru.isR && decide (B191.replaceLast .ru .pause = [.visarga]) &&
    decide (xs ++ ['ḥ'] = xs ++ ['ḥ'])) = true at vis
  simp only [Bool.and_eq_true,decide_eq_true_eq] at vis
  simp [Paradigm.pause,ru.1,vis.1.2]

theorem at_pause (r : Reading) (n : Count) :
    Paradigm.pause (technical r n) = [citation r n] := by
  rw [listed]
  cases n with
  | du =>
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      dual_end ((PresentGrade.stem r).toList ++ ['a','t','a'])
  | sg | pl =>
    cases r with
    | move b => cases b <;> rfl
    | _ => rfl

def spoken (r : Reading) (time : Tense.Calendar) (id count : Nat) :=
  (PresentGrade.run (ask r time id count)).flatMap Paradigm.pause

-- connects: Panini.Whole.PresentGrade | Panini.Grammar.Paradigm | spoken_iff | Recover all six active present readings and the controller's number from one word after pause treatment.
theorem spoken_iff (r : Reading) (time : Tense.Calendar) (id count : Nat) (w : String) :
    w ∈ spoken r time id count ↔
      Tense.Present time ∧ ∃ n, Nominal.Numbered count n ∧ decode true w = some (r,n) := by
  simp only [spoken,List.mem_flatMap,before,technical_iff,citation_iff]
  constructor
  · rintro ⟨_,⟨t,n,h,rfl⟩,k⟩
    rw [at_pause,List.mem_singleton] at k
    exact ⟨t,n,h,k⟩
  · rintro ⟨t,n,h,rfl⟩
    exact ⟨_,⟨t,n,h,rfl⟩,by rw [at_pause]; exact List.mem_cons_self⟩

/-- Restrict the six-reading parser to the three transitive events. -/
def action : Reading → Option Event
  | .see => some .see
  | .cross => some .cross
  | .drink => some .drink
  | _ => none

theorem action_iff (r : Reading) (e : Event) : action r = some e ↔ r = e.root := by
  cases r <;> cases e <;> simp [action,Event.root]

def parse (w : String) : Option (Event × Count) :=
  (decode true w).bind fun p => (action p.1).map fun e => (e,p.2)

theorem restricted (w : String) (e : Event) (n : Count) :
    parse w = some (e,n) ↔ decode true w = some (e.root,n) := by
  simp only [parse,Option.bind_eq_some,Option.map_eq_some',action_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨r,m⟩,h,f,k,rfl,rfl⟩
    change r = f.root at k
    exact k ▸ h
  · exact fun h => ⟨_,h,e,rfl,rfl,rfl⟩

theorem parse_iff (w : String) (e : Event) (n : Count) :
    parse w = some (e,n) ↔ w = Sight.finite e n := by
  rw [restricted,citation_iff,listed]
  rfl

theorem recognized (e : Event) (n : Count) : parse (Sight.finite e n) = some (e,n) :=
  (parse_iff ..).mpr rfl

def request (e : Event) (time : Tense.Calendar) (id count : Nat) : PresentGrade.Request :=
  ask e.root time id count

def run (e : Event) (time : Tense.Calendar) (id count : Nat) :=
  (PresentGrade.run (request e time id count)).flatMap Paradigm.pause

theorem agrees (x : Sight.Scene) (a : Sight.Side) :
    run x.action x.time (Sight.who x a).id (Sight.who x a).count = Sight.pronounced x a :=
  rfl

-- connects: Panini.Whole.SightSentence | Panini.Certified.Pause | run_iff | Parse an active event and the controller's number at pause, with final s becoming visarga in the dual.
theorem run_iff (e : Event) (time : Tense.Calendar) (id count : Nat) (w : String) :
    w ∈ run e time id count ↔
      Tense.Present time ∧ ∃ n, Nominal.Numbered count n ∧ parse w = some (e,n) := by
  simp only [restricted]
  exact spoken_iff e.root time id count w

theorem inverse (e : Event) (time : Tense.Calendar) (id count : Nat) (w : String) (n : Count)
    (t : Tense.Present time) (p : Nominal.Numbered count n) :
    parse w = some (e,n) ↔ w ∈ run e time id count := by
  rw [run_iff]
  constructor
  · exact fun h => ⟨t,n,p,h⟩
  · rintro ⟨_,m,k,h⟩
    rw [Construction.number_unique p k]
    exact h

theorem heard :
    parse "paśyati" = some (.see,.sg) ∧
    parse "tarataḥ" = some (.cross,.du) ∧
    parse "pibanti" = some (.drink,.pl) ∧
    decode true "dhāvataḥ" = some (.move true,.du) ∧
    decode true "sarataḥ" = some (.move false,.du) ∧
    decode true "tiṣṭhati" = some (.stand,.sg) ∧
    parse "tiṣṭhati" = none ∧ parse "pibasi" = none ∧
    parse "taratas" = none ∧ decode false "taratas" = some (.cross,.du) := by
  decide

theorem requests :
    let now : Tense.Calendar := ⟨7,4,2,⟨4,some 3⟩,[]⟩
    run .cross now 5 2 = ["tarataḥ"] ∧ run .drink now 8 3 = ["pibanti"] ∧
    run .drink now 3 42 = ["pibanti"] ∧ run .see now 4 0 = [] ∧
    run .see {now with now := 8} 4 1 = [] := by
  decide

end Panini.Whole.VowelVerb
