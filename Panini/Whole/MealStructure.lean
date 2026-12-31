import Panini.Whole.GovernedJoin
import Panini.Whole.MealInverse

/-!
# An uninterrupted spelling need not be a compound

Replay both genitive histories and the intervening sound changes.
For each potential attachment of a noun to the same bhukta, separately
compute the options. Positions 0 and 1 name the two dependent tokens,
position 2 the site noun, even if some semantic IDs coincide.
-/

namespace Panini.Whole.Meal
open Batch Certified Coordination
open B063 (Count)
open GenitiveJoin (phrase joined)
open GovernedJoin (Label Fits Declined)

def label (a : Event) : Label :=
  {predicate := a.id,head := "bhukta",referent := a.site,occurrence := 2,
   origin := .siteOfConsumption}

def firstNoun (x : Input) : GovernedJoin.Input :=
  let i := person x.event x.persons
  ⟨governor x.event,eater x.event,label x.event,0,.ordinary i.stem i.gender,i.count⟩

def secondNoun (x : Input) : GovernedJoin.Input :=
  let i := rice x.event x.dishes
  ⟨governor x.event,dish x.event,label x.event,1,.ordinary i.stem i.gender,i.count⟩

theorem both_fit (x : Input) : Fits (firstNoun x) ∧ Fits (secondNoun x) := by
  simp [Fits,firstNoun,secondNoun,GovernedJoin.Input.facts,GovernedJoin.Matches,
    Dependent.focus,governor,eater,dish,label,assignment]

theorem first_iff {x : Input} {r : Record} {w : String} (v : Legal x r w) (p : Plan) :
    p ∈ GovernedJoin.rows (firstNoun x) r.a.1.1.2 ↔ p = .separate [0,2] := by
  have d : Declined (firstNoun x) r.a.1.1.2 :=
    ⟨v.2.1.1,v.2.1.2.1,(Dependent.agent (together x.event)).mpr (independent_head _)⟩
  rw [GovernedJoin.coarguments _ _ (together x.event) (.inl rfl) p,
    and_iff_right (both_fit x).1,and_iff_right d]
  rfl

theorem second_iff {x : Input} {r : Record} {w : String} (v : Legal x r w) (q : Plan) :
    q ∈ GovernedJoin.rows (secondNoun x) r.b.1.1.2 ↔ q = .separate [1,2] := by
  have d : Declined (secondNoun x) r.b.1.1.2 :=
    ⟨v.2.2.1.1,v.2.2.1.2.1,((Dependent.double (together x.event)).mpr (independent_head _)).2⟩
  rw [GovernedJoin.coarguments _ _ (together x.event) (.inr rfl) q,
    and_iff_right (both_fit x).2,and_iff_right d]
  rfl

def structural (s : Bool) (x : Input) (r : Record) (w : String) (p q : Plan) :=
  replay s x r w &&
  (GovernedJoin.rows (firstNoun x) r.a.1.1.2).contains p &&
  (GovernedJoin.rows (secondNoun x) r.b.1.1.2).contains q

-- connects: Panini.Whole.GovernedJoin | Panini.Whole.MealPhrase | structural_iff | Both genitives undergo sound changes while 2.2.13 rules out either attachment as a genitive compound with the locus head.
theorem structural_iff (s : Bool) (x : Input) (r : Record) (w : String) (p q : Plan) :
    structural s x r w p q = true ↔ Legal x r w ∧
      p = .separate [0,2] ∧ q = .separate [1,2] := by
  simp only [structural,Bool.and_eq_true,List.contains_iff,replay_iff,run_iff,and_assoc]
  exact and_congr_right fun v => and_congr (first_iff v p) (second_iff v q)

theorem read_structure (s : Bool) (x : Input) (w : String) (p q : Plan) :
    (∃ r, structural s x r w p q = true) ↔
    (Valid x.event ∧ ∃ i j k, Numbers x i j k ∧ analyze w = [(i,j,k)]) ∧
    p = .separate [0,2] ∧ q = .separate [1,2] := by
  simp only [structural_iff,← recover s x w,Pass.realizes,grammar,exists_and_right]

end Panini.Whole.Meal
