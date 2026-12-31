import Panini.Whole.TripCount

/-!
# Inverting a sentence with an unknown number of intervening acts

Count eating and drinking episodes only. The kṛ compound is always
present. Choose its time as zero, then realize the requested number
of episodes starting at one. Every act belongs to the same bearer.
-/

namespace Panini.Whole.Trip
open Gomati (Item)
open Lyap (Suffix)
open Group (Part flatten)

def subject (i : Item) (v : Bool) (n : Nat) : Carrier.Input :=
  {owner := {item := i,bearer := 7,records := [(i.text,7,.ordinary)]},
   first := {GatiLyap.sample "pra" with agent := 7,mainAgent := 7,phase := 0,mainPhase := n+1},
   last := Bhuj.journey (n+1),motionId := 3,vedic := v}

theorem usable (i : Item) (v : Bool) (n : Nat) : Carrier.Eligible (subject i v n) := by
  have r := (Carrier.accepts i v).2.2.2.2.2.2.2.1
  obtain ⟨o,p,_,g⟩ := (GatiLyap.domain_iff _).mp r
  exact ⟨⟨rfl,.inl rfl,List.mem_cons_self⟩,by simp [Carrier.Distinct,subject,GatiLyap.sample],rfl,rfl,rfl,rfl,rfl,
    (GatiLyap.domain_iff _).mpr ⟨o,p,⟨rfl,Nat.zero_lt_succ n⟩,g⟩,Bhuj.valid_journey _⟩

def build (i : Item) (v : Bool) (s : String) (n : Nat) : Request :=
  ⟨subject i v n,Loose.place 1 (Loose.assignment s n)⟩

def Witness (w : String) (v : Bool) (n : Nat) (x : Request) :=
  x.lead.vedic = v ∧ w ∈ grammar.outputs x ∧ (Group.heard x.blocks).length = n

theorem builds (i : Item) (v : Bool) (k : Suffix) (s : String) (n : Nat)
    (a : k = .lyap ∨ v = true) (h : (Loose.fast s).contains n = true) :
    Witness (initial (i,k) ++ s) v n (build i v s n) := by
  rw [Loose.equals,Loose.answer_iff] at h
  obtain ⟨⟨cs,g⟩,t⟩ := Loose.fits s n h
  have m := Loose.scheduled 1 (n+1) (Loose.assignment s n) (by omega)
  have j := (Bhuj.exact ..).mp ((Bhuj.reader ..).mp ((Loose.timed_iff ..).mpr g))
  have e : Loose.outline (Loose.timed (Loose.assignment s n)).blocks =
      Loose.outline (Loose.place 1 (Loose.assignment s n)) := by
    rw [Loose.outline,Loose.outline,(Loose.realizing _).1,m.1]
  refine ⟨rfl,(surface ..).mpr ⟨usable i v n,k,s,a,(Bhuj.outputs ..).mpr
    ⟨cs,Loose.transfer e m.2 j⟩,rfl⟩,?_⟩
  change (Group.heard (Loose.place 1 (Loose.assignment s n))).length = n
  rw [Group.forget m.2,m.1,t]

def range (w : String) (v : Bool) : Loose.Range :=
  match splitText w with
  | none => .empty
  | some ((_,k),s) => if k = .lyap ∨ v = true then Loose.fast s else .empty

theorem lookup (w : String) (v : Bool) (n : Nat) :
    (range w v).contains n = true ↔ ∃ i k s, w = initial (i,k) ++ s ∧
      (k = .lyap ∨ v = true) ∧ (Loose.fast s).contains n = true := by
  simp only [← parts]
  cases e : splitText w with
  | none => simp [range,e,Loose.Range.contains]
  | some z =>
    rcases z with ⟨⟨i,k⟩,s⟩
    simp only [range,e,Option.some.injEq,Prod.mk.injEq]
    constructor
    · split
      · rename_i a
        exact fun h => ⟨i,k,s,⟨⟨rfl,rfl⟩,rfl⟩,a,h⟩
      · exact fun h => Bool.noConfusion h
    · rintro ⟨_,_,_,⟨⟨rfl,rfl⟩,rfl⟩,a,h⟩
      rw [if_pos a]
      exact h

-- connects: Panini.Whole.TripClause | Panini.Whole.LooseReplay | counts | A single checked range for each complete sentence and register, with a witness at every admissible length.
theorem counts (w : String) (v : Bool) (n : Nat) :
    (range w v).contains n = true ↔ ∃ x, Witness w v n x := by
  rw [lookup]
  constructor
  · rintro ⟨i,k,s,rfl,a,h⟩
    exact ⟨_,builds i v k s n a h⟩
  · rintro ⟨x,rfl,h,m⟩
    obtain ⟨_,k,s,a,t,d⟩ := (surface ..).mp h
    exact ⟨x.lead.owner.item,k,s,d,a,(Loose.fast_iff ..).mpr ⟨onward x,t,m⟩⟩

def replay (w : String) (v : Bool) (n : Nat) : Option Request :=
  if (range w v).contains n then
    (splitText w).map fun z => build z.1.1 v z.2 n
  else none

theorem sound (w : String) (v : Bool) (n : Nat) (x : Request) (e : replay w v n = some x) :
    Witness w v n x := by
  rw [replay] at e
  split at e
  · rename_i b
    obtain ⟨i,k,s,d,a,h⟩ := (lookup ..).mp b
    rw [(parts ..).mpr d] at e
    cases e
    rw [d]
    exact builds i v k s n a h
  · contradiction

theorem complete (w : String) (v : Bool) (n : Nat) :
    (replay w v n).isSome = true ↔ ∃ x, Witness w v n x := by
  rw [← counts,replay]
  cases e : (range w v).contains n with
  | false => rfl
  | true =>
    obtain ⟨i,k,s,d,_,_⟩ := (lookup ..).mp e
    rw [(parts ..).mpr d]
    rfl

end Panini.Whole.Trip
