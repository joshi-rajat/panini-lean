import Panini.Whole.BodyCount
import Panini.Whole.VowelPrint

/-!
# Exactly how many readings survive printing?

Count different (adverb, body phones, noun count, predicate, verbal
number, role) tuples. Identities, plural cardinalities and equivalent
histories are intentionally absent. The alphabet and the neuter stem
test are those of VowelDual. The spelling test is deliberately weak:
p h and ph are both considered when they encode the same characters.
This measures an ambiguity of representation, without asserting that
two dictionary entries exist or that every cluster is possible.
-/

namespace Panini.Whole.VowelReadings
open Batch Certified
open VowelPrint (Key key Possible)
open VowelClause (Sense roles)
open VowelDual (text Valid)
open ShortGrant (Conditions)
open DrinkGrade (Cue)

def accepted (w : String) :=
  Integration.Retroflex.base? (w ++ "a") == some w

theorem accept_iff (xs : VowelDual.Body) :
    accepted (text xs) = true ↔ Valid xs := by
  rw [accepted,beq_iff_eq,Nominal.parse_iff]
  rfl

abbrev Answer := Cue × Sense

def candidates (a : Key) : List Answer :=
  (BodyCount.bodies a.base).flatMap fun xs =>
    (roles a.count a.agreement).map fun r =>
      (a.cue,⟨xs,a.count,a.action,a.agreement,r⟩)

theorem member (a : Key) (q : Cue) (s : Sense) :
    (q,s) ∈ candidates a ↔ a = key q s ∧ s.role ∈ roles s.count s.agreement := by
  rcases a with ⟨b,k,u,e,m⟩
  rcases s with ⟨xs,i,f,n,r⟩
  simp only [candidates,List.mem_flatMap,BodyCount.mem_bodies,List.mem_map,
    Prod.mk.injEq,Sense.mk.injEq,key,Key.mk.injEq]
  constructor
  · rintro ⟨_,rfl,_,h,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,h⟩
  · rintro ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,h⟩
    exact ⟨_,rfl,_,h,rfl,rfl,rfl,rfl,rfl,rfl⟩

def listen (w : String) : List Answer :=
  match VowelPrint.read w with
  | none => []
  | some a => if accepted a.base then candidates a else []

theorem listened (w : String) (q : Cue) (s : Sense) :
    (q,s) ∈ listen w ↔ VowelPrint.read w = some (key q s) ∧
      Valid s.body ∧ s.role ∈ roles s.count s.agreement := by
  rw [listen]
  cases VowelPrint.read w with
  | none => simp
  | some a =>
    simp only [List.mem_ite_nil_right,member,Option.some.injEq]
    by_cases h : a = key q s
    · subst a
      simp [key,accept_iff]
    · simp [h]

-- connects: Panini.Whole.VowelPrint | Panini.Whole.BodyCount | exact | The segmentations of the stem and role choices are the only remaining unknowns after reading the right edge.
theorem exact (t : Tense.Calendar) (c : Conditions) (w : String) (q : Cue) (s : Sense) :
    (∃ a, a.cue = q ∧ Possible t c w a s) ↔ Tense.Present t ∧ (q,s) ∈ listen w := by
  simp only [VowelPrint.inverse,listened]
  constructor
  · rintro ⟨a,rfl,p,_,x⟩
    exact ⟨p,x⟩
  · rintro ⟨p,x⟩
    exact ⟨VowelScene.plain q,rfl,p,rfl,x⟩

theorem roleDistinct (k : Nat) (m : B063.Count) : (roles k m).Nodup := by
  match k with
  | 0 | 1 | 2 | _ + 3 => cases m <;> simp [roles]

theorem noRepeats (a : Key) : (candidates a).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_,(BodyCount.distinct a.base).imp ?_⟩
  · intro xs _
    refine List.pairwise_map.mpr ((roleDistinct ..).imp ?_)
    intro r u h j
    exact h (congrArg (fun x : Answer => x.2.role) j)
  · intro xs ys h b e d f j
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp f
    exact h (congrArg (fun x : Answer => x.2.body) j)

theorem distinct (w : String) : (listen w).Nodup := by
  unfold listen
  split
  · simp
  · split
    · exact noRepeats _
    · simp

theorem product (a : Key) : (candidates a).length =
    (BodyCount.bodies a.base).length * (roles a.count a.agreement).length := by
  unfold candidates
  induction BodyCount.bodies a.base with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons,List.length_append,List.length_map,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

/-- Count without building a potentially exponential list. -/
def count (w : String) :=
  match VowelPrint.read w with
  | none => 0
  | some a =>
    if accepted a.base && BodyCount.known a.base then
      2 ^ BodyCount.digraphs a.base * (roles a.count a.agreement).length
    else 0

theorem fast (w : String) : (listen w).length = count w := by
  unfold listen count
  cases VowelPrint.read w with
  | none => rfl
  | some a =>
    cases h : accepted a.base <;> cases j : BodyCount.known a.base <;>
      simp [h,j,product,BodyCount.length]

theorem number {k : Nat} {m : B063.Count} {r : VowelCase.Role} (h : r ∈ roles k m) :
    (roles k m).length = if k = 2 ∧ m = .du then 2 else 1 := by
  rcases ((VowelClause.admissible ..).mp h).1 with ⟨_,rfl⟩|⟨_,rfl⟩ <;> cases m <;> rfl

theorem multiplicity {t : Tense.Calendar} {c : Conditions} {w : String}
    {a : FordAdverb.Request} {s : Sense} (h : Possible t c w a s) :
    (listen w).length = 2 ^ BodyCount.digraphs (text s.body) *
      (if s.count = 2 ∧ s.agreement = .du then 2 else 1) := by
  obtain ⟨_,_,b,v,r⟩ := (VowelPrint.inverse ..).mp h
  rw [listen,b]
  change (if accepted (text s.body) then candidates _ else []).length = _
  rw [if_pos ((accept_iff ..).mpr v),product]
  simp only [key,BodyCount.length_text,number r]

theorem examples :
    count "mitreatrapaśyataḥ" = 2 ∧ count "mitreatrapaśyati" = 1 ∧
    count "phaleatrapaśyataḥ" = 4 ∧ count "phaletrataraḥ" = 0 ∧
    count "phaledhunātarataḥ" = 2 ∧ count "phaletrapaśyanti" = 2 ∧
    count "eatrapaśyati" = 0 ∧ count "?eatrapaśyataḥ" = 0 ∧ count "" = 0 := by
  decide +kernel

end Panini.Whole.VowelReadings
