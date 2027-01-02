import Panini.Whole.VowelCase
import Panini.Whole.VowelTail
import Panini.Whole.VowelVerb

/-!
# Who can the noun refer to after contact and agreement?

In a transitive scene the overt noun may express the agent, a separate
object or a locus. Take the same participant's identity and count to
case assignment and to the third-person active. Other arguments may
be silent. Observe the noun joined to a supplied vowel-initial word,
and the verb at pause as a separate string. The listener has neither
a dictionary of stems nor a preassigned case. It must justify every
proposed reading by an actual forward run.

This search retains the VowelCase restriction to e citations of regular
neuter short-a stems. The choice of roles, the event inventory and
the separate verb boundary are assumptions. This is a test of forms,
without lexical plausibility judgments, accent or discourse inference.
-/

namespace Panini.Whole.VowelClause
open Batch Certified
open B063 (Count)
open VowelCase (Role View Coherent)
open WordContact (Next Phrase)
open VowelDual (Body)
open ShortGrant (Conditions)
open Sight (Event)

abbrev Sound := Phrase × String

def run (e : Event) (t : Tense.Calendar) (v : View) (xs : Body)
    (n : Next) (c : Conditions) : List Sound :=
  (VowelVerb.run e t v.actor.id v.actor.count).flatMap fun w =>
    (VowelCase.run v xs n c).map fun ys => (ys,w)

def Uses (r : Role) (k : Nat) : Prop :=
  ((r = .agent ∨ r = .object) ∧ k = 2) ∨ (r = .locus ∧ k = 1)

theorem front (v : View) (xs : Body) (n : Next) (c : Conditions) (ys : Phrase) :
    ys ∈ VowelCase.run v xs n c ↔ Coherent v ∧ Uses v.role v.focus.count ∧
      VowelTail.read n ys = some (xs,v.focus.count) := by
  rw [VowelCase.run_iff,VowelTail.read_iff n ys xs v.focus.count c]
  simp only [VowelDual.runE_iff]
  constructor
  · rintro ⟨h,g,⟨r,k,w⟩|⟨r,k,w⟩⟩
    · exact ⟨h,.inl ⟨r,k⟩,.nom,g,.inl ⟨.inl rfl,k,w⟩⟩
    · exact ⟨h,.inr ⟨r,k⟩,.loc,g,.inr ⟨rfl,k,w⟩⟩
  · rintro ⟨h,u,d,g,x⟩
    refine ⟨h,g,?_⟩
    rcases u with ⟨r,k⟩|⟨r,k⟩ <;> rcases x with ⟨_,l,w⟩|⟨_,l,w⟩
    · exact .inl ⟨r,k,w⟩
    · omega
    · omega
    · exact .inr ⟨r,k,w⟩

-- connects: Panini.Whole.VowelCase | Panini.Whole.VowelVerb | forward | The same acting party must license the finite agreement and the case seen before contact.
theorem forward (e : Event) (t : Tense.Calendar) (v : View) (xs : Body)
    (n : Next) (c : Conditions) (o : Sound) :
    o ∈ run e t v xs n c ↔ Tense.Present t ∧ Coherent v ∧ Uses v.role v.focus.count ∧
      VowelTail.read n o.1 = some (xs,v.focus.count) ∧
      ∃ m, Nominal.Numbered v.actor.count m ∧ VowelVerb.parse o.2 = some (e,m) := by
  rcases o with ⟨ys,w⟩
  simp only [run,List.mem_flatMap,List.mem_map,Prod.mk.injEq,VowelVerb.run_iff,front]
  constructor
  · rintro ⟨_,⟨p,f⟩,_,⟨a,u,r⟩,rfl,rfl⟩
    exact ⟨p,a,u,r,f⟩
  · rintro ⟨p,a,u,r,f⟩
    exact ⟨_,⟨p,f⟩,_,⟨a,u,r⟩,rfl,rfl⟩

def roles : Nat → Count → List Role
  | 1,_ => [.locus]
  | 2,.du => [.agent,.object]
  | 2,_ => [.object]
  | _,_ => []

theorem admissible (k : Nat) (m : Count) (r : Role) :
    r ∈ roles k m ↔ Uses r k ∧ (r = .agent → m = .du) := by
  match k with
  | 0 | 1 | 2 | _ + 3 => cases r <;> cases m <;> simp [roles,Uses]

theorem agrees {v : View} {m : Count} (a : Coherent v) (b : Uses v.role v.focus.count)
    (h : Nominal.Numbered v.actor.count m) : v.role ∈ roles v.focus.count m := by
  refine (admissible ..).mpr ⟨b,?_⟩
  intro e
  have eq := a.2.2
  rw [e] at eq b
  change v.focus = v.actor at eq
  have k : v.actor.count = 2 := by simpa [Uses,eq] using b
  cases m <;> simp [Nominal.Numbered,k] at h ⊢

def size : Count → Nat
  | .sg => 1
  | .du => 2
  | .pl => 3

/-- A witness for each possible reading. Three represents any plural.
The event and individual labels are private to the witness. -/
def scene (k : Nat) (m : Count) (r : Role) : View :=
  ⟨0,⟨0,size m⟩,⟨if r = .agent then 0 else 1,k⟩,r⟩

theorem realizes {k : Nat} {m : Count} {r : Role} (h : r ∈ roles k m) :
    Coherent (scene k m r) ∧ Nominal.Numbered (size m) m := by
  obtain ⟨u,e⟩ := (admissible ..).mp h
  rcases u with ⟨rfl|rfl,rfl⟩|⟨rfl,rfl⟩
  · have j := e rfl
    subst m
    simp [Coherent,scene,size,Nominal.Numbered]
  all_goals cases m <;> simp [Coherent,scene,size,Nominal.Numbered]

structure Sense where
  body : Body
  count : Nat
  action : Event
  agreement : Count
  role : Role
  deriving DecidableEq, Repr

def listen (n : Next) (o : Sound) : List Sense :=
  (VowelTail.read n o.1).toList.flatMap fun b =>
    (VowelVerb.parse o.2).toList.flatMap fun p =>
      (roles b.2 p.2).map fun r => ⟨b.1,b.2,p.1,p.2,r⟩

theorem listened (n : Next) (o : Sound) (s : Sense) :
    s ∈ listen n o ↔ VowelTail.read n o.1 = some (s.body,s.count) ∧
      VowelVerb.parse o.2 = some (s.action,s.agreement) ∧
      s.role ∈ roles s.count s.agreement := by
  rcases s with ⟨xs,k,e,m,r⟩
  simp only [listen,List.mem_flatMap,Option.mem_toList,List.mem_map,Sense.mk.injEq]
  constructor
  · rintro ⟨⟨x,i⟩,a,⟨y,j⟩,b,q,h,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨a,b,h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨_,a,_,b,_,h,rfl,rfl,rfl,rfl,rfl⟩

/-- A possible analysis needs a single concrete scene realizing every
field of the proposed reading. The identities of silent participants
are unobserved. -/
def Possible (t : Tense.Calendar) (n : Next) (c : Conditions) (o : Sound) (s : Sense) :=
  ∃ v : View, v.role = s.role ∧ v.focus.count = s.count ∧
    Nominal.Numbered v.actor.count s.agreement ∧ o ∈ run s.action t v s.body n c

-- connects: Panini.Whole.VowelTail | Panini.Whole.VowelVerb | inverse | Recover all possible roles without a candidate dictionary, taking the verbal number from the separate word.
theorem inverse (t : Tense.Calendar) (n : Next) (c : Conditions) (o : Sound) (s : Sense) :
    Possible t n c o s ↔ Tense.Present t ∧ s ∈ listen n o := by
  rw [listened]
  constructor
  · rintro ⟨v,r,k,b,h⟩
    obtain ⟨time,g,u,a,m,l,p⟩ := (forward ..).mp h
    have eq := Option.some.inj (((Nominal.column ..).mpr l).symm.trans ((Nominal.column ..).mpr b))
    subst m
    exact ⟨time,k ▸ a,p,by rw [← k,← r]; exact agrees g u b⟩
  · rintro ⟨p,f,w,h⟩
    obtain ⟨g,b⟩ := realizes h
    exact ⟨_,rfl,rfl,b,(forward ..).mpr ⟨p,g,((admissible ..).mp h).1,f,_,b,w⟩⟩

theorem readings (n : Next) (o : Sound) {s : Sense} (h : s ∈ listen n o) :
    listen n o = (roles s.count s.agreement).map fun r => {s with role := r} := by
  obtain ⟨a,b,_⟩ := (listened ..).mp h
  rw [listen,a,b]
  simp

theorem bound (n : Next) (o : Sound) :
    (listen n o).Nodup ∧ (listen n o).length ≤ 2 := by
  rw [listen]
  cases VowelTail.read n o.1 with
  | none => simp
  | some p =>
    cases VowelVerb.parse o.2 with
    | none => simp
    | some q =>
      rcases p with ⟨_,k⟩
      rcases q with ⟨_,m⟩
      match k with
      | 0 | 1 | 2 | _ + 3 => cases m <;> simp [roles]

theorem two (n : Next) (o : Sound) {s : Sense} (h : s ∈ listen n o) :
    (listen n o).length = 2 ↔ s.count = 2 ∧ s.agreement = .du := by
  rw [readings n o h,List.length_map]
  rcases s with ⟨_,k,_,m,_⟩
  match k with
  | 0 | 1 | 2 | _ + 3 => cases m <;> simp [roles]

theorem ambiguity {t : Tense.Calendar} {n : Next} {c : Conditions} {o : Sound} {s : Sense}
    (h : Possible t n c o s) :
    (∃ u, Possible t n c o u ∧ u ≠ s) ↔ s.count = 2 ∧ s.agreement = .du := by
  obtain ⟨p,a⟩ := (inverse ..).mp h
  rw [← two n o a]
  simp only [inverse,p,true_and]
  have d := bound n o
  generalize listen n o = xs at a d ⊢
  match xs with
  | [] => contradiction
  | [x] => simp only [List.mem_singleton] at a; subst x; simp
  | [x,y] =>
    have diff : x ≠ y := by simpa using d.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl
    · exact iff_of_true ⟨_,by simp,diff.symm⟩ rfl
    · exact iff_of_true ⟨_,by simp,diff⟩ rfl
  | _ :: _ :: _ :: _ => simp at d

/-! A constructed mitra example. Each proposed value in the list below
has a concrete forward witness by inverse at any present time. -/
def mitr : Body := [.listed .m,.listed .i,.listed .t,.listed .r]

def now : Tense.Calendar := ⟨7,4,2,⟨4,some 3⟩,[]⟩

def twoFriends : Phrase :=
  [.p .m,.p .i,.p .t,.p .r,.p .e,.p .a,.p .t,.p .r,.p .a].map WordContact.oral

def inOne : Phrase :=
  [.p .m,.p .i,.p .t,.p .r,.p .e,.p .t,.p .r,.p .a].map WordContact.oral

theorem readings_at_see :
    listen VowelDual.atra (twoFriends,"paśyati") = [⟨mitr,2,.see,.sg,.object⟩] ∧
    listen VowelDual.atra (twoFriends,"paśyataḥ") =
      [⟨mitr,2,.see,.du,.agent⟩,⟨mitr,2,.see,.du,.object⟩] ∧
    listen VowelDual.atra (twoFriends,"paśyanti") = [⟨mitr,2,.see,.pl,.object⟩] ∧
    listen VowelDual.atra (inOne,"paśyataḥ") = [⟨mitr,1,.see,.du,.locus⟩] ∧
    listen VowelDual.atra (twoFriends,"paśyatas") = [] ∧
    listen VowelDual.atra (twoFriends.tail.tail.tail.tail,"paśyati") = [] := by
  decide +kernel

theorem directions :
    run .see now (scene 2 .du .agent) mitr VowelDual.atra {} = [(twoFriends,"paśyataḥ")] ∧
    run .see now (scene 2 .du .object) mitr VowelDual.atra {} = [(twoFriends,"paśyataḥ")] ∧
    run .see now (scene 2 .sg .agent) mitr VowelDual.atra {} = [] ∧
    run .see now (scene 2 .sg .object) mitr VowelDual.atra {} = [(twoFriends,"paśyati")] := by
  decide +kernel

end Panini.Whole.VowelClause
