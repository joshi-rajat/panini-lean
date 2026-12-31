import Panini.Whole.MealDependents

/-!
# The joined place phrase

Generate both dependent tails from a common predicate before joining
the words. The locus head is the only word at pause. All three raw
counts are arbitrary, including the rejected zero inputs.
-/

namespace Panini.Whole.Meal
open Batch Grammar Nominal
open B063 (Count)

structure Input where
  event : Event
  persons : Nat
  dishes : Nat
  places : Nat

def Domain (x : Input) :=
  Valid x.event ∧ 0 < x.persons ∧ 0 < x.dishes ∧ 0 < x.places

def Numbers (x : Input) (i j k : Count) :=
  Numbered x.persons i ∧ Numbered x.dishes j ∧ Numbered x.places k

structure Record where
  a : Limb
  b : Limb
  h : History
  text : String

def run (s : Bool) (x : Input) : List (Record × String) :=
  if admits x.event then
    ((nouns s).run (person x.event x.persons)).flatMap fun a =>
    ((nouns s).run (rice x.event x.dishes)).flatMap fun b =>
    (head s x.places).flatMap fun (h,t) =>
    (join (Frame.spells a) (Frame.spells b) t).map fun w => (⟨a,b,h,t⟩,w)
  else []

def Legal (x : Input) (r : Record) (w : String) :=
  Valid x.event ∧ Proper (person x.event x.persons) r.a ∧
    Proper (rice x.event x.dishes) r.b ∧ HeadHistory x.places r.h r.text ∧
    ∃ k, Numbered x.places k ∧ w ∈ reference r.a.1.1.2 r.b.1.1.2 k

theorem reference_iff {x : Input} {a b : Limb} {h : History} {t : String}
    (p : Proper (person x.event x.persons) a)
    (q : Proper (rice x.event x.dishes) b) (v : HeadHistory x.places h t) (w : String) :
    w ∈ join (Frame.spells a) (Frame.spells b) t ↔
    ∃ k, Numbered x.places k ∧ w ∈ reference a.1.1.2 b.1.1.2 k := by
  obtain ⟨k,u,rfl⟩ := (at_pause true _ _).mp ⟨h,(head_iff _ _ _ _).mpr v⟩
  rw [shows _ (person_only _ _) "devadatt" ((parse_iff _ _).mp rfl) _ p,
      shows _ (rice_only _ _) "odan" ((parse_iff _ _).mp rfl) _ q]
  change w ∈ join (actor _) (patient _) (word k) ↔ _
  rw [joins]
  constructor
  · exact fun m => ⟨k,u,m⟩
  · rintro ⟨l,f,m⟩
    obtain rfl := Construction.number_unique u f
    exact m

theorem run_iff (s : Bool) (x : Input) (r : Record) (w : String) :
    (r,w) ∈ run s x ↔ Legal x r w := by
  rcases r with ⟨a,b,h,t⟩
  unfold run
  split
  · rename_i d
    have k := (admissible _).mp d
    simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq,Record.mk.injEq,
      Legal,k,true_and]
    constructor
    · rintro ⟨_,m,_,n,⟨_,_⟩,e,_,v,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
      have q := (head_iff _ _ _ _).mp e
      have u := (proper_iff s _ (person_only _ _) _).mp m
      have z := (proper_iff s _ (rice_only _ _) _).mp n
      exact ⟨u,z,q,(reference_iff (x := x) u z q _).mp v⟩
    · rintro ⟨m,n,q,v⟩
      exact ⟨a,(proper_iff s _ (person_only _ _) _).mpr m,
        b,(proper_iff s _ (rice_only _ _) _).mpr n,(h,t),(head_iff s _ _ _).mpr q,w,(reference_iff (x := x) m n q w).mpr v,
          ⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  · rename_i d
    simp [Legal,← admissible,d]

theorem projected (s : Bool) (x : Input) (p : Valid x.event) (i j k : Count)
    (m : Numbers x i j k) : (run s x).map Prod.snd = reference i j k := by
  obtain ⟨u,v,z⟩ := m
  have a := suffix s _ (person_only x.event x.persons) "devadatt" ((parse_iff _ _).mp rfl) i u
  have b := suffix s _ (rice_only x.event x.dishes) "odan" ((parse_iff _ _).mp rfl) j v
  calc
    _ = (((nouns s).run (person x.event x.persons)).map Frame.spells).flatMap fun l =>
        (((nouns s).run (rice x.event x.dishes)).map Frame.spells).flatMap fun r =>
        ((head s x.places).map Prod.snd).flatMap (join l r) := by
      simp [run,(admissible _).mpr p,List.map_flatMap,List.flatMap_map,Function.comp_def]
    _ = reference i j k := by
      rw [a,b,words s _ k z]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact joins i j k

theorem generates (s : Bool) (x : Input) (w : String) :
    (∃ t, (t,w) ∈ run s x) ↔ Valid x.event ∧ ∃ i j k, Numbers x i j k ∧ w ∈ reference i j k := by
  constructor
  · rintro ⟨t,m⟩
    obtain ⟨v,a,b,_,k,h,u⟩ := (run_iff _ _ _ _).mp m
    exact ⟨v,_,_,k,⟨a.2.1,b.2.1,h⟩,u⟩
  · rintro ⟨v,i,j,k,q,m⟩
    rw [← projected s x v i j k q] at m
    simpa using m

theorem progress (x : Input) : Domain x ↔ ∃ t w, Legal x t w := by
  simp only [Domain,Alternating.has_number]
  constructor
  · rintro ⟨v,⟨i,a⟩,⟨j,b⟩,⟨k,c⟩⟩
    have n : reference i j k ≠ [] := by cases j <;> exact List.cons_ne_nil _ _
    obtain ⟨w,m⟩ := List.exists_mem_of_ne_nil _ n
    obtain ⟨t,r⟩ := (generates false x w).mpr ⟨v,i,j,k,⟨a,b,c⟩,m⟩
    exact ⟨t,w,(run_iff _ _ _ _).mp r⟩
  · rintro ⟨t,_,v,a,b,_,k,c,_⟩
    exact ⟨v,⟨_,a.2.1⟩,⟨_,b.2.1⟩,⟨k,c⟩⟩

def grammar (s : Bool) : Pass Input Record String :=
  ⟨Domain,Legal,run s,run_iff s,progress⟩

theorem total (s : Bool) (x : Input) :
    (run s x ≠ []) ↔ Domain x := ((grammar s).productive x).symm

def prefixOK (s : Bool) (i : Noun) (t : Limb) := Evidence.prefixOK Dependent.test s i t.1 t.2

theorem checked (s : Bool) (i : Noun) (p : Only i) (t : Limb) :
    prefixOK s i t = true ↔ Proper i t :=
  (Evidence.prefix_iff _ _ _ _ _).trans (proper_iff _ _ p _)

def replay (s : Bool) (x : Input) (t : Record) (w : String) :=
  admits x.event && prefixOK s (person x.event x.persons) t.a &&
    prefixOK s (rice x.event x.dishes) t.b &&
    build.any (fun stem => Evidence.replay s (headRequest x.places stem) t.h t.text) &&
    (join (Frame.spells t.a) (Frame.spells t.b) t.text).contains w

-- connects: Panini.Whole.MealDependents | Panini.Whole.MealHead | replay_iff | Replay both supplied prefixes and the inflected past head before testing all three boundaries.
theorem replay_iff (s : Bool) (x : Input) (t : Record) (w : String) :
    replay s x t w = true ↔ (t,w) ∈ run s x := by
  have h : build.any (fun stem => Evidence.replay s (headRequest x.places stem) t.h t.text) =
      true ↔ HeadHistory x.places t.h t.text := by
    simp [derived.2,Evidence.validates,Nominal.sound_complete,HeadHistory,derived.1]
  simp only [replay,Bool.and_eq_true,h,admissible,checked _ _ (person_only _ _),
    checked _ _ (rice_only _ _),List.contains_iff,run_iff,Legal,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun a => and_congr_right fun b =>
    and_congr_right fun v => reference_iff (x := x) a b v w

def Boundaries (t : Record) :=
  (t.a.1.1.2 = .sg → Certified.Sandhi.Elevated av) ∧
  (t.a.1.1.2 = .du → Kept "devadattayo" beforeO) ∧
  (t.b.1.1.2 = .du → Kept "odanayo" beforeBh) ∧
  (t.a.1.1.2 = .pl → ¬Certified.Sibilants.FinalMSpec (nasal .o)) ∧
  (t.b.1.1.2 = .pl → Certified.Sibilants.FinalMSpec (nasal .bh) ∧
    ∀ r, r ∈ choices ↔ Certified.Consonants.wordNasalSpec (nasalSite r))

-- connects: Panini.Whole.MealJoin | Panini.Whole.Coarguments | certified | Check the two simultaneous genitives, their different word contacts, and the place head in one history.
theorem certified (s : Bool) (x : Input) (t : Record) (w : String) :
    (t,w) ∈ run s x ↔ Legal x t w ∧ Boundaries t ∧ replay s x t w = true := by
  exact ⟨fun h => ⟨(run_iff _ _ _ _).mp h,
    ⟨fun _ => strong,fun _ => dual.1,fun _ => dual.2,fun _ => nasal_iff.1,fun _ => nasal_iff.2⟩,
    (replay_iff _ _ _ _).mpr h⟩,fun k => (replay_iff _ _ _ _).mp k.2.2⟩

end Panini.Whole.Meal
