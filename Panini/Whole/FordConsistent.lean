import Panini.Whole.FordNumberJoin

/-!
# Choosing a policy once for both contacts

FordNumberJoin pools alternatives at each edge of a short-a-initial
accusative. Here we also ask for one value of the doubling parameter
throughout. We use precisely FordSchools.linked on the left. Only its
Śākalya setting offers the short-i hiatus of 6.1.127, alongside yaṇ
with singleton t. On the right we reuse FordNumberEdge, including its
continuous-speech reading of 8.4.47 and the school restrictions of
8.4.50–52. The two tests inspect short a before t versus long ā before n.

These are comparisons of the specified policies. Linking the two
Śākalya provisions is a modeling choice. The comparison does not
establish that anyone else rejected hiatus, or that any particular
string is attested. See FordSchools and FordNumberEdge for the readings,
controls and source references. We keep FordNumberJoin's assumptions
about the two padas at each contact and the opaque stem body.
-/

namespace Panini.Whole.FordConsistent
open Batch
open B063 (Count)
open B200 (Doubling)
open Gomati (Item)
open FordContact (choices Route)
open FordSchools (linked)
open FordNumberJoin (join)

def fronts (d : Doubling) :=
  choices.filter (FordSchools.check (linked d))

theorem fronts_iff (d : Doubling) (r : Route) (c : Bool) :
    (r,c) ∈ fronts d ↔ FordSchools.Allowed (linked d) r c := by
  rw [fronts,List.mem_filter,FordContact.choices_iff,FordSchools.checked]
  exact and_iff_right_of_imp FordSchools.ordinary

/-- Each contact first has its own parameter. The diagonal fixes it once. -/
def combine (d e : Doubling) (i : Item) (b : String) (n : Count) :=
  if b.data.head? == some 'a' then
    (fronts d).flatMap fun q => (FordNumberEdge.bySchool e b n).map (join i q)
  else []

def run (d : Doubling) := combine d d

def Reading (d e : Doubling) (i : Item) (b : String) (n : Count) (z : String) :=
  b.data.head? = some 'a' ∧
    ∃ r c t, FordSchools.Allowed (linked d) r c ∧ FordNumberEdge.Reading e b n t ∧
      z = join i (r,c) t

theorem paths (d e : Doubling) (i : Item) (b : String) (n : Count) (z : String) :
    z ∈ combine d e i b n ↔ b.data.head? = some 'a' ∧
      ∃ q ∈ fronts d, ∃ t ∈ FordNumberEdge.bySchool e b n, join i q t = z := by
  simp only [combine,List.mem_ite_nil_right,beq_iff_eq,List.mem_flatMap,List.mem_map]

-- connects: Panini.Whole.FordSchools | Panini.Whole.FordNumberEdge | combine_iff | Apply the linked policy to the left contact and the selected doubling view to the right.
theorem combine_iff (d e : Doubling) (i : Item) (b : String) (n : Count) (z : String) :
    z ∈ combine d e i b n ↔ Reading d e i b n z := by
  simp only [paths,Prod.exists,fronts_iff,FordNumberEdge.bySchool_iff,Reading]
  constructor
  · rintro ⟨a,r,c,h,t,g,k⟩
    exact ⟨a,r,c,t,h,g,k.symm⟩
  · rintro ⟨a,r,c,t,h,g,k⟩
    exact ⟨a,r,c,h,t,g,k.symm⟩

theorem run_iff (d : Doubling) (i : Item) (b : String) (n : Count) (z : String) :
    z ∈ run d i b n ↔ Reading d d i b n z :=
  combine_iff ..

/-- A different front or a different object ending cannot mask a failed test. -/
theorem contacts (d e : Doubling) (i : Item) (b : String) (n : Count)
    (q : FordContact.Reading) (t : String) :
    join i q t ∈ combine d e i b n ↔ b.data.head? = some 'a' ∧
      q ∈ fronts d ∧ t ∈ FordNumberEdge.bySchool e b n := by
  rw [paths]
  constructor
  · rintro ⟨a,q',f,t',g,h⟩
    obtain ⟨rfl,rfl⟩ := FordNumberJoin.join_injective h
    exact ⟨a,f,g⟩
  · rintro ⟨a,f,g⟩
    exact ⟨a,q,f,t,g,rfl⟩

/-! ## Closed lists for one linked policy -/

def second (d : Doubling) : FordContact.Reading :=
  if d = .sakalya then (.apart,false) else (.glide,true)

theorem fronts_eq (d : Doubling) :
    fronts d = [(.glide,false),second d] := by
  cases d <;> rfl

def endings (d : Doubling) (b : String) : Count → List String
  | .sg => [b ++ "aṃpaśyati",b ++ "ampaśyati"]
  | .du => [b ++ "aupaśyati"]
  | .pl => if d = .unrestricted ∨ d = .sakatayana then
      [b ++ "ānpaśyati",b ++ "ānnpaśyati"] else [b ++ "ānpaśyati"]

theorem run_eq (d : Doubling) (i : Item) (b : String) (n : Count) :
    run d i b n =
      if b.data.head? = some 'a' then
        (endings d b n).map (join i (.glide,false)) ++
        (endings d b n).map (join i (second d))
      else [] := by
  have h : FordNumberEdge.bySchool d b n = endings d b n := by
    rw [FordNumberEdge.bySchool_eq]
    cases n <;> rfl
  simp only [run,combine,beq_iff_eq,fronts_eq,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,h]

theorem length (d : Doubling) (i : Item) (b : String) (n : Count)
    (a : b.data.head? = some 'a') :
    (run d i b n).length =
      if n = .du ∨ (n = .pl ∧ (d = .sakalya ∨ d = .teachers)) then 2 else 4 := by
  rw [run_eq,if_pos a,List.length_append,List.length_map,List.length_map]
  cases n <;> cases d <;> rfl

theorem subset (d e : Doubling) (i : Item) (b : String) (n : Count) :
    combine d e i b n ⊆ FordNumberJoin.run i b n := by
  intro z h
  obtain ⟨a,q,f,t,g,k⟩ := (paths ..).mp h
  exact (FordNumberJoin.paths ..).mpr
    ⟨a,q,(List.mem_filter.mp f).1,t,FordNumberEdge.bySchool_subset e b n t g,k⟩

/-- Pooling locally coincides exactly with allowing two different settings. -/
theorem pooled (i : Item) (b : String) (n : Count) (z : String) :
    z ∈ FordNumberJoin.run i b n ↔ ∃ d e, z ∈ combine d e i b n := by
  constructor
  · intro h
    obtain ⟨a,⟨r,c⟩,f,t,g,rfl⟩ := (FordNumberJoin.paths ..).mp h
    have k := ((FordContact.possibilities ..).mp ((FordContact.choices_iff ..).mp f)).2
    rcases k with rfl | rfl
    · refine ⟨.unrestricted,.unrestricted,(contacts ..).mpr ⟨a,?_,g⟩⟩
      rw [fronts_iff,FordSchools.conditions]
      exact ⟨.inl rfl,.inr ⟨rfl,by decide⟩⟩
    · refine ⟨.sakalya,.unrestricted,(contacts ..).mpr ⟨a,?_,g⟩⟩
      rw [fronts_iff,FordSchools.conditions]
      exact ⟨.inr rfl,.inl rfl⟩
  · rintro ⟨d,e,h⟩
    exact subset d e i b n h

private theorem one_ne_two (b : String) : b ++ "ānpaśyati" ≠ b ++ "ānnpaśyati" := by
  intro e
  have h := congrArg String.data e
  simp only [String.data_append] at h
  exact (by decide : "ānpaśyati" ≠ "ānnpaśyati") (String.ext (List.append_cancel_left h))

theorem nodup (d : Doubling) (i : Item) (b : String) (n : Count) :
    (run d i b n).Nodup := by
  have h : (endings d b n).Nodup := by
    have k := FordNumberJoin.right_nodup b n
    rw [FordNumberEdge.run_eq] at k
    cases n with
    | pl =>
      rw [endings]
      split
      · exact k
      · simp
    | _ => exact k
  have m (q : FordContact.Reading) : ((endings d b n).map (join i q)).Nodup :=
    List.pairwise_map.mpr (h.imp (fun x e => x (FordNumberJoin.join_injective e).2))
  rw [run_eq]
  split
  · refine List.pairwise_append.mpr ⟨m _,m _,?_⟩
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    have diff : (Route.glide,false) ≠ second d := by cases d <;> decide
    exact fun e => diff (FordNumberJoin.join_injective e).1
  · exact List.nodup_nil

/-! ## What the two visible contacts require of their policies -/

theorem front_policy (d : Doubling) (r : Route) (c : Bool) (f : (r,c) ∈ choices) :
    (r,c) ∈ fronts d ↔
      (r = .apart → d = .sakalya) ∧ (c = true → d ≠ .sakalya) := by
  have k := ((FordContact.possibilities ..).mp ((FordContact.choices_iff ..).mp f)).2
  rw [fronts_iff,FordSchools.conditions]
  rcases k with rfl | rfl <;> simp [FordSchools.Conditions,linked]
  · cases c <;> simp
  · cases r <;> simp

theorem back_policy (d : Doubling) (b : String) (n : Count) (t : String)
    (g : t ∈ FordNumberEdge.run b n) :
    t ∈ FordNumberEdge.bySchool d b n ↔
      (n = .pl → t = b ++ "ānnpaśyati" → d = .unrestricted ∨ d = .sakatayana) := by
  rw [FordNumberEdge.run_eq] at g
  rw [FordNumberEdge.bySchool_eq]
  cases n with
  | sg => exact iff_of_true g (by simp)
  | du => exact iff_of_true g (by simp)
  | pl =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl | rfl <;> cases d <;>
      simp [one_ne_two b,Ne.symm (one_ne_two b)]

/-- Necessary and sufficient conditions for a specified policy on an
already generated spelling. The conditions refer only to what can be
observed on the surface, independently of the generation history. -/
theorem policy (d : Doubling) (i : Item) (b : String) (n : Count) (z : String)
    (h : z ∈ FordNumberJoin.run i b n) :
    z ∈ run d i b n ↔
      ((FordSchools.observe i z).1 = .apart → d = .sakalya) ∧
      ((FordSchools.observe i z).2 = true → d ≠ .sakalya) ∧
      (n = .pl → String.mk (FordContact.split z.data).2 = b ++ "ānnpaśyati" →
        d = .unrestricted ∨ d = .sakatayana) := by
  obtain ⟨a,⟨r,c⟩,f,t,g,rfl⟩ := (FordNumberJoin.paths ..).mp h
  rw [run,contacts,front_policy d r c f,back_policy d b n t g,
    FordNumberJoin.observed,FordNumberJoin.split,and_iff_right a,and_assoc]

def extra (i : Item) (b : String) :=
  join i (.apart,false) (b ++ "ānnpaśyati")

theorem extra_policies (d e : Doubling) (i : Item) (b : String) :
    extra i b ∈ combine d e i b .pl ↔
      b.data.head? = some 'a' ∧ d = .sakalya ∧ (e = .unrestricted ∨ e = .sakatayana) := by
  have g : b ++ "ānnpaśyati" ∈ FordNumberEdge.run b .pl := by
    rw [FordNumberEdge.run_eq]
    exact List.mem_cons.mpr (.inr List.mem_cons_self)
  rw [extra,contacts,fronts_iff,FordSchools.conditions,back_policy _ _ _ _ g]
  simp [FordSchools.Conditions,linked]

theorem extra_pooled (i : Item) (b : String) (a : b.data.head? = some 'a') :
    extra i b ∈ FordNumberJoin.run i b .pl :=
  (pooled ..).mpr ⟨.sakalya,.unrestricted,(extra_policies ..).mpr ⟨a,rfl,.inl rfl⟩⟩

theorem extra_excluded (d : Doubling) (i : Item) (b : String) :
    extra i b ∉ run d i b .pl := by
  intro k
  obtain ⟨_,rfl,h⟩ := (extra_policies ..).mp k
  contradiction

/-- The only need to mix policies is the combination of shortened i
with doubled n. Neither a second t nor the choice of singular nasal
creates such a need. -/
-- connects: Panini.Whole.FordSchools | Panini.Whole.FordNumberJoin | difference | Exactly one plural spelling needs different values at its two contacts.
theorem difference (i : Item) (b : String) (n : Count) (z : String) :
    (z ∈ FordNumberJoin.run i b n ∧ ¬∃ d, z ∈ run d i b n) ↔
    b.data.head? = some 'a' ∧ n = .pl ∧ z = extra i b := by
  constructor
  · rintro ⟨h,none⟩
    obtain ⟨a,⟨r,c⟩,f,t,g,rfl⟩ := (FordNumberJoin.paths ..).mp h
    cases r with
    | glide =>
      exfalso
      apply none
      refine ⟨.unrestricted,(contacts ..).mpr ⟨a,?_,g⟩⟩
      exact (front_policy _ _ _ f).mpr ⟨by simp,by simp⟩
    | apart =>
      have hc := ((FordContact.possibilities ..).mp ((FordContact.choices_iff ..).mp f)).2
      obtain rfl := hc.resolve_left (by decide)
      have blocked : t ∉ FordNumberEdge.bySchool .sakalya b n := by
        intro u
        apply none
        exact ⟨.sakalya,(contacts ..).mpr
          ⟨a,(front_policy _ _ _ f).mpr ⟨by simp,by simp⟩,u⟩⟩
      rw [back_policy _ _ _ _ g] at blocked
      simp only [reduceCtorEq,or_self,imp_false,Classical.not_not,not_imp] at blocked
      obtain ⟨rfl,rfl⟩ := blocked
      exact ⟨a,rfl,rfl⟩
  · rintro ⟨a,rfl,rfl⟩
    exact ⟨extra_pooled i b a,fun ⟨d,g⟩ => extra_excluded d i b g⟩

theorem nonplural (i : Item) (b : String) (n : Count) (hn : n ≠ .pl) (z : String) :
    z ∈ FordNumberJoin.run i b n ↔ ∃ d, z ∈ run d i b n := by
  constructor
  · intro h
    exact Classical.byContradiction fun no => hn ((difference ..).mp ⟨h,no⟩).2.1
  · rintro ⟨d,h⟩
    exact subset d d i b n h

/-- No reinterpretation of the pooled exception as a different possessor,
stem body or number can supply a single linked policy. -/
theorem no_reanalysis (i : Item) (b : String) (a : b.data.head? = some 'a')
    (d : Doubling) (j : Item) (c : String) (m : Count) :
    extra i b ∉ run d j c m := by
  intro h
  obtain ⟨rfl,rfl,rfl⟩ := FordNumberJoin.unique (extra_pooled i b a) (subset d d j c m h)
  exact extra_excluded d i b h

/-! ## Union over fixed policies, with each spelling listed once -/

def consistent (i : Item) (b : String) (n : Count) :=
  let all := FordNumberJoin.run i b n
  if n = .pl then all.erase (extra i b) else all

theorem consistent_iff (i : Item) (b : String) (n : Count) (z : String) :
    z ∈ consistent i b n ↔ ∃ d, z ∈ run d i b n := by
  by_cases p : n = .pl
  · subst n
    simp only [consistent,if_true,(FordNumberJoin.nodup i b .pl).mem_erase_iff]
    constructor
    · rintro ⟨ne,h⟩
      exact Classical.byContradiction fun no => ne ((difference ..).mp ⟨h,no⟩).2.2
    · rintro ⟨d,h⟩
      exact ⟨fun e => extra_excluded d i b (e ▸ h),subset d d i b .pl h⟩
  · simpa only [consistent,if_neg p] using nonplural i b n p z

theorem consistent_readings (i : Item) (b : String) (n : Count) (z : String) :
    z ∈ consistent i b n ↔ ∃ d, Reading d d i b n z := by
  rw [consistent_iff]
  exact exists_congr fun _ => run_iff ..

theorem count (i : Item) (b : String) (n : Count) (a : b.data.head? = some 'a') :
    (consistent i b n).Nodup ∧ (consistent i b n).length =
      match n with | .sg => 6 | .du => 3 | .pl => 5 := by
  have unique := FordNumberJoin.nodup i b n
  have size := FordNumberJoin.length i b n a
  cases n with
  | pl =>
    simp only [consistent,if_true,List.length_erase_of_mem (extra_pooled i b a),size]
    exact ⟨unique.erase _,rfl⟩
  | _ => exact ⟨unique,size⟩

theorem controls :
    run .sakalya .cow "avatār" .pl =
      ["gomatyavatārānpaśyati","gomatiavatārānpaśyati"] ∧
    run .teachers .cow "avatār" .pl =
      ["gomatyavatārānpaśyati","gomattyavatārānpaśyati"] ∧
    run .sakatayana .cow "avatār" .pl =
      ["gomatyavatārānpaśyati","gomatyavatārānnpaśyati",
       "gomattyavatārānpaśyati","gomattyavatārānnpaśyati"] ∧
    run .unrestricted .cow "avatār" .pl = run .sakatayana .cow "avatār" .pl ∧
    consistent .cow "avatār" .pl =
      ["gomatyavatārānpaśyati","gomatyavatārānnpaśyati",
       "gomattyavatārānpaśyati","gomattyavatārānnpaśyati","gomatiavatārānpaśyati"] ∧
    "gomatiavatārānnpaśyati" ∈ combine .sakalya .unrestricted .cow "avatār" .pl ∧
    "gomatiavatārānnpaśyati" ∉ consistent .cow "avatār" .pl ∧
    "gomatiavatāraupaśyati" ∈ consistent .cow "avatār" .du ∧
    "gomatiavatārampaśyati" ∈ consistent .cow "avatār" .sg ∧
    consistent .tree "rām" .pl = [] := by
  decide +kernel

end Panini.Whole.FordConsistent
