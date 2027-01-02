import Panini.Whole.DeclOrders
import Panini.Whole.DeclProfile
import Panini.Whole.DeclRosterExact

/-!
# Can the surface of an utterance expose the selected designation?

For each attainable set of proposals, use DeclProfile.witness with
one singular masculine mention, the adverb atra and a present verb
of seeing. Only the text is observed. An unexpressed participant is
allowed to control the verb. All utterances here are constructed
tests of formal rules and are not proposed as corpus examples.
-/

namespace Panini.Whole.DeclProbe
open Grammar Certified
open CaseAssignment (Role)
open DeclPriority (Profile Proper proposed)
open DeclProfile (target actor witness)
open DeclLine (Item)

def mention (r : Role) : Item := ⟨⟨target,1⟩,r,"rām",.masc⟩

def request (p : Profile) : DeclIntent.Request :=
  ⟨witness p,⟨actor p,1⟩,[⟨target,1⟩],fun _ => [.ordinary "rāma" .masc],
    VowelScene.plain .place,DeclIdentity.now,.free⟩

def spelling : Role → String
  | .agent => "rāmotrapaśyati"
  | .object => "rāmamatrapaśyati"
  | .instrument => "rāmeṇātrapaśyati"
  | .locus => "rāmetrapaśyati"
  | .source => "rāmādatrapaśyati"
  | .recipient => "rāmāyātrapaśyati"

theorem distinguish (r s : Role) (e : spelling r = spelling s) : r = s := by
  revert e
  cases r <;> cases s <;> decide

theorem one (p : Profile) (h : Proper p) (xs : List Item) :
    xs ∈ DeclIntent.candidates (request p) ↔
      ∃ r, proposed p r = true ∧ xs = [mention r] := by
  rw [DeclIntent.candidates_iff]
  cases xs with
  | nil => simp [request,DeclIntent.Licensed]
  | cons x xs =>
    cases xs with
    | cons => simp [request,DeclIntent.Licensed]
    | nil =>
      obtain ⟨f,r,b,g⟩ := x
      rw [show DeclIntent.Licensed (request p) true (request p).people [⟨f,r,b,g⟩] =
        (f = ⟨target,1⟩ ∧ Nouns.Entry.ordinary (b ++ "a") g ∈ [.ordinary "rāma" .masc] ∧
         DeclGround.Grants (witness p) (actor p) target r ∧ True) from rfl]
      rw [DeclProfile.grants p h]
      constructor
      · rintro ⟨rfl,m,t,_⟩
        obtain ⟨e,rfl⟩ := Nouns.Entry.ordinary.inj (List.mem_singleton.mp m)
        have k := congrArg String.data e
        change b.data ++ ['a'] = "rām".data ++ ['a'] at k
        obtain rfl := String.ext (List.append_cancel_right k)
        exact ⟨r,t,rfl⟩
      · rintro ⟨s,a,d⟩
        cases d
        exact ⟨rfl,List.mem_cons_self,a,trivial⟩

def produced (owner : Nat) (r : Role) :=
  DeclProgram.run [.ordinary "rāma" .masc] .free
    ⟨⟨7,⟨owner,1⟩⟩,mention r,[],VowelScene.plain .place,.see,DeclIdentity.now⟩ [0]

theorem table (p : Profile) (h : Proper p) (r : Role) (a : proposed p r = true) :
    produced (actor p) r = [spelling r] := by
  have eq := DeclGround.controller ((DeclProfile.grants p h r).mpr a)
  rw [eq_comm,DeclProfile.self] at eq
  rw [actor]
  split
  · rename_i k
    rw [eq.mp k]
    decide +kernel
  · rename_i k
    have g : r ≠ .agent := fun e => k (eq.mpr e)
    revert g
    cases r <;> decide +kernel

theorem outputs (p : Profile) (h : Proper p) (xs : List Item) (w : String) :
    (xs,w) ∈ DeclIntent.run (request p) [0] ↔
      ∃ r, proposed p r = true ∧ xs = [mention r] ∧ w = spelling r := by
  rw [DeclIntent.expand,one p h]
  constructor
  · rintro ⟨⟨r,a,rfl⟩,b⟩
    change w ∈ produced (actor p) r at b
    rw [table p h r a] at b
    exact ⟨r,a,rfl,List.mem_singleton.mp b⟩
  · rintro ⟨r,a,rfl,rfl⟩
    refine ⟨⟨r,a,rfl⟩,?_⟩
    change spelling r ∈ produced (actor p) r
    rw [table p h r a]
    exact List.mem_cons_self

open DeclOrders (Rank winner)

/-- A counterfactual order still chooses only among actual proposals. -/
theorem licensed {p : Profile} {r : Role} {x : Rank} (h : winner x p = some r) :
    proposed p r = true := by
  rw [winner] at h
  split at h
  · rename_i a
    cases h
    exact a
  · obtain ⟨g,t,rfl⟩ := Option.map_eq_some'.mp h
    have ok := List.find?_some t
    cases g <;> simp_all [DeclOrders.role,DeclOrders.active,proposed]

def keep (x : Rank) (p : Profile) (xs : List Item) :=
  (xs.map Item.role) == (winner x (DeclProfile.profile
    (request p).facts (request p).actor.id target)).toList

def speak (x : Rank) (p : Profile) :=
  (((DeclIntent.run (request p) [0]).filter fun y => keep x p y.1).map Prod.snd)

theorem result (x : Rank) (p : Profile) (h : Proper p) (w : String) :
    w ∈ speak x p ↔ (winner x p).map spelling = some w := by
  have eq : DeclProfile.profile (request p).facts (request p).actor.id target = p :=
    DeclProfile.realizes p h
  simp only [speak,List.mem_map,List.mem_filter,Prod.exists,outputs p h,keep,eq,beq_iff_eq]
  constructor
  · rintro ⟨_,_,⟨⟨r,_,rfl,rfl⟩,g⟩,rfl⟩
    change [r] = (winner x p).toList at g
    cases k : winner x p <;> simp_all
  · intro e
    obtain ⟨r,t,rfl⟩ := Option.map_eq_some'.mp e
    exact ⟨_,_,⟨⟨r,licensed t,rfl,rfl⟩,by rw [t]; rfl⟩,rfl⟩

def heard (x : Rank) (p : Profile) := (speak x p).head?

-- connects: Panini.Whole.DeclProfile | Panini.Whole.DeclIntent | spoken | The fixed one-mention inputs convert a comparison of grants into an observation of actual text.
theorem spoken (x : Rank) (p : Profile) (h : Proper p) :
    heard x p = (winner x p).map spelling := by
  unfold heard
  have m := result x p h
  cases e : speak x p with
  | nil =>
    cases k : (winner x p).map spelling with
    | none => rfl
    | some w =>
      have k' := (m w).mpr k
      rw [e] at k'
      contradiction
  | cons w ws => exact ((m w).mp (by rw [e]; exact List.mem_cons_self)).symm

theorem reflect {x y : Option Role} (h : x.map spelling = y.map spelling) : x = y := by
  cases x <;> cases y <;> simp_all
  exact distinguish _ _ h

def suite (x : Rank) := DeclOrders.five.map (heard x)

theorem observation (x y : Rank) (p : Profile) (h : Proper p) :
    heard x p = heard y p ↔ winner x p = winner y p := by
  rw [spoken _ _ h,spoken _ _ h]
  exact ⟨reflect,congrArg (Option.map spelling)⟩

theorem classify (x y : Rank) :
    suite x = suite y ↔ ∀ p, Proper p → winner x p = winner y p := by
  rw [suite,suite,List.map_inj_left,← DeclOrders.complete]
  exact ⟨fun k p h => (observation x y p (DeclOrders.proper h)).mp (k p h),
    fun k p h => (observation x y p (DeclOrders.proper h)).mpr (k p h)⟩

def answers := DeclOrders.signatures.map (List.map (Option.map spelling))

theorem encode (x : Rank) :
    (DeclOrders.signature x).map (Option.map spelling) = suite x := by
  rw [DeclOrders.signature,List.map_map,suite]
  exact List.map_congr_left (fun p h => (spoken x p (DeclOrders.proper h)).symm)

private theorem decode (x y : DeclOrders.Answers)
    (h : x.map (Option.map spelling) = y.map (Option.map spelling)) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      obtain ⟨u,v⟩ := List.cons.inj h
      rw [reflect u,ih y v]

theorem eighteen :
    answers.Nodup ∧ answers.length = 18 ∧ ∀ s, s ∈ answers ↔ ∃ x, suite x = s := by
  obtain ⟨d,l⟩ := DeclOrders.eighteen
  refine ⟨List.pairwise_map.mpr ?_,by rw [answers,List.length_map,l],?_⟩
  · exact d.imp (fun ne eq => ne (decode _ _ eq))
  · intro s
    simp only [answers,List.mem_map,DeclOrders.signatures_iff]
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,(encode x).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,⟨x,rfl⟩,encode x⟩

end Panini.Whole.DeclProbe
