import Panini.Whole.DeclProbe
import Panini.Whole.DeclRosterFilter

/-!
# Resolving designations while reading or generating a clause

The event is held fixed while all proposals are collected. A single
name must then prevail at each overt slot. The independent comparison
specification uses BeatsAll. We do not recompute a location proposal
from the eventual winning objects. The unrestricted analysis in
DeclRosterExact remains available separately.
-/

namespace Panini.Whole.DeclResolve
open Grammar Certified Batch
open CaseAssignment (Role)
open DeclLine (Item)
open DeclRoster (Context Route items)
open DeclRosterExact (ids ask Valid)
open DeclOrders (Rank catalog)
open DeclPriority (Profile Proper)
open DeclProfile (profile proper)

def policy (x : Rank) (f : DeclGround.Facts) (a i : Nat) (k : Role) : Bool :=
  DeclOrders.winner x (profile f a i) == some k

def standard (r : Context) (a i : Nat) (k : Role) : Bool :=
  DeclPriority.winner (profile r.facts a i) == some k

theorem standard_eq (r : Context) : standard r = policy catalog r.facts := by
  funext a i k
  rw [standard,policy,DeclOrders.catalog_eq,DeclPriority.resolve_iff _ (proper ..)]

def Selected (r : Context) (a : Nat) (xs : List Item) :=
  ∀ x ∈ xs, DeclPriority.BeatsAll (profile r.facts a x.focus.id) x.role

def Resolved (r : Context) (a : Nat) (xs : List Item) (w : String) :=
  Valid r a xs w ∧ Selected r a xs

def get (r : Context) (w : String) (i : Nat) :=
  (DeclRosterFilter.get (standard r) r w i).map fun z => (z.1, items r z.2)

theorem selects (r : Context) (a : Nat) (xs : List Item) :
    (xs.all fun x => standard r a x.focus.id x.role) = true ↔ Selected r a xs := by
  simp only [List.all_eq_true,standard,beq_iff_eq,DeclPriority.winner_iff (proper ..),
    DeclPriority.comparisons (proper ..),Selected]

theorem retained (r : Context) (a : Nat) (ys : Route) :
    DeclRosterFilter.test (standard r) (a,ys) = true ↔ Selected r a (items r ys) := by
  rw [← selects,items,List.all_map]
  rfl

-- connects: Panini.Whole.DeclPriority | Panini.Whole.DeclRosterExact | exact | Each name must prevail over its competitors at its own slot in a full analysis with unknown actor and mention order.
theorem exact (r : Context) (w : String) (a : Nat) (xs : List Item) :
    (∃ i, get r w i = some (a,xs)) ↔ Resolved r a xs w := by
  constructor
  · rintro ⟨i,k⟩
    obtain ⟨⟨b,ys⟩,m,e⟩ := Option.map_eq_some'.mp k
    change (b,items r ys) = (a,xs) at e
    cases e
    obtain ⟨h,t⟩ := (DeclRosterFilter.reaches ..).mp ⟨i,m⟩
    exact ⟨DeclRosterExact.sound h,(retained ..).mp t⟩
  · rintro ⟨v,h⟩
    obtain ⟨i,ys,b,rfl⟩ := (DeclRosterExact.exact ..).mp v
    rw [DeclRosterRank.at_index] at b
    obtain ⟨j,u⟩ := (DeclRosterFilter.reaches (standard r) r w (a,ys)).mpr
      ⟨List.mem_of_getElem? b,(retained ..).mpr h⟩
    exact ⟨j,Option.map_eq_some'.mpr ⟨_,u,rfl⟩⟩

def run (x : Rank) (q : DeclIntent.Request) (order : List Nat) :=
  (DeclIntent.run q order).filter fun z =>
    z.1.all fun t => policy x q.facts q.actor.id t.focus.id t.role

def prints (x : Rank) (q : DeclIntent.Request) (order : List Nat) :=
  (run x q order).map Prod.snd

theorem generate (r : Context) (w : String) (a : Nat) (xs : List Item) (order : List Nat) :
    (xs,w) ∈ run catalog (ask r a (ids xs)) order ↔
      order.Perm (List.range xs.length) ∧ ∃ i, get r w i = some (a,xs) := by
  rw [run,List.mem_filter,DeclIntent.complete,exact]
  change (DeclIntent.Schedule _ _ ∧ Valid r a xs w) ∧
    (xs.all fun t => policy catalog r.facts a t.focus.id t.role) = true ↔ _
  rw [← standard_eq,selects,and_assoc]
  simp only [DeclIntent.Schedule,ask,ids,List.length_map,Resolved,Valid]

/-- Compare text alone. No annotations, analyses or counts are observed. -/
def SameText (x y : Rank) :=
  ∀ q order w, w ∈ prints x q order ↔ w ∈ prints y q order

theorem fixed {x y : Rank} (h : DeclProbe.suite x = DeclProbe.suite y) :
    policy x = policy y := by
  funext f a i k
  rw [policy,policy,(DeclProbe.classify ..).mp h _ (proper ..)]

theorem observe (x : Rank) (p : Profile) (h : Proper p) (w : String) :
    w ∈ prints x (DeclProbe.request p) [0] ↔
      (DeclOrders.winner x p).map DeclProbe.spelling = some w := by
  have e : profile (DeclProbe.request p).facts (DeclProbe.request p).actor.id
      DeclProfile.target = p := DeclProfile.realizes p h
  simp only [prints,run,List.mem_map,List.mem_filter,Prod.exists,DeclProbe.outputs p h]
  constructor
  · rintro ⟨_,_,⟨⟨r,_,rfl,rfl⟩,k⟩,rfl⟩
    simp only [List.all_cons,List.all_nil,Bool.and_true,policy,DeclProbe.mention,e,
      beq_iff_eq] at k
    rw [k]
    rfl
  · intro t
    obtain ⟨r,k,rfl⟩ := Option.map_eq_some'.mp t
    refine ⟨_,_,⟨⟨r,DeclProbe.licensed k,rfl,rfl⟩,?_⟩,rfl⟩
    simp only [List.all_cons,List.all_nil,Bool.and_true,policy,DeclProbe.mention,e,
      beq_iff_eq,k]

private theorem ext {a b : Option String} (h : ∀ w, a = some w ↔ b = some w) : a = b := by
  cases a with
  | some w => exact ((h w).mp rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some w => exact (h w).mpr rfl

/-- The two directions quantify over arbitrary lengths, lexical choices,
schedules, event evidence and plans admitted by DeclIntent. -/
-- connects: Panini.Whole.DeclProbe | Panini.Whole.DeclOrders | universal | Equality of five observations characterizes agreement of the text languages of all requests.
theorem universal (x y : Rank) : DeclProbe.suite x = DeclProbe.suite y ↔ SameText x y := by
  constructor
  · intro h q order w
    simp only [prints,run,fixed h]
  · intro h
    apply (DeclProbe.classify ..).mpr
    intro p hp
    apply DeclProbe.reflect
    apply ext
    intro w
    rw [← observe x p hp,← observe y p hp]
    exact h _ _ w

theorem classify (x y : Rank) :
    SameText x y ↔ x = y ∨
      (DeclOrders.neighbors x.val = true ∧ x.val.map DeclOrders.exchange = y.val) := by
  rw [← universal,DeclProbe.classify,DeclOrders.classification]

theorem minimal (ps : List Profile) (ok : ∀ p ∈ ps, Proper p) :
    (∀ x y, ps.map (DeclProbe.heard x) = ps.map (DeclProbe.heard y) → SameText x y) ↔
      DeclOrders.five ⊆ ps := by
  rw [← DeclOrders.minimal ps ok]
  constructor
  · intro h x y m
    apply (DeclProbe.classify x y).mp
    apply (universal x y).mpr
    exact h x y (List.map_inj_left.mpr fun p k =>
      (DeclProbe.observation x y p (ok p k)).mpr (m p k))
  · intro h x y m
    apply (universal x y).mp
    apply (DeclProbe.classify x y).mpr
    exact h x y fun p k => (DeclProbe.observation x y p (ok p k)).mp
      (List.map_inj_left.mp m p k)

theorem reading {x y : Rank} (h : SameText x y) (r : Context) (w : String) :
    DeclRosterFilter.count (policy x r.facts) r w =
      DeclRosterFilter.count (policy y r.facts) r w ∧
    DeclRosterFilter.get (policy x r.facts) r w =
      DeclRosterFilter.get (policy y r.facts) r w := by
  rw [fixed ((universal ..).mpr h)]
  exact ⟨rfl,rfl⟩

end Panini.Whole.DeclResolve
