import Panini.Whole.DeclPrune
import Panini.Whole.Capacity

/-!
# Testing an order with whole responses

A request supplies the ordered participants and their lexical options.
Here the observer can see all output strings for the request. No roles
or derivations are shown. We count nominal occurrences across a fixed
collection of requests. The construction uses a synthetic event.
-/

namespace Panini.Whole.DeclOne
open Grammar Certified
open DeclOrders (Rank five winner)
open DeclIntent (Request)
open DeclResolve (SameText)
open DeclPriority (Profile Proper)

def facts : DeclGround.Facts where
  event := 7
  action := .see
  participants := [0,1,2,3,4,5]
  controls := [(0,1),(0,2),(0,3),(0,4),(0,5)]
  locations := [(0,1),(0,4),(0,5)]
  goals := fun a i => if a == 0 && (i == 2 || i == 4) then 1 else 0
  efficacy := fun i => if i ∈ [1,2,3] then 1 else 0
  effects := [(3,42),(5,42)]
  references := fun e => if e == .see then [⟨[6,7],id,[(6,41),(7,42)]⟩] else []

def request : Request :=
  ⟨facts,⟨0,1⟩,[⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩],
    fun i => [.ordinary (if i == 1 then "rāma" else "avatāra") .masc],
    VowelScene.plain .place,DeclIdentity.now,.free⟩

def slots (q : Request) :=
  q.people.map fun t => DeclProfile.profile q.facts q.actor.id t.id

theorem joint : slots request = five := by decide +kernel

def response (x : Rank) := DeclPrune.texts x request [0,1,2,3,4]

theorem rows : ∀ x ∈ DeclOrders.ranks,
    (DeclIntent.candidates request).length = 32 ∧
    (DeclPrune.options x request).length = 1 ∧
    (response x).length = 1 := by
  decide +kernel

theorem compare : ∀ x ∈ DeclOrders.ranks, ∀ y ∈ DeclOrders.ranks,
    (response x = response y ↔ DeclOrders.signature x = DeclOrders.signature y) := by
  decide +kernel

theorem one (x : Rank) : ∃ w, response x = [w] :=
  List.length_eq_one_iff.mp (rows x (DeclOrders.all_ranks x)).2.2

theorem sufficient (x y : Rank) : response x = response y ↔ SameText x y := by
  rw [compare x (DeclOrders.all_ranks x) y (DeclOrders.all_ranks y),DeclOrders.same,
    ← DeclResolve.universal,DeclProbe.classify]

-- connects: Panini.Whole.DeclPrune | Panini.Whole.DeclResolve | every_order | Every full contact order gives the same single string in the five-mention test.
theorem every_order (x : Rank) (order : List Nat) (w : String) :
    w ∈ DeclResolve.prints x request order ↔
      order.Perm [0,1,2,3,4] ∧ w ∈ response x := by
  rw [← DeclPrune.words, DeclPrune.schedule]
  rfl

/-- Even if an arbitrary request supplies multiple aliases for each
participant, its responses can depend only on the profiles present. -/
private theorem aligned (q : Request) (x y : Rank) (first : Bool)
    (ps : List Personal.Party)
    (h : ∀ a ∈ ps, winner x (DeclProfile.profile q.facts q.actor.id a.id) =
      winner y (DeclProfile.profile q.facts q.actor.id a.id)) :
    DeclName.enumerate q.names (DeclResolve.policy x q.facts q.actor.id) first ps =
      DeclName.enumerate q.names (DeclResolve.policy y q.facts q.actor.id) first ps := by
  induction ps generalizing first with
  | nil => rfl
  | cons a ps ih =>
    have e : DeclResolve.policy x q.facts q.actor.id a.id =
        DeclResolve.policy y q.facts q.actor.id a.id := by
      funext r
      rw [DeclResolve.policy,DeclResolve.policy,h a List.mem_cons_self]
    simp only [DeclName.enumerate,DeclName.choices,e,
      ih false (fun z m => h z (List.mem_cons_of_mem _ m))]

theorem local_eq (q : Request) (x y : Rank)
    (h : ∀ p ∈ slots q, winner x p = winner y p) (order : List Nat) (w : String) :
    w ∈ DeclResolve.prints x q order ↔ w ∈ DeclResolve.prints y q order := by
  have e : DeclPrune.options x q = DeclPrune.options y q := by
    apply aligned
    exact fun a m => h _ (List.mem_map.mpr ⟨a,m,rfl⟩)
  rw [← DeclPrune.words,← DeclPrune.words]
  simp only [DeclPrune.texts,DeclPrune.run,e]

def Identifies (qs : List Request) :=
  ∀ x y, (∀ q ∈ qs, ∀ order w, w ∈ DeclResolve.prints x q order ↔
    w ∈ DeclResolve.prints y q order) → SameText x y

theorem upper : Identifies [request] ∧ request.people.length = 5 := by
  refine ⟨?_,rfl⟩
  intro x y h
  apply (sufficient x y).mp
  obtain ⟨w,ex⟩ := one x
  obtain ⟨u,ey⟩ := one y
  have k := h request List.mem_cons_self [0,1,2,3,4] w
  rw [every_order,every_order,ex,ey] at k
  have eq := List.mem_singleton.mp (k.mp ⟨.refl _,List.mem_cons_self⟩).2
  rw [ex,ey,eq]

theorem essential (qs : List Request) (h : Identifies qs) : five ⊆ qs.flatMap slots := by
  have proper : ∀ p ∈ qs.flatMap slots, Proper p := by
    intro p m
    obtain ⟨q,_,u⟩ := List.mem_flatMap.mp m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp u
    exact DeclProfile.proper ..
  apply (DeclOrders.minimal _ proper).mp
  intro x y e
  apply (DeclProbe.classify x y).mp
  apply (DeclResolve.universal x y).mpr
  apply h
  intro q m
  exact local_eq q x y (fun p k => e p (List.mem_flatMap.mpr ⟨q,m,k⟩))

theorem lower (qs : List Request) (h : Identifies qs) :
    5 ≤ (qs.map fun q => q.people.length).sum := by
  have n := Capacity.bound_by_cover (show five.Nodup by decide) _ (essential qs h)
  rw [List.length_flatMap] at n
  simpa only [slots,List.length_map,show five.length = 5 from rfl] using n

end Panini.Whole.DeclOne
