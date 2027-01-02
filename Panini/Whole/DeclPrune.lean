import Panini.Whole.DeclResolve

/-!
# Resolve before combining names, roles and contacts

Select a single winning role before building sequences of mentions.
The comparison with the late test concerns membership, so neither
output order nor multiplicities are needed. The priority filter applies
to unmodified event facts in both directions.
-/

namespace Panini.Whole.DeclPrune
open Grammar Certified
open DeclOrders (Rank)
open DeclResolve (policy)
open DeclIntent (Request)
open DeclLine (Item)
open Personal (Party)

def options (x : Rank) (q : Request) :=
  DeclName.enumerate q.names (policy x q.facts q.actor.id) true q.people

def run (x : Rank) (q : Request) (order : List Nat) :=
  (options x q).flatMap fun xs => match xs with
    | [] => []
    | z :: zs =>
      (DeclProgram.run q.book q.plan (DeclIntent.input q z zs) order).map (xs,·)

def texts (x : Rank) (q : Request) (order : List Nat) :=
  (run x q order).map Prod.snd

theorem licensed (x : Rank) (q : Request) (first : Bool) (ps : List Party) (xs : List Item) :
    DeclName.Permits q.names (policy x q.facts q.actor.id) first ps xs ↔
      DeclIntent.Licensed q first ps xs ∧
        (xs.all fun t => policy x q.facts q.actor.id t.focus.id t.role) = true := by
  induction ps generalizing first xs with
  | nil => cases xs <;> simp [DeclName.Permits,DeclIntent.Licensed]
  | cons a ps ih =>
    cases xs with
    | nil => simp [DeclName.Permits,DeclIntent.Licensed]
    | cons z zs =>
      rw [DeclName.Permits,DeclIntent.Licensed,ih,List.all_cons,Bool.and_eq_true]
      constructor
      · rintro ⟨rfl,m,k,h,t⟩
        have g := (DeclProfile.proposed ..).mp (DeclProbe.licensed (beq_iff_eq.mp k))
        exact ⟨⟨rfl,m,g,h⟩,k,t⟩
      · rintro ⟨⟨rfl,m,_,h⟩,k,t⟩
        exact ⟨rfl,m,k,h,t⟩

theorem same (x : Rank) (q : Request) (order : List Nat) (xs : List Item) (w : String) :
    (xs,w) ∈ run x q order ↔ (xs,w) ∈ DeclResolve.run x q order := by
  rw [DeclResolve.run,List.mem_filter,DeclIntent.expand,DeclIntent.candidates_iff,
    run,List.mem_flatMap]
  constructor
  · rintro ⟨_|⟨z,zs⟩,k,g⟩
    · contradiction
    obtain ⟨u,m,e⟩ := List.mem_map.mp g
    cases e
    obtain ⟨l,t⟩ := (licensed ..).mp ((DeclName.exact ..).mp k)
    exact ⟨⟨l,m⟩,t⟩
  · rintro ⟨⟨l,g⟩,t⟩
    cases xs with
    | nil => contradiction
    | cons z zs =>
      exact ⟨_,(DeclName.exact ..).mpr ((licensed ..).mpr ⟨l,t⟩),
        List.mem_map.mpr ⟨w,g,rfl⟩⟩

theorem words (x : Rank) (q : Request) (order : List Nat) (w : String) :
    w ∈ texts x q order ↔ w ∈ DeclResolve.prints x q order := by
  simp only [texts,DeclResolve.prints,List.mem_map,Prod.exists,same]

-- connects: Panini.Whole.DeclName | Panini.Whole.DeclResolve | generate | The early test permits all licensed name choices while preserving the ranked reader's analyses.
theorem generate (r : DeclRoster.Context) (w : String) (a : Nat) (xs : List Item)
    (order : List Nat) :
    (xs,w) ∈ run DeclOrders.catalog (DeclRosterExact.ask r a (DeclRosterExact.ids xs)) order ↔
      order.Perm (List.range xs.length) ∧ ∃ i, DeclResolve.get r w i = some (a,xs) := by
  rw [same,DeclResolve.generate]

theorem schedule (x : Rank) (q : Request) (order : List Nat) (w : String) :
    w ∈ texts x q order ↔ DeclIntent.Schedule q order ∧
      w ∈ texts x q (List.range q.people.length) := by
  have s : DeclIntent.Schedule q (List.range q.people.length) := List.Perm.refl _
  simp only [texts,List.mem_map,Prod.exists,same,DeclResolve.run,List.mem_filter,
    DeclIntent.complete,s,true_and]
  constructor
  · rintro ⟨xs,u,⟨⟨h,a⟩,g⟩,k⟩
    exact ⟨h,xs,u,⟨a,g⟩,k⟩
  · rintro ⟨h,xs,u,⟨a,g⟩,k⟩
    exact ⟨xs,u,⟨⟨h,a⟩,g⟩,k⟩

end Panini.Whole.DeclPrune
