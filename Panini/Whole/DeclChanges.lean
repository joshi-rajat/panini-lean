import Panini.Whole.DeclSettle

/-!
# Bounding all effective role changes

Start without labels. At any step, choose any participant whose
provisional role disagrees with the current rule decision. There
is no requirement that a particular visit happen first, or that the
process be divided into rounds. For orders giving each object
priority over location, the object set grows monotonically. A label
already written can be revised only once, when location becomes
available. This gives a bound on changes, excluding idle visits.
-/

namespace Panini.Whole.DeclChanges
open Certified.CaseAssignment (Role)
open DeclOrders (Rank)
open DeclGround (Facts)
open DeclFeedback (State site advance)
open DeclCycle (safe finalRole)
open DeclSettle (Labels answer objects visit)

def Below (s t : State) := ∀ i, s i = true → t i = true

theorem mono {u v : State} (h : Below u v) (f : Facts) (a i : Nat) :
    site f a u i = true → site f a v i = true := by
  rw [DeclFeedback.site_iff,DeclFeedback.site_iff]
  rintro ⟨p,q,d,b,m,k⟩
  exact ⟨p,q,d,b,m.imp_right (fun t => ⟨t.1,h b t.2⟩),k⟩

variable (x : Rank) (f : Facts) (a : Nat)

def basis := advance x f a (fun _ => false)

def Good (m : Labels) :=
  Below (objects m) (basis x f a) ∧
    ∀ i, m i ≠ none → ∃ s, Below s (objects m) ∧ m i = finalRole x f a s i

def blank : Labels := fun _ => none

theorem start : Good x f a blank :=
  ⟨fun _ k => by contradiction,fun _ e => False.elim (e rfl)⟩

theorem keeps (h : safe x = true) (m : Labels) (g : Good x f a m) (j : Nat) :
    Good x f a (visit x f a m j) := by
  have eq : objects (visit x f a m j) j = basis x f a j := by
    rw [objects,visit,if_pos rfl]
    exact congrFun (DeclCycle.constant x h f a (objects m) (fun _ => false)) j
  have same (i : Nat) (n : i ≠ j) :
      objects (visit x f a m j) i = objects m i := by
    simp only [objects,visit,if_neg n]
  have grows : Below (objects m) (objects (visit x f a m j)) := by
    intro i b
    by_cases d : i = j
    · subst i
      rw [eq]
      exact g.1 j b
    · rwa [same i d]
  constructor
  · intro i b
    by_cases d : i = j
    · subst i
      exact eq.symm.trans b
    · exact g.1 i ((same i d).symm.trans b)
  · intro i k
    by_cases d : i = j
    · exact ⟨_,grows,if_pos d⟩
    · rw [visit,if_neg d] at k ⊢
      obtain ⟨s,b,t⟩ := g.2 i k
      exact ⟨s,fun z r => grows z (b z r),t⟩

theorem agree (u v : State) (j : Nat) (e : site f a u j = site f a v j) :
    finalRole x f a u j = finalRole x f a v j := by
  simp only [finalRole,DeclFeedback.proposals,e]

def Enabled (m : Labels) (j : Nat) :=
  j ∈ f.participants ∧ m j ≠ finalRole x f a (objects m) j

private theorem hasRole : ∀ y ∈ DeclOrders.ranks, ∀ p ∈ DeclPriority.profiles,
    p.locus = true → DeclOrders.winner y p ≠ none := by
  decide +kernel

theorem revision (m : Labels) (g : Good x f a m) (j : Nat) (e : Enabled x f a m j)
    (k : m j ≠ none) :
    finalRole x f a (objects m) j = answer x f a j ∧ answer x f a j ≠ none := by
  obtain ⟨s,b,l⟩ := g.2 j k
  have ne : site f a s j ≠ site f a (objects m) j :=
    fun eq => e.2 (l.trans (agree x f a _ _ _ eq))
  have on : site f a (objects m) j = true := by
    cases t : site f a s j with
    | false => cases r : site f a (objects m) j <;> simp_all
    | true => exact mono b _ _ _ t
  have z := mono g.1 _ _ _ on
  refine ⟨agree x f a _ _ j (on.trans z.symm),?_⟩
  exact hasRole x (DeclOrders.all_ranks x) _
    ((DeclPriority.mem _).mpr (DeclFeedback.proper f a (basis x f a) j)) z

def credit (m : Labels) (i : Nat) : Nat :=
  if m i = none then 2 else if m i = answer x f a i then 0 else 1

theorem drops (m : Labels) (g : Good x f a m) (j : Nat) (e : Enabled x f a m j) :
    credit x f a (visit x f a m j) j < credit x f a m j := by
  by_cases k : m j = none
  · have n : finalRole x f a (objects m) j ≠ none := fun t => e.2 (k.trans t.symm)
    simp [credit,visit,k,n]
    split <;> decide
  · obtain ⟨l,n⟩ := revision x f a m g j e k
    have r : m j ≠ answer x f a j := fun t => e.2 (t.trans l.symm)
    simp [credit,visit,l,k,n,r]

def potential (m : Labels) := (f.participants.map (credit x f a m)).sum

private theorem smaller (p q : Nat → Nat) (j : Nat) (k : p j < q j)
    (same : ∀ i, i ≠ j → p i = q i) (xs : List Nat) (b : j ∈ xs) :
    (xs.map p).sum < (xs.map q).sum := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons]
    by_cases t : j ∈ xs
    · have d := ih t
      by_cases e : i = j
      · subst i
        omega
      · rw [same i e]
        omega
    · have eq := (List.mem_cons.mp b).resolve_right t
      have r := List.map_congr_left (l := xs) (f := p) (g := q)
        (fun z m => same z (fun n => t (n ▸ m)))
      rw [r,← eq]
      omega

theorem decrease (m : Labels) (g : Good x f a m) (j : Nat) (e : Enabled x f a m j) :
    potential x f a (visit x f a m j) < potential x f a m := by
  apply smaller _ _ j (drops x f a m g j e) _ _ e.1
  intro i k
  simp [credit,visit,k]

def Changes : Labels → List Nat → Prop
  | _,[] => True
  | m,j :: js => Enabled x f a m j ∧ Changes (visit x f a m j) js

theorem budget (h : safe x = true) (m : Labels) (g : Good x f a m) (js : List Nat)
    (k : Changes x f a m js) :
    js.length + potential x f a (DeclSettle.pass x f a m js) ≤ potential x f a m := by
  induction js generalizing m with
  | nil => simp [DeclSettle.pass]
  | cons j js ih =>
    obtain ⟨e,t⟩ := k
    have b := ih _ (keeps x f a h m g j) t
    have d := decrease x f a m g j e
    change js.length + 1 + potential x f a (DeclSettle.pass x f a (visit x f a m j) js) ≤ _
    omega

theorem initial : potential x f a blank = 2 * f.participants.length := by
  unfold potential
  generalize f.participants = ps
  induction ps with
  | nil => rfl
  | cons i ps ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,ih,
      show credit x f a blank i = 2 from rfl]
    omega

-- connects: Panini.Whole.DeclSettle | Panini.Whole.DeclFeedback | bounded | In any update order from empty labels the event can change at most twice per roster entry.
theorem bounded (h : safe x = true) (js : List Nat) (k : Changes x f a blank js) :
    js.length ≤ 2 * f.participants.length := by
  have d := budget x f a h blank (start ..) js k
  rw [initial] at d
  omega

def Normal (m : Labels) := ∀ j, ¬ Enabled x f a m j

theorem unique (h : safe x = true) (m : Labels) (n : Normal x f a m) :
    ∀ i ∈ f.participants, m i = answer x f a i := by
  have e (i : Nat) (b : i ∈ f.participants) : m i = finalRole x f a (objects m) i := by
    apply Decidable.byContradiction
    exact fun k => n i ⟨b,k⟩
  have r : DeclSettle.Ready x f a m := by
    intro i b
    rw [objects,e i b]
    exact congrFun (DeclCycle.constant x h f a (objects m) (fun _ => false)) i
  exact fun i b => (e i b).trans (congrFun (DeclSettle.next x f a m r) i)

def choose (m : Labels) :=
  f.participants.find? fun j => m j != finalRole x f a (objects m) j

theorem done (m : Labels) : choose x f a m = none ↔ Normal x f a m := by
  simp only [choose,List.find?_eq_none,bne_iff_ne,Normal,Enabled,not_and]

theorem enabled {m : Labels} {j : Nat} (k : choose x f a m = some j) : Enabled x f a m j :=
  ⟨List.mem_of_find?_eq_some k, by
    have r := List.find?_some k
    exact bne_iff_ne.mp r⟩

/-- Record only the identities whose labels were actually changed. -/
def trace : Nat → Labels → List Nat
  | 0,_ => []
  | n+1,m => match choose x f a m with
    | none => []
    | some i => i :: trace n (visit x f a m i)

theorem checked (h : safe x = true) (m : Labels) (g : Good x f a m)
    (n : Nat) (b : potential x f a m ≤ n) :
    Changes x f a m (trace x f a n m) ∧
    Normal x f a (DeclSettle.pass x f a m (trace x f a n m)) := by
  induction n generalizing m with
  | zero =>
    refine ⟨trivial,?_⟩
    change Normal x f a m
    intro j k
    have d := decrease x f a m g j k
    omega
  | succ n ih =>
    rw [trace]
    cases e : choose x f a m with
    | none => exact ⟨trivial,(done ..).mp e⟩
    | some j =>
      have k := enabled x f a e
      have d := decrease x f a m g j k
      obtain ⟨t,u⟩ := ih _ (keeps x f a h m g j) (by omega)
      exact ⟨⟨k,t⟩,u⟩

def schedule := trace x f a (2 * f.participants.length) blank

theorem exists_schedule (h : safe x = true) :
    Changes x f a blank (schedule x f a) ∧
    Normal x f a (DeclSettle.pass x f a blank (schedule x f a)) :=
  checked x f a h _ (start ..) _ (Nat.le_of_eq (initial ..))

/-- End-to-end result for every maximal sequence of effective updates.
The text reader never needs to know which update was chosen first. -/
-- connects: Panini.Whole.DeclSettle | Panini.Whole.DeclResolve | exact | Arbitrarily ordered changes terminate and recover the parser's selected assignments without scheduled passes.
theorem exact (q : DeclRoster.Context) (w : String) (xs : List DeclLine.Item)
    (js : List Nat) (c : Changes DeclOrders.catalog q.facts a blank js)
    (n : Normal DeclOrders.catalog q.facts a (DeclSettle.pass DeclOrders.catalog q.facts a blank js)) :
    js.length ≤ 2 * q.facts.participants.length ∧
    ((∃ i, DeclResolve.get q w i = some (a,xs)) ↔
      DeclRosterExact.Valid q a xs w ∧ ∀ z ∈ xs,
        DeclSettle.pass DeclOrders.catalog q.facts a blank js z.focus.id = some z.role) := by
  refine ⟨bounded _ _ _ (by decide) _ c,?_⟩
  rw [DeclResolve.exact,DeclResolve.Resolved]
  apply and_congr_right
  intro k
  have e := (DeclIntent.names ..).mpr k.1
  apply forall_congr'
  intro z
  apply forall_congr'
  intro b
  have p := DeclGround.participant ((DeclGround.exact ..).mp (DeclName.offered e b))
  rw [unique _ _ _ (by decide) _ n _ p,answer,DeclFeedback.retained,
    finalRole,DeclFeedback.original,DeclOrders.catalog_eq,
    ← DeclPriority.comparisons (DeclProfile.proper ..),
    DeclPriority.single_iff (DeclProfile.proper ..)]

end Panini.Whole.DeclChanges
