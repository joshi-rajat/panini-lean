import Panini.Whole.DeclReferents

/-!
# Visibility of the river exception across three clauses

Compare the two readings of 3.3.120 already used by FordScene. An
earlier licensed patient is named again in the final clause. A change
of policy can also be detected through a later, different mention.
The role restrictions, time and event graph are identical on both runs.
Only the lexical policy changes.
-/

namespace Panini.Whole.DeclRiver
open Grammar Certified
open DeclRoster (Context)
open DeclLine (Item)
open DeclInfer (Input fill read)
open DeclLexicon (nouns)
open DeclOrigins (noun)
open DeclStory (Reading licensed same)
open DeclFactor (Result)
open DeclSupply (supply)

variable (q : Input)

def test (xs : List Item) := (nouns true xs).all (supply false q.names).contains

theorem test_iff (xs : List Item) :
    test q xs = true ↔ nouns true xs ⊆ supply false q.names := by
  simp only [test,List.all_eq_true,List.contains_iff_mem,List.subset_def]

theorem relax (p : Personal.Party) (xs : List Item) (h : test q xs = true) :
    licensed (fill q p) true xs = true := by
  rw [DeclStory.pool,← DeclSupply.covered]
  exact List.Subset.trans ((test_iff q xs).mp h) (DeclSupply.extends_pool q.names)

/-- When the shared head noun is licensed in the strict pool, switching
the reading does not alter the earlier report list, including order. -/
theorem retained (y : Item) (ys : List Item)
    (h : test q (y :: ys) = true) (m : same (fill q y.focus) (y :: ys) = true) :
    TripFord.read (fill q y.focus) false = TripFord.read (fill q y.focus) true := by
  let g := fill q y.focus
  have head : DeclName.name true y ∈ supply false q.names :=
    (test_iff ..).mp h List.mem_cons_self
  obtain ⟨e,k,s,eq,l⟩ := (DeclSupply.supply_iff ..).mp head
  have body : y.body ++ "a" = s := (Nouns.Entry.ordinary.inj eq).1
  subst s
  have left : y.body ++ "a" ∈ FordScene.stems false q.names :=
    (FordScene.selection ..).mpr ⟨e,k,l⟩
  have right : y.body ++ "a" ∈ FordScene.stems true q.names := by
    have u := DeclSupply.extends_pool q.names head
    obtain ⟨t,d,m⟩ := List.mem_map.mp u
    have a : t = y.body ++ "a" := (Nouns.Entry.ordinary.inj m).1
    rwa [a] at d
  have agree : TripFord.naming g false (TripFord.item g) =
      TripFord.naming g true (TripFord.item g) := by
    simp only [same,Bool.and_eq_true] at m
    have f := m.2
    change (FordContact.read g.sight).any _ = true at f
    unfold TripFord.naming
    cases t : FordContact.read g.sight with
    | none => rfl
    | some z =>
      rw [t,Option.any_some,beq_iff_eq] at f
      have x : y.body = z.2 := f
      rw [Option.any_some,Option.any_some,← x,List.contains_iff_mem.mpr
        (show y.body ++ "a" ∈ FordScene.stems false g.names from left),
        List.contains_iff_mem.mpr (show y.body ++ "a" ∈ FordScene.stems true g.names from right)]
  change TripFord.read g false = TripFord.read g true
  simp only [TripFord.read,agree]

theorem attach (z : Reading) :
    DeclInfer.attach q false z = if test q z.2 then DeclInfer.attach q true z else [] := by
  obtain ⟨a,_|⟨y,ys⟩⟩ := z
  · rfl
  by_cases h : test q (y :: ys) = true
  · have k : licensed (fill q y.focus) false (y :: ys) = true := h
    by_cases m : same (fill q y.focus) (y :: ys) = true
    · simp [DeclInfer.attach,k,h,m,relax q y.focus _ h,retained q y ys h m]
    · simp [DeclInfer.attach,h,m]
  · have k : licensed (fill q y.focus) false (y :: ys) ≠ true := h
    simp [DeclInfer.attach,k,h]

theorem selection (r : Context) (w : String) :
    read q false r w = (read q true r w).filter (fun z => test q z.2.2.2) := by
  rw [DeclInfer.read,DeclInfer.read,List.filter_flatMap]
  apply congrArg (List.flatMap · (DeclStory.ranked r w))
  funext z
  rw [attach]
  cases k : test q z.2 <;> simp [List.filter_map,Function.comp_def,k]

  rw [List.filter_eq_self.mpr (fun _ _ => rfl)]

def entries (z : Result) := nouns true z.2.2.2

variable {q} {r : Context} {w : String} {z y : Result}

theorem common (h : z ∈ read q true r w) (k : y ∈ read q true r w) :
    entries z = entries y := by
  obtain ⟨p,⟨i,u,rg⟩,a,xs⟩ := z
  obtain ⟨p',⟨i',u',rg'⟩,a',ys⟩ := y
  obtain ⟨j,t⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨j',s⟩ := List.mem_iff_getElem?.mp k
  rw [← DeclFactor.at_index] at t s
  obtain ⟨_,v⟩ := DeclReferents.live t
  obtain ⟨_,b⟩ := DeclReferents.live s
  exact DeclReferents.lexical ((DeclFactor.exact ..).mp ⟨j,_,t,v⟩)
    ((DeclFactor.exact ..).mp ⟨j',_,s,b⟩)

theorem admitted (h : z ∈ read q true r w) : entries z ⊆ supply true q.names := by
  obtain ⟨p,t,a,xs⟩ := z
  have k := ((DeclStory.member ..).mp ((DeclInfer.member ..).mp h)).2.2.2
  exact (DeclSupply.covered ..).mpr ((DeclStory.pool ..).mp k)

theorem control (h : z ∈ read q true r w) :
    read q false r w = if test q z.2.2.2 then read q true r w else [] := by
  rw [selection]
  have f (u : Result) (m : u ∈ read q true r w) :
      test q u.2.2.2 = test q z.2.2.2 := by
    have a := common m h
    exact congrArg (fun es => es.all (supply false q.names).contains) a
  split
  · rename_i k
    exact List.filter_eq_self.mpr (fun u m => (f u m).trans k)
  · rename_i k
    exact List.filter_eq_nil_iff.mpr (fun u m e => k ((f u m).symm.trans e))

-- connects: Panini.Whole.DeclSupply | Panini.Whole.DeclInfer | observed | The lexical exception can change the entire list of reports, but cannot change the relative order or delete a proper nonempty subset.
theorem observed (h : z ∈ read q true r w) :
    read q false r w = [] ↔
      FordScene.Visible q.names ∧ noun "avatāra" ∈ entries z := by
  rw [control h]
  have v := admitted h
  constructor
  · intro empty
    have missing : ¬entries z ⊆ supply false q.names := by
      intro c
      rw [if_pos ((test_iff ..).mpr c)] at empty
      exact List.ne_nil_of_mem h empty
    apply Classical.byContradiction
    intro no
    apply missing
    intro e m
    by_cases k : e ∈ supply false q.names
    · exact k
    obtain ⟨u,rfl⟩ := (DeclSupply.missing ..).mp ⟨v m,k⟩
    exact False.elim (no ⟨u,m⟩)
  · rintro ⟨e,m⟩
    apply if_neg
    intro t
    exact ((DeclSupply.missing ..).mpr ⟨e,rfl⟩).2 (((test_iff ..).mp t) m)

theorem equality (q : Input) (r : Context) (w : String) :
    read q false r w = [] ∨ read q false r w = read q true r w := by
  cases e : read q true r w with
  | nil => exact .inl (by rw [selection,e]; rfl)
  | cons z zs =>
    have k := control (show z ∈ read q true r w by rw [e]; exact List.mem_cons_self)
    rw [e] at k
    split at k
    · exact .inr k
    · exact .inl k

theorem at_index (h : read q false r w ≠ []) (j : Nat) :
    DeclFactor.get q false r w j = DeclFactor.get q true r w j := by
  rw [DeclFactor.at_index,DeclFactor.at_index,(equality ..).resolve_left h]

end Panini.Whole.DeclRiver
