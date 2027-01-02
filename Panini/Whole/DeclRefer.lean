import Panini.Whole.DeclRosterCuts
import Panini.Whole.DeclSpans

/-!
# Restoring participant identities from the nominal tags

For a roster reading, dropping the identities retains an ordinary
tag sequence. If the supplied names lie within the 28-entry book
of DeclOrigins, the sequence is accepted by the lexical span reader.
Only the agent, object, instrument and locus proposals of DeclGround
can occur. See its analysis of 1.4.42, 45, 49, 50 and 54.

Independently, suppose a full nominal entry, including gender, can
name at most one participant. Then each tag fixes its referent after
restoring the initial a where appropriate. Any overt agent tag also
identifies the actor. The core plan guarantees one such tag. This
does not assert that the unsegmented spelling has only one possible
tag sequence, or that an unexpressed actor can always be recovered.
-/

namespace Panini.Whole.DeclRefer
open DeclRoster
open DeclChunk (Tag)
open DeclLexicon (entry entries)

def Disjoint (r : Context) := ∀ i j, ∀ e ∈ r.names i, e ∈ r.names j → i = j

def Within (r : Context) := ∀ i, r.names i ⊆ DeclOrigins.book false

private def Checked (r : Context) (a : Nat) (first : Bool) (xs : Route) :=
  DeclSlots.Match (DeclIntent.check (request r a [])) first (people r xs) (tags xs)

variable {r : Context} {a b : Nat} {first : Bool} {w : String} {xs ys : Route}

private theorem checked (h : xs ∈ read r a w) : Checked r a true xs :=
  ((DeclRosterCuts.read_iff ..).mp h).2.2.2

private theorem name {x : Pick} (h : test r a first x = true) :
    entry first x.2 ∈ r.names x.1 := by
  simp only [test,DeclIntent.check,Bool.and_eq_true,List.contains_iff_mem] at h
  exact h.1.1

private theorem names (b : Within r) (h : Checked r a first xs) :
    entries first (tags xs) ⊆ DeclOrigins.book false := by
  induction xs generalizing first with
  | nil => exact List.nil_subset _
  | cons x xs ih =>
    have k : test r a first x = true := h.1
    exact List.cons_subset.mpr ⟨b _ (name k),ih (first := false) h.2⟩

-- connects: Panini.Whole.DeclRosterCuts | Panini.Whole.DeclLexicon | project | Every admitted roster route within the book retains its lexical reading when participant labels are forgotten.
theorem project (b : Within r) (h : xs ∈ read r a w) :
    ∃ q e m, (tags xs,q,e,m) ∈ DeclSpans.read r.plan w := by
  obtain ⟨_,⟨q,e,m,j⟩,f,_⟩ := (DeclRosterCuts.read_iff ..).mp h
  exact ⟨q,e,m,List.mem_filter.mpr ⟨j,(DeclLexicon.allows ..).mpr
    ⟨names b (checked h),f⟩⟩⟩

private theorem grants (h : Checked r a first xs) :
    ∀ x ∈ xs, DeclGround.Grants r.facts a x.1 x.2.role := by
  induction xs generalizing first with
  | nil => simp
  | cons x xs ih =>
    intro y j
    rcases List.mem_cons.mp j with rfl | m
    · exact DeclRosterCuts.grant (first := first) h.1
    · exact ih (first := false) h.2 _ m

theorem roles (h : xs ∈ read r a w) :
    ∀ z ∈ tags xs, z.role ≠ .source ∧ z.role ≠ .recipient := by
  intro z j
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp j
  have g := (grants (checked h) x m).2.2
  cases e : x.2.role <;> simp [e] at g ⊢

/-- Search only the actual event participants. A spelling with no
corresponding entry gets no identity. -/
def owner (r : Context) (first : Bool) (z : Tag) :=
  r.facts.participants.find? fun i => (r.names i).contains (entry first z)

def restore (r : Context) : Bool → List Tag → Option Route
  | _,[] => some []
  | first,z :: zs => do
    let i ← owner r first z
    let tail ← restore r false zs
    return (i,z) :: tail

def identify (r : Context) (zs : List Tag) : Option Analysis := do
  let xs ← restore r true zs
  let y ← xs.find? fun x => x.2.role == .agent
  return (y.1,xs)

private theorem assigned (d : Disjoint r) {x : Pick} (h : test r a first x = true) :
    owner r first x.2 = some x.1 := by
  have n := name h
  have p := DeclGround.participant (DeclRosterCuts.grant h)
  unfold owner
  cases e : r.facts.participants.find? (fun i => (r.names i).contains (entry first x.2)) with
  | none => exact ((List.find?_eq_none.mp e _ p) (List.contains_iff_mem.mpr n)).elim
  | some i =>
    have m := List.find?_some e
    exact congrArg some (d i x.1 _ (List.contains_iff_mem.mp m) n)

private theorem restored (d : Disjoint r) (h : Checked r a first xs) :
    restore r first (tags xs) = some xs := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih =>
    have k : test r a first x = true := h.1
    change restore r first (x.2 :: tags xs) = _
    rw [restore,assigned d k,ih (first := false) h.2]
    rfl

theorem route (d : Disjoint r) (h : xs ∈ read r a w) :
    restore r true (tags xs) = some xs := restored d (checked h)

theorem recovered (d : Disjoint r) (h : xs ∈ read r a w)
    (o : .agent ∈ (tags xs).map Tag.role) :
    identify r (tags xs) = some (a,xs) := by
  have k : (xs.find? fun x => x.2.role == .agent).isSome := by
    obtain ⟨z,j,e⟩ := List.mem_map.mp o
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp j
    exact List.find?_isSome.mpr ⟨x,m,beq_iff_eq.mpr e⟩
  obtain ⟨x,e⟩ := Option.isSome_iff_exists.mp k
  have g := grants (checked h) x (List.mem_of_find?_eq_some e)
  have s := List.find?_some e
  have t : x.2.role = .agent := beq_iff_eq.mp s
  have id := (DeclGround.controller g).mpr t
  simp [identify,route d h,e,id]

theorem overt (p : r.plan ≠ .free) (h : xs ∈ read r a w) :
    .agent ∈ (tags xs).map Tag.role := by
  have fit := ((DeclRosterCuts.read_iff ..).mp h).2.2.1
  exact List.count_pos_iff.mp (by rw [(fit.resolve_left p).1]; decide)

-- connects: Panini.Whole.DeclRosterCuts | Panini.Whole.DeclGround | injective | Disjoint nominal entries recover every participant from the lexical tags and an overt agent fixes the controlling identity.
theorem injective {r : Context} {w : String} {a b : Nat} {xs ys : Route}
    (d : Disjoint r) (p : r.plan = .core)
    (h : xs ∈ read r a w) (g : ys ∈ read r b w) (t : tags xs = tags ys) :
    (a,xs) = (b,ys) := by
  have o := overt (by rw [p]; decide) h
  have k := recovered d h o
  rw [t] at k o
  exact Option.some.inj (k.symm.trans (recovered d g o))

private def sample : Context :=
  {facts := {participants := [1,2,3], goals := fun _ i => if i = 2 then 1 else 0}
   pop := fun _ => 1
   names := fun i => if i = 1 then [.ordinary "rāma" .masc]
     else if i = 2 then [.ordinary "aśva" .masc] else []
   adverb := FordAdverb.here
   time := ⟨7,4,2,⟨4,some 3⟩,[]⟩
   plan := .core}

private def given (a : Nat) : Route :=
  [(a,⟨"rām",.masc,.agent,.sg⟩),(2,⟨"śv",.masc,.object,.sg⟩)]

theorem examples :
    identify sample (tags (given 1)) = some (1,given 1) ∧
    identify sample [⟨"rām",.masc,.agent,.sg⟩,⟨"aśv",.masc,.object,.sg⟩] = none ∧
    identify sample [⟨"aśv",.masc,.object,.sg⟩] = none ∧
    test sample 1 false (2,⟨"śv",.masc,.source,.sg⟩) = false ∧
    test sample 1 false (2,⟨"śv",.masc,.recipient,.sg⟩) = false := by decide +kernel

/-- A second independent participant can have the same name. Then
the same core tags permit two different referents for the agent. -/
private def homonyms : Context :=
  {sample with names := fun i => sample.names (if i = 3 then 1 else i)}

theorem shared_name :
    ¬ Disjoint homonyms ∧
    given 1 ∈ read homonyms 1 "rāmośvamatrapaśyati" ∧
    given 3 ∈ read homonyms 3 "rāmośvamatrapaśyati" ∧
    tags (given 1) = tags (given 3) ∧ (1,given 1) ≠ (3,given 3) := by
  constructor
  · intro d
    have e := d 1 3 (.ordinary "rāma" .masc) List.mem_cons_self List.mem_cons_self
    contradiction
  · decide +kernel

theorem silent :
    let r := {sample with plan := .free}
    let xs : Route := [(2,⟨"aśv",.masc,.object,.sg⟩)]
    Disjoint r ∧ xs ∈ read r 1 "aśvamatrapaśyati" ∧ xs ∈ read r 3 "aśvamatrapaśyati" := by
  constructor
  · intro i j e h k
    simp only [sample] at h k
    repeat' first | split at h | split at k
    all_goals simp_all
  · decide +kernel

end Panini.Whole.DeclRefer
