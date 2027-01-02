import Panini.Whole.DeclFast
import Panini.Whole.DeclPair

/-!
# Replaying a reading with supplied participants

DeclInverse constructs one possible interpretation of an unspaced
reading. Here a caller supplies all the identities and counts. Repeated
mentions of one participant must have one cardinality, even when several
cardinalities would give the same plural. All and only mentions of the
verb's actor have the agent role. The actor may be unmentioned.

Keep the contact and adverb conventions of DeclLine and the ordinary
roles of DeclParty. Use DeclIdentity for cardinal consistency, and the
present-time test of Certified.Tense (3.2.123). Once a particular list
of nominal tags has been selected, the tests below do not repeat the
search for boundaries. Distinct formal tags can still share a spelling.
-/
namespace Panini.Whole.DeclReplay
open Batch Certified
open B063 (Count)
open DeclChunk (Tag)
open DeclLine (Item Frame view)
open DeclRepresent (Matches)
open DeclListen (read Reading)
open Nominal (Numbered)
open DrinkGrade (Cue)
open Sight (Side Event)
open FordAdverb (Request Suitable)
open Tense (Calendar Present)

/-- An agent is identified by the actor's key. Consistency forces
agreement on the actual count for every occurrence of that key. -/
def Compatible (f : Frame) (x : Item) (xs : List Item) :=
  DeclIdentity.Coherent f x xs ∧
    ∀ y ∈ x :: xs, y.focus.id = f.actor.id ↔ y.role = .agent

variable {f : Frame} {x : Item} {xs : List Item} {zs : List Tag} {m : Count}
  {q : Cue} {e : Event} {w : String}

private theorem role (c : DeclParty.Coherent (view f x)) :
    x.focus.id = f.actor.id ↔ x.role = .agent := by
  have j := c.2.2
  cases h : x.role <;> simp [view,h] at j ⊢ <;> simp [j]

private theorem positive (d : Matches zs xs) : ∀ y ∈ xs, 0 < y.focus.count := by
  induction xs generalizing zs with
  | nil => simp
  | cons y ys ih =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      rw [Matches] at d
      exact List.forall_mem_cons.mpr
        ⟨(Alternating.has_number _).mpr ⟨z.num,d.1.2.2.2⟩,ih d.2⟩

theorem views (d : Matches zs (x :: xs)) (n : Numbered f.actor.count m)
    (c : Compatible f x xs) : ∀ y ∈ x :: xs, DeclParty.Coherent (view f y) := by
  intro y h
  refine ⟨(Alternating.has_number _).mpr ⟨m,n⟩,positive d y h,?_⟩
  have k := c.2 y h
  by_cases a : y.role = .agent
  · have j := k.mpr a
    obtain ⟨count,g,b⟩ := c.1
    have v : y.focus.count = f.actor.count := by rw [← b y h,j,g]
    have u : y.focus = f.actor := (Grammar.Personal.Party.mk.injEq ..).mpr ⟨j,v⟩
    simp [view,a,u]
  · have ne : y.focus.id ≠ f.actor.id := fun i => a (k.mp i)
    cases r : y.role <;> simp [view,r,ne] at a ⊢

/-- Recover a locally checked line from the particular list of tags
describing its mentions. All local consistency checks are necessary. -/
theorem line (d : Matches zs (x :: xs)) (n : Numbered f.actor.count m)
    (a : Request) (e : Event) (t : Calendar) (w : String) :
    w ∈ DeclLine.run f x xs a e t ↔ Suitable a ∧ Present t ∧
      (∀ y ∈ x :: xs, DeclParty.Coherent (view f y)) ∧ (zs,a.cue,e,m) ∈ read w := by
  rw [DeclLine.complete,DeclListen.read_iff]
  constructor
  · rintro ⟨s,p,v,k,j,r,h⟩
    obtain rfl := Construction.number_unique j n
    obtain ⟨u,rfl,g⟩ := (DeclInverse.alignment ..).mp (DeclRepresent.transfer n d h 0)
    exact ⟨s,p,DeclRepresent.localViews h,by rintro rfl; exact d,u,r,g⟩
  · rintro ⟨s,p,c,_,u,r,g⟩
    refine ⟨s,p,_,m,n,r,(DeclRepresent.pieces n d c 0).mpr ?_⟩
    exact (DeclInverse.alignment ..).mpr ⟨u,rfl,g⟩

-- connects: Panini.Whole.DeclIdentity | Panini.Whole.DeclListen | exact | A supplied clause succeeds precisely when its consistent participant assignment describes a returned reading.
theorem exact (f : Frame) (x : Item) (xs : List Item) (a : Request) (e : Event)
    (t : Calendar) (w : String) :
    w ∈ DeclIdentity.run f x xs a e t ↔ Suitable a ∧ Present t ∧ Compatible f x xs ∧
      ∃ zs m, Matches zs (x :: xs) ∧ Numbered f.actor.count m ∧
        (zs,a.cue,e,m) ∈ read w := by
  constructor
  · intro h
    obtain ⟨i,s,p,v,k,n,r,g⟩ := (DeclIdentity.complete ..).mp h
    obtain ⟨ys,d⟩ := DeclRepresent.describe g
    have b := (line d n a e t w).mp ((DeclLine.complete ..).mpr ⟨s,p,v,k,n,r,g⟩)
    exact ⟨s,p,⟨i,fun y j => role (b.2.2.1 y j)⟩,ys,k,d,n,b.2.2.2⟩
  · rintro ⟨s,p,i,ys,k,d,n,b⟩
    rw [DeclIdentity.recover _ _ _ _ _ _ i.1]
    exact (line d n a e t w).mpr ⟨s,p,views d n i,b⟩

theorem fixed {ys : List Tag} {r : Cue} {g : Event} {k : Count}
    (a : (zs,q,e,m) ∈ read w) (b : (ys,r,g,k) ∈ read w) :
    q = r ∧ e = g ∧ m = k := by
  obtain ⟨_,_,l,_⟩ := (DeclListen.read_iff ..).mp a
  obtain ⟨_,_,j,_⟩ := (DeclListen.read_iff ..).mp b
  have h := Option.some.inj (((DeclListen.header_iff ..).mpr l).symm.trans
    ((DeclListen.header_iff ..).mpr j))
  simp only [Prod.mk.injEq] at h
  exact h.2

/-- Any matching overt analysis can be substituted. The header also
forces the adverb cue, event reading and actor number. -/
-- connects: Panini.Whole.DeclListen | Panini.Whole.DeclRepresent | replay | For each chart reading the supplied parties may have arbitrary indices and counts subject to the recovered number and identity constraints.
theorem replay (d : Matches zs (x :: xs)) (h : (zs,q,e,m) ∈ read w) (f : Frame)
    (a : Request) (e' : Event) (t : Calendar) :
    w ∈ DeclIdentity.run f x xs a e' t ↔ Suitable a ∧ Present t ∧
      a.cue = q ∧ e' = e ∧ Numbered f.actor.count m ∧ Compatible f x xs := by
  rw [exact]
  constructor
  · rintro ⟨s,p,c,_,_,_,n,b⟩
    obtain ⟨u,v,rfl⟩ := fixed b h
    exact ⟨s,p,u,v,n,c⟩
  · rintro ⟨s,p,rfl,rfl,n,c⟩
    exact ⟨s,p,c,zs,m,d,n,h⟩

/-- Check one reading against a supplied interpretation. The check
uses the returned fields alone, with no access to the source string. -/
def check (r : Reading) (f : Frame) (x : Item) (xs : List Item) (a : Request)
    (e : Event) (t : Calendar) : Bool :=
  DeclRepresent.tags (x :: xs) == some r.1 &&
    FordAdverb.grant a (DrinkGrade.rest a.cue) &&
    Tense.ongoing {time := t,result := .give .lat} &&
    a.cue == r.2.1 && e == r.2.2.1 &&
    Integration.NumberCase.number? f.actor.count == some r.2.2.2 &&
    DeclIdentity.diagnose f x xs == none &&
    (x :: xs).all fun y => decide (y.focus.id = f.actor.id ↔ y.role = .agent)

-- connects: Panini.Certified.Tense | Panini.Whole.FordAdverb | check_iff | The test on one returned reading checks the adverb and present time jointly with the proposed participant interpretation.
theorem check_iff (h : (zs,q,e,m) ∈ read w) (f : Frame) (x : Item) (xs : List Item)
    (a : Request) (e' : Event) (t : Calendar) :
    check (zs,q,e,m) f x xs a e' t = true ↔
      Matches zs (x :: xs) ∧ w ∈ DeclIdentity.run f x xs a e' t := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,DeclRepresent.tags_iff,FordAdverb.grant_iff,
    Tense.exactPresent.iff_spec,Tense.OngoingLaw,Nominal.column,DeclIdentity.consistent,
    List.all_eq_true,decide_eq_true_eq,and_assoc,and_true]
  exact and_congr_right fun d => (replay d h f a e' t).symm

/-- A single indexed retrieval suffices even when the full set of
candidate readings is large. -/
theorem indexed {k : Nat} (h : DeclFast.unrank w k = some (zs,q,e,m))
    (f : Frame) (x : Item) (xs : List Item) (a : Request) (e' : Event) (t : Calendar) :
    check (zs,q,e,m) f x xs a e' t = true ↔
      Matches zs (x :: xs) ∧ w ∈ DeclIdentity.run f x xs a e' t := by
  rw [DeclFast.at_index] at h
  exact check_iff (List.mem_of_getElem? h) f x xs a e' t

def atIndex (f : Frame) (x : Item) (xs : List Item) (a : Request) (e : Event)
    (t : Calendar) (w : String) (i : Nat) :=
  (DeclFast.unrank w i).any fun r => check r f x xs a e t

private theorem success {a : Request} {t : Calendar} {i : Nat}
    (h : atIndex f x xs a e t w i = true) :
    w ∈ DeclIdentity.run f x xs a e t ∧
      ∃ ys n, Matches ys (x :: xs) ∧ Numbered f.actor.count n ∧
        DeclFast.unrank w i = some (ys,a.cue,e,n) := by
  unfold atIndex at h
  cases b : DeclFast.unrank w i with
  | none => simp [b] at h
  | some r =>
    rcases r with ⟨ys,u,g,n⟩
    rw [b] at h
    obtain ⟨d,j⟩ := (indexed b f x xs a e t).mp h
    have k := b
    rw [DeclFast.at_index] at k
    obtain ⟨_,_,rfl,rfl,p,_⟩ := (replay d (List.mem_of_getElem? k) f a e t).mp j
    exact ⟨j,ys,n,d,p,rfl⟩

/-- A fixed interpretation of an accepted string selects exactly one
index. The converse requires a successful check at that index. -/
-- connects: Panini.Whole.DeclFast | Panini.Whole.DeclIdentity | position | A supplied interpretation produces the observed line exactly when it passes the check at one unique chart index.
theorem position (f : Frame) (x : Item) (xs : List Item) (a : Request) (e : Event)
    (t : Calendar) (w : String) :
    w ∈ DeclIdentity.run f x xs a e t ↔
      ∃ i, atIndex f x xs a e t w i = true ∧
        ∀ j, atIndex f x xs a e t w j = true → j = i := by
  constructor
  · intro h
    obtain ⟨_,_,_,ys,n,d,p,g⟩ := (exact ..).mp h
    obtain ⟨i,u⟩ := List.mem_iff_getElem?.mp g
    rw [← DeclFast.at_index] at u
    refine ⟨i,?_,?_⟩
    · rw [atIndex,u]
      exact (indexed u f x xs a e t).mpr ⟨d,h⟩
    · intro j b
      obtain ⟨_,zs,k,l,r,v⟩ := success b
      obtain rfl := Option.some.inj (((DeclRepresent.tags_iff ..).mpr d).symm.trans
        ((DeclRepresent.tags_iff ..).mpr l))
      obtain rfl := Construction.number_unique p r
      exact DeclFast.unique v u
  · exact fun ⟨_,h,_⟩ => (success h).1

section Pair
open DeclPair (Scene mention agreement)

def pairTags (s : Scene) (j : Side) (m n : Count) : List Tag :=
  [⟨s.first.body,s.first.gender,if j = .first then .agent else .object,m⟩,
    ⟨s.second.body,s.second.gender,if j = .second then .agent else .object,n⟩]

theorem pair_at (s : Scene) (j : Side) (w : String) {m n : Count}
    (p : Numbered s.first.party.count m) (r : Numbered s.second.party.count n) :
    j ∈ DeclPair.analyses s w ↔ Suitable s.adverb ∧ Present s.time ∧
      s.first.party.id ≠ s.second.party.id ∧
      (pairTags s j m n,s.adverb.cue,s.action,agreement j m n) ∈ read w := by
  have d : Matches (pairTags s j m n) [mention s j .first,mention s j .second] := by
    cases j <;> exact ⟨⟨rfl,rfl,rfl,p⟩,⟨rfl,rfl,rfl,r⟩,trivial⟩
  have h : Numbered (DeclPair.frame s j).actor.count (agreement j m n) := by
    cases j
    · exact p
    · exact r
  rw [DeclPair.reads,DeclPair.run,line d h]
  have u : 0 < s.first.party.count := (Alternating.has_number _).mpr ⟨_,p⟩
  have v : 0 < s.second.party.count := (Alternating.has_number _).mpr ⟨_,r⟩
  cases j <;> simp [DeclPair.frame,mention,DeclPair.who,DeclParty.Coherent,view,u,v,ne_comm]

/-- For two overt parties, different identifiers already ensure
global consistency. The other conditions come from the reading. -/
-- connects: Panini.Whole.DeclPair | Panini.Whole.DeclListen | pair | Determine each two-party role assignment from the corresponding tag sequence in the unrestricted reader.
theorem pair (s : Scene) (j : Side) (w : String) :
    j ∈ DeclPair.analyses s w ↔ Suitable s.adverb ∧ Present s.time ∧
      s.first.party.id ≠ s.second.party.id ∧
      ∃ m n, Numbered s.first.party.count m ∧ Numbered s.second.party.count n ∧
        (pairTags s j m n,s.adverb.cue,s.action,agreement j m n) ∈ read w := by
  constructor
  · intro h
    obtain ⟨_,m,n,_,_,p,r,_⟩ := (DeclPair.run_iff ..).mp ((DeclPair.reads ..).mp h)
    obtain ⟨a,b,c,k⟩ := (pair_at s j w p r).mp h
    exact ⟨a,b,c,m,n,p,r,k⟩
  · rintro ⟨a,b,c,_,_,p,r,k⟩
    exact (pair_at s j w p r).mpr ⟨a,b,c,k⟩

end Pair

section Examples
open DeclIdentity (scene deva amara now)
open FordAdverb (here)

private def objects : Reading :=
  ([⟨"dev",.masc,.object,.pl⟩,⟨"mar",.masc,.object,.pl⟩],.place,.see,.sg)

theorem heard : objects ∈ read "devānamarānatrapaśyati" := by
  have d := (DeclRepresent.tags_iff ..).mp DeclRepresent.plural.1
  have a := (line (f := scene) (m := .sg) d rfl here .see now "devānamarānatrapaśyati").mp
  exact (a (by rw [DeclIdentity.heard.1]; exact List.mem_cons_self)).2.2.2

/-- Changing the second count from three to four is possible if its
identity is fresh. Reusing the first identity with that count fails. -/
theorem controls :
    check objects scene deva [amara 3] here .see now = true ∧
    check objects scene deva [amara 4] here .see now = false ∧
    check objects scene deva [{amara 4 with focus := ⟨8,4⟩}] here .see now = true ∧
    check objects scene deva [amara 3] FordAdverb.now .see now = false ∧
    check objects scene deva [amara 3] here .drink now = false ∧
    check objects scene deva [amara 3] here .see {now with now := 8} = false := by
  decide +kernel

/-- Replay both role assignments of the same neuter example from
DeclPair for any two plural populations, independently chosen. -/
theorem plurals {k l : Nat} (p : 3 ≤ k) (r : 3 ≤ l) (j : Side) :
    j ∈ DeclPair.analyses (DeclPair.neuters k l) "mitrāṇyapatyānyatrapaśyanti" := by
  have h : j ∈ DeclPair.analyses (DeclPair.neuters 3 5) "mitrāṇyapatyānyatrapaśyanti" := by
    rw [DeclPair.examples.2.2.2.1]
    cases j <;> decide
  have u := (pair_at (DeclPair.neuters 3 5) j _ (m := .pl) (n := .pl)
    (Nat.le_refl 3) (show 3 ≤ 5 by decide)).mp h
  exact (pair_at (DeclPair.neuters k l) j _ (m := .pl) (n := .pl) p r).mpr u

end Examples

end Panini.Whole.DeclReplay
