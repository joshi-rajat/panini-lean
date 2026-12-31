import Panini.Derivation.Denominative
import Panini.Whole.ObjectsFromEvents

/-!
# Who governs the dependent of namasyati?

Agreement check for Denominative.kyac_actions, worship branch only.
Kāśikā 3.1.19, the first pūjā example, gives *namasyati devān*.
The Nyāsa there, under the same example, explicitly raises 2.3.16.
We implement its first answer. The incorporated namas is not an
independent meaningful governor. The alternative appeal to the strength
of kāraka case is unnecessary here. Kāśikā 2.3.16, first example, gives
*namo devebhyaḥ* for the independent salutation.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.19.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.16.htm

The inner role in the formation of the verb belongs to namas. The
outer target is the intended object of the actor's worship. The finite
kartari ending expresses the actor. We test the foremost goal reading
only, then the ordinary unexpressed object rule. See Kāśikā on these:
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.49.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.69.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.1.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.2.htm

One analyzed head and target, ordinary speech, the earlier third singular
present, or an independently supplied salutation relation. Its lemma
remains pre-sandhi. The dependent is an ordinary masculine or neuter
short-a nominal at pause, with lexical status assumed. No other objects,
preverbs, competing utterances, accent or external junction. There is no
inference from declining the synthetic form to a salutation. This treats
neither the wishes of DesireBase nor the ṇic formations of MakerBase.
-/

namespace Panini.Whole.NounVerbWitness

open Batch Certified Certified.CaseAssignment Cases Integration
open B063 (Case Count)
open Derivation

structure Worship where
  scene : B015.Scene
  actor : Nat
  event : Nat
  rank : Nat → Relations.Scale
  prior : List Expression := []

inductive Use where
  | salute (links : List Nat)
  | worship (inner : B032.Role) (act : Worship)

structure Source where
  lemma : String
  target : Nat
  use : Use

inductive Head where
  | free (lemma : String)
  | verb (form : String)
  deriving DecidableEq, Repr

/-- A statement of the outer role in terms of participants and their
intentions. In particular, the target can lose to a higher-ranked goal. -/
def Goal (e : Worship) (t : Nat) :=
  t ∈ e.scene.participants ∧ Relations.Principal e.scene e.actor ∧
  0 < e.rank e.actor t ∧ (∀ y ∈ e.scene.participants, e.rank e.actor y ≤ e.rank e.actor t) ∧
  Unexpressed ⟨⟨e.event,t,.object⟩,e.prior⟩

def Governs (s : Source) (h : Head) (c : Case) : Prop :=
  s.lemma = "namas" ∧ match s.use with
  | .salute links => s.target ∈ links ∧ h = .free "namas" ∧ c = .dat
  | .worship r e => r = .object ∧ Goal e s.target ∧ h = .verb "namasyati" ∧ c = .acc

def salutation (w : String) (t : Nat) (links : List Nat) : Graph Term :=
  ⟨t,links.map fun x => (⟨w,.particle,.salutation⟩,x)⟩

theorem free_iff (w : String) (t : Nat) (links : List Nat) (n : Count) (c : Case) :
    addressCase (canonical (salutation w t links) n c) = true ↔
      w = "namas" ∧ t ∈ links ∧ c = .dat := by
  rw [exactAddress.iff_spec,addressSpec,reads_iff]
  simp [canonical,Related,salutation,and_assoc,and_left_comm,and_comm]

/-- The kartari ending contributes one actual expression, indexed to
the same event as the proposed object. No hu or motion semantics, no
omitted verb and no evidence for unintended objects. -/
def action (e : Worship) (t : Nat) : ObjectsFromEvents.Action :=
  {scene := e.scene, target := t, token := e.event,
   grounds := .effects .other e.actor e.rank [] [],
   marks := ⟨⟨e.event,e.actor,.agent⟩,some .ting⟩ :: e.prior}

theorem actor_only (e : Worship) (t : Nat) :
    Unexpressed (ObjectsFromEvents.act (action e t)).arg ↔
      Unexpressed ⟨⟨e.event,t,.object⟩,e.prior⟩ := by
  simp [Unexpressed,ObjectsFromEvents.act,action]

-- connects: Panini.Whole.ObjectsFromEvents | Panini.Whole.Object | verb_iff | The intended target of this finite act survives the actor ending and all object-case competitors exactly in the accusative.
theorem verb_iff (e : Worship) (t : Nat) (n : Count) (c : Case) :
    ObjectsFromEvents.test.accept (canonical (action e t) n c) = true ↔
      Goal e t ∧ c = .acc := by
  rw [ObjectsFromEvents.test.agrees,
    show ObjectsFromEvents.test = ObjectsFromEvents.policy.rule from rfl,
    ObjectsFromEvents.policy.correct]
  change ObjectsFromEvents.Supported (action e t) ∧
    Objects.Allowed (ObjectsFromEvents.act (action e t)) c ↔ _
  rw [Objects.Allowed,ObjectIn,actor_only]
  simp [ObjectsFromEvents.Supported,ObjectsFromEvents.Mimics,ObjectsFromEvents.act,
    Objects.Omitted,Objects.Destination,Objects.Offering,action,Goal,and_assoc]

/-- The lexical procedure also offers a decline. Suppress that path,
retaining the actual finite word. The theorem rules out truncation. -/
def finite (s : String) (r : B032.Role) :=
  ((Denominative.lexical s r .worship).filterMap id).head?

theorem synthetic (s : String) (r : B032.Role) :
    (finite s r).toList = (Denominative.lexical s r .worship).filterMap id ∧
    finite s r = if s = "namas" ∧ r = .object then some "namasyati" else none := by
  rw [finite,(Denominative.kyac_actions s r).1]
  by_cases eligible : r = .object ∧ s = "namas"
  · rw [if_pos eligible,if_pos eligible.symm]
    exact ⟨rfl,rfl⟩
  · rw [if_neg eligible,if_neg (fun h => eligible h.symm)]
    exact ⟨rfl,rfl⟩

/-- Only the free head creates links for the particle rule. A derived
head sends the *same* outer target to the event-based case search. -/
def choose (s : Source) (n : Count) : Option (Head × Case) :=
  match s.use with
  | .salute links =>
    if addressCase (canonical (salutation s.lemma s.target links) n .dat) then
      some (.free s.lemma,.dat) else none
  | .worship r e => do
    let word ← finite s.lemma r
    if ObjectsFromEvents.test.accept (canonical (action e s.target) n .acc) then
      some (.verb word,.acc) else none

-- connects: Panini.Derivation.Denominative | Panini.Certified.CaseAssignment | choose_iff | The lexical worship output is a predicate governing its own target. Only an independent salutation gets the lexical dative.
-- connects: Panini.Derivation.Denominative | Panini.Whole.ObjectsFromEvents | choose_iff | A successful synthetic reading feeds the actor's ranked event and a fresh expression record to the case search.
theorem choose_iff (s : Source) (n : Count) (h : Head) (c : Case) :
    choose s n = some (h,c) ↔ Governs s h c := by
  rcases s with ⟨w,t,links|⟨r,e⟩⟩
  · simp only [choose,free_iff,Governs]
    split
    · rename_i a
      obtain ⟨rfl,m,_⟩ := a
      simp [m,eq_comm]
    · rename_i a
      simp at a
      simp
      exact fun u v => (a u v).elim
  · simp only [choose,(synthetic w r).2,Governs]
    split
    · rename_i a
      obtain ⟨rfl,rfl⟩ := a
      change (if ObjectsFromEvents.test.accept (canonical (action e t) n .acc) then
        some (Head.verb "namasyati",Case.acc) else none) = some (h,c) ↔ _
      by_cases g : Goal e t
      · rw [if_pos ((verb_iff e t n .acc).mpr ⟨g,rfl⟩)]
        simp [g,eq_comm]
      · rw [if_neg (fun a => g ((verb_iff e t n .acc).mp a).1)]
        simp [g]
    · rename_i a
      simp
      exact fun u v => (a ⟨u,v⟩).elim

abbrev Input := Construction.Input Source
abbrev Pick := Head × Case × Count

def Eligible (i : Input) :=
  (∃ b, Nominal.BaseOf i.stem b) ∧ 0 < i.count ∧ ∃ h c, Governs i.context h c

def Selects (i : Input) (p : Pick) (q : Nominal.Request) :=
  (∃ b, Nominal.BaseOf i.stem b) ∧ Nominal.Numbered i.count p.2.2 ∧
  Governs i.context p.1 p.2.1 ∧ q = i.request p.2.1

def select (i : Input) : Option (Pick × Nominal.Request) := do
  let _ ← Retroflex.base? i.stem
  let n ← NumberCase.number? i.count
  let (h,c) ← choose i.context n
  return ((h,c,n),i.request c)

theorem select_iff (i : Input) (p : Pick) (q : Nominal.Request) :
    (p,q) ∈ (select i).toList ↔ Selects i p q := by
  rcases p with ⟨h,c,n⟩
  simp only [select,Option.mem_toList,Option.mem_def,Selects,← Nominal.parse_iff,
    ← Nominal.column,← choose_iff i.context n]
  cases Retroflex.base? i.stem <;> cases NumberCase.number? i.count <;> simp
  rename_i b j
  cases m : choose i.context j with
  | none =>
    simp
    rintro rfl
    simp [m]
  | some pair =>
    rcases pair with ⟨g,d⟩
    constructor
    · rintro a
      simp only [Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at a
      obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ := a
      exact ⟨rfl,m,rfl⟩
    · rintro ⟨rfl,a,rfl⟩
      rw [m] at a
      cases a
      rfl

def first : Pass Input Pick Nominal.Request where
  accepts := Eligible
  allows := Selects
  run i := (select i).toList
  checked := select_iff
  progress i := by
    unfold Eligible
    rw [Alternating.has_number]
    constructor
    · rintro ⟨b,⟨n,k⟩,h,c,g⟩
      exact ⟨(h,c,n),_,b,k,g,rfl⟩
    · rintro ⟨⟨h,c,n⟩,_,b,k,g,_⟩
      exact ⟨b,⟨n,k⟩,h,c,g⟩

theorem feeds : first.Feeds (Nominal.grammar false) := by
  rintro i ⟨h,c,n⟩ q ⟨b,k,_,rfl⟩
  exact ⟨b,(Alternating.has_number i.count).mpr ⟨n,k⟩⟩

def grammar := first.chain (Nominal.grammar false) feeds

theorem progress (i : Input) : grammar.run i ≠ [] ↔ Eligible i :=
  (grammar.productive i).symm

-- connects: Panini.Whole.Pass | Panini.Whole.Nominal | sound_complete | The derived head and its governing case stay in the trace through all technical and phonological stages of the dependent.
theorem sound_complete (i : Input) (p : Pick) (q : Nominal.Request)
    (d : Nominal.History) (w : String) :
    ((p,q,d),w) ∈ grammar.run i ↔ Selects i p q ∧ Nominal.Licenses q d w :=
  grammar.checked _ _ _

def Pairing (i : Input) (h : Head) (c : Case) (n : Count) (w : String) :=
  ∃ q d, (((h,c,n),q,d),w) ∈ grammar.run i

-- connects: Panini.Whole.Construction | Panini.Whole.Nominal | readback | An analysis must carry the exact governing head, selected count and a matching inverse nominal reading.
theorem readback (i : Input) (h : Head) (c : Case) (n : Count) (w : String) :
    Pairing i h c n w ↔ Governs i.context h c ∧ Nominal.Numbered i.count n ∧
      (c,n) ∈ Grammar.Paradigm.analyze i.stem i.gender w := by
  simp only [Pairing,sound_complete,Selects]
  constructor
  · rintro ⟨q,d,⟨_,k,a,rfl⟩,r⟩
    obtain ⟨m,p,v⟩ := (Nominal.inverse _ _).mp ⟨d,r⟩
    obtain rfl := Construction.number_unique k p
    exact ⟨a,k,v⟩
  · rintro ⟨a,k,v⟩
    obtain ⟨d,r⟩ := (Nominal.inverse (i.request c) w).mpr ⟨n,k,v⟩
    obtain ⟨b,_,m,_⟩ := r.1
    exact ⟨_,d,⟨⟨b,m⟩,k,a,rfl⟩,r⟩

/-- The finite head and the independent salutation cannot give the
same dependent at this lexical entry, even at different numbers. -/
theorem disjoint (s u : String) (t z : Nat) (e : Worship) (r : B032.Role)
    (links : List Nat) (stem : String) (g : Grammar.Paradigm.Gender)
    (k l : Nat) (a b : Head) (c d : Case) (n m : Count) (w : String) :
    Pairing ⟨⟨s,t,.worship r e⟩,stem,g,k⟩ a c n w →
    ¬ Pairing ⟨⟨u,z,.salute links⟩,stem,g,l⟩ b d m w := by
  simp only [readback,Governs]
  rintro ⟨⟨_,_,_,_,rfl⟩,_,p⟩ ⟨⟨_,_,_,rfl⟩,_,q⟩
  unfold Grammar.Paradigm.analyze at p q
  cases k : Retroflex.base? stem with
  | none => simp [k] at p
  | some base =>
    simp only [k] at p q
    have j := (Grammar.Paradigm.syncretism_iff base g .acc .dat n m).mp
      ⟨w,(Grammar.Paradigm.mem_search_iff _ _ _ _ _).mp p,
        (Grammar.Paradigm.mem_search_iff _ _ _ _ _).mp q⟩
    cases g <;> cases n <;> simp [Grammar.Paradigm.readings] at j

/-- The searches on links, actor dependencies, expressions, rankings
and stem are finite. The option followed by a single nominal pass
makes at most one completed history. Neither case is ablative. -/
theorem bound (i : Input) : (grammar.run i).length ≤ 1 := by
  change (((select i).toList).flatMap _).length ≤ 1
  cases a : select i with
  | none => simp
  | some pair =>
    rcases pair with ⟨⟨h,c,n⟩,q⟩
    have z := (select_iff i (h,c,n) q).mp (by simp [a])
    obtain ⟨⟨b,x⟩,k,v,rfl⟩ := z
    have nc : c ≠ .abl := by
      change Governs i.context h c at v
      unfold Governs at v
      split at v
      · rw [v.2.2.2]
        decide
      · rw [v.2.2.2.2]
        decide
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_map]
    rw [Nominal.multiplicity false (i.request c) b n x k,if_neg (fun p => nc p.1)]
    exact Nat.le_refl _

def rite : Worship :=
  {scene := {participants := [1,2,3],controls := [(1,2),(1,3)]},
   actor := 1, event := 7, rank := fun _ x => if x = 2 then 2 else 1}

def exampleOf (u : Use) (k : Nat) (t : Nat := 2) : Input :=
  ⟨⟨"namas",t,u⟩,"deva",.masc,k⟩

/-- Attestations above, with the independent head kept as a lemma. -/
theorem attestations :
    grammar.outputs (exampleOf (.worship .object rite) 3) = ["devān"] ∧
    grammar.outputs (exampleOf (.salute [2]) 3) = ["devebhyaḥ"] ∧
    choose ⟨"namas",2,.worship .object rite⟩ .pl = some (.verb "namasyati",.acc) :=
  ⟨rfl,rfl,rfl⟩

/-- Predictions for one and two, and a rejected dative substitution
*namasyati devebhyaḥ* for the same direct worship target. -/
theorem controls :
    grammar.outputs (exampleOf (.worship .object rite) 1) = ["devam"] ∧
    grammar.outputs (exampleOf (.worship .object rite) 2) = ["devau"] ∧
    grammar.outputs (exampleOf (.salute [2]) 2) = ["devābhyām"] ∧
    "devebhyaḥ" ∉ grammar.outputs (exampleOf (.worship .object rite) 3) ∧
    grammar.outputs (exampleOf (.worship .object rite) 3 3) = [] ∧
    grammar.outputs (exampleOf (.worship .agent rite) 3) = [] ∧
    grammar.outputs (exampleOf (.salute [3]) 3) = [] ∧
    grammar.outputs (exampleOf (.worship .object
      {rite with prior := [⟨⟨7,2,.object⟩,some .compound⟩]}) 3) = [] :=
  ⟨rfl,rfl,rfl,by rw [attestations.1]; decide,rfl,rfl,rfl,rfl⟩

end Panini.Whole.NounVerbWitness
