import Panini.Certified.Associations
import Panini.Whole.Pass

/-!
# Choosing a marked secondary derivative under 4.2.24–54

One analysed nominal frame can have several candidate readings. The same
source token, case, head and dependency are used throughout a reading.
The result retains the reading, decisive sūtra number in 4.2, source token,
possibly changed base, marked suffix and treatment. Priority never compares
different readings or different occurrences.

Kāśikā, Puṣpā transcription, on 4.2.24–54 (identify *cha ca* by text)
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
Especially 37 on the residual aṇ, 40–41 on kedāra, 45 on the priority
of vuñ over the accent rule and the further restriction to an army name,
47 on displacement of aṇ and añ, 52 on retaining genitive but ending
the collective reading. See also Nyāsa on 38, 44–45 and 48
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.38.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.44.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.48.htm

Scope follows Certified.Associations on the derivative branch. Inputs
supply disambiguated lexical entries, complete final-member analyses,
accent, descent and semantic facts. Time and school readings require
independent comparison evidence, with no unlicensed default on a
missing match. 4.3 is not derived here. Kin stipulations stand outside
both productive headings. No subsequent grading, accent computation,
gender, marker removal, external inflection or supplemental rules.

The priority order below is local to this fragment. Equal-strength grants
are alternatives. This models the explicitly additive choices. Where
several unrelated lexical lists match (e.g. aṅgāra in 38 and 49) we
report both analyses and make no claim to decide that textual overlap.
Conflicting lexical annotations are not checked for historical realism.
-/

namespace Panini.Whole.DeityGroup

open Panini.Certified.Associations

abbrev Answer := Nat × Mark
abbrev Choice := Nat × Answer

/-- The proposition uses the local evidence, independently of enumeration. -/
structure Docket where
  evidence : Nat → Answer → Prop
  entries : List Choice
  agrees : ∀ n a, (n,a) ∈ entries ↔ evidence n a

namespace Docket

def grant {α : Type} (f : Frame) (x : α) (n : Nat)
    {ref : String} {s : Setting α} {p : Plan α} {law : Query α → Prop}
    (cert : RuleExact ref (applyPlan s p) law)
    (_ : ref = "4.2." ++ toString n := by decide) : Docket where
  evidence j a := j = n ∧ law ⟨f,x,a⟩
  entries := (generate s p f x).map (fun a => (n,a))
  agrees := by
    intro j a
    rw [← cert.iff_spec]
    simp [applyPlan, eq_comm (a := n)]
    exact and_comm

def add (d e : Docket) : Docket where
  evidence n a := d.evidence n a ∨ e.evidence n a
  entries := d.entries ++ e.entries
  agrees n a := by rw [List.mem_append, d.agrees, e.agrees]

/-- 28's local plan includes the inherited gha already supplied by 27.
Keep only the added cha under 28 so that each grant has its own origin. -/
def addedCha (d : Docket) : Docket where
  evidence n a := d.evidence n a ∧ a.2.suffix = "cha"
  entries := d.entries.filter fun z => z.2.2.suffix == "cha"
  agrees n a := by simp [d.agrees]

def initial (f : Frame) : Answer :=
  (f.source.token,⟨f.source.stem,"aṇ",.live⟩)

/-- A heading test opens the entire competition, including the regular
proposal. A narrower prescription can change even the initial base. -/
def under {α : Type} (f : Frame) (x : α) (n : Nat)
    {ref : String} {s : Setting α}
    (cert : RuleExact ref (generic s) (Default s)) (d : Docket)
    (_ : ref = "4.2." ++ toString n := by decide) : Docket where
  evidence j a := (Related f (s.row x) ∧ s.meaning x) ∧
    ((j = n ∧ a = initial f) ∨ d.evidence j a)
  entries := if generic s ⟨f,x,initial f⟩ then (n,initial f) :: d.entries else []
  agrees := by
    intro j a
    have h : generic s ⟨f,x,initial f⟩ = true ↔ Related f (s.row x) ∧ s.meaning x := by
      rw [cert.iff_spec]
      simp [Default, Permits, Allows, Attached, initial]
    simp [h, d.agrees]

theorem under_live {α : Type} (f : Frame) (x : α) (n : Nat)
    {ref : String} {s : Setting α}
    (cert : RuleExact ref (generic s) (Default s)) (d : Docket)
    (h : ref = "4.2." ++ toString n) :
    (∃ j a, (under f x n cert d h).evidence j a) ↔ Related f (s.row x) ∧ s.meaning x := by
  constructor
  · rintro ⟨_,_,e,_⟩
    exact e
  · exact fun e => ⟨n,initial f,e,.inl ⟨rfl,rfl⟩⟩

end Docket

open Docket
local infixr:60 " +| " => Docket.add

def divine (f : Frame) (x : Religion) : Docket :=
  under f x 24 exactDeity (
    grant f x 25 exactKa +|
    grant f x 26 exactSukra +|
    grant f x 27 exactWaterGha +|
    (grant f x 28 exactWaterCha).addedCha +|
    grant f x 29 exactMahendra +|
    grant f x 30 exactSoma +|
    grant f x 31 exactFourGods +|
    grant f x 32 exactSixGods +|
    grant f x 33 exactAgni +|
    grant f x 35 exactTwoGods)

def collective (f : Frame) (g : Group) : Docket :=
  under f g 37 exactCollection (
    grant f g 38 exactAlms +|
    grant f g 39 exactLineage +|
    grant f g 40 exactField +|
    grant f g 41 exactArmour +|
    grant f g 42 exactStudents +|
    grant f g 43 exactPeople +|
    grant f g 44 exactInitialLow +|
    grant f g 45 exactKhandika +|
    grant f g 47 exactInanimate +|
    grant f g 48 exactHairHorse +|
    grant f g 49 exactPasa +|
    grant f g 50 exactThree +|
    grant f g 51 exactOrdered)

def territorial (f : Frame) (r : Region) : Docket :=
  under f r 52 exactTerritory (grant f r 53 exactRulers +| grant f r 54 exactRegions)

/-- The sources of the competing interpretations are supplied together.
The comparison readings are distinguished by semantic facts. -/
inductive Reading where
  | worship (t : Temporal)
  | kin (x : Family)
  | members (g : Group)
  | holders (r : Region)

def proposals (f : Frame) : Reading → Docket
  | .worship t => if t.reading == .particularInterval then grant f t 34 exactDivineTime
      else divine f t.relation
  | .kin x => grant f x 36 exactKin
  | .members g => if g.school then grant f g 46 exactSchool else collective f g
  | .holders r => territorial f r

/-- Admissibility before affix selection. In particular an alleged family
relationship must actually join the people and have one of the three kinds. -/
def Ground (f : Frame) : Reading → Prop
  | .worship t => Related f 0 ∧ Devata t.relation ∧
      (t.reading = .particularInterval →
        ∃ s, Parallel .occurringIn t.parallels f.source.stem s)
  | .kin x => Related f 5 ∧ x.parent ≠ x.relative ∧
      (f.source.stem = "pitṛ" ∨ f.source.stem = "mātṛ") ∧
      ∃ r, (x.parent,x.relative,r) ∈ x.links ∧ r ≠ Kin.other
  | .members g => Related f 5 ∧ g.denotes = .aggregate ∧ g.sourceRole = .member ∧
      (g.school = true → ∃ s, Parallel .schoolPractice g.parallels f.source.stem s)
  | .holders r => Related f 5 ∧ r.domain = .settlements ∧ r.sourceReferent ∈ r.possessors

private theorem kin_ground (f : Frame) (x : Family) :
    (∃ j a, (grant f x 36 exactKin).evidence j a) ↔ Ground f (.kin x) := by
  constructor
  · rintro ⟨_,_,_,hf,hp,_,r,hr,hm⟩
    refine ⟨hf,hp,hm.elim (fun h => .inl h.1) (fun h => .inr h.1),r,hr,?_⟩
    rintro rfl
    simp [Stipulation] at hm
  · rintro ⟨hf,hp,hk,r,hr,hn⟩
    have p : ∃ m, Stipulation f.source.stem r m := by
      rcases hk with h|h <;> cases r <;> simp [Stipulation,h] at hn ⊢
    obtain ⟨m,hm⟩ := p
    exact ⟨36,(f.source.token,m),rfl,hf,hp,rfl,r,hr,hm⟩

theorem grounded (f : Frame) (r : Reading) :
    (∃ j a, (proposals f r).evidence j a) ↔ Ground f r := by
  cases r with
  | kin x => exact kin_ground f x
  | holders x =>
    unfold proposals territorial
    rw [under_live]
    rfl
  | worship t =>
    by_cases ht : t.reading = .particularInterval
    · simp only [proposals, beq_iff_eq, ht, if_true, Ground, true_implies]
      constructor
      · rintro ⟨_,a,_,hf,⟨hd,_⟩,_,_,_,hp⟩
        exact ⟨hf,hd,a.2.suffix,hp⟩
      · rintro ⟨hf,hd,s,hp⟩
        exact ⟨34,(f.source.token,⟨f.source.stem,s,.live⟩),rfl,hf,⟨hd,ht⟩,rfl,rfl,rfl,hp⟩
    · simp only [proposals, beq_iff_eq, ht, if_false, divine, under_live, Ground,
        false_implies, and_true]
      rfl
  | members g =>
    cases hs : g.school with
    | false =>
      simp only [proposals, hs, Bool.false_eq_true, if_false, collective, under_live,
        Ground, false_implies, and_true]
      rfl
    | true =>
      simp only [proposals, hs, if_true, Ground, true_implies]
      constructor
      · rintro ⟨_,a,_,hf,⟨hg,hm⟩,_,_,_,hp,_⟩
        exact ⟨hf,hg,hm,a.2.suffix,hp⟩
      · rintro ⟨hf,hg,hm,s,hp⟩
        exact ⟨46,(f.source.token,⟨f.source.stem,s,.live⟩),rfl,hf,⟨hg,hm⟩,rfl,rfl,rfl,hp,hs⟩

/-- Within each reading, ordinary aṇ is residual. Initial anudātta
defeats it but loses to descent vuñ and inanimate ṭhak. More narrowly
listed grants, including the explicit reintroduction of aṇ, take priority
over those classes. 48 already includes the two *different* restorations
for hair and horses. Its pair is kept together. -/
def strength : Nat → Nat
  | 24 | 37 | 52 => 0
  | 44 => 1
  | 39 | 47 => 2
  | _ => 3

/-- Independent criterion. A stronger ground blocks the weaker one even
if its candidate changes the base or offers a different suffix. -/
def Wins (d : Docket) (n : Nat) (a : Answer) : Prop :=
  d.evidence n a ∧ ∀ m b, d.evidence m b → strength m ≤ strength n

def choose (cs : List Choice) : List Choice :=
  cs.filter fun c => cs.all fun u => decide (strength u.1 ≤ strength c.1)

theorem chosen (d : Docket) (n : Nat) (a : Answer) :
    (n,a) ∈ choose d.entries ↔ Wins d n a := by
  simp only [choose,List.mem_filter,List.all_eq_true,Prod.forall,decide_eq_true_eq,
    d.agrees,Wins]

private theorem best (c : Choice) (cs : List Choice) :
    ∃ b ∈ c :: cs, ∀ a ∈ c :: cs, strength a.1 ≤ strength b.1 := by
  induction cs generalizing c with
  | nil => exact ⟨c,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨b,hb,top⟩ := ih x
    by_cases h : strength b.1 ≤ strength c.1
    · refine ⟨c,by simp,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact Nat.le_refl _
      · exact Nat.le_trans (top a ha) h
    · refine ⟨b,List.mem_cons_of_mem c hb,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact Nat.le_of_lt (Nat.lt_of_not_ge h)
      · exact top a ha

theorem survives (d : Docket) :
    (∃ j a, d.evidence j a) ↔ ∃ j a, Wins d j a := by
  constructor
  · rintro ⟨j,a,h⟩
    have present := (d.agrees j a).mpr h
    cases e : d.entries with
    | nil => simp [e] at present
    | cons x xs =>
      obtain ⟨⟨n,y⟩,hy,bound⟩ := best x xs
      rw [← e] at hy bound
      exact ⟨n,y,(d.agrees n y).mp hy,fun m b hb => bound (m,b) ((d.agrees m b).mpr hb)⟩
  · rintro ⟨j,a,h,_⟩
    exact ⟨j,a,h⟩

/-- Every grounded interpretation remains productive after competition,
including the cases in which the regular proposal is suppressed. -/
def resolve : Pass (Frame × Reading) Nat Answer where
  accepts i := Ground i.1 i.2
  allows i := Wins (proposals i.1 i.2)
  run i := choose (proposals i.1 i.2).entries
  checked i := chosen (proposals i.1 i.2)
  progress i := (grounded i.1 i.2).symm.trans (survives _)

structure Request where
  frame : Frame
  readings : List Reading

/-- All searches traverse finite lists. In a docket with k grants,
selection applies at most k² comparisons. In particular an arbitrary
number of terminal analyses or independent interpretations needs no fuel. -/
def derive : Pass Request (Reading × Nat) Answer where
  accepts i := ∃ r ∈ i.readings, Ground i.frame r
  allows i t a := t.1 ∈ i.readings ∧ Wins (proposals i.frame t.1) t.2 a
  run i := i.readings.flatMap fun r =>
    (resolve.run (i.frame,r)).map fun c => ((r,c.1),c.2)
  checked := by
    rintro i ⟨r,n⟩ ⟨u,m⟩
    simp only [List.mem_flatMap,List.mem_map,Prod.exists,Prod.mk.injEq,resolve.checked]
    constructor
    · rintro ⟨_,h,_,_,_,v,⟨rfl,rfl⟩,rfl,rfl⟩
      exact ⟨h,v⟩
    · rintro ⟨h,v⟩
      exact ⟨r,h,n,u,m,v,⟨rfl,rfl⟩,rfl,rfl⟩
  progress := by
    intro i
    constructor
    · rintro ⟨r,hr,h⟩
      obtain ⟨n,a,v⟩ := (resolve.progress (i.frame,r)).mp h
      exact ⟨(r,n),a,hr,v⟩
    · rintro ⟨⟨r,n⟩,a,hr,v⟩
      exact ⟨r,hr,(resolve.progress (i.frame,r)).mpr ⟨n,a,v⟩⟩

-- connects: Panini.Certified.Associations | Panini.Whole.Pass | effective | Compete marked derivatives separately for each grounded reading of the same analysed source, retaining every winning proposal and its origin.
theorem effective (i : Request) (a : Answer) :
    a ∈ derive.outputs i ↔ ∃ r ∈ i.readings, Ground i.frame r ∧
      ∃ n, (proposals i.frame r).evidence n a ∧
        ∀ m b, (proposals i.frame r).evidence m b → strength m ≤ strength n := by
  rw [derive.realizes]
  constructor
  · rintro ⟨⟨r,n⟩,hr,h⟩
    exact ⟨r,hr,(resolve.progress (i.frame,r)).mpr ⟨n,a,h⟩,n,h⟩
  · rintro ⟨r,hr,_,n,h⟩
    exact ⟨(r,n),hr,h⟩

theorem no_stuck_reading (i : Request) (r : Reading) (hr : r ∈ i.readings) :
    Ground i.frame r ↔ ∃ n a, ((r,n),a) ∈ derive.run i := by
  rw [← show resolve.accepts (i.frame,r) = Ground i.frame r from rfl, resolve.progress]
  simp only [derive.checked]
  constructor
  · rintro ⟨n,a,h⟩
    exact ⟨n,a,hr,h⟩
  · rintro ⟨n,a,_,h⟩
    exact ⟨n,a,h⟩

/-- Overlapping proposed meanings cannot make one suP occurrence
simultaneously support deity and collective constructions. -/
theorem incompatible (f : Frame) (t : Temporal) (g : Group)
    (h : Ground f (.worship t)) : ¬Ground f (.members g) := by
  intro hg
  obtain ⟨i,hi,_,ui⟩ := h.1.2.2.2
  obtain ⟨j,hj,lj,_⟩ := hg.1.2.2.2
  rw [hi] at hj
  cases hj
  change i.val < 3 * 0 + 3 at ui
  change 3 * 5 ≤ i.val at lj
  omega

/-- A trace count bound allowing arbitrary repeated evidence. -/
theorem bound (i : Request) :
    (derive.run i).length ≤
      (i.readings.flatMap fun r => (proposals i.frame r).entries).length := by
  change (i.readings.flatMap (fun r => (resolve.run (i.frame,r)).map
    (fun c => ((r,c.1),c.2)))).length ≤ _
  induction i.readings with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map]
    exact Nat.add_le_add (List.length_filter_le _ _) ih

def alliance (army : Bool) (rest : List Pitch) : Group :=
  { denotes := .aggregate, sourceRole := .member, armyName := army,
    pitches := .low :: rest, terminals := [⟨"mālava",{descent := .laterDescendant}⟩] }

/-- The first syllable is low in both cases and the final member is
a descent name in both cases. 39 blocks 44 until the army sense of
45 blocks 39. This works at any position with any further accents. -/
theorem army_switch (f : Frame) (key : f.source.stem = "kṣudrakamālava")
    (rel : Related f 5) (army : Bool) (rest : List Pitch) :
    resolve.run (f,.members (alliance army rest)) =
      [(if army then 45 else 39, f.source.token,
        ⟨"kṣudrakamālava",if army then "añ" else "vuñ",.live⟩)] := by
  let g := alliance army rest
  have top : generic community ⟨f,g,initial f⟩ = true :=
    (exactCollection.iff_spec _).mpr
      ⟨rel,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  have linkedCase : linked f (community.row g) = true := (linked_iff f 5).mpr rel
  have opens : community.test g = true := rfl
  change choose (collective f g).entries = _
  simp only [collective,under,top,if_true]
  simp only [add,grant,generate,linkedCase,opens,Bool.and_self,if_true,key,initial]
  cases army <;> rfl

private def pair (k : String) (c : Fin 21) : Frame :=
  ⟨⟨1,k,.sup c⟩,2,[1,2],[(1,2)]⟩

private def offering : Reading :=
  .worship ⟨⟨.recipient,.sacrifice⟩,.nonTemporal,⟨0,[]⟩⟩

private def group : Group :=
  {denotes := .aggregate, sourceRole := .member}

private def physical : Group := {group with sentient := false}

/- A base replacement can defeat a candidate with the very same suffix. -/
example : resolve.run (pair "ka" 0,offering) =
    [(25,1,⟨"ki","aṇ",.live⟩)] := by decide

example : resolve.run (pair "aponapāt" 0,offering) =
    [(27,1,⟨"aponaptṛ","gha",.live⟩),(28,1,⟨"aponaptṛ","cha",.live⟩)] := by decide

example : resolve.run (pair "mahendra" 0,offering) =
    [(29,1,⟨"mahendra","gha",.live⟩),(29,1,⟨"mahendra","aṇ",.live⟩),
     (29,1,⟨"mahendra","cha",.live⟩)] := by decide

example : resolve.run (pair "kedāra" 17,.members physical) =
    [(40,1,⟨"kedāra","yañ",.live⟩),(40,1,⟨"kedāra","vuñ",.live⟩),
     (41,1,⟨"kedāra","ṭhañ",.live⟩)] := by decide

example : resolve.run (pair "bhikṣā" 17,.members {physical with pitches := [.low,.high]}) =
    [(38,1,⟨"bhikṣā","aṇ",.live⟩)] := by decide

example : resolve.run (pair "keśa" 17,.members physical) =
    [(48,1,⟨"keśa","yañ",.live⟩),(48,1,⟨"keśa","ṭhak",.live⟩)] := by decide

example : resolve.run (pair "aśva" 17,.members group) =
    [(48,1,⟨"aśva","cha",.live⟩),(48,1,⟨"aśva","aṇ",.live⟩)] := by decide

/- The very same genitive can have a membership or a territorial
reading. A high-ranking vuñ on one must not suppress aṇ on the other. -/
example : derive.outputs ⟨pair "uṣṭra" 17,
    [.members group, .holders ⟨.settlements,[3],3,[]⟩,offering]⟩ =
    [(1,⟨"uṣṭra","vuñ",.live⟩),(1,⟨"uṣṭra","aṇ",.live⟩)] := by decide

/- Genitive parenthood and nominative divine Fathers are distinct. -/
private def uncle : Reading := .kin ⟨3,4,[(3,4,.brother)]⟩

example : derive.outputs ⟨pair "pitṛ" 2,[uncle,offering]⟩ =
    [(1,⟨"pitṛ","yat",.live⟩)] := by decide
example : derive.outputs ⟨pair "pitṛ" 15,[uncle,offering]⟩ =
    [(1,⟨"pitṛ","vyat",.stipulated "pitṛvya"⟩)] := by decide

private def month (conditions : Nat) : Reading :=
  .worship ⟨⟨.recipient,.sacrifice⟩,.particularInterval,
    ⟨conditions,[⟨.occurringIn,"māsa",7,"ṭhañ"⟩,⟨.schoolPractice,"māsa",8,"vuñ"⟩]⟩⟩

example : resolve.run (pair "māsa" 0,month 7) =
    [(34,1,⟨"māsa","ṭhañ",.live⟩)] := by decide
example : resolve.run (pair "māsa" 0,month 8) = [] := by decide
example : resolve.run (pair "agni" 17,offering) = [] := by decide
example : resolve.run ({pair "agni" 0 with dependencies := []},offering) = [] := by decide
example : resolve.run (pair "kedāra" 17,.members {physical with sourceRole := .owner}) =
    [] := by decide
example : resolve.run (pair "kaṭha" 17,.members {group with school := true}) =
    [] := by decide

end Panini.Whole.DeityGroup
