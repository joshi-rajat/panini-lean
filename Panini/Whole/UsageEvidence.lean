import Panini.Whole.KitBlock
import Panini.Whole.SchoolPlace
import Panini.Whole.Attachment

/-!
# Evidence and competing analyses in 1.2

The questions below are local to their respective domains. In particular,
the evidence of a name in use is distinct from the motivation conveyed
by the name. A grammar can authorize a direct account even without a
recorded counterexample to the necessity of the proposed connection.
We follow the readings and examples in Certified.UsageLimits (§§55–57,
72), Certified.WordIdentity and Whole.SchoolPlace. Attestations are
positive and situations complete for the links tested. Context and sense
keys in a judgment are supplied by the analysis.
-/

namespace Panini.Whole.UsageEvidence

open Certified.UsageLimits

/-! ## Which direct accounts have independent counterevidence?

Recover the proposed connection from the same place derivation. The
question reported here is the intersection of two tests. It is stricter
than simply accepting a conventional name. Silence never counts as an
attestation, and a homonymous place cannot provide the counterexample. -/

def challenged (q : SchoolPlace.Request) (records : List Attestation) :
    List SchoolPlace.Revision :=
  (SchoolPlace.grammar.outputs q).filterMap fun o =>
    match o with
    | .lexical (.direct w,p) =>
      if contradicts ⟨⟨w,q.frame.focus⟩,SchoolPlace.motivation q,records⟩ then
        some (.direct w,p)
      else none
    | _ => none

def Counterexample (q : SchoolPlace.Request) (records : List Attestation)
    (z : SchoolPlace.Revision) : Prop :=
  SchoolPlace.Qualified q ∧ q.site.feature ≠ .river ∧ SchoolPlace.Mandatory q ∧
  SchoolPlace.Registered q z ∧
  ¬∃ u, accommodates records u ∧
    predictsNonUse (SchoolPlace.name q) (SchoolPlace.motivation q) u

-- connects: Panini.Whole.SchoolPlace | Panini.Certified.UsageLimits | challenged_iff | The focus and motivation of the displaced place derivation identify which actual uses contradict it.
theorem challenged_iff (q : SchoolPlace.Request) (records : List Attestation)
    (z : SchoolPlace.Revision) : z ∈ challenged q records ↔ Counterexample q records z := by
  rw [challenged,List.mem_filterMap]
  constructor
  · rintro ⟨o,h,e⟩
    cases o with
    | provisional => contradiction
    | lexical v =>
      obtain ⟨hq,nr,m,k⟩ := (SchoolPlace.lexical_iff q v).mp h
      obtain ⟨hu,hs,f,hf,rfl⟩ := k
      change (if contradicts ⟨SchoolPlace.name q,SchoolPlace.motivation q,records⟩
          then some _ else none) = some z at e
      split at e
      · rename_i a
        cases e
        exact ⟨hq,nr,m,⟨hu,hs,f,hf,rfl⟩,(exactNonUse.iff_spec _).mp a⟩
      · contradiction
  · rintro ⟨hq,nr,m,k,h⟩
    refine ⟨.lexical z,(SchoolPlace.lexical_iff q z).mpr ⟨hq,nr,m,k⟩,?_⟩
    obtain ⟨_,_,f,_,rfl⟩ := k
    change (if contradicts ⟨SchoolPlace.name q,SchoolPlace.motivation q,records⟩
        then some _ else none) = _
    rw [if_pos ((exactNonUse.iff_spec ⟨SchoolPlace.name q,SchoolPlace.motivation q,records⟩).mpr h)]

private def pancala : SchoolPlace.Request where
  frame := ⟨⟨1,"paYcAla",.sup 17⟩,2,[1,2],[(1,2)]⟩
  site := {ground := .resident,feature := .janapada,names := ["paYcAla"]}
  citation := "paYcAla"
  register := [(⟨"paYcAla",2⟩,⟨.masculine,.plural⟩)]

theorem district_controls :
    let n := SchoolPlace.name pancala
    let m := SchoolPlace.motivation pancala
    challenged pancala [⟨[(3,m)],[n]⟩] =
      [(.direct "paYcAla",.lexical ⟨.masculine,.plural⟩)] ∧
    challenged pancala [⟨[(2,m)],[n]⟩,⟨[],[]⟩] = [] ∧
    challenged pancala [⟨[],[⟨n.sound,3⟩]⟩] = [] ∧
    challenged {pancala with conveyed := [m]} [⟨[],[n]⟩] = [] := by decide

/-! ## Mixed dossiers

A revision is attempted only if it has a target. The resulting finite
dossier is checked against two lists of actual warrants. Missing evidence
means insufficient support for this reading in these lists. No conclusion
about the falsity of the judgment follows. -/

def advance (a : Argument) (r : Requirements) : Requirements :=
  let s := revise a r
  if checkRevision a ⟨r,s⟩ then s else r

def redirect (P : Matter → Prop) (u g : Evidence) : Evidence :=
  fun j => (P j.topic → u j) ∧ (¬P j.topic → g j)

private theorem advance_iff (a : Argument) (P : Matter → Prop)
    (target : ∀ m, concerns a m = true ↔ P m)
    (rule : ∀ q, checkRevision a q = true ↔ usageAlone P q)
    (r : Requirements) (u g : Evidence) :
    sufficient (advance a r) u g ↔ sufficient r u (redirect P u g) := by
  have self (js : List Judgment) : same js js = true :=
    (same_iff ..).mpr ⟨fun _ h => h,fun _ h => h⟩
  by_cases h : checkRevision a ⟨r,revise a r⟩ = true
  · rw [advance,if_pos h,((rule _).mp h).2 u g]
    simp only [sufficient,redirect,forall_and]
  · have absent : ∀ j ∈ r.stipulated, ¬P j.topic := by
      simpa only [checkRevision,self,Bool.and_true,List.any_eq_true,target,
        not_exists,not_and] using h
    rw [advance,if_neg h]
    exact ⟨fun e => ⟨e.1,fun j m => ⟨fun p => (absent j m p).elim,fun _ => e.2 j m⟩⟩,
      fun e => ⟨e.1,fun j m => (e.2 j m).2 (absent j m)⟩⟩

def prepare (r : Requirements) := advance .extension (advance .composition r)

def Ordinary (m : Matter) := semanticComposition m ∨ ordinaryTimeOrStatus m

theorem prepare_iff (r : Requirements) (u g : Evidence) :
    sufficient (prepare r) u g ↔ sufficient r u (redirect Ordinary u g) := by
  have e := advance_iff .extension ordinaryTimeOrStatus
    (by intro m; cases m <;> simp [concerns,ordinaryTimeOrStatus])
    exactOrdinaryTime.iff_spec
  have c := advance_iff .composition semanticComposition
    (by intro m; cases m <;> simp [concerns,semanticComposition])
    exactOrdinaryMeaning.iff_spec
  rw [prepare,e,c]
  apply and_congr_right'
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  unfold redirect Ordinary
  by_cases a : semanticComposition j.topic <;> by_cases b : ordinaryTimeOrStatus j.topic <;>
    simp [a,b]

def supported (r : Requirements) (usage teaching : List Judgment) : Bool :=
  let s := prepare r
  s.ordinary.all usage.contains && s.stipulated.all teaching.contains

def Supported (r : Requirements) (usage teaching : List Judgment) : Prop :=
  (∀ j ∈ r.ordinary, j ∈ usage) ∧
  (∀ j ∈ r.stipulated, Ordinary j.topic → j ∈ usage) ∧
  (∀ j ∈ r.stipulated, ¬Ordinary j.topic → j ∈ teaching)

theorem supported_iff (r : Requirements) (usage teaching : List Judgment) :
    supported r usage teaching = true ↔ Supported r usage teaching := by
  simp only [supported,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  change sufficient (prepare r) (· ∈ usage) (· ∈ teaching) ↔ _
  rw [prepare_iff]
  simp only [Supported,sufficient,redirect,forall_and]

theorem mixed_controls :
    let m : Judgment := ⟨.compoundMeaning "puruṣa" ["rājan"],0,1⟩
    let t : Judgment := ⟨.timeSense "adya",2,3⟩
    let p : Judgment := ⟨.technicalDesignation "upasarjana",4,5⟩
    let r : Requirements := ⟨[],[t,p,m]⟩
    supported r [m,t] [p] = true ∧
    supported r [m,t,p] [] = false ∧
    supported r [m] [t,p] = false ∧
    supported r [t,{m with reading := 2}] [m,p] = false ∧
    supported ⟨[],[p]⟩ [] [p] = true := by decide

/-! ## Joint expression and the surviving slot

We restrict attention to ordinary distributive counts of distinct,
disjoint occurrences. Count one referent per occurrence except that
animal records state their own positive multiplicities. No samāhāra or
exceptional number treatment. Only the technical suP is returned. Its
column is checked against the whole reference before deletion, its case
against the winning occurrence. Gender realization for pronouns remains
outside this step. -/

open Batch.B063 (Case Count sup)

def ending (slot : Case × Count) := Nominal.notationOf (Nominal.recorded slot.1 slot.2)

theorem ending_eq (slot : Case × Count) : ending slot = sup slot.1 slot.2 :=
  (Nominal.recitations _ _).2.1

structure Pronouns where
  mode : Intent
  first : Member
  second : Member
  rest : List Member := []

def Pronouns.all (x : Pronouns) := x.first :: x.second :: x.rest

def pronouns (x : Pronouns) : List (Member × String) :=
  if decide (x.all.map Member.occurrence).Nodup &&
      Nominal.acceptsNumber x.first.slot.1 x.all.length x.first.slot.2 then
    (x.all.filter fun t => choose ⟨x.mode,x.first,x.second,x.rest,[t]⟩).map
      fun t => (t,ending t.slot)
  else []

def Winner (x : Pronouns) (t : Member) (s : String) : Prop :=
  (x.all.map Member.occurrence).Nodup ∧ Nominal.Numbered x.all.length x.first.slot.2 ∧
  x.mode = .joint ∧ (∀ y ∈ x.all, ∀ z ∈ x.all, y.slot = z.slot) ∧
  t ∈ x.all ∧ t.usage = .main ∧ Unbeaten x.all t.citation ∧
  s = sup x.first.slot.1 x.first.slot.2

-- connects: Panini.Certified.UsageLimits | Panini.Whole.Attachment | pronouns_iff | Ties survive as distinct occurrences, each carrying the common ending even if the first occurrence loses.
theorem pronouns_iff (x : Pronouns) (t : Member) (s : String) :
    (t,s) ∈ pronouns x ↔ Winner x t s := by
  rw [pronouns,List.mem_ite_nil_right,Bool.and_eq_true,decide_eq_true_eq,
    Nominal.number_iff,List.mem_map]
  simp only [List.mem_filter,exactTyadadi.iff_spec,survivorSpec,Prod.mk.injEq,
    List.cons.injEq,and_true]
  constructor
  · rintro ⟨⟨d,n⟩,a,⟨m,i,c,b,_,u,h,rfl⟩,rfl,rfl⟩
    have slot := c _ m x.first (by simp [Mention.members])
    exact ⟨d,n,i,c,m,u,h,by rw [ending_eq,slot]⟩
  · rintro ⟨d,n,i,c,m,u,h,e⟩
    refine ⟨⟨d,n⟩,t,⟨m,i,c,t,m,u,h,rfl⟩,rfl,?_⟩
    rw [ending_eq,c t m x.first (by simp [Pronouns.all]),e]

/-- Recover a lexical entry with the marker, rather than treating a
spoken homophone as sufficient for the vṛddha designation. -/
-- connects: Panini.Certified.UsageLimits | Panini.Certified.Technical | lexical_entry | Every surviving full citation decodes in the underlying tyadādi inventory despite its different order.
theorem lexical_entry {x : Pronouns} {t : Member} {s : String}
    (h : (t,s) ∈ pronouns x) : Certified.Technical.pronounSpec t.citation := by
  obtain ⟨_,_,_,_,_,_,⟨l,r,e,_⟩,_⟩ := (pronouns_iff ..).mp h
  apply (Certified.Technical.exactTyadadi.iff_spec _).mp
  rw [Certified.Technical.pronounRun,List.contains_iff_mem,← recitation_inventory.mem_iff,e]
  simp

theorem rank_controls :
    let a : Member := ⟨0,Batch.B004.honorific,.main,.nom,.du⟩
    let b : Member := ⟨1,Batch.B004.bare "kim",.main,.nom,.du⟩
    let c := {b with occurrence := 0}
    pronouns ⟨.joint,a,b,[]⟩ = [(b,"au")] ∧
    pronouns ⟨.joint,b,a,[]⟩ = [(b,"au")] ∧
    pronouns ⟨.joint,a,{b with usage := .subordinate},[]⟩ = [(a,"au")] ∧
    pronouns ⟨.joint,c,b,[]⟩ = [(c,"au"),(b,"au")] ∧
    pronouns ⟨.joint,a,c,[]⟩ = [] ∧
    pronouns ⟨.joint,a,b,[c]⟩ = [] := by decide +kernel

/-! ## Other joint expressions

As in WordIdentity the kin keys identify actual lexical items. Kin
pairs and their unreduced coordination are tested separately from
nonkin derivational contrasts. We consider the feminine gotra case
and the masculine/feminine contrast here. The ordinary generation and
mixed neuter cases have their own passes in PairSurvivor and
FamilySurvivor. We assume faithful analyses of the words, their
lineage and animal records. The output retains the actual occurrence,
with a separate instruction for masculine treatment when required.
There is no claim about the internal order of an unreduced dvandva. -/

open Certified.WordIdentity

structure Grouping where
  mode : Certified.Retention.Intent
  first : Item
  second : Item
  rest : List Item := []

def Grouping.all (x : Grouping) := x.first :: x.second :: x.rest
def Grouping.ask (x : Grouping) (kept : List Item) : Joint :=
  ⟨x.mode,x.first,x.second,x.rest,kept,x.first.slot.2⟩

def individuals (t : Item) := (t.animal.map Animal.individuals).getD 1
def population (x : Grouping) := (x.all.map individuals).sum

def valid (x : Grouping) : Bool :=
  decide (x.all.map Item.index).Nodup && x.all.all (fun t => 0 < individuals t) &&
    Nominal.acceptsNumber x.first.slot.1 (population x) x.first.slot.2

def Counted (x : Grouping) : Prop :=
  (x.all.map Item.index).Nodup ∧ (∀ t ∈ x.all, 0 < individuals t) ∧
    Nominal.Numbered (population x) x.first.slot.2

theorem valid_iff (x : Grouping) : valid x = true ↔ Counted x := by
  simp [valid,Counted,List.all_eq_true,Nominal.number_iff,and_assoc]

/-- Compute the override once for the entire group. Testing domestic
on the proposed survivor alone would also allow masculine results. -/
def hasHerd (x : Grouping) := x.all.any fun t => domestic (x.ask [t])

theorem hasHerd_iff (x : Grouping) (ys : List Item) :
    hasHerd x = true ↔ Herd (x.ask ys) := by
  simp only [hasHerd,List.any_eq_true,exactDomestic.iff_spec,domesticSpec]
  constructor
  · rintro ⟨_,_,h,_⟩
    exact h
  · intro h
    obtain ⟨y,m,g,l,e⟩ := h.1.2.2.2.1
    have f : g = .fem := by simpa using l
    exact ⟨y,m,h,y,m,e.trans (congrArg some f),rfl⟩

abbrev Proposal := List Item × Option Gender

def ordinary (x : Grouping) (ys : List Item) (override : Bool) : Bool :=
  let q := x.ask ys
  siblings q || kinChoice .father .mother true q ||
    (x.all.all (fun t => t.kin == .other) &&
      (if override then domestic q else masculine q))

def test (x : Grouping) (override : Bool) (r : Proposal) : Bool :=
  match r.2 with
  | none => ordinary x r.1 override
  | some g => x.all.all (fun t => t.kin == .other) && treat ⟨x.ask r.1,g⟩

def Nonkin (x : Grouping) := ∀ t ∈ x.all, t.kin = .other

def Regular (x : Grouping) (ys : List Item) : Prop :=
  let q := x.ask ys
  siblingsSpec q ∨ KinOption .father .mother q ∨
    (Nonkin x ∧ (domesticSpec q ∨ (¬Herd q ∧ masculineSpec q)))

def Retained (x : Grouping) (r : Proposal) : Prop :=
  (r.2 = none ∧ Regular x r.1) ∨
  (Nonkin x ∧ Family (x.ask r.1) ∧
    Survives (x.ask r.1) (fun t => grade t = some true ∧ t.gender = some .fem)
      x.first.slot.2 ∧ r.2 = some .masc)

private theorem ordinary_iff (x : Grouping) (ys : List Item) :
    ordinary x ys (hasHerd x) = true ↔ Regular x ys := by
  by_cases h : hasHerd x = true
  · have herd := (hasHerd_iff x ys).mp h
    simp [ordinary,h,exactSiblings.iff_spec,exactParents.iff_spec,
      exactDomestic.iff_spec,Regular,Nonkin,herd,List.all_eq_true,or_assoc]
  · have nh := mt (hasHerd_iff x ys).mpr h
    simp [ordinary,h,exactSiblings.iff_spec,exactParents.iff_spec,
      exactMasculine.iff_spec,Regular,Nonkin,domesticSpec,nh,List.all_eq_true,or_assoc]

theorem test_iff (x : Grouping) (r : Proposal) :
    test x (hasHerd x) r = true ↔ Retained x r := by
  obtain ⟨ys,_|g⟩ := r
  · simp [test,ordinary_iff,Retained]
  · simp [test,exactTreatment.iff_spec,treatSpec,Retained,Nonkin,List.all_eq_true,Grouping.ask]

def trials (x : Grouping) : List Proposal :=
  (x.all,none) :: (x.all.map fun t => ([t],none)) ++ (x.all.map fun t => ([t],some .masc))

private theorem singleton_trial {x : Grouping} {ys : List Item} {p : Item → Prop}
    (h : Survives (x.ask ys) p x.first.slot.2) :
    ∀ g ∈ [none,some Gender.masc], (ys,g) ∈ trials x := by
  obtain ⟨t,m,_,e⟩ := h
  have eq : ys = [t] := congrArg Prod.fst e
  change t ∈ x.all at m
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl <;> simp [trials,eq,m]

private theorem regular_trial (x : Grouping) (ys : List Item) (h : Regular x ys) :
    (ys,none) ∈ trials x := by
  rcases h with (⟨_,_,a⟩|⟨_,_,a⟩)|⟨_,_,a|a⟩|⟨_,⟨_,a⟩|⟨_,_,a⟩⟩
  · exact singleton_trial a none (by simp)
  · exact singleton_trial a none (by simp)
  · have e : ys = x.all := congrArg Prod.fst a
    simp [trials,e]
  · exact singleton_trial a none (by simp)
  · exact singleton_trial a none (by simp)
  · exact singleton_trial a none (by simp)

private theorem exhaustive (x : Grouping) (r : Proposal) (h : Retained x r) :
    r ∈ trials x := by
  obtain ⟨ys,g⟩ := r
  rcases h with ⟨e,k⟩|⟨_,_,k,e⟩
  · change g = none at e
    rw [e]
    exact regular_trial x ys k
  · change g = some .masc at e
    rw [e]
    exact singleton_trial k _ (by simp)

def retain (x : Grouping) : List (Proposal × String) :=
  if valid x then
    let override := hasHerd x
    ((trials x).filter (test x override)).map fun r => (r,ending x.first.slot)
  else []

-- connects: Panini.Certified.WordIdentity | Panini.Whole.Attachment | retain_iff | Check the prospective column using all individuals, then preserve it across the competing reductions and intact parent option.
theorem retain_iff (x : Grouping) (r : Proposal) (s : String) :
    (r,s) ∈ retain x ↔ Counted x ∧ Retained x r ∧ s = sup x.first.slot.1 x.first.slot.2 := by
  simp only [retain,List.mem_ite_nil_right,valid_iff,List.mem_map,List.mem_filter,
    Prod.mk.injEq,test_iff,ending_eq]
  constructor
  · rintro ⟨h,r,⟨_,k⟩,rfl,e⟩
    exact ⟨h,k,e.symm⟩
  · rintro ⟨h,k,rfl⟩
    exact ⟨h,r,⟨exhaustive x r k,k⟩,rfl,rfl⟩

private theorem noPair {x : Grouping} (k : Nonkin x) (ys : List Item)
    (a b : Kin) (ne : a ≠ .other) : ¬ Pair (x.ask ys) a b := by
  rintro ⟨⟨t,m,e⟩,_⟩
  exact ne (e.symm.trans (k _ m))

/-- Even a candidate that passes 67 by itself is rejected when 73 can
select a different member. Every eligible female remains available. -/
theorem herd_survivors (x : Grouping) (t : Item) (c : Counted x) (k : Nonkin x)
    (h : Herd (x.ask [])) :
    (([t],none),sup x.first.slot.1 x.first.slot.2) ∈ retain x ↔
      t ∈ x.all ∧ t.gender = some .fem := by
  rw [retain_iff]
  have d : Herd (x.ask [t]) := h
  have b := noPair k [t] .brother .sister (by decide)
  have s := noPair k [t] .son .daughter (by decide)
  have f := noPair k [t] .father .mother (by decide)
  simp only [Retained,Regular,siblingsSpec,KinChoice,KinOption,b,s,f,c,k,d,domesticSpec,
    true_and,and_true,false_and,false_or,or_false,not_true_eq_false,
    reduceCtorEq,and_false]
  constructor
  · rintro ⟨u,m,g,e⟩
    have eq : [t] = [u] := congrArg Prod.fst e
    cases eq
    exact ⟨m,g⟩
  · rintro ⟨m,g⟩
    exact ⟨t,m,g,rfl⟩

private def cattle (i n : Nat) (g : Gender) (young : Bool := false) : Item :=
  {index := i,stem := "go",basis := "go",slot := (.nom,.pl),gender := some g,
   trace := [.gender g],animal := some ⟨true,young,2,n⟩}

theorem herd_controls :
    let m := cattle 0 1 .masc
    let f := cattle 1 2 .fem
    let young := cattle 1 2 .fem true
    retain ⟨.joint,m,f,[]⟩ = [(([f],none),"jas")] ∧
    retain ⟨.joint,m,young,[]⟩ = [(([m],none),"jas")] ∧
    retain ⟨.joint,m,cattle 1 1 .fem,[]⟩ = [] ∧
    retain ⟨.joint,m,{f with trace := [.gender .fem,.sense 4]},[]⟩ = [] ∧
    retain ⟨.joint,m,{f with slot := (.acc,.pl)},[]⟩ = [] := by
  dsimp only
  repeat' first | apply And.intro | decide +kernel

private def noun (i : Nat) (s : String) (g : Gender) (k : Kin) : Item :=
  {index := i,stem := s,basis := s,slot := (.nom,.du),gender := some g,kin := k}

theorem kin_controls :
    let m := noun 0 "mātṛ" .fem .mother
    let p := noun 1 "pitṛ" .masc .father
    let b := noun 1 "bhrātṛ" .masc .brother
    let s := noun 0 "svasṛ" .fem .sister
    let d := noun 0 "duhitṛ" .fem .daughter
    let a := noun 1 "putra" .masc .son
    retain ⟨.joint,m,p,[]⟩ = [(([m,p],none),"au"),(([p],none),"au")] ∧
    retain ⟨.joint,s,b,[]⟩ = [(([b],none),"au")] ∧
    retain ⟨.joint,a,d,[]⟩ = [(([a],none),"au")] ∧
    retain ⟨.joint,b,d,[]⟩ = [] ∧ retain ⟨.separate,m,p,[]⟩ = [] := by
  dsimp only
  repeat' first | apply And.intro | decide +kernel

theorem senior_controls :
    let g := {noun 1 "gārgī" .fem .other with
      basis := "garga",trace := [.lineage true,.gender .fem]}
    let j := {noun 2 "gārgyāyaṇa" .masc .other with
      basis := "garga",trace := [.lineage false,.gender .masc]}
    retain ⟨.joint,j,g,[]⟩ = [(([g],some .masc),"au")] ∧
    retain ⟨.joint,j,{g with trace := g.trace ++ [.sense 5]},[]⟩ = [] := by decide +kernel

/-! ## What remains of a feminine formation under taddhita-luk?

Follow the Bālamanoramā distinction in WordIdentity §§49–50. Semantic
incidence is recorded on the feminine formation itself. It is independent
of the purely grammatical subordination test for 48. Where the narrow
goṇī or sūcī replacement applies it uses the actual pre-final span.
Elsewhere deletion recovers the recorded base, which need not be that
span. No result means that neither instruction licensed an edit. -/

def Special (s : Stem) : Prop :=
  (s.member = .goni ∨ s.member = .suci) ∧ s.last = ⟨.i,4⟩

def exceptional (s : Stem) := restoreI ⟨s,.replaceI (s.front ++ [⟨.i,2⟩])⟩

def deleted (s : Stem) : Option (List Segment) := do
  let a ← s.feminine
  if erase ⟨s,.luk a.affix a.base⟩ then some a.base else none

def edited (s : Stem) : Option (List Segment) :=
  if exceptional s then some (s.front ++ [⟨.i,2⟩]) else deleted s

def Result (s : Stem) (w : List Segment) : Prop :=
  ∃ a, Affected s a ∧
    ((Special s ∧ w = s.front ++ [⟨.i,2⟩]) ∨ (¬Special s ∧ w = a.base))

private theorem exceptional_iff (s : Stem) :
    exceptional s = true ↔ (∃ a, Affected s a) ∧ Special s := by
  simp [exceptional,exactRestore.iff_spec,restoreSpec,Special]

private theorem deleted_iff (s : Stem) (w : List Segment) :
    deleted s = some w ↔ ∃ a, Affected s a ∧ w = a.base := by
  cases e : s.feminine with
  | none => simp [deleted,e,Affected]
  | some a =>
    simp only [deleted,e,Option.bind_eq_bind,Option.bind]
    split
    · rename_i k
      obtain ⟨b,h,_⟩ := (exactErase.iff_spec _).mp k
      have eq : a = b := Option.some.inj (e.symm.trans h.2.1)
      subst b
      constructor
      · intro p
        exact ⟨a,h,(Option.some.inj p).symm⟩
      · rintro ⟨b,hb,rfl⟩
        rw [Option.some.inj (e.symm.trans hb.2.1)]
    · rename_i k
      constructor
      · intro p
        contradiction
      · rintro ⟨b,hb,_⟩
        have eq := Option.some.inj (e.symm.trans hb.2.1)
        subst b
        exact (k ((exactErase.iff_spec _).mpr ⟨a,hb,rfl⟩)).elim

theorem edited_iff (s : Stem) (w : List Segment) :
    edited s = some w ↔ Result s w := by
  unfold edited
  split
  · rename_i k
    obtain ⟨⟨a,h⟩,sp⟩ := (exceptional_iff s).mp k
    simp [Result,sp,show ∃ a, Affected s a from ⟨a,h⟩,eq_comm]
  · rename_i k
    rw [deleted_iff]
    apply exists_congr
    intro a
    apply and_congr_right
    intro h
    have ns : ¬Special s := fun sp => k ((exceptional_iff s).mpr ⟨⟨a,h⟩,sp⟩)
    simp [ns]

private def basket : Stem :=
  let root := [Segment.mk .p 1,⟨.a,2⟩,⟨.«ñ»,1⟩,⟨.c,1⟩,⟨.a,2⟩,⟨.g,1⟩,⟨.o,4⟩,⟨.«ṇ»,1⟩]
  {stage := .stem,gender := .masc,front := root,last := ⟨.i,4⟩,member := .goni,
   subordinate := true,feminine := some ⟨"ṅīṣ",root ++ [⟨.a,2⟩],true⟩,
   following := some (true,.luk)}

theorem edit_controls :
    deleted basket = some (basket.front ++ [⟨.a,2⟩]) ∧
    edited basket = some (basket.front ++ [⟨.i,2⟩]) ∧
    edited {basket with member := .other} = some (basket.front ++ [⟨.a,2⟩]) ∧
    edited {basket with following := some (true,.lup)} = none ∧
    edited {basket with following := some (false,.luk)} = none := by decide +kernel

/-! ## Effective k at one licensed ktvā or niṣṭhā boundary

Use KitBlock's suffix readings and onset convention. The immediate
root, its pre-assimilation segments, the sense and actual occurrence
of short iṭ come from the analysis. The affix initially has effective
k. Restrict the comparison to 18 and 21–23, assuming no other cause
of loss or restoration (in particular 19–20 and 24–26). Root entries
must agree with their sounds. For pūṅ we derive the two augment
possibilities separately below. No subsequent sandhi is claimed. -/

open Certified

structure Boundary where
  root : Verb
  ending : KitBlock.Ending
  sense : Certified.WordIdentity.Use
  augmented : Bool

def onset (x : Boundary) : Retention.Initial :=
  if x.augmented then .itAugment else .ordinary .t

def question (x : Boundary) (s : Status) : Request :=
  ⟨some x.root,KitBlock.suffix x.ending,onset x,x.sense,s⟩

def defaultLoss (x : Boundary) :=
  Retention.suppress
    {left := [],suffix := KitBlock.suffix x.ending,
     front := onset x,result := .suppressK,markers := [.k]}

def mandatory (x : Boundary) :=
  answer (.ktva :: nistha) purify false (question x .nonKit)

def statuses (x : Boundary) : List Status :=
  [Status.kit,.nonKit].filter fun s =>
    match s with
    | .kit => !mandatory x &&
      (!defaultLoss x || answer [.ktva] (fun r _ => nasal r) true (question x .kit))
    | .nonKit => mandatory x || defaultLoss x ||
      answer nistha action true (question x .nonKit)

def Event (x : Boundary) : Prop :=
  x.root.sapClass = true ∧ EndPair (· = .u) (fun _ => True) x.root ∧
  (x.sense = .event ∨ x.sense = .inception)

def Effective (x : Boundary) : Status → Prop
  | .kit => x.augmented = false ∨ (x.root.entry ≠ .pung ∧
      (x.ending ≠ .ktva ∨ Nasal x.root))
  | .nonKit => x.augmented = true ∧
      (x.root.entry = .pung ∨ x.ending = .ktva ∨ Event x)

private theorem defaultLoss_iff (x : Boundary) :
    defaultLoss x = true ↔ x.augmented = true ∧ x.ending = .ktva := by
  rw [defaultLoss,Retention.exactLoss.iff_spec]
  cases x with
  | mk r ed u i =>
    cases ed <;> cases i <;> simp [Retention.setKtva,onset,KitBlock.suffix]

private theorem mandatory_iff (x : Boundary) :
    mandatory x = true ↔ x.augmented = true ∧ x.root.entry = .pung := by
  rw [mandatory,exactPurify.iff_spec]
  cases x with
  | mk r ed u i =>
    cases ed <;> cases i <;> simp [purifySpec,Nistha,After,question,onset,KitBlock.suffix]

-- connects: Panini.Certified.Retention | Panini.Certified.WordIdentity | statuses_iff | A nasal penult can restore k despite ordinary seṭ ktvā suppression but the bhāva or inception option belongs to niṣṭhā.
theorem statuses_iff (x : Boundary) (s : Status) :
    s ∈ statuses x ↔ Effective x s := by
  cases s with
  | kit =>
    simp only [statuses,List.mem_filter,List.mem_cons,true_or,true_and,Bool.and_eq_true,
      Bool.or_eq_true,Bool.not_eq_true',exactNasal.iff_spec]
    rw [Bool.eq_false_iff,Bool.eq_false_iff]
    simp only [ne_eq,defaultLoss_iff,mandatory_iff]
    cases x with
    | mk r ed u i =>
      cases ed <;> cases i <;>
        simp [BothKtva,Choice,After,question,onset,Effective,KitBlock.suffix]
  | nonKit =>
    simp only [statuses,List.mem_filter,List.mem_cons,true_or,or_true,true_and,Bool.or_eq_true,
      mandatory_iff,defaultLoss_iff,exactAction.iff_spec]
    cases x with
    | mk r ed u i =>
      cases ed <;> cases i <;>
        simp [actionSpec,Nistha,After,question,onset,Effective,Event,KitBlock.suffix]

def suffixText (ed : KitBlock.Ending) (i : Bool) :=
  let bare := 't' :: KitBlock.tail ed
  if i then 'i' :: bare else bare

def proposal (marks : List Char) (ed : KitBlock.Ending) (i : Bool) :
    AugmentChoices.Query where
  root := "pU"
  markers := marks
  onset := 't'
  tail := KitBlock.tail ed
  affix := match ed with
    | .ktva => .ktva
    | .kta => .kta
    | .ktavatu => .ktavatu
  out := suffixText ed i

def purifying (ed : KitBlock.Ending) (i : Bool) : Boundary :=
  ⟨⟨.pung,[.p,.u],false,false⟩,ed,.other,i⟩

/-- The lexical identification is made only on a successful 7.2.51
query. The homophone with ñ receives no decision from this pass. -/
def variants (marks : List Char) (ed : KitBlock.Ending) : List (List Char × Status) :=
  [false,true].flatMap fun i =>
    let q := proposal marks ed i
    if AugmentChoices.pungRun q then
      (statuses (purifying ed i)).map (fun k => (q.out,k))
    else []

private theorem positive (marks : List Char) (ed : KitBlock.Ending) (i : Bool) :
    AugmentChoices.pungRun (proposal marks ed i) = true ↔ 'N' ∈ marks := by
  rw [AugmentChoices.exactPung.iff_spec]
  have val : AugmentChoices.Val 't' := by unfold AugmentChoices.Val; decide
  cases ed <;> cases i <;>
    simp [AugmentChoices.Pung,AugmentChoices.KSite,AugmentChoices.Site,AugmentChoices.Nistha,
      AugmentChoices.Short,AugmentChoices.Bare,val,proposal,suffixText]

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.WordIdentity | variants_iff | The two choices of iṭ on pūṅ lead to opposite effective k statuses without creating any crossed outputs.
theorem variants_iff (marks : List Char) (ed : KitBlock.Ending) (w : List Char) (k : Status) :
    (w,k) ∈ variants marks ed ↔ 'N' ∈ marks ∧
      ((w = 't' :: KitBlock.tail ed ∧ k = .kit) ∨
       (w = 'i' :: 't' :: KitBlock.tail ed ∧ k = .nonKit)) := by
  simp only [variants,List.flatMap_cons,List.flatMap_nil,List.mem_append,
    List.mem_ite_nil_right,positive,List.mem_map,statuses_iff,Prod.mk.injEq]
  cases k <;> simp [Effective,purifying,proposal,suffixText,eq_comm]

theorem augment_controls :
    variants ['N'] .ktva = [("tvA".toList,.kit),("itvA".toList,.nonKit)] ∧
    variants ['N'] .kta = [("ta".toList,.kit),("ita".toList,.nonKit)] ∧
    variants ['Y'] .ktavatu = [] := by decide +kernel

theorem action_controls :
    let dyut : Verb := ⟨.other,[.d,.y,.u,.t],false,true⟩
    let gunph : Verb := ⟨.other,[.g,.u,.n,.ph],false,false⟩
    statuses ⟨dyut,.kta,.inception,true⟩ = [.kit,.nonKit] ∧
    statuses ⟨dyut,.kta,.other,true⟩ = [.kit] ∧
    statuses ⟨dyut,.ktva,.event,true⟩ = [.nonKit] ∧
    statuses ⟨gunph,.ktva,.other,true⟩ = [.kit,.nonKit] ∧
    statuses ⟨gunph,.kta,.other,true⟩ = [.kit] ∧
    statuses ⟨gunph,.ktva,.other,false⟩ = [.kit] := by decide +kernel

end Panini.Whole.UsageEvidence
