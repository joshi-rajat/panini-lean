import Panini.Certified.Designations
import Panini.Whole.DeclGround

/-!
# Single designation on one branch of an ordinary role analysis

Take a fixed profile of the five proposals considered in DeclGround.
The subject is one participant at one visible designation slot. The
input to the object and support tests has already been computed.
Writing a role leaves that input unchanged, including support through
a candidate object. All five proposals have the same conditioning.
There are no co-designations, promotions or additional vetoes here.

Use the independent-scope interpretation of 1.4.1 and 1.4.2 in
Certified.Designations. The result concerns this choice of branch
and conditioning. DeclGround's unranked proposals remain available
to analyses that keep those alternatives separate.
-/
namespace Panini.Whole.DeclPriority
open Certified
open CaseAssignment (Role)

structure Profile where
  agent : Bool
  instrument : Bool
  locus : Bool
  desired : Bool
  incidental : Bool
  deriving DecidableEq, Repr

def Proper (p : Profile) :=
  ¬(p.desired = true ∧ p.incidental = true) ∧
  (p.agent = true → p.instrument = false ∧ p.locus = false ∧
    p.desired = false ∧ p.incidental = false)

instance (p : Profile) : Decidable (Proper p) := by unfold Proper; infer_instance

def proposed (p : Profile) : Role → Bool
  | .agent => p.agent
  | .instrument => p.instrument
  | .locus => p.locus
  | .object => p.desired || p.incidental
  | .recipient | .source => false

def resolve (p : Profile) : Option Role :=
  if p.agent then some .agent
  else if p.desired || p.incidental then some .object
  else if p.locus then some .locus
  else if p.instrument then some .instrument
  else none

/-! ## Complete applicability cells

The low bits record instrument, locus, intended object and incidental
object respectively. The high bit records the agent. The distinct
object grounds write the same name, but have different domains. -/

def cell (p : Profile) :=
  p.instrument.toNat + 2 * p.locus.toNat + 4 * p.desired.toNat +
    8 * p.incidental.toNat + 16 * p.agent.toNat

def decode (k : Nat) : Profile :=
  ⟨k.testBit 4,k.testBit 0,k.testBit 1,k.testBit 2,k.testBit 3⟩

def cells := [0,1,2,3,4,5,6,7,8,9,10,11,16]
def profiles := cells.map decode

theorem valid (p : Profile) : Proper p ↔ cell p ∈ cells := by
  rcases p with ⟨_|_,_|_,_|_,_|_,_|_⟩ <;> decide +kernel

theorem decode_cell (p : Profile) : decode (cell p) = p := by
  rcases p with ⟨_|_,_|_,_|_,_|_,_|_⟩ <;> decide +kernel

theorem partition : profiles.length = 13 ∧ profiles.Nodup := by decide +kernel

theorem mem (p : Profile) : p ∈ profiles ↔ Proper p := by
  rw [valid,profiles,List.mem_map]
  constructor
  · rintro ⟨k,a,rfl⟩
    have h : ∀ i ∈ cells, cell (decode i) = i := by decide +kernel
    rwa [h k a]
  · exact fun h => ⟨_,h,decode_cell p⟩

inductive Rule where
  | instrument | locus | desired | incidental | agent
  deriving DecidableEq, Repr

def rules : List Rule := [.instrument,.locus,.desired,.incidental,.agent]

theorem listed (d : Rule) : d ∈ rules := by cases d <;> decide

def number : Rule → Nat
  | .instrument => 14042
  | .locus => 14045
  | .desired => 14049
  | .incidental => 14050
  | .agent => 14054

def role : Rule → Role
  | .instrument => .instrument
  | .locus => .locus
  | .desired | .incidental => .object
  | .agent => .agent

def live (p : Profile) : Rule → Bool
  | .instrument => p.instrument
  | .locus => p.locus
  | .desired => p.desired
  | .incidental => p.incidental
  | .agent => p.agent

theorem proposed_iff (p : Profile) (r : Role) :
    proposed p r = true ↔ ∃ d ∈ rules, live p d = true ∧ role d = r := by
  cases r <;> simp [proposed,rules,live,role]

def label : Role → List String
  | .agent => ["kartṛ"]
  | .object => ["karman"]
  | .instrument => ["karaṇa"]
  | .locus => ["adhikaraṇa"]
  | .recipient => ["sampradāna"]
  | .source => ["apādāna"]

theorem same (r s : Role) : label r = label s ↔ r = s := by
  cases r <;> cases s <;> decide

open Designations (Proposal Site Naming Conflict Active Eligible Room OneLaw
  StrictException LaterName Clash EqualStrength single later)

def site : Site := ⟨0,0,0⟩

def grant (d : Rule) : Proposal :=
  ⟨number d,site,cells.filter (fun k => live (decode k) d),label (role d)⟩

def query (p : Profile) (r : Role) : Naming :=
  ⟨site,cell p,rules.map grant,label r⟩

variable {p : Profile} {d e : Rule}

theorem applies (h : Proper p) (d : Rule) :
    cell p ∈ (grant d).cells ↔ live p d = true := by
  simp only [grant,List.mem_filter,(valid p).mp h,true_and,decode_cell]

/-- In each of five cells a single prescription can act, independently
of all four rivals. -/
def sole : Rule → Profile
  | .instrument => ⟨false,true,false,false,false⟩
  | .locus => ⟨false,false,true,false,false⟩
  | .desired => ⟨false,false,false,true,false⟩
  | .incidental => ⟨false,false,false,false,true⟩
  | .agent => ⟨true,false,false,false,false⟩

theorem outlet (d : Rule) : Proper (sole d) ∧
    ∀ e, cell (sole d) ∈ (grant e).cells ↔ e = d := by
  have h : Proper (sole d) := by cases d <;> decide
  refine ⟨h,fun e => ?_⟩
  rw [applies h]
  cases d <;> cases e <;> decide

theorem independent (ne : d ≠ e) : Room (grant d) (grant e) :=
  ⟨cell (sole d),((outlet d).2 d).mpr rfl,fun k => ne (((outlet d).2 e).mp k).symm⟩

/-! ## The pairwise conflict and its place in the whole branch -/

private theorem in_scope (h : Proper p) (gs : List Proposal) (r : Role) (d : Rule) :
    Eligible ⟨site,cell p,gs,label r⟩ (grant d) ↔ live p d = true := by
  have k : 14001 < number d ∧ number d < 22038 ∧ label (role d) ≠ [] := by
    cases d <;> decide
  exact ⟨fun a => (applies h d).mp a.2.2.2.2,
    fun a => ⟨rfl,k.1,k.2.1,k.2.2,(applies h d).mpr a⟩⟩

theorem active (h : Proper p) (r : Role) (q : Proposal) :
    Active (query p r) q ↔ ∃ d ∈ rules, live p d = true ∧ q = grant d := by
  constructor
  · rintro ⟨m,k⟩
    obtain ⟨d,t,rfl⟩ := List.mem_map.mp m
    exact ⟨d,t,(in_scope h _ _ _).mp k,rfl⟩
  · rintro ⟨d,k,a,rfl⟩
    exact ⟨List.mem_map.mpr ⟨d,k,rfl⟩,(in_scope h _ _ _).mpr a⟩

/-- Test d against e. Both post-operation cells are read from the
fixed facts, independently of which name the first write produces.
Only equality of the relative conditioning matters in this test. -/
def contest (p : Profile) (d e : Rule) : Conflict :=
  ⟨cell p,grant e,grant d,cell p,cell p,.internal,.internal,grant d⟩

theorem strength (h : Proper p) (a : live p d = true) (b : live p e = true)
    (ne : role d ≠ role e) :
    Clash (contest p d e) ∧ EqualStrength (contest p d e) := by
  have v : e ≠ d := fun eq => ne (congrArg role eq.symm)
  have k : (grant e).value ≠ (grant d).value := fun eq => ne ((same ..).mp eq.symm)
  have l := (applies h e).mpr b
  have r := (applies h d).mpr a
  exact ⟨⟨rfl,k,l,r⟩,independent v,independent v.symm,iff_of_true l r,rfl⟩

theorem later_iff (h : Proper p) (a : live p d = true) (b : live p e = true)
    (ne : role d ≠ role e) :
    later (contest p d e) = true ↔ number e < number d := by
  obtain ⟨c,k⟩ := strength h a b ne
  have f : (contest p d e).proposed ≠ (contest p d e).left :=
    fun j => c.2.1 (congrArg Proposal.value j.symm)
  rw [Designations.exactLater.iff_spec,Designations.LaterLaw,and_iff_right c,and_iff_right k]
  exact ⟨fun m => (m.resolve_left (fun z => f z.1)).2,fun n => .inr ⟨rfl,n⟩⟩

/-- The comparison required by the single-name law for one rival is
exactly the outcome of the two-prescription conflict. -/
theorem pair (h : Proper p) (a : live p d = true) (b : live p e = true)
    (ne : role d ≠ role e) :
    StrictException (grant d) (grant e) ∨ LaterName (grant d) (grant e) ↔
      later (contest p d e) = true := by
  let n : Naming := ⟨site,cell p,[grant e,grant d],label (role d)⟩
  obtain ⟨c,k⟩ := strength h a b ne
  have l : Eligible n (grant e) := (in_scope h _ _ _).mpr b
  have r : Eligible n (grant d) := (in_scope h _ _ _).mpr a
  have agree : single n = true ↔ later (contest p d e) = true := by
    rw [Designations.single,List.contains_iff_mem,Designations.later,beq_iff_eq]
    exact Designations.agree _ _ c k l r rfl
  rw [← agree,Designations.exactSingle.iff_spec]
  constructor
  · intro u
    refine ⟨grant d,⟨by simp [n],r⟩,rfl,?_⟩
    intro z hz different
    have m : z = grant e ∨ z = grant d := by simpa [n] using hz.1
    rcases m with rfl|rfl
    · exact u
    · exact (different rfl).elim
  · rintro ⟨z,hz,v,u⟩
    have m : z = grant e ∨ z = grant d := by simpa [n] using hz.1
    rcases m with rfl|rfl
    · exact (c.2.1 v).elim
    · exact u _ ⟨by simp [n],l⟩ c.2.1.symm

def BeatsAll (p : Profile) (r : Role) :=
  ∃ d ∈ rules, live p d = true ∧ role d = r ∧
    ∀ e ∈ rules, live p e = true → role d ≠ role e → later (contest p d e) = true

theorem comparisons (h : Proper p) (r : Role) :
    single (query p r) = true ↔ BeatsAll p r := by
  rw [Designations.exactSingle.iff_spec]
  constructor
  · rintro ⟨z,k,v,win⟩
    obtain ⟨d,m,a,rfl⟩ := (active h r z).mp k
    refine ⟨d,m,a,(same ..).mp v,?_⟩
    intro e n b ne
    have u := (active h r (grant e)).mpr ⟨e,n,b,rfl⟩
    exact (pair h a b ne).mp (win _ u (fun eq => ne ((same ..).mp eq)))
  · rintro ⟨d,m,a,rfl,win⟩
    refine ⟨grant d,(active h _ _).mpr ⟨d,m,a,rfl⟩,rfl,?_⟩
    intro z k diff
    obtain ⟨e,n,b,rfl⟩ := (active h _ _).mp k
    have ne : role d ≠ role e := fun eq => diff ((same ..).mpr eq)
    exact (pair h a b ne).mpr (win e n b ne)

private def Last (p : Profile) (r : Role) :=
  ∃ d ∈ rules, live p d = true ∧ role d = r ∧
    ∀ e ∈ rules, live p e = true → role d ≠ role e → number e < number d

private instance (p : Profile) (r : Role) : Decidable (Last p r) := by
  unfold Last
  infer_instance

private theorem last_iff (h : Proper p) (r : Role) : BeatsAll p r ↔ Last p r := by
  constructor
  · rintro ⟨d,m,a,k,v⟩
    exact ⟨d,m,a,k,fun e n b w => (later_iff h a b w).mp (v e n b w)⟩
  · rintro ⟨d,m,a,k,v⟩
    exact ⟨d,m,a,k,fun e n b w => (later_iff h a b w).mpr (v e n b w)⟩

private theorem classify (p : Profile) (r : Role) (h : Proper p) :
    Last p r ↔ resolve p = some r := by
  revert h
  rcases p with ⟨_|_,_|_,_|_,_|_,_|_⟩ <;> cases r <;> decide +kernel

theorem single_iff (h : Proper p) (r : Role) :
    single (query p r) = true ↔ resolve p = some r := by
  rw [comparisons h,last_iff h,classify p r h]

/-- Probe the available labels in increasing rule order. Only the
certified single-name test can return a positive answer. -/
def winner (p : Profile) : Option Role :=
  [Role.instrument,.locus,.object,.agent].find? (fun r => single (query p r))

theorem resolve_iff (p : Profile) (h : Proper p) : winner p = resolve p := by
  have test : (fun r => single (query p r)) = (fun r => decide (resolve p = some r)) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [single_iff h r,decide_eq_true_eq]
  rw [winner,test]
  unfold resolve
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem winner_iff (h : Proper p) (r : Role) :
    winner p = some r ↔ single (query p r) = true := by
  rw [resolve_iff p h,single_iff h]

theorem proposed_of (h : Proper p) {r : Role} (k : winner p = some r) :
    proposed p r = true := by
  obtain ⟨d,u,a,b,_⟩ := (comparisons h r).mp ((winner_iff h r).mp k)
  exact (proposed_iff p r).mpr ⟨d,u,a,b⟩

theorem none_iff (h : Proper p) :
    winner p = none ↔ ∀ r, proposed p r = false := by
  constructor
  · rw [resolve_iff p h]
    intro k r
    unfold resolve at k
    split at k
    · contradiction
    split at k
    · contradiction
    split at k
    · contradiction
    split at k
    · contradiction
    cases r <;> simp_all [proposed]
  · intro f
    cases k : winner p with
    | none => rfl
    | some r => exact (Bool.false_ne_true ((f r).symm.trans (proposed_of h k))).elim

/-- Reordering or repeating the proposals cannot change which name
survives. Completeness of the list is the only requirement. -/
theorem order (h : Proper p) (r : Role) (ds : List Rule) (all : ∀ d, d ∈ ds) :
    single {query p r with grants := ds.map grant} = true ↔ winner p = some r := by
  rw [winner_iff h r,Designations.exactSingle.iff_spec,Designations.exactSingle.iff_spec]
  simp only [OneLaw,Active,Eligible,query,List.mem_map,listed,all,true_and]

theorem exclusive (h : Proper p) {r s : Role}
    (a : single (query p r) = true) (b : single (query p s) = true) : r = s :=
  Option.some.inj (((winner_iff h r).mpr a).symm.trans ((winner_iff h s).mpr b))

theorem controls :
    winner (decode 0) = none ∧
    winner (decode 16) = some .agent ∧
    winner (decode 1) = some .instrument ∧
    winner (decode 3) = some .locus ∧
    winner (decode 7) = some .object ∧
    winner (decode 11) = some .object ∧
    single (query (decode 7) .locus) = false ∧
    single (query (decode 11) .instrument) = false ∧
    single (query (decode 16) .recipient) = false := by decide +kernel

/-- The two equal-strength premises matter. Changing just one
post-write domain or just one conditioning can remove the later
rule's authority. The two object rules cannot create a clash. -/
theorem limits :
    let c := contest (decode 7) .desired .locus
    later c = true ∧ later (contest (decode 7) .locus .desired) = false ∧
    later {c with afterLeft := 2} = false ∧
    later {c with rightContext := .external} = false ∧
    later (contest (decode 11) .incidental .desired) = false ∧
    ¬ Proper (decode 12) ∧ ¬ Proper (decode 17) := by decide +kernel

end Panini.Whole.DeclPriority
