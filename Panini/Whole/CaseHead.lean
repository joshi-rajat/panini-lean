import Panini.Certified.CaseCompounds
import Panini.Certified.LexicalNumber
import Panini.Whole.Pass

/-!
# From two subantas to the gender proposal of their tatpuruṣa

Search both role assignments under the formation prescriptions in
Certified.CaseCompounds (2.1.39–47, 49–51, 53–56, 59–71). The result
identifies occurrences in the regular subordinate-first order. Grounds
leading to the same ordered pair are pooled except for 51. Its provenance
matters to 52 even if another rule licenses the very same order. Only the
numeral branch of 51 can supply a dvigu. This affects *both* gender
operations. A dvigu blocks ordinary copying from the last member, and
the collective reading opens the special choices with their n-loss.

The input supplies one interpretation, including the lexical keys and
histories of each occurrence. The extra tail classification refers to
the stem before any feminine supplement, as in Certified.LexicalNumber.
The three excluded first entries use positive IAST keys. These are
subanta formations outside the gati route. We give the proposals of
2.4.17 and 26 before independent gender overrides. A missing proposal
leaves the compound available for further work. No special reordering,
later constraint on an enclosing compound, sup treatment, feminine
affixation or phonology is inferred. Separation is a local option at
this event, subject to the naming restriction.

See the Kāśikā readings and examples cited in Certified.CaseCompounds
and Certified.LexicalNumber, especially the scope of 2.1.52 and the
two pañcatakṣan outcomes with the same loss of n.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.21.htm
-/

namespace Panini.Whole.CaseHead

open Certified CaseCompounds

structure Item where
  word : Member
  tail : LexicalNumber.Tail := .other
  patradi : Bool := false

structure Input where
  left : Item
  right : Item
  context : Context := {}

def Input.item (x : Input) : Slot → Item
  | .left => x.left
  | .right => x.right

def Input.word (x : Input) (s : Slot) := (x.item s).word

def pair (x : Input) (s : Slot) : Query :=
  ⟨x.left.word,x.right.word,x.context,.tatpurusa s s.flip⟩

private theorem get_pair (x : Input) (s k : Slot) : (pair x s).get k = x.word k := by
  cases k <;> rfl

/-- On an ordered result the witnesses in Licenses can only be these
occurrences. In particular they cannot be borrowed from the opposite order. -/
private theorem ordered {id : String} {d : Domain} {f : Test} {p : Condition}
    (cert : RuleExact id (CaseCompounds.run d f) (Licenses d p))
    (x : Input) (s : Slot) :
    CaseCompounds.run d f (pair x s) = true ↔
    (x.word s).unitId = (x.word s.flip).unitId ∧
    InFrame d (x.word s) (x.word s.flip) ∧ p x.context (x.word s) (x.word s.flip) := by
  rw [cert.iff_spec]
  simp only [Licenses,get_pair]
  constructor
  · rintro ⟨a,b,_,u,h,l,r⟩
    simp [pair] at r
    obtain ⟨rfl,rfl⟩ := r
    exact ⟨u,h,l⟩
  · rintro ⟨u,h,l⟩
    exact ⟨s,s.flip,by cases s <;> decide,u,h,l,.inl rfl⟩

def locative (q : Query) :=
  CaseCompounds.run .locative skilled q || CaseCompounds.run .locative fixedLoc q ||
  CaseCompounds.run .locative crow q || CaseCompounds.run .locative due q ||
  CaseCompounds.run .locative naming q || CaseCompounds.run .locative timePart q ||
  CaseCompounds.run .locative there q || CaseCompounds.run .locative contempt q

def Locative (c : Context) (a b : Member) :=
  SkilledHead c a b ∨ FixedHead c a b ∨ CrowHead c a b ∨ DueHead c a b ∨
  WholeName c a b ∨ Part c a b ∨ Tatra c a b ∨ Disparaging c a b

theorem locative_iff (x : Input) (s : Slot) :
    locative (pair x s) = true ↔
      (x.word s).unitId = (x.word s.flip).unitId ∧
      InFrame .locative (x.word s) (x.word s.flip) ∧
      Locative x.context (x.word s) (x.word s.flip) := by
  simp only [locative,Locative,Bool.or_eq_true,ordered exactSkilled,ordered exactFixed,
    ordered exactCrow,ordered exactDue,ordered exactLocativeName,ordered exactPart,
    ordered exactThere,ordered exactContempt,and_or_left,or_assoc]

def shared (q : Query) :=
  CaseCompounds.run .shared earlier q || CaseCompounds.run .shared numberName q ||
  CaseCompounds.run .shared ordinaryFault q || CaseCompounds.run .shared priorFault q ||
  CaseCompounds.run .shared standard q || CaseCompounds.run .shared silent q ||
  CaseCompounds.run .shared newState q || CaseCompounds.run .shared contrast q ||
  CaseCompounds.run .shared praiseFirst q || CaseCompounds.run .shared praiseLast q ||
  CaseCompounds.run .shared asking q || CaseCompounds.run .shared scorn q ||
  CaseCompounds.run .shared classPartner q || CaseCompounds.run .shared classPraise q ||
  CaseCompounds.run .shared youthful q || CaseCompounds.run .shared nonClass q ||
  CaseCompounds.run .shared colours q || CaseCompounds.run .shared junior q ||
  CaseCompounds.run .shared pregnant q

def Shared (c : Context) (a b : Member) :=
  Prior c a b ∨ NamedGroup c a b ∨ Fault c a b ∨ PriorFault c a b ∨
  Standard c a b ∨ Silent c a b ∨ NewState c a b ∨ Contrast c a b ∨
  PraiseFirst c a b ∨ PraiseLast c a b ∨ Asking c a b ∨ Scorn c a b ∨
  ClassPartner c a b ∨ ClassPraise c a b ∨ Youthful c a b ∨ NonClass c a b ∨
  Colours c a b ∨ Junior c a b ∨ Pregnant c a b

theorem shared_iff (x : Input) (s : Slot) :
    shared (pair x s) = true ↔
      (x.word s).unitId = (x.word s.flip).unitId ∧
      InFrame .shared (x.word s) (x.word s.flip) ∧
      Shared x.context (x.word s) (x.word s.flip) := by
  simp only [shared,Shared,Bool.or_eq_true,ordered exactPrior,ordered exactNumberName,
    ordered exactFault,ordered exactPriorFault,ordered exactStandard,ordered exactSilent,
    ordered exactNewState,ordered exactPolarity,ordered exactPraiseFirst,
    ordered exactPraiseLast,ordered exactAsking,ordered exactScorn,ordered exactClassPartner,
    ordered exactClassPraise,ordered exactYouthful,ordered exactNonClass,ordered exactColours,
    ordered exactJunior,ordered exactPregnant,and_or_left,or_assoc]

inductive Origin where
  | basic | extension
  deriving DecidableEq

structure Order where
  sub : Slot
  origin : Origin
  deriving DecidableEq

def permits (x : Input) (o : Order) :=
  let q := pair x o.sub
  match o.origin with
  | .basic => CaseCompounds.run .ablative fromSource q || locative q || shared q
  | .extension => CaseCompounds.run .shared extended q

def Forms (x : Input) (o : Order) :=
  let a := x.word o.sub
  let b := x.word o.sub.flip
  a.unitId = b.unitId ∧
    match o.origin with
    | .basic =>
      (a.vibhakti = .abl ∧ Source x.context a b) ∨
      (a.vibhakti = .loc ∧ Locative x.context a b) ∨
      (InFrame .shared a b ∧ Shared x.context a b)
    | .extension => InFrame .shared a b ∧ DirectOrNumber x.context a b

theorem permits_iff (x : Input) (o : Order) : permits x o = true ↔ Forms x o := by
  cases h : o.origin <;>
    simp only [permits,Forms,h,Bool.or_eq_true,ordered exactSource,locative_iff,shared_iff,
      ordered exactExtended,and_or_left,or_assoc,InFrame]

/-- The source test in 52 distinguishes only the extension. The
residual source index stands for the pooled non-extension grounds. -/
def designation (x : Input) (o : Order) : Designation :=
  ⟨if o.origin == .extension then .extension else .other 0,
   pair x o.sub,[.tatpurusa,.dvigu]⟩

def Counted (x : Input) (o : Order) :=
  o.origin = .extension ∧ .numeral ∈ (x.word o.sub).senses

theorem counted_iff (x : Input) (o : Order) (h : Forms x o) :
    classify (designation x o) = true ↔ Counted x o := by
  rw [exactDvigu.iff_spec]
  cases e : o.origin with
  | basic => simp [designation,e,Dvigu,Counted]
  | extension =>
    simp only [Forms,e] at h
    obtain ⟨u,f,t⟩ := h
    have k : x.context.purpose ≠ .ordinary := by
      rcases t with ⟨_,hp⟩ | ⟨_,⟨_,hp⟩ | ⟨_,hp⟩⟩
      · exact hp
      · simp [hp]
      · simp [hp]
    simp only [Dvigu,designation,e,beq_self_eq_true,if_true,get_pair,Counted,true_and]
    constructor
    · rintro ⟨a,b,r,_,_,_,n,_⟩
      cases r
      exact n
    · intro n
      exact ⟨o.sub,o.sub.flip,rfl,by cases o.sub <;> decide,u,f,n,k⟩

/-! ## The two gender prescriptions on a selected pair -/

def convert : Gender → Batch.B028.Gender
  | .masculine => .masc
  | .feminine => .fem
  | .neuter => .neuter

def start (a : Member) : LexicalNumber.Initial :=
  if a.negative then .other
  else if a.key == "prāpta" then .prapta
  else if a.key == "āpanna" then .apanna
  else if a.key == "alam" then .alam
  else .other

def Regular (a : Member) :=
  ¬ Named a "prāpta" ∧ ¬ Named a "āpanna" ∧ ¬ Named a "alam"

private theorem start_iff (a : Member) :
    (start a ≠ .prapta ∧ start a ≠ .apanna ∧ start a ≠ .alam) ↔ Regular a := by
  cases hn : a.negative
  · by_cases h : a.key = "prāpta"
    · simp [Regular,Named,start,hn,h]
    by_cases k : a.key = "āpanna"
    · simp [Regular,Named,start,hn,k]
    by_cases m : a.key = "alam" <;> simp [Regular,Named,start,hn,h,k,m]
  · simp [Regular,Named,start,hn]

def shape (d : Bool) (p : Purpose) : LexicalNumber.Construction :=
  if d then
    match p with
    | .collective => .counted .aggregate
    | .before _ => .counted .furtherMember
    | .taddhita _ => .counted .derivative
    | .ordinary => .other
  else .tat

private theorem tat (d : Bool) (p : Purpose) : shape d p = .tat ↔ d = false := by
  cases d <;> cases p <;> simp [shape]

private theorem aggregate (d : Bool) (p : Purpose) :
    shape d p = .counted .aggregate ↔ d = true ∧ p = .collective := by
  cases d <;> cases p <;> simp [shape]

def agreement (a b : Item) (d : Bool) (p : Purpose) : LexicalNumber.Agreement :=
  ⟨shape d p,start a.word,false,[convert a.word.gender,convert b.word.gender]⟩

theorem copy_iff (a b : Item) (d : Bool) (p : Purpose) (g : Batch.B028.Gender) :
    g ∈ LexicalNumber.copyLast (agreement a b d p) ↔
    d = false ∧ Regular a.word ∧ g = convert b.word.gender := by
  have h : shape d p ≠ .enumerate := by cases d <;> cases p <;> simp [shape]
  have final (x y : Batch.B028.Gender) :
      (∃ z zs, [x,y] = (z :: zs) ++ [g]) ↔ g = y := by
    constructor
    · rintro ⟨z,zs,he⟩
      have : [x,y].getLast? = some g := List.getLast?_eq_some_iff.mpr ⟨z::zs,he⟩
      simpa [eq_comm] using this
    · rintro rfl
      exact ⟨x,[],rfl⟩
  have e := LexicalNumber.exactFinal.iff_spec ⟨agreement a b d p,g⟩
  rw [CompoundGender.check_iff] at e
  rw [e]
  simp only [LexicalNumber.Copies,agreement,h,false_or,tat,and_true,start_iff,final,and_assoc]

def whole (b : Item) (d : Bool) (p : Purpose) : LexicalNumber.Whole :=
  ⟨shape d p,b.tail,b.patradi⟩

/-- The obligatory deletion in an applies on both branches. -/
def Collective (b : Item) (r : LexicalNumber.Result) :=
  (r.specialLoss = true ↔ b.tail = .an) ∧
    ((r.gender = .neuter ∧ (b.patradi = true ∨ b.tail ≠ .shortA)) ∨
     (r.gender = .fem ∧ b.patradi = false ∧
       (b.tail = .shortA ∨ b.tail = .ap ∨ b.tail = .an)))

theorem collective_iff (b : Item) (d : Bool) (p : Purpose) (r : LexicalNumber.Result) :
    r ∈ LexicalNumber.genderChoices (whole b d p) ↔
      d = true ∧ p = .collective ∧ Collective b r := by
  have e := LexicalNumber.exactAggregate.iff_spec ⟨whole b d p,r⟩
  rw [CompoundGender.check_iff] at e
  rw [e]
  have h : shape d p ≠ .aggregate := by cases d <;> cases p <;> simp [shape]
  by_cases k : shape d p = .counted .aggregate
  · obtain ⟨rfl,rfl⟩ := (aggregate ..).mp k
    simp [LexicalNumber.GenderChoices,whole,Collective,k,h]
  · rw [← and_assoc,← aggregate]
    simp [LexicalNumber.GenderChoices,whole,k,h]

def proposals (a b : Item) (d : Bool) (p : Purpose) :=
  LexicalNumber.genderChoices (whole b d p) ++
    (LexicalNumber.copyLast (agreement a b d p)).map (fun g => LexicalNumber.Result.mk g false)

def Proposed (a b : Item) (d : Bool) (p : Purpose) (r : LexicalNumber.Result) :=
  (d = true ∧ p = .collective ∧ Collective b r) ∨
  (d = false ∧ Regular a.word ∧ r = ⟨convert b.word.gender,false⟩)

theorem proposals_iff (a b : Item) (d : Bool) (p : Purpose) (r : LexicalNumber.Result) :
    r ∈ proposals a b d p ↔ Proposed a b d p r := by
  simp only [proposals,Proposed,List.mem_append,collective_iff,List.mem_map,copy_iff]
  apply or_congr_right
  constructor
  · rintro ⟨_,⟨h,k,rfl⟩,rfl⟩
    exact ⟨h,k,rfl⟩
  · rintro ⟨h,k,rfl⟩
    exact ⟨_,⟨h,k,rfl⟩,rfl⟩

def InScope (a : Item) (d : Bool) (p : Purpose) :=
  (d = true ∧ p = .collective) ∨ (d = false ∧ Regular a.word)

private theorem collective_exists (b : Item) : ∃ r, Collective b r := by
  by_cases h : b.patradi = true ∨ b.tail ≠ .shortA
  · exact ⟨⟨.neuter,decide (b.tail = .an)⟩,by simp,.inl ⟨rfl,h⟩⟩
  · simp at h
    exact ⟨⟨.fem,false⟩,by simp [h.2],.inr ⟨rfl,h.1,.inl h.2⟩⟩

theorem proposal_exists (a b : Item) (d : Bool) (p : Purpose) :
    (∃ r, r ∈ proposals a b d p) ↔ InScope a d p := by
  simp only [proposals_iff,Proposed]
  constructor
  · rintro ⟨_,⟨u,v,_⟩ | ⟨u,v,_⟩⟩
    · exact .inl ⟨u,v⟩
    · exact .inr ⟨u,v⟩
  · rintro (⟨u,v⟩ | ⟨u,v⟩)
    · obtain ⟨r,h⟩ := collective_exists b
      exact ⟨r,.inl ⟨u,v,h⟩⟩
    · exact ⟨_,.inr ⟨u,v,rfl⟩⟩

/-- Do not discard a formation merely because this fragment has no
gender prescription for it. -/
def retain {α : Type} : List α → List (Option α)
  | [] => [none]
  | a :: as => (a :: as).map some

private theorem retains {α : Type} (xs : List α) (z : Option α) :
    z ∈ retain xs ↔ match z with
       | none => ¬ ∃ a, a ∈ xs
       | some a => a ∈ xs := by
  cases xs <;> cases z <;> simp [retain]

def Proposal (x : Input) (s : Slot) (d : Bool) : Option LexicalNumber.Result → Prop
  | none => ¬ InScope (x.item s) d x.context.purpose
  | some r => Proposed (x.item s) (x.item s.flip) d x.context.purpose r

def effects (x : Input) (s : Slot) (d : Bool) :=
  retain (proposals (x.item s) (x.item s.flip) d x.context.purpose)

theorem effects_iff (x : Input) (s : Slot) (d : Bool) (z : Option LexicalNumber.Result) :
    z ∈ effects x s d ↔ Proposal x s d z := by
  rw [effects,retains]
  cases z
  · exact not_congr (proposal_exists ..)
  · exact proposals_iff ..

theorem continues (x : Input) (s : Slot) (d : Bool) : ∃ z, Proposal x s d z := by
  simp only [← effects_iff,effects]
  cases proposals (x.item s) (x.item s.flip) d x.context.purpose <;> simp [retain]

/-! ## Search and reconstruction -/

inductive Output where
  | separate
  | compound (first last : Slot) (dvigu : Bool) (proposal : Option LexicalNumber.Result)
  deriving DecidableEq

/-- Keep just one free pair across all successful formation grounds. -/
abbrev Trace := Option Order

def selected (x : Input) :=
  [Order.mk .left .basic,⟨.right,.basic⟩,⟨.left,.extension⟩,⟨.right,.extension⟩].filter
    (permits x)

theorem selected_iff (x : Input) (o : Order) : o ∈ selected x ↔ Forms x o := by
  rw [selected,List.mem_filter,permits_iff,and_iff_right]
  obtain ⟨s,k⟩ := o
  cases s <;> cases k <;> decide

def paths (x : Input) (o : Order) : List (Trace × Output) :=
  let d := classify (designation x o)
  (effects x o.sub d).map fun z => (some o,.compound o.sub o.sub.flip d z)

def Accepts (x : Input) := ∃ o, Forms x o

def Joined (x : Input) (o : Order) (y : Output) :=
  ∃ d z, y = .compound o.sub o.sub.flip d z ∧ (d = true ↔ Counted x o) ∧
    Proposal x o.sub d z

def Allows (x : Input) : Trace → Output → Prop
  | none,y => y = .separate ∧ .name ∉ x.context.readings ∧ Accepts x
  | some o,y => Forms x o ∧ Joined x o y

def run (x : Input) : List (Trace × Output) :=
  let os := selected x
  let nodes := os.flatMap (paths x)
  if os.isEmpty || x.context.readings.contains .name then nodes
  else (none,.separate) :: nodes

private theorem available (x : Input) :
    (selected x).isEmpty = false ↔ Accepts x := by
  simp only [Accepts,← selected_iff]
  cases selected x <;> simp

theorem paths_iff (x : Input) (o : Order) (h : Forms x o) (t : Trace) (y : Output) :
    (t,y) ∈ paths x o ↔ t = some o ∧ Joined x o y := by
  simp only [paths,List.mem_map,Prod.mk.injEq,effects_iff]
  constructor
  · rintro ⟨z,k,e,v⟩
    exact ⟨e.symm,_,z,v.symm,counted_iff x o h,k⟩
  · rintro ⟨rfl,d,z,rfl,k,v⟩
    have hd : d = classify (designation x o) := by
      rw [Bool.eq_iff_iff]
      exact k.trans (counted_iff x o h).symm
    subst d
    exact ⟨z,v,rfl,rfl⟩

private theorem nodes_iff (x : Input) (t : Trace) (y : Output) :
    (t,y) ∈ (selected x).flatMap (paths x) ↔
    ∃ o, t = some o ∧ Forms x o ∧ Joined x o y := by
  simp only [List.mem_flatMap,selected_iff]
  constructor
  · rintro ⟨o,h,p⟩
    obtain ⟨e,k⟩ := (paths_iff _ _ h _ _).mp p
    exact ⟨o,e,h,k⟩
  · rintro ⟨o,e,h,k⟩
    exact ⟨o,h,(paths_iff _ _ h _ _).mpr ⟨e,k⟩⟩

-- connects: Panini.Certified.CaseCompounds | Panini.Certified.LexicalNumber | exact_run | The licensed order selects the gender donor and the numeral extension switches to the dvigu prescriptions.
theorem exact_run (x : Input) (t : Trace) (y : Output) :
    (t,y) ∈ run x ↔ Allows x t y := by
  have gate : ((selected x).isEmpty || x.context.readings.contains .name) = false ↔
      .name ∉ x.context.readings ∧ Accepts x := by
    rw [Bool.or_eq_false_iff,available,← Bool.not_eq_true,List.contains_iff_mem,and_comm]
  cases t with
  | some o =>
    simp only [run]
    split <;> simp only [List.mem_cons,nodes_iff] <;> simp [Allows]
  | none =>
    simp only [run]
    split
    · rename_i e
      have h := mt gate.mpr (by rw [e]; decide)
      rw [nodes_iff]
      simp [Allows,h]
    · rename_i e
      obtain ⟨u,v⟩ := gate.mp (Bool.eq_false_iff.mpr e)
      rw [List.mem_cons,nodes_iff]
      simp [Allows,u,v]

theorem progress (x : Input) : Accepts x ↔ ∃ t y, Allows x t y := by
  constructor
  · rintro ⟨o,h⟩
    obtain ⟨z,k⟩ := continues x o.sub (classify (designation x o))
    exact ⟨some o,_,h,_,z,rfl,counted_iff x o h,k⟩
  · rintro ⟨_|o,_,h⟩
    · exact h.2.2
    · exact ⟨o,h.1⟩

def grammar : Pass Input Trace Output := ⟨Accepts,Allows,run,exact_run,progress⟩

/-- A second successful order cannot hide a dead end on this one. -/
theorem survives (x : Input) (o : Order) :
    (∃ y, (some o,y) ∈ run x) ↔ Forms x o := by
  simp only [exact_run,Allows]
  constructor
  · rintro ⟨_,h,_⟩
    exact h
  · intro h
    obtain ⟨z,k⟩ := continues x o.sub (classify (designation x o))
    exact ⟨_,h,_,z,rfl,counted_iff x o h,k⟩

/-- Characterize a compound with the provenance erased. Multiple
origins may license the order, but one and the same origin has to
supply the designation used by the gender rules. -/
theorem compound_iff (x : Input) (s l : Slot) (d : Bool) (z : Option LexicalNumber.Result) :
    Output.compound s l d z ∈ grammar.outputs x ↔
      l = s.flip ∧
      (∃ k, Forms x ⟨s,k⟩ ∧ (d = true ↔ Counted x ⟨s,k⟩)) ∧
      Proposal x s d z := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨_|⟨a,k⟩,h⟩
    · exact nomatch h.1
    · obtain ⟨u,b,r,e,v,w⟩ := h
      cases e
      exact ⟨rfl,⟨k,u,v⟩,w⟩
  · rintro ⟨rfl,⟨k,u,v⟩,w⟩
    exact ⟨some ⟨s,k⟩,u,d,z,rfl,v,w⟩

/-- The special loss flag diagnoses a numeral-first collective, even
when the source rule was not recorded. The possible genders depend
on the lexical exclusion at the *other* occurrence. -/
theorem loss_iff (x : Input) (s l : Slot) (d : Bool) (g : Batch.B028.Gender) :
    Output.compound s l d (some ⟨g,true⟩) ∈ grammar.outputs x ↔
    l = s.flip ∧ d = true ∧
    (x.word s).unitId = (x.word l).unitId ∧ InFrame .shared (x.word s) (x.word l) ∧
    .numeral ∈ (x.word s).senses ∧ x.context.purpose = .collective ∧
    (x.item l).tail = .an ∧ (g = .neuter ∨ (g = .fem ∧ (x.item l).patradi = false)) := by
  rw [compound_iff]
  constructor
  · rintro ⟨rfl,⟨k,h,e⟩,p⟩
    rcases p with ⟨rfl,c,j,v⟩ | ⟨_,_,b⟩
    · obtain ⟨rfl,n⟩ := e.mp rfl
      have a := j.mp rfl
      refine ⟨rfl,rfl,h.1,h.2.1,n,c,a,?_⟩
      rcases v with ⟨g',_⟩ | ⟨g',f,_⟩
      · exact .inl g'
      · exact .inr ⟨g',f⟩
    · cases b
  · rintro ⟨rfl,rfl,u,f,n,c,a,v⟩
    have src : Forms x ⟨s,.extension⟩ := ⟨u,f,.inl ⟨n,by simp [c]⟩⟩
    refine ⟨rfl,⟨.extension,src,iff_of_true rfl ⟨rfl,n⟩⟩,.inl ⟨rfl,c,iff_of_true rfl a,?_⟩⟩
    rcases v with h | ⟨h,t⟩
    · exact .inl ⟨h,.inr (by simp [a])⟩
    · exact .inr ⟨h,t,.inr (.inr a)⟩

section Checks

private def noun (k : String) (g : Nat) (s : List Sense := []) : Member :=
  {key := k,unitId := 1,vibhakti := .nom,object := 7,ground := g,senses := s}

/-- The class term in aśva-prakāṇḍa is submitted second. Conventional
commendation of its ground makes prakāṇḍa the head and neuter the
proposal. A transient compliment alone is insufficient here. -/
private def praise : Input :=
  {left := {word := {noun "prakāṇḍa" 2 [.conventionalPraise 1] with gender := .neuter}}
   right := {word := noun "aśva" 1 [.classNoun]}}

theorem mixed_gender :
    grammar.outputs praise =
      [.separate,.compound .right .left false (some ⟨.neuter,false⟩)] ∧
    grammar.outputs {praise with left.word.senses := [.praise 1]} = [] ∧
    grammar.outputs {praise with left.word.unitId := 9} = [] := by decide

private def injunction : Input :=
  {left := {word := {noun "pūrvāhṇa" 1 with object := 3,vibhakti := .loc}}
   right := {word := {noun "geya" 2 with affixes := [.yat],gender := .neuter}}
   context := {readings := [.injunction]}}

theorem locative_requirement :
    grammar.outputs injunction =
      [.separate,.compound .left .right false (some ⟨.neuter,false⟩)] ∧
    grammar.outputs {injunction with left.word.vibhakti := .gen} = [] ∧
    grammar.outputs {injunction with right.word.affixes := [.yat,.other 1]} = [] := by decide

/-- A constructed ambiguity in the analysed inputs. Both members
carry effective locatives and both orders pass 44. Each order
takes the gender of its own last occurrence. -/
private def locatives : Input :=
  {left := {word := {noun "vana" 1 with object := 3,vibhakti := .loc,gender := .neuter}}
   right := {word := {noun "kiṃśuka" 2 with vibhakti := .loc}}
   context := {readings := [.name]}}

theorem both_orders :
    grammar.outputs locatives =
      [.compound .left .right false (some ⟨.masc,false⟩),
       .compound .right .left false (some ⟨.neuter,false⟩)] ∧
    grammar.outputs {locatives with right.word.vibhakti := .nom} =
      [.compound .left .right false (some ⟨.masc,false⟩)] := by decide

private def namePair : Input :=
  {left := {word := noun "sapta" 1 [.numeral]}
   right := {word := noun "ṛṣi" 2}
   context := {readings := [.name]}}

/-- Naming alone gives neither separation nor dvigu. In the constructed
overlap test the same pair also has a taddhita purpose. The 51 route
survives without an ordinary gender proposal. -/
theorem two_sources :
    grammar.outputs namePair = [.compound .left .right false (some ⟨.masc,false⟩)] ∧
    grammar.outputs {namePair with context.purpose := .taddhita 4} =
      [.compound .left .right false (some ⟨.masc,false⟩),.compound .left .right true none] ∧
    grammar.outputs {namePair with context.readings := []} = [] := by decide

private def craftsmen : Input :=
  {left := {word := noun "takṣan" 2,tail := .an}
   right := {word := noun "pañca" 1 [.numeral]}
   context := {purpose := .collective}}

theorem collective_choices :
    grammar.outputs craftsmen =
      [.separate,.compound .right .left true (some ⟨.neuter,true⟩),
                 .compound .right .left true (some ⟨.fem,true⟩)] ∧
    grammar.outputs {craftsmen with right.word := noun "pūrva" 1 [.direction]} = [] := by
  decide

end Checks
end Panini.Whole.CaseHead
