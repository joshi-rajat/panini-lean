import Panini.Certified.CompoundSuffixes
import Panini.Certified.CompoundTails
import Panini.Certified.FinalMembers
import Panini.Certified.SpecialRelations
import Panini.Certified.PronounScope
import Panini.Certified.RootChanges

/-!
# Compound-final options, residual kap and the fixed forms

Start with an analyzed compound node as in Certified.CompoundsFinal.
Its SLP1 lexical keys distinguish complex members from several members
at this node. Grammatical classes, counted reference, number, gender,
register and semantic relations are supplied. The first calculation
joins the ḍac, ṣac and ac choices to the selected bahuvrīhi prescriptions
through the pāda series. It keeps the whole compound and distinguishes
a replacement, a marked internal ending and an external feminine suffix.
Use the ac and unchanged branches for the special sakthi pair as in
Whole.CompoundEnd and Whole.ThighTone. At 139 even a second reason for
lopa cannot remove the requirement of ṅīp.

The other samāsānta proposals at this or other nodes are a supplied
history. The current calculation adds its own actual proposals to this
history before asking about **residual** kap. This extends the earlier
window of Whole.FinalKap, whose calculation starts with 141. Direct
151–153 grants are checked for exclusion by 154, without emitting those
grants here. No other precedence, prohibitions on the resulting grants,
later shortening, sandhi or inflection is inferred by this calculation.

Separately, the stipulated ac and ic forms below give a concrete test
of the resulting compound class and the outer suP operation.

Local readings and contrasts in Certified.CompoundTails 113, 121–130,
135–140 and 154, Certified.CompoundsFinal 73, Certified.FinalMembers
128, Certified.SpecialRelations 77 and Certified.CompoundSuffixes 83–84.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.121.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.139.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.154.htm
-/

namespace Panini.Whole.CompoundTailsChoice
open Certified
open CompoundsFinal (Frame Result Suffix attach bare)
open CompoundTails

structure Input where
  f : Frame
  a : Facts := {}
  prior : History := ⟨0,[]⟩

/-- The external suffix is separate from every samāsānta. -/
abbrev Form := Output × Option String

def ask (x : Input) (o : Form) : Query := ⟨x.f,o.1,x.a⟩

inductive Ground where
  | counted | limb | plough | children | many | dharma | jaw | wound
  | knee | raised | smell | trace | simile | foot | pot | numeral
  deriving DecidableEq

def grounds : List Ground :=
  [.counted,.limb,.plough,.children,.many,.dharma,.jaw,.wound,
   .knee,.raised,.smell,.trace,.simile,.foot,.pot,.numeral]

/-- History indices are offsets from 5.4.68, not sūtra numbers. -/
def index : Ground → Fin 83
  | .counted => 5 | .limb => 45 | .plough => 53
  | .children => 54 | .many => 55 | .dharma => 56 | .jaw => 57 | .wound => 58
  | .knee => 61 | .raised => 62 | .smell => 67 | .trace => 68 | .simile => 69
  | .foot => 70 | .pot => 71 | .numeral => 72

def plain (x : Input) : Form := (retain x.f,none)

def edited (x : Input) : Ground → Form
  | .counted => ((attach x.f .dac,none),none)
  | .limb => (applyStep x.f (.affix sac),none)
  | .plough => (applyStep x.f (.affix .ac),none)
  | .children | .many => (applyStep x.f (.affix asic),none)
  | .dharma | .jaw | .wound => (applyStep x.f (.affix anic),none)
  | .knee | .raised => ((bare {x.f with right := "jYu"},some .jnu),none)
  | .smell | .trace | .simile => ((bare {x.f with right := "ganDi"},some .i),none)
  | .foot | .numeral => ((bare {x.f with right := "pAd"},some .lopa),none)
  | .pot => ((bare {x.f with right := "pAd"},some .lopa),some "NIp")

def tail (ext : Option String) : Ground → Query → Bool
  | .counted => fun q =>
      CompoundsFinal.run .dac false CompoundsFinal.countTest ⟨q.f,q.out.1⟩ && q.out.2 == none
  | .limb => run .bahu (.affix sac) false limbs
  | .plough => run .bahu (.affix .ac) true (fromPair trio ["hali","sakTi"])
  | .children => run .bahu (.affix asic) false (fromPair trio ["prajA","meDA"])
  | .many => run .bahu (.affix asic) false offspring
  | .dharma => run .bahu (.affix anic) false singlePrior
  | .jaw => run .bahu (.affix anic) false jaws
  | .wound => run .bahu (.affix anic) false hunt
  | .knee => run .bahu (.change .jnu) false (ending "jAnu" (afterWords ["pra","sam"]))
  | .raised => run .bahu (.change .jnu) true (ending "jAnu" (afterWords ["UrDva"]))
  | .smell => run .bahu (.change .i) false (ending "ganDa" scent)
  | .trace => run .bahu (.change .i) false (ending "ganDa" (fun _ a => a.smell == .smallAmount))
  | .simile => run .bahu (.change .i) false (ending "ganDa" odorSimile)
  | .foot => run .bahu (.change .lopa) false (ending "pAda" footSimile)
  | .pot => fun q => potFoot (q,ext)
  | .numeral => run .bahu (.change .lopa) false (ending "pAda" (fun f _ => countOrSu f))

def test (x : Input) (g : Ground) (o : Form) :=
  tail o.2 g (ask x o) && (g == .pot || o.2 == none)

def Evidence (x : Input) (g : Ground) (o : Form) :=
  let q := ask x o
  match g with
  | .counted => CompoundsFinal.countSpec ⟨x.f,o.1.1⟩ ∧ o.1.2 = none ∧ o.2 = none
  | .limb => limbsSpec q ∧ o.2 = none
  | .plough => ploughSpec q ∧ o.2 = none
  | .children => childrenSpec q ∧ o.2 = none
  | .many => offspringSpec q ∧ o.2 = none
  | .dharma => dharmaSpec q ∧ o.2 = none
  | .jaw => jawsSpec q ∧ o.2 = none
  | .wound => huntSpec q ∧ o.2 = none
  | .knee => kneeSpec q ∧ o.2 = none
  | .raised => raisedSpec q ∧ o.2 = none
  | .smell => scentSpec q ∧ o.2 = none
  | .trace => traceSpec q ∧ o.2 = none
  | .simile => odorSpec q ∧ o.2 = none
  | .foot => footSimileSpec q ∧ o.2 = none
  | .pot => potSpec (q,o.2)
  | .numeral => countFeetSpec q ∧ o.2 = none

theorem test_iff (x : Input) (g : Ground) (o : Form) :
    test x g o = true ↔ Evidence x g o := by
  cases g <;> simp only [test,beq_iff_eq,reduceCtorEq,if_false,if_true,tail,
    Bool.and_eq_true,Bool.or_eq_true,true_or,and_true,false_or,Evidence,CompoundsFinal.exactCount.iff_spec,exactLimbs.iff_spec,
    exactPlough.iff_spec,exactChildren.iff_spec,exactManyChildren.iff_spec,
    exactDharma.iff_spec,exactJambha.iff_spec,exactHunter.iff_spec,exactKnee.iff_spec,
    exactRaised.iff_spec,exactScent.iff_spec,exactTrace.iff_spec,exactOdorSimile.iff_spec,
    exactFootSimile.iff_spec,exactPotFoot.iff_spec,exactCountFeet.iff_spec,and_assoc]
  rfl

private theorem added (x : Input) (o : Form) (s : Suffix) :
    Added (ask x o) s ↔ o.1 = (attach x.f s,none) := by
  rcases o with ⟨⟨r,m⟩,_⟩
  change (m = none ∧ CompoundsFinal.Ends ⟨x.f,r⟩ s) ↔ _
  rw [← CompoundSuffixes.extension_iff,and_comm,Prod.mk.injEq]

private theorem changed (x : Input) (o : Form) (s : String) (t : Substitute) :
    Replaced (ask x o) s t ↔ o.1 = (bare {x.f with right := s},some t) := by
  rcases o with ⟨⟨r,m⟩,_⟩
  change (m = some t ∧ CompoundsFinal.Bare ⟨{x.f with right := s},r⟩) ↔ _
  rw [← CompoundSuffixes.unchanged_iff,and_comm,Prod.mk.injEq]

private theorem kept (x : Input) (o : Form) :
    Unchanged (ask x o) ↔ o.1 = retain x.f := by
  rcases o with ⟨⟨r,m⟩,_⟩
  change (m = none ∧ CompoundsFinal.Bare ⟨x.f,r⟩) ↔ _
  rw [← CompoundSuffixes.unchanged_iff,and_comm,retain,Prod.mk.injEq]

private theorem candidates {x : Input} {g : Ground} {o : Form} (h : Evidence x g o) :
    o = edited x g ∨ o = plain x := by
  cases g <;> simp only [Evidence,CompoundsFinal.countSpec,← CompoundSuffixes.extension_iff,
    limbsSpec,ploughSpec,childrenSpec,offspringSpec,dharmaSpec,jawsSpec,huntSpec,kneeSpec,
    raisedSpec,scentSpec,traceSpec,odorSpec,footSimileSpec,potSpec,countFeetSpec,
    added,changed,kept] at h
  · exact .inl (Prod.ext (Prod.ext h.1.2.2.2.2 h.2.1) h.2.2)
  · exact .inl (Prod.ext h.1.2.2.2 h.2)
  · rcases h with ⟨⟨_,_,_,a|a⟩,b⟩
    · exact .inl (Prod.ext a b)
    · exact .inr (Prod.ext a b)
  · exact .inl (Prod.ext h.1.2.2.2 h.2)
  · exact .inl (Prod.ext h.1.2.2.2.2.2 h.2)
  · exact .inl (Prod.ext h.1.2.2.2 h.2)
  · exact .inl (Prod.ext h.1.2.2.2.2 h.2)
  · exact .inl (Prod.ext h.1.2.2.2.2.2.2 h.2)
  · exact .inl (Prod.ext h.1.2.2.2 h.2)
  · rcases h with ⟨⟨_,_,_,a|a⟩,b⟩
    · exact .inl (Prod.ext a b)
    · exact .inr (Prod.ext a b)
  · exact .inl (Prod.ext h.1.2.2.2.2 h.2)
  · exact .inl (Prod.ext h.1.2.2.2 h.2)
  · exact .inl (Prod.ext h.1.2.2.2.2 h.2)
  · obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,a⟩,b⟩ := h
    exact .inl (Prod.ext a b)
  · obtain ⟨_,_,_,_,a,b⟩ := h
    exact .inl (Prod.ext a b)
  · exact .inl (Prod.ext h.1.2.2.2 h.2)

def offers (x : Input) (g : Ground) :=
  [edited x g, plain x].filter (test x g)

theorem offers_iff (x : Input) (g : Ground) (o : Form) :
    o ∈ offers x g ↔ Evidence x g o := by
  rw [offers,List.mem_filter,test_iff]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  exact and_iff_right_of_imp candidates

def raw (x : Input) :=
  grounds.flatMap fun g => (offers x g).map (g,·)

theorem raw_iff (x : Input) (g : Ground) (o : Form) :
    (g,o) ∈ raw x ↔ Evidence x g o := by
  have all (u : Ground) : u ∈ grounds := by cases u <;> decide
  simp [raw,List.mem_flatMap,offers_iff,all]

def Dominates (a b : Ground) :=
  (a = .plough ∧ b = .limb) ∨ (a = .pot ∧ (b = .foot ∨ b = .numeral))

def outranks (a b : Ground) :=
  (a == .plough && b == .limb) || (a == .pot && (b == .foot || b == .numeral))

def Displaced (x : Input) (g : Ground) :=
  ∃ h o, Evidence x h o ∧ Dominates h g

def survives (xs : List (Ground × Form)) (g : Ground) :=
  !(xs.any fun p => outranks p.1 g)

theorem survives_iff (x : Input) (g : Ground) :
    survives (raw x) g = true ↔ ¬ Displaced x g := by
  simp only [survives,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,
    Prod.exists,raw_iff,outranks,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    Displaced,Dominates]

def history (x : Input) : History :=
  ⟨x.prior.current,x.prior.earlier ++
    (raw x).map fun p => ⟨x.prior.current,index p.1,p.2.1⟩⟩

def Free (x : Input) :=
  (∀ e ∈ x.prior.earlier, e.occurrence ≠ x.prior.current) ∧
  ¬ (∃ g o, Evidence x g o) ∧
  ¬ Listed x.f x.a ∧ ¬ FeminineIn x.f x.a ∧ ¬ NadiOrR x.f x.a

theorem history_iff (x : Input) : Remainder (history x) x.f x.a ↔ Free x := by
  simp only [Remainder,history,List.forall_mem_append,List.forall_mem_map,
    Prod.forall,raw_iff,ne_eq,not_true_eq_false,Free,not_exists,and_assoc]

def fallback (x : Input) :=
  [((attach x.f kap,none),none),plain x].filter fun o =>
    remainder ⟨ask x o,history x⟩

def Remaining (x : Input) (o : Form) :=
  x.f.kind = .bahu ∧ Free x ∧ (Added (ask x o) kap ∨ Unchanged (ask x o)) ∧ o.2 = none

theorem fallback_iff (x : Input) (o : Form) :
    o ∈ fallback x ↔ Remaining x o := by
  have review : remainder ⟨ask x o,history x⟩ = true ↔
      x.f.kind = .bahu ∧ Free x ∧ (Added (ask x o) kap ∨ Unchanged (ask x o)) := by
    rw [exactRemainder.iff_spec,remainderSpec,← history_iff]
    rfl
  rw [fallback,List.mem_filter,review,Remaining]
  simp only [List.mem_cons,List.not_mem_nil,or_false,added,kept]
  constructor
  · rintro ⟨a,k,h,t⟩
    exact ⟨k,h,t,a.elim (fun b => congrArg Prod.snd b) (fun b => congrArg Prod.snd b)⟩
  · rintro ⟨k,h,t,b⟩
    exact ⟨t.imp (fun a => Prod.ext a b) (fun a => Prod.ext a b),k,h,t⟩

/-- Preserve every explanation in the history but list the same
visible answer just once. Different lexical routes can coincide. -/
def merge {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: xs => if a ∈ xs then merge xs else a :: merge xs

theorem mem_merge {α : Type} [DecidableEq α] (a : α) (xs : List α) :
    a ∈ merge xs ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons b xs h =>
    rw [merge,List.mem_cons]
    split
    · rename_i hb
      rw [h]
      exact (or_iff_right_of_imp (fun e => e.symm ▸ hb)).symm
    · rw [List.mem_cons,h]

theorem unique {α : Type} [DecidableEq α] (xs : List α) : (merge xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs h =>
    rw [merge]
    split
    · exact h
    · rename_i ha
      rw [List.nodup_cons,mem_merge]
      exact ⟨ha,h⟩

def select (x : Input) :=
  let all := raw x
  merge (((all.filter fun p => survives all p.1).map Prod.snd) ++ fallback x)

def Licensed (x : Input) (o : Form) :=
  (∃ g, Evidence x g o ∧ ¬ Displaced x g) ∨ Remaining x o

-- connects: Panini.Certified.CompoundsFinal | Panini.Certified.CompoundTails | select_iff | A counted ḍac proposal and even an optional unchanged ending enter the history that closes residual kap at this node.
theorem select_iff (x : Input) (o : Form) :
    o ∈ select x ↔ Licensed x o := by
  simp [select,mem_merge,Licensed,fallback_iff,List.mem_filter,raw_iff,survives_iff]

/-! ## The outer boundary of a stipulated compound

Inspect a following nominative singular ending. The additional
avyayībhāva designation in the ic list belongs to the compound even
when the ic itself has disappeared. An ac stem in this class has a
short final a, so am supersedes the ordinary luk. Other classes are
left for ordinary inflection. Use only these grounds for indeclinability.

Kāśikā at 1.1.41 and 2.4.82–83 as in Certified.PronounScope and
Certified.RootChanges. The last-letter test uses the same short a in
SLP1 (ac) and in the IAST catalogue (ic).
-/

open RootChanges (Operation)

def avyaya (b : Bool) :=
  PronounScope.via .byCompound [if b then .compound .avyayibhava else .other]

def outer (b : Bool) (s : String) (op : Operation) : RootChanges.Boundary :=
  ⟨if avyaya b then .avyayibhava else .other,
    s.toList.getLast? == some 'a',.sup .first .sg,op⟩

def action (b : Bool) (s : String) : Operation :=
  if RootChanges.compoundStep (outer b s .am) then .am
  else if RootChanges.avyayaBase (outer b s .luk) then .luk
  else .retain

def Outside (b : Bool) (s : String) (op : Operation) :=
  (b = false ∧ op = .retain) ∨
  (b = true ∧ ((s.toList.getLast? = some 'a' ∧ op = .am) ∨
    (s.toList.getLast? ≠ some 'a' ∧ op = .luk)))

theorem action_iff (b : Bool) (s : String) (op : Operation) :
    action b s = op ↔ Outside b s op := by
  have k : avyaya b = true ↔ b = true := by
    rw [avyaya,PronounScope.exactAvyayibhava.iff_spec,PronounScope.compoundSpec,
      ← List.getLast?_eq_some_iff]
    cases b <;> simp
  have a : RootChanges.compoundStep (outer b s .am) = true ↔
      b = true ∧ s.toList.getLast? = some 'a' := by
    rw [RootChanges.exactCompound.iff_spec]
    cases b <;> simp [RootChanges.compoundSpec,outer,k]
  have l : RootChanges.avyayaBase (outer b s .luk) = true ↔ b = true := by
    rw [RootChanges.exactAvyaya.iff_spec]
    cases b <;> simp [RootChanges.avyayaSpec,outer,k]
  cases b <;> by_cases h : s.data.getLast? = some 'a' <;>
    simp [action,Outside,a,l,h,eq_comm]

/-! Ordinary members for 77 and 83 are already grouped. For 84
the .other input with an empty earlier portion stores the uncombined
pair. It is this rule that builds a node after the two deletions.
The areas and the two lengths respectively share a unit. -/

open SpecialRelations.Fixed (Reading)
open CompoundSuffixes (AnuUse)

structure Request where
  f : Frame
  reading : Reading := .other
  anu : AnuUse := .other
  drawn : Bool := false
  vehicleLength : Nat := 0
  oxLength : Nat := 0
  altar : Bool := false
  adapted : Bool := false
  oldArea : Nat := 0
  newArea : Nat := 0

abbrev Stem := Result × String

def catalogue (x : Request) (o : Stem) : SpecialRelations.Fixed.Request :=
  ⟨⟨x.f,o.1⟩,x.reading,o.2.toList⟩

def wagon (x : Request) (o : Stem) : CompoundSuffixes.Vehicle :=
  ⟨x.f,x.anu,x.drawn,compare x.vehicleLength x.oxLength,o.1,o.2 ++ "m"⟩

def size (x : Request) (o : Stem) : CompoundSuffixes.Measure :=
  ⟨x.f.left,x.f.right,x.altar,x.adapted,x.oldArea,x.newArea,o.1,o.2⟩

def acTest (x : Request) (o : Stem) :=
  SpecialRelations.Fixed.fixedAc (catalogue x o) ||
  CompoundSuffixes.along (wagon x o) ||
  (x.f.kind == .other && x.f.earlier.isEmpty && CompoundSuffixes.scale (size x o))

def EqualLength (x : Request) (o : Stem) :=
  x.f.kind = .avyayi ∧ x.f.earlier = [] ∧ x.f.left = "anu" ∧ x.f.right = "go" ∧
  x.anu = .length ∧ x.drawn = true ∧ x.vehicleLength = x.oxLength ∧
  CompoundsFinal.Ends ⟨x.f,o.1⟩ .ac ∧ o.2 = "anugava"

def Ac (x : Request) (o : Stem) :=
  SpecialRelations.Fixed.FixedAcSpec (catalogue x o) ∨ EqualLength x o ∨
  (x.f.kind = .other ∧ x.f.earlier = [] ∧ CompoundSuffixes.scaleSpec (size x o))

theorem acTest_iff (x : Request) (o : Stem) : acTest x o = true ↔ Ac x o := by
  have m : o.2 ++ "m" = "anugavam" ↔ o.2 = "anugava" := by
    constructor
    · intro h
      have t := congrArg String.toList h
      change _ = ("anugava" ++ "m").toList at t
      have d : o.2.data = "anugava".data :=
        List.append_cancel_right (as := o.2.data) (cs := "anugava".data) (bs := ['m']) t
      exact congrArg String.mk d
    · intro h
      rw [h]
      rfl
  have c : compare x.vehicleLength x.oxLength = .eq ↔ x.vehicleLength = x.oxLength :=
    Nat.compare_eq_eq
  simp only [acTest,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,
    SpecialRelations.Fixed.exactFixedAc.iff_spec,CompoundSuffixes.exactAlong.iff_spec,
    CompoundSuffixes.exactAltar.iff_spec,CompoundSuffixes.alongSpec,wagon,m,c,
    Ac,EqualLength,or_assoc,and_assoc]

def altarForm (x : Request) : Stem :=
  let t := (x.f.right.dropRight 1).dropRight 2
  (attach {kind := .other,left := x.f.left,right := t} .ac,x.f.left ++ t ++ "A")

def acPool (x : Request) : List Stem :=
  (attach x.f .ac,x.f.left ++ x.f.right.dropRight 1 ++ "ava") :: altarForm x ::
  ((SpecialRelations.Fixed.items.filter fun i => i.left == x.f.left).map fun i =>
    (attach x.f .ac,i.body ++ "a"))

theorem in_pool (x : Request) (o : Stem) (h : Ac x o) : o ∈ acPool x := by
  rw [acPool,List.mem_cons,List.mem_cons]
  rcases h with ⟨e,i,hi,_,_,_,l,_,s⟩|⟨_,_,l,r,_,_,_,e,s⟩|⟨_,_,a⟩
  · right
    right
    have w : i.body.toList ++ ['a'] = o.2.toList :=
      (SpecialRelations.Fixed.spell ..).mpr s
    have u := (CompoundSuffixes.extension_iff x.f .ac o.1).mpr e
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,beq_iff_eq.mpr l.symm⟩,
      Prod.ext u.symm (congrArg String.mk w)⟩
  · left
    refine Prod.ext ((CompoundSuffixes.extension_iff ..).mpr e) ?_
    change o.2 = x.f.left ++ x.f.right.dropRight 1 ++ "ava"
    rw [l,r,s]
    rfl
  · right
    left
    simp only [CompoundSuffixes.scaleSpec,size] at a
    rcases a with ⟨_,_,r,_,⟨l,_,e,s⟩|⟨l,_,e,s⟩⟩ <;>
      rw [altarForm,l,r] <;> exact Prod.ext e s

def acForms (x : Request) :=
  (merge ((acPool x).filter (acTest x))).map fun o => (o,action (o.1.kind == .avyayi) o.2)

-- connects: Panini.Certified.SpecialRelations | Panini.Certified.CompoundSuffixes | ac_iff | Fixed ac, the ox-drawn comparison and the ritual pair preserve their stipulated bodies and feed the outer boundary.
-- connects: Panini.Certified.CompoundSuffixes | Panini.Certified.RootChanges | ac_iff | The equal-length pair gives a short-a avyayībhāva with am while the feminine altar citation remains outside this operation.
theorem ac_iff (x : Request) (o : Stem) (op : Operation) :
    (o,op) ∈ acForms x ↔ Ac x o ∧ Outside (o.1.kind == .avyayi) o.2 op := by
  simp only [acForms,List.mem_map,mem_merge,List.mem_filter,Prod.mk.injEq,acTest_iff,action_iff]
  constructor
  · rintro ⟨_,⟨_,h⟩,rfl,k⟩
    exact ⟨h,k⟩
  · rintro ⟨h,k⟩
    exact ⟨o,⟨in_pool _ _ h,h⟩,rfl,k⟩

def icForms (x : FinalMembers.Input) :=
  ((FinalMembers.build x.pair).filter fun r => FinalMembers.run ⟨x,r⟩).map fun r =>
    (r,action (r.designation == .avyayibhava) r.form)

theorem icShape (x : FinalMembers.Input) (r : FinalMembers.Product)
    (h : FinalMembers.Rule ⟨x,r⟩) :
    r ∈ FinalMembers.build x.pair ∧ r.designation = .avyayibhava ∧
    r.form.toList.getLast? ≠ some 'a' := by
  have m : FinalMembers.Entry.mk x.pair x.kind r ∈ FinalMembers.catalogue := h.2.2.2.1
  have ok : FinalMembers.catalogue.all (fun i =>
      i.result.designation == .avyayibhava && i.result.form.toList.getLast? != some 'a') = true :=
    by decide
  have b := List.all_eq_true.mp ok _ m
  exact ⟨((FinalMembers.catalogue_iff ..).mp m).2,
    beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp b).1,
    bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp b).2⟩

-- connects: Panini.Certified.FinalMembers | Panini.Certified.RootChanges | ic_iff | Both ayac alternatives of a warranted ubha use take outer luk even where ic has disappeared.
theorem ic_iff (x : FinalMembers.Input) (r : FinalMembers.Product) (op : Operation) :
    (r,op) ∈ icForms x ↔ FinalMembers.Rule ⟨x,r⟩ ∧ op = .luk := by
  simp only [icForms,List.mem_map,List.mem_filter,Prod.mk.injEq,
    FinalMembers.exactDvidandi.iff_spec,action_iff]
  constructor
  · rintro ⟨_,⟨_,h⟩,rfl,k⟩
    obtain ⟨_,d,a⟩ := icShape _ _ h
    refine ⟨h,?_⟩
    rcases k with ⟨t,_⟩|⟨_,⟨t,_⟩|⟨_,u⟩⟩
    · rw [d] at t
      contradiction
    · exact (a t).elim
    · exact u
  · rintro ⟨h,rfl⟩
    obtain ⟨b,d,a⟩ := icShape _ _ h
    exact ⟨r,⟨b,h⟩,rfl,.inr ⟨beq_iff_eq.mpr d,.inr ⟨a,rfl⟩⟩⟩

/-! ## Consequences and checks -/

theorem no_second_choice {x : Input} {o : Form} {g : Ground}
    (h : o ∈ offers x g) : fallback x = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  exact ((fallback_iff x p).mp hp).2.1.2.1 ⟨g,o,(offers_iff ..).mp h⟩

/-- Even if a second rule supplies the deletion independently,
no selected lopa can evade the external suffix at a 139 site. -/
theorem obligatory {x : Input} {u o : Form} (pot : Evidence x .pot u)
    (h : o ∈ select x) (del : o.1.2 = some .lopa) : o.2 = some "NIp" := by
  rcases (select_iff ..).mp h with ⟨g,e,d⟩|r
  · have off : g ≠ .foot ∧ g ≠ .numeral :=
      ⟨fun h => d ⟨.pot,u,pot,.inr ⟨rfl,.inl h⟩⟩,
       fun h => d ⟨.pot,u,pot,.inr ⟨rfl,.inr h⟩⟩⟩
    rcases candidates e with rfl|rfl
    · cases g <;> simp [edited,applyStep] at off del ⊢
    · contradiction
  · exact (r.2.1.2.1 ⟨.pot,u,pot⟩).elim

private def pair (l r : String) : Input :=
  {f := {kind := .bahu,left := l,right := r}}

private def raised := pair "UrDva" "jAnu"
private def thigh : Input := {pair "su" "sakTi" with a := {svanga := true}}
private def born : Input := {pair "bahu" "prajA" with f.vedic := true}
private def counted : Input := {pair "upa" "daSan" with f.sense := .counted}
private def feet : Input :=
  {pair "Sata" "pAda" with f.numeral := true, a := {feminine := true}}

theorem alternatives :
    select raised = [((⟨.bahu,[.member "UrDva",.member "jYu"]⟩,some .jnu),none),
      plain raised] ∧
    fallback raised = [] ∧
    select (pair "sam" "jAnu") =
      [((⟨.bahu,[.member "sam",.member "jYu"]⟩,some .jnu),none)] ∧
    select thigh = [((attach thigh.f .ac,none),none),plain thigh] ∧
    select born = [((attach born.f asic,none),none)] ∧
    select counted = [((attach counted.f .dac,none),none)] ∧
    select feet = [((⟨.bahu,[.member "Sata",.member "pAd"]⟩,some .lopa),some "NIp")] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def incense : Input :=
  {pair "su" "ganDa" with f.comparison := .leftStandard, a := {smell := .intrinsic}}

private def outside : Input :=
  {pair "su" "ganDa" with a := {smell := .extrinsic}}

theorem overlap :
    (raw incense).length = 2 ∧
    select incense = [((⟨.bahu,[.member "su",.member "ganDi"]⟩,some .i),none)] ∧
    select outside = [((attach outside.f kap,none),none),plain outside] ∧
    offers {born with f.vedic := false} .many = [] ∧
    offers {pair "sva" "Darma" with f.earlier := ["parama"]} .dharma = [] ∧
    offers {pair "soma" "jamBa" with a := {jambha := .tooth}} .jaw = [] ∧
    offers {pair "dakziRa" "Irma" with a := {wound := true}} .wound = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def vehicle : Request :=
  {f := {kind := .avyayi,left := "anu",right := "go"},anu := .length,
   drawn := true,vehicleLength := 9,oxLength := 9}

private def altar : Request :=
  {f := {kind := .other,left := "dvis",right := "tAvatI"},
   altar := true,adapted := true,oldArea := 17,newArea := 34}

private def dog : Request :=
  {f := {kind := .avyayi,left := "upa",right := "Svan"},reading := .proximity}

theorem readings :
    acForms vehicle = [((attach vehicle.f .ac,"anugava"),.am)] ∧
    acForms {vehicle with oxLength := 10} = [] ∧
    acForms {vehicle with anu := .behind} = [] ∧
    acForms dog = [((attach dog.f .ac,"upaSuna"),.am)] ∧
    acForms {dog with reading := .other} = [] ∧
    acForms altar =
      [((⟨.other,[.member "dvis",.member "tAv",.suffix .ac]⟩,"dvistAvA"),.retain)] ∧
    acForms {altar with newArea := 51} = [] ∧
    icForms FinalMembers.hall = [] ∧
    icForms FinalMembers.blow = [(FinalMembers.twoSticks,.luk)] ∧
    icForms FinalMembers.wrestling =
      [(⟨"ubhābāhu","ic",true,false,.avyayibhava⟩,.luk),
       (⟨"ubhayābāhu","ic",true,true,.avyayibhava⟩,.luk)] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.CompoundTailsChoice
