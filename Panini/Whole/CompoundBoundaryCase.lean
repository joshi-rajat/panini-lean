import Panini.Certified.CaseRetention
import Panini.Certified.NominalBases
import Panini.Certified.RootChanges
import Panini.Grammar.Phonemes

/-!
# Which ending survives at the join, and what does the outer ending see?

Start from an analysed compound junction, or a directly attached
nominal derivative in the time or tva constructions. A retained slot
has the precise technical sup of the source cell. Its local realization
(base allomorph and exponent) is supplied separately. In particular the
two readings karṇe-japa and karṇa-japa would have *different* left
contexts for the ending. The usage query checks the whole cited reading
of this construction, before outer inflection. A bare reading in the
residual scope of 6.3.14 needs evidence just as a retained one does.

We use the readings of Certified.CaseRetention and Certified.NominalBases.
The name restriction 10 narrows 9. The option in 13 relaxes 12.
The specific ja and residence rules supply their own outcomes. The
prohibitions 19–20 bar retention by 14, leaving other independent
grounds intact. For overlapping descriptions we require every remaining
obligatory retention, then allow specific options, then ask for usage
in the residual kṛt domain. Outside these grounds use ordinary internal
luk. This convention also defines results on synthetic overlapping
inputs. The genitive provisions of 21–24 are outside this fragment.
See Whole.Retention for them, Whole.TimeBirth for the derivation of ja,
and Whole.KeptCase for the two derivations of bandha.

The IAST lexical keys and the SLP1 citation stems must agree. The sup
cell, lexical and derivational analysis, register, usage records and
resolved outer ending come from upstream. All surface pieces are SLP1
at the stages indicated, with no general sandhi, final consonant loss,
or further inflection. These tests neither form compounds from raw text
nor reconstruct usage absent from the supplied readings.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.20.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
-/

namespace Panini.Whole.CompoundBoundaryCase

open Batch Certified CaseRetention
open B063 (Case Count sup)
open NominalBases (Text w)
open Grammar.Phonemes (slpToIAST?)

structure Input where
  f : Frame
  row : Case
  number : Count := .sg
  left : Text
  right : Text
  oblique : Text
  exponent : Text
  event : Nat := 0
  citations : List (Nat × Text) := []
  outer : StemLength.Sup := .other
  feminine : NominalBases.Feminine := .other
  connected : Bool := true
  pilu : Bool := false

def Input.slot (x : Input) := some (sup x.row x.number)
def ask (x : Input) (v : Option String) : Query := ⟨x.f,x.row,x.number,v⟩
def kept (x : Input) := ask x x.slot
def bare (x : Input) := ask x none

private theorem retained (x : Input) : Retained (kept x) :=
  ⟨_,rfl,(B063.readSupIff ..).mpr rfl⟩

private theorem either (x : Input) : EitherForm (kept x) := .inl (retained x)

private theorem deleted (x : Input) : Deleted (bare x) := rfl

private theorem not_kept (x : Input) : ¬Retained (bare x) := by
  simp [Retained,bare,ask]

def fixedCase (x : Input) :=
  source (kept x) ||
  atMember .instr four .preserve (kept x) ||
  atMember .instr mind .preserve (kept x) ||
  atMember .instr command .preserve (kept x) ||
  atMember .instr completes .preserve (kept x) ||
  atMember .dat (term "ātman") .preserve (kept x) ||
  atMember .dat (term "para") .preserve (kept x)

def FixedCase (x : Input) :=
  Internal x.f ∧
  ((x.row = .abl ∧ x.number = .sg ∧ Stoka x.f.left) ∨
   (x.row = .instr ∧
     (x.f.left.key = "ojas" ∨ x.f.left.key = "sahas" ∨ x.f.left.key = "ambhas" ∨
      x.f.left.key = "tamas" ∨
      (x.f.left.key = "manas" ∧ (Named x.f.usage ∨ x.f.right.key = "ājñāyin")) ∨
      (x.f.left.key = "ātman" ∧ x.f.right.ordinalSuffix = true))) ∨
   (x.row = .dat ∧ x.f.usage = .grammar ∧
     (x.f.left.key = "ātman" ∨ x.f.left.key = "para")))

theorem fixed_iff (x : Input) : fixedCase x = true ↔ FixedCase x := by
  simp only [fixedCase,Bool.or_eq_true,exactSource.iff_spec,exactInstrument.iff_spec,
    exactMind.iff_spec,exactCommand.iff_spec,exactOrdinal.iff_spec,exactSelf.iff_spec,
    exactOther.iff_spec,Source,Instrument,Mind,Command,Completes,Terminology,retained,and_true]
  simp only [At,kept,ask,FixedCase]
  by_cases h : Internal x.f <;> cases e : x.row <;>
    simp [h,e,or_assoc,and_or_left]

def nameGrant (x : Input) :=
  locative (fun f => f.usage.isName) .preserve (kept x) && !due (bare x)

def Exception (f : Frame) :=
  (east f = true ∧ Begins f.right ∧ ¬ Tax f) ∨
  (Tax f ∧ Begins f.right ∧ ¬ east f = true) ∨
  (east f = true ∧ Tax f ∧ ¬ Begins f.right)

theorem name_iff (x : Input) :
    nameGrant x = true ↔ Locative (kept x) ∧ Named x.f.usage ∧ ¬Exception x.f := by
  simp only [nameGrant,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    exactDesignation.iff_spec,exactDues.iff_spec,Designation,Dues,retained,not_kept,
    deleted,and_true,and_false,false_or]
  change (Locative (kept x) ∧ Named x.f.usage) ∧
    ¬ (Locative (kept x) ∧ Named x.f.usage ∧ Exception x.f) ↔ _
  exact ⟨fun ⟨⟨l,u⟩,h⟩ => ⟨l,u,fun e => h ⟨l,u,e⟩⟩,
    fun ⟨l,u,h⟩ => ⟨⟨l,u⟩,fun z => h z.2.2⟩⟩

def bound (x : Input) := locative bond .optional (kept x)
def Bound (x : Input) :=
  Locative (kept x) ∧ x.f.right.key = "bandha" ∧ x.f.right.affix = "ghañ"

theorem bound_iff (x : Input) : bound x = true ↔ Bound x := by
  simp only [bound,exactBond.iff_spec,Bond,either,and_true]
  rfl

def required (x : Input) :=
  fixedCase x || nameGrant x ||
  atMember .loc middle .preserve (kept x) ||
  (locative limb .preserve (kept x) && !bound x) ||
  CaseRetention.run .loc fixedJa .preserve (kept x)

def Required (x : Input) :=
  FixedCase x ∨
  (Locative (kept x) ∧ Named x.f.usage ∧ ¬Exception x.f) ∨
  (At (kept x) .loc ∧ x.f.left.key = "madhya" ∧ x.f.right.key = "guru") ∨
  ((Locative (kept x) ∧ x.f.left.sense = .bodyPart ∧ x.f.left.key ≠ "mūrdhan" ∧
    x.f.left.key ≠ "mastaka" ∧ x.f.right.key ≠ "kāma") ∧ ¬Bound x) ∨
  (Birth (kept x) ∧ x.f.left.key ∈ ["prāvṛṣ","śarad","kāla","div"])

theorem required_iff (x : Input) : required x = true ↔ Required x := by
  simp only [required,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    fixed_iff,name_iff,exactMiddle.iff_spec,exactBodyPart.iff_spec,bound_iff,
    exactBirth.iff_spec,Middle,Limb,FirstJa,retained,and_true,or_assoc,Required,
    List.mem_cons,List.not_mem_nil,or_false]
  rfl

def optional (x : Input) :=
  bound x || CaseRetention.run .loc freeJa .optional (kept x) ||
  CaseRetention.run .loc temporal .optional (kept x) ||
  locative residence .optional (kept x)

def Optional (x : Input) :=
  Bound x ∨
  (Birth (kept x) ∧ x.f.left.key ∈ ["varṣa","kṣara","śara","vara"]) ∨
  (x.row = .loc ∧ Suitable x.f.left ∧ x.f.left.sense = .time ∧ NextTime x.f) ∨
  (Locative (kept x) ∧ x.f.left.sense ≠ .time ∧ x.f.right.key ∈ ["śaya","vāsa","vāsin"])

theorem optional_iff (x : Input) : optional x = true ↔ Optional x := by
  simp only [optional,Bool.or_eq_true,bound_iff,exactOtherBirth.iff_spec,
    exactTime.iff_spec,exactResidence.iff_spec,SecondJa,Temporal,Residence,either,and_true,
    or_assoc,Optional,List.mem_cons,List.not_mem_nil,or_false]
  rfl

def veto (x : Input) :=
  CaseRetention.run .loc prohibited .remove (bare x) ||
  CaseRetention.run .loc standing .remove (bare x)

def Veto (x : Input) :=
  x.row = .loc ∧ Domain x.f ∧
    (((x.f.right.suffixSegment = "in" ∨ x.f.right.key = "siddha" ∨
       x.f.right.root = some "bandh") ∧
      ¬ (Suitable x.f.left ∧
        ((x.f.right.key = "bandha" ∧ x.f.right.affix = "ghañ") ∨
         (x.f.left.sense ≠ .time ∧ x.f.right.key ∈ ["śaya","vāsa","vāsin"])))) ∨
     (x.f.right.key = "stha" ∧ x.f.vedic = false))

theorem veto_iff (x : Input) : veto x = true ↔ Veto x := by
  simp only [veto,Bool.or_eq_true,exactProhibition.iff_spec,exactStanding.iff_spec,
    Prohibition,Standing,deleted,and_true]
  simp only [bare,ask,Veto,List.mem_cons,List.not_mem_nil,or_false,← and_or_left]

/-! ## Selection at a single sup -/

def cell : Case → RootChanges.GrCase
  | .nom => .first | .acc => .second | .instr => .third | .dat => .fourth
  | .abl => .fifth | .gen => .sixth | .loc => .seventh

def number : Count → RootChanges.Number
  | .sg => .sg | .du => .du | .pl => .pl

def site (x : Input) : RootChanges.Internal :=
  ⟨.sup (cell x.row) (number x.number),
    if x.f.atSite == .external then .external else .pratipadika,.luk⟩

def ready (x : Input) :=
  RootChanges.internalLuk (site x) &&
  slpToIAST? (String.mk x.left) == some x.f.left.key &&
  slpToIAST? (String.mk x.right) == some x.f.right.key &&
  match x.f.atSite with
  | .suffix a =>
    (a == "tva" && x.right == w "tva") ||
    CaseRetention.run .loc temporal .optional (kept x)
  | _ => true

def Ready (x : Input) :=
  x.f.atSite ≠ .external ∧
  slpToIAST? (String.mk x.left) = some x.f.left.key ∧
  slpToIAST? (String.mk x.right) = some x.f.right.key ∧
  (∀ a, x.f.atSite = .suffix a →
    (a = "tva" ∧ x.right = w "tva") ∨
    (x.row = .loc ∧ Suitable x.f.left ∧ x.f.left.sense = .time ∧ NextTime x.f))

theorem ready_iff (x : Input) : ready x = true ↔ Ready x := by
  have i : RootChanges.internalLuk (site x) = true ↔ x.f.atSite ≠ .external := by
    rw [RootChanges.exactInternal.iff_spec]
    cases e : x.f.atSite <;> simp [RootChanges.internalSpec,site,e]
  rw [ready,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,i]
  cases h : x.f.atSite with
  | suffix a =>
    simp [Ready,h,exactTime.iff_spec,Temporal,either,and_assoc]
    exact fun _ _ => Iff.rfl
  | _ => simp [Ready,h]

def residual (x : Input) :=
  x.row == .loc && inDomain x.f

def Residual (x : Input) := x.row = .loc ∧ Domain x.f

theorem residual_iff (x : Input) : residual x = true ↔ Residual x := by
  simp [residual,inDomain,Residual,Domain,Option.isSome_iff_exists]

def front (x : Input) (b : Bool) := if b then x.oblique ++ x.exponent else x.left

def caseNo : Case → Nat
  | .nom => 1 | .acc => 2 | .instr => 3 | .dat => 4
  | .abl => 5 | .gen => 6 | .loc => 7

def cited (x : Input) (b : Bool) : NominalBases.Locative :=
  ⟨x.f.atSite == .member .tatpurusa,x.f.right.root.isSome,
   caseNo x.row,x.exponent,if b then x.exponent else [],
   ⟨x.event,if b then x.oblique else x.left,x.right,x.citations⟩⟩

def Cited (x : Input) (b : Bool) := (x.event,front x b ++ x.right) ∈ x.citations

theorem cited_iff (x : Input) (b : Bool) :
    NominalBases.locative (cited x b) = true ↔ Residual x ∧ Cited x b := by
  rw [NominalBases.exactLocative.iff_spec]
  have att (e : NominalBases.Evidence) (o : Text) :
      NominalBases.Attested e o ↔ (e.construction,e.left ++ o ++ e.right) ∈ e.citations := by
    simp only [NominalBases.Attested,List.append_assoc]
    constructor
    · rintro ⟨⟨i,t⟩,h,rfl,rfl⟩
      exact h
    · exact fun h => ⟨_,h,rfl,rfl⟩
  have c : caseNo x.row = 7 ↔ x.row = .loc := by cases x.row <;> decide
  cases b <;> simp [att,cited,Residual,Domain,Cited,front,Option.isSome_iff_exists,c,
    and_assoc,and_comm,and_left_comm]

def choose (x : Input) : Bool → Bool
  | true => required x || optional x || (!veto x && NominalBases.locative (cited x true))
  | false => !required x &&
      (optional x || veto x || !residual x || NominalBases.locative (cited x false))

def Choose (x : Input) : Bool → Prop
  | true => Required x ∨ Optional x ∨ (¬Veto x ∧ Residual x ∧ Cited x true)
  | false => ¬Required x ∧
      (Optional x ∨ Veto x ∨ ¬Residual x ∨ Cited x false)

-- connects: Panini.Certified.CaseRetention | Panini.Certified.NominalBases | choose_iff | Explicit exceptions and prohibitions decide when a cited locative at this junction may survive or disappear.
theorem choose_iff (x : Input) (b : Bool) : choose x b = true ↔ Choose x b := by
  cases b <;> simp only [choose,Choose,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,required_iff,optional_iff,veto_iff,cited_iff,residual_iff,or_assoc]
  by_cases h : Residual x <;> simp [h]

/-- Missing usage can stop a residual case. It cannot manufacture
a free option, and a categorical exclusion needs no citation. -/
theorem no_reading (x : Input) :
    (¬∃ b, Choose x b) ↔
      ¬Required x ∧ ¬Optional x ∧ ¬Veto x ∧ Residual x ∧ ¬Cited x true ∧ ¬Cited x false := by
  have both : (∃ b, Choose x b) ↔ Choose x true ∨ Choose x false := by
    constructor
    · rintro ⟨_|_,h⟩
      · exact .inr h
      · exact .inl h
    · exact fun h => h.elim (fun a => ⟨_,a⟩) (fun a => ⟨_,a⟩)
  rw [both]
  by_cases a : Required x
  · simp [Choose,a]
  by_cases b : Optional x
  · simp [Choose,a,b]
  by_cases c : Veto x
  · simp [Choose,a,b,c]
  by_cases d : Residual x <;> simp [Choose,a,b,c,d]

/-! ## An exposed feminine vowel

After luk the stem itself is at the join. Keep both quantities only
when the corresponding *whole* readings are supplied. Evidence for
the locative ending is checked at its own earlier stage. -/

def follows : Junction → NominalBases.Follows
  | .member _ => .member
  | .suffix a => if a == "tva" then .tva else .other
  | .external => .other

def female (x : Input) (l : Text) (c out : Char) : NominalBases.Female :=
  ⟨x.feminine,c,follows x.f.atSite,x.f.usage.isName,x.f.vedic,
    ⟨x.event,l,x.right,x.citations⟩,out⟩

def testQuantity (q : NominalBases.Female) :=
  (q.follows == .member && (q.name || q.vedic) && NominalBases.short q) ||
  (q.follows == .tva && q.vedic && NominalBases.short q)

def Environment (x : Input) :=
  (Internal x.f ∧ (Named x.f.usage ∨ x.f.vedic = true)) ∨
    (x.f.atSite = .suffix "tva" ∧ x.f.vedic = true)

def Feminine (x : Input) (c : Char) :=
  (x.feminine = .ngi ∧ c = 'I') ∨ (x.feminine = .ap ∧ c = 'A')

def Reading (x : Input) (l : Text) (c out : Char) :=
  Environment x ∧
    ((x.feminine = .ngi ∧ c = 'I' ∧ (out = 'I' ∨ out = 'i')) ∨
     (x.feminine = .ap ∧ c = 'A' ∧ (out = 'A' ∨ out = 'a'))) ∧
    (x.event,l ++ out :: x.right) ∈ x.citations

private theorem environment (x : Input) :
    ((follows x.f.atSite = .member ∧ (x.f.usage.isName = true ∨ x.f.vedic = true)) ∨
      (follows x.f.atSite = .tva ∧ x.f.vedic = true)) ↔ Environment x := by
  have u : x.f.usage.isName = true ↔ Named x.f.usage := by
    cases x.f.usage <;> simp [B144.Usage.isName,Named]
  cases h : x.f.atSite with
  | suffix a => by_cases e : a = "tva" <;> simp [Environment,follows,Internal,h,e]
  | _ => simp [Environment,follows,Internal,h,u]

theorem quantity_iff (x : Input) (l : Text) (c out : Char) :
    testQuantity (female x l c out) = true ↔ Reading x l c out := by
  have first := NominalBases.exactFeminine.iff_spec (female x l c out)
  have second := NominalBases.exactTva.iff_spec (female x l c out)
  rw [testQuantity,Bool.or_eq_true,first,second]
  have att : NominalBases.Attested (female x l c out).evidence [out] ↔
      (x.event,l ++ out :: x.right) ∈ x.citations := by
    constructor
    · rintro ⟨⟨i,t⟩,h,rfl,rfl⟩
      exact h
    · exact fun h => ⟨_,h,rfl,rfl⟩
  rw [← and_assoc,← and_assoc (a := (female x l c out).follows = .tva),← or_and_right]
  simp only [NominalBases.Short,Reading,female,environment]
  exact and_congr_right fun _ => and_congr_right fun _ => att

def subject (x : Input) (c : Char) :=
  let q := female x [] c c
  (q.follows == .member && (q.name || q.vedic) || q.follows == .tva && q.vedic) &&
  [(NominalBases.Feminine.ngi,'I'),(.ap,'A')].contains (q.origin,c)

theorem subject_iff (x : Input) (c : Char) : subject x c = true ↔ Environment x ∧ Feminine x c := by
  simp [subject,female,environment,Feminine]

def quantities (x : Input) (l : Text) (c : Char) :=
  [c,if c == 'I' then 'i' else 'a'].filter (testQuantity ∘ female x l c)

theorem quantities_iff (x : Input) (l : Text) (c out : Char) :
    out ∈ quantities x l c ↔ Reading x l c out := by
  rw [quantities,List.mem_filter,Function.comp_apply,quantity_iff,and_iff_right_of_imp]
  rintro ⟨_,⟨_,rfl,h⟩ | ⟨_,rfl,h⟩,_⟩ <;> simpa using h

def exposed (x : Input) (b : Bool) :=
  if b then [front x true]
  else match x.left.reverse with
    | [] => [x.left]
    | c :: rest =>
      if subject x c then
        (quantities x rest.reverse c).map fun o => rest.reverse ++ [o]
      else [x.left]

def Exposed (x : Input) (b : Bool) (s : Text) :=
  match b,x.left.reverse with
  | true,_ => s = x.oblique ++ x.exponent
  | false,[] => s = x.left
  | false,c :: rest =>
    ((Environment x ∧ Feminine x c) ∧ ∃ o, Reading x rest.reverse c o ∧ s = rest.reverse ++ [o]) ∨
    (¬ (Environment x ∧ Feminine x c) ∧ s = x.left)

theorem exposed_iff (x : Input) (b : Bool) (s : Text) : s ∈ exposed x b ↔ Exposed x b s := by
  cases b with
  | true => simp [exposed,Exposed,front]
  | false =>
    cases e : x.left.reverse with
    | nil => simp [exposed,Exposed,e]
    | cons c rest =>
      simp only [exposed,Exposed,e,Bool.false_eq_true,if_false,subject_iff]
      rw [← subject_iff]
      split <;> rename_i h <;> simp [h,quantities_iff,eq_comm (a := s)]

/-! ## Connected speech at vaha, then the penult of the entire stem

The heading is checked against the facts actually present in the
analysis. Without close contact the proposed requirement stack fails.
Use the right member of the same join. A retained ending intervenes
between the lexical stem and the member and is not a new ik stem. -/

def contact (x : Input) (n : Nat) :=
  NominalBases.heading 114 140 .connected
    ⟨n,[.followingMember],
     if x.connected then [.connected,.followingMember] else [.followingMember]⟩

theorem contact_iff (x : Input) (n : Nat) :
    contact x n = true ↔ 115 ≤ n ∧ n < 140 ∧ x.connected = true := by
  rw [contact,NominalBases.exactContact.iff_spec]
  cases h : x.connected <;> simp [List.mem_range'_1,and_assoc]

def edit (l : Text) (c : Char) (r : Text) : StemLength.Site :=
  ⟨l,c,r,l ++ B151.lengthen c :: r⟩

private theorem long_iff (l : Text) (c : Char) (r : Text) :
    StemLength.Lengthened (edit l c r) ↔ c = 'a' ∨ c = 'i' ∨ c = 'u' ∨ c = 'f' := by
  simp only [edit,StemLength.Lengthened,StemLength.Length]
  constructor
  · rintro ⟨_,⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩,_⟩ <;> simp [e]
  · rintro (rfl | rfl | rfl | rfl) <;> simp [B151.lengthen]

def carry (x : Input) (l : Text) (c : Char) :=
  internalSite x.f &&
  NominalBases.carry ⟨contact x 121,edit l c [],x.right,x.pilu⟩

def Carry (x : Input) (l : Text) (c : Char) :=
  Internal x.f ∧ x.connected = true ∧ x.right = w "vaha" ∧
    (c = 'i' ∨ c = 'u' ∨ c = 'f') ∧ l ++ [c] ≠ w "pIlu" ∧ x.pilu = false

theorem carry_iff (x : Input) (l : Text) (c : Char) : carry x l c = true ↔ Carry x l c := by
  have i : internalSite x.f = true ↔ Internal x.f := by
    cases h : x.f.atSite <;> simp [internalSite,Internal,h]
  rw [carry,Bool.and_eq_true,i,NominalBases.exactCarry.iff_spec]
  simp only [contact_iff,long_iff,Carry]
  have ik : c ∈ NominalBases.ik ∧ (c = 'a' ∨ c = 'i' ∨ c = 'u' ∨ c = 'f') ↔
      c = 'i' ∨ c = 'u' ∨ c = 'f' := by
    constructor
    · rintro ⟨h,e|h⟩
      · subst c
        exact False.elim ((by decide : 'a' ∉ NominalBases.ik) h)
      · exact h
    · rintro (rfl | rfl | rfl) <;> decide
  conv => rhs; rw [← ik]
  simp [edit,StemLength.Site.old,and_assoc,and_left_comm,and_comm]

def join (x : Input) (b : Bool) (s : Text) :=
  match s.reverse with
  | c :: r =>
    if !b && carry x r.reverse c then r.reverse ++ [B151.lengthen c] ++ x.right
    else s ++ x.right
  | [] => s ++ x.right

def JunctionResult (x : Input) (b : Bool) (s y : Text) :=
  match s.reverse with
  | [] => y = s ++ x.right
  | c :: r =>
    ((b = false ∧ Carry x r.reverse c) ∧ y = r.reverse ++ [B151.lengthen c] ++ x.right) ∨
    (¬ (b = false ∧ Carry x r.reverse c) ∧ y = s ++ x.right)

theorem join_iff (x : Input) (b : Bool) (s y : Text) :
    join x b s = y ↔ JunctionResult x b s y := by
  cases h : s.reverse with
  | nil => simp [join,JunctionResult,h,eq_comm]
  | cons c r =>
    by_cases a : b = false ∧ Carry x r.reverse c <;>
      simp [join,JunctionResult,h,carry_iff,a,eq_comm (a := y)]

/-- The ordinary non-vocative su extends the śi condition. Check
both on the same proposed longer form. The preservation branch of
12 can never supply this change in the four restricted families. -/
def grow (e : StemLength.Sup) (l : Text) (c t : Char) :=
  let q := NominalBases.Nasal.mk (edit l c [t]) e
  NominalBases.extend q || NominalBases.restrict q

def Family (l : Text) (c t : Char) :=
  t = 'n' ∧ (c = 'i' ∨ (c = 'a' ∧
    ((∃ p, l = p ++ w "h") ∨ (∃ p, l = p ++ w "pUz") ∨ ∃ p, l = p ++ w "aryam")))

theorem grow_iff (e : StemLength.Sup) (l : Text) (c t : Char) :
    grow e l c t = true ↔ Family l c t ∧ (e = .su ∨ e = .shi) := by
  have family : NominalBases.Member (edit l c [t]) ↔ Family l c t := by
    simp [NominalBases.Member,edit,Family]
  have changes (h : Family l c t) :
      StemLength.Lengthened (edit l c [t]) ∧
      (edit l c [t]).result ≠ l ++ c :: [t] := by
    rcases h.2 with rfl | ⟨rfl,_⟩ <;> simp [long_iff,edit,B151.lengthen,StemLength.Lengthened,
      StemLength.Length]
  simp only [grow,Bool.or_eq_true,NominalBases.exactSu.iff_spec,
    NominalBases.exactRestriction.iff_spec,NominalBases.Restriction,family]
  by_cases h : Family l c t
  · obtain ⟨k,v⟩ := changes h
    simp only [h,k,true_and,and_true]
    change e = .su ∨ e = .shi ∨ (e ≠ .shi ∧ (edit l c [t]).result = l ++ c :: [t]) ↔ _
    simp [v]
  · simp [h]

def finish (e : StemLength.Sup) (s : Text) :=
  match s.reverse with
  | t :: c :: r => if grow e r.reverse c t then r.reverse ++ [B151.lengthen c,t] else s
  | _ => s

def Final (e : StemLength.Sup) (s y : Text) :=
  match s.reverse with
  | t :: c :: r =>
    let takes := Family r.reverse c t ∧ (e = StemLength.Sup.su ∨ e = StemLength.Sup.shi)
    (takes ∧ y = r.reverse ++ [B151.lengthen c,t]) ∨ (¬takes ∧ y = s)
  | _ => y = s

theorem finish_iff (e : StemLength.Sup) (s y : Text) : finish e s = y ↔ Final e s y := by
  match h : s.reverse with
  | [] | [_] => simp [finish,Final,h,eq_comm]
  | t :: c :: r =>
    by_cases a : Family r.reverse c t ∧ (e = .su ∨ e = .shi) <;>
      simp [finish,Final,h,grow_iff,a,eq_comm (a := y)]

/-! ## Compose the choices

Keep the technical ending in the trace even if realization gives
the same sounds as deletion. An absent ending is recorded as none. -/

def trace (x : Input) (b : Bool) := if b then x.slot else none

def Slot (x : Input) (b : Bool) (t : Option String) :=
  if b then ∃ a, t = some a ∧ (x.row,x.number) ∈ B063.readSup a else t = none

theorem trace_iff (x : Input) (b : Bool) (t : Option String) :
    trace x b = t ↔ Slot x b t := by
  cases b <;> simp [trace,Slot,Input.slot,B063.readSupIff,eq_comm]

def paths (x : Input) (b : Bool) :=
  (exposed x b).map fun s => (trace x b,finish x.outer (join x b s))

def run (x : Input) : List (Option String × Text) :=
  if ready x then ([true,false].filter (choose x)).flatMap (paths x) else []

def Allows (x : Input) (t : Option String) (y : Text) :=
  Ready x ∧ ∃ b, Choose x b ∧ Slot x b t ∧
    ∃ s j, Exposed x b s ∧ JunctionResult x b s j ∧ Final x.outer j y

theorem path_iff (x : Input) (b : Bool) (t : Option String) (y : Text) :
    (t,y) ∈ paths x b ↔ Slot x b t ∧
      ∃ s j, Exposed x b s ∧ JunctionResult x b s j ∧ Final x.outer j y := by
  simp only [paths,List.mem_map,Prod.mk.injEq,trace_iff,exposed_iff,← finish_iff,← join_iff]
  constructor
  · rintro ⟨s,h,k,u⟩
    exact ⟨k,s,_,h,rfl,u⟩
  · rintro ⟨k,s,j,h,rfl,u⟩
    exact ⟨s,h,k,u⟩

-- connects: Panini.Certified.RootChanges | Panini.Certified.CaseRetention | exact_run | The source case and number govern the internal luk proposal and its surviving exceptions.
-- connects: Panini.Certified.CaseRetention | Panini.Certified.NominalBases | exact_run | Only a lost sup exposes a feminine vowel or ik at the join, and the outer ending tests the resulting stem.
theorem exact_run (x : Input) (t : Option String) (y : Text) :
    (t,y) ∈ run x ↔ Allows x t y := by
  have all (b : Bool) : b ∈ [true,false] := by cases b <;> decide
  unfold run
  split
  · rename_i e
    simp only [List.mem_flatMap,List.mem_filter,all,true_and,choose_iff,path_iff,Allows,
      (ready_iff x).mp e]
  · rename_i e
    simp [Allows,mt (ready_iff x).mpr e]

/-- Inverting the technical ending recovers a compatible *source*
cell, even though outer su or śi can change the word at its far end. -/
theorem kept_iff (x : Input) (a : String) :
    (∃ y, (some a,y) ∈ run x) ↔ Ready x ∧ (x.row,x.number) ∈ B063.readSup a ∧
      (Required x ∨ Optional x ∨ (¬Veto x ∧ Residual x ∧ Cited x true)) := by
  simp only [exact_run,Allows]
  constructor
  · rintro ⟨y,r,(_|_),k,h,_⟩
    · contradiction
    · exact ⟨r,by simpa [Slot] using h,k⟩
  · rintro ⟨r,h,k⟩
    refine ⟨_,r,true,k,by simpa [Slot] using h,front x true,_,?_,(join_iff ..).mp rfl,
      (finish_iff ..).mp rfl⟩
    simp [Exposed,front]

/-! ## A nañ boundary with an optional preceding member

Here the inner compound has nañ in place of a case-bearing first
member. Its positive operand is already a stem. The preceding material
is empty or one preceding member at the enclosing boundary, with the
eka construction of 76 identified upstream by its immediate constituent
structure. The two retention grounds compete with ordinary deletion and
nuṭ. Only the eka ground changes the preceding member. Record which side
owns the n and give the *assembled* stem to the same outer penult test.
The ordinary SLP1 operation is Batch.B147.ordinaryNanj. Exclude the
separate optional ga reading, coalescence and final assimilation.
See Certified.NominalBases on 6.3.75–76 and Batch.B147 on 6.3.73–77. -/

structure Negative where
  prior : Text
  base : String
  lexical : Bool
  outer : StemLength.Sup := .other

def lexical (x : Negative) :=
  NominalBases.retained ⟨x.lexical,true,x.base,("na",x.base)⟩

def FixedNegative (x : Negative) :=
  x.lexical = true ∧ x.base ∈
    ["BrAw","pAt","vedas","asatya","muci","kula","Ka","puMsaka","kzatra","kra","aka"]

theorem lexical_iff (x : Negative) : lexical x = true ↔ FixedNegative x := by
  simp [lexical,NominalBases.exactNegative.iff_spec,FixedNegative]

def subtract (x : Negative) :=
  NominalBases.oneLess ⟨x.prior,true,w x.base,(w "ekAd",w "na" ++ w x.base)⟩

theorem subtract_iff (x : Negative) : subtract x = true ↔ x.prior = w "eka" := by
  simp [subtract,NominalBases.exactOneLess.iff_spec,show w "na" = ['n','a'] from rfl]

def onset (x : Negative) :=
  ∃ c r, w x.base = c :: r ∧ c ∈ "aAiIuUfFxXeEoO".toList

theorem ordinary (x : Negative) (z : String × String) :
    B147.ordinaryNanj x.base = z ↔
    ((onset x ∧ z = ("a","n" ++ x.base)) ∨ (¬onset x ∧ z = ("a",x.base))) := by
  have v : B147.vowel (x.base.toList.headD ' ') = true ↔ onset x := by
    unfold onset w
    cases x.base.toList with
    | nil => simp; decide
    | cons c cs => simp [B147.vowel,and_assoc]
  unfold B147.ordinaryNanj
  change (("a",if B147.vowel (x.base.toList.headD ' ') then "n" ++ x.base else x.base) = z) ↔ _
  by_cases h : onset x <;>
    simp only [v,h,if_true,if_false,true_and,false_and,not_true,not_false_eq_true,or_false,false_or]
    <;> exact eq_comm

abbrev Parts := Text × String × String

def place (x : Negative) : Parts :=
  let adds := subtract x
  (if adds then w "ekAd" else x.prior,
   if adds || lexical x then ("na",x.base) else B147.ordinaryNanj x.base)

def Placement (x : Negative) (p : Parts) :=
  ((x.prior = w "eka" ∧ p.1 = w "ekAd") ∨ (x.prior ≠ w "eka" ∧ p.1 = x.prior)) ∧
  (((x.prior = w "eka" ∨ FixedNegative x) ∧ p.2 = ("na",x.base)) ∨
   (x.prior ≠ w "eka" ∧ ¬ FixedNegative x ∧
     ((onset x ∧ p.2 = ("a","n" ++ x.base)) ∨ (¬onset x ∧ p.2 = ("a",x.base)))))

theorem place_iff (x : Negative) (p : Parts) : place x = p ↔ Placement x p := by
  rw [Prod.ext_iff]
  simp only [place,Placement,← ordinary]
  simp only [ne_eq,← subtract_iff,← lexical_iff]
  cases h : subtract x <;> cases k : lexical x <;>
    simp [eq_comm (a := p.1),eq_comm (a := p.2)]

def assemble (p : Parts) := p.1 ++ w p.2.1 ++ w p.2.2

def negative (x : Negative) :=
  let p := place x
  (p,finish x.outer (assemble p))

theorem negative_iff (x : Negative) (p : Parts) (y : Text) :
    negative x = (p,y) ↔ Placement x p ∧ Final x.outer (assemble p) y := by
  simp only [negative,Prod.mk.injEq,← place_iff,← finish_iff]
  by_cases h : place x = p <;> simp [h]

section Checks

/-- Here the instrumental belongs to the first member. The nominative
singular belongs to the resulting stem. The displayed stage precedes
final n deletion. -/
private def commandSite : Input :=
  {f := {left := {key := "manas"},right := {key := "ājñāyin"}}
   row := .instr, left := w "manas", right := w "AjYAyin"
   oblique := w "manas", exponent := w "A", outer := .su}

theorem two_cells :
    run commandSite = [(some "ṭā",w "manasAAjYAyIn")] ∧
    run {commandSite with outer := .shi} = [(some "ṭā",w "manasAAjYAyIn")] ∧
    run {commandSite with outer := .au} = [(some "ṭā",w "manasAAjYAyin")] ∧
    run {commandSite with f.atSite := .external} = [] := by decide

private def grammarTerm : Input :=
  {f := {left := {key := "ātman"},right := {key := "pada"},usage := .grammar}
   row := .dat,left := w "Atman",right := w "pada"
   oblique := w "Atman",exponent := w "e"}

theorem technical_usage :
    run grammarTerm = [(some "ṅe",w "Atmanepada")] ∧
    run {grammarTerm with f.usage := .name} = [(none,w "Atmanpada")] ∧
    run {grammarTerm with f.left.key := "para",left := w "para",oblique := w "para",exponent := w "smE"} = [(some "ṅe",w "parasmEpada")] := by decide

private def ordinal : Input :=
  {f := {left := {key := "ātman"},right := {key := "pañcama",ordinalSuffix := true}}
   row := .instr,left := w "Atman",right := w "paYcama"
   oblique := w "Atman",exponent := w "A"}

theorem ordinal_controls :
    run ordinal = [(some "ṭā",w "AtmanApaYcama")] ∧
    run {ordinal with f.atSite := .member .bahuvrihi,row := .nom} =
      [(none,w "AtmanpaYcama")] := by decide

private def middleSite : Input :=
  {f := {left := {key := "madhya"},right := {key := "guru"}}
   row := .loc,left := w "maDya",right := w "guru",oblique := w "maDy",exponent := w "e"}

private def day : Input :=
  {f := {left := {key := "pūrvāhṇa",sense := .time},right := {key := "kāla",sense := .time}}
   row := .loc,left := w "pUrvAhRa",right := w "kAla",oblique := w "pUrvAhR",exponent := w "e"}

theorem time_controls :
    run middleSite = [(some "ṅi",w "maDyeguru")] ∧
    run day = [(some "ṅi",w "pUrvAhRekAla"),(none,w "pUrvAhRakAla")] ∧
    run {day with f.right.sense := .other} = [(none,w "pUrvAhRakAla")] := by decide

private def hand : Input :=
  {f := {left := {key := "hasta",sense := .bodyPart},right := {key := "bandha",root := some "bandh",affix := "ghañ"}}
   row := .loc,left := w "hasta",right := w "banDa",oblique := w "hast",exponent := w "e"}

theorem bond_exception :
    run hand = [(some "ṅi",w "hastebanDa"),(none,w "hastabanDa")] ∧
    run {hand with f.right := {key := "kāla"},right := w "kAla"} =
      [(some "ṅi",w "hastekAla")] ∧
    run {hand with f.right := {key := "kāma"},right := w "kAma"} =
      [(none,w "hastakAma")] := by decide

private def resident : Input :=
  {f := {left := {key := "grāma"},right := {key := "vāsin",root := some "vas",affix := "ṇini",suffixSegment := "in"}}
   row := .loc,left := w "grAma",right := w "vAsin",oblique := w "grAm",
   exponent := w "e",outer := .su}

theorem residence_and_length :
    run resident = [(some "ṅi",w "grAmevAsIn"),(none,w "grAmavAsIn")] ∧
    run {resident with outer := .sambuddhi} =
      [(some "ṅi",w "grAmevAsin"),(none,w "grAmavAsin")] ∧
    run {resident with f.left := {key := "kāla",sense := .time},left := w "kAla",oblique := w "kAl"} =
      [(none,w "kAlavAsIn")] := by decide

private def whisper : Input :=
  {f := {left := {key := "karṇa"},right := {key := "japa",root := some "jap"}}
   row := .loc,left := w "karRa",right := w "japa",oblique := w "karR",exponent := w "e",
   event := 1,citations := [(1,w "karRejapa"),(2,w "karRajapa")]}

theorem evidence_controls :
    run whisper = [(some "ṅi",w "karRejapa")] ∧
    run {whisper with event := 2} = [(none,w "karRajapa")] ∧
    run {whisper with event := 3} = [] := by decide

private def standingSite : Input :=
  {f := {left := {key := "parvata"},right := {key := "stha",root := some "sthā"}}
   row := .loc,left := w "parvata",right := w "sTa",oblique := w "parvat",exponent := w "e",
   citations := [(0,w "parvatesTa")]}

/-- A constructed record tests the register prohibition independently
of whether the candidate actually occurs in any corpus. -/
theorem veto_controls :
    run standingSite = [(none,w "parvatasTa")] ∧
    run {standingSite with f.vedic := true} = [(some "ṅi",w "parvatesTa")] ∧
    run {standingSite with f.vedic := true,citations := []} = [] := by decide

private def son : Input :=
  {f := {left := {key := "revatī"},right := {key := "putra"},usage := .name}
   row := .gen,left := w "revatI",right := w "putra",oblique := w "revaty",exponent := w "As"
   feminine := .ngi,citations := [(0,w "revatiputra"),(1,w "revatIputra")]}

theorem quantities_at_name :
    run son = [(none,w "revatiputra")] ∧
    run {son with event := 1} = [(none,w "revatIputra")] ∧
    run {son with event := 2} = [] := by decide

private def goat : Input :=
  {f := {left := {key := "ajā"},right := {key := "tva"},atSite := .suffix "tva",vedic := true}
   row := .nom,left := w "ajA",right := w "tva",oblique := w "ajA",exponent := []
   feminine := .ap,citations := [(0,w "ajatva"),(0,w "ajAtva")]}

theorem vedic_suffix :
    run goat = [(none,w "ajAtva"),(none,w "ajatva")] ∧
    run {goat with f.vedic := false} = [(none,w "ajAtva")] ∧
    run {goat with citations := []} = [] := by decide

private def sage : Input :=
  {f := {left := {key := "ṛṣi"},right := {key := "vaha"}}
   row := .acc,left := w "fzi",right := w "vaha",oblique := w "fzi",exponent := w "m"}

theorem carry_controls :
    run sage = [(none,w "fzIvaha")] ∧
    run {sage with connected := false} = [(none,w "fzivaha")] ∧
    run {sage with pilu := true} = [(none,w "fzivaha")] := by decide

theorem negative_controls :
    place ⟨[],"aka",true,.other⟩ = ([],"na","aka") ∧
    place ⟨[],"aka",false,.other⟩ = ([],"a","naka") ∧
    place ⟨w "eka","viMSati",false,.other⟩ = (w "ekAd","na","viMSati") ∧
    place ⟨w "eka","aka",true,.other⟩ = (w "ekAd","na","aka") := by decide

end Checks
end Panini.Whole.CompoundBoundaryCase
