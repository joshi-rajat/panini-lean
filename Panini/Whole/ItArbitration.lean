import Panini.Certified.AugmentBans
import Panini.Certified.AugmentChoices
import Panini.Certified.Retention

/-!
# Resolving iṭ before asking how long it is

An ordinary direct boundary in the inventory below. Liṅ is the middle
benedictive in the example of 7.2.39. Take a licensed suffix after
marker removal, before junction, with no further independent override
(in particular no sak of 7.2.73, fixed participle or perfect). The
output is the whole right member in SLP1. The two passes distinguish
absence of insertion from a prohibition of lengthening.

The analysis supplies the marker-free SLP1 citation, the corresponding
IAST entry key and host, teaching analysis after any transfer, and any
independent traces required at niṣṭhā. These are synchronized lexical
data, not inferred from a surface spelling. We use only the inherent
k of the three k suffixes for the kit ban, excluding additional kit
transfers. Pada and the cause of the middle are already resolved.
The subsequent participle pass adds the fixed readings of 20–21 and
26–27, and Vedic hvṛ in 31–33, to this ordinary comparison. The
quoted plural and the Soma denotation are separate readings.
The priority statements concern well-formed analyses in this window,
without a proposed order for arbitrary incompatible lexical features.

Follow the Kāśikā readings in Certified.AugmentBans and AugmentChoices.
In particular see Batch.B167 on 47 and 50–55 against earlier options
and 15, and Batch.B166 on the interaction of 38–42. For kirādi san
use the short-only interpretation of Certified.AugmentChoices at 75.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.75.htm
-/

namespace Panini.Whole.ItArbitration

open Certified AugmentChoices

inductive Ending where
  | tumun | kta | ktavatu | ktva | san | sya | sic | ling
  deriving DecidableEq

structure Exponent where
  name : Affix
  first : Char
  rest : Text
  label : AugmentBans.Affix
  spelling : String

def exponent : Ending → Exponent
  | .tumun => ⟨.other, 't', ['u','m'], .krt "tumun", "tum"⟩
  | .kta => ⟨.kta, 't', ['a'], .krt "kta", "ta"⟩
  | .ktavatu => ⟨.ktavatu, 't', "avat".toList, .krt "ktavatu", "tavat"⟩
  | .ktva => ⟨.ktva, 't', ['v','A'], .krt "ktvā", "tvā"⟩
  | .san => ⟨.san, 's', ['a'], .san, "sa"⟩
  | .sya => ⟨.sya, 's', ['y','a'], .other "sya", "sya"⟩
  | .sic => ⟨.sic, 's', [], .other "sic", "s"⟩
  | .ling => ⟨.other, 's', "Izwa".toList, .other "liṅ", "sīṣṭa"⟩

structure Input where
  root : String
  key : AugmentBans.Base
  host : String
  ending : Ending
  citation : Option AugmentBans.Citation := none
  preverbs : List String := []
  features : List AugmentBans.Feature := []
  traces : List AugmentBans.Trace := []
  gana : Nat := 0
  markers : Text := []
  sense : Sense := .other
  pada : Pada := .other
  cause : MiddleCause := .absent
  prior : Prior := .absent
  category : Category := .ardha

def left (x : Input) : AugmentBans.Input :=
  {root := x.key, host := x.host, preverbs := x.preverbs, citation := x.citation,
   features := x.features, traces := x.traces, affix := (exponent x.ending).label,
   suffix := (exponent x.ending).spelling, kit := [.kta,.ktavatu,.ktva].contains x.ending}

def tail (x : Input) : Text := (exponent x.ending).first :: (exponent x.ending).rest

def ask (x : Input) (y : Text) : Query :=
  {root := x.root, affix := (exponent x.ending).name, onset := (exponent x.ending).first,
   tail := (exponent x.ending).rest, preverb := x.preverbs.getLast?.getD "",
   gana := x.gana, markers := x.markers, sense := x.sense, middleCause := x.cause,
   pada := x.pada, lakara := if x.ending == .ling then .ling else .other,
   category := x.category, prior := x.prior, out := y}

def plain (x : Input) := ask x (tail x)
def added (x : Input) := ask x ('i' :: tail x)

def Domain (x : Input) : Prop := x.prior = .absent ∧ x.category = .ardha

theorem admitted (x : Input) : defaultRun (added x) = true ↔ Domain x := by
  rw [exactDefault.iff_spec]
  have val : Val (exponent x.ending).first := by
    cases x.ending <;> unfold Val <;> decide
  exact ⟨fun h => ⟨h.1.1,h.1.2.1⟩, fun h => ⟨⟨h.1,h.2,val⟩,rfl⟩⟩

/-! ## Insertion
Probe the corresponding *full* exponent. An optional rule is asked
about the bare member because that is where it differs from the
default. Its augmented member is also checked below. -/

def required (q : Query) : Bool :=
  nirKusNisthaRun q || vasKsudhRun q || ancWorshipRun q || lubhConfusionRun q ||
  jrVrascRun q || gamSRun q || syaRun q || anjSicRun q || stuSicRun q ||
  sanRequiredRun q || kiraRun q

def Required (q : Query) : Prop :=
  NirKusNistha q ∨ VasKsudh q ∨ AncWorship q ∨ LubhConfusion q ∨
  JrVrasc q ∨ GamS q ∨ Sya q ∨ AnjSic q ∨ StuSic q ∨ SanRequired q ∨ Kira q

theorem required_iff (q : Query) : required q = true ↔ Required q := by
  simp only [required,Required,Bool.or_eq_true,exactNirKusNistha.iff_spec,
    exactVasKsudh.iff_spec,exactAncWorship.iff_spec,exactLubhConfusion.iff_spec,
    exactJrVrasc.iff_spec,exactGamS.iff_spec,exactSya.iff_spec,exactAnjSic.iff_spec,
    exactStuSic.iff_spec,exactSanRequired.iff_spec,exactKira.iff_spec,or_assoc]

def restored (q : Query) : Bool := klisRun q || pungRun q
def Restored (q : Query) : Prop := Klis q ∨ Pung q

theorem restored_iff (q : Query) : restored q = true ↔ Restored q := by
  rw [restored,Restored,Bool.or_eq_true,exactKlis.iff_spec,exactPung.iff_spec]

def optional (q : Query) : Bool :=
  sanVrRun q || vrMiddleRun q || clusterRRun q || svaratiRun q || radhadiRun q ||
  nirKusRun q || dentalRun q || sanOptionRun q || uditRun q || fiveSRun q

def Optional (q : Query) : Prop :=
  SanVr q ∨ VrMiddle q ∨ ClusterR q ∨ Svarati q ∨ Radhadi q ∨
  NirKus q ∨ Dental q ∨ SanOption q ∨ Udit q ∨ FiveS q

theorem optional_iff (q : Query) : optional q = true ↔ Optional q := by
  simp only [optional,Optional,Bool.or_eq_true,exactSanVr.iff_spec,
    exactVrMiddle.iff_spec,exactClusterR.iff_spec,exactSvarati.iff_spec,
    exactRadhadi.iff_spec,exactNirKus.iff_spec,exactDental.iff_spec,
    exactSanOption.iff_spec,exactUdit.iff_spec,exactFiveS.iff_spec,or_assoc]

open AugmentBans in
def exception (x : Input) : Bool :=
  let q := trial (left x)
  run variableIt q || run ard q || run abhi q ||
    snuKramRun (plain x) || fourSRun (plain x) || klpRun (plain x)

open AugmentBans in
def Exception (x : Input) : Prop :=
  let q := trial (left x)
  VariableIt q ∨ Ard q ∨ Abhi q ∨ SnuKram (plain x) ∨ FourS (plain x) ∨ Klp (plain x)

open AugmentBans in
theorem exception_iff (x : Input) : exception x = true ↔ Exception x := by
  simp only [exception,Exception,Bool.or_eq_true,exactVariableIt.iff_spec,
    exactArd.iff_spec,exactAbhi.iff_spec,exactSnuKram.iff_spec,
    exactFourS.iff_spec,exactKlp.iff_spec,or_assoc]

open AugmentBans in
def ban (x : Input) : Bool :=
  let q := trial (left x)
  run low q || run kit q || run san q

open AugmentBans in
def Ban (x : Input) : Prop :=
  let q := trial (left x)
  Low q ∨ Kit q ∨ San q

open AugmentBans in
theorem ban_iff (x : Input) : ban x = true ↔ Ban x := by
  simp only [ban,Ban,Bool.or_eq_true,exactLow.iff_spec,exactKit.iff_spec,
    exactSan.iff_spec,or_assoc]

/-- An earlier veto suffices to justify the bare member only in
the absence of an overriding positive requirement. An augmented
member must defeat each applicable level of prohibition. -/
def MayOmit (x : Input) : Prop :=
  ¬ Required (added x) ∧
    (Restored (plain x) ∨ Exception x ∨ Optional (plain x) ∨ Ban x)

def MayInsert (x : Input) : Prop :=
  Required (added x) ∨ Restored (added x) ∨
    (¬ Exception x ∧ (Optional (added x) ∨ ¬ Ban x))

def insertions (x : Input) : List Bool :=
  if !defaultRun (added x) then []
  else if required (added x) then [true]
  else if restored (plain x) then [false,true]
  else if exception x then [false]
  else if optional (plain x) then [false,true]
  else [!ban x]

theorem option_pair (x : Input) :
    (Restored (added x) ↔ Restored (plain x)) ∧
    (Optional (added x) ↔ Optional (plain x)) := by
  have a : Bare (added x) ∨ Short (added x) := .inr rfl
  have b : Bare (plain x) ∨ Short (plain x) := .inl rfl
  simp only [Restored,Klis,Pung,Optional,SanVr,VrMiddle,ClusterR,Svarati,Radhadi,
    NirKus,Dental,SanOption,Udit,FiveS,a,b,and_true]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem insertions_iff (x : Input) :
    (false ∈ insertions x ↔ Domain x ∧ MayOmit x) ∧
    (true ∈ insertions x ↔ Domain x ∧ MayInsert x) := by
  simp only [insertions,MayOmit,MayInsert,(option_pair x).1,(option_pair x).2,
    ← admitted,← required_iff,← restored_iff,← exception_iff,← optional_iff,← ban_iff]
  cases defaultRun (added x) <;> simp
  cases required (added x) <;> simp
  cases restored (plain x) <;> simp
  cases exception x <;> simp
  cases optional (plain x) <;> simp

/-! ## Quantity

Only a successful insertion supplies the ordinary prior. The
kirādi test still needs the original, unaugmented query. The short
restrictions remove one member of the vṛ option, never the bare
alternative licensed by a different path.
-/

def atLength (x : Input) (v : Char) : Query :=
  {ask x (v :: tail x) with prior := .ordinary}

def bothLengths (x : Input) : Bool :=
  vrLengthsRun (atLength x 'I') && !lingShortRun (atLength x 'i') &&
    !sicShortRun (atLength x 'i') && !kiraRun (added x)

def Varies (x : Input) : Prop :=
  VrLengths (atLength x 'I') ∧ ¬ LingShort (atLength x 'i') ∧
    ¬ SicShort (atLength x 'i') ∧ ¬ Kira (added x)

theorem bothLengths_iff (x : Input) : bothLengths x = true ↔ Varies x := by
  simp only [bothLengths,Varies,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,exactVrLengths.iff_spec,exactLingShort.iff_spec,
    exactSicShort.iff_spec,exactKira.iff_spec,and_assoc]

def realizeIt (x : Input) : Bool → List Text
  | false => [tail x]
  | true =>
    if grahLengthRun (atLength x 'I') then ['I' :: tail x]
    else if bothLengths x then ['i' :: tail x, 'I' :: tail x]
    else ['i' :: tail x]

def Quantity (x : Input) (y : Text) : Prop :=
  (y = 'i' :: tail x ∧ ¬ GrahLength (atLength x 'I')) ∨
  (y = 'I' :: tail x ∧ (GrahLength (atLength x 'I') ∨ Varies x))

theorem quantity_iff (x : Input) (y : Text) :
    y ∈ realizeIt x true ↔ Quantity x y := by
  simp only [realizeIt,Quantity,← exactGrahLength.iff_spec,← bothLengths_iff]
  cases grahLengthRun (atLength x 'I') <;> cases bothLengths x <;> simp

def forms (x : Input) := (insertions x).flatMap (realizeIt x)

def Licensed (x : Input) (y : Text) : Prop :=
  Domain x ∧ ((MayOmit x ∧ y = tail x) ∨ (MayInsert x ∧ Quantity x y))

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.AugmentBans | forms_iff | Prior bans and lexical options determine which suffixes can reach the quantity restrictions.
theorem forms_iff (x : Input) (y : Text) : y ∈ forms x ↔ Licensed x y := by
  rw [forms,List.mem_flatMap]
  constructor
  · rintro ⟨_ | _,h,k⟩
    · obtain ⟨d,b⟩ := (insertions_iff x).1.mp h
      exact ⟨d,.inl ⟨b,List.mem_singleton.mp k⟩⟩
    · obtain ⟨d,i⟩ := (insertions_iff x).2.mp h
      exact ⟨d,.inr ⟨i,(quantity_iff x y).mp k⟩⟩
  · rintro ⟨d,⟨b,k⟩ | ⟨i,k⟩⟩
    · exact ⟨false,(insertions_iff x).1.mpr ⟨d,b⟩,List.mem_singleton.mpr k⟩
    · exact ⟨true,(insertions_iff x).2.mpr ⟨d,i⟩,(quantity_iff x y).mpr k⟩

theorem progress (x : Input) : (∃ y, y ∈ forms x) ↔ Domain x := by
  simp only [forms_iff]
  constructor
  · rintro ⟨_,d,_⟩
    exact d
  · intro d
    by_cases h : MayOmit x
    · exact ⟨_,d,.inl ⟨h,rfl⟩⟩
    have i : MayInsert x := by
      by_cases r : Required (added x)
      · exact .inl r
      exact .inr (.inr ⟨fun e => h ⟨r,.inr (.inl e)⟩,
        .inr (fun b => h ⟨r,.inr (.inr (.inr b))⟩)⟩)
    by_cases g : GrahLength (atLength x 'I')
    · exact ⟨_,d,.inr ⟨i,.inr ⟨rfl,.inl g⟩⟩⟩
    · exact ⟨_,d,.inr ⟨i,.inl ⟨rfl,g⟩⟩⟩

theorem invert (x : Input) :
    (tail x ∈ forms x ↔ Domain x ∧ MayOmit x) ∧
    ('i' :: tail x ∈ forms x ↔ Domain x ∧ MayInsert x ∧ ¬ GrahLength (atLength x 'I')) ∧
    ('I' :: tail x ∈ forms x ↔ Domain x ∧ MayInsert x ∧
      (GrahLength (atLength x 'I') ∨ Varies x)) := by
  have diff (c : Char) : tail x ≠ c :: tail x := by
    intro h
    simpa using congrArg List.length h
  simp only [forms_iff,Licensed,Quantity,diff,Ne.symm (diff _),List.cons.injEq,
    show 'i' ≠ 'I' from by decide, show 'I' ≠ 'i' from by decide,
    and_false,false_and,and_true,true_and,or_false,false_or]

/-- Invert the three surface suffixes jointly. A single general
option is insufficient if it is overridden in either pass. -/
theorem three_iff (x : Input) :
    (tail x ∈ forms x ∧ 'i' :: tail x ∈ forms x ∧ 'I' :: tail x ∈ forms x) ↔
    Domain x ∧ MayOmit x ∧ MayInsert x ∧ ¬ GrahLength (atLength x 'I') ∧ Varies x := by
  rw [(invert x).1,(invert x).2.1,(invert x).2.2]
  constructor
  · rintro ⟨⟨d,b⟩,⟨_,i,g⟩,⟨_,_,v⟩⟩
    exact ⟨d,b,i,g,v.resolve_left g⟩
  · rintro ⟨d,b,i,g,v⟩
    exact ⟨⟨d,b⟩,⟨d,i,g⟩,⟨d,i,.inr v⟩⟩

/-! An independent tumun boundary can supply the evidence for
7.2.15. Keep the governor and the *same* host in every alternative.
The probe is used only when this independent comparison is licensed.
It is not a claim that every root admits an infinitive. -/

def probe (x : Input) : Input := {x with ending := .tumun, traces := []}

/-- Of the three possible right members here only ītum needs recoding. -/
def iastTumun (t : Text) := if t = "Itum".toList then "ītum".toList else t

def evidence (x : Input) : AugmentBans.Trace :=
  {source := x.key, governor := x.preverbs.getLast?, host := x.host, suffix := "tum",
   proposals := (forms (probe x)).map fun y => x.host.toList ++ iastTumun y}

theorem evidence_iff (x : Input) :
    AugmentBans.Varies (left x) (evidence x) ↔
    Domain x ∧ MayOmit (probe x) ∧ MayInsert (probe x) ∧
      ¬ GrahLength (atLength (probe x) 'I') := by
  have governor (p : String) (h : (evidence x).governor = some p) :
      AugmentBans.Adjacent (left x) p := List.getLast?_eq_some_iff.mp h
  have member (t : Text) (short : "Itum".toList ≠ t) (long : "ītum".toList ≠ t) :
      x.host.toList ++ t ∈ (evidence x).proposals ↔ t ∈ forms (probe x) := by
    have test (z : Text) : iastTumun z = t ↔ z = t := by
      unfold iastTumun
      split
      · subst z
        simp only [long,short]
      · rfl
    simp [evidence,List.mem_map,test]
  have t : tail (probe x) = "tum".toList := rfl
  have bare := member (tail (probe x)) (by rw [t]; decide) (by rw [t]; decide)
  have short := member ('i' :: tail (probe x)) (by rw [t]; decide) (by rw [t]; decide)
  rw [(invert _).1] at bare
  rw [(invert _).2.1] at short
  constructor
  · rintro ⟨_,_,b,i⟩
    exact ⟨(bare.mp b).1,(bare.mp b).2,(short.mp i).2⟩
  · rintro ⟨d,b,i⟩
    exact ⟨rfl,governor,bare.mpr ⟨d,b⟩,short.mpr ⟨d,i⟩⟩

def record (x : Input) : Input := {x with traces := [evidence x]}

open AugmentBans in
-- connects: Panini.Certified.AugmentChoices | Panini.Certified.AugmentBans | recorded_iff | Both full independent tumun proposals on the same lexical entry are necessary and sufficient for this niṣṭhā veto.
theorem recorded_iff (x : Input) :
    run variableIt (trial (left (record x))) = true ↔
    (x.ending = .kta ∨ x.ending = .ktavatu) ∧ Domain x ∧
    MayOmit (probe x) ∧ MayInsert (probe x) ∧ ¬ GrahLength (atLength (probe x) 'I') := by
  have n : AugmentBans.Nistha (left (record x)) ↔ x.ending = .kta ∨ x.ending = .ktavatu := by
    change (exponent x.ending).label = .krt "kta" ∨
      (exponent x.ending).label = .krt "ktavatu" ↔ _
    cases x.ending <;> decide
  rw [exactVariableIt.iff_spec,VariableIt]
  have bare : AugmentBans.Bare (trial (left (record x))) := (bare_iff _).mp rfl
  rw [and_iff_left bare]
  simp only [trial,n]
  rw [← evidence_iff]
  change _ ∧ (∃ t ∈ [evidence x], AugmentBans.Varies (left (record x)) t) ↔ _
  simp only [List.mem_singleton,exists_eq_left]
  rfl

/-! ## When a whole participle is prescribed

The unit passed to the next stage matters. An ordinary suffix still
needs its host and later junction. A stipulated stem already accounts
for its host. The quoted plural even accounts for the external negative
member and preverb. Never combine half of a stipulation with an iṭ
decision made on the unmodified host.
-/

structure Reading where
  x : Input
  vedic : Bool := false
  negated : Bool := false
  nominal : AugmentBans.Nominal := .other

def passage (r : Reading) : AugmentBans.Input :=
  {left r.x with vedic := r.vedic, negated := r.negated, nominal := r.nominal}

inductive Outcome where
  | suffix (slp : Text)
  | stem (value : AugmentBans.Output)
  | quote (word : String)
  deriving DecidableEq

/-- Competition is between entire sets. A higher prescription for
some *other* output still defeats the candidate at the lower level. -/
def prefer {α : Type} (higher lower : List α) : List α :=
  if higher.isEmpty then lower else higher

def Wins {α : Type} (P Q : α → Prop) (y : α) : Prop :=
  P y ∨ (Q y ∧ ¬ ∃ z, P z)

theorem priority {α : Type} {a b : List α} {P Q : α → Prop}
    (ha : ∀ z, z ∈ a ↔ P z) (hb : ∀ z, z ∈ b ↔ Q z) (y : α) :
    y ∈ prefer a b ↔ Wins P Q y := by
  simp only [Wins,← ha,← hb]
  cases a with
  | nil => simp [prefer]
  | cons h t =>
    have hit : ∃ z, z ∈ h :: t := ⟨h,.head _⟩
    simp [prefer,hit]

open AugmentBans in
def prescriptions (u : AugmentBans.Input) : List Outcome :=
  (drdha u ++ lord u ++ studied u ++ tame u ++ soma u).map Outcome.stem ++
    (plural u).map Outcome.quote

open AugmentBans in
def Prescribed (u : AugmentBans.Input) : Outcome → Prop
  | .stem y => Drdha ⟨u,y⟩ ∨ Lord ⟨u,y⟩ ∨ Studied ⟨u,y⟩ ∨ Tame ⟨u,y⟩ ∨ Soma ⟨u,y⟩
  | .quote w => Plural (u,w)
  | .suffix _ => False

open AugmentBans in
theorem prescriptions_iff (u : AugmentBans.Input) (y : Outcome) :
    y ∈ prescriptions u ↔ Prescribed u y := by
  have stem (f : AugmentBans.Input → List Output) (v : Output) :
      v ∈ f u ↔ run f ⟨u,v⟩ = true := (run_iff f ⟨u,v⟩).symm
  cases y with
  | suffix t => simp [prescriptions,Prescribed]
  | quote w =>
    simp only [prescriptions,List.mem_append,List.mem_map,Outcome.quote.injEq,
      reduceCtorEq,and_false,exists_false,false_or,exists_eq_right,Prescribed]
    exact (phrase_iff _ (u,w)).symm.trans (exactPlural.iff_spec _)
  | stem v =>
    simp [prescriptions,Prescribed,List.mem_map,stem,exactDrdha.iff_spec,
      exactLord.iff_spec,exactStudied.iff_spec,exactTame.iff_spec,exactSoma.iff_spec,or_assoc]

def Substitute (u : AugmentBans.Input) (y : Outcome) : Prop :=
  ∃ v, AugmentBans.Hru ⟨u,v⟩ ∧ y = .stem v

open AugmentBans in
theorem substitute_iff (u : AugmentBans.Input) (y : Outcome) :
    y ∈ (hru u).map Outcome.stem ↔ Substitute u y := by
  have h (v : Output) : v ∈ hru u ↔ Hru ⟨u,v⟩ :=
    (run_iff _ ⟨u,v⟩).symm.trans (exactHru.iff_spec _)
  simp only [List.mem_map,Substitute,h,eq_comm (a := y)]

def Unfinished (x : Input) (y : Outcome) : Prop :=
  ∃ t, Licensed x t ∧ y = .suffix t

def participles (r : Reading) : List Outcome :=
  let u := passage r
  if defaultRun (added r.x) && nistha (plain r.x) then
    prefer (prescriptions u)
      (prefer ((AugmentBans.hru u).map Outcome.stem) ((forms r.x).map Outcome.suffix))
  else []

def Participle (r : Reading) (y : Outcome) : Prop :=
  Domain r.x ∧ (r.x.ending = .kta ∨ r.x.ending = .ktavatu) ∧
    Wins (Prescribed (passage r))
      (Wins (Substitute (passage r)) (Unfinished r.x)) y

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.AugmentBans | participles_iff | Resolve Vedic or fixed participles as entire results ahead of ordinary suffix insertion and lengthening.
theorem participles_iff (r : Reading) (y : Outcome) :
    y ∈ participles r ↔ Participle r y := by
  have ordinary (v : Outcome) : v ∈ (forms r.x).map Outcome.suffix ↔ Unfinished r.x v := by
    simp only [List.mem_map,forms_iff,Unfinished,eq_comm (a := v)]
  have n (x : Input) : nistha (plain x) = true ↔ x.ending = .kta ∨ x.ending = .ktavatu := by
    rw [nistha_iff,Nistha]
    change (exponent x.ending).name = .kta ∨ (exponent x.ending).name = .ktavatu ↔ _
    cases x.ending <;> decide
  simp only [participles,List.mem_ite_nil_right,Bool.and_eq_true,admitted,n,Participle,
    priority (prescriptions_iff _) (priority (substitute_iff _) ordinary),and_assoc]

/-! ## The two options after ūrṇu

Restrict now to the iṭ branch of active sic on unchanged ūrṇu.
Its marker-free suffix is s, so the complete is certifies insertion.
The optional transfer in 1.2.3 is separate from the grade option of
7.2.6. Record none for the branch on which the grade rule has no
jurisdiction. This makes no claim about the subsequent grade there.
See Certified.Retention at 1.2.3 and Certified.AugmentBans at 7.2.6.
-/

namespace Cover

open Retention (Directive)
open AugmentBans (Proposal)

def transfer (b : Bool) (d : Directive) : Retention.Request :=
  {left := [some ⟨.urnun,.u,[.r,.«ṇ»,.u],.other⟩], suffix := .sic,
   front := if b then .itAugment else .ordinary .s, result := d}

def gradeSite (b : Bool) (d : Directive) : AugmentBans.Site :=
  {AugmentBans.wrap with withIt := b, nit := d == .asNg}

def outcomes (b : Bool) (d : Directive) : List (Option Proposal) :=
  if Retention.augment .urnun true (transfer b d) then
    (if d == .asNg then [none] else []) ++ (AugmentBans.cover (gradeSite b d)).map some
  else []

def Decision (d : Directive) (y : Option Proposal) : Prop :=
  (d = .asNg ∧ y = none) ∨
    (d = .unchanged ∧ ∃ p, y = some p ∧ AugmentBans.OptionGrade ⟨AugmentBans.wrap,p⟩)

open AugmentBans in
theorem outcomes_iff (b : Bool) (d : Directive) (y : Option Proposal) :
    y ∈ outcomes b d ↔ b = true ∧ Decision d y := by
  have source : Retention.After (transfer b d) (fun r => r.entry = .urnun) :=
    ⟨[],⟨.urnun,.u,[.r,.«ṇ»,.u],.other⟩,rfl,rfl⟩
  have ok : Retention.augment .urnun true (transfer b d) = true ↔
      b = true ∧ (d = .asNg ∨ d = .unchanged) := by
    rw [Retention.exactUrnu.iff_spec,Retention.urnuSpec]
    simp only [source,true_and]
    cases b <;> simp [transfer]
  have option (p : Proposal) : p ∈ cover (gradeSite b d) ↔
      b = true ∧ d ≠ .asNg ∧ OptionGrade ⟨wrap,p⟩ := by
    rw [← check_iff cover ⟨gradeSite b d,p⟩,exactCover.iff_spec,Cover]
    change ((Active _ ∧ b = true) ∧ _ ∧ (d == .asNg) = false ∧ OptionGrade ⟨wrap,p⟩) ↔ _
    simp [Active,gradeSite,wrap]
  simp only [outcomes,List.mem_ite_nil_right,ok,List.mem_append,List.mem_map,
    option,Decision]
  cases d <;> cases b <;> simp [eq_comm (a := y),and_comm]

def offer (x : Input) (d : Directive) : List (Option Proposal) :=
  if x.root == "UrRu" && x.key == .lex "ūrṇu" && x.ending == .sic && x.pada == .para then
    outcomes ((forms x).contains ['i','s']) d
  else []

-- connects: Panini.Certified.Retention | Panini.Certified.AugmentBans | Cover.offer_iff | Only the non-ṅit continuation of augmented ūrṇu sic admits the two grade proposals.
theorem offer_iff (x : Input) (d : Directive) (y : Option Proposal) :
    y ∈ offer x d ↔
      x.root = "UrRu" ∧ x.key = .lex "ūrṇu" ∧ x.ending = .sic ∧ x.pada = .para ∧
      Licensed x ['i','s'] ∧ Decision d y := by
  simp [offer,List.mem_ite_nil_right,outcomes_iff,forms_iff,and_assoc]

private def wrap : Input :=
  {root := "UrRu", key := .lex "ūrṇu", host := "ūrṇu", ending := .sic, pada := .para}

example : offer wrap .asNg = [none] ∧
    offer wrap .unchanged =
      [some ⟨.prohibit,[.v .longU,.c "r",.c "ṇ",.v .u]⟩,
       some ⟨.ordinary,[.v .longU,.c "r",.c "ṇ",.v .au]⟩] ∧
    offer {wrap with pada := .atma} .unchanged = [] ∧
    offer wrap .asK = [] := by decide

end Cover

/-! ## Perfect words that displace a boundary decision

The comparison here is with 7.2.13 on direct perfect endings and
67–68 on their kvasu replacement, at the analysis before independent
thal rules, grade or junction. The latter suffix is supplied as vas.
The root and the reduplicated host in SLP1 correspond to the IAST
entry and host, with the host already reflecting any prior copy loss.
The cited forms in 64 and the entire sequence in 69 preempt that
comparison, including the ordinary vṛñ contrast specified by 64.
See the separate transmission notes in Certified.AugmentBans and
the position of the vowel count in Certified.AugmentChoices.
-/

structure Perfect where
  source : AugmentBans.Input
  root : String
  anga : Text
  gana : Nat := 0
  sense : Sense := .other

inductive Result where
  | finite (edge : AugmentBans.Output)
  | vasu (right : Text)
  | word (form : AugmentBans.Output)
  | passage (text : String)
  deriving DecidableEq

def participial (p : Perfect) (y : Text) : Query :=
  {root := p.root, anga := p.anga, gana := p.gana, sense := p.sense,
   onset := 'v', tail := ['a','s'], out := y,
   category := if p.source.sarva then .sarva else .ardha,
   affix := if p.source.affix == .krt "kvasu" && p.source.suffix == "vas"
            then .vasu else .other}

def alternatives (p : Perfect) :=
  ["vas".toList, "ivas".toList].filter fun y =>
    vasuRun (participial p y) || vasuOptionRun (participial p y)

theorem alternatives_iff (p : Perfect) (y : Text) :
    y ∈ alternatives p ↔ Vasu (participial p y) ∨ VasuOption (participial p y) := by
  rw [alternatives,List.mem_filter,Bool.or_eq_true,exactVasu.iff_spec,exactVasuOption.iff_spec]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rcases h with ⟨_,_,⟨_,hi⟩ | ⟨_,hb⟩⟩ | ⟨_,_,_,hb | hi⟩
  · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr hi)
  · exact List.mem_cons.mpr (.inl hb)
  · exact List.mem_cons.mpr (.inl hb)
  · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr hi)

def comparison (p : Perfect) : List Result :=
  (AugmentBans.perfect p.source).map Result.finite ++ (alternatives p).map Result.vasu

def Earlier (p : Perfect) : Result → Prop
  | .finite y => AugmentBans.Perfect ⟨p.source,y⟩
  | .vasu y => Vasu (participial p y) ∨ VasuOption (participial p y)
  | _ => False

theorem comparison_iff (p : Perfect) (y : Result) : y ∈ comparison p ↔ Earlier p y := by
  have finite (v : AugmentBans.Output) :
      v ∈ AugmentBans.perfect p.source ↔ AugmentBans.Perfect ⟨p.source,v⟩ :=
    (AugmentBans.run_iff _ ⟨p.source,v⟩).symm.trans (AugmentBans.exactPerfect.iff_spec _)
  cases y <;> simp [comparison,Earlier,finite,alternatives_iff]

def citations (u : AugmentBans.Input) : List Result :=
  (AugmentBans.vedicPerfect u).map Result.word ++ (AugmentBans.gain u).map Result.passage

def Cited (u : AugmentBans.Input) : Result → Prop
  | .word w => AugmentBans.VedicPerfect ⟨u,w⟩
  | .passage s => AugmentBans.Gain (u,s)
  | _ => False

theorem citations_iff (u : AugmentBans.Input) (y : Result) :
    y ∈ citations u ↔ Cited u y := by
  have word (w : AugmentBans.Output) :
      w ∈ AugmentBans.vedicPerfect u ↔ AugmentBans.VedicPerfect ⟨u,w⟩ :=
    (AugmentBans.run_iff _ ⟨u,w⟩).symm.trans (AugmentBans.exactVedicPerfect.iff_spec _)
  have text (s : String) : s ∈ AugmentBans.gain u ↔ AugmentBans.Gain (u,s) :=
    (AugmentBans.phrase_iff _ (u,s)).symm.trans (AugmentBans.exactGain.iff_spec _)
  cases y <;> simp [citations,Cited,word,text]

def perfects (p : Perfect) : List Result := prefer (citations p.source) (comparison p)

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.AugmentBans | perfects_iff | A fixed perfect or quoted participial phrase displaces the usual finite or post-reduplication suffix choices.
theorem perfects_iff (p : Perfect) (y : Result) :
    y ∈ perfects p ↔ Wins (Cited p.source) (Earlier p) y :=
  priority (citations_iff _) (comparison_iff _) _

private def choose : Perfect :=
  {source := AugmentBans.lit "vṛñ" "vavar" "thal" "tha", root := "vf", anga := "vavar".toList}

example : comparison choose = [.finite ⟨[],false,"vavartha".toList⟩] ∧
    perfects choose = [.word ⟨[],true,"vavaritha".toList⟩] ∧
    perfects {choose with source := {choose.source with vedic := true}} =
      [.word ⟨[],false,"vavartha".toList⟩] := by decide

private def gain : Perfect :=
  {source := AugmentBans.reward, root := "san", anga := "sasan".toList}

example : comparison gain = [.vasu "vas".toList] ∧
    perfects gain = [.passage "saniṃ sasanivāṃsam"] ∧
    perfects {gain with source := {gain.source with preceding := "ajim"}} =
      [.vasu "vas".toList] := by decide

/-! ## Contrasts at the same boundary

Compare the examples of 7.2.36–42, 46–47, 51, 70–72, 74–75 in
Certified.AugmentChoices. The right members are before ṣatva. The
fixed participles use the spelling of Certified.AugmentBans.
-/

private def cross : Input :=
  {root := "tF", key := .lex "tṝ", host := "tṝ", ending := .san,
   citation := some ⟨[.c "t"],.longR,[],.unspecified⟩}

private def scatter : Input :=
  {root := "kF", key := .lex "kṝ", host := "kṝ", ending := .san, gana := 6,
   citation := some ⟨[.c "k"],.longR,[],.unspecified⟩}

example : ban cross = true ∧ forms cross = ["sa".toList,"isa".toList,"Isa".toList] ∧
    ban scatter = true ∧ optional (plain scatter) = true ∧
    vrLengthsRun (atLength scatter 'I') = true ∧ forms scatter = ["isa".toList] :=
  by decide

example : forms {cross with ending := .sic, pada := .para} = ["is".toList] ∧
    forms {cross with ending := .sic, pada := .atma} =
      ["s".toList,"is".toList,"Is".toList] ∧
    forms {cross with ending := .ling, pada := .atma} =
      ["sIzwa".toList,"isIzwa".toList] := by decide

private def grab : Input :=
  {root := "grah", key := .lex "grah", host := "grah", ending := .tumun}

example : forms grab = ["Itum".toList] ∧ forms {grab with ending := .san} = ["sa".toList] ∧
    forms {grab with prior := .cinvat} = [] ∧ forms {grab with category := .sarva} = [] :=
  by decide

private def flow : Input :=
  {root := "snu", key := .lex "snu", host := "snu", ending := .sya,
   pada := .atma, cause := .thisRoot}

example : forms flow = ["sya".toList] ∧
    forms {flow with cause := .elsewhere} = ["isya".toList] := by decide

private def shake : Input :=
  {root := "DU", key := .lex "dhūñ", host := "dhū", ending := .sic,
   pada := .para, markers := ['Y'], gana := 5}

example : optional (plain shake) = true ∧ forms shake = ["is".toList] ∧
    forms {shake with pada := .atma} = ["s".toList,"is".toList] := by decide

private def sound : Input :=
  {root := "svf", key := .lex "svṛ", host := "svṛ", ending := .sya}

private def smear : Input :=
  {root := "aYj", key := .lex "añjū", host := "añj", ending := .sic,
   markers := ['U'], pada := .para}

example : optional (plain sound) = true ∧ forms sound = ["isya".toList] ∧
    optional (plain smear) = true ∧ forms smear = ["is".toList] := by decide

private def growOld : Input :=
  {root := "jF", key := .lex "jṝ", host := "jṝ", ending := .ktva, gana := 9,
   citation := some ⟨[.c "j"],.longR,[],.unspecified⟩}

example : ban growOld = true ∧ forms growOld = ["itvA".toList,"ItvA".toList] ∧
    forms {growOld with ending := .kta} = ["ta".toList] := by decide

private def clean : Input :=
  {root := "pU", key := .lex "pūṅ", host := "pū", ending := .ktva, markers := ['N'],
   citation := some ⟨[.c "p"],.longU,[],.unspecified⟩}

example : ban clean = true ∧ forms clean = ["tvA".toList,"itvA".toList] ∧
    forms {clean with ending := .san} = ["isa".toList] ∧
    forms {clean with key := .lex "pūñ", markers := ['Y']} = ["tvA".toList] := by decide

private def strip : Input :=
  {root := "kuz", key := .lex "kuṣ", host := "kuṣ", preverbs := ["nir"], ending := .tumun}

private def tested : Input :=
  record {strip with ending := .ktavatu}

example : forms strip = ["tum".toList,"itum".toList] ∧ exception tested = true ∧
    optional (plain tested) = true ∧ forms tested = ["itavat".toList] := by decide

private def ardSite : Input :=
  {root := "ard", key := .lex "ard.goAsk", host := "ard", ending := .kta,
   preverbs := ["ni","abhi"]}

example : participles {x := ardSite} = [.suffix "ita".toList] ∧
    participles {x := {ardSite with features := [.near]}} = [.suffix "ta".toList] ∧
    participles {x := {ardSite with preverbs := ["abhi","ni"]}} = [.suffix "ta".toList] :=
  by decide

private def calm : Input :=
  {root := "Sami", key := .ni "śamu.calm", host := "śami", ending := .kta}

example : participles {x := calm} =
    [.stem ⟨[],false,"śānta".toList⟩,.stem ⟨[],true,"śamita".toList⟩] ∧
    participles {x := {calm with ending := .ktva}} = [] := by decide

private def bend : Input :=
  {root := "hvf", key := .lex "hvṛ.crooked", host := "hvṛ", ending := .kta,
   preverbs := ["pari"]}

example : participles {x := bend, vedic := true} =
      [.stem ⟨["pari"],false,"hruta".toList⟩] ∧
    participles {x := {bend with features := [.soma]}, vedic := true} =
      [.stem ⟨["pari"],true,"hvarita".toList⟩] ∧
    participles {x := bend, vedic := true, negated := true, nominal := .mascNomPlural} =
      [.quote "aparihvṛtāḥ"] := by decide

end Panini.Whole.ItArbitration
