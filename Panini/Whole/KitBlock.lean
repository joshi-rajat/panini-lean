import Panini.Whole.Pass
import Panini.Certified.WordIdentity
import Panini.Certified.AugmentChoices
import Panini.Certified.VerbAlternation

/-!
# When seṭ ktvā can still block the grade of ṛ

The input identifies an already licensed primary suffix and one reading
of an underived root. We handle the short-iṭ environments of ktvā on
tṛṣ, mṛṣ (forbearance), kṛś and vṛt, and both niṣṭhā suffixes on the same
mṛṣ. The one prefixed control is apa-mṛṣ with kta in the contrasting
reading cited at 1.2.20. Rejection of other pairings is a scope limit.

The three suffixes are given in their ordinary ārdhadhātuka analyses
after marker deletion. The k indicator is initially effective in each.
Assume no special iṭ veto, lengthening or additional guṇa competitor.
We compute the 7.2.35 proposal, carry its onset into the kit rules,
and pass the effective marker and the entire augmented suffix into
7.3.86. Output is internal SLP1, before nominal inflection, pitch and
tripādī. No general analysis of prefixes, homonyms or gerund syntax.

Kāśikā and Nyāsa on the general inhibition and vartitvā, the semantic
restriction on mṛṣ, and Kāśyapa's option despite the general inhibition.
The forms use ś in kṛś (Nyāsa and the Kāśikā's karśitvā), and the
non-kit reading of both niṣṭhā endings in forbearance as in the rule
and the opening examples at 1.2.20.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.20.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.25.htm
On the original k, the inserted i, and the competing grade with 1.1.5
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.26.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.5.htm
-/

namespace Panini.Whole.KitBlock
open Certified Batch
open WordIdentity (Status)

abbrev Text := List Char

inductive Reading where
  | thirst | bear | thin | turn | apaMrs
  deriving DecidableEq

inductive Ending where
  | ktva | kta | ktavatu
  deriving DecidableEq

structure Input where
  reading : Reading
  ending : Ending

def Scope (x : Input) : Prop :=
  (x.ending = .ktva ∧ x.reading ≠ .apaMrs) ∨
  (x.reading = .bear ∧ (x.ending = .kta ∨ x.ending = .ktavatu)) ∨
  (x.reading = .apaMrs ∧ x.ending = .kta)

def within (x : Input) : Bool :=
  match x.reading with
  | .bear => true
  | .apaMrs => x.ending == .kta
  | _ => x.ending == .ktva

theorem within_iff (x : Input) : within x = true ↔ Scope x := by
  rcases x with ⟨r,e⟩
  cases r <;> cases e <;> unfold Scope <;> decide

def flanks : Reading → Sound × Sound
  | .thirst => (.t,.«ṣ»)
  | .bear | .apaMrs => (.m,.«ṣ»)
  | .thin => (.k,.«ś»)
  | .turn => (.v,.t)

def verb (r : Reading) : WordIdentity.Verb :=
  {entry := match r with
    | .thirst => .trs
    | .bear | .apaMrs => .mrs
    | .thin => .krs
    | .turn => .other
   phonemes := [(flanks r).1,.«ṛ»,(flanks r).2]
   forbearance := r == .bear, sapClass := r == .turn}

def before (r : Reading) : Text := if r = .apaMrs then "apa".toList else []
def left (r : Reading) := [B175.code (flanks r).1]
def right (r : Reading) := [B175.code (flanks r).2]
def stem (r : Reading) (v : Text) := left r ++ v ++ right r

def tail : Ending → Text
  | .ktva => ['v','A']
  | .kta => ['a']
  | .ktavatu => ['a','v','a','t']

def suffix : Ending → Retention.Suffix
  | .ktva => .ktva
  | .kta => .kta
  | .ktavatu => .ktavatu

def site (x : Input) : AugmentChoices.Query :=
  {root := String.mk ((verb x.reading).phonemes.map B175.code)
   preverb := String.mk (before x.reading)
   onset := 't', tail := tail x.ending
   affix := match x.ending with
     | .ktva => .ktva
     | .kta => .kta
     | .ktavatu => .ktavatu
   out := 'i' :: 't' :: tail x.ending}

def insertIt (x : Input) := AugmentChoices.defaultRun (site x)
def front (x : Input) : Retention.Initial :=
  if insertIt x then .itAugment else .ordinary .t
def endingText (x : Input) :=
  if insertIt x then (site x).out else AugmentChoices.body (site x)

theorem inserted (x : Input) : insertIt x = true := by
  apply (AugmentChoices.exactDefault.iff_spec _).mpr
  exact ⟨⟨rfl,rfl,by change 't' ∈ "vrlYmNRnJBGQDjbgqdKPCWTcwtkpSzsh".toList; decide⟩,rfl⟩

def loss (x : Input) : Retention.Request :=
  {left := [], suffix := suffix x.ending, front := front x,
   result := .suppressK, markers := [.k]}

def test (x : Input) (k : Status) : WordIdentity.Request :=
  ⟨some (verb x.reading),suffix x.ending,front x,.other,k⟩

def denied (x : Input) :=
  Retention.suppress (loss x) ||
    WordIdentity.answer WordIdentity.nistha WordIdentity.bear false (test x .nonKit)

def restore (x : Input) := WordIdentity.tradition (test x .kit)

def Prohibition (x : Input) :=
  x.ending = .ktva ∨
  ((x.ending = .kta ∨ x.ending = .ktavatu) ∧ x.reading = .bear)

def Optional (x : Input) :=
  x.ending = .ktva ∧ (x.reading = .thirst ∨ x.reading = .bear ∨ x.reading = .thin)

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.WordIdentity | denied_iff | Both lexical readings see the inserted i, but only forbearance loses kit on niṣṭhā.
theorem denied_iff (x : Input) : denied x = true ↔ Prohibition x := by
  rw [denied,Bool.or_eq_true,Retention.exactLoss.iff_spec,WordIdentity.exactBear.iff_spec]
  simp [Retention.setKtva,WordIdentity.bearSpec,WordIdentity.Nistha,WordIdentity.After,
    test,loss,front,inserted]
  rcases x with ⟨r,e⟩
  cases r <;> cases e <;> unfold Prohibition <;> decide

/-- The local lexical test itself does not inspect sense or preverbs.
The scope guard separately excludes the prefixed gerund. -/
theorem restore_iff (x : Input) : restore x = true ↔
    Optional x ∨ (x.ending = .ktva ∧ x.reading = .apaMrs) := by
  rw [restore,WordIdentity.exactKasyapa.iff_spec]
  simp [WordIdentity.BothKtva,WordIdentity.After,WordIdentity.Choice,
    WordIdentity.Kasyapa,test,front,inserted]
  rcases x with ⟨r,e⟩
  cases r <;> cases e <;> unfold Optional <;> decide

/-- The optional positive path augments the ordinary result. It cannot
delete the non-kit path or leak into either participial suffix. -/
def select (x : Input) : List Status :=
  [Status.kit,.nonKit].filter fun s =>
    within x && match s with
      | .kit => !denied x || restore x
      | .nonKit => denied x

def Route (x : Input) (s : Status) : Prop :=
  (s = .kit ∧ (x.reading = .apaMrs ∨ Optional x)) ∨
  (s = .nonKit ∧ x.reading ≠ .apaMrs)

-- connects: Panini.Certified.Retention | Panini.Certified.WordIdentity | select_iff | Resolve the default seṭ ktvā prohibition and the lexical positive option at a single analysed boundary.
theorem select_iff (x : Input) (s : Status) :
    s ∈ select x ↔ Scope x ∧ Route x s := by
  have undeclared : denied x = false ↔ ¬ Prohibition x := by
    rw [← denied_iff]; simp
  have listed : s ∈ [Status.kit,.nonKit] := by cases s <;> simp
  simp only [select,List.mem_filter,listed,true_and,Bool.and_eq_true,within_iff]
  cases s <;> simp only [Bool.or_eq_true,Bool.not_eq_true',undeclared,restore_iff,denied_iff]
  all_goals
    rcases x with ⟨r,e⟩
    cases r <;> cases e <;> simp [Prohibition,Scope,Route,Optional]

structure Junction where
  reading : Reading
  effective : Status
  sounds : Text

def junction (x : Input) (s : Status) : Junction := ⟨x.reading,s,endingText x⟩
def target (x : Input) (s : Status) : Junction :=
  ⟨x.reading,s,'i' :: 't' :: tail x.ending⟩

theorem handoff (x : Input) (s : Status) : junction x s = target x s := by
  simp [junction,endingText,inserted,target,site]

def resolve : Pass Input Status Junction where
  accepts := Scope
  allows x s j := Scope x ∧ Route x s ∧ j = target x s
  run x := (select x).map fun s => (s,junction x s)
  checked := by
    intro x s j
    simp only [List.mem_map,select_iff,handoff,Prod.mk.injEq]
    constructor
    · rintro ⟨_,⟨h,k⟩,rfl,rfl⟩
      exact ⟨h,k,rfl⟩
    · rintro ⟨h,k,rfl⟩
      exact ⟨s,⟨h,k⟩,rfl,rfl⟩
  progress := by
    intro x
    constructor
    · intro h
      by_cases a : x.reading = .apaMrs
      · exact ⟨.kit,_,h,.inl ⟨rfl,.inl a⟩,rfl⟩
      · exact ⟨.nonKit,_,h,.inr ⟨rfl,a⟩,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

/-! For every handoff, test an actual guṇa substitution with the
effective marker. The fallback retains the short ṛ of the given root. -/
def gradeSite (j : Junction) : VerbAlternation.Site :=
  {left := left j.reading,trial := 'f',right := right j.reading
   a := {cls := .ardha,text := j.sounds,marks := if j.effective = .kit then [.k] else []}
   out := stem j.reading (B175.guna 'f')}

def grade (j : Junction) := VerbAlternation.internalRun (gradeSite j)

theorem grade_iff (j : Junction) : grade j = true ↔ j.effective = .nonKit := by
  rw [grade,VerbAlternation.exactInternal.iff_spec]
  have lt : VerbAlternation.Light (gradeSite j) := by
    refine ⟨.inr (.inr (.inl rfl)), B175.code (flanks j.reading).2,?_,rfl⟩
    cases j.reading <;> decide
  have g : VerbAlternation.Graded (gradeSite j) := by
    exact ⟨['a','r'],.inr (.inr (.inl ⟨.inl rfl,rfl⟩)),rfl⟩
  simp only [VerbAlternation.Internal,lt,g,true_or,and_true]
  cases h : j.effective <;>
    simp [VerbAlternation.Free,VerbAlternation.Verbal,gradeSite,h]

def emit (j : Junction) :=
  before j.reading ++
    (if grade j then (gradeSite j).out else stem j.reading ['f']) ++ j.sounds

def vowel : Status → Text
  | .kit => ['f']
  | .nonKit => ['a','r']

def spelled (j : Junction) :=
  before j.reading ++ stem j.reading (vowel j.effective) ++ j.sounds

theorem emit_eq (j : Junction) : emit j = spelled j := by
  unfold emit spelled
  simp only [grade_iff]
  cases j.effective <;> rfl

def attach : Pass Junction Bool Text where
  accepts _ := True
  allows j b w := (b = true ↔ j.effective = .nonKit) ∧ w = spelled j
  run j := [(grade j,emit j)]
  checked := by
    intro j b w
    simp only [List.mem_singleton,Prod.mk.injEq,emit_eq,← grade_iff]
    cases b <;> cases grade j <;> simp
  progress := by
    intro j
    exact iff_of_true trivial ⟨grade j,spelled j,grade_iff j,rfl⟩

theorem safe : resolve.Feeds attach := fun _ _ _ _ => trivial
def derive := resolve.chain attach safe

/-- Independent surface criterion in terms of reading, ending and
the two possible nuclei, without marker or grade computations. -/
def form (x : Input) (nucleus : Text) :=
  before x.reading ++ stem x.reading nucleus ++ ('i' :: 't' :: tail x.ending)

def Surface (x : Input) (w : Text) : Prop :=
  Scope x ∧
  (((x.reading = .apaMrs ∨ Optional x) ∧ w = form x ['f']) ∨
   (x.reading ≠ .apaMrs ∧ w = form x ['a','r']))

-- connects: Panini.Certified.WordIdentity | Panini.Certified.VerbAlternation | forms_iff | Retention or suppression of k at this suffix controls the short ṛ versus ar actually joined to the augmented ending.
theorem forms_iff (x : Input) (w : Text) :
    w ∈ derive.outputs x ↔ Surface x w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨s,j,b⟩,⟨h,k,eq⟩,_,hw⟩
    change j = target x s at eq
    subst j
    refine ⟨h,?_⟩
    rcases k with ⟨rfl,a⟩ | ⟨rfl,a⟩
    · exact .inl ⟨a,hw⟩
    · exact .inr ⟨a,hw⟩
  · rintro ⟨h,⟨a,rfl⟩ | ⟨a,rfl⟩⟩
    · exact ⟨(.kit,target x .kit,false),⟨h,.inl ⟨rfl,a⟩,rfl⟩,by simp [target],rfl⟩
    · exact ⟨(.nonKit,target x .nonKit,true),⟨h,.inr ⟨rfl,a⟩,rfl⟩,by simp [target],rfl⟩

theorem progress (x : Input) : Scope x ↔ ∃ w, w ∈ derive.outputs x := by
  constructor
  · intro h
    by_cases a : x.reading = .apaMrs
    · exact ⟨_,(forms_iff _ _).mpr ⟨h,.inl ⟨.inl a,rfl⟩⟩⟩
    · exact ⟨_,(forms_iff _ _).mpr ⟨h,.inr ⟨a,rfl⟩⟩⟩
  · rintro ⟨w,hw⟩
    exact ((forms_iff x w).mp hw).1

/-- Two acyclic passes, a filter of two statuses and a singleton
continuation for every selected status. There is no fuel parameter. -/
theorem bound (x : Input) : (derive.outputs x).length ≤ 2 := by
  rw [derive,Pass.outputs_chain]
  unfold Pass.outputs
  change (((select x).map (fun s => (s,junction x s))).map Prod.snd |>.flatMap
    (fun j => [(grade j,emit j)].map Prod.snd)).length ≤ 2
  have size : (select x).length ≤ 2 := List.length_filter_le _ _
  generalize select x = l at *
  cases l with
  | nil => simp
  | cons a l =>
    cases l with
    | nil => simp
    | cons b l =>
      cases l <;> simp_all

theorem distinct_iff (x : Input) :
    (∃ u ∈ derive.outputs x, ∃ v ∈ derive.outputs x, u ≠ v) ↔ Optional x := by
  have ne : form x ['f'] ≠ form x ['a','r'] := by
    intro h
    have sizes := congrArg List.length h
    simp [form,stem] at sizes
  constructor
  · rintro ⟨u,hu,v,hv,d⟩
    have a := ((forms_iff x u).mp hu).2
    have b := ((forms_iff x v).mp hv).2
    rcases a with ⟨p,rfl⟩ | ⟨p,rfl⟩ <;> rcases b with ⟨q,rfl⟩ | ⟨q,rfl⟩
    · exact False.elim (d rfl)
    · exact p.resolve_left q
    · exact q.resolve_left p
    · exact False.elim (d rfl)
  · intro h
    have a : x.reading ≠ .apaMrs := by
      rcases h.2 with p | p | p <;> simp [p]
    have ok : Scope x := .inl ⟨h.1,a⟩
    exact ⟨_,(forms_iff _ _).mpr ⟨ok,.inl ⟨.inr h,rfl⟩⟩,
      _,(forms_iff _ _).mpr ⟨ok,.inr ⟨a,rfl⟩⟩,ne⟩

def words (r : Reading) (e : Ending) := (derive.outputs ⟨r,e⟩).map String.mk

theorem paired :
    words .bear .ktva = ["mfzitvA","marzitvA"] ∧
    words .bear .kta = ["marzita"] ∧ words .bear .ktavatu = ["marzitavat"] ∧
    words .apaMrs .kta = ["apamfzita"] ∧
    words .thirst .ktva = ["tfzitvA","tarzitvA"] ∧
    words .thin .ktva = ["kfSitvA","karSitvA"] ∧
    words .turn .ktva = ["vartitvA"] := by decide +kernel

theorem controls :
    "mfzita" ∉ words .bear .kta ∧ "apamarzita" ∉ words .apaMrs .kta ∧
    "vftitvA" ∉ words .turn .ktva ∧ "marztvA" ∉ words .bear .ktva ∧
    words .apaMrs .ktva = [] ∧ words .turn .ktavatu = [] := by decide +kernel

end Panini.Whole.KitBlock
